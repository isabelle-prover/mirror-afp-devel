theory Polymorphic_Nonground_Term_Metalogic
  imports
    Polymorphic_Nonground_Term_Type_System
    Metalogic_ProofChecker.Core
begin


section \<open>Encoding TF1 polymorphic terms into Metalogic\<close>

text \<open>We translate the TF1 typing of
  \<^theory>\<open>Sorted_Free_Term_Instances.Polymorphic_Nonground_Term_Type_System\<close> into
  \<^theory>\<open>Metalogic_ProofChecker.Core\<close>. A TF1 signature @{text "(type_arity, decl)"} builds a Metalogic
  signature @{text ml_\<Sigma>}, and a variable environment @{text \<V>} is embedded into Church-style free
  variables @{const Fv} by the term encoder @{text enc_term}.\<close>


subsection \<open>Auxiliary properties of Metalogic typing and type instantiations\<close>

inductive_simps wf_type_simps [simp]:
  "wf_type \<Sigma> (Ty \<kappa> Ts)"
  "wf_type \<Sigma> (Tv a S)"

inductive_simps wf_term_simps [simp]:
  "wf_term \<Sigma> (Fv v T)"
  "wf_term \<Sigma> (Bv n)"
  "wf_term \<Sigma> (Ct s T)"
  "wf_term \<Sigma> (t $ u)"
  "wf_term \<Sigma> (Abs T t)"

inductive_simps has_typ1_simps [simp]:
  "has_typ1 Ts (Ct s T) U"
  "has_typ1 Ts (Bv i) U"
  "has_typ1 Ts (Fv v T) U"
  "has_typ1 Ts (Abs T t) U"
  "has_typ1 Ts (t $ u) U"

lemma has_typ_simps [simp]:
  "has_typ (Ct s T) U \<longleftrightarrow> U = T"
  "has_typ (Fv v T) U \<longleftrightarrow> U = T"
  "\<not> has_typ (Bv i) U"
  by (simp_all add: has_typ_def)

lemma has_typ1_unique:
  assumes "has_typ1 Ts t T" "has_typ1 Ts t T'"
  shows "T = T'"
  using assms
proof (induction arbitrary: T' rule: has_typ1.induct)
  case (4 T Ts t U)

  then show ?case
    by (metis has_typ1_simps(4))
next
  case (5 Ts u U t T)

  then show ?case
    by (metis has_typ1_simps(5) list.inject typ.inject(1))
qed simp_all

lemma has_typ1_app_iff:
  assumes "has_typ1 Ts f (U \<rightarrow> T)"
  shows "has_typ1 Ts (f $ u) R \<longleftrightarrow> has_typ1 Ts u U \<and> R = T"
  using assms has_typ1_unique
  by fastforce

lemma tsubstT_foldr_fun_typ [simp]:
  "tsubstT (foldr (\<rightarrow>) Us T) \<rho> = foldr (\<rightarrow>) (map (\<lambda>U. tsubstT U \<rho>) Us) (tsubstT T \<rho>)"
  by (induction Us) simp_all

lemma wf_type_foldr_fun_typ:
  assumes "Core.type_arity \<Sigma> STR ''fun'' = Some 2"
  shows "wf_type \<Sigma> (foldr (\<rightarrow>) Us T) \<longleftrightarrow> list_all (wf_type \<Sigma>) Us \<and> wf_type \<Sigma> T"
  using assms
  by (induction Us) auto

lemma wf_term_foldl_app [simp]:
  "wf_term \<Sigma> (foldl ($) f us) \<longleftrightarrow> wf_term \<Sigma> f \<and> list_all (wf_term \<Sigma>) us"
  by (induction us arbitrary: f) auto

lemma has_typ1_foldl_app_head:
  assumes "has_typ1 Ts (foldl ($) f us) R"
  shows "\<exists>T. has_typ1 Ts f T"
  using assms
proof (induction us arbitrary: f)
  case Nil

  then show ?case
    by auto
next
  case (Cons u us)

  have "\<exists>T. has_typ1 Ts (f $ u) T"
    using Cons.prems
    by (intro Cons.IH) simp

  then show ?case
    by auto
qed

lemma has_typ1_foldl_app_iff:
  assumes f: "has_typ1 Ts f (foldr (\<rightarrow>) Us T)"
    and T: "\<not> (\<exists>A B. T = A \<rightarrow> B)"
    and R: "\<not> (\<exists>A B. R = A \<rightarrow> B)"
  shows "has_typ1 Ts (foldl ($) f us) R \<longleftrightarrow> list_all2 (has_typ1 Ts) us Us \<and> R = T"
  using f
proof (induction us arbitrary: f Us)
  case Nil

  have "has_typ1 Ts f R \<longleftrightarrow> R = foldr (\<rightarrow>) Us T"
    using Nil.prems has_typ1_unique
    by blast

  then show ?case
    using R
    by (cases Us) auto
next
  case (Cons u us)

  show ?case
  proof (cases Us)
    case Nil

    have "has_typ1 Ts f T"
      using Cons.prems Nil
      by simp

    then show ?thesis
      using T has_typ1_foldl_app_head[of Ts "f $ u" us R] has_typ1_simps(5) has_typ1_unique
      unfolding Nil foldl.simps list_all2_Nil2
      by blast
  next
    case (Cons U Us')

    have f': "has_typ1 Ts f (U \<rightarrow> foldr (\<rightarrow>) Us' T)"
      using Cons.prems
      unfolding Cons
      by simp

    show ?thesis
      using
        Cons.IH[OF has_typ1.intros(5)[OF _ f']] has_typ1_foldl_app_head[of Ts "f $ u" us R]
        has_typ1_app_iff[OF f', of u]
      unfolding Cons
      by fastforce
  qed
qed

lemma has_typ_foldl_app_iff:
  assumes "has_typ f (foldr (\<rightarrow>) Us T)" "\<not> (\<exists>A B. T = A \<rightarrow> B)" "\<not> (\<exists>A B. R = A \<rightarrow> B)"
  shows "has_typ (foldl ($) f us) R \<longleftrightarrow> list_all2 has_typ us Us \<and> R = T"
  using assms
  by (simp add: has_typ_def[abs_def] has_typ1_foldl_app_iff)

lemma wf_sort_empty_full_sort [simp]: "wf_sort {} full_sort"
  by (simp add: wf_sort_def normalize_sort_def sort_ex_def)

definition ty_inst ::
  "'tyv list \<Rightarrow> ('tyf, 'tyv) Term.term list \<Rightarrow> 'tyv \<Rightarrow> ('tyf, 'tyv) Term.term" where
  "ty_inst \<alpha>s tys \<alpha> = (case map_of (zip \<alpha>s tys) \<alpha> of None \<Rightarrow> Term.Var \<alpha> | Some \<tau> \<Rightarrow> \<tau>)"

lemma ty_inst_map:
  assumes "\<alpha> \<in> set \<alpha>s"
  shows "ty_inst \<alpha>s (map \<sigma> \<alpha>s) \<alpha> = \<sigma> \<alpha>"
  using assms
  by (induction \<alpha>s) (auto simp: ty_inst_def)

lemma map_ty_inst:
  assumes "distinct \<alpha>s" "length tys = length \<alpha>s"
  shows "map (ty_inst \<alpha>s tys) \<alpha>s = tys"
  using assms
  by (intro nth_equalityI) (simp_all add: ty_inst_def map_of_zip_nth)

lemma kinded_substI:
  assumes "kinded arity \<tau>" "\<And>\<alpha>. \<alpha> \<in> vars_term \<tau> \<Longrightarrow> kinded arity (\<sigma> \<alpha>)"
  shows "kinded arity (\<tau> \<cdot> \<sigma>)"
  using assms
  by (induction \<tau>) auto

lemma kinded_substD:
  assumes "kinded arity (\<tau> \<cdot> \<sigma>)" "\<alpha> \<in> vars_term \<tau>"
  shows "kinded arity (\<sigma> \<alpha>)"
  using assms
  by (induction \<tau>) auto


subsection \<open>Signature, encoding, and typing equivalence\<close>

locale pterm_tf1_metalogic =
  pterm_tf1_type_system where type_arity = type_arity and decl = decl +
  enc_tyf: injection where f = enc_tyf +
  enc_tyv: injection where f = enc_tyv +
  enc_f: injection where f = enc_f
  for
    type_arity :: "'tyf \<Rightarrow> nat" and
    decl :: "'f \<Rightarrow> ('tyv list \<times> ('tyf, 'tyv) Term.term list \<times> ('tyf, 'tyv) Term.term) option" and
    enc_tyf :: "'tyf \<Rightarrow> Core.name" and
    enc_tyv :: "'tyv \<Rightarrow> Core.variable" and
    enc_f :: "'f \<Rightarrow> Core.name" +
  fixes enc_v :: "'v :: infinite \<Rightarrow> Core.variable"
  assumes enc_tyf_neq_fun [simp]: "enc_tyf g \<noteq> STR ''fun''"
begin

fun enc_ty :: "('tyf, 'tyv) Term.term \<Rightarrow> Core.typ" where
  "enc_ty (Term.Var \<alpha>) = Tv (enc_tyv \<alpha>) full_sort"
| "enc_ty (Fun g \<tau>s) = Ty (enc_tyf g) (map enc_ty \<tau>s)"

lemma enc_ty_eq_iff [simp]: "enc_ty \<tau> = enc_ty \<tau>' \<longleftrightarrow> \<tau> = \<tau>'"
proof (induction \<tau> arbitrary: \<tau>')
  case (Var \<alpha>)

  show ?case
    using inj_eq[OF enc_tyv.inj]
    by (cases \<tau>') auto
next
  case (Fun g \<tau>s)

  show ?case
    using Fun.IH inj_eq[OF enc_tyf.inj]
    by (cases \<tau>') (auto simp: list_eq_iff_nth_eq)
qed

lemma enc_ty_neq_fun [simp]: "enc_ty \<tau> \<noteq> A \<rightarrow> B"
  by (cases \<tau>) simp_all

lemma enc_ty_subst:
  "tsubstT (enc_ty \<tau>) (\<lambda>a _. enc_ty (\<sigma> (inv enc_tyv a))) = enc_ty (\<tau> \<cdot> \<sigma>)"
  by (induction \<tau>) (simp_all add: inv_f_f[OF enc_tyv.inj])

definition ml_type_arity :: "Core.name \<rightharpoonup> nat" where
  "ml_type_arity name =
    (if name = STR ''fun'' then Some 2
     else if name \<in> range enc_tyf then Some (type_arity (inv enc_tyf name))
     else None)"

definition ml_const_type :: "Core.name \<rightharpoonup> Core.typ" where
  "ml_const_type name =
    (if name \<in> range enc_f then
       map_option (\<lambda>(_, \<tau>s, \<tau>). foldr (\<rightarrow>) (map enc_ty \<tau>s) (enc_ty \<tau>)) (decl (inv enc_f name))
     else None)"

definition ml_\<Sigma> :: Core.signature where
  "ml_\<Sigma> = (ml_const_type, ml_type_arity, ({}, Map.empty))"

lemma ml_type_arity_fun [simp]: "Core.type_arity ml_\<Sigma> STR ''fun'' = Some 2"
  by (simp add: ml_\<Sigma>_def ml_type_arity_def)

lemma ml_type_arity_enc_tyf [simp]:
  "Core.type_arity ml_\<Sigma> (enc_tyf g) = Some (type_arity g)"
  by (simp add: ml_\<Sigma>_def ml_type_arity_def inv_f_f[OF enc_tyf.inj])

lemma ml_const_type_enc_f [simp]:
  "const_type ml_\<Sigma> (enc_f f) =
    map_option (\<lambda>(_, \<tau>s, \<tau>). foldr (\<rightarrow>) (map enc_ty \<tau>s) (enc_ty \<tau>)) (decl f)"
  by (simp add: ml_\<Sigma>_def ml_const_type_def inv_f_f[OF enc_f.inj])

lemma ml_osig [simp]: "osig ml_\<Sigma> = ({}, Map.empty)"
  by (simp add: ml_\<Sigma>_def)

lemma wf_type_enc_ty_iff: "wf_type ml_\<Sigma> (enc_ty \<tau>) \<longleftrightarrow> kinded type_arity \<tau>"
  by (induction \<tau>) auto

lemma welltyped_type_iff_wf_type:
  assumes kinded_\<V>: "\<forall>\<alpha>. \<V> (Inl \<alpha>) = Some (Inl Star)"
  shows "pterm.welltyped \<V> (Inl \<tau>) (Inl Star) \<longleftrightarrow> wf_type ml_\<Sigma> (enc_ty \<tau>)"
  using kinded_\<V>
  by (simp add: welltyped_type_iff wf_type_enc_ty_iff)

fun enc_term ::
  "(('tyv + 'v) \<rightharpoonup> kind + ('tyf, 'tyv, 'f, 'v) pexpr) \<Rightarrow>
    ('tyf, 'tyv, 'f, 'v) pterm \<Rightarrow> Core.term" where
  "enc_term \<V> (PVar x) =
    (case \<V> (Inr x) of
       Some (Inr (Inl \<tau>)) \<Rightarrow> Fv (enc_v x) (enc_ty \<tau>)
     | _ \<Rightarrow> Bv 0)"
| "enc_term \<V> (PFun f tys ts) =
    (case decl f of
       Some (\<alpha>s, \<tau>s, \<tau>) \<Rightarrow>
         if length tys = length \<alpha>s then
           let \<theta> = ty_inst \<alpha>s tys in
           foldl ($)
             (Ct (enc_f f) (foldr (\<rightarrow>) (map (\<lambda>A. enc_ty (A \<cdot> \<theta>)) \<tau>s) (enc_ty (\<tau> \<cdot> \<theta>))))
             (map (enc_term \<V>) ts)
         else Bv 0
     | None \<Rightarrow> Bv 0)"

lemma tinstT_enc_decl:
  "tinstT
    (foldr (\<rightarrow>) (map (\<lambda>A. enc_ty (A \<cdot> \<theta>)) \<tau>s) (enc_ty (\<tau> \<cdot> \<theta>)))
    (foldr (\<rightarrow>) (map enc_ty \<tau>s) (enc_ty \<tau>))"
  unfolding tinstT_def
  by (intro exI[of _ "\<lambda>a _. enc_ty (\<theta> (inv enc_tyv a))"]) (simp add: comp_def enc_ty_subst)

theorem welltyped_term_imp_metalogic:
  assumes "pterm.welltyped \<V> (Inr t) (Inr (Inl \<tau>))"
  shows "wf_term ml_\<Sigma> (enc_term \<V> t) \<and> has_typ (enc_term \<V> t) (enc_ty \<tau>)"
  using assms
proof (induction t arbitrary: \<tau>)
  case (PVar x)

  then show ?case
    unfolding welltyped_PVar_iff welltyped_type_iff
    by (auto simp: wf_type_enc_ty_iff)
next
  case (PFun f tys ts)

  obtain \<alpha>s \<tau>s' \<tau>' \<sigma> where
    decl_f: "decl f = Some (\<alpha>s, \<tau>s', \<tau>')" and
    tys: "map \<sigma> \<alpha>s = tys" and
    tys_wt: "list_all (\<lambda>\<tau>\<^sub>1. pterm.welltyped \<V> (Inl \<tau>\<^sub>1) (Inl Star)) tys" and
    args: "list_all2 (\<lambda>t \<tau>\<^sub>1. pterm.welltyped \<V> (Inr t) (Inr (Inl (\<tau>\<^sub>1 \<cdot> \<sigma>)))) ts \<tau>s'" and
    \<tau>: "\<tau> = \<tau>' \<cdot> \<sigma>"
    using PFun.prems
    unfolding welltyped_PFun_iff
    by auto

  let ?\<theta> = "ty_inst \<alpha>s tys"
  let ?T_inst = "foldr (\<rightarrow>) (map (\<lambda>A. enc_ty (A \<cdot> ?\<theta>)) \<tau>s') (enc_ty (\<tau>' \<cdot> ?\<theta>))"

  have subst_eq: "A \<cdot> ?\<theta> = A \<cdot> \<sigma>" if "vars_term A \<subseteq> set \<alpha>s" for A
    using that ty_inst_map[of _ \<alpha>s \<sigma>]
    unfolding tys
    by (intro term_subst_eq) blast

  have A_subst: "A \<cdot> ?\<theta> = A \<cdot> \<sigma>" if "A \<in> set \<tau>s'" for A
    using that decl_vars[OF decl_f]
    by (intro subst_eq) blast

  have \<tau>'_subst: "\<tau>' \<cdot> ?\<theta> = \<tau>' \<cdot> \<sigma>"
    using decl_vars[OF decl_f]
    by (intro subst_eq) blast

  have args_IH:
    "list_all2
      (\<lambda>t A. wf_term ml_\<Sigma> (enc_term \<V> t) \<and> has_typ (enc_term \<V> t) (enc_ty (A \<cdot> ?\<theta>))) ts \<tau>s'"
    using list.rel_mono_strong[OF args] PFun.IH A_subst
    by fastforce

  have wf_A: "wf_type ml_\<Sigma> (enc_ty (A \<cdot> ?\<theta>))" if A: "A \<in> set \<tau>s'" for A
  proof -

    obtain t' where "pterm.welltyped \<V> (Inr t') (Inr (Inl (A \<cdot> \<sigma>)))"
      using args A
      by (auto simp: in_set_conv_nth list_all2_conv_all_nth)

    then have "pterm.is_welltyped \<V> (Inl (A \<cdot> \<sigma>))"
      by (rule pterm.welltyped_type)

    then show ?thesis
      using A_subst[OF A]
      by (auto simp: welltyped_type_iff wf_type_enc_ty_iff)
  qed

  have wf_\<tau>': "wf_type ml_\<Sigma> (enc_ty (\<tau>' \<cdot> ?\<theta>))"
  proof -

    have "kinded type_arity (\<sigma> \<alpha>)" if "\<alpha> \<in> vars_term \<tau>'" for \<alpha>
      using that decl_vars[OF decl_f] tys[symmetric] tys_wt
      by (auto simp: list_all_iff welltyped_type_iff)

    then show ?thesis
      unfolding \<tau>'_subst wf_type_enc_ty_iff
      by (rule kinded_substI[OF decl_kinded[OF decl_f]])
  qed

  have wf_head: "wf_term ml_\<Sigma> (Ct (enc_f f) ?T_inst)"
    using decl_f wf_A wf_\<tau>' tinstT_enc_decl
    by (simp add: wf_type_foldr_fun_typ list_all_iff)

  have wf_ts: "list_all (wf_term ml_\<Sigma>) (map (enc_term \<V>) ts)"
    using args_IH
    by (auto simp: list_all_length list_all2_conv_all_nth)

  have has_typ_comb:
    "has_typ (foldl ($) (Ct (enc_f f) ?T_inst) (map (enc_term \<V>) ts)) (enc_ty (\<tau>' \<cdot> ?\<theta>))"
    using
      has_typ_foldl_app_iff[of "Ct (enc_f f) ?T_inst" "map (\<lambda>A. enc_ty (A \<cdot> ?\<theta>)) \<tau>s'"
        "enc_ty (\<tau>' \<cdot> ?\<theta>)" "enc_ty (\<tau>' \<cdot> ?\<theta>)" "map (enc_term \<V>) ts"]
      args_IH
    by (auto simp: list_all2_map1 list_all2_map2 elim: list_all2_mono)

  show ?case
    using decl_f tys[symmetric] wf_head wf_ts has_typ_comb \<tau> \<tau>'_subst
    by (simp add: Let_def)
qed

theorem welltyped_term_iff_metalogic:
  assumes
    kinded_\<V>: "\<forall>\<alpha>. \<V> (Inl \<alpha>) = Some (Inl Star)" and
    decl_used:
      "\<And>f \<alpha>s \<tau>s \<tau>. decl f = Some (\<alpha>s, \<tau>s, \<tau>) \<Longrightarrow>
        distinct \<alpha>s \<and> set \<alpha>s \<subseteq> \<Union> (vars_term ` set \<tau>s) \<union> vars_term \<tau>"
  shows
    "pterm.welltyped \<V> (Inr t) (Inr (Inl \<tau>)) \<longleftrightarrow>
      wf_term ml_\<Sigma> (enc_term \<V> t) \<and> has_typ (enc_term \<V> t) (enc_ty \<tau>)"
proof (rule iffI)
  assume "pterm.welltyped \<V> (Inr t) (Inr (Inl \<tau>))"

  then show "wf_term ml_\<Sigma> (enc_term \<V> t) \<and> has_typ (enc_term \<V> t) (enc_ty \<tau>)"
    by (rule welltyped_term_imp_metalogic)
next
  assume "wf_term ml_\<Sigma> (enc_term \<V> t) \<and> has_typ (enc_term \<V> t) (enc_ty \<tau>)"

  then show "pterm.welltyped \<V> (Inr t) (Inr (Inl \<tau>))"
  proof (induction t arbitrary: \<tau>)
    case (PVar x)

    then show ?case
      unfolding welltyped_PVar_iff
      by
        (cases "\<V> (Inr x)")
        (auto simp: welltyped_type_iff_wf_type[OF kinded_\<V>] split: sum.splits)
  next
    case (PFun f tys ts)

    obtain \<alpha>s \<tau>s' \<tau>' where
      decl_f: "decl f = Some (\<alpha>s, \<tau>s', \<tau>')" and
      len_tys: "length tys = length \<alpha>s"
      using PFun.prems
      by (cases "decl f") (auto split: if_splits)

    let ?\<theta> = "ty_inst \<alpha>s tys"
    let ?T_inst = "foldr (\<rightarrow>) (map (\<lambda>A. enc_ty (A \<cdot> ?\<theta>)) \<tau>s') (enc_ty (\<tau>' \<cdot> ?\<theta>))"

    have enc_eq:
      "enc_term \<V> (PFun f tys ts) = foldl ($) (Ct (enc_f f) ?T_inst) (map (enc_term \<V>) ts)"
      using decl_f len_tys
      by (simp add: Let_def)

    have
      wf_T_inst: "wf_type ml_\<Sigma> ?T_inst" and
      wf_ts: "list_all (wf_term ml_\<Sigma>) (map (enc_term \<V>) ts)"
      using PFun.prems
      unfolding enc_eq
      by (simp_all add: decl_f)

    have
      kinded_As: "\<forall>A \<in> set \<tau>s'. kinded type_arity (A \<cdot> ?\<theta>)" and
      kinded_\<tau>': "kinded type_arity (\<tau>' \<cdot> ?\<theta>)"
      using wf_T_inst
      by (auto simp: wf_type_foldr_fun_typ list_all_iff wf_type_enc_ty_iff)

    have
      has_args: "list_all2 has_typ (map (enc_term \<V>) ts) (map (\<lambda>A. enc_ty (A \<cdot> ?\<theta>)) \<tau>s')" and
      \<tau>_eq: "\<tau> = \<tau>' \<cdot> ?\<theta>"
      using
        PFun.prems
        has_typ_foldl_app_iff[of "Ct (enc_f f) ?T_inst" "map (\<lambda>A. enc_ty (A \<cdot> ?\<theta>)) \<tau>s'"
          "enc_ty (\<tau>' \<cdot> ?\<theta>)" "enc_ty \<tau>" "map (enc_term \<V>) ts"]
      unfolding enc_eq
      by simp_all

    have map_\<theta>: "map ?\<theta> \<alpha>s = tys"
      using decl_used[OF decl_f] len_tys
      by (simp add: map_ty_inst)

    have tys_wt: "list_all (\<lambda>\<tau>\<^sub>1. pterm.welltyped \<V> (Inl \<tau>\<^sub>1) (Inl Star)) tys"
    proof -

      have "kinded type_arity (?\<theta> \<alpha>)" if "\<alpha> \<in> set \<alpha>s" for \<alpha>
        using that decl_used[OF decl_f] kinded_As kinded_\<tau>'
        by (blast intro: kinded_substD)

      then have "list_all (\<lambda>\<tau>\<^sub>1. pterm.welltyped \<V> (Inl \<tau>\<^sub>1) (Inl Star)) (map ?\<theta> \<alpha>s)"
        using kinded_\<V>
        by (simp add: list_all_iff welltyped_type_iff)

      then show ?thesis
        by (simp add: map_\<theta>)
    qed

    have args_wt: "list_all2 (\<lambda>t' A. pterm.welltyped \<V> (Inr t') (Inr (Inl (A \<cdot> ?\<theta>)))) ts \<tau>s'"
    proof (rule list_all2_all_nthI)

      show "length ts = length \<tau>s'"
        using list_all2_lengthD[OF has_args]
        by simp
    next
      fix i
      assume i: "i < length ts"

      then have
        "wf_term ml_\<Sigma> (enc_term \<V> (ts ! i)) \<and>
          has_typ (enc_term \<V> (ts ! i)) (enc_ty (\<tau>s' ! i \<cdot> ?\<theta>))"
        using wf_ts has_args
        by (auto simp: list_all_length list_all2_conv_all_nth)

      then show "pterm.welltyped \<V> (Inr (ts ! i)) (Inr (Inl (\<tau>s' ! i \<cdot> ?\<theta>)))"
        by (rule PFun.IH[OF nth_mem[OF i]])
    qed

    show ?case
      unfolding welltyped_PFun_iff
      using decl_f map_\<theta> tys_wt args_wt \<tau>_eq
      by auto
  qed
qed

corollary is_welltyped_term_iff_metalogic:
  assumes
    kinded_\<V>: "\<forall>\<alpha>. \<V> (Inl \<alpha>) = Some (Inl Star)" and
    decl_used:
      "\<And>f \<alpha>s \<tau>s \<tau>. decl f = Some (\<alpha>s, \<tau>s, \<tau>) \<Longrightarrow>
        distinct \<alpha>s \<and> set \<alpha>s \<subseteq> \<Union> (vars_term ` set \<tau>s) \<union> vars_term \<tau>"
  shows
    "pterm.is_welltyped \<V> (Inr t) \<longleftrightarrow>
      wf_term ml_\<Sigma> (enc_term \<V> t) \<and> (\<exists>\<tau>. has_typ (enc_term \<V> t) (enc_ty \<tau>))"
proof -

  have "pterm.is_welltyped \<V> (Inr t) \<longleftrightarrow> (\<exists>\<tau>. pterm.welltyped \<V> (Inr t) (Inr (Inl \<tau>)))"
    by (cases t) (auto simp: welltyped_PVar_iff welltyped_PFun_iff)

  also have "\<dots> \<longleftrightarrow> wf_term ml_\<Sigma> (enc_term \<V> t) \<and> (\<exists>\<tau>. has_typ (enc_term \<V> t) (enc_ty \<tau>))"
    by (simp add: welltyped_term_iff_metalogic[OF kinded_\<V> decl_used])

  finally show ?thesis .
qed

end

end
