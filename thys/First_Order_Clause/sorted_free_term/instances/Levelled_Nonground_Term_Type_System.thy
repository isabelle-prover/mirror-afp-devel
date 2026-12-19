theory Levelled_Nonground_Term_Type_System
  imports Levelled_Nonground_Term
begin


section \<open>Levelled polymorphic typing\<close>

text \<open>The type of a term on a level is a term one level up. So a symbol on level @{text l} is
  declared by its arguments and its result type on level @{text "l + 1"}. Every argument has an
  offset, possibly a binder, and a type one level above the argument. An argument with a binder
  is a parameter: with offset @{text d} it is a variable on level @{text "l + d"}, so a type
  parameter for @{text "d = 1"} and a kind parameter for @{text "d = 2"}. The type of an argument
  and the result type use only the parameters before them, so the kind of a type parameter may
  depend on a kind parameter. The parameters and the other arguments come in any order. All levels
  are declared alike, so the hierarchy has no top: the kinds have types themselves, as in a
  hierarchy of universes.

  So there are no constant types. Their type has a single element that is never used; with
  @{typ unit}, the simplifier would rewrite the identity on it inside the type substitution.\<close>

datatype lconst = LConst

lemma lterm_all_vars_LVar [simp]: "lterm.all_vars (l, LVar x) = {(l, x)}"
  using lterm.all_vars_return[OF has_vars_lexpr_out, of "(l, x)"]
  by simp

lemma lterm_all_vars_LFun [simp]:
  "lterm.all_vars (l, LFun f as) = (\<Union>(d, a) \<in> set as. lterm.all_vars (l + d, a))"
  using lterm.all_vars_Node[of "LNode l f as"]
  by (auto simp: lnode_to_set_def)

text \<open>The arguments of a node on level @{text l} at the binders of its declaration instantiate the
  parameters, the first binder of a variable first.\<close>

fun linst ::
  "nat \<Rightarrow> (nat \<times> 'v option \<times> ('f, 'v) lterm) list \<Rightarrow> (nat \<times> ('f, 'v) lterm) list \<Rightarrow>
    ('f, 'v) lsubst" where
  "linst l ((d, Some \<alpha>, A) # as) ((d', t) # ts) = (linst l as ts)((l + d, \<alpha>) := t)"
| "linst l ((d, None, A) # as) ((d', t) # ts) = linst l as ts"
| "linst l _ _ = lid"

lemma linst_binder:
  assumes
    "list_all2 (\<lambda>(d, \<alpha>, A) (d', t). pred_option (\<lambda>\<alpha>. \<sigma> (l + d, \<alpha>) = t) \<alpha>) as ts"
    "(d, Some \<alpha>, A) \<in> set as"
  shows "linst l as ts (l + d, \<alpha>) = \<sigma> (l + d, \<alpha>)"
  using assms
proof (induction as ts rule: list_all2_induct)
  case Nil

  then show ?case
    by simp
next
  case (Cons a as' t ts')

  obtain d\<^sub>a \<beta> A\<^sub>a where a: "a = (d\<^sub>a, \<beta>, A\<^sub>a)"
    by (cases a rule: prod_cases3)

  obtain d\<^sub>t u where t: "t = (d\<^sub>t, u)"
    by fastforce

  show ?case
    using Cons
    unfolding a t
    by (cases \<beta>) auto
qed

lemma lterm_subst_cong:
  assumes "\<forall>x \<in> lterm.all_vars (k, A). \<sigma> x = \<sigma>' x"
  shows "lterm_subst \<sigma> k A = lterm_subst \<sigma>' k A"
  using assms
proof (induction A arbitrary: k)
  case (LVar x)

  then show ?case
    by simp
next
  case (LFun f as)

  have "lterm_subst \<sigma> (k + d) a = lterm_subst \<sigma>' (k + d) a" if "(d, a) \<in> set as" for d a
    using that LFun.prems
    by (intro LFun.IH[OF that]) auto

  then show ?case
    by (auto intro!: map_cong)
qed

text \<open>The variables of the parameters of a declaration on level @{text l}.\<close>

definition lbinders :: "nat \<Rightarrow> (nat \<times> 'v option \<times> ('f, 'v) lterm) list \<Rightarrow> 'v lvar set" where
  "lbinders l as = {(l + d, \<alpha>) | d \<alpha> A. (d, Some \<alpha>, A) \<in> set as}"

text \<open>A declaration on a level gives the arguments with their offsets, binders and types, and the
  result type, all level-free. The binders are on greater levels than the symbol, and the types
  use only the parameters before them.\<close>

locale lterm_tf1_type_system =
  fixes
    ldecl :: "nat \<Rightarrow> 'f \<Rightarrow> ((nat \<times> 'v option \<times> ('f, 'v) lterm) list \<times> ('f, 'v) lterm) option"
  assumes
    ldecl_binder_levels:
      "\<And>l f as B d \<alpha> A. ldecl l f = Some (as, B) \<Longrightarrow> (d, Some \<alpha>, A) \<in> set as \<Longrightarrow> 0 < d" and
    ldecl_arg_vars:
      "\<And>l f as B i. ldecl l f = Some (as, B) \<Longrightarrow> i < length as \<Longrightarrow>
        lterm.all_vars (Suc (l + fst (as ! i)), snd (snd (as ! i))) \<subseteq> lbinders l (take i as)" and
    ldecl_result_vars:
      "\<And>l f as B. ldecl l f = Some (as, B) \<Longrightarrow> lterm.all_vars (Suc l, B) \<subseteq> lbinders l as"
begin

text \<open>As a \<open>\<Pi>\<close>-signature of the free term stack, a parameter with offset @{text d} of a declaration
  on level @{text l} is a variable on level @{text "l + d"}, and the type of an argument is read
  one level above it.\<close>

definition lparams ::
  "nat \<Rightarrow> (nat \<times> 'v option \<times> ('f, 'v) lterm) list \<Rightarrow>
    ('v lvar option \<times> (lconst + ('f, 'v) lexpr)) list" where
  "lparams l as = map (\<lambda>(d, \<alpha>, A). (map_option (Pair (l + d)) \<alpha>, Inr (Suc (l + d), A))) as"

fun lterm_decl ::
  "nat \<times> 'f \<times> nat list \<Rightarrow>
    (('v lvar option \<times> (lconst + ('f, 'v) lexpr)) list \<times> ('f, 'v) lexpr) option" where
  "lterm_decl (l, f, _) =
    (case ldecl l f of
      None \<Rightarrow> None
    | Some (as, B) \<Rightarrow> Some (lparams l as, (Suc l, B)))"

lemma lterm_decl_eq_Some_iff:
  "lterm_decl (l, f, ds) = Some (as', B') \<longleftrightarrow>
    (\<exists>as B. ldecl l f = Some (as, B) \<and> as' = lparams l as \<and> B' = (Suc l, B))"
  by (auto split: option.splits)

lemma lterm_decl_SomeE:
  assumes "lterm_decl sh = Some (as', B')"
  obtains l f ds as B where
    "sh = (l, f, ds)" "ldecl l f = Some (as, B)"
    "as' = lparams l as" "B' = (Suc l, B)"
proof -

  obtain l f ds where sh: "sh = (l, f, ds)"
    by (cases sh rule: lterm_decl.cases)

  show thesis
    using assms that
    unfolding sh lterm_decl_eq_Some_iff
    by blast
qed

lemma lbinders_eq: "\<Union> (set_option ` set (map fst (lparams l as))) = lbinders l as"
  unfolding lparams_def lbinders_def
  by force

text \<open>A binder of a declaration is above the level of its symbol.\<close>

lemma lparams_binder_level:
  assumes "ldecl l f = Some (as, B)" "Some y \<in> fst ` set (lparams l as)"
  shows "l < level y"
proof -

  obtain d \<alpha>' A where "(d, \<alpha>', A) \<in> set as" and y: "Some y = map_option (Pair (l + d)) \<alpha>'"
    using assms(2)
    unfolding lparams_def
    by auto

  moreover obtain \<alpha> where "\<alpha>' = Some \<alpha>" and y: "y = (l + d, \<alpha>)"
    using y[symmetric]
    by blast

  ultimately have "0 < d"
    using ldecl_binder_levels[OF assms(1)]
    by blast

  then show ?thesis
    unfolding y
    by simp
qed

text \<open>The terms of every level are typed with their contexts, and the ground terms as the terms
  they stand for.\<close>

sublocale lterm: lterm_typed where
  return = lexpr_return and
  LFun = LFun and
  out = lexpr_out and
  apply_subst = lapply and
  subst_arrow = lterm_subst and
  comp_subst = lcomp and
  id_subst = lid and
  subst_of = "lupdate lid" and
  subst_update = lupdate and
  LGFun = LGFun and
  term_to_ground = lgterm_of_lterm and
  term_from_ground = lterm_of_lgterm and
  type_sort = lterm_type_sort and
  \<F> = "\<lambda>_ _. None" and
  decl = lterm_decl and
  l = l
  for l
proof unfold_locales
  fix sh as' B' i A'
  assume
    decl: "lterm_decl sh = Some (as', B')" and i: "i < length as'" and A': "snd (as' ! i) = Inr A'"

  from decl obtain l f as B where ldecl: "ldecl l f = Some (as, B)" and as': "as' = lparams l as"
    by (elim lterm_decl_SomeE)

  have i_as: "i < length as"
    using i
    unfolding as'
    by (simp add: lparams_def)

  have A'_eq: "A' = (Suc (l + fst (as ! i)), snd (snd (as ! i)))"
    using A' i
    unfolding as'
    by (simp add: lparams_def case_prod_beta)

  have take: "take i (map fst as') = map fst (lparams l (take i as))"
    unfolding as'
    by (simp add: lparams_def take_map)

  show "lterm.all_vars A' \<subseteq> \<Union> (set_option ` set (take i (map fst as')))"
    unfolding take lbinders_eq A'_eq
    using ldecl_arg_vars[OF ldecl i_as] .
next
  fix sh as' B'
  assume "lterm_decl sh = Some (as', B')"

  then obtain l f as B where
    ldecl: "ldecl l f = Some (as, B)" and as': "as' = lparams l as" and B': "B' = (Suc l, B)"
    by (elim lterm_decl_SomeE)

  show "lterm.all_vars B' \<subseteq> \<Union> (set_option ` set (map fst as'))"
    unfolding as' B' lbinders_eq
    using ldecl_result_vars[OF ldecl] .
next
  fix n :: "('f, 'v) lexpr_node" and as' B'
  assume "lterm_decl (lshape n) = Some (as', B')"

  then show "lterm_type_sort (lnode_level n) = Some (level B')"
    by (elim lterm_decl_SomeE) (cases n; simp add: lterm_type_sort_def)
next
  fix k f ds as' B' y A
  assume "lterm_decl (k, f, ds) = Some (as', B')" and y: "(Some y, A) \<in> set as'"

  then obtain as B where ldecl: "ldecl k f = Some (as, B)" and as': "as' = lparams k as"
    unfolding lterm_decl_eq_Some_iff
    by blast

  have "Some y \<in> fst ` set (lparams k as)"
    using y
    unfolding as'
    by force

  then show "level y \<noteq> k"
    using lparams_binder_level[OF ldecl]
    by blast
qed simp_all

text \<open>The typing judgement: on level @{text l}, the term @{text t} has the type @{text \<tau>} one
  level up.\<close>

abbreviation welltyped_on (\<open>_ \<turnstile>\<^bsub>_\<^esub> _ : _\<close> [50, 0, 0, 50] 50) where
  "\<V> \<turnstile>\<^bsub>l\<^esub> t : \<tau> \<equiv> lterm.welltyped \<V> (l, t) (Inr (Suc l, \<tau>))"

lemma welltyped_LVar_iff:
  "lterm.welltyped \<V> (l, LVar x) \<tau>' \<longleftrightarrow>
    (\<exists>\<tau> \<kappa>. \<V> (l, x) = Some (Inr (Suc l, \<tau>)) \<and> \<tau>' = Inr (Suc l, \<tau>) \<and>
      lterm.welltyped \<V> (Suc l, \<tau>) \<kappa> \<and> lterm.is_kind \<kappa>)"
proof -

  have
    "lterm.welltyped \<V> (l, LVar x) \<tau>' \<longleftrightarrow>
      \<V> (l, x) = Some \<tau>' \<and> lterm.fits l \<tau>' \<and>
        (\<forall>\<tau>\<^sub>1. \<tau>' = Inr \<tau>\<^sub>1 \<longrightarrow> (\<exists>\<kappa>. lterm.welltyped \<V> \<tau>\<^sub>1 \<kappa> \<and> lterm.is_kind \<kappa>))"
    unfolding lexpr_return.simps[symmetric] lterm.welltyped_return_iff[OF has_vars_lexpr_out]
    by simp

  then show ?thesis
    by (cases \<tau>') (auto simp: lterm.fits_def lterm_type_sort_def prod_eq_iff)
qed

text \<open>A function application is typed by the declaration of its symbol: the arguments at the
  binders instantiate the parameters, and every argument has its declared type under this
  instantiation.\<close>

lemma welltyped_LFun_iff:
  "lterm.welltyped \<V> (l, LFun f ts) \<tau>' \<longleftrightarrow>
    (\<exists>as B \<sigma>. ldecl l f = Some (as, B) \<and> map fst as = map fst ts \<and>
      list_all2 (\<lambda>(d, \<alpha>, A) (d', t). pred_option (\<lambda>\<alpha>. \<sigma> (l + d, \<alpha>) = t) \<alpha> \<and>
        lterm.welltyped \<V> (l + d, t) (Inr (Suc (l + d), lterm_subst \<sigma> (Suc (l + d)) A))) as ts \<and>
      \<tau>' = Inr (Suc l, lterm_subst \<sigma> (Suc l) B))"
    (is "_ \<longleftrightarrow> ?tf1")
proof (cases \<tau>')
  case (Inl c)

  then show ?thesis
    using lterm.welltyped_fits[of \<V> "(l, LFun f ts)" \<tau>']
    by (auto simp: lterm.fits_def lterm_type_sort_def)
next
  case (Inr b)

  have node: "(l, LFun f ts) = lexpr_Node (LNode l f ts)"
    by simp

  text \<open>Both judgements compare the declaration and the arguments position by position.\<close>

  have args_iff:
    "list_all2 (\<lambda>a t. pred_option (\<lambda>\<alpha>. lapply \<alpha> \<sigma> = t) (fst a)) (lparams l as)
      (largs (LNode l f ts)) \<and>
      list_all2 (\<lambda>t a. lterm.welltyped \<V> t (lterm.type.subst (snd a) \<sigma>))
      (largs (LNode l f ts)) (lparams l as) \<longleftrightarrow>
      list_all2 (\<lambda>(d, \<alpha>, A) (d', t). pred_option (\<lambda>\<alpha>. \<sigma> (l + d, \<alpha>) = t) \<alpha> \<and>
      lterm.welltyped \<V> (l + d, t) (Inr (Suc (l + d), lterm_subst \<sigma> (Suc (l + d)) A))) as ts"
    if "map fst as = map fst ts" for as \<sigma>
  proof -

    have length: "length as = length ts"
      using map_eq_imp_length_eq[OF that] .

    have offset: "fst (ts ! i) = fst (as ! i)" if "i < length as" for i
      using arg_cong[OF \<open>map fst as = map fst ts\<close>, of "\<lambda>ds. ds ! i"] that length
      by simp

    have apfst_eq: "apfst ((+) l) (ts ! i) = (l + fst (as ! i), snd (ts ! i))"
      if "i < length as" for i
      using offset[OF that]
      by (cases "ts ! i") simp

    show ?thesis
      unfolding list_all2_conv_all_nth
      using length offset apfst_eq
      by (auto simp: lparams_def lapply_def case_prod_beta pred_option_def)
  qed

  show ?thesis
  proof
    assume "lterm.welltyped \<V> (l, LFun f ts) \<tau>'"

    then obtain as' B' \<sigma> where
      decl: "lterm_decl (lshape (LNode l f ts)) = Some (as', B')" and
      args:
        "list_all2 (\<lambda>a t. pred_option (\<lambda>\<alpha>. lapply \<alpha> \<sigma> = t) (fst a)) as' (largs (LNode l f ts))" and
      types: "list_all2 (\<lambda>t a. lterm.welltyped \<V> t (lterm.type.subst (snd a) \<sigma>))
        (largs (LNode l f ts)) as'" and
      b: "b = lapply_arrow B' (lterm_subst \<sigma>)"
      unfolding Inr node lterm.welltyped_Node_Inr_iff[OF has_vars_lexpr_out]
      by blast

    obtain as B where
      ldecl: "ldecl l f = Some (as, B)" and as': "as' = lparams l as" and B': "B' = (Suc l, B)"
      using decl
      unfolding lshape.simps lterm_decl_eq_Some_iff
      by blast

    text \<open>The arguments are on the levels of the parameters.\<close>

    have fits: "list_all2 lterm.fits (map ((+) l) (map fst ts)) (map snd as')"
      using lterm.list_all2_fits_shape_sorts[of \<V> "LNode l f ts" \<sigma> "map snd as'"] types
      by (simp add: list_all2_map2)

    have length: "length ts = length as"
      using list_all2_lengthD[OF fits]
      unfolding as' lparams_def
      by simp

    have offsets: "map fst as = map fst ts"
    proof (rule nth_equalityI)

      show "length (map fst as) = length (map fst ts)"
        using length
        by simp
    next
      fix i
      assume "i < length (map fst as)"

      then show "map fst as ! i = map fst ts ! i"
        using list_all2_nthD[OF fits, of i] length
        unfolding as' lparams_def lterm.fits_def
        by (simp add: lterm_type_sort_def case_prod_beta)
    qed

    show ?tf1
    proof (intro exI conjI)

      show "ldecl l f = Some (as, B)"
        by (fact ldecl)

      show "map fst as = map fst ts"
        by (fact offsets)

      show
        "list_all2 (\<lambda>(d, \<alpha>, A) (d', t). pred_option (\<lambda>\<alpha>. \<sigma> (l + d, \<alpha>) = t) \<alpha> \<and>
          lterm.welltyped \<V> (l + d, t) (Inr (Suc (l + d), lterm_subst \<sigma> (Suc (l + d)) A))) as ts"
        using args types args_iff[OF offsets]
        unfolding as'
        by blast

      show "\<tau>' = Inr (Suc l, lterm_subst \<sigma> (Suc l) B)"
        unfolding Inr b B'
        by simp
    qed
  next
    assume ?tf1

    then obtain as B \<sigma> where
      ldecl: "ldecl l f = Some (as, B)" and offsets: "map fst as = map fst ts" and
      args: "list_all2 (\<lambda>(d, \<alpha>, A) (d', t). pred_option (\<lambda>\<alpha>. \<sigma> (l + d, \<alpha>) = t) \<alpha> \<and>
        lterm.welltyped \<V> (l + d, t) (Inr (Suc (l + d), lterm_subst \<sigma> (Suc (l + d)) A))) as ts" and
      \<tau>': "\<tau>' = Inr (Suc l, lterm_subst \<sigma> (Suc l) B)"
      by blast

    have "lterm.welltyped \<V> (lexpr_Node (LNode l f ts)) (Inr (Suc l, lterm_subst \<sigma> (Suc l) B))"
      unfolding lterm.welltyped_Node_Inr_iff[OF has_vars_lexpr_out]
    proof (intro exI conjI)

      show "lterm_decl (lshape (LNode l f ts)) = Some (lparams l as, (Suc l, B))"
        using ldecl
        by simp

      show "\<forall>y. Some y \<in> fst ` set (lparams l as) \<longrightarrow> (\<exists>s. lterm_type_sort s = Some (level y))"
      proof (intro allI impI)
        fix y
        assume "Some y \<in> fst ` set (lparams l as)"

        then have "l < level y"
          by (rule lparams_binder_level[OF ldecl])

        then have "lterm_type_sort (level y - 1) = Some (level y)"
          by (simp add: lterm_type_sort_def)

        then show "\<exists>s. lterm_type_sort s = Some (level y)"
          by blast
      qed

      show
        "list_all2 (\<lambda>a t. pred_option (\<lambda>\<alpha>. lapply \<alpha> \<sigma> = t) (fst a)) (lparams l as)
          (largs (LNode l f ts))" and
        "list_all2 (\<lambda>t a. lterm.welltyped \<V> t (lterm.type.subst (snd a) \<sigma>))
          (largs (LNode l f ts)) (lparams l as)"
        using args args_iff[OF offsets]
        by blast+

      show "(Suc l, lterm_subst \<sigma> (Suc l) B) = lapply_arrow (Suc l, B) (lterm_subst \<sigma>)"
        by simp
    qed

    then show "lterm.welltyped \<V> (l, LFun f ts) \<tau>'"
      unfolding \<tau>'
      by simp
  qed
qed

lemma is_welltyped_LVar_iff:
  "lterm.is_welltyped \<V> (l, LVar x) \<longleftrightarrow>
    (\<exists>\<tau> \<kappa>. \<V> (l, x) = Some (Inr (Suc l, \<tau>)) \<and> lterm.welltyped \<V> (Suc l, \<tau>) \<kappa> \<and>
      lterm.is_kind \<kappa>)"
  using welltyped_LVar_iff[of \<V> l x]
  by auto

text \<open>A kind of the types on level @{text "l + 1"} is a term on level @{text "l + 2"} that types the
  type of a ground term on level @{text l}.\<close>

lemma is_kind_Inr_iff:
  "lterm.is_kind (Inr (Suc (Suc l), K)) \<longleftrightarrow>
    (\<exists>\<tau> t. lterm.is_ground (l, t) \<and> Map.empty \<turnstile>\<^bsub>l\<^esub> t : \<tau> \<and> Map.empty \<turnstile>\<^bsub>Suc l\<^esub> \<tau> : K)"
proof
  assume "lterm.is_kind (Inr (Suc (Suc l), K))"

  then obtain l\<^sub>t t l\<^sub>\<tau> \<tau> where
    "lterm.is_ground (l\<^sub>t, t)" and
    t: "lterm.welltyped Map.empty (l\<^sub>t, t) (Inr (l\<^sub>\<tau>, \<tau>))" and
    \<tau>: "lterm.welltyped Map.empty (l\<^sub>\<tau>, \<tau>) (Inr (Suc (Suc l), K))"
    unfolding lterm.is_kind_def split_paired_Ex
    by auto

  have "l\<^sub>\<tau> = Suc l"
    using lterm.welltyped_fits[OF \<tau>]
    by (simp add: lterm.fits_def lterm_type_sort_def)

  moreover have "l\<^sub>t = l"
    using lterm.welltyped_fits[OF t] \<open>l\<^sub>\<tau> = Suc l\<close>
    by (simp add: lterm.fits_def lterm_type_sort_def)

  ultimately show
    "\<exists>\<tau> t. lterm.is_ground (l, t) \<and> Map.empty \<turnstile>\<^bsub>l\<^esub> t : \<tau> \<and> Map.empty \<turnstile>\<^bsub>Suc l\<^esub> \<tau> : K"
    using \<open>lterm.is_ground (l\<^sub>t, t)\<close> t \<tau>
    by blast
next
  assume "\<exists>\<tau> t. lterm.is_ground (l, t) \<and> Map.empty \<turnstile>\<^bsub>l\<^esub> t : \<tau> \<and> Map.empty \<turnstile>\<^bsub>Suc l\<^esub> \<tau> : K"

  then show "lterm.is_kind (Inr (Suc (Suc l), K))"
    unfolding lterm.is_kind_def
    by blast
qed

lemma is_welltyped_LFun_iff:
  "lterm.is_welltyped \<V> (l, LFun f ts) \<longleftrightarrow>
    (\<exists>as B \<sigma>. ldecl l f = Some (as, B) \<and> map fst as = map fst ts \<and>
      list_all2 (\<lambda>(d, \<alpha>, A) (d', t). pred_option (\<lambda>\<alpha>. \<sigma> (l + d, \<alpha>) = t) \<alpha> \<and>
        lterm.welltyped \<V> (l + d, t) (Inr (Suc (l + d), lterm_subst \<sigma> (Suc (l + d)) A))) as ts)"
  using welltyped_LFun_iff[of \<V> l f ts]
  by auto

text \<open>The instantiation is the one by the arguments at the binders.\<close>

lemma welltyped_LFun_inst_iff:
  "lterm.welltyped \<V> (l, LFun f ts) \<tau>' \<longleftrightarrow>
    (\<exists>as B. ldecl l f = Some (as, B) \<and> map fst as = map fst ts \<and>
      list_all2 (\<lambda>(d, \<alpha>, A) (d', t). pred_option (\<lambda>\<alpha>. linst l as ts (l + d, \<alpha>) = t) \<alpha> \<and>
        lterm.welltyped \<V> (l + d, t)
          (Inr (Suc (l + d), lterm_subst (linst l as ts) (Suc (l + d)) A))) as ts \<and>
      \<tau>' = Inr (Suc l, lterm_subst (linst l as ts) (Suc l) B))"
  (is "_ \<longleftrightarrow> ?inst")
proof
  assume "lterm.welltyped \<V> (l, LFun f ts) \<tau>'"

  then obtain as B \<sigma> where
    ldecl: "ldecl l f = Some (as, B)" and offsets: "map fst as = map fst ts" and
    args: "list_all2 (\<lambda>(d, \<alpha>, A) (d', t). pred_option (\<lambda>\<alpha>. \<sigma> (l + d, \<alpha>) = t) \<alpha> \<and>
      lterm.welltyped \<V> (l + d, t) (Inr (Suc (l + d), lterm_subst \<sigma> (Suc (l + d)) A))) as ts" and
    \<tau>': "\<tau>' = Inr (Suc l, lterm_subst \<sigma> (Suc l) B)"
    unfolding welltyped_LFun_iff
    by blast

  have binders: "list_all2 (\<lambda>(d, \<alpha>, A) (d', t). pred_option (\<lambda>\<alpha>. \<sigma> (l + d, \<alpha>) = t) \<alpha>) as ts"
    using args
    by (rule list.rel_mono_strong) auto

  have inst: "linst l as ts x = \<sigma> x" if "x \<in> lbinders l as" for x
    using that linst_binder[OF binders]
    unfolding lbinders_def
    by auto

  have subst: "lterm_subst (linst l as ts) k A = lterm_subst \<sigma> k A"
    if "lterm.all_vars (k, A) \<subseteq> lbinders l as" for k A
    using that inst
    by (intro lterm_subst_cong) auto

  have arg_vars: "lterm.all_vars (Suc (l + d), A) \<subseteq> lbinders l as" if mem: "(d, \<alpha>, A) \<in> set as"
    for d \<alpha> A
  proof -

    obtain i where i: "i < length as" and a: "as ! i = (d, \<alpha>, A)"
      using mem
      unfolding in_set_conv_nth
      by blast

    have "lterm.all_vars (Suc (l + d), A) \<subseteq> lbinders l (take i as)"
      using ldecl_arg_vars[OF ldecl i]
      unfolding a
      by simp

    moreover have "lbinders l (take i as) \<subseteq> lbinders l as"
      using set_take_subset[of i as]
      unfolding lbinders_def
      by blast

    ultimately show ?thesis
      by blast
  qed

  have binder_inst: "pred_option (\<lambda>\<alpha>. linst l as ts (l + d, \<alpha>) = u) \<alpha>"
    if "(d, \<alpha>, A) \<in> set as" and "pred_option (\<lambda>\<alpha>. \<sigma> (l + d, \<alpha>) = u) \<alpha>" for d \<alpha> A u
  proof (cases \<alpha>)
    case (Some \<beta>)

    have "(l + d, \<beta>) \<in> lbinders l as"
      using that(1)
      unfolding Some lbinders_def
      by blast

    then show ?thesis
      using that(2) inst
      unfolding Some
      by simp
  qed simp

  have arg_type:
    "lterm.welltyped \<V> (l + d, u) (Inr (Suc (l + d), lterm_subst (linst l as ts) (Suc (l + d)) A))"
    if "(d, \<alpha>, A) \<in> set as" and
      "lterm.welltyped \<V> (l + d, u) (Inr (Suc (l + d), lterm_subst \<sigma> (Suc (l + d)) A))"
    for d \<alpha> A u
    using that(2) subst[OF arg_vars[OF that(1)]]
    by simp

  show ?inst
  proof (intro exI conjI)

    show "ldecl l f = Some (as, B)"
      by (fact ldecl)

    show "map fst as = map fst ts"
      by (fact offsets)

    show
      "list_all2 (\<lambda>(d, \<alpha>, A) (d', t). pred_option (\<lambda>\<alpha>. linst l as ts (l + d, \<alpha>) = t) \<alpha> \<and>
        lterm.welltyped \<V> (l + d, t)
          (Inr (Suc (l + d), lterm_subst (linst l as ts) (Suc (l + d)) A))) as ts"
      using args
      by (rule list.rel_mono_strong) (auto intro: binder_inst arg_type)

    show "\<tau>' = Inr (Suc l, lterm_subst (linst l as ts) (Suc l) B)"
      using ldecl_result_vars[OF ldecl]
      unfolding \<tau>'
      by (simp add: subst)
  qed
next
  assume ?inst

  then show "lterm.welltyped \<V> (l, LFun f ts) \<tau>'"
    unfolding welltyped_LFun_iff
    by blast
qed

lemma is_welltyped_LFun_inst_iff:
  "lterm.is_welltyped \<V> (l, LFun f ts) \<longleftrightarrow>
    (\<exists>as B. ldecl l f = Some (as, B) \<and> map fst as = map fst ts \<and>
      list_all2 (\<lambda>(d, \<alpha>, A) (d', t). pred_option (\<lambda>\<alpha>. linst l as ts (l + d, \<alpha>) = t) \<alpha> \<and>
        lterm.welltyped \<V> (l + d, t)
          (Inr (Suc (l + d), lterm_subst (linst l as ts) (Suc (l + d)) A))) as ts)"
  using welltyped_LFun_inst_iff[of \<V> l f ts]
  by simp

text \<open>The types of a level are on the next level, so a type decides the sort, and the nodes
  realize the signature.\<close>

sublocale_ext lterm: sorted_free_term_pi_sort_deciding_type_system
  via lterm: sorted_free_term_pi_type_system
  by unfold_locales (simp add: lterm_type_sort_def)

end

text \<open>With infinitely many variables, the terms of level @{text 0} are renamed apart. Only this
  extension asks for infinitely many variables, so the typing itself holds for every type of
  variables.\<close>

locale lterm_tf1_infinite_type_system =
  lterm_tf1_type_system where ldecl = ldecl
  for ldecl ::
    "nat \<Rightarrow> 'f \<Rightarrow> ((nat \<times> ('v :: infinite) option \<times> ('f, 'v) lterm) list \<times> ('f, 'v) lterm) option"
begin

sublocale lterm: lterm_typed_substitution where
  return = lexpr_return and
  LFun = LFun and
  out = lexpr_out and
  apply_subst = lapply and
  subst_arrow = lterm_subst and
  comp_subst = lcomp and
  id_subst = lid and
  subst_of = "lupdate lid" and
  subst_update = lupdate and
  LGFun = LGFun and
  term_to_ground = lgterm_of_lterm and
  term_from_ground = lterm_of_lgterm and
  \<F> = "\<lambda>_ _. None" and
  decl = lterm_decl
  by unfold_locales

end

text \<open>A levelled signature is welltyped if the result type of every declaration is welltyped when
  its parameters have their types.\<close>

locale lterm_tf1_welltyped_signature =
  lterm_tf1_type_system +
  assumes ldecl_welltyped:
    "\<And>l f as B. ldecl l f = Some (as, B) \<Longrightarrow>
      lterm.is_welltyped (map_of (lparams l as) \<circ> Some) (Suc l, B)"
begin

sublocale_ext lterm: sorted_free_term_pi_welltyped_signature
  via lterm: sorted_free_term_pi_type_system
proof unfold_locales
  fix sh as' B'
  assume "lterm_decl sh = Some (as', B')"

  then show "lterm.is_welltyped (map_of as' \<circ> Some) B'"
    using ldecl_welltyped
    by (elim lterm_decl_SomeE) simp
qed

sublocale_ext lterm: sorted_free_term_ranked_signature where rank = id
  via lterm: sorted_free_term_welltyped_declarations, lterm: sorted_free_term_unification
proof unfold_locales
  fix s s'
  assume "lterm_type_sort s = Some s'"

  then show "id s < id s'"
    by (simp add: lterm_type_sort_def)
next
  fix n :: "('f, 'v) lexpr_node" and t
  assume "t \<in> lnode_to_set n"

  then show "id (lnode_level n) \<le> id (level t)"
    by (cases n) (auto simp: lnode_to_set_def)
qed

end

text \<open>If every ground well-kinded type at level @{term "Suc l"} has a ground welltyped term at
  level @{term l}, every variable of a ground type has a ground instance of its type.\<close>

locale lterm_tf1_inhabited_type_system =
  lterm_tf1_type_system +
  assumes types_have_ground_terms:
    "\<And>\<V> l \<tau> K. lterm.is_ground (Suc l, \<tau>) \<Longrightarrow> \<V> \<turnstile>\<^bsub>Suc l\<^esub> \<tau> : K \<Longrightarrow>
      lterm.is_kind (Inr (Suc (Suc l), K)) \<Longrightarrow> \<exists>t. lterm.is_ground (l, t) \<and> \<V> \<turnstile>\<^bsub>l\<^esub> t : \<tau>"
begin

sublocale_ext lterm: sorted_free_term_pi_inhabited_type_system where
  type_sort = lterm_type_sort and \<F> = "\<lambda>_ _. None" and decl = lterm_decl
  via registered rigid_sorted_free_term, sorted_free_term_update, shaped_node_functor
proof unfold_locales
  fix \<V> and x :: "'v lvar" and \<kappa>
  assume "lterm_type_sort (level x) = None"

  then show "\<exists>\<tau>. lterm.is_ground \<tau> \<and> level \<tau> = level x \<and> lterm.welltyped \<V> \<tau> (Inl \<kappa>)"
    by (simp add: lterm_type_sort_def)
next
  fix \<V> and x :: "'v lvar" and \<tau> \<kappa>
  assume
    sort: "lterm_type_sort (level x) = Some (level \<tau>)" and
    ground: "lterm.is_ground \<tau>" and
    \<tau>: "lterm.welltyped \<V> \<tau> \<kappa>" and
    \<kappa>: "lterm.is_kind \<kappa>"

  obtain l y where x: "x = (l, y)"
    by (cases x)

  obtain \<tau>' where \<tau>_eq: "\<tau> = (Suc l, \<tau>')"
    using sort
    unfolding x
    by (cases \<tau>) (simp add: lterm_type_sort_def)

  obtain K where \<kappa>_eq: "\<kappa> = Inr (Suc (Suc l), K)"
    using lterm.welltyped_fits[OF \<tau>]
    unfolding \<tau>_eq
    by (cases \<kappa>) (auto simp: lterm.fits_def lterm_type_sort_def prod_eq_iff)

  obtain t where "lterm.is_ground (l, t)" "\<V> \<turnstile>\<^bsub>l\<^esub> t : \<tau>'"
    using types_have_ground_terms[of l \<tau>' \<V> K] ground \<tau> \<kappa>
    unfolding \<tau>_eq \<kappa>_eq
    by blast

  then show "\<exists>t. lterm.is_ground t \<and> level t = level x \<and> lterm.welltyped \<V> t (Inr \<tau>)"
    unfolding x \<tau>_eq
    by (intro exI[of _ "(l, t)"]) simp
qed

end

end
