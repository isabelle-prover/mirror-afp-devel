theory Metalogic_Nonground_Term_Type_System
  imports
    Metalogic_Nonground_Term
    Sorted_Free_Term.Sorted_Free_Term_Typed_Unification
    Sorted_Free_Term.Sorted_Free_Term_Typed_Substitution
    Metalogic_ProofChecker.Theory
begin


section \<open>Free-term typing for Metalogic terms and types\<close>

datatype ml_kind = Star

text \<open>Types of \<^theory>\<open>Metalogic_ProofChecker.Core\<close> have the constant kind @{const Star}, and terms are
  typed by their \<^typ>\<open>Core.typ\<close>. Using a dedicated datatype rather than \<^typ>\<open>unit\<close> prevents the simplifier
  from rewriting the identity on kinds inside the type substitution.\<close>

interpretation ml: sorted_free_term_types where
  apply_arrow = ml_apply_arrow and id_arrow = ml_id_arrow and comp_arrow = ml_comp_arrow and
  node_to_set = ml_node_to_set and map_node = ml_node_map and
  term_sort = ml_expr_sort and node_sort = ml_node_sort and
  return = ml_return and Node = ml_Node and out = ml_out and var_sort = ml_var_sort and
  subst_arrow = ml_subst_term and
  apply_subst = ml_apply and comp_subst = ml_comp and id_subst = ml_id and
  node_shape = ml_node_shape and node_args = ml_args
  by unfold_locales

fun ml_sig ::
  "Core.signature \<Rightarrow> ml_shape \<Rightarrow>
    (ml_var option list \<times> (ml_kind + ml_expr) list \<times> (ml_kind + ml_expr)) set" where
  "ml_sig \<Sigma> (ML_Ty_Shape \<kappa> n) =
    (if Core.type_arity \<Sigma> \<kappa> = Some n
     then {(replicate n None, replicate n (Inl Star), Inl Star)}
     else {})"
| "ml_sig \<Sigma> (ML_Tv_Shape _ S) =
    (if wf_sort (subclass (osig \<Sigma>)) S then {([], [], Inl Star)} else {})"
| "ml_sig \<Sigma> (ML_Ct_Shape _ s T) =
    (case const_type \<Sigma> s of
       None \<Rightarrow> {}
     | Some ty \<Rightarrow>
         if wf_type \<Sigma> T \<and> tinstT T ty then {([], [], Inr (Inl T))} else {})"
| "ml_sig \<Sigma> (ML_Bv_Shape Ts i) =
    (if i < length Ts \<and> wf_type \<Sigma> (Ts ! i)
     then {([], [], Inr (Inl (Ts ! i)))}
     else {})"
| "ml_sig \<Sigma> (ML_Abs_Shape _ T) =
    (if wf_type \<Sigma> T
     then {([None], [Inr (Inl T')], Inr (Inl (T \<rightarrow> T'))) | T'. wf_type \<Sigma> (T \<rightarrow> T')}
     else {})"
| "ml_sig \<Sigma> (ML_App_Shape _) =
    {([None, None], [Inr (Inl (U \<rightarrow> T)), Inr (Inl U)], Inr (Inl T)) | U T. wf_type \<Sigma> T}"

text \<open>Each free variable @{term "Fv v T"} carries its own type @{term T}, so the canonical variable
  type environment simply reads that type off the variable; well-formedness of @{term T} is enforced
  by the @{thm [source] sorted_free_term_type_system.welltyped.return} rule.\<close>

fun ml_env :: "ml_var \<rightharpoonup> ml_kind + ml_expr" where
  "ml_env (_, _, T) = Some (Inr (Inl T))"

locale metalogic_type_system =
  fixes \<Sigma> :: Core.signature
begin

sublocale ml: sorted_free_term_type_system where
  apply_arrow = ml_apply_arrow and id_arrow = ml_id_arrow and comp_arrow = ml_comp_arrow and
  node_to_set = ml_node_to_set and map_node = ml_node_map and
  term_sort = ml_expr_sort and node_sort = ml_node_sort and
  return = ml_return and Node = ml_Node and out = ml_out and var_sort = ml_var_sort and
  subst_arrow = ml_subst_term and
  apply_subst = ml_apply and comp_subst = ml_comp and id_subst = ml_id and
  node_shape = ml_node_shape and node_args = ml_args and
  type_sort = ml_type_sort and sig = "ml_sig \<Sigma>"
proof unfold_locales
  fix sh xs As B i
  assume "(xs, As, B) \<in> ml_sig \<Sigma> sh" "i < length As"

  then show "ml.type.vars (As ! i) \<subseteq> \<Union> (set_option ` set (take i xs))"
    by (cases sh) (auto simp: nth_Cons split: if_splits option.splits nat.splits)
next
  fix sh xs As B
  assume "(xs, As, B) \<in> ml_sig \<Sigma> sh"

  then show "ml.type.vars B \<subseteq> \<Union> (set_option ` set xs)"
    by (cases sh) (auto split: if_splits option.splits)
next
  fix n :: ml_expr_node and xs As B
  assume "(xs, As, B) \<in> ml_sig \<Sigma> (ml_node_shape n)"

  then show
    "case B of
      Inl _ \<Rightarrow> ml_type_sort (ml_node_sort n) = None
      | Inr \<tau> \<Rightarrow> ml_type_sort (ml_node_sort n) = Some (ml_expr_sort \<tau>)"
    by (cases n) (auto split: if_splits option.splits)
next
  fix sh xs As B xs' As' B' \<sigma> \<sigma>' ts
  assume
    "(xs, As, B) \<in> ml_sig \<Sigma> sh" "(xs', As', B') \<in> ml_sig \<Sigma> sh"
    "(xs, As, B) \<noteq> (xs', As', B')"
    "map (\<lambda>A. ml.type.subst A \<sigma>) As = map (\<lambda>A. ml.type.subst A \<sigma>') As'"

  then show "list_all ml.type.is_ground As \<and> ml.type.is_ground B \<and> B = B'"
    by (cases sh) (auto split: if_splits option.splits)
qed

sublocale ml: sorted_free_term_typed_update where
  apply_arrow = ml_apply_arrow and id_arrow = ml_id_arrow and comp_arrow = ml_comp_arrow and
  node_to_set = ml_node_to_set and map_node = ml_node_map and
  term_sort = ml_expr_sort and node_sort = ml_node_sort and
  return = ml_return and Node = ml_Node and out = ml_out and var_sort = ml_var_sort and
  subst_arrow = ml_subst_term and
  apply_subst = ml_apply and comp_subst = ml_comp and id_subst = ml_id and
  node_shape = ml_node_shape and node_args = ml_args and
  subst_update = ml_update and
  type_sort = ml_type_sort and sig = "ml_sig \<Sigma>"
  by unfold_locales

lemma declares_iff:
  "ml.declares n \<tau>s \<tau> \<longleftrightarrow>
    (replicate (length (ml_args n)) None, \<tau>s, \<tau>) \<in> ml_sig \<Sigma> (ml_node_shape n)"
proof
  assume "ml.declares n \<tau>s \<tau>"

  then show "(replicate (length (ml_args n)) None, \<tau>s, \<tau>) \<in> ml_sig \<Sigma> (ml_node_shape n)"
    unfolding ml.declares_def
    by (cases n) (auto split: if_splits option.splits)
next
  assume "(replicate (length (ml_args n)) None, \<tau>s, \<tau>) \<in> ml_sig \<Sigma> (ml_node_shape n)"

  then show "ml.declares n \<tau>s \<tau>"
    unfolding ml.declares_def
    by (intro exI[of _ "replicate (length (ml_args n)) None"] exI[of _ \<tau>s] exI[of _ \<tau>]
        exI[of _ ml_id])
      (auto simp: list_all2_conv_all_nth)
qed

lemma welltyped_type_iff:
  "ml.welltyped \<V> (Inl T) \<kappa> \<longleftrightarrow> \<kappa> = Inl Star \<and> wf_type \<Sigma> T"
proof (induction T arbitrary: \<kappa>)
  case (Ty c Ts)

  then show ?case
    using ml.welltyped_Node_iff[of \<V> "ML_Ty_Node c Ts" \<kappa>]
    by (auto simp: declares_iff list_all2_conv_all_nth all_set_conv_all_nth list_all_iff
        split: if_splits option.splits)
next
  case (Tv v S)

  show ?case
    using ml.welltyped_Node_iff[of \<V> "ML_Tv_Node v S" \<kappa>]
    by (auto simp: declares_iff split: if_splits)
qed

lemma is_welltyped_type_iff:
  "ml.is_welltyped \<V> (Inl T) \<longleftrightarrow> wf_type \<Sigma> T"
  by (simp add: welltyped_type_iff)

sublocale ml: sorted_free_term_welltyped_signature where
  apply_arrow = ml_apply_arrow and id_arrow = ml_id_arrow and comp_arrow = ml_comp_arrow and
  node_to_set = ml_node_to_set and map_node = ml_node_map and
  term_sort = ml_expr_sort and node_sort = ml_node_sort and
  return = ml_return and Node = ml_Node and out = ml_out and var_sort = ml_var_sort and
  subst_arrow = ml_subst_term and
  apply_subst = ml_apply and comp_subst = ml_comp and id_subst = ml_id and
  node_shape = ml_node_shape and node_args = ml_args and
  subst_of = "ml_update ml_id" and
  type_sort = ml_type_sort and sig = "ml_sig \<Sigma>"
proof unfold_locales
  fix sh xs As b
  assume "(xs, As, Inr b) \<in> ml_sig \<Sigma> sh"

  then show "ml.is_welltyped (map_of (zip xs As) \<circ> Some) b"
    by (cases sh) (auto simp: is_welltyped_type_iff split: if_splits option.splits)
next

  show "wfp (\<lambda>s' s. ml_type_sort s = Some s')"
    by (rule wfp_ml_type_sort)
qed


subsection \<open>Equivalence with the Metalogic type system\<close>

lemma welltyped_Ct_iff:
  "ml.welltyped \<V> (Inr (Ts, Ct s T)) \<tau> \<longleftrightarrow> \<tau> = Inr (Inl T) \<and> wf_term \<Sigma> (Ct s T)"
  using ml.welltyped_Node_iff[of \<V> "ML_Ct_Node Ts s T" \<tau>]
  by (auto simp: declares_iff split: option.splits if_splits)

lemma welltyped_Fv_iff:
  "ml.welltyped ml_env (Inr (Ts, Fv v T)) \<tau> \<longleftrightarrow> \<tau> = Inr (Inl T) \<and> wf_term \<Sigma> (Fv v T)"
  using ml.welltyped_return_iff[OF has_vars_ml_out, of ml_env "(Ts, v, T)" \<tau>]
  by (auto simp: ml.fits_def welltyped_type_iff)

lemma welltyped_Bv_iff:
  "ml.welltyped \<V> (Inr (Ts, Bv i)) \<tau> \<longleftrightarrow>
    i < length Ts \<and> wf_type \<Sigma> (Ts ! i) \<and> \<tau> = Inr (Inl (Ts ! i))"
  using ml.welltyped_Node_iff[of \<V> "ML_Bv_Node Ts i" \<tau>]
  by (auto simp: declares_iff split: if_splits)

lemma welltyped_Abs_iff:
  "ml.welltyped \<V> (Inr (Ts, Abs T t)) \<tau> \<longleftrightarrow>
    (\<exists>T'. wf_type \<Sigma> T \<and> wf_type \<Sigma> (T \<rightarrow> T') \<and>
      ml.welltyped \<V> (Inr (T # Ts, t)) (Inr (Inl T')) \<and> \<tau> = Inr (Inl (T \<rightarrow> T')))"
  using ml.welltyped_Node_iff[of \<V> "ML_Abs_Node Ts T t" \<tau>]
  by (auto simp: declares_iff split: if_splits)

lemma welltyped_App_iff:
  "ml.welltyped \<V> (Inr (Ts, t $ u)) \<tau> \<longleftrightarrow>
    (\<exists>U T. wf_type \<Sigma> T \<and>
      ml.welltyped \<V> (Inr (Ts, t)) (Inr (Inl (U \<rightarrow> T))) \<and>
      ml.welltyped \<V> (Inr (Ts, u)) (Inr (Inl U)) \<and>
      \<tau> = Inr (Inl T))"
  using ml.welltyped_Node_iff[of \<V> "ML_App_Node Ts t u" \<tau>]
  by (auto simp: declares_iff list_all2_Cons1)

theorem welltyped_term_iff:
  assumes fun_arity: "Core.type_arity \<Sigma> STR ''fun'' = Some 2"
    and Ts: "list_all (wf_type \<Sigma>) Ts"
  shows
    "ml.welltyped ml_env (Inr (Ts, t)) \<tau> \<longleftrightarrow>
      (\<exists>T. \<tau> = Inr (Inl T) \<and> wf_term \<Sigma> t \<and> has_typ1 Ts t T)"
  using Ts
proof (induction t arbitrary: Ts \<tau>)
  case (Ct s T)

  show ?case
    by (auto simp: welltyped_Ct_iff)
next
  case (Fv v T)

  show ?case
    by (auto simp: welltyped_Fv_iff)
next
  case (Bv i)

  then show ?case
    by (auto simp: welltyped_Bv_iff list_all_length)
next
  case (Abs T t)

  show ?case
  proof
    assume "ml.welltyped ml_env (Inr (Ts, Abs T t)) \<tau>"

    then show "\<exists>U. \<tau> = Inr (Inl U) \<and> wf_term \<Sigma> (Abs T t) \<and> has_typ1 Ts (Abs T t) U"
      using Abs.prems Abs.IH
      by (auto simp: welltyped_Abs_iff intro: has_typ1.intros)
  next
    assume "\<exists>U. \<tau> = Inr (Inl U) \<and> wf_term \<Sigma> (Abs T t) \<and> has_typ1 Ts (Abs T t) U"

    then obtain T' where
      "\<tau> = Inr (Inl (T \<rightarrow> T'))" "wf_type \<Sigma> T" "wf_term \<Sigma> t"
      "has_typ1 (T # Ts) t T'"
      by (auto simp: bind_eq_Some_conv)

    then have
      t: "ml.welltyped ml_env (Inr (T # Ts, t)) (Inr (Inl T'))" and
      "wf_type \<Sigma> T" "\<tau> = Inr (Inl (T \<rightarrow> T'))"
      using Abs.prems Abs.IH[of "T # Ts" "Inr (Inl T')"]
      by simp_all

    then show "ml.welltyped ml_env (Inr (Ts, Abs T t)) \<tau>"
      using ml.welltyped_type[OF t] fun_arity
      by (auto simp: welltyped_Abs_iff is_welltyped_type_iff)
  qed
next
  case (App t u)

  show ?case
  proof
    assume "ml.welltyped ml_env (Inr (Ts, t $ u)) \<tau>"

    then show "\<exists>T. \<tau> = Inr (Inl T) \<and> wf_term \<Sigma> (t $ u) \<and> has_typ1 Ts (t $ u) T"
      using App.IH[OF App.prems]
      by (auto simp: welltyped_App_iff intro: has_typ1.intros)
  next
    assume "\<exists>T. \<tau> = Inr (Inl T) \<and> wf_term \<Sigma> (t $ u) \<and> has_typ1 Ts (t $ u) T"

    then obtain U T where
      "\<tau> = Inr (Inl T)" "wf_term \<Sigma> t" "wf_term \<Sigma> u"
      "has_typ1 Ts t (U \<rightarrow> T)" "has_typ1 Ts u U"
      by (auto simp del: typ_of1.simps(5) dest: typ_of1_split_App)

    then have
      t: "ml.welltyped ml_env (Inr (Ts, t)) (Inr (Inl (U \<rightarrow> T)))" and
      u: "ml.welltyped ml_env (Inr (Ts, u)) (Inr (Inl U))" and
      "\<tau> = Inr (Inl T)"
      using App.IH[OF App.prems]
      by simp_all

    then show "ml.welltyped ml_env (Inr (Ts, t $ u)) \<tau>"
      using ml.welltyped_type[OF t]
      by (auto simp: welltyped_App_iff is_welltyped_type_iff split: option.splits)
  qed
qed

corollary welltyped_closed_term_iff:
  assumes "is_std_sig \<Sigma>"
  shows "ml.welltyped ml_env (Inr ([], t)) (Inr (Inl T)) \<longleftrightarrow> wf_term \<Sigma> t \<and> has_typ t T"
  using assms welltyped_term_iff[of "[]" t "Inr (Inl T)"]
  by (cases \<Sigma>) (simp add: typ_of_def)

corollary is_welltyped_closed_term_iff:
  assumes "is_std_sig \<Sigma>"
  shows "ml.is_welltyped ml_env (Inr ([], t)) \<longleftrightarrow> wt_term \<Sigma> t"
  using assms welltyped_term_iff[of "[]" t]
  by (cases \<Sigma>) (auto simp: wt_term_def typ_of_def)

lemma type_preserving_on_iff:
  assumes fun_arity: "Core.type_arity \<Sigma> STR ''fun'' = Some 2"
    and X: "\<forall>(Ts, v, T) \<in> X. list_all (wf_type \<Sigma>) Ts"
  shows
    "ml.type_preserving_on X ml_env ml_env \<sigma> \<longleftrightarrow>
      (\<forall>(Ts, v, T) \<in> X. wf_type \<Sigma> T \<longrightarrow> wf_term \<Sigma> (\<sigma> (Ts, v, T)) \<and> has_typ1 Ts (\<sigma> (Ts, v, T)) T)"
  using X
  by (fastforce simp: welltyped_Fv_iff welltyped_term_iff[OF fun_arity] split: prod.splits)

end

text \<open>For a well-formed theory, the free-term typing judgements coincide with @{const typ_ok} and
  @{const term_ok}.\<close>

context
  fixes \<Theta> :: Core.theory
  assumes wf_\<Theta>: "wf_theory \<Theta>"
begin

interpretation metalogic_type_system "sig \<Theta>" .

corollary welltyped_iff_typ_ok:
  "ml.welltyped \<V> (Inl T) (Inl Star) \<longleftrightarrow> typ_ok \<Theta> T"
  by (simp add: welltyped_type_iff)

corollary welltyped_iff_has_typ:
  "ml.welltyped ml_env (Inr ([], t)) (Inr (Inl T)) \<longleftrightarrow> wf_term (sig \<Theta>) t \<and> has_typ t T"
  using welltyped_closed_term_iff[OF wf_theory_imp_is_std_sig[OF wf_\<Theta>]] .

corollary is_welltyped_iff_term_ok:
  "ml.is_welltyped ml_env (Inr ([], t)) \<longleftrightarrow> term_ok \<Theta> t"
  using is_welltyped_closed_term_iff[OF wf_theory_imp_is_std_sig[OF wf_\<Theta>]]
  by simp

end

end
