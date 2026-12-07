theory Typed_Substitution_First_Order_Term
  imports
    Abstract_Substitution.Typed_Substitution
    Substitution_First_Order_Term
    Sorted_Terms.Sorted_Terms
begin


section \<open>Typed substitutions for sorted first order terms\<close>

abbreviation welltyped :: "('f, 'ty) ssig \<Rightarrow> ('v \<rightharpoonup> 'ty) \<Rightarrow> ('f, 'v) term \<Rightarrow> 'ty \<Rightarrow> bool" where
  "welltyped \<F> \<V> t \<tau> \<equiv> t : \<tau> in \<T>(\<F>, \<V>)"

global_interpretation "term": base_typed_substitution where
  comp_subst = "(\<circ>\<^sub>s)" and id_subst = Var and subst = "(\<cdot>)" and vars = vars_term and
  apply_subst = apply_subst and is_ground = is_ground and type_subst = const and
  type_vars = "const {}" and type_is_ground = "const True" and welltyped = "welltyped \<F>"
  for \<F> :: "('f, 'ty) ssig"
  by (unfold_locales, rule right_uniqueI) (simp add: has_same_type)

text \<open>Sorts contain no variables, so a set of variables is its own dependency closure.\<close>

lemmas term_dependency_closure [simp] = term.dependency_closure_if_no_type_vars[OF const.simps]

text \<open>Sorted terms keep their sort under substitutions that keep the sorts of their variables, if
  all their variables are in scope.\<close>

lemma welltyped_subst_iff:
  assumes
    scope: "\<forall>x \<in> vars t. \<exists>\<tau>. welltyped \<F> \<V> (Var x) \<tau>" and
    \<sigma>: "term.type_preserving_on \<F> (vars t) \<V> \<V>' \<sigma>"
  shows "welltyped \<F> \<V>' (t \<cdot> \<sigma>) \<tau> \<longleftrightarrow> welltyped \<F> \<V> t \<tau>"
proof (rule subst_hastype_iff_vars)

  show "\<forall>x \<in> vars t. \<forall>\<tau>'. \<sigma> x : \<tau>' in \<T>(\<F>, \<V>') \<longleftrightarrow> x : \<tau>' in \<V>"
  proof (intro ballI allI)
    fix x \<tau>'
    assume x: "x \<in> vars t"

    obtain \<tau>\<^sub>x where \<tau>\<^sub>x: "\<V> x = Some \<tau>\<^sub>x"
      using scope x
      by (auto simp: hastype_def)

    have "\<sigma> x : \<tau>\<^sub>x in \<T>(\<F>, \<V>')"
      using \<sigma> x \<tau>\<^sub>x
      by (simp add: hastype_def)

    then show "\<sigma> x : \<tau>' in \<T>(\<F>, \<V>') \<longleftrightarrow> x : \<tau>' in \<V>"
      using \<tau>\<^sub>x
      by (simp add: has_same_type hastype_def)
  qed
qed

locale typed_term_properties =
  base_typed_substitution +
  generic_base_typed_subst_stability_strong where
    type_preserving_on_dependencies = type_preserving_on_dependencies and
    type_subst_env = type_subst_env +
  welltyped_id_subst +
  base_welltyped_vars +
  acyclic_dependencies +
  finite_dependency_closure +
  base_welltyped_weakening +
  type_vars_subset

global_interpretation "term": typed_term_properties where
  comp_subst = "(\<circ>\<^sub>s)" and id_subst = "Var :: 'v \<Rightarrow> ('f, 'v) term" and
  subst = "(\<cdot>)" and vars = vars_term and apply_subst = apply_subst and is_ground = is_ground and
  type_subst = const and type_vars = "const {}" and type_is_ground = "const True" and
  welltyped = "welltyped \<F>"
  for \<F> :: "('f, 'ty) ssig"
proof (unfold_locales, unfold term_dependency_closure)
  fix \<V> \<V>' :: "'v \<rightharpoonup> 'ty" and t :: "('f, 'v) term" and \<sigma> :: "('f, 'v) subst"
  assume
    "(\<forall>x \<in> vars t. \<exists>\<tau>. welltyped \<F> \<V> (Var x) \<tau>) \<and> term.type_preserving_on \<F> (vars t) \<V> \<V>' \<sigma>"

  then have "welltyped \<F> \<V>' (t \<cdot> \<sigma>) \<tau> \<longleftrightarrow> welltyped \<F> \<V> t \<tau>" for \<tau>
    by (simp add: welltyped_subst_iff)

  then show "term.type_of \<F> \<V>' (t \<cdot> \<sigma>) = map_option (\<lambda>\<tau>. const \<tau> \<sigma>) (term.type_of \<F> \<V> t)"
    by (simp add: term.type_of_def option.map_ident)
next
  fix \<V> :: "'v \<rightharpoonup> 'ty" and x \<tau>
  assume "\<exists>t. vars t \<noteq> {}" "welltyped \<F> \<V> (Var x) \<tau>"

  then show "\<V> x = Some \<tau>"
    by (simp add: hastype_def)
next
  fix \<V> :: "'v \<rightharpoonup> 'ty" and t :: "('f, 'v) term" and \<tau> x
  assume "welltyped \<F> \<V> t \<tau>" "x \<in> vars t"

  then show "\<exists>\<tau>. welltyped \<F> \<V> (Var x) \<tau>"
    by (fastforce simp: hastype_def domIff dest: hastype_in_Term_imp_vars)
next
  fix \<V> \<V>' :: "'v \<rightharpoonup> 'ty" and t :: "('f, 'v) term" and \<tau>
  assume "\<V> \<subseteq>\<^sub>m \<V>'" "welltyped \<F> \<V> t \<tau>"

  then show "welltyped \<F> \<V>' t \<tau>"
    by (blast intro: hastype_in_Term_mono_right)
next
  fix \<V> :: "'v \<rightharpoonup> 'ty" and t :: "('f, 'v) term" and \<tau>
  assume "welltyped \<F> \<V> t \<tau>"

  then show "welltyped \<F> (\<V> |` vars t) t \<tau>"
    by (simp add: hastype_in_Term_restrict_vars)
qed

end
