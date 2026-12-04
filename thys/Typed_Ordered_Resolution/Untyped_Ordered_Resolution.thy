theory Untyped_Ordered_Resolution
  imports
    Single_Sorted_Ordered_Resolution
    Ordered_Resolution_Soundness
    Ordered_Resolution_Completeness
    First_Order_Clause.Untyped_Typed_Clause_Calculus
begin


section \<open>Ordered resolution on untyped terms\<close>

text \<open>Untyped terms have a single type. Then the environment that gives every variable this type
  types every clause, every substitution preserves its types, and the typed IMGUs are the IMGUs. So
  the typed inference rules with this environment are the usual untyped rules below, and the typed
  calculus makes the untyped calculus sound and statically complete.\<close>

locale_ext untyped_ordered_resolution_calculus =
  single_sorted_ordered_resolution_calculus +
  "term": based_single_typed_substitution
  via "term": based_typed_substitution
begin

abbreviation select where
  "select \<equiv> select_by (\<prec>\<^sub>l)"

named_notation term_subst: base_subst


subsection \<open>Inference rules\<close>

inductive untyped_factoring where
  untyped_factoringI:
    "D = add_mset l\<^sub>1 (add_mset l\<^sub>2 D') \<Longrightarrow>
      l\<^sub>1 = Pos t\<^sub>1 \<Longrightarrow>
      l\<^sub>2 = Pos t\<^sub>2 \<Longrightarrow>
      C = add_mset l\<^sub>1 D' \<cdot> \<mu> \<Longrightarrow>
      untyped_factoring D C"
    if
      "term.is_imgu \<mu> {{t\<^sub>1, t\<^sub>2}}"
      "select D = {#}"
      "is_maximal (l\<^sub>1 \<cdot>l \<mu>) (D \<cdot> \<mu>)"

inductive untyped_resolution where
  untyped_resolutionI:
    "E = add_mset l\<^sub>1 E' \<Longrightarrow>
      D = add_mset l\<^sub>2 D' \<Longrightarrow>
      l\<^sub>1 = Neg t\<^sub>1 \<Longrightarrow>
      l\<^sub>2 = Pos t\<^sub>2 \<Longrightarrow>
      C = (E' \<cdot> \<rho>\<^sub>1 + D' \<cdot> \<rho>\<^sub>2) \<cdot> \<mu> \<Longrightarrow>
      untyped_resolution D E C"
    if
      "term.is_renaming \<rho>\<^sub>1"
      "term.is_renaming \<rho>\<^sub>2"
      "clause.vars (E \<cdot> \<rho>\<^sub>1) \<inter> clause.vars (D \<cdot> \<rho>\<^sub>2) = {}"
      "term.is_imgu \<mu> {{t\<^sub>1 \<cdot>t \<rho>\<^sub>1, t\<^sub>2 \<cdot>t \<rho>\<^sub>2}}"
      "\<not> (E \<cdot> \<rho>\<^sub>1 \<odot> \<mu> \<preceq>\<^sub>c D \<cdot> \<rho>\<^sub>2 \<odot> \<mu>)"
      "select E = {#} \<Longrightarrow> is_maximal (l\<^sub>1 \<cdot>l \<rho>\<^sub>1 \<odot> \<mu>) (E \<cdot> \<rho>\<^sub>1 \<odot> \<mu>)"
      "select E \<noteq> {#} \<Longrightarrow> is_maximal (l\<^sub>1 \<cdot>l \<rho>\<^sub>1 \<odot> \<mu>) (select E \<cdot> \<rho>\<^sub>1 \<odot> \<mu>)"
      "select D = {#}"
      "is_strictly_maximal (l\<^sub>2 \<cdot>l \<rho>\<^sub>2 \<odot> \<mu>) (D \<cdot> \<rho>\<^sub>2 \<odot> \<mu>)"

abbreviation untyped_factoring_inferences where
  "untyped_factoring_inferences \<equiv> {Infer [D] C | D C. untyped_factoring D C}"

abbreviation untyped_resolution_inferences where
  "untyped_resolution_inferences \<equiv> {Infer [D, E] C | D E C. untyped_resolution D E C}"

definition untyped_inferences where
  "untyped_inferences \<equiv> untyped_resolution_inferences \<union> untyped_factoring_inferences"


subsection \<open>The typed rules in the environment of the single type\<close>

named_notation the_type_env: term.base.the_type_env

sublocale_ext single_typed_clause
  via groundable_typed_clause
  by unfold_locales simp

text \<open>Removing the environments from a typed inference gives an untyped inference.\<close>

lemma untyped_factoring_if_factoring:
  assumes "factoring D C"
  shows "untyped_factoring (snd D) (snd C)"
  using assms
proof (cases rule: factoring.cases)
  case factoringI

  show ?thesis
    unfolding factoringI(1, 2) snd_conv
    by
      (intro untyped_factoringI;
        (rule factoringI term.is_imgu_if_is_typed_imgu[OF factoringI(3)])?)
qed

lemma untyped_resolution_if_resolution:
  assumes "resolution D E C"
  shows "untyped_resolution (snd D) (snd E) (snd C)"
  using assms
proof (cases rule: resolution.cases)
  case resolutionI

  show ?thesis
    unfolding resolutionI(1-3) snd_conv
    by
      (intro untyped_resolutionI;
        (rule resolutionI term.is_imgu_if_is_typed_imgu[OF resolutionI(7)])?)
      assumption+
qed

text \<open>With the environment of the single type, the typed rules are the untyped rules.\<close>

lemma factoring_the_type_env_iff [simp]:
  "factoring (\<V>!, D) (\<V>!, C) \<longleftrightarrow> untyped_factoring D C"
proof (rule iffI)
  assume "factoring (\<V>!, D) (\<V>!, C)"

  then show "untyped_factoring D C"
    using untyped_factoring_if_factoring
    by force
next
  assume "untyped_factoring D C"

  then show "factoring (\<V>!, D) (\<V>!, C)"
  proof (cases rule: untyped_factoring.cases)
    case untyped_factoringI

    show ?thesis
      by
        (intro factoringI;
          (rule untyped_factoringI clause_is_welltyped_the_type_env
            term.is_typed_imgu_the_type_env_if_is_imgu[OF untyped_factoringI(1)])?)
        auto
  qed
qed

lemma resolution_the_type_env_iff [simp]:
  "resolution (\<V>!, D) (\<V>!, E) (\<V>!, C) \<longleftrightarrow> untyped_resolution D E C"
proof (rule iffI)
  assume "resolution (\<V>!, D) (\<V>!, E) (\<V>!, C)"

  then show "untyped_resolution D E C"
    using untyped_resolution_if_resolution
    by force
next
  assume "untyped_resolution D E C"

  then show "resolution (\<V>!, D) (\<V>!, E) (\<V>!, C)"
  proof (cases rule: untyped_resolution.cases)
    case untyped_resolutionI

    show ?thesis
      by
        (intro resolutionI[where \<V>\<^sub>3' = term.base.the_type_env];
          (rule untyped_resolutionI clause_is_welltyped_the_type_env
            clause_type_preserving_on_dependencies_the_type_env
            term.is_typed_imgu_the_type_env_if_is_imgu[OF untyped_resolutionI(4)])?)
        (auto simp: term.base.type_is_ground_the_type)
  qed
qed


subsection \<open>Soundness and completeness\<close>

sublocale_ext untyped_typed_clause_calculus where untyped_inferences = untyped_inferences
  via single_typed_clause, complete_typed_clause_calculus_lifting
proof unfold_locales

  have untyped_inferences_iff:
    "\<iota> \<in> untyped_inferences \<longleftrightarrow> map_inference (Pair \<V>!) \<iota> \<in> inferences" for \<iota>
    using resolution_the_type_env_iff factoring_the_type_env_iff
    unfolding untyped_inferences_def inferences_def
    by (cases \<iota>) (auto simp: map_eq_Cons_conv)

  show "untyped_inferences \<equiv> {\<iota>. map_inference (Pair \<V>!) \<iota> \<in> inferences}"
    using untyped_inferences_iff
    by (intro eq_reflection) blast

  show "remove_types \<iota> \<in> {\<iota>. map_inference (Pair \<V>!) \<iota> \<in> inferences}"
    if "\<iota> \<in> inferences" for \<iota>
  proof -

    have "remove_types \<iota> \<in> untyped_inferences"
      using that untyped_resolution_if_resolution untyped_factoring_if_factoring
      unfolding inferences_def untyped_inferences_def
      by auto

    then show ?thesis
      by (simp only: mem_Collect_eq untyped_inferences_iff)
  qed

  show "entails_\<G> (set (prems_of \<iota>)) {concl_of \<iota>}" if "\<iota> \<in> inferences" for \<iota>
    using that
    by (rule sound)
qed

end

end
