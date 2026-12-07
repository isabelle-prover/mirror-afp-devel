theory Untyped_Superposition
  imports
    Single_Sorted_Superposition
    Superposition_Soundness
    Superposition_Completeness
    First_Order_Clause.Untyped_Typed_Clause_Calculus
begin


section \<open>Superposition on untyped terms\<close>

text \<open>Untyped terms have a single type. Then the environment that gives every variable this type
  types every clause, every substitution preserves its types, and the typed IMGUs are the IMGUs. So
  the typed inference rules with this environment are the usual untyped rules below, and the typed
  calculus makes the untyped calculus sound and statically complete.\<close>

locale_ext untyped_superposition_calculus =
  single_sorted_superposition_calculus +
  "term": based_single_typed_substitution
  via "term": based_typed_substitution
begin

abbreviation select where
  "select \<equiv> select_by (\<prec>\<^sub>l)"

named_notation term_subst: base_subst


subsection \<open>Inference rules\<close>

inductive untyped_eq_resolution where
  untyped_eq_resolutionI:
    "D = add_mset l D' \<Longrightarrow>
      l = t !\<approx> t' \<Longrightarrow>
      C = D' \<cdot> \<mu> \<Longrightarrow>
      untyped_eq_resolution D C"
    if
      "term.is_imgu \<mu> {{t, t'}}"
      "select D = {#} \<Longrightarrow> is_maximal (l \<cdot>l \<mu>) (D \<cdot> \<mu>)"
      "select D \<noteq> {#} \<Longrightarrow> is_maximal (l \<cdot>l \<mu>) (select D \<cdot> \<mu>)"

inductive untyped_eq_factoring where
  untyped_eq_factoringI:
    "D = add_mset l\<^sub>1 (add_mset l\<^sub>2 D') \<Longrightarrow>
      l\<^sub>1 = t\<^sub>1 \<approx> t\<^sub>1' \<Longrightarrow>
      l\<^sub>2 = t\<^sub>2 \<approx> t\<^sub>2' \<Longrightarrow>
      C = add_mset (t\<^sub>1 \<approx> t\<^sub>2') (add_mset (t\<^sub>1' !\<approx> t\<^sub>2') D') \<cdot> \<mu> \<Longrightarrow>
      untyped_eq_factoring D C"
    if
      "term.is_imgu \<mu> {{t\<^sub>1, t\<^sub>2}}"
      "select D = {#}"
      "is_maximal (l\<^sub>1 \<cdot>l \<mu>) (D \<cdot> \<mu>)"
      "\<not> (t\<^sub>1 \<cdot>t \<mu> \<preceq>\<^sub>t t\<^sub>1' \<cdot>t \<mu>)"

inductive untyped_superposition where
  untyped_superpositionI:
    "E = add_mset l\<^sub>1 E' \<Longrightarrow>
      D = add_mset l\<^sub>2 D' \<Longrightarrow>
      l\<^sub>1 = \<P> (Upair c\<^sub>1\<langle>t\<^sub>1\<rangle> t\<^sub>1') \<Longrightarrow>
      l\<^sub>2 = t\<^sub>2 \<approx> t\<^sub>2' \<Longrightarrow>
      C = add_mset (\<P> (Upair (c\<^sub>1 \<cdot>t\<^sub>c \<rho>\<^sub>1)\<langle>t\<^sub>2' \<cdot>t \<rho>\<^sub>2\<rangle> (t\<^sub>1' \<cdot>t \<rho>\<^sub>1))) (E' \<cdot> \<rho>\<^sub>1 + D' \<cdot> \<rho>\<^sub>2) \<cdot> \<mu> \<Longrightarrow>
      untyped_superposition D E C"
    if
      "\<P> \<in> {Pos, Neg}"
      "\<not> is_Var t\<^sub>1"
      "term.is_renaming \<rho>\<^sub>1"
      "term.is_renaming \<rho>\<^sub>2"
      "clause.vars (E \<cdot> \<rho>\<^sub>1) \<inter> clause.vars (D \<cdot> \<rho>\<^sub>2) = {}"
      "term.is_imgu \<mu> {{t\<^sub>1 \<cdot>t \<rho>\<^sub>1, t\<^sub>2 \<cdot>t \<rho>\<^sub>2}}"
      "\<not> (E \<cdot> \<rho>\<^sub>1 \<odot> \<mu> \<preceq>\<^sub>c D \<cdot> \<rho>\<^sub>2 \<odot> \<mu>)"
      "\<P> = Pos \<Longrightarrow> select E = {#}"
      "\<P> = Pos \<Longrightarrow> is_strictly_maximal (l\<^sub>1 \<cdot>l \<rho>\<^sub>1 \<odot> \<mu>) (E \<cdot> \<rho>\<^sub>1 \<odot> \<mu>)"
      "\<P> = Neg \<Longrightarrow> select E = {#} \<Longrightarrow> is_maximal (l\<^sub>1 \<cdot>l \<rho>\<^sub>1 \<odot> \<mu>) (E \<cdot> \<rho>\<^sub>1 \<odot> \<mu>)"
      "\<P> = Neg \<Longrightarrow> select E \<noteq> {#} \<Longrightarrow> is_maximal (l\<^sub>1 \<cdot>l \<rho>\<^sub>1 \<odot> \<mu>) ((select E) \<cdot> \<rho>\<^sub>1 \<odot> \<mu>)"
      "select D = {#}"
      "is_strictly_maximal (l\<^sub>2 \<cdot>l \<rho>\<^sub>2 \<odot> \<mu>) (D \<cdot> \<rho>\<^sub>2 \<odot> \<mu>)"
      "\<not> (c\<^sub>1\<langle>t\<^sub>1\<rangle> \<cdot>t \<rho>\<^sub>1 \<odot> \<mu> \<preceq>\<^sub>t t\<^sub>1' \<cdot>t \<rho>\<^sub>1 \<odot> \<mu>)"
      "\<not> (t\<^sub>2 \<cdot>t \<rho>\<^sub>2 \<odot> \<mu> \<preceq>\<^sub>t t\<^sub>2' \<cdot>t \<rho>\<^sub>2 \<odot> \<mu>)"

abbreviation untyped_eq_resolution_inferences where
  "untyped_eq_resolution_inferences \<equiv> {Infer [D] C | D C. untyped_eq_resolution D C}"

abbreviation untyped_eq_factoring_inferences where
  "untyped_eq_factoring_inferences \<equiv> {Infer [D] C | D C. untyped_eq_factoring D C}"

abbreviation untyped_superposition_inferences where
  "untyped_superposition_inferences \<equiv> {Infer [D, E] C | D E C. untyped_superposition D E C}"

definition untyped_inferences where
  "untyped_inferences \<equiv>
    untyped_superposition_inferences \<union> untyped_eq_resolution_inferences \<union>
      untyped_eq_factoring_inferences"


subsection \<open>The typed rules in the environment of the single type\<close>

named_notation the_type_env: term.base.the_type_env

sublocale_ext single_typed_clause
  via groundable_typed_clause
proof unfold_locales
  fix a

  show "atom.is_welltyped \<V>! a"
    unfolding atom.is_welltyped_def
    by (auto intro: term.base.welltyped_the_type simp flip: term.base_welltyped_from_view)
qed

text \<open>Removing the environments from a typed inference gives an untyped inference.\<close>

lemma untyped_eq_resolution_if_eq_resolution:
  assumes "eq_resolution D C"
  shows "untyped_eq_resolution (snd D) (snd C)"
  using assms
proof (cases rule: eq_resolution.cases)
  case eq_resolutionI

  show ?thesis
    unfolding eq_resolutionI(1, 2) snd_conv
    by
      (intro untyped_eq_resolutionI;
        (rule eq_resolutionI term.is_imgu_if_is_typed_imgu[OF eq_resolutionI(3)])?)
      assumption+
qed

lemma untyped_eq_factoring_if_eq_factoring:
  assumes "eq_factoring D C"
  shows "untyped_eq_factoring (snd D) (snd C)"
  using assms
proof (cases rule: eq_factoring.cases)
  case eq_factoringI

  show ?thesis
    unfolding eq_factoringI(1, 2) snd_conv
    by
      (intro untyped_eq_factoringI;
        (rule eq_factoringI term.is_imgu_if_is_typed_imgu[OF eq_factoringI(3)])?)
qed

lemma untyped_superposition_if_superposition:
  assumes "superposition D E C"
  shows "untyped_superposition (snd D) (snd E) (snd C)"
  using assms
proof (cases rule: superposition.cases)
  case superpositionI

  show ?thesis
    unfolding superpositionI(1-3) snd_conv
    by
      (intro untyped_superpositionI;
        (rule superpositionI term.is_imgu_if_is_typed_imgu[OF superpositionI(9)])?)
      assumption+
qed

text \<open>With the environment of the single type, the typed rules are the untyped rules.\<close>

lemma eq_resolution_the_type_env_iff [simp]:
  "eq_resolution (\<V>!, D) (\<V>!, C) \<longleftrightarrow> untyped_eq_resolution D C"
proof (rule iffI)
  assume "eq_resolution (\<V>!, D) (\<V>!, C)"

  then show "untyped_eq_resolution D C"
    using untyped_eq_resolution_if_eq_resolution
    by force
next
  assume "untyped_eq_resolution D C"

  then show "eq_resolution (\<V>!, D) (\<V>!, C)"
  proof (cases rule: untyped_eq_resolution.cases)
    case untyped_eq_resolutionI

    show ?thesis
      by
        (intro eq_resolutionI;
          (rule untyped_eq_resolutionI clause_is_welltyped_the_type_env
            term.is_typed_imgu_the_type_env_if_is_imgu[OF untyped_eq_resolutionI(1)])?)
        auto
  qed
qed

lemma eq_factoring_the_type_env_iff [simp]:
  "eq_factoring (\<V>!, D) (\<V>!, C) \<longleftrightarrow> untyped_eq_factoring D C"
proof (rule iffI)
  assume "eq_factoring (\<V>!, D) (\<V>!, C)"

  then show "untyped_eq_factoring D C"
    using untyped_eq_factoring_if_eq_factoring
    by force
next
  assume "untyped_eq_factoring D C"

  then show "eq_factoring (\<V>!, D) (\<V>!, C)"
  proof (cases rule: untyped_eq_factoring.cases)
    case untyped_eq_factoringI

    show ?thesis
      by
        (intro eq_factoringI;
          (rule untyped_eq_factoringI clause_is_welltyped_the_type_env
            term.is_typed_imgu_the_type_env_if_is_imgu[OF untyped_eq_factoringI(1)])?)
        auto
  qed
qed

lemma superposition_the_type_env_iff [simp]:
  "superposition (\<V>!, D) (\<V>!, E) (\<V>!, C) \<longleftrightarrow> untyped_superposition D E C"
proof (rule iffI)
  assume "superposition (\<V>!, D) (\<V>!, E) (\<V>!, C)"

  then show "untyped_superposition D E C"
    using untyped_superposition_if_superposition
    by force
next
  assume "untyped_superposition D E C"

  then show "superposition (\<V>!, D) (\<V>!, E) (\<V>!, C)"
  proof (cases rule: untyped_superposition.cases)
    case untyped_superpositionI

    show ?thesis
      by
        (intro superpositionI[where \<V>\<^sub>3' = term.base.the_type_env];
          (rule untyped_superpositionI clause_is_welltyped_the_type_env
            clause_type_preserving_on_dependencies_the_type_env
            term.is_typed_imgu_the_type_env_if_is_imgu[OF untyped_superpositionI(6)])?)
        (auto simp: term.base.type_is_ground_the_type)
  qed
qed


subsection \<open>Soundness and completeness\<close>

sublocale_ext untyped_typed_clause_calculus where untyped_inferences = untyped_inferences
  via single_typed_clause, complete_typed_clause_calculus_lifting
proof unfold_locales

  have untyped_inferences_iff:
    "\<iota> \<in> untyped_inferences \<longleftrightarrow> map_inference (Pair \<V>!) \<iota> \<in> inferences" for \<iota>
    using
      superposition_the_type_env_iff eq_resolution_the_type_env_iff eq_factoring_the_type_env_iff
    unfolding untyped_inferences_def inferences_def
    by (cases \<iota>) (auto simp: map_eq_Cons_conv)

  show "untyped_inferences \<equiv> {\<iota>. map_inference (Pair \<V>!) \<iota> \<in> inferences}"
    using untyped_inferences_iff
    by (intro eq_reflection) blast

  show "remove_types \<iota> \<in> {\<iota>. map_inference (Pair \<V>!) \<iota> \<in> inferences}"
    if "\<iota> \<in> inferences" for \<iota>
  proof -

    have "remove_types \<iota> \<in> untyped_inferences"
      using
        that untyped_superposition_if_superposition untyped_eq_resolution_if_eq_resolution
        untyped_eq_factoring_if_eq_factoring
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
