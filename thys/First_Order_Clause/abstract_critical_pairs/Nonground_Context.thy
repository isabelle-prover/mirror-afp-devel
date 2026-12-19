theory Nonground_Context
  imports
    Context_Rewriting
    Abstract_Substitution.Substitution
begin


section \<open>Nonground Contexts and Substitutions\<close>

text \<open>The terms are expressions of the substitution library, and so are the contexts. Each locale
  below assumes only the parts of the library it needs and states how putting a term into a
  context interacts with them.\<close>

locale apply_ground_context_notation =
  fixes apply_ground_context :: "'c\<^sub>G \<Rightarrow> 't\<^sub>G \<Rightarrow> 't\<^sub>G"
begin

named_notation apply_ground_context: apply_ground_context

end

locale ground_context =
  "context" where
    hole = ground_hole and apply_context = apply_ground_context and
    compose_context = compose_ground_context +
  apply_ground_context_notation
  for ground_hole compose_ground_context
begin

named_notation compose_ground_context: compose_ground_context
named_notation ground_hole: ground_hole

end


subsection \<open>Grounding\<close>

text \<open>A grounding of contexts that is a homomorphism of the context monoids: putting a term into a
  context commutes with the grounding, a context is ground if putting a ground term into it gives a
  ground term (@{locale grounding_operation}), and the grounding respects the composition of
  contexts and, as only the hole leaves terms unchanged, also the hole.\<close>

locale context_monoid_grounding =
  "term": grounding where subst = subst and to_ground = to_ground +
  view where
    to = context_to_ground and "from" = context_from_ground and is_viewable = context_is_ground +
  context_ident_iff_hole where apply_context = apply_context +
  ground_context: ground_context where apply_ground_context = apply_ground_context +
  apply_context: grounding_operation where
    subst = subst and to_ground = to_ground and left_to_ground = context_to_ground and
    left_from_ground = context_from_ground and left_is_ground = context_is_ground and
    operation = apply_context and ground_operation = apply_ground_context
  for
    subst :: "'t \<Rightarrow> 'subst \<Rightarrow> 't" (infixl \<open>\<cdot>t\<close> 69) and
    to_ground :: "'t \<Rightarrow> 't\<^sub>G" and
    apply_context :: "'c \<Rightarrow> 't \<Rightarrow> 't" and
    apply_ground_context :: "'c\<^sub>G \<Rightarrow> 't\<^sub>G \<Rightarrow> 't\<^sub>G" and
    context_to_ground :: "'c \<Rightarrow> 'c\<^sub>G" and
    context_from_ground :: "'c\<^sub>G \<Rightarrow> 'c" and
    context_is_ground :: "'c \<Rightarrow> bool" +
    assumes
      from_ground_compose [simp]:
        "\<And>c c'. context_from_ground (c \<circ>\<^sub>c\<^sub>G c') = context_from_ground c \<circ>\<^sub>c context_from_ground c'"
begin

lemma composed_context_is_ground [simp]:
  "context_is_ground (c \<circ>\<^sub>c c') \<longleftrightarrow> context_is_ground c \<and> context_is_ground c'"
  using apply_context.is_ground_operation compose_context_iff term.exists_viewable
  by metis

lemma ground_context_ident_iff_hole [simp]: "c\<langle>t\<rangle>\<^sub>G = t \<longleftrightarrow> c = \<box>\<^sub>G"
  by (metis from_eq ground_context.apply_hole hole_if_context_ident
      apply_context.from_ground_operation)

lemma from_ground_hole [simp]: "context_from_ground c\<^sub>G = \<box> \<longleftrightarrow> c\<^sub>G = \<box>\<^sub>G"
  by (metis from_eq apply_context.from_ground_operation hole_if_context_ident
      ground_context_ident_iff_hole)

lemma hole_simps [simp]: "context_from_ground \<box>\<^sub>G = \<box>" "context_to_ground \<box> = \<box>\<^sub>G"
  using from_ground_hole
  by fastforce+

sublocale context_from_ground: monoid_homomorphism where
  comp = "(\<circ>\<^sub>c\<^sub>G)" and neutral = "\<box>\<^sub>G" and comp' = "(\<circ>\<^sub>c)" and neutral' = "\<box>" and
  monoid_embed = context_from_ground
  by unfold_locales simp_all

lemma to_ground_compose [simp]:
  assumes "context_is_ground c" "context_is_ground c'"
  shows "context_to_ground (c \<circ>\<^sub>c c') = context_to_ground c \<circ>\<^sub>c\<^sub>G context_to_ground c'"
  using from_ground_compose assms
  by (metis from_to to_from)

end


subsection \<open>Substitutions\<close>

text \<open>The contexts are expressions with substitutions of their own, and instantiating a term in a
  context instantiates the context and the term.\<close>

locale context_substitution =
  "term": abstract_substitution where subst = subst +
  "context": abstract_substitution where subst = context_subst and is_ground = context_is_ground +
  context_ident_iff_hole where apply_context = apply_context +
  apply_context: abstract_substitution_operation where
    left_subst = context_subst and left_is_ground = context_is_ground and subst = subst and
    operation = apply_context
  for
    subst :: "'t \<Rightarrow> 'subst \<Rightarrow> 't" (infixl \<open>\<cdot>t\<close> 69) and
    context_subst :: "'c \<Rightarrow> 'subst \<Rightarrow> 'c" (infixl \<open>\<cdot>t\<^sub>c\<close> 69) and
    context_is_ground :: "'c \<Rightarrow> bool" and
    apply_context :: "'c \<Rightarrow> 't \<Rightarrow> 't"
begin

lemma hole_subst [simp]: "\<box> \<cdot>t\<^sub>c \<sigma> = \<box>"
  by (metis apply_context.subst_operation apply_hole hole_if_context_ident)

end


subsection \<open>Lifting\<close>

text \<open>A subterm of a ground instance of a term is the instance of a non-variable subterm of the
  term, or it lies in the instance of a variable of the term. The terms are a view of base
  expressions that keeps all variables, e.g.\ the terms among sorted expressions: a term is a
  variable if it views a variable of the base, and a variable of the terms is one whose base
  expression is a term. Without variables, only the first case remains.\<close>

locale context_lifting =
  context_substitution where subst = subst +
  "term": based_substitution_all_vars_view where subst = subst
  for subst (infixl \<open>\<cdot>t\<close> 69) +
  assumes
    subst_to_context:
      "\<And>t \<gamma> c\<^sub>G t\<^sub>G. t \<cdot>t \<gamma> = c\<^sub>G\<langle>t\<^sub>G\<rangle> \<Longrightarrow> is_ground (t \<cdot>t \<gamma>) \<Longrightarrow>
        (\<exists>c t'. t = c\<langle>t'\<rangle> \<and> \<not> term.base.is_Var (from_view t') \<and> t' \<cdot>t \<gamma> = t\<^sub>G \<and> c \<cdot>t\<^sub>c \<gamma> = c\<^sub>G) \<or>
        (\<exists>x c\<^sub>G'. x \<in> vars t \<and> is_viewable (x \<cdot>v id_subst) \<and> to_view (x \<cdot>v \<gamma>) = c\<^sub>G'\<langle>t\<^sub>G\<rangle>)"


subsection \<open>Substitution updates\<close>

text \<open>Updating a grounding substitution at a variable of a term with a ground term rewrites the
  ground instance with the rule from the new value to the old one. The terms are a view of base
  expressions keeping all variables: a variable of the terms is one whose base expression is
  viewable.\<close>

locale based_subst_update_rewriting =
  "term": subst_update_view where subst = subst and vars = vars +
  "term": vars_grounded_if_is_grounding where subst = subst and vars = vars +
  "term": grounding where subst = subst and to_ground = to_ground +
  context_rewriting where
    apply_context = apply_ground_context and hole = ground_hole and
    compose_context = compose_ground_context
  for
    subst :: "'t \<Rightarrow> 'subst \<Rightarrow> 't" (infixl \<open>\<cdot>t\<close> 69) and
    vars :: "'t \<Rightarrow> 'v set" and
    to_ground :: "'t \<Rightarrow> 't\<^sub>G" and
    apply_ground_context :: "'c\<^sub>G \<Rightarrow> 't\<^sub>G \<Rightarrow> 't\<^sub>G" and
    ground_hole :: 'c\<^sub>G and
    compose_ground_context :: "'c\<^sub>G \<Rightarrow> 'c\<^sub>G \<Rightarrow> 'c\<^sub>G" +
  assumes
    subst_update_rewrites:
      "\<And>t \<gamma> x u. is_ground (t \<cdot>t \<gamma>) \<Longrightarrow> is_ground u \<Longrightarrow> x \<in> vars t \<Longrightarrow>
        is_viewable (x \<cdot>v id_subst) \<Longrightarrow>
        (to_ground (t \<cdot>t \<gamma>\<lbrakk>x := from_view u\<rbrakk>), to_ground (t \<cdot>t \<gamma>)) \<in>
          (rewrite_in_context {(to_ground u, to_ground (to_view (x \<cdot>v \<gamma>)))})\<^sup>+"
begin

text \<open>So a transitive relation compatible with the ground contexts relates the updated instance to
  the old one if it relates the new value to the old one.\<close>

lemma subst_update_mem_if_compatible_with_context:
  assumes
    trans: "trans R" and
    compatible: "compatible_with_context R" and
    t_grounding: "is_ground (t \<cdot>t \<gamma>)" and
    u_is_ground: "is_ground u" and
    x_in_t: "x \<in> vars t" and
    x_is_viewable: "is_viewable (x \<cdot>v id_subst)" and
    u_x: "(to_ground u, to_ground (to_view (x \<cdot>v \<gamma>))) \<in> R"
  shows "(to_ground (t \<cdot>t \<gamma>\<lbrakk>x := from_view u\<rbrakk>), to_ground (t \<cdot>t \<gamma>)) \<in> R"
proof -

  have "rewrite_in_context {(to_ground u, to_ground (to_view (x \<cdot>v \<gamma>)))} \<subseteq> R"
    using u_x compatible compatible_with_contextD rewrite_in_context_def
    by auto

  then have "(rewrite_in_context {(to_ground u, to_ground (to_view (x \<cdot>v \<gamma>)))})\<^sup>+ \<subseteq> R"
    using trans
    by (metis trancl_id trancl_mono_subset)

  then show ?thesis
    using subst_update_rewrites[OF t_grounding u_is_ground x_in_t x_is_viewable]
    by blast
qed

end

end
