theory Sorted_Free_Term
  imports
    Node_Functor
    Abstract_Substitution.Trivial_Substitution
    Abstract_Critical_Pairs.HOL_Extra
begin

text \<open>Lambek's isomorphism alone also holds for infinite terms, the final coalgebra of \<open>V + F\<close>. The
  well-foundedness of the child relation, which relates the children of a node to the node, excludes
  them: expressions are finite, and they can be analysed with well-founded induction and recursion
  on their children. An instance typically proves it with a size measure of its datatype and
  \<open>wf_child_measure\<close> below.\<close>

lemma wf_child_measure:
  fixes size :: "'expr \<Rightarrow> nat"
  assumes "\<And>t n. t \<in> node_to_set n \<Longrightarrow> size t < size (Node n)"
  shows "wf {(t, Node n) | t n. t \<in> node_to_set n}"
proof (rule wf_subset[OF wf_measure])

  show "{(t, Node n) | t n. t \<in> node_to_set n} \<subseteq> measure size"
    using assms
    by auto
qed

locale sorted_free_term_structure =
  fixes
    node_to_set :: "'node \<Rightarrow> 't set" and
    term_sort :: "'t \<Rightarrow> 'sort" and
    node_sort :: "'node \<Rightarrow> 'sort" and
    return :: "'v \<Rightarrow> 't" and
    Node :: "'node \<Rightarrow> 't" and
    out :: "'t \<Rightarrow> 'v + 'node" and
    var_sort :: "'v \<Rightarrow> 'sort"
  assumes
    out_return [simp]: "\<And>x. \<exists>t x. out t = Inl x \<Longrightarrow> out (return x) = Inl x" and
    out_Node [simp]: "\<And>n. out (Node n) = Inr n" and
    out_inverse [simp]: "\<And>t. case_sum return Node (out t) = t" and
    return_inject [simp]: "\<And>x y. \<exists>t x. out t = Inl x \<Longrightarrow> return x = return y \<longleftrightarrow> x = y" and
    sort_return [simp]: "\<And>x. \<exists>t x. out t = Inl x \<Longrightarrow> term_sort (return x) = var_sort x" and
    sort_Node [simp]: "\<And>n. term_sort (Node n) = node_sort n" and
    wf_child: "wf {(t, Node n) | t n. t \<in> node_to_set n}"
begin

abbreviation vars_exist where
  "vars_exist \<equiv> \<exists>t x. out t = Inl x"

abbreviation child :: "('t \<times> 't) set" where
  "child \<equiv> {(t, Node n) | t n. t \<in> node_to_set n}"

abbreviation is_var :: "'t \<Rightarrow> bool" where
  "is_var t \<equiv> isl (out t)"

lemma out_Inl_imp_return:
  assumes "out t = Inl x"
  shows "t = return x"
  using assms out_inverse
  by (metis sum.simps(5))

lemma out_Inr_imp_Node:
  assumes "out t = Inr n"
  shows "t = Node n"
  using assms out_inverse
  by (metis out_Node)

lemma Node_inject [simp]:
  "Node n = Node m \<longleftrightarrow> n = m"
  by (metis out_Node sum.inject(2))

lemma return_neq_Node [simp]:
  "vars_exist \<Longrightarrow> return x \<noteq> Node n"
  by (metis Inl_Inr_False out_Node out_return)

lemma term_cases:
  obtains
    (return) x where "t = return x" and vars_exist
  | (Node) n where "t = Node n"
  using out_inverse[of t]
  by (cases "out t") auto

lemma term_induct [case_names return Node]:
  assumes
    return: "\<And>x. vars_exist \<Longrightarrow> P (return x)" and
    Node: "\<And>n. (\<And>t. t \<in> node_to_set n \<Longrightarrow> P t) \<Longrightarrow> P (Node n)"
  shows "P t"
  using wf_child
proof (induction t rule: wf_induct_rule)
  case (less t)

  then show ?case
    by (cases t rule: term_cases) (simp_all add: assms)
qed

end

locale sorted_free_term_functions =
  node: sorted_node_functor where map_node = map_node +
  sorted_free_term_structure where
    Node = Node and var_sort = var_sort
  for
    map_node :: "'node \<Rightarrow> 'arrow \<Rightarrow> 'node" and
    Node :: "'node \<Rightarrow> 't" and
    var_sort :: "'v \<Rightarrow> 'sort" +
  fixes
    subst_arrow :: "'subst \<Rightarrow> 'arrow"
begin

abbreviation subst :: "'t \<Rightarrow> 'subst \<Rightarrow> 't" (infixl \<open>\<cdot>t\<close> 69) where
  "t \<cdot>t \<sigma> \<equiv> apply_arrow t (subst_arrow \<sigma>)"

abbreviation node_subst :: "'node \<Rightarrow> 'subst \<Rightarrow> 'node" (infixl \<open>\<cdot>n\<close> 69) where
  "n \<cdot>n \<sigma> \<equiv> map_node n (subst_arrow \<sigma>)"


subsection \<open>Structural recursion\<close>

text \<open>Lambek's isomorphism together with the well-founded child relation makes the expressions the
  initial algebra of \<open>V + F\<close>: recursion along \<open>out\<close> into any carrier is total and unique. This
  converse of Lambek's lemma is the general recursion theorem for the child relation (@{const
  wfrec}). The node functor only acts along arrows on expressions, so an algebra cannot be given as
  a map \<open>F(B) \<rightarrow> B\<close>; it receives the node itself together with the recursive results, cut down to the
  children of the node. The polynomial form, which needs the shapes of a rigid node functor, is
  \<open>term_fold\<close> below.\<close>

definition term_rec :: "('v \<Rightarrow> 'b) \<Rightarrow> ('node \<Rightarrow> ('t \<Rightarrow> 'b) \<Rightarrow> 'b) \<Rightarrow> 't \<Rightarrow> 'b" where
  "term_rec v alg = wfrec child (\<lambda>f t. case out t of Inl x \<Rightarrow> v x | Inr n \<Rightarrow> alg n f)"

lemma term_rec_unfold:
  "term_rec v alg t =
    (case out t of
      Inl x \<Rightarrow> v x
    | Inr n \<Rightarrow> alg n (Wfrec.cut (term_rec v alg) child t))"
  unfolding term_rec_def
  by (rule wfrec[OF wf_child])

lemma cut_child_Node:
  "Wfrec.cut f child (Node n) = (\<lambda>t. if t \<in> node_to_set n then f t else undefined)"
  by (auto simp: cut_def)

lemma term_rec_return [simp]:
  assumes vars_exist
  shows "term_rec v alg (return x) = v x"
  using assms term_rec_unfold[of v alg "return x"]
  by simp

lemma term_rec_Node [simp]:
  "term_rec v alg (Node n) = alg n (\<lambda>e. if e \<in> node_to_set n then term_rec v alg e else undefined)"
  using term_rec_unfold[of v alg "Node n"]
  unfolding cut_child_Node
  by simp

lemma term_rec_unique:
  assumes
    "\<And>t. f t =
      (case out t of
        Inl x \<Rightarrow> v x
      | Inr n \<Rightarrow> alg n (Wfrec.cut f child t))"
  shows "f = term_rec v alg"
proof (rule ext)
  fix t

  show "f t = term_rec v alg t"
    using wf_child
  proof (induction t rule: wf_induct_rule)
    case (less t)

    then have cut_eq: "Wfrec.cut f child t = Wfrec.cut (term_rec v alg) child t"
      unfolding cuts_eq
      by blast

    show ?case
      unfolding assms[of t] term_rec_unfold[of v alg t] cut_eq ..
  qed
qed


subsection \<open>Variables\<close>

inductive occurs_var :: "'v \<Rightarrow> 't \<Rightarrow> bool" where
  return [intro]: "vars_exist \<Longrightarrow> occurs_var x (return x)"
| Node [intro]: "t \<in> node_to_set n \<Longrightarrow> occurs_var x t \<Longrightarrow> occurs_var x (Node n)"

definition all_vars :: "'t \<Rightarrow> 'v set" where
  "all_vars t = {x. occurs_var x t}"

abbreviation vars :: "'sort \<Rightarrow> 't \<Rightarrow> 'v set" where
  "vars s t \<equiv> {x \<in> all_vars t. var_sort x = s}"

abbreviation is_ground :: "'t \<Rightarrow> bool" where
  "is_ground t \<equiv> all_vars t = {}"

lemma all_vars_Node: "all_vars (Node n) =  \<Union> (all_vars ` node_to_set n)"
proof -

  have "occurs_var x (Node n) \<longleftrightarrow> (\<exists>t \<in> node_to_set n. occurs_var x t)" for x
    by (metis Node Node_inject occurs_var.cases return_neq_Node)

  then show ?thesis
    unfolding all_vars_def
    by auto
qed

lemma occurs_var_vars_exist: "occurs_var x t \<Longrightarrow> vars_exist"
  by (induction rule: occurs_var.induct)

lemma occurs_var_return_eq:
  assumes "occurs_var x (return y)"
  shows "x = y"
  using assms occurs_var_vars_exist[OF assms]
  by (cases rule: occurs_var.cases) auto

lemma all_vars_return: "vars_exist \<Longrightarrow> all_vars (return x) = {x}"
  unfolding all_vars_def
  using occurs_var_return_eq
  by auto

lemma vars_Node: "vars s (Node n) =  \<Union> (vars s ` node_to_set n)"
  unfolding all_vars_Node
  by auto

lemma vars_return: "vars_exist \<Longrightarrow> vars (var_sort x) (return x) = {x}"
  using all_vars_return
  by auto

lemma exists_nonground_iff_vars_exist: "(\<exists>t. \<not> is_ground t) \<longleftrightarrow> vars_exist"
  using all_vars_return occurs_var_vars_exist
  unfolding all_vars_def
  by blast

lemma is_ground_return: "vars_exist \<Longrightarrow> \<not> is_ground (return t)"
  by (simp add: all_vars_return)

lemma is_ground_Node: "is_ground (Node n) \<longleftrightarrow> (\<forall>t \<in> node_to_set n. is_ground t)"
  by (auto simp: all_vars_Node)

end

locale sorted_free_term =
  sorted_free_term_functions where
    node_to_set = node_to_set and term_sort = term_sort and
    return = return  and subst_arrow = subst_arrow +
  apply_subst: generic_subst_ext where guard = vars_exist +
  apply_subst: generic_sort_apply_subst where base_sort = term_sort and guard = vars_exist +
  apply_subst: generic_comp_subst_iff where subst = subst and guard = vars_exist +
  apply_subst: generic_monoid_if_not_guard where guard = vars_exist
  for
    node_to_set :: "'node \<Rightarrow> 't set" and
    term_sort :: "'t \<Rightarrow> 'sort" and
    return :: "'v \<Rightarrow> 't" and
    subst_arrow :: "'subst \<Rightarrow> 'arrow" +
  assumes
    subst_return:
      "\<And>x \<sigma>. vars_exist \<Longrightarrow> apply_arrow (return x) (subst_arrow \<sigma>) = x \<cdot>v \<sigma>" and
    subst_Node [simp]:
      "\<And>n \<sigma>. apply_arrow (Node n) (subst_arrow \<sigma>) = Node (map_node n (subst_arrow \<sigma>))" and
    apply_subst_id_subst:
      "\<And>x. vars_exist \<Longrightarrow> x \<cdot>v id_subst = return x"
begin

declare apply_subst.comp_subst_iff [simp]

lemma subst_reflects_return:
  assumes "t \<cdot>t \<sigma> = return x" and vars_exist
  shows "\<exists>y. t = return y"
proof (cases t rule: term_cases)
  case (return y)

  then show ?thesis
    by blast
next
  case (Node n)

  then show ?thesis
    using return_neq_Node assms subst_Node
    by metis
qed

sublocale variable_generated_action where subst = "(\<cdot>t)" and guard = "\<exists>t. \<not> is_ground t"
  unfolding exists_nonground_iff_vars_exist
proof unfold_locales

  show "t \<cdot>t \<sigma> \<odot> \<sigma>' = t \<cdot>t \<sigma> \<cdot>t \<sigma>'" for t \<sigma> \<sigma>'
  proof (induction t rule: term_induct)
    case (return x)

    then show ?case
      by (simp add: subst_return)
  next
    case (Node n)

    then show ?case
      using
        node.elements.action_compatibility node.map_cong0 node.action_compatibility
        subst_Node
      by metis
  qed
next

  show "t \<cdot>t id_subst = t" for t
    by (induction t rule: term_induct) (auto simp: subst_return apply_subst_id_subst)
qed (simp add: subst_return apply_subst_id_subst)

sublocale finite_sorted_vars where
  subst = "(\<cdot>t)" and is_ground = is_ground and vars = vars and all_vars = all_vars and
  expr_sort = term_sort
proof unfold_locales
  fix t
  assume "all_vars t = {}"

  then show "\<forall>\<sigma>. subst t \<sigma> = t"
  proof (intro allI, induction t rule: term_induct)
    case (return x)

    then show ?case
      using all_vars_return
      by simp
  next
    case (Node n)

    then have "t \<cdot>t \<sigma> = t" if "t \<in> node_to_set n" for t
      using that
      unfolding all_vars_Node
      by blast

    then show ?case
      unfolding subst_Node
      using node.map_id_cong
      by metis
  qed
next
  fix t

  show "finite (all_vars t)"
    by (induction t rule: term_induct) (auto simp: all_vars_return all_vars_Node)
next
  fix t \<sigma>

  show "term_sort (t \<cdot>t \<sigma>) = term_sort t"
    by (cases t rule: term_cases) (auto simp: subst_return apply_subst.sort_apply_subst)
qed auto

sublocale subst_eq where
  subst = "(\<cdot>t)" and is_ground = is_ground and vars = all_vars
proof unfold_locales
  fix t \<sigma> \<sigma>'
  assume "\<And>x. x \<in> all_vars t \<Longrightarrow> x \<cdot>v \<sigma> = x \<cdot>v \<sigma>'"

  then show "t \<cdot>t \<sigma> = t \<cdot>t \<sigma>'"
  proof (induction t rule: term_induct)
    case (return x)

    then show ?case
      using all_vars_return
      by (simp add: subst_return)
  next
    case (Node n)

    have "t \<cdot>t \<sigma> = t \<cdot>t \<sigma>'" if "t \<in> node_to_set n" for t
      using Node that
      unfolding all_vars_Node
      by blast

    then show ?case
      by (auto intro: node.map_cong0)
  qed
qed

sublocale subst_ext where
  subst = "(\<cdot>t)" and is_ground = is_ground
  by unfold_locales

sublocale_ext sorted_vars_subst where
  base_is_ground = is_ground and base_subst = subst and base_vars = vars and
  base_all_vars = all_vars and base_sort = term_sort
  via sorted_substitution_action
proof unfold_locales
  assume exists_nonground: exists_nonground

  show "term_sort (x \<cdot>v \<sigma>) = var_sort x" for x \<sigma>
    using exists_nonground apply_subst.sort_apply_subst
    unfolding exists_nonground_iff_vars_exist
    by simp

  show "all_vars (x \<cdot>v id_subst) = {x}" for x
    using exists_nonground all_vars_return
    unfolding exists_nonground_iff_vars_exist
    by (simp add: apply_subst_id_subst)
next

  show "all_vars (t \<cdot>t \<sigma>) = \<Union> (all_vars ` (\<lambda>x. x \<cdot>v \<sigma>) ` all_vars t)" for t \<sigma>
    using subst_return all_vars_return all_vars_Node
    by (induction t rule: term_induct) auto
qed simp

sublocale base_vars_subst where subst = "(\<cdot>t)" and is_ground = is_ground and vars = all_vars
  by unfold_locales

sublocale is_renaming_imp where subst = "(\<cdot>t)" and is_ground = is_ground
proof unfold_locales
  fix \<rho>
  assume nonground: exists_nonground and "is_renaming \<rho>"

  then obtain \<rho>' where \<rho>': "\<rho> \<odot> \<rho>' = id_subst"
    unfolding is_renaming_def
    by blast

  show "inj (\<lambda>x. x \<cdot>v \<rho>) \<and> (\<forall>x. \<exists>x'. x \<cdot>v \<rho> = x' \<cdot>v id_subst)"
  proof (intro conjI injI allI)
    fix x y
    assume "x \<cdot>v \<rho> = y \<cdot>v \<rho>"

    then have "return x = return y"
      using \<rho>' base.all_vars.vars_id_subst base.comp_subst_iff nonground
      by (metis insertCI singletonD)

    then show "x = y"
      using return_inject nonground
      unfolding exists_nonground_iff_vars_exist
      by blast
  next
    fix x

    show "\<exists>x'. x \<cdot>v \<rho> = x' \<cdot>v id_subst"
      using \<rho>' apply_subst_id_subst subst_inv subst_reflects_return subst_return nonground
      unfolding exists_nonground_iff_vars_exist
      by metis
  qed
qed

sublocale_ext renaming_sorted_variables where base_sort = term_sort
  via sorted_substitution_action
proof unfold_locales
  fix t \<rho>
  assume \<rho>: "is_renaming \<rho>"

  show "all_vars (t \<cdot>t \<rho>) = rename \<rho> ` all_vars t"
  proof (cases exists_nonground)
    case True

    then show ?thesis
      using id_subst_rename[OF True \<rho>, symmetric] base.all_vars.vars_id_subst
      unfolding all_vars.vars_subst
      by auto
  next
    case False

    then show ?thesis
      by blast
  qed
qed


subsection \<open>Subterms\<close>

text \<open>A substitution maps the children of a node to the children of the substituted node, so it
  preserves the child relation and its transitive closure, the proper subterm relation. The proper
  subterm relation is acyclic since the child relation is well-founded.\<close>

lemma child_subst:
  assumes "(t, t') \<in> child"
  shows "(t \<cdot>t \<sigma>, t' \<cdot>t \<sigma>) \<in> child"
proof -

  obtain n where t': "t' = Node n" and t: "t \<in> node_to_set n"
    using assms
    by blast

  have "t \<cdot>t \<sigma> \<in> node_to_set (node_subst n \<sigma>)"
    using t
    by simp

  then show ?thesis
    unfolding t' subst_Node
    by blast
qed

lemma trancl_child_subst:
  assumes "(t, t') \<in> child\<^sup>+"
  shows "(t \<cdot>t \<sigma>, t' \<cdot>t \<sigma>) \<in> child\<^sup>+"
  using assms
proof (induction rule: trancl_induct)
  case (base t')

  then show ?case
    using child_subst
    by blast
next
  case (step t' t'')

  then show ?case
    using child_subst trancl_into_trancl
    by meson
qed

lemma occurs_var_rtrancl_child:
  assumes "occurs_var x t"
  shows "(return x, t) \<in> child\<^sup>*"
  using assms
  by (induction rule: occurs_var.induct) (auto intro: rtrancl_into_rtrancl)

lemma occurs_var_subst_not_self:
  assumes "occurs_var x t" "t \<noteq> return x"
  shows "t \<cdot>t \<sigma> \<noteq> return x \<cdot>t \<sigma>"
proof (rule notI)
  assume subst_eq: "t \<cdot>t \<sigma> = return x \<cdot>t \<sigma>"

  have "(return x, t) \<in> child\<^sup>+"
    using occurs_var_rtrancl_child[OF assms(1)] assms(2)
    by (simp add: rtrancl_eq_or_trancl)

  then have "(return x \<cdot>t \<sigma>, t \<cdot>t \<sigma>) \<in> child\<^sup>+"
    by (rule trancl_child_subst)

  then show False
    using wf_acyclic[OF wf_child] subst_eq
    unfolding acyclic_def
    by metis
qed

end

locale sorted_free_term_update =
  sorted_free_term where
    map_node = map_node and term_sort = term_sort and var_sort = var_sort and id_subst = id_subst +
  apply_subst: generic_apply_subst_update where
    guard = vars_exist and is_valid_update = is_sorted_update and id_subst = id_subst
  for
    map_node :: "'node \<Rightarrow> 'arrow \<Rightarrow> 'node" and
    term_sort :: "'t \<Rightarrow> 'sort" and
    var_sort :: "'v \<Rightarrow> 'sort" and
    id_subst :: 'subst
begin

declare apply_subst.subst_update_same [simp] apply_subst.subst_update_other [simp]

sublocale_ext sorted_subst_update_from_variables where base_sort = term_sort
  via subst_eq, sorted_abstract_substitution
  by unfold_locales (simp_all add: exists_nonground_iff_vars_exist)

sublocale_ext generic_create_renaming where
  base_subst = "(\<cdot>t)" and base_is_ground = is_ground
  via generic_subst_update
  by unfold_locales

sublocale_ext generic_vars_subst_update where
  base_subst = "(\<cdot>t)" and base_is_ground = is_ground and base_vars = all_vars
  via generic_subst_update
  by unfold_locales

end

locale sorted_free_term_grounding =
  sorted_free_term where
    map_node = map_node and term_sort = term_sort and id_subst = id_subst and var_sort = var_sort +
  view where to = to_ground and "from" = from_ground and is_viewable = is_ground +
  generic_sorted_exists_ground where is_ground = is_ground and expr_sort = term_sort
  for
    map_node :: "'node \<Rightarrow> 'arrow \<Rightarrow> 'node" and
    term_sort :: "'t \<Rightarrow> 'sort" and
    var_sort :: "'v \<Rightarrow> 'sort" and
    id_subst :: 'subst and
    to_ground :: "'t \<Rightarrow> 't\<^sub>G" and
    from_ground :: "'t\<^sub>G \<Rightarrow> 't"
begin

definition ground_sort :: "'t\<^sub>G \<Rightarrow> 'sort" where
  "ground_sort t\<^sub>G = term_sort (from_ground t\<^sub>G)"

sublocale_ext sorted_exists_ground
  via sorted_abstract_substitution
  by unfold_locales

sublocale_ext sorted_grounding where ground_sort = ground_sort
  via sorted_abstract_substitution
proof unfold_locales

  show "range term_sort = range ground_sort"
  proof (intro equalityI subsetI)
    fix s
    assume "s \<in> range term_sort"

    then obtain t where "term_sort t = s" and "is_ground t"
      using sorted_exists_ground
      by blast

    then have "ground_sort (to_ground t) = s"
      unfolding ground_sort_def
      by simp

    then show "s \<in> range ground_sort"
      by blast
  qed (auto simp: ground_sort_def)
qed (rule ground_sort_def)

end

text \<open>Free terms without variables, such as ground terms, consist of nodes only. All their terms are
  ground, so they are their own grounding and substitutions act trivially on them.\<close>

locale sorted_free_ground_term =
  sorted_free_term_functions where
    id_arrow = id_arrow and return = "\<lambda>_. undefined" and out = "Inr \<circ> node_of" and
    subst_arrow = "const id_arrow :: unit \<Rightarrow> 'arrow"
  for
    id_arrow :: 'arrow and
    node_of :: "'t \<Rightarrow> 'node"
begin

lemma Node_surj: "\<exists>n. t = Node n"
  using out_inverse[of t]
  by (metis comp_apply sum.simps(6))

sublocale sorted_free_term where
  return = "\<lambda>_. undefined" and out = "Inr \<circ> node_of" and
  apply_subst = trivial_apply_subst and subst_arrow = "const id_arrow" and
  comp_subst = trivial_comp_subst and id_subst = trivial_id_subst
  by unfold_locales auto

sublocale_ext sorted_free_term_update where subst_update = trivial_subst_update
  via sorted_free_term
  by unfold_locales simp_all

sublocale_ext all_ground
  via abstract_substitution
  using exists_nonground_iff_vars_exist
  by unfold_locales auto

sublocale_ext sorted_free_term_grounding where to_ground = id and from_ground = id
  via sorted_free_term
  by unfold_locales

end

text \<open>A grounding that commutes with the nodes is a view of the ground terms: on the ground terms,
  grounding and lifting back are inverse, which follows on the terms from the nodes, whose arguments
  the node maps convert one at a time. The ground terms are all nodes.\<close>

locale node_grounding =
  fixes
    Node :: "'node \<Rightarrow> 't" and
    ground_Node :: "'node\<^sub>G \<Rightarrow> 't\<^sub>G" and
    to_ground :: "'t \<Rightarrow> 't\<^sub>G" and
    from_ground :: "'t\<^sub>G \<Rightarrow> 't" and
    node_to_ground :: "'node \<Rightarrow> 'node\<^sub>G" and
    node_from_ground :: "'node\<^sub>G \<Rightarrow> 'node"
  assumes
    to_ground_Node: "\<And>n. to_ground (Node n) = ground_Node (node_to_ground n)" and
    from_ground_Node: "\<And>n. from_ground (ground_Node n) = Node (node_from_ground n)" and
    ground_Node_surj: "\<And>t\<^sub>G. \<exists>n. t\<^sub>G = ground_Node n"

locale sorted_free_term_node_grounding =
  sorted_free_term_functions where map_node = map_node and Node = Node +
  node_grounding where Node = Node
  for
    map_node :: "'node \<Rightarrow> 'arrow \<Rightarrow> 'node" and
    Node :: "'node \<Rightarrow> 't" +
  fixes ground_node_to_set
  assumes
    ground_node_to_set_to_ground:
      "\<And>n. ground_node_to_set (node_to_ground n) = to_ground ` node_to_set n" and
    node_to_set_from_ground:
      "\<And>n. node_to_set (node_from_ground n) = from_ground ` ground_node_to_set n" and
    node_from_to_ground:
      "\<And>n. (\<And>t. t \<in> node_to_set n \<Longrightarrow> from_ground (to_ground t) = t) \<Longrightarrow>
        node_from_ground (node_to_ground n) = n" and
    node_to_from_ground:
      "\<And>n. (\<And>t\<^sub>G. t\<^sub>G \<in> ground_node_to_set n \<Longrightarrow> to_ground (from_ground t\<^sub>G) = t\<^sub>G) \<Longrightarrow>
        node_to_ground (node_from_ground n) = n"
begin

sublocale view where to = to_ground and "from" = from_ground and is_viewable = is_ground
proof unfold_locales

  have "is_ground t \<and> to_ground t = t\<^sub>G" if "from_ground t\<^sub>G = t" for t t\<^sub>G
    using that
  proof (induction t arbitrary: t\<^sub>G rule: term_induct)
    case (return x)

    then show ?case
      using ground_Node_surj[of t\<^sub>G] from_ground_Node return_neq_Node
      by metis
  next
    case (Node n)

    obtain m where m: "t\<^sub>G = ground_Node m" and n: "n = node_from_ground m"
      using ground_Node_surj Node.prems from_ground_Node
      by fastforce

    have "is_ground (from_ground u\<^sub>G) \<and> to_ground (from_ground u\<^sub>G) = u\<^sub>G"
      if "u\<^sub>G \<in> ground_node_to_set m" for u\<^sub>G
      using Node.IH[of "from_ground u\<^sub>G" u\<^sub>G] that
      unfolding n node_to_set_from_ground
      by blast

    then show ?case
      unfolding m n is_ground_Node to_ground_Node node_to_set_from_ground
      by (simp add: node_to_from_ground)
  qed

  then show "to_ground (from_ground t\<^sub>G) = t\<^sub>G" and "is_ground (from_ground t\<^sub>G)" for t\<^sub>G
    by blast+
next

  show "from_ground (to_ground t) = t" if "is_ground t" for t
    using that
    by (induction t rule: term_induct)
      (auto simp: is_ground_return is_ground_Node to_ground_Node from_ground_Node
        intro: node_from_to_ground)
qed

end

locale sorted_free_term_view =
  sorted_free_term where
    map_node = map_node and term_sort = term_sort and var_sort = var_sort and id_subst = id_subst +
  view: sort_view where
    to = to and "from" = "from" and sort = term_sort and view_sort = view_sort +
  var_view: sort_view where
    to = to_var and "from" = from_var and sort = var_sort and view_sort = view_sort +
  view: right_monoid_action_homomorphism where
    comp = comp_subst and neutral = id_subst and action = view_subst and
    comp' = comp_subst and neutral' = id_subst and action' = subst and monoid_embed = id and
    embed = "from" +
  generic_view_apply_subst where
    apply_subst = apply_subst and view_apply_subst = view_apply_subst and from_var = from_var and
    from_base = "from" and guard = "\<exists>t. \<not> is_ground (from t)" +
  generic_sort_vars where
    all_vars = all_vars and var_sort = var_sort and to_var = to_var and from_view = "from" and
    view_sort = view_sort and sort_vars = sort_vars
  for
    map_node :: "'node \<Rightarrow> 'arrow \<Rightarrow> 'node" and
    term_sort :: "'ts \<Rightarrow> 'sort" and
    var_sort :: "'vs \<Rightarrow> 'sort" and
    id_subst :: 'subst and
    view_sort :: 'sort and
    to :: "'ts \<Rightarrow> 't" and
   "from" :: "'t \<Rightarrow> 'ts" and
    to_var :: "'vs \<Rightarrow> 'v" and
    from_var :: "'v \<Rightarrow> 'vs" and
    view_subst :: "'t \<Rightarrow> 'subst \<Rightarrow> 't" and
    view_apply_subst :: "'v \<Rightarrow> 'subst \<Rightarrow> 't" and
    sort_vars :: "'t \<Rightarrow> 'v set"
begin

no_named_notation term_subst: subst
named_notation sorted_term_subst: subst
named_notation term_subst: view_subst

abbreviation view_is_ground :: "'t \<Rightarrow> bool" where
  "view_is_ground t \<equiv> is_ground (from t)"

abbreviation view_all_vars :: "'t \<Rightarrow> 'vs set" where
  "view_all_vars t \<equiv> all_vars (from t)"

no_named_notation apply_subst: apply_subst
named_notation sorted_apply_subst: apply_subst
named_notation apply_subst: view_apply_subst

lemma from_view_subst: "from (t \<cdot>t \<sigma>) = from t \<cdot>ts \<sigma>"
  using view.embed_action
  by simp

sublocale_ext abstract_substitution_sort_view where view_is_ground = view_is_ground
  via view: sort_view, sorted_abstract_substitution
  by unfold_locales (auto simp flip: from_view_subst)

lemma "occurs_var x ts \<Longrightarrow> \<exists>t x. occurs_var x (from t)"
  using view.from_to occurs_var_vars_exist return sort_return var_view.exists_viewable
  by metis

lemma view_exists_nonground_iff_vars_exist: "(\<exists>t. \<not> view_is_ground t) \<longleftrightarrow> vars_exist"
proof -

  have "vars_exist \<Longrightarrow> \<exists>t x. occurs_var x (from t)"
    using view.from_to return sort_return var_view.exists_viewable
    by metis

  then show ?thesis
    by (auto simp: all_vars_def exists_nonground_iff_vars_exist[symmetric])
qed

lemma view_apply_subst_if_vars_exist:
  assumes vars_exist
  shows "x \<cdot>v \<sigma> = to (from_var x \<cdot>vs \<sigma>)"
  using assms view_apply_subst_apply_subst view.to_from view_exists_nonground_iff_vars_exist
  by metis

sublocale_ext base_substitution_sort_view
  via generic_abstract_substitution_sort_view, sorted_substitution_action
proof unfold_locales

  show "view_sort \<in> range_var_sort \<longleftrightarrow> view.exists_nonground"
    unfolding view_exists_nonground_iff_vars_exist exists_nonground_iff_vars_exist
    using var_view.from_is_viewable
    by blast
qed (simp_all add: view_apply_subst_if_vars_exist view_exists_nonground_iff_vars_exist
      sort_vars_filter)

text \<open>The terms of the view sort with all their variables.\<close>

sublocale_ext all_vars: based_substitution_all_vars_sort_view where view_vars = view_all_vars
  via abstract_substitution_sort_view, sorted_substitution_action
  by
    unfold_locales
    (simp_all add: exists_nonground_iff_vars_exist view_exists_nonground_iff_vars_exist)

lemma to_subst_eq:
  assumes "term_sort a = view_sort" "term_sort b = view_sort"
  shows "to (a \<cdot>ts \<sigma>) = to (b \<cdot>ts \<sigma>) \<longleftrightarrow> a \<cdot>ts \<sigma> = b \<cdot>ts \<sigma>"
  using assms
  by simp

lemma view_is_imgu:
  assumes "is_imgu \<mu> {{a, b}}" "term_sort a = view_sort" "term_sort b = view_sort"
  shows "view.is_imgu \<mu> {{to a, to b}}"
  using assms(1)
  unfolding view.is_imgu_two_iff is_imgu_two_iff view_subst_eq view.from_to[OF assms(2)]
    view.from_to[OF assms(3)] to_subst_eq[OF assms(2,3)] .

lemma from_var_view_rename:
  assumes nonground: "view.exists_nonground" and \<rho>: "is_renaming \<rho>"
  shows "from_var (view.rename \<rho> y) = rename \<rho> (from_var y)"
proof -

  have vars_exist: vars_exist and exists_nonground: exists_nonground
    using nonground
    unfolding view_exists_nonground_iff_vars_exist exists_nonground_iff_vars_exist
    by simp_all

  let ?x = "rename \<rho> (from_var y)"
  let ?z = "to_var ?x"

  have from_z: "from_var ?z = ?x"
    using rename_sort[OF exists_nonground \<rho>]
    by simp

  have y_\<rho>: "y \<cdot>v \<rho> = view.Var ?z"
    unfolding view_apply_subst_if_vars_exist[OF vars_exist] from_z
      id_subst_rename[OF exists_nonground \<rho>] ..

  have unique: "x' = ?z" if "y \<cdot>v \<rho> = view.Var x'" for x'
  proof -

    have "view.Var x' = view.Var ?z"
      unfolding that[symmetric] y_\<rho> ..

    then show ?thesis
      unfolding view_apply_subst_if_vars_exist[OF vars_exist] apply_subst_id_subst[OF vars_exist]
      by (simp add: sort_return[OF vars_exist] return_inject[OF vars_exist])
  qed

  have rename_y: "view.rename \<rho> y = ?z"
    unfolding view.rename_def[OF \<rho>]
    using y_\<rho> unique
    by (rule some_equality)

  show ?thesis
    unfolding rename_y from_z ..
qed

lemma from_var_sort_vars: "from_var ` sort_vars t \<subseteq> all_vars (from t)"
  by (auto simp: sort_vars_filter)

lemma view_renames_apart:
  assumes
    apart: "renames_apart \<rho> V W" and
    V': "from_var ` V' \<subseteq> V" and
    W': "from_var ` W' \<subseteq> W"
  shows "view.renames_apart \<rho> V' W'"
  unfolding view.renames_apart_def
proof (intro conjI ballI impI)

  show \<rho>: "is_renaming \<rho>"
    using apart
    unfolding renames_apart_def
    by simp

  fix y
  assume "y \<in> W'" and nonground: "view.exists_nonground"

  then have "rename \<rho> (from_var y) \<notin> V"
    using apart W'
    unfolding renames_apart_def view_exists_nonground_iff_vars_exist exists_nonground_iff_vars_exist
    by blast

  then show "view.rename \<rho> y \<notin> V'"
    using V'
    unfolding from_var_view_rename[OF nonground \<rho>, symmetric]
    by blast
qed

lemma not_view_is_Var:
  assumes "\<not> is_var (from u)"
  shows "\<not> view.is_Var u"
proof
  assume "view.is_Var u"

  then obtain x where u: "u = view.Var x" and nonground: "view.exists_nonground"
    by blast

  have vars_exist: vars_exist
    using nonground
    unfolding view_exists_nonground_iff_vars_exist .

  have "from u = return (from_var x)"
    unfolding u view_apply_subst_if_vars_exist[OF vars_exist] apply_subst_id_subst[OF vars_exist]
    by (simp add: sort_return[OF vars_exist])

  with assms show False
    by (simp add: out_return[OF vars_exist])
qed

end

text \<open>If some term is a variable, the view has a term variable (\<^locale>\<open>view_var\<close>): the
  variables of the view sort.\<close>

locale sorted_free_term_view_var =
  sorted_free_term_view +
  assumes vars_exist: vars_exist
begin

sublocale_ext all_vars.view: view_var
  via all_vars.view: based_substitution_all_vars_view
proof unfold_locales

  show view.exists_nonground
    using vars_exist view_exists_nonground_iff_vars_exist
    by simp
next

  show "\<exists>x. view.is_view_sort (x \<cdot>vs id_subst)"
    using var_view.exists_viewable apply_subst_id_subst[OF vars_exist] sort_return[OF vars_exist]
    by simp
qed

end

text \<open>Updating a substitution at a variable of the view sort with a term of the view sort updates it
  at the variable and the term the view comes from.\<close>

locale sorted_free_term_view_update =
  sorted_free_term_view where
    map_node = map_node and term_sort = term_sort and var_sort = var_sort and
    id_subst = id_subst +
  sorted_free_term_update where
    map_node = map_node and term_sort = term_sort and var_sort = var_sort and id_subst = id_subst
  for
    map_node :: "'node \<Rightarrow> 'arrow \<Rightarrow> 'node" and
    term_sort :: "'ts \<Rightarrow> 'sort" and
    var_sort :: "'vs \<Rightarrow> 'sort" and
    id_subst :: 'subst
begin

no_named_notation subst_update: subst_update

sublocale_ext base_ground_subst_update_sort_view
  via substitution_sort_view
  by unfold_locales

text \<open>The terms of the view sort with all their variables are updated as the terms they come
  from, at the variables of the view sort.\<close>

sublocale_ext all_vars: based_ground_subst_update_all_vars_sort_view where
  view_vars = view_all_vars
  via abstract_substitution_sort_view, sorted_substitution_action
  by
    unfold_locales
    (simp_all add: exists_nonground_iff_vars_exist view_exists_nonground_iff_vars_exist)

end

locale sorted_free_term_view_grounding =
  sorted_free_term_grounding where
    map_node = map_node and term_sort = term_sort and var_sort = var_sort and
    to_ground = to_ground +
  sorted_free_term_view where
    map_node = map_node and term_sort = term_sort and
    to = to and to_var = to_var and var_sort = var_sort +
  view.ground: view where
    to = view_to_ground and "from" = view_from_ground and is_viewable = view_is_ground
  for
    map_node :: "'node \<Rightarrow> 'arrow \<Rightarrow> 'node" and
    term_sort :: "'ts \<Rightarrow> 'sort" and
    var_sort :: "'vs \<Rightarrow> 'sort" and
    to_ground :: "'ts \<Rightarrow> 'ts\<^sub>G" and
    to :: "'ts \<Rightarrow> 't" and
    to_var :: "'vs \<Rightarrow> 'v" and
    view_to_ground :: "'t \<Rightarrow> 't\<^sub>G" and
    view_from_ground :: "'t\<^sub>G \<Rightarrow> 't"
begin

sublocale_ext sorted_abstract_substitution_grounding_view
  via abstract_substitution_sort_view, sorted_grounding
  by unfold_locales

end

end
