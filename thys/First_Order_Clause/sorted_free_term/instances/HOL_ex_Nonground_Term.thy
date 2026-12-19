theory HOL_ex_Nonground_Term
  imports
    HOL_ex_Ground_Term
    Abstract_Substitution_Instances.Substitution_HOL_ex_Unification_Definitions
begin


section \<open>First-order terms as binary trees\<close>

type_synonym 'v trm_node = "('v, 'v trm) term_node"

fun trm_out :: "'v trm \<Rightarrow> 'v + 'v trm_node" where
  "trm_out (Var x) = Inl x"
| "trm_out (Const c) = Inr (Const_Node c)"
| "trm_out (Comb M N) = Inr (Comb_Node M N)"

fun trm_Node :: "'v trm_node \<Rightarrow> 'v trm" where
  "trm_Node (Const_Node c) = Const c"
| "trm_Node (Comb_Node M N) = Comb M N"

abbreviation subst_of :: "'v \<Rightarrow> 'v trm \<Rightarrow> 'v subst" where
  "subst_of x e \<equiv> subst_update (x, e) subst_id"

lemma has_vars_trm_out [simp]: "\<exists>e x. trm_out e = Inl x"
  by (metis trm_out.simps(1))

fun gtrm_of_trm :: "'v trm \<Rightarrow> 'v gtrm" where
  "gtrm_of_trm (Const c) = GConst c"
| "gtrm_of_trm (Comb M N) = GComb (gtrm_of_trm M) (gtrm_of_trm N)"

fun trm_of_gtrm :: "'v gtrm \<Rightarrow> 'v trm" where
  "trm_of_gtrm (GConst c) = Const c"
| "trm_of_gtrm (GComb l r) = Comb (trm_of_gtrm l) (trm_of_gtrm r)"

interpretation trm: term_base where
  return = Var and
  Node = trm_Node and
  out = trm_out and
  apply_subst = apply_subst and
  subst_arrow = "\<lambda>\<sigma> t. t \<cdot> \<sigma>" and
  comp_subst = "(\<odot>)" and
  id_subst = subst_id and
  subst_update = subst_update' and
  subst_of = subst_of and
  to_ground = gtrm_of_trm and
  from_ground = trm_of_gtrm and
  ground_Node = gtrm_Node
proof unfold_locales

  show "wf {(t, trm_Node n) | t n. t \<in> set_term_node n}"
    by (rule wf_child_measure[where size = size]) (auto elim!: term_node.set_cases)
next

  show
    "trm_Node n \<cdot> \<sigma> = trm_Node (map_term_node (\<lambda>t. t \<cdot> \<sigma>) n)"
    "trm_out (trm_Node n) = Inr n"
    for n :: "'v trm_node" and \<sigma> :: "'v subst"
    by (cases n; auto simp: subst.rep_eq)+
next
  fix x y :: 'v and u :: "'v trm" and \<sigma> \<sigma>' :: "'v subst"

  show
    "Var x \<cdot> subst_id = Var x"
    "Var x \<cdot> \<sigma> \<odot> \<sigma>' = Var x \<cdot> \<sigma> \<cdot> \<sigma>'"
    "Var x \<cdot> subst_update (x, u) \<sigma> = u"
    "x \<noteq> y \<Longrightarrow> Var x \<cdot> subst_update (y, u) \<sigma> = Var x \<cdot> \<sigma>"
    by (transfer; simp)+
next
  fix x y :: 'v and u :: "'v trm"

  show "apply_subst x (subst_of x u) = u"
    by (transfer; simp)

  show "x \<noteq> y \<Longrightarrow> apply_subst x (subst_of y u) = apply_subst x subst_id"
    by (transfer; simp)
next
  fix \<sigma> \<sigma>' :: "'v subst"
  assume "\<And>x. Var x \<cdot> \<sigma> = Var x \<cdot> \<sigma>'"

  then show "\<sigma> = \<sigma>'"
    by (rule subst_ext)
next

  show "gtrm_of_trm (trm_Node n) = gtrm_Node (map_term_node gtrm_of_trm n)" for n :: "'v trm_node"
    by (cases n) simp_all
next

  show "trm_of_gtrm (gtrm_Node n) = trm_Node (map_term_node trm_of_gtrm n)" for n :: "'v gtrm_node"
    by (cases n) simp_all
next

  show "\<exists>n. t\<^sub>G = gtrm_Node n" for t\<^sub>G :: "'v gtrm"
    by (rule gtrm.Node_surj)
qed (auto elim!: trm_out.elims split: sum.splits)

interpretation_ext trm: sorted_free_term_context_view_critical_pairs where
  return = "Var :: 'v :: infinite \<Rightarrow> 'v trm"
  via
    sorted_free_term_context_view_substitution,
    generic_create_renaming,
    sorted_free_term_unification
  by unfold_locales (auto simp: infinite_UNIV)

text \<open>The binary trees have variables (\<^locale>\<open>sorted_free_term_view_var\<close>).\<close>

interpretation_ext trm: sorted_free_term_view_var where
  return = "Var :: 'v :: infinite \<Rightarrow> 'v trm"
  via sorted_free_term_view
  by unfold_locales (rule has_vars_trm_out)

text \<open>The Knuth--Bendix order of the binary trees, with its weights and precedence as parameters.\<close>

locale_ext trm_ground_total_kbo =
  trm: sorted_free_term_base_total_kbo +
  gtrm: sorted_free_ground_term_base_total_kbo
  via registered
    sorted_free_term_base,
    sorted_free_ground_term_base

end
