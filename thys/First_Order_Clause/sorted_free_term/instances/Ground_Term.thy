theory Ground_Term
  imports
    "Regular_Tree_Relations.Ground_Terms"
    Term_Node
begin


section \<open>Ground terms\<close>

type_synonym 'f gterm_node = "('f, 'f gterm) term_node"

fun node_of_gterm :: "'f gterm \<Rightarrow> 'f gterm_node" where
  "node_of_gterm (GFun f ts) = Node f ts"

abbreviation gterm_Node :: "'f gterm_node \<Rightarrow> 'f gterm" where
  "gterm_Node \<equiv> case_term_node GFun"

interpretation gterm: term_ground_base where
  Fun = GFun and
  node_of = node_of_gterm
proof unfold_locales

  show "wf {(t, gterm_Node n) | t n. t \<in> set_term_node n}"
    by (rule wf_child_measure[where size = size]) (auto elim!: term_node.set_cases simp: size_simp1)
next

  show "(Inr \<circ> node_of_gterm) (gterm_Node n) = Inr n" for n :: "'f gterm_node"
    by (cases n) simp
next

  show "case_sum (\<lambda>_. undefined) gterm_Node ((Inr \<circ> node_of_gterm) t) = t" for t :: "'f gterm"
    by (cases t) simp
qed auto

end
