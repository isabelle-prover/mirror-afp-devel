theory HOL_ex_Ground_Term
  imports HOL_ex_Term_Node
begin

datatype 'a gtrm = GConst 'a | GComb "'a gtrm" "'a gtrm"

type_synonym 'f gtrm_node = "('f, 'f gtrm) term_node"

fun node_of_gtrm :: "'f gtrm \<Rightarrow> 'f gtrm_node" where
  "node_of_gtrm (GConst c) = Const_Node c"
| "node_of_gtrm (GComb l r) = Comb_Node l r"

fun gtrm_Node :: "'f gtrm_node \<Rightarrow> 'f gtrm" where
  "gtrm_Node (Const_Node c) = GConst c"
| "gtrm_Node (Comb_Node l r) = (GComb l r)"

interpretation gtrm: term_ground_base where
  Node = gtrm_Node and
  node_of = node_of_gtrm
proof unfold_locales

  show "wf {(t, gtrm_Node n) | t n. t \<in> set_term_node n}"
    by (rule wf_child_measure[where size = size]) (auto elim!: term_node.set_cases)
next

  show "(Inr \<circ> node_of_gtrm) (gtrm_Node n) = Inr n" for n :: "'f gtrm_node"
    by (cases n) auto
next

  show "case_sum (\<lambda>_. undefined) gtrm_Node ((Inr \<circ> node_of_gtrm) t) = t" for t :: "'f gtrm"
    by (cases t) simp_all
qed auto

end
