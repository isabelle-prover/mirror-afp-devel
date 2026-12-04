theory Levelled_Ground_Term
  imports Levelled_Term_Node
begin


section \<open>Ground levelled terms\<close>

datatype 'f lgterm = LGFun 'f "(nat \<times> 'f lgterm) list"

type_synonym 'f lgexpr = "nat \<times> 'f lgterm"

type_synonym 'f lgexpr_node = "('f, 'f lgterm) lterm_node"

abbreviation lgexpr_Node :: "'f lgexpr_node \<Rightarrow> 'f lgexpr" where
  "lgexpr_Node \<equiv> lnode_expr LGFun"

fun node_of_lgexpr :: "'f lgexpr \<Rightarrow> 'f lgexpr_node" where
  "node_of_lgexpr (l, LGFun f as) = LNode l f as"

interpretation lgterm: lterm_ground_base where
  LFun = LGFun and
  node_of = node_of_lgexpr and
  l = l
  for l
proof unfold_locales

  show "(Inr \<circ> node_of_lgexpr) (lgexpr_Node n) = Inr n" for n :: "'f lgexpr_node"
    by (cases n) simp
next

  show "case_sum (\<lambda>_. undefined) lgexpr_Node ((Inr \<circ> node_of_lgexpr) e) = e" for e :: "'f lgexpr"
    by (cases e; cases "snd e") simp
next

  show "level (lgexpr_Node n) = lnode_level n" for n :: "'f lgexpr_node"
    by (cases n) simp
next

  show "wf {(e, lgexpr_Node n) | e n. e \<in> lnode_to_set n}"
  proof (rule wf_child_measure[where size = "\<lambda>e. size (snd e)"])

    have "size u < size (LGFun f as)" if "(d, u) \<in> set as" for f d and u :: "'f lgterm" and as
      using that
      by (induction as) auto

    then show "size (snd e) < size (snd (lgexpr_Node n))" if "e \<in> lnode_to_set n"
      for e and n :: "'f lgexpr_node"
      using that
      by (cases n) (fastforce simp: lnode_to_set_def)
  qed
qed auto

end
