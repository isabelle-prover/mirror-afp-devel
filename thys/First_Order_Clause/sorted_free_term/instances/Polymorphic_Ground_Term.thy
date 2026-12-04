theory Polymorphic_Ground_Term
  imports
    Polymorphic_Term_Node
    Ground_Term
begin

datatype ('tyf, 'f) pgterm =
  PGFun (fun_sym: 'f) (type_args: "'tyf gterm list") (args: "('tyf, 'f) pgterm list")

type_synonym ('tyf, 'f) pgexpr = "'tyf gterm + ('tyf, 'f) pgterm"

type_synonym ('tyf, 'f) pgexpr_node = "('tyf, 'f, 'tyf gterm, ('tyf, 'f) pgterm) pterm_node"

abbreviation pgexpr_Node :: "('tyf, 'f) pgexpr_node \<Rightarrow> ('tyf, 'f) pgexpr" where
  "pgexpr_Node \<equiv> pnode_expr GFun PGFun"

fun node_of_pgterm ::
  "('tyf, 'f) pgterm \<Rightarrow> ('f, 'tyf gterm, ('tyf, 'f) pgterm) pterm_term_node" where
  "node_of_pgterm (PGFun f \<tau>s ts) = Term_Node f \<tau>s ts"

abbreviation node_of_pgexpr :: "('tyf, 'f) pgexpr \<Rightarrow> ('tyf, 'f) pgexpr_node" where
  "node_of_pgexpr \<equiv> map_sum node_of_gterm node_of_pgterm"

fun pgexpr_size :: "('tyf, 'f) pgexpr \<Rightarrow> nat" where
  "pgexpr_size (Inl \<tau>) = size \<tau>"
| "pgexpr_size (Inr t) = size t"

interpretation pgterm: pterm_ground_base where
  TFun = GFun and
  PFun = PGFun and
  node_of = node_of_pgexpr
proof unfold_locales

  show
    "(Inr \<circ> node_of_pgexpr) (pgexpr_Node n) = Inr n"
    "pterm_sort.sort (pgexpr_Node n) = pterm_sort.sort n"
    for n :: "('tyf, 'f) pgexpr_node"
    by (cases n rule: pterm_node_exhaust; simp)+
next

  show "case_sum (\<lambda>_. undefined) pgexpr_Node ((Inr \<circ> node_of_pgexpr) e) = e"
    for e :: "('tyf, 'f) pgexpr"
  proof (cases e)
    case (Inl \<tau>)

    then show ?thesis
      by (cases \<tau>) simp
  next
    case (Inr t)

    then show ?thesis
      by (cases t) simp
  qed
next

  show "wf {(e, pgexpr_Node n) | e n. e \<in> pterm_node.to_set n}"
  proof (rule wf_child_measure[where size = pgexpr_size])

    show "pgexpr_size e < pgexpr_size (pgexpr_Node n)" if "e \<in> pterm_node.to_set n"
      for e and n :: "('tyf, 'f) pgexpr_node"
      using that
      by
        (cases n rule: pterm_node_exhaust)
        (auto simp: size_simp1 elem_size_size_list_size less_Suc_eq trans_less_add1 trans_less_add2)
  qed
qed auto

end
