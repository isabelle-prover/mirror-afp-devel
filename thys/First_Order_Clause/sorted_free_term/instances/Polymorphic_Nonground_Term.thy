theory Polymorphic_Nonground_Term
  imports
    Polymorphic_Ground_Term
    Nonground_Term
begin


section \<open>Polymorphic terms with monomorphic type arguments\<close>

datatype ('tyf, 'tyv, 'f, 'v) pterm =
  PVar 'v |
  PFun 'f "('tyf, 'tyv) term list" "('tyf, 'tyv, 'f, 'v) pterm list"

type_synonym ('tyf, 'tyv, 'f, 'v) pexpr = "('tyf, 'tyv) term + ('tyf, 'tyv, 'f, 'v) pterm"

type_synonym ('tyf, 'tyv, 'f, 'v) pterm_subst = "('v \<Rightarrow> ('tyf, 'tyv, 'f, 'v) pterm)"

type_synonym ('tyf, 'tyv, 'f, 'v) psubst = "('tyf, 'tyv) subst \<times> ('tyf, 'tyv, 'f, 'v) pterm_subst"

type_synonym ('tyf, 'tyv, 'f, 'v) pexpr_node =
  "('tyf, 'f, ('tyf, 'tyv) term, ('tyf, 'tyv, 'f, 'v) pterm) pterm_node"

fun pterm_out ::
  "('tyf, 'tyv, 'f, 'v) pterm \<Rightarrow>
    'v + ('f, ('tyf, 'tyv) term, ('tyf, 'tyv, 'f, 'v) pterm) pterm_term_node" where
  "pterm_out (PVar x) = Inl x"
| "pterm_out (PFun f \<tau>s ts) = Inr (Term_Node f \<tau>s ts)"

abbreviation pexpr_return :: "'tyv + 'v \<Rightarrow> ('tyf, 'tyv, 'f, 'v) pexpr" where
  "pexpr_return \<equiv> map_sum Var PVar"

abbreviation pexpr_Node :: "('tyf, 'tyv, 'f, 'v) pexpr_node \<Rightarrow> ('tyf, 'tyv, 'f, 'v) pexpr" where
  "pexpr_Node \<equiv> pnode_expr Fun PFun"

abbreviation pexpr_out ::
  "('tyf, 'tyv, 'f, 'v) pexpr \<Rightarrow> ('tyv + 'v) + ('tyf, 'tyv, 'f, 'v) pexpr_node" where
  "pexpr_out \<equiv> out_sum term_out pterm_out"

lemma has_vars_pterm_out [simp]: "\<exists>e x. pterm_out e = Inl x"
  by (metis pterm_out.simps(1))

lemma has_vars_pexpr_out [simp]: "\<exists>e x. pexpr_out e = Inl x"
  by (metis out_sum.simps(1) term_out.simps(1) map_sum.simps(1))

text \<open>A term substitution acts on the variables of a term.\<close>

primrec pterm_subst ::
  "('tyf, 'tyv, 'f, 'v) pterm \<Rightarrow> ('tyf, 'tyv, 'f, 'v) pterm_subst \<Rightarrow> ('tyf, 'tyv, 'f, 'v) pterm"
  (infixl \<open>\<cdot>\<^sub>p\<close> 69) where
  "PVar x \<cdot>\<^sub>p \<sigma> = \<sigma> x"
| "PFun f \<tau>s ts \<cdot>\<^sub>p \<sigma> = PFun f \<tau>s (map (\<lambda>t. t \<cdot>\<^sub>p \<sigma>) ts)"

definition pterm_subst_compose ::
  "('tyf, 'tyv, 'f, 'v) pterm_subst \<Rightarrow> ('tyf, 'tyv, 'f, 'v) pterm_subst \<Rightarrow>
    ('tyf, 'tyv, 'f, 'v) pterm_subst" (infixl \<open>\<odot>\<^sub>p\<close> 70) where
  "\<sigma> \<odot>\<^sub>p \<sigma>' = (\<lambda>x. \<sigma> x \<cdot>\<^sub>p \<sigma>')"

fun pgterm_of_pterm where
  "pgterm_of_pterm (PFun f \<alpha>s ts) = PGFun f (map gterm_of_term \<alpha>s) (map pgterm_of_pterm ts)"

fun pterm_of_pgterm where
  "pterm_of_pgterm (PGFun f \<alpha>s ts) = PFun f (map term_of_gterm \<alpha>s) (map pterm_of_pgterm ts)"

text \<open>The polymorphic terms are free terms of two sorts (\<^locale>\<open>two_sorted_free_term\<close>): the
  types act on the types and on the terms, the term substitutions on the terms.\<close>

interpretation pterm: two_sorted_free_term where
  first = Type_Sort and second = Term_Sort and left_node_to_set = set_term_node and
  left_map_node = term_node_map and left_node_shape = node_shape and left_node_args = node_args and
  left_node_update = node_update and left_plug = plug and left_node_frame = node_frame and
  left_frame_index = frame_index and left_frame_to_set = set_term_frame and
  left_map_frame = term_frame_map and right_bimap = map_pterm_term_node and
  right_first_to_set = set1_pterm_term_node and right_second_to_set = set2_pterm_term_node and
  right_node_shape = pterm_term_node_shape and right_node_args = pterm_term_node_args and
  right_node_update = pterm_term_node_update and right_plug = pterm_term_plug and
  right_node_frame = pterm_term_node_frame and right_frame_index = pterm_term_frame_index and
  right_hole_sort = pterm_term_hole_sort and
  right_frame_to_set = pterm_term_frame_bifunctor.to_set and
  right_map_frame = pterm_term_frame_bifunctor.map and left_return = Var and right_return = PVar and
  left_Node = "case_term_node Fun" and right_Node = "case_pterm_term_node PFun" and
  left_out = term_out and right_out = pterm_out and first_comp = "(\<odot>)" and
  second_comp = "(\<odot>\<^sub>p)" and first_apply = "(\<cdot>)" and second_apply = "(\<cdot>\<^sub>p)"
proof unfold_locales

  show "wf {(t, case_pterm_term_node PFun n) | t n. t \<in> set2_pterm_term_node n}"
  proof (rule wf_child_measure[where size = size])

    show "size t < size (case_pterm_term_node PFun n)" if "t \<in> set2_pterm_term_node n" for t n
      using that
      by (cases n) (auto simp: elem_size_size_list_size less_Suc_eq trans_less_add2)
  qed
next

  show "case_sum PVar (case_pterm_term_node PFun) (pterm_out t) = t" for t
    by (cases t) simp_all
qed (auto simp: subst_compose pterm_subst_compose_def
    split: term.splits pterm.splits term_node.splits pterm_term_node.splits)

text \<open>A type substitution acts on the type arguments of a term.\<close>

lemma pterm_lifted_apply_simps [simp]:
  "pterm.lifted_apply (PVar x) \<sigma> = PVar x"
  "pterm.lifted_apply (PFun f \<tau>s ts) \<sigma> =
    PFun f (map (\<lambda>\<tau>. \<tau> \<cdot> \<sigma>) \<tau>s) (map (\<lambda>t. pterm.lifted_apply t \<sigma>) ts)"
  using pterm.lifted_apply_return[of x \<sigma>] pterm.lifted_apply_Node[of "Term_Node f \<tau>s ts" \<sigma>]
  by simp_all

text \<open>A substitution acts on types and on the type arguments of the symbols by its type part, and
  on the term variables by its term part.\<close>

lemma pterm_arrow_type: "fst (pterm.arrow \<sigma>) \<tau> = \<tau> \<cdot> fst \<sigma>"
  by (simp add: pterm.arrow_def)

lemma pterm_arrow_PVar: "snd (pterm.arrow \<sigma>) (PVar x) = snd \<sigma> x"
  by (simp add: pterm.arrow_def)

lemma pterm_arrow_PFun:
  "snd (pterm.arrow \<sigma>) (PFun f \<tau>s ts) =
    PFun f (map (\<lambda>\<tau>. \<tau> \<cdot> fst \<sigma>) \<tau>s) (map (snd (pterm.arrow \<sigma>)) ts)"
  by (simp add: pterm.arrow_def)

interpretation_ext pterm: pterm_base where
  TFun = Fun and PFun = PFun and TGFun = GFun and PGFun = PGFun and
  type_to_ground = gterm_of_term and term_to_ground = pgterm_of_pterm and
  type_from_ground = term_of_gterm and term_from_ground = pterm_of_pgterm
  via registered sorted_free_term_update, sorted_free_term_unification
proof unfold_locales

  show
    "map_sum gterm_of_term pgterm_of_pterm (pexpr_Node n) =
      pgexpr_Node
        (map_sum (map_term_node gterm_of_term)
          (map_pterm_term_node gterm_of_term pgterm_of_pterm) n)"
    for n :: "('tyf, 'tyv, 'f, 'v) pexpr_node"
    by (cases n rule: pterm_node_exhaust) simp_all
next

  show
    "map_sum term_of_gterm pterm_of_pgterm (pgexpr_Node n) =
      (pexpr_Node
        (map_sum (map_term_node term_of_gterm)
          (map_pterm_term_node term_of_gterm pterm_of_pgterm) n)
        :: ('tyf, 'tyv, 'f, 'v) pexpr)"
    for n :: "('tyf, 'f) pgexpr_node"
    by (cases n rule: pterm_node_exhaust) simp_all
next

  show "\<exists>n. e\<^sub>G = pgexpr_Node n" for e\<^sub>G :: "('tyf, 'f) pgexpr"
    by (rule pgterm.Node_surj)
qed

text \<open>Not every expression is ground.\<close>

lemma pterm_exists_nonground: "\<exists>e :: ('tyf, 'tyv, 'f, 'v) pexpr. \<not> pterm.is_ground e"
  by (rule pterm.exists_nonground_iff_vars_exist[THEN iffD2, OF has_vars_pexpr_out])

interpretation_ext pterm: sorted_free_term_context_view_critical_pairs where
  return =
    "pexpr_return :: 'tyv :: infinite + 'v :: infinite \<Rightarrow> ('tyf, 'tyv, 'f, 'v) pexpr"
  via
    sorted_free_term_context_view_substitution,
    generic_create_renaming,
    sorted_free_term_unification
  by unfold_locales (rule pterm_sort.infinite_sort[OF infinite_UNIV infinite_UNIV])

text \<open>The expressions have variables (\<^locale>\<open>sorted_free_term_view_var\<close>).\<close>

interpretation_ext pterm: sorted_free_term_view_var where
  return =
    "pexpr_return :: 'tyv :: infinite + 'v :: infinite \<Rightarrow> ('tyf, 'tyv, 'f, 'v) pexpr"
  via sorted_free_term_view
  by unfold_locales (rule has_vars_pexpr_out)

locale_ext pterm_ground_total_kbo =
  pterm: sorted_free_term_base_total_kbo where
    return = "pexpr_return :: 'tyv + 'v \<Rightarrow> ('tyf, 'tyv, 'f, 'v) pexpr" +
  pgterm: sorted_free_ground_term_base_total_kbo
  via registered
    sorted_free_term_base,
    sorted_free_ground_term_base

end
