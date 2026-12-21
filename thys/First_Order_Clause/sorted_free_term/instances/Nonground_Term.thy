theory Nonground_Term
  imports Ground_Term
begin


section \<open>First-order terms\<close>

text \<open>The canonical instance: @{typ "('f, 'v) term"} with functional substitutions, the substitution
  monoid of \<^theory>\<open>First_Order_Terms.Term\<close>, and one sort. The substitution is the library's \<open>(\<cdot>)\<close> itself,
  so the generic \<open>term.unify\<close> speaks about the same substitution as the concrete algorithm of
  \<open>First_Order_Terms.Unification\<close>.\<close>

type_synonym ('f, 'v) term_node =  "('f, ('f, 'v) term) term_node"

fun term_out :: "('f, 'v) term \<Rightarrow> 'v + ('f, 'v) term_node" where
  "term_out (Var x) = Inl x"
| "term_out (Fun f ts) = Inr (Node f ts)"

abbreviation term_Node :: "('f, 'v) term_node \<Rightarrow> ('f, 'v) term" where
  "term_Node \<equiv> case_term_node Fun"

abbreviation subst_of :: "'v \<Rightarrow> ('f, 'v) term \<Rightarrow> ('f, 'v) subst" where
  "subst_of x e \<equiv> Var(x := e)"

named_notation comp_subst: subst_compose

lemma has_vars_term_out [simp]: "\<exists>e x. term_out e = Inl x"
  by (metis term_out.simps(1))

interpretation "term": term_base where
  return = Var and
  Fun = Fun and
  out = term_out and
  apply_subst = fun_apply and
  subst_arrow = "\<lambda>\<sigma> t. t \<cdot> \<sigma>" and
  comp_subst = "(\<odot>)" and
  id_subst = Var and
  subst_update = fun_upd and
  subst_of = subst_of and
  to_ground = gterm_of_term and
  from_ground = term_of_gterm and
  GFun = GFun
proof unfold_locales

  show "wf {(t, term_Node n) | t n. t \<in> set_term_node n}"
    by (rule wf_child_measure[where size = size]) (auto elim!: term_node.set_cases simp: size_simp1)
next

  show
    "term_Node n \<cdot> \<sigma> = term_Node (map_term_node (\<lambda>t. t \<cdot> \<sigma>) n)"
    "term_out (term_Node n) = Inr n"
    for n :: "('f, 'v) term_node" and \<sigma> :: "('f, 'v) subst"
    by (cases n; auto)+
next

  show "gterm_of_term (term_Node n) = gterm_Node (map_term_node gterm_of_term n)"
    for n :: "('f, 'v) term_node"
    by (cases n) simp
next

  show "term_of_gterm (gterm_Node n) = term_Node (map_term_node term_of_gterm n)"
    for n :: "'f gterm_node"
    by (cases n) simp
next

  show "\<exists>n. t\<^sub>G = gterm_Node n" for t\<^sub>G :: "'f gterm"
    by (rule gterm.Node_surj)
qed (auto elim!: term_out.elims simp: subst_compose split: sum.splits)

text \<open>Not every term is ground.\<close>

lemma term_exists_nonground: "\<exists>t :: ('f, 'v) term. \<not> term.is_ground t"
  by (rule term.exists_nonground_iff_vars_exist[THEN iffD2, OF has_vars_term_out])

interpretation_ext "term": sorted_free_term_context_view_critical_pairs where
  return = "Var :: 'v :: infinite \<Rightarrow> ('f, 'v) term"
  via
    sorted_free_term_context_view_substitution,
    generic_create_renaming,
    sorted_free_term_unification
  by unfold_locales (auto simp: infinite_UNIV)

text \<open>The terms have variables (\<^locale>\<open>sorted_free_term_view_var\<close>).\<close>

interpretation_ext "term": sorted_free_term_view_var where
  return = "Var :: 'v :: infinite \<Rightarrow> ('f, 'v) term"
  via sorted_free_term_view
  by unfold_locales (rule has_vars_term_out)

text \<open>The Knuth--Bendix order of the terms and of the ground terms, with its weights and a total
  precedence as parameters.\<close>

(* TODO: general Knuth--Bendix locales (quasi-precedence, subterm coefficients) for the other
   term instances: polymorphic, levelled, HOL_ex. *)
locale_ext term_general_kbo =
  "term": sorted_free_term_grounded_general_kbo
  via registered sorted_free_term_context_view_grounding

locale_ext term_ground_total_kbo =
  "term": sorted_free_term_base_total_kbo +
  gterm: term_ground_kbo
  via registered
    sorted_free_term_base,
    term_ground_base
begin

sublocale term_general_kbo where
  less_eq_prec = term.prec.less_eq and scf = "\<lambda>_ _. Suc 0"
  by unfold_locales

end

end
