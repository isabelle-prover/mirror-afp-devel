theory Levelled_Nonground_Term
  imports
    Levelled_Ground_Term
    Fresh_Identifiers.Fresh
begin


section \<open>Polymorphic terms with polymorphic type arguments\<close>

datatype ('f, 'v) lterm =
  LVar 'v |
  LFun 'f "(nat \<times> ('f, 'v) lterm) list"

type_synonym ('f, 'v) lexpr = "nat \<times> ('f, 'v) lterm"

type_synonym 'v lvar = "nat \<times> 'v"

type_synonym ('f, 'v) lexpr_node = "('f, ('f, 'v) lterm) lterm_node"

type_synonym ('f, 'v) lsubst = "'v lvar \<Rightarrow> ('f, 'v) lterm"

fun lexpr_return :: "'v lvar \<Rightarrow> ('f, 'v) lexpr" where
  "lexpr_return (l, x) = (l, LVar x)"

abbreviation lexpr_Node :: "('f, 'v) lexpr_node \<Rightarrow> ('f, 'v) lexpr" where
  "lexpr_Node \<equiv> lnode_expr LFun"

fun lexpr_out :: "('f, 'v) lexpr \<Rightarrow> 'v lvar + ('f, 'v) lexpr_node" where
  "lexpr_out (l, LVar x) = Inl (l, x)"
| "lexpr_out (l, LFun f as) = Inr (LNode l f as)"

text \<open>The substitution on a level: a variable is looked up on its level, and a function application
  keeps its symbol while the substitution descends into every argument on the level of its offset.\<close>

fun lterm_subst :: "('f, 'v) lsubst \<Rightarrow> nat \<Rightarrow> ('f, 'v) lterm \<Rightarrow> ('f, 'v) lterm" where
  "lterm_subst \<sigma> l (LVar x) = \<sigma> (l, x)"
| "lterm_subst \<sigma> l (LFun f as) = LFun f (map (\<lambda>(d, a). (d, lterm_subst \<sigma> (l + d) a)) as)"

definition lapply :: "'v lvar \<Rightarrow> ('f, 'v) lsubst \<Rightarrow> ('f, 'v) lexpr" where
  "lapply x \<sigma> = (level x, \<sigma> x)"

definition lid :: "('f, 'v) lsubst" where
  "lid x = LVar (snd x)"

definition lcomp :: "('f, 'v) lsubst \<Rightarrow> ('f, 'v) lsubst \<Rightarrow> ('f, 'v) lsubst" where
  "lcomp \<sigma> \<tau> x = lterm_subst \<tau> (level x) (\<sigma> x)"

definition lupdate :: "('f, 'v) lsubst \<Rightarrow> 'v lvar \<Rightarrow> ('f, 'v) lexpr \<Rightarrow> ('f, 'v) lsubst" where
  "lupdate \<sigma> x e = \<sigma>(x := snd e)"

lemma has_vars_lexpr_out [simp]: "\<exists>e x. lexpr_out e = Inl x"
  by (metis lexpr_out.simps(1))

fun lgterm_of_lterm :: "('f, 'v) lterm \<Rightarrow> 'f lgterm" where
  "lgterm_of_lterm (LFun f as) = LGFun f (map (\<lambda>(d, a). (d, lgterm_of_lterm a)) as)"

fun lterm_of_lgterm :: "'f lgterm \<Rightarrow> ('f, 'v) lterm" where
  "lterm_of_lgterm (LGFun f as) = LFun f (map (\<lambda>(d, a). (d, lterm_of_lgterm a)) as)"

abbreviation lgexpr_of_lexpr :: "('f, 'v) lexpr \<Rightarrow> 'f lgexpr" where
  "lgexpr_of_lexpr \<equiv> apsnd lgterm_of_lterm"

abbreviation lexpr_of_lgexpr :: "'f lgexpr \<Rightarrow> ('f, 'v) lexpr" where
  "lexpr_of_lgexpr \<equiv> apsnd lterm_of_lgterm"

interpretation lterm: lterm_base where
  return = lexpr_return and
  LFun = LFun and
  out = lexpr_out and
  apply_subst = lapply and
  subst_arrow = lterm_subst and
  comp_subst = lcomp and
  id_subst = lid and
  subst_update = lupdate and
  subst_of = "lupdate lid" and
  LGFun = LGFun and
  term_to_ground = lgterm_of_lterm and
  term_from_ground = lterm_of_lgterm and
  l = l
  for l
proof unfold_locales

  show
    "lexpr_out (lexpr_Node n) = Inr n"
    "level (lexpr_Node n) = lnode_level n"
    "lapply_arrow (lexpr_Node n) (lterm_subst \<sigma>) = lexpr_Node (lnode_map n (lterm_subst \<sigma>))"
    for n :: "('f, 'v) lexpr_node" and \<sigma> :: "('f, 'v) lsubst"
    by (cases n; simp add: case_prod_beta)+
next
  fix x :: "'v lvar" and \<sigma> \<sigma>' :: "('f, 'v) lsubst"

  show
    "lexpr_out (lexpr_return x) = Inl x"
    "level (lexpr_return x) = level x"
    "lapply_arrow (lexpr_return x) (lterm_subst \<sigma>) = lapply x \<sigma>"
    "lapply x lid = lexpr_return x"
    "lapply x (lcomp \<sigma> \<sigma>') = lapply_arrow (lapply x \<sigma>) (lterm_subst \<sigma>')"
    "level (lapply x \<sigma>) = level x"
    by (cases x; simp add: lapply_def lid_def lcomp_def)+
next
  fix e :: "('f, 'v) lexpr"

  show "(case lexpr_out e of Inl x \<Rightarrow> lexpr_return x | Inr x \<Rightarrow> lexpr_Node x) = e"
    by (cases e rule: lexpr_out.cases) simp_all
next
  fix x y :: "'v lvar"

  show "lexpr_return x = lexpr_return y \<longleftrightarrow> x = y"
    by (cases x; cases y) simp
next

  show "wf {(e, lexpr_Node n) | e n. e \<in> lnode_to_set n}"
  proof (rule wf_child_measure[where size = "\<lambda>e. size (snd e)"])

    show "size (snd e) < size (snd (lexpr_Node n))" if "e \<in> lnode_to_set n"
      for e and n :: "('f, 'v) lexpr_node"
      using that
      by (cases n)
        (auto simp: le_imp_less_Suc size_list_estimation' trans_le_add1 trans_le_add2
          lnode_to_set_def)
  qed
next
  fix \<sigma> \<sigma>' :: "('f, 'v) lsubst"
  assume "\<And>x. lapply x \<sigma> = lapply x \<sigma>'"

  then show "\<sigma> = \<sigma>'"
    by (simp add: lapply_def fun_eq_iff)
next
  fix x y :: "'v lvar" and u :: "('f, 'v) lexpr"

  show
    "level x = level u \<Longrightarrow> lapply x (lupdate lid x u) = u"
    "x \<noteq> y \<Longrightarrow> lapply x (lupdate lid y u) = lapply x lid"
    by (simp_all add: lapply_def lupdate_def level_def)
next
  fix x y :: "'v lvar" and u :: "('f, 'v) lexpr" and \<sigma> :: "('f, 'v) lsubst"

  show
    "level x = level u \<Longrightarrow> lapply x (lupdate \<sigma> x u) = u"
    "x \<noteq> y \<Longrightarrow> lapply x (lupdate \<sigma> y u) = lapply x \<sigma>"
    by (simp_all add: lapply_def lupdate_def level_def)
next

  show "lgexpr_of_lexpr (lexpr_Node n) = lgexpr_Node (map_lterm_node lgterm_of_lterm n)"
    for n :: "('f, 'v) lexpr_node"
    by (cases n) (simp add: map_prod_def split_def)
next

  show
    "(lexpr_of_lgexpr (lgexpr_Node n) :: ('f, 'v) lexpr) =
      lexpr_Node (map_lterm_node lterm_of_lgterm n)"
    for n :: "'f lgexpr_node"
    by (cases n) (simp add: map_prod_def split_def)
next

  show "\<exists>n. e\<^sub>G = lgexpr_Node n" for e\<^sub>G :: "'f lgexpr"
    by (rule lgterm.Node_surj)
qed (fastforce intro: has_vars_lexpr_out)+

text \<open>The terms of level @{text 0} have the maximal sort.\<close>

interpretation lterm: lterm_maximal_base where
  return = lexpr_return and
  LFun = LFun and
  out = lexpr_out and
  apply_subst = lapply and
  subst_arrow = lterm_subst and
  comp_subst = lcomp and
  id_subst = lid and
  subst_update = lupdate and
  subst_of = "lupdate lid" and
  LGFun = LGFun and
  term_to_ground = lgterm_of_lterm and
  term_from_ground = lterm_of_lgterm
  by unfold_locales

interpretation_ext lterm: sorted_free_term_context_view_critical_pairs where
  return = "lexpr_return :: ('v :: infinite) lvar \<Rightarrow> ('f, 'v) lexpr"
  for l
  via
    sorted_free_term_context_view_substitution,
    generic_create_renaming,
    sorted_free_term_unification
  by unfold_locales (rule infinite_level[OF infinite_UNIV])

text \<open>The expressions of every level have variables (\<^locale>\<open>sorted_free_term_view_var\<close>).\<close>

interpretation_ext lterm: sorted_free_term_view_var where
  return = "lexpr_return :: ('v :: infinite) lvar \<Rightarrow> ('f, 'v) lexpr"
  for l
  via sorted_free_term_view
  by unfold_locales (rule has_vars_lexpr_out)

text \<open>The Knuth--Bendix order of the terms and of the ground terms, with its weights and precedence
  as parameters, on the terms of every level.\<close>

locale_ext lterm_ground_total_kbo =
  lterm: sorted_free_term_ground_total_kbo where
    return = "lexpr_return :: 'v lvar \<Rightarrow> ('f, 'v) lexpr" +
  lgterm: sorted_free_term_ground_total_kbo
  via registered rigid_sorted_free_term
begin

sublocale_ext lterm: sorted_free_term_base_total_kbo where
  return = "lexpr_return :: 'v lvar \<Rightarrow> ('f, 'v) lexpr"
  for l
  via registered sorted_free_term_base
  by unfold_locales

sublocale_ext lgterm: sorted_free_ground_term_base_total_kbo
  for l
  via registered sorted_free_ground_term_base
  by unfold_locales

end

end
