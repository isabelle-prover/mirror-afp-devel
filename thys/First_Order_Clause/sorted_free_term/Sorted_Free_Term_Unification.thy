theory Sorted_Free_Term_Unification
  imports
    Rigid_Sorted_Free_Term
    Abstract_Substitution.Endomap_Abstract_Substitution_Lifting
    Abstract_Substitution.Substitution_Lifting
begin


section \<open>Unification for rigid sorted free terms\<close>

text \<open>The structural unification algorithm over a rigid node layer.\<close>

text \<open>The equations of unification are pairs of terms, and unification problems are lists of
  them. Their substitutions and variables are liftings of those of the terms. The liftings only
  serve the proofs: the theories that need them interpret this locale locally, so that the
  interpretations of the terms do not register them.\<close>

locale sorted_free_term_equations = sorted_free_term
begin

sublocale equation: endomap_abstract_substitution_lifting where
  sub_subst = subst and sub_is_ground = is_ground and map = "\<lambda>f. map_prod f f" and
  to_set = set_prod
  by unfold_locales (auto simp: map_prod.comp)

sublocale
  equation: vars_subst_lifting where
    sub_subst = "(\<cdot>t)" and sub_is_ground = is_ground and sub_vars = all_vars and
    subst = equation.subst and to_set = set_prod and base_subst = subst and
    base_is_ground = is_ground and base_vars = all_vars +
  equation: finite_vars_lifting where
    sub_subst = "(\<cdot>t)" and sub_is_ground = is_ground and sub_vars = all_vars and
    subst = equation.subst and to_set = set_prod
  by unfold_locales (simp split: prod.split)

sublocale equations: endomap_abstract_substitution_lifting where
  sub_subst = equation.subst and sub_is_ground = equation.is_ground and map = map and
  to_set = set
  by unfold_locales (auto intro: list.set_intros(1))

sublocale
  equations: vars_subst_lifting where
    sub_subst = equation.subst and sub_is_ground = equation.is_ground and
    sub_vars = equation.vars and subst = equations.subst and to_set = set and
    base_subst = subst and base_is_ground = is_ground and base_vars = all_vars +
  equations: finite_vars_lifting where
    sub_subst = equation.subst and sub_is_ground = equation.is_ground and
    sub_vars = equation.vars and subst = equations.subst and to_set = set +
  equations: natural_magma_functor_substitution_action_lifting where
    sub_subst = equation.subst and sub_is_ground = equation.is_ground and
    sub_vars = equation.vars and subst = equations.subst and to_set = set and
    plus = "(@)" and wrap = "\<lambda>x. [x]" and add = "(#)" +
  equations: natural_magma_with_empty_substitution_action_lifting where
    sub_subst = equation.subst and sub_is_ground = equation.is_ground and
    sub_vars = equation.vars and subst = equations.subst and to_set = set and
    plus = "(@)" and wrap = "\<lambda>x. [x]" and add = "(#)" and empty = "[]"
  by unfold_locales (simp_all add: equations.subst_def)

end

locale sorted_free_term_unification =
  rigid_sorted_free_term where
    map_node = map_node and term_sort = term_sort and out = out and
    id_subst = id_subst and node_shape = node_shape +
  apply_subst: generic_apply_subst_of where
    id_subst = id_subst and subst_of = subst_of and
    guard = vars_exist and is_valid_update = is_sorted_update
  for
    map_node :: "'node \<Rightarrow> 'arrow \<Rightarrow> 'node" and
    term_sort :: "'t \<Rightarrow> 'sort" and
    out :: "'t \<Rightarrow> 'v + 'node" and
    id_subst :: 'subst and
    node_shape :: "'node \<Rightarrow> 'shape" and
    subst_of :: "'v \<Rightarrow> 't \<Rightarrow> 'subst"
begin

declare apply_subst.subst_of_same [simp] apply_subst.subst_of_other [simp]

sublocale_ext generic_base_subst_of where is_valid_update = is_sorted_update
  via subst_eq
  by unfold_locales (simp_all add: exists_nonground_iff_vars_exist)

sublocale_ext generic_vars_subst_of where
  base_subst = subst and base_is_ground = is_ground and base_vars = all_vars
  via substitution, generic_apply_subst_of
  by unfold_locales

interpretation sorted_free_term_equations
  by unfold_locales

no_named_notation subst: subst

named_notation equation_subst: equation.subst

named_notation equations_subst: equations.subst

lemma equation_subst_Pair [simp]: "(e, e') \<cdot>e \<sigma> = (e \<cdot>t \<sigma>, e' \<cdot>t \<sigma>)"
  unfolding equation.subst_def
  by simp

lemma equation_vars_Pair [simp]: "equation.vars (e, e') = all_vars e \<union> all_vars e'"
  unfolding equation.vars_def
  by simp

lemma equations_vars_eq: "equations.vars E = \<Union> (all_vars ` \<Union> (set_prod ` set E))"
  unfolding equations.vars_def equation.vars_def
  by blast

abbreviation is_unifier_equations :: "'subst \<Rightarrow> ('t \<times> 't) list \<Rightarrow> bool" where
  "is_unifier_equations \<sigma> E \<equiv> is_unifier_set \<sigma> (set_prod ` set E)"

abbreviation is_imgu_equations :: "'subst \<Rightarrow> ('t \<times> 't) list \<Rightarrow> bool" where
  "is_imgu_equations \<mu> E \<equiv> is_imgu \<mu> (set_prod ` set E)"

declare is_unifier_set_insert [simp] is_unifier_set_union [simp]

lemma set_prod_equations_subst:
  "set_prod ` set (E \<cdot>es \<sigma>) = (\<lambda>X. subst_set X \<sigma>) ` set_prod ` set E"
  unfolding equations.subst_def set_map image_image
proof (rule image_cong[OF refl])
  fix p :: "'t \<times> 't"

  show "set_prod (p \<cdot>e \<sigma>) = subst_set (set_prod p) \<sigma>"
    by (cases p) simp
qed

lemma is_unifier_equations_subst:
  "is_unifier_equations \<sigma> (E \<cdot>es \<theta>) \<longleftrightarrow> is_unifier_equations (\<theta> \<odot> \<sigma>) E"
  unfolding set_prod_equations_subst
  by (rule is_unifier_set_subst_set)

lemma is_unifier_equations_swap:
  "is_unifier_equations \<sigma> ((t, t') # E) \<longleftrightarrow> is_unifier_equations \<sigma> ((t', t) # E)"
  by auto

lemmas is_imgu_equations_swap = is_imgu_cong[OF is_unifier_equations_swap]


subsection \<open>Decomposition\<close>

definition decompose :: "'node \<Rightarrow> 'node \<Rightarrow> ('t \<times> 't) list option" where
  "decompose n m =
    (if node_shape n = node_shape m then Some (zip (node_args n) (node_args m)) else None)"

abbreviation equation_sides :: "('t \<times> 't) list \<Rightarrow> 't multiset" where
  "equation_sides E \<equiv> \<Sum>(e, e')\<leftarrow>E. {#e, e'#}"

lemma decompose_None_iff: "decompose n m = None \<longleftrightarrow> node_shape n \<noteq> node_shape m"
  unfolding decompose_def
  by simp

lemma decompose_Some:
  assumes "decompose n m = Some D"
  shows "node_shape n = node_shape m" and "D = zip (node_args n) (node_args m)"
  using assms
  unfolding decompose_def
  by (auto split: if_splits)

lemma decompose_subst_iff:
  assumes "decompose n m = Some D"
  shows "Node n \<cdot>t \<sigma> = Node m \<cdot>t \<sigma> \<longleftrightarrow> is_unifier_equations \<sigma> D"
proof -

  have shape: "node_shape n = node_shape m"
    using assms
    by (rule decompose_Some(1))

  then have
    "Node n \<cdot>t \<sigma> = Node m \<cdot>t \<sigma> \<longleftrightarrow> map (\<lambda>t. t \<cdot>t \<sigma>) (node_args n) = map (\<lambda>t. t \<cdot>t \<sigma>) (node_args m)"
    using node_eq_iff
    by simp

  also have "\<dots> \<longleftrightarrow> is_unifier_equations \<sigma> D"
    unfolding is_unifier_set_set_prod_iff decompose_Some(2)[OF assms]
    using node_shape_arity[OF shape]
    by (rule map_eq_iff_zip)

  finally show ?thesis .
qed

lemma is_unifier_equations_decompose:
  assumes "decompose n m = Some D"
  shows "is_unifier_equations \<sigma> ((Node n, Node m) # E) \<longleftrightarrow> is_unifier_equations \<sigma> (D @ E)"
  using decompose_subst_iff[OF assms]
  by (simp add: image_Un)

lemma same_shape_if_unifiable:
  assumes "Node n \<cdot>t \<sigma> = Node m \<cdot>t \<sigma>"
  shows "node_shape n = node_shape m"
  using assms node_shape_subst
  by (metis Node_inject subst_Node)

lemma decompose_vars_subset:
  assumes "decompose n m = Some D"
  shows "equations.vars D \<subseteq> all_vars (Node n) \<union> all_vars (Node m)"
proof -

  have "\<Union> (set_prod ` set D) \<subseteq> node_to_set n \<union> node_to_set m"
    unfolding decompose_Some(2)[OF assms] to_set_node_args
    by (auto split: prod.splits dest: set_zip_leftD set_zip_rightD)

  then show ?thesis
    unfolding equations_vars_eq all_vars_Node
    by blast
qed

lemma equation_sides_zip:
  assumes "length xs = length ys"
  shows "equation_sides (zip xs ys) = mset xs + mset ys"
  using assms
  by (induction xs ys rule: list_induct2) simp_all

text \<open>Decomposition replaces the two nodes of an equation by their children, and deleting an
  equation removes its sides. Both decrease the multiset of the sides of the equations in the
  multiset extension of the child relation.\<close>

lemma decompose_mult_child:
  assumes "decompose n m = Some D"
  shows "(equation_sides (D @ E), equation_sides ((Node n, Node m) # E)) \<in> mult child"
proof -

  have D: "equation_sides D = mset (node_args n) + mset (node_args m)"
    unfolding decompose_Some(2)[OF assms]
    using node_shape_arity[OF decompose_Some(1)[OF assms]]
    by (rule equation_sides_zip)

  have "(equation_sides E + equation_sides D, equation_sides E + {#Node n, Node m#}) \<in> mult child"
  proof (rule one_step_implies_mult)

    show "{#Node n, Node m#} \<noteq> {#}"
      by simp
  next

    show "\<forall>k \<in># equation_sides D. \<exists>j \<in># {#Node n, Node m#}. (k, j) \<in> child"
      unfolding D
      by (auto simp: to_set_node_args)
  qed

  then show ?thesis
    by (simp add: add.commute)
qed

lemma equation_sides_Cons_mult_child:
  "(equation_sides E, equation_sides ((t, t') # E)) \<in> mult child"
proof -

  have "(equation_sides E + {#}, equation_sides E + {#t, t'#}) \<in> mult child"
    by (rule one_step_implies_mult) simp_all

  then show ?thesis
    by (simp add: add.commute)
qed


subsection \<open>Variable elimination\<close>

lemma variable_elimination_decreases:
  assumes
    vars_exist: vars_exist and
    sort: "var_sort x = term_sort t" and
    x: "\<not> occurs_var x t"
  shows "card (equations.vars (E \<cdot>es subst_of x t)) < card (equations.vars ((return x, t) # E))"
proof -

  have exists_nonground: exists_nonground
    using vars_exist
    unfolding exists_nonground_iff_vars_exist .

  have x: "x \<notin> all_vars t"
    using x
    unfolding all_vars_def
    by simp

  then have "t \<noteq> x \<cdot>v id_subst"
    using assms(1) all_vars_return
    by (auto simp: apply_subst_id_subst)

  then have domain: "subst_domain (subst_of x t) = {x}"
    unfolding subst_domain_subst_of[OF exists_nonground sort]
    by simp

  have "equations.vars (E \<cdot>es subst_of x t) \<subseteq> equations.vars ((return x, t) # E) - {x}"
    using equations.vars_subst_subset[of E "subst_of x t"] range_vars_subst_of[OF sort] x
    unfolding domain
    by auto

  moreover have "x \<in> equations.vars ((return x, t) # E)"
    using assms(1) all_vars_return
    by simp

  ultimately have "equations.vars (E \<cdot>es subst_of x t) \<subset> equations.vars ((return x, t) # E)"
    by blast

  then show ?thesis
    by (rule psubset_card_mono[OF equations.finite_vars])
qed

lemma elimination_subst_domain_range_vars:
  assumes
    vars_exist: vars_exist and
    sort: "var_sort x = term_sort t" and
    V: "x \<in> V" "all_vars t \<subseteq> V" "equations.vars E \<subseteq> V" and
    domain: "subst_domain \<delta> \<subseteq> equations.vars (E \<cdot>es subst_of x t)" and
    range: "range_vars \<delta> \<subseteq> equations.vars (E \<cdot>es subst_of x t)"
  shows "subst_domain (subst_of x t \<odot> \<delta>) \<subseteq> V \<and> range_vars (subst_of x t \<odot> \<delta>) \<subseteq> V"
proof -

  have exists_nonground: exists_nonground
    using vars_exist
    unfolding exists_nonground_iff_vars_exist .

  have "equations.vars (E \<cdot>es subst_of x t) \<subseteq> V"
    using equations.vars_subst_subset[of E "subst_of x t"] range_vars_subst_of[OF sort] V
    by blast

  moreover have "subst_domain (subst_of x t) \<subseteq> {x}"
    unfolding subst_domain_subst_of[OF exists_nonground sort]
    by simp

  ultimately show ?thesis
    using
      subst_domain_comp_subst[OF exists_nonground] range_vars_comp_subst
      range_vars_subst_of[OF sort] V domain range
    by blast
qed

lemma is_imgu_equations_subst_of:
  assumes
    vars_exist: vars_exist and
    sort: "var_sort x = term_sort t" and
    not_occurs_var: "\<not> occurs_var x t" and
    imgu: "is_imgu_equations \<delta> (E \<cdot>es subst_of x t)"
  shows "is_imgu_equations (subst_of x t \<odot> \<delta>) ((return x, t) # E)"
proof -

  have "is_imgu (subst_of x t \<odot> \<delta>) (insert {x \<cdot>v id_subst, t} (set_prod ` set E))"
  proof (rule is_imgu_subst_of[OF _ sort])

    show exists_nonground
      using vars_exist
      unfolding exists_nonground_iff_vars_exist .
  next

    show "x \<notin> all_vars t"
      using not_occurs_var
      unfolding all_vars_def
      by simp
  next

    show "is_imgu \<delta> ((\<lambda>X. subst_set X (subst_of x t)) ` set_prod ` set E)"
      using imgu
      unfolding set_prod_equations_subst .
  qed

  then show ?thesis
    using vars_exist
    by (simp add: apply_subst_id_subst)
qed


subsection \<open>The algorithm\<close>

text \<open>The termination order of @{term unify} is lexicographic. Eliminating a variable decreases the
  number of variables of the equations. Deleting a trivial equation and decomposing an equation keep
  it and decrease the multiset of the sides of the equations in the multiset extension of the child
  relation.\<close>

lemma unify_step_mult:
  assumes
    "card (equations.vars E') \<le> card (equations.vars E)"
    "(equation_sides E', equation_sides E) \<in> mult child"
  shows
    "((E', \<sigma>'), (E, \<sigma>)) \<in>
      inv_image (less_than <*lex*> mult child)
        (\<lambda>(E, \<sigma>). (card (equations.vars E), equation_sides E))"
  using assms
  by (auto simp: order.order_iff_strict)

lemma unify_step_card:
  assumes "card (equations.vars E') < card (equations.vars E)"
  shows
    "((E', \<sigma>'), (E, \<sigma>)) \<in>
      inv_image (less_than <*lex*> mult child)
        (\<lambda>(E, \<sigma>). (card (equations.vars E), equation_sides E))"
  using assms
  by simp

function (sequential) unify :: "('t \<times> 't) list \<Rightarrow> 'subst \<Rightarrow> 'subst option" where
  "unify [] \<sigma> = Some \<sigma>"
| "unify ((t, t') # E) \<sigma> =
    (case (out t, out t') of
      (Inl x, _) \<Rightarrow>
        if t' = return x then unify E \<sigma>
        else if occurs_var x t' \<or> term_sort t' \<noteq> term_sort t then None
        else unify (E \<cdot>es subst_of x t') (\<sigma> \<odot> subst_of x t')
    | (Inr _, Inl x) \<Rightarrow>
        if occurs_var x t \<or> term_sort t \<noteq> term_sort t' then None
        else unify (E \<cdot>es subst_of x t) (\<sigma> \<odot> subst_of x t)
    | (Inr n, Inr m) \<Rightarrow>
        (case decompose n m of
          None \<Rightarrow> None
        | Some D \<Rightarrow> unify (D @ E) \<sigma>))"
  by pat_completeness auto
termination
proof

  (relation
    "inv_image (less_than <*lex*> mult child)
      (\<lambda>(E, \<sigma>). (card (equations.vars E), equation_sides E))",
    goal_cases)
  case 1

  show ?case
    by (intro wf_inv_image wf_lex_prod wf_less_than wf_mult wf_child)
next
  case (2 e e' E)

  have "card (equations.vars E) \<le> card (equations.vars ((e, e') # E))"
    using equations.finite_vars all.finite_vars
    by (auto intro!: card_mono)

  moreover have "(equation_sides E, equation_sides ((e, e') # E)) \<in> mult child"
    by (rule equation_sides_Cons_mult_child)

  ultimately show ?case
    by (rule unify_step_mult)
next
  case (3 t t' E \<sigma> x y a)

  have t: "t = return a"
    using 3 out_Inl_imp_return
    by blast

  have "out t = Inl a"
    using 3
    by simp

  then have vars_exist: vars_exist
    by auto

  have sort: "var_sort a = term_sort t'"
    using 3 vars_exist t
    by simp

  have "card (equations.vars (E \<cdot>es subst_of a t')) < card (equations.vars ((t, t') # E))"
    unfolding t
    using variable_elimination_decreases[OF vars_exist sort] 3
    by blast

  then show ?case
    by (rule unify_step_card)
next
  case (4 t t' E \<sigma> x y b a)

  have t': "t' = return a"
    using 4 out_Inl_imp_return
    by blast

  have "out t' = Inl a"
    using 4
    by simp

  then have vars_exist: vars_exist
    by auto

  have "term_sort t = term_sort t'"
    using 4
    by blast

  then have sort: "var_sort a = term_sort t"
    unfolding t' sort_return[OF vars_exist] ..

  have "card (equations.vars (E \<cdot>es subst_of a t)) < card (equations.vars ((t', t) # E))"
    unfolding t'
    using variable_elimination_decreases[OF vars_exist sort] 4
    by blast

  then have "card (equations.vars (E \<cdot>es subst_of a t)) < card (equations.vars ((t, t') # E))"
    by (simp add: Un_ac)

  then show ?case
    by (rule unify_step_card)
next
  case (5 t t' E \<sigma> x y n m D)

  have t: "t = Node n" and t': "t' = Node m"
    using 5 out_Inr_imp_Node
    by blast+

  have "card (equations.vars (D @ E)) \<le> card (equations.vars ((t, t') # E))"
    using decompose_vars_subset[OF \<open>decompose n m = Some D\<close>] equations.finite_vars all.finite_vars
    unfolding t t'
    by (auto intro!: card_mono)

  moreover have "(equation_sides (D @ E), equation_sides ((t, t') # E)) \<in> mult child"
    using decompose_mult_child[OF \<open>decompose n m = Some D\<close>]
    unfolding t t' .

  ultimately show ?case
    by (rule unify_step_mult)
qed

definition mgu :: "'t \<Rightarrow> 't \<Rightarrow> 'subst option" where
  "mgu t t' = unify [(t, t')] id_subst"

text \<open>The recursion equations of @{term unify}, with the destructor of the leading equation already
  analysed. They are the shape in which the induction rule consumes the algorithm.\<close>

lemma unify_Cons_var:
  assumes "out t = Inl x"
  shows
    "unify ((t, t') # E) \<sigma> =
      (if t' = return x then unify E \<sigma>
       else if occurs_var x t' \<or> term_sort t' \<noteq> term_sort t then None
       else unify (E \<cdot>es subst_of x t') (\<sigma> \<odot> subst_of x t'))"
  unfolding unify.simps(2) assms
  by simp

lemma unify_Cons_Node_var:
  assumes "out t = Inr n" "out t' = Inl x"
  shows
    "unify ((t, t') # E) \<sigma> =
      (if occurs_var x t \<or> term_sort t \<noteq> term_sort t' then None
       else unify (E \<cdot>es subst_of x t) (\<sigma> \<odot> subst_of x t))"
  unfolding unify.simps(2) assms
  by simp

lemma unify_Cons_Node_Node:
  assumes "out t = Inr n" "out t' = Inr m"
  shows
    "unify ((t, t') # E) \<sigma> =
      (case decompose n m of None \<Rightarrow> None | Some D \<Rightarrow> unify (D @ E) \<sigma>)"
  unfolding unify.simps(2) assms
  by simp

text \<open>Case-analysed induction rule for @{term unify}: combines the destructor analysis and the two
  orientations of variable elimination into six cases.\<close>

lemma unify_induct [case_names Nil delete elim occurs decompose clash]:
  assumes
    Nil: "\<And>\<sigma>. P [] \<sigma>" and
    delete:
      "\<And>x E \<sigma>. vars_exist \<Longrightarrow>
        unify ((return x, return x) # E) \<sigma> = unify E \<sigma> \<Longrightarrow>
        P E \<sigma> \<Longrightarrow> P ((return x, return x) # E) \<sigma>" and
    elim:
      "\<And>x t e E \<sigma>. vars_exist \<Longrightarrow>
        e = (return x, t) \<or> e = (t, return x) \<Longrightarrow>
        t \<noteq> return x \<Longrightarrow> \<not> occurs_var x t \<Longrightarrow> var_sort x = term_sort t \<Longrightarrow>
        unify (e # E) \<sigma> = unify (E \<cdot>es subst_of x t) (\<sigma> \<odot> subst_of x t) \<Longrightarrow>
        P (E \<cdot>es subst_of x t) (\<sigma> \<odot> subst_of x t) \<Longrightarrow> P (e # E) \<sigma>" and
    occurs:
      "\<And>x t e E \<sigma>. vars_exist \<Longrightarrow>
        e = (return x, t) \<or> e = (t, return x) \<Longrightarrow>
        t \<noteq> return x \<Longrightarrow> occurs_var x t \<or> var_sort x \<noteq> term_sort t \<Longrightarrow>
        unify (e # E) \<sigma> = None \<Longrightarrow> P (e # E) \<sigma>" and
    decompose:
      "\<And>n m D E \<sigma>. decompose n m = Some D \<Longrightarrow>
        unify ((Node n, Node m) # E) \<sigma> = unify (D @ E) \<sigma> \<Longrightarrow>
        P (D @ E) \<sigma> \<Longrightarrow> P ((Node n, Node m) # E) \<sigma>" and
    clash:
      "\<And>n m E \<sigma>. decompose n m = None \<Longrightarrow>
        unify ((Node n, Node m) # E) \<sigma> = None \<Longrightarrow> P ((Node n, Node m) # E) \<sigma>"
  shows "P E \<sigma>"
proof (induction E \<sigma> rule: unify.induct)
  case (1 \<sigma>)

  show ?case
    by (rule Nil)
next
  case (2 t t' E \<sigma>)

  show ?case
  proof (cases "out t")
    case var: (Inl x)

    then have t: "t = return x"
      by (rule out_Inl_imp_return)

    have vars_exist: vars_exist
      using var
      by blast

    show ?thesis
    proof (cases "t' = return x")
      case True

      have step: "unify ((return x, return x) # E) \<sigma> = unify E \<sigma>"
        using unify_Cons_var[OF var, of t' E \<sigma>]
        unfolding t True
        by simp

      show ?thesis
        unfolding t True
        by (rule delete[OF vars_exist step 2(1)[OF refl var True]])
    next
      case neq: False

      show ?thesis
      proof (cases "occurs_var x t' \<or> term_sort t' \<noteq> term_sort t")
        case True

        then have bad: "occurs_var x t' \<or> var_sort x \<noteq> term_sort t'"
          using vars_exist
          unfolding t
          by auto

        have step: "unify ((t, t') # E) \<sigma> = None"
          unfolding unify_Cons_var[OF var] if_not_P[OF neq] if_P[OF True] ..

        show ?thesis
          by (rule occurs[OF vars_exist _ neq bad step]) (simp add: t)
      next
        case ok: False

        then have not_occurs: "\<not> occurs_var x t'" and sort: "var_sort x = term_sort t'"
          using vars_exist
          unfolding t
          by simp_all

        have step: "unify ((t, t') # E) \<sigma> = unify (E \<cdot>es subst_of x t') (\<sigma> \<odot> subst_of x t')"
          unfolding unify_Cons_var[OF var] if_not_P[OF neq] if_not_P[OF ok] ..

        show ?thesis
          by
            (rule elim[OF vars_exist _ neq not_occurs sort step 2(2)[OF refl var neq ok]])
            (simp add: t)
      qed
    qed
  next
    case node: (Inr n)

    then have t: "t = Node n"
      by (rule out_Inr_imp_Node)

    show ?thesis
    proof (cases "out t'")
      case var: (Inl x)

      then have t': "t' = return x"
        by (rule out_Inl_imp_return)

      have vars_exist: vars_exist
        using var
        by blast

      have neq: "t \<noteq> return x"
        unfolding t
        by (rule not_sym[OF return_neq_Node[OF vars_exist]])

      show ?thesis
      proof (cases "occurs_var x t \<or> term_sort t \<noteq> term_sort t'")
        case True

        then have bad: "occurs_var x t \<or> var_sort x \<noteq> term_sort t"
          using vars_exist
          unfolding t'
          by auto

        have step: "unify ((t, t') # E) \<sigma> = None"
          unfolding unify_Cons_Node_var[OF node var] if_P[OF True] ..

        show ?thesis
          by (rule occurs[OF vars_exist _ neq bad step]) (simp add: t')
      next
        case ok: False

        then have not_occurs: "\<not> occurs_var x t" and sort: "var_sort x = term_sort t"
          using vars_exist
          unfolding t'
          by simp_all

        have step: "unify ((t, t') # E) \<sigma> = unify (E \<cdot>es subst_of x t) (\<sigma> \<odot> subst_of x t)"
          unfolding unify_Cons_Node_var[OF node var] if_not_P[OF ok] ..

        show ?thesis
          by
            (rule elim[OF vars_exist _ neq not_occurs sort step 2(3)[OF refl node var ok]])
            (simp add: t')
      qed
    next
      case node': (Inr m)

      then have t': "t' = Node m"
        by (rule out_Inr_imp_Node)

      show ?thesis
      proof (cases "decompose n m")
        case None

        have step: "unify ((Node n, Node m) # E) \<sigma> = None"
          using unify_Cons_Node_Node[OF node node', of E \<sigma>] None
          unfolding t t'
          by simp

        show ?thesis
          unfolding t t'
          by (rule clash[OF None step])
      next
        case (Some D)

        have step: "unify ((Node n, Node m) # E) \<sigma> = unify (D @ E) \<sigma>"
          using unify_Cons_Node_Node[OF node node', of E \<sigma>] Some
          unfolding t t'
          by simp

        show ?thesis
          unfolding t t'
          by (rule decompose[OF Some step 2(4)[OF refl node node' Some]])
      qed
    qed
  qed
qed


subsection \<open>Soundness and completeness\<close>

text \<open>The accumulator has to be generalised before the induction.\<close>

lemma unify_sound_gen:
  assumes "unify E \<sigma> = Some \<mu>"
  shows
    "\<exists>\<delta>. \<mu> = \<sigma> \<odot> \<delta> \<and> is_imgu_equations \<delta> E \<and>
      subst_domain \<delta> \<subseteq> equations.vars E \<and> range_vars \<delta> \<subseteq> equations.vars E"
  using assms
proof (induction E \<sigma> rule: unify_induct)
  case (Nil \<sigma>)

  then have "\<mu> = \<sigma> \<odot> id_subst"
    by simp

  moreover have "is_imgu_equations id_subst []"
    by simp

  moreover have
    "subst_domain id_subst \<subseteq> equations.vars []" "range_vars id_subst \<subseteq> equations.vars []"
    unfolding subst_domain_id_subst range_vars_id_subst
    by simp_all

  ultimately show ?case
    by blast
next
  case (delete x E \<sigma>)

  then obtain \<delta> where
    \<mu>: "\<mu> = \<sigma> \<odot> \<delta>" and
    imgu: "is_imgu_equations \<delta> E" and
    vars: "subst_domain \<delta> \<subseteq> equations.vars E" "range_vars \<delta> \<subseteq> equations.vars E"
    by fastforce

  have "is_imgu_equations \<delta> ((return x, return x) # E)"
    using imgu
    by simp

  moreover have "equations.vars E \<subseteq> equations.vars ((return x, return x) # E)"
    by auto

  ultimately show ?case
    using \<mu> vars
    by blast
next
  case (elim x t e E \<sigma>)

  then obtain \<delta> where
    \<mu>: "\<mu> = \<sigma> \<odot> subst_of x t \<odot> \<delta>" and
    imgu: "is_imgu_equations \<delta> (E \<cdot>es subst_of x t)" and
    vars: "subst_domain \<delta> \<subseteq> equations.vars (E \<cdot>es subst_of x t)"
      "range_vars \<delta> \<subseteq> equations.vars (E \<cdot>es subst_of x t)"
    by fastforce

  have "is_imgu_equations (subst_of x t \<odot> \<delta>) ((return x, t) # E)"
    using elim.hyps(1,5,4) imgu
    by (rule is_imgu_equations_subst_of)

  then have "is_imgu_equations (subst_of x t \<odot> \<delta>) (e # E)"
    using elim.hyps(2) is_imgu_equations_swap
    by blast

  moreover have
    "subst_domain (subst_of x t \<odot> \<delta>) \<subseteq> equations.vars (e # E) \<and>
      range_vars (subst_of x t \<odot> \<delta>) \<subseteq> equations.vars (e # E)"
  proof (rule elimination_subst_domain_range_vars[OF elim.hyps(1,5) _ _ _ vars])

    show "x \<in> equations.vars (e # E)"
      using elim.hyps(1,2) all_vars_return
      by auto
  next

    show "all_vars t \<subseteq> equations.vars (e # E)"
      using elim.hyps(2)
      by auto
  qed auto

  ultimately show ?case
    unfolding \<mu> assoc
    by blast
next
  case (occurs x t e E \<sigma>)

  then show ?case
    by simp
next
  case (decompose n m D E \<sigma>)

  then obtain \<delta> where
    \<mu>: "\<mu> = \<sigma> \<odot> \<delta>" and
    imgu: "is_imgu_equations \<delta> (D @ E)" and
    vars: "subst_domain \<delta> \<subseteq> equations.vars (D @ E)" "range_vars \<delta> \<subseteq> equations.vars (D @ E)"
    by fastforce

  have "is_imgu_equations \<delta> ((Node n, Node m) # E)"
    using imgu is_imgu_cong[OF is_unifier_equations_decompose[OF decompose.hyps(1)]]
    by blast

  moreover have "equations.vars (D @ E) \<subseteq> equations.vars ((Node n, Node m) # E)"
    using decompose_vars_subset[OF decompose.hyps(1)]
    by auto

  ultimately show ?case
    using \<mu> vars
    by blast
next
  case (clash n m E \<sigma>)

  then show ?case
    by simp
qed

lemma unify_sound:
  assumes "unify E id_subst = Some \<mu>"
  shows "is_imgu_equations \<mu> E"
  using unify_sound_gen[OF assms]
  by auto

lemma same_sort_if_is_unifier_equations:
  assumes "is_unifier_equations \<upsilon> ((t, t') # E)"
  shows "term_sort t = term_sort t'"
proof -

  have "t \<cdot>t \<upsilon> = t' \<cdot>t \<upsilon>"
    using assms
    by simp

  then show ?thesis
    using assms sort_subst
    by metis
qed

lemma not_is_unifier_equations_occurs:
  assumes "occurs_var x t'" "t' \<noteq> return x"
  shows "\<not> is_unifier_equations \<upsilon> ((return x, t') # E)"
proof (rule notI)
  assume "is_unifier_equations \<upsilon> ((return x, t') # E)"

  then have "return x \<cdot>t \<upsilon> = t' \<cdot>t \<upsilon>"
    by simp

  then show False
    using occurs_var_subst_not_self[OF assms, of \<upsilon>]
    by argo
qed

lemma unify_None_imp_not_unifier:
  assumes "unify E \<sigma> = None"
  shows "\<not> is_unifier_equations \<upsilon> E"
  using assms
proof (induction E \<sigma> rule: unify_induct)
  case (Nil \<sigma>)

  then show ?case
    by simp
next
  case (delete x E \<sigma>)

  then have "\<not> is_unifier_equations \<upsilon> E"
    by simp

  then show ?case
    by simp
next
  case (elim x t e E \<sigma>)

  then have not_unifier: "\<not> is_unifier_equations \<upsilon> (E \<cdot>es subst_of x t)"
    by simp

  show ?case
  proof
    assume "is_unifier_equations \<upsilon> (e # E)"

    then have "is_unifier_equations \<upsilon> ((return x, t) # E)"
      using elim.hyps(2) is_unifier_equations_swap
      by blast

    then have unifier: "x \<cdot>v \<upsilon> = t \<cdot>t \<upsilon>" "is_unifier_equations \<upsilon> E"
      using elim.hyps(1)
      by (simp_all add: subst_return)

    have absorb: "subst_of x t \<odot> \<upsilon> = \<upsilon>"
      using exists_nonground_iff_vars_exist[THEN iffD2, OF elim.hyps(1)] elim.hyps(5) unifier(1)
      by (rule comp_subst_subst_of_absorb)

    have "is_unifier_equations \<upsilon> (E \<cdot>es subst_of x t)"
      unfolding is_unifier_equations_subst absorb
      using unifier(2) .

    then show False
      using not_unifier
      by blast
  qed
next
  case (occurs x t e E \<sigma>)

  have "\<not> is_unifier_equations \<upsilon> ((return x, t) # E)"
  proof (cases "occurs_var x t")
    case True

    then show ?thesis
      using occurs.hyps(3)
      by (rule not_is_unifier_equations_occurs)
  next
    case False

    then have "term_sort (return x) \<noteq> term_sort t"
      using occurs.hyps(1,4)
      by simp

    then show ?thesis
      using same_sort_if_is_unifier_equations
      by blast
  qed

  then show ?case
    using occurs.hyps(2) is_unifier_equations_swap
    by blast
next
  case (decompose n m D E \<sigma>)

  then have "\<not> is_unifier_equations \<upsilon> (D @ E)"
    by simp

  then show ?case
    unfolding is_unifier_equations_decompose[OF decompose.hyps(1)] .
next
  case (clash n m E \<sigma>)

  have "Node n \<cdot>t \<upsilon> \<noteq> Node m \<cdot>t \<upsilon>"
    using clash.hyps(1) same_shape_if_unifiable
    unfolding decompose_None_iff
    by blast

  then show ?case
    by simp
qed

lemma unify_complete:
  assumes "is_unifier_equations \<sigma> E"
  obtains \<mu> where "unify E id_subst = Some \<mu>"
  using assms unify_None_imp_not_unifier
  by (cases "unify E id_subst") auto

lemma mgu_sound:
  assumes "mgu t t' = Some \<mu>"
  shows "is_imgu \<mu> {{t, t'}}"
  using unify_sound[OF assms[unfolded mgu_def]]
  by simp

lemma mgu_complete:
  assumes "t \<cdot>t \<sigma> = t' \<cdot>t \<sigma>"
  obtains \<mu> where "mgu t t' = Some \<mu>"
proof -

  have "is_unifier_equations \<sigma> [(t, t')]"
    using assms
    by simp

  then obtain \<mu> where "unify [(t, t')] id_subst = Some \<mu>"
    by (rule unify_complete)

  then show ?thesis
    unfolding mgu_def[symmetric]
    by (rule that)
qed

sublocale exists_imgu where subst = "(\<cdot>t)" and is_ground = is_ground
proof unfold_locales
  fix \<upsilon> :: 'subst and t t' :: 't
  assume "t \<cdot>t \<upsilon> = t' \<cdot>t \<upsilon>"

  then obtain \<mu> where "mgu t t' = Some \<mu>"
    by (rule mgu_complete)

  then show "\<exists>\<mu>. is_imgu \<mu> {{t, t'}}"
    using mgu_sound
    by blast
qed

sublocale variables_in_base_imgu where
  subst = "(\<cdot>t)" and is_ground = is_ground and vars = all_vars and base_subst = "(\<cdot>t)" and
  base_is_ground = is_ground and base_vars = all_vars
proof unfold_locales
  fix t :: 't and \<mu> :: 'subst and TT :: "'t set set"
  assume imgu: "is_imgu \<mu> TT" and finite: "finite TT" and finite_T: "\<forall>T \<in> TT. finite T"

  have "finite (\<Union>X\<in>TT. X \<times> X)"
    using finite finite_T
    by blast

  then obtain E :: "('t \<times> 't) list" where E: "set E = (\<Union>X\<in>TT. X \<times> X)"
    using finite_list
    by meson

  have unifiers: "is_unifier_equations \<tau> E \<longleftrightarrow> is_unifier_set \<tau> TT" for \<tau>
    unfolding E
    by (rule is_unifier_set_set_prod_Union_Times)

  have vars: "equations.vars E = \<Union> (all_vars ` \<Union> TT)"
    unfolding equations_vars_eq E Union_set_prod_Union_Times ..

  have "is_unifier_equations \<mu> E"
    using imgu
    unfolding unifiers is_imgu_def
    by blast

  then obtain \<tau> where "unify E id_subst = Some \<tau>"
    by (rule unify_complete)

  then have
    imgu_\<tau>: "is_imgu_equations \<tau> E" and
    domain: "subst_domain \<tau> \<subseteq> equations.vars E" and
    range: "range_vars \<tau> \<subseteq> equations.vars E"
    using unify_sound_gen
    by fastforce+

  have absorb: "\<mu> \<odot> \<tau> = \<tau>"
    using imgu imgu_\<tau>
    unfolding is_imgu_def unifiers
    by blast

  show "all_vars (t \<cdot>t \<mu>) \<subseteq> all_vars t \<union> \<Union> (all_vars ` \<Union> TT)"
    using all_vars.vars_subst_subset_if_absorbed[OF absorb domain range]
    unfolding vars .
qed

end

end
