theory Superposition
  imports
    Superposition_Clause
    Superposition_Order
    First_Order_Clause.Typed_Tiebreakers
    Ground_Superposition
begin


section \<open>Nonground Layer\<close>

locale superposition_calculus =
  superposition_clause_with_selection where
    subst = subst and to_ground = to_ground and type_vars = type_vars +
  superposition_order where subst = subst and to_ground = to_ground and less\<^sub>t = less\<^sub>t +
  tiebreakers tiebreakers
  for
    subst :: "'t \<Rightarrow> 'subst \<Rightarrow> 't" (infixl \<open>\<cdot>t\<close> 69) and
    to_ground :: "'t \<Rightarrow> 't\<^sub>G" and
    type_vars :: "'ty \<Rightarrow> 'v set" and
    less\<^sub>t :: "'t \<Rightarrow> 't \<Rightarrow> bool" and
    tiebreakers :: "('t\<^sub>G atom, 't atom) tiebreakers"
begin


subsection \<open>Inference rules\<close>

inductive eq_resolution :: "('t, 'v, 'ty) typed_clause \<Rightarrow> ('t, 'v, 'ty) typed_clause \<Rightarrow> bool" where
  eq_resolutionI:
    "D = add_mset l D' \<Longrightarrow>
      l = t !\<approx> t' \<Longrightarrow>
      C = D' \<cdot> \<mu> \<Longrightarrow>
      \<V> = \<V>' \<cdot>\<V> \<mu> \<Longrightarrow>
      eq_resolution (\<V>', D) (\<V>, C)"
    if
      "term.is_typed_imgu \<V>' \<mu> {{t, t'}}"
      "select D = {#} \<Longrightarrow> is_maximal (l \<cdot>l \<mu>) (D \<cdot> \<mu>)"
      "select D \<noteq> {#} \<Longrightarrow> is_maximal (l \<cdot>l \<mu>) (select D \<cdot> \<mu>)"
      "clause.is_welltyped \<V>' D"

inductive eq_factoring :: "('t, 'v, 'ty) typed_clause \<Rightarrow> ('t, 'v, 'ty) typed_clause \<Rightarrow> bool" where
  eq_factoringI:
    "D = add_mset l\<^sub>1 (add_mset l\<^sub>2 D') \<Longrightarrow>
      l\<^sub>1 = t\<^sub>1 \<approx> t\<^sub>1' \<Longrightarrow>
      l\<^sub>2 = t\<^sub>2 \<approx> t\<^sub>2' \<Longrightarrow>
      C = add_mset (t\<^sub>1 \<approx> t\<^sub>2') (add_mset (t\<^sub>1' !\<approx> t\<^sub>2') D') \<cdot> \<mu> \<Longrightarrow>
      \<V> = \<V>' \<cdot>\<V> \<mu> \<Longrightarrow>
      eq_factoring (\<V>', D) (\<V>, C)"
    if
      "term.is_typed_imgu \<V>' \<mu> {{t\<^sub>1, t\<^sub>2}}"
      "select D = {#}"
      "is_maximal (l\<^sub>1 \<cdot>l \<mu>) (D \<cdot> \<mu>)"
      "\<not> (t\<^sub>1 \<cdot>t \<mu> \<preceq>\<^sub>t t\<^sub>1' \<cdot>t \<mu>)"
      "clause.is_welltyped \<V>' D"

inductive superposition ::
  "('t, 'v, 'ty) typed_clause \<Rightarrow>
    ('t, 'v, 'ty) typed_clause \<Rightarrow>
    ('t, 'v, 'ty) typed_clause \<Rightarrow> bool" where
  superpositionI:
    "E = add_mset l\<^sub>1 E' \<Longrightarrow>
      D = add_mset l\<^sub>2 D' \<Longrightarrow>
      l\<^sub>1 = \<P> (Upair c\<^sub>1\<langle>t\<^sub>1\<rangle> t\<^sub>1') \<Longrightarrow>
      l\<^sub>2 = t\<^sub>2 \<approx> t\<^sub>2' \<Longrightarrow>
      C = add_mset (\<P> (Upair (c\<^sub>1 \<cdot>t\<^sub>c \<rho>\<^sub>1)\<langle>t\<^sub>2' \<cdot>t \<rho>\<^sub>2\<rangle> (t\<^sub>1' \<cdot>t \<rho>\<^sub>1))) (E' \<cdot> \<rho>\<^sub>1 + D' \<cdot> \<rho>\<^sub>2) \<cdot> \<mu> \<Longrightarrow>
      \<V>\<^sub>3 = \<V>\<^sub>3' \<cdot>\<V> \<mu> \<Longrightarrow>
      superposition (\<V>\<^sub>2, D) (\<V>\<^sub>1, E) (\<V>\<^sub>3, C)"
    if
      "\<P> \<in> {Pos, Neg}"
      "\<not> is_Var t\<^sub>1"
      "term.is_renaming \<rho>\<^sub>1"
      "term.is_renaming \<rho>\<^sub>2"
      "clause.vars (E \<cdot> \<rho>\<^sub>1) \<inter> clause.vars (D \<cdot> \<rho>\<^sub>2) = {}"
      "term.is_typed_imgu \<V>\<^sub>3' \<mu> {{t\<^sub>1 \<cdot>t \<rho>\<^sub>1, t\<^sub>2 \<cdot>t \<rho>\<^sub>2}}"
      "\<not> (E \<cdot> \<rho>\<^sub>1 \<odot> \<mu> \<preceq>\<^sub>c D \<cdot> \<rho>\<^sub>2 \<odot> \<mu>)"
      "\<P> = Pos \<Longrightarrow> select E = {#}"
      "\<P> = Pos \<Longrightarrow> is_strictly_maximal (l\<^sub>1 \<cdot>l \<rho>\<^sub>1 \<odot> \<mu>) (E \<cdot> \<rho>\<^sub>1 \<odot> \<mu>)"
      "\<P> = Neg \<Longrightarrow> select E = {#} \<Longrightarrow> is_maximal (l\<^sub>1 \<cdot>l \<rho>\<^sub>1 \<odot> \<mu>) (E \<cdot> \<rho>\<^sub>1 \<odot> \<mu>)"
      "\<P> = Neg \<Longrightarrow> select E \<noteq> {#} \<Longrightarrow> is_maximal (l\<^sub>1 \<cdot>l \<rho>\<^sub>1 \<odot> \<mu>) ((select E) \<cdot> \<rho>\<^sub>1 \<odot> \<mu>)"
      "select D = {#}"
      "is_strictly_maximal (l\<^sub>2 \<cdot>l \<rho>\<^sub>2 \<odot> \<mu>) (D \<cdot> \<rho>\<^sub>2 \<odot> \<mu>)"
      "\<not> (c\<^sub>1\<langle>t\<^sub>1\<rangle> \<cdot>t \<rho>\<^sub>1 \<odot> \<mu> \<preceq>\<^sub>t t\<^sub>1' \<cdot>t \<rho>\<^sub>1 \<odot> \<mu>)"
      "\<not> (t\<^sub>2 \<cdot>t \<rho>\<^sub>2 \<odot> \<mu> \<preceq>\<^sub>t t\<^sub>2' \<cdot>t \<rho>\<^sub>2 \<odot> \<mu>)"
      "clause.is_welltyped \<V>\<^sub>1 E"
      "clause.is_welltyped \<V>\<^sub>2 D"
      "\<forall>x \<in> term.base.dependency_closure \<V>\<^sub>1 (clause.vars E).
        \<V>\<^sub>3' (term.rename \<rho>\<^sub>1 x) = \<V>\<^sub>1 x \<cdot>\<tau>? \<rho>\<^sub>1"
      "\<forall>x \<in> term.base.dependency_closure \<V>\<^sub>2 (clause.vars D).
        \<V>\<^sub>3' (term.rename \<rho>\<^sub>2 x) = \<V>\<^sub>2 x \<cdot>\<tau>? \<rho>\<^sub>2"
      "\<V>\<^sub>1 \<turnstile> \<rho>\<^sub>1 : \<V>\<^sub>3' on E"
      "\<V>\<^sub>2 \<turnstile> \<rho>\<^sub>2 : \<V>\<^sub>3' on D"

abbreviation eq_factoring_inferences where
  "eq_factoring_inferences \<equiv> { Infer [D] C | D C. eq_factoring D C }"

abbreviation eq_resolution_inferences where
  "eq_resolution_inferences \<equiv> { Infer [D] C | D C. eq_resolution D C }"

abbreviation superposition_inferences where
  "superposition_inferences \<equiv> { Infer [D, E] C | D E C. superposition D E C }"

definition inferences :: "('t, 'v, 'ty) typed_clause inference set" where
  "inferences \<equiv> superposition_inferences \<union> eq_resolution_inferences \<union> eq_factoring_inferences"

end

text \<open>The selection function as a function of the literal order.\<close>

locale superposition_calculus_select_by =
  superposition_order where subst = subst +
  superposition_calculus where subst = subst and select = "select_by (\<prec>\<^sub>l)"
  for
    subst :: "'t \<Rightarrow> 'subst \<Rightarrow> 't" (infixl \<open>\<cdot>t\<close> 69) and
    select_by :: "('t atom literal \<Rightarrow> 't atom literal \<Rightarrow> bool) \<Rightarrow> 't atom select"

end
