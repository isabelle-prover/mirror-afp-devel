theory Ordered_Resolution
  imports
    Ordered_Resolution_Clause
    Ordered_Resolution_Order
    First_Order_Clause.Typed_Tiebreakers
    Ground_Ordered_Resolution
begin


section \<open>Nonground layer\<close>

locale ordered_resolution_calculus =
  ordered_resolution_clause_with_selection where
    subst = subst and to_ground = to_ground and type_vars = type_vars +
  ordered_resolution_order where subst = subst and to_ground = to_ground and less\<^sub>t = less\<^sub>t +
  tiebreakers tiebreakers
  for
    subst :: "'t \<Rightarrow> 'subst \<Rightarrow> 't" (infixl \<open>\<cdot>t\<close> 69) and
    to_ground :: "'t \<Rightarrow> 't\<^sub>G" and
    type_vars :: "'ty \<Rightarrow> 'v set" and
    less\<^sub>t :: "'t \<Rightarrow> 't \<Rightarrow> bool" and
    tiebreakers :: "('t\<^sub>G, 't) tiebreakers"
begin


subsection \<open>Inference rules\<close>

inductive factoring :: "('t, 'v, 'ty) typed_clause \<Rightarrow> ('t, 'v, 'ty) typed_clause \<Rightarrow> bool" where
  factoringI:
    "D = add_mset l\<^sub>1 (add_mset l\<^sub>2 D') \<Longrightarrow>
      l\<^sub>1 = Pos t\<^sub>1 \<Longrightarrow>
      l\<^sub>2 = Pos t\<^sub>2 \<Longrightarrow>
      C = add_mset l\<^sub>1 D' \<cdot> \<mu> \<Longrightarrow>
      \<V> = \<V>' \<cdot>\<V> \<mu> \<Longrightarrow>
      factoring (\<V>', D) (\<V>, C)"
    if
      "term.is_typed_imgu \<V>' \<mu> {{t\<^sub>1, t\<^sub>2}}"
      "select D = {#}"
      "is_maximal (l\<^sub>1 \<cdot>l \<mu>) (D \<cdot> \<mu>)"
      "clause.is_welltyped \<V>' D"

inductive resolution ::
  "('t, 'v, 'ty) typed_clause \<Rightarrow>
    ('t, 'v, 'ty) typed_clause \<Rightarrow>
    ('t, 'v, 'ty) typed_clause \<Rightarrow> bool" where
  resolutionI:
    "E = add_mset l\<^sub>1 E' \<Longrightarrow>
      D = add_mset l\<^sub>2 D' \<Longrightarrow>
      l\<^sub>1 = Neg t\<^sub>1 \<Longrightarrow>
      l\<^sub>2 = Pos t\<^sub>2 \<Longrightarrow>
      C = (E' \<cdot> \<rho>\<^sub>1 + D' \<cdot> \<rho>\<^sub>2) \<cdot> \<mu> \<Longrightarrow>
      \<V>\<^sub>3 = \<V>\<^sub>3' \<cdot>\<V> \<mu> \<Longrightarrow>
      resolution (\<V>\<^sub>2, D) (\<V>\<^sub>1, E) (\<V>\<^sub>3, C)"
    if
      "term.is_renaming \<rho>\<^sub>1"
      "term.is_renaming \<rho>\<^sub>2"
      "clause.vars (E \<cdot> \<rho>\<^sub>1) \<inter> clause.vars (D \<cdot> \<rho>\<^sub>2) = {}"
      "term.is_typed_imgu \<V>\<^sub>3' \<mu> {{t\<^sub>1 \<cdot>t \<rho>\<^sub>1, t\<^sub>2 \<cdot>t \<rho>\<^sub>2}}"
      "\<not> (E \<cdot> \<rho>\<^sub>1 \<odot> \<mu> \<preceq>\<^sub>c D \<cdot> \<rho>\<^sub>2 \<odot> \<mu>)"
      "select E = {#} \<Longrightarrow> is_maximal (l\<^sub>1 \<cdot>l \<rho>\<^sub>1 \<odot> \<mu>) (E \<cdot> \<rho>\<^sub>1 \<odot> \<mu>)"
      "select E \<noteq> {#} \<Longrightarrow> is_maximal (l\<^sub>1 \<cdot>l \<rho>\<^sub>1 \<odot> \<mu>) (select E \<cdot> \<rho>\<^sub>1 \<odot> \<mu>)"
      "select D = {#}"
      "is_strictly_maximal (l\<^sub>2 \<cdot>l \<rho>\<^sub>2 \<odot> \<mu>) (D \<cdot> \<rho>\<^sub>2 \<odot> \<mu>)"
      "clause.is_welltyped \<V>\<^sub>1 E"
      "clause.is_welltyped \<V>\<^sub>2 D"
      "\<forall>x \<in> term.base.dependency_closure \<V>\<^sub>1 (clause.vars E).
        \<V>\<^sub>3' (term.rename \<rho>\<^sub>1 x) = \<V>\<^sub>1 x \<cdot>\<tau>? \<rho>\<^sub>1"
      "\<forall>x \<in> term.base.dependency_closure \<V>\<^sub>2 (clause.vars D).
        \<V>\<^sub>3' (term.rename \<rho>\<^sub>2 x) = \<V>\<^sub>2 x \<cdot>\<tau>? \<rho>\<^sub>2"
      "\<V>\<^sub>1 \<turnstile> \<rho>\<^sub>1 : \<V>\<^sub>3' on E"
      "\<V>\<^sub>2 \<turnstile> \<rho>\<^sub>2 : \<V>\<^sub>3' on D"

abbreviation factoring_inferences where
  "factoring_inferences \<equiv> {Infer [D] C | D C. factoring D C}"

abbreviation resolution_inferences where
  "resolution_inferences \<equiv> {Infer [D, E] C | D E C. resolution D E C}"

definition inferences :: "('t, 'v, 'ty) typed_clause inference set" where
  "inferences \<equiv> resolution_inferences \<union> factoring_inferences"

end

text \<open>The selection function as a function of the literal order.\<close>

locale ordered_resolution_calculus_select_by =
  ordered_resolution_order where subst = subst +
  ordered_resolution_calculus where subst = subst and select = "select_by (\<prec>\<^sub>l)"
  for
    subst :: "'t \<Rightarrow> 'subst \<Rightarrow> 't" (infixl \<open>\<cdot>t\<close> 69) and
    select_by :: "('t literal \<Rightarrow> 't literal \<Rightarrow> bool) \<Rightarrow> 't select"

end
