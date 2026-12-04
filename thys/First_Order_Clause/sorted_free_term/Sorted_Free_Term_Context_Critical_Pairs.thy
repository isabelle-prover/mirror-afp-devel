theory Sorted_Free_Term_Context_Critical_Pairs
  imports
    Sorted_Free_Term_Context
    Sorted_Free_Term_Critical_Pairs
    Abstract_Critical_Pairs.Ground_Critical_Pairs
    Abstract_Critical_Pairs.Nonground_Critical_Pairs
begin


section \<open>Critical pairs of view contexts\<close>

context sorted_free_term_context_view
begin

lemma view_context_rewrite:
  assumes
    sorts: "\<And>l r. (l, r) \<in> R \<Longrightarrow> term_sort l = view_sort \<and> term_sort r = view_sort" and
    rule: "(t\<^sub>1, t\<^sub>2) \<in> map_prod to to ` root_rewrite R"
  shows "(from (view_apply_context c t\<^sub>1), from (view_apply_context c t\<^sub>2)) \<in> rewrite R"
proof -

  obtain l r \<sigma> where lr: "(l, r) \<in> R" and t\<^sub>1: "t\<^sub>1 = to (l \<cdot>ts \<sigma>)" and t\<^sub>2: "t\<^sub>2 = to (r \<cdot>ts \<sigma>)"
    using rule
    unfolding root_rewrite_def
    by auto

  have sort_l: "term_sort (l \<cdot>ts \<sigma>) = view_sort" and sort_r: "term_sort (r \<cdot>ts \<sigma>) = view_sort"
    using sorts[OF lr]
    by simp_all

  let ?c = "context_from c"
  let ?p = "hole_position ?c"
  let ?t = "apply_context ?c (l \<cdot>ts \<sigma>)"

  have fits: "context_fits ?c (term_sort (l \<cdot>ts \<sigma>))"
    using sort_l
    by (rule fits_view_context)

  have p: "?p \<in> positions ?t" and t_p: "?t !\<^sub>t ?p = l \<cdot>ts \<sigma>"
    using fits
    by (rule hole_position_in_positions, rule subterm_at_hole_position)

  have sort_r_p: "term_sort (r \<cdot>ts \<sigma>) = term_sort (?t !\<^sub>t ?p)"
    unfolding t_p sort_l sort_r ..

  have "apply_context ?c (r \<cdot>ts \<sigma>) = ?t\<lbrakk>?p \<leftarrow> r \<cdot>ts \<sigma>\<rbrakk>"
    unfolding replace_at_context_at[OF p sort_r_p] context_at_hole_position[OF fits] ..

  with lr p t_p have "(?t, apply_context ?c (r \<cdot>ts \<sigma>)) \<in> rewrite R"
    by (rule rewriteI)

  then show ?thesis
    unfolding t\<^sub>1 t\<^sub>2 view_apply_context_eq
    using sort_l sort_r
    by (simp add: sort_apply_view_context)
qed

lemma rewrite_view_context:
  assumes
    sorts: "\<And>l r. (l, r) \<in> R \<Longrightarrow> term_sort l = view_sort \<and> term_sort r = view_sort" and
    step: "(s, t) \<in> rewrite R" and
    sort_s: "term_sort s = view_sort"
  shows
    "term_sort t = view_sort \<and>
      (to s, to t) \<in> view.rewrite_in_context (map_prod to to ` root_rewrite R)"
proof -

  obtain p l r \<sigma> where
    lr: "(l, r) \<in> R" and
    p: "p \<in> positions s" and
    s_p: "s !\<^sub>t p = l \<cdot>ts \<sigma>" and
    t: "t = s\<lbrakk>p \<leftarrow> r \<cdot>ts \<sigma>\<rbrakk>"
    using step
    by (rule rewriteE)

  have sort_l: "term_sort (l \<cdot>ts \<sigma>) = view_sort" and sort_r: "term_sort (r \<cdot>ts \<sigma>) = view_sort"
    using sorts[OF lr]
    by simp_all

  have sort_r_p: "term_sort (r \<cdot>ts \<sigma>) = term_sort (s !\<^sub>t p)"
    unfolding s_p sort_l sort_r ..

  let ?c\<^sub>1 = "s !\<^sub>c p"
  let ?c = "context_to ?c\<^sub>1"

  have from_c: "context_from ?c = ?c\<^sub>1"
    using is_view_context_context_at[OF sort_s p sort_l[folded s_p]]
    by (rule context_view.from_to)

  have to_s: "to s = view_apply_context ?c (to (l \<cdot>ts \<sigma>))" and
    to_t: "to t = view_apply_context ?c (to (r \<cdot>ts \<sigma>))"
    using apply_context_at_subterm_at[OF p] replace_at_context_at[OF p sort_r_p] sort_l sort_r
    by (simp_all add: view_apply_context_eq from_c t s_p)

  have "(to (l \<cdot>ts \<sigma>), to (r \<cdot>ts \<sigma>)) \<in> map_prod to to ` root_rewrite R"
    using lr
    by (auto simp: root_rewrite_def)

  then have "(to s, to t) \<in> view.rewrite_in_context (map_prod to to ` root_rewrite R)"
    unfolding to_s to_t
    by (rule view.context_mem_rewrite_in_context_if_mem_rewrite_rules)

  moreover have "term_sort t = view_sort"
    unfolding t sort_replace_at[OF p sort_r_p]
    by (rule sort_s)

  ultimately show ?thesis
    by simp
qed

lemma view_rewrite_in_context_rewrite:
  assumes
    sorts: "\<And>l r. (l, r) \<in> R \<Longrightarrow> term_sort l = view_sort \<and> term_sort r = view_sort" and
    step: "(a, b) \<in> view.rewrite_in_context (map_prod to to ` root_rewrite R)"
  shows "(from a, from b) \<in> rewrite R"
  using step
proof (rule view.predicate_holds_of_mem_rewrite_in_context)
  fix t\<^sub>1 t\<^sub>2
  assume "(t\<^sub>1, t\<^sub>2) \<in> map_prod to to ` root_rewrite R"

  with sorts have
    "(from (view_apply_context view_hole t\<^sub>1), from (view_apply_context view_hole t\<^sub>2)) \<in> rewrite R"
    by (rule view_context_rewrite)

  then show "(from t\<^sub>1, from t\<^sub>2) \<in> rewrite R"
    unfolding view.apply_hole .
next
  fix t\<^sub>1 t\<^sub>2 c
  assume "(t\<^sub>1, t\<^sub>2) \<in> map_prod to to ` root_rewrite R"

  with sorts show "(from (view_apply_context c t\<^sub>1), from (view_apply_context c t\<^sub>2)) \<in> rewrite R"
    by (rule view_context_rewrite)
qed

lemma view_rewrites_in_context_rewrites:
  assumes
    sorts: "\<And>l r. (l, r) \<in> R \<Longrightarrow> term_sort l = view_sort \<and> term_sort r = view_sort" and
    steps: "(a, b) \<in> (view.rewrite_in_context (map_prod to to ` root_rewrite R))\<^sup>*"
  shows "(from a, from b) \<in> (rewrite R)\<^sup>*"
  using steps
  by
    (induction rule: rtrancl_induct)
    (auto intro: rtrancl_into_rtrancl view_rewrite_in_context_rewrite[OF sorts])

lemma rewrites_view_rewrites_in_context:
  assumes
    sorts: "\<And>l r. (l, r) \<in> R \<Longrightarrow> term_sort l = view_sort \<and> term_sort r = view_sort" and
    steps: "(s, t) \<in> (rewrite R)\<^sup>*" and
    sort_s: "term_sort s = view_sort"
  shows
    "term_sort t = view_sort \<and>
      (to s, to t) \<in> (view.rewrite_in_context (map_prod to to ` root_rewrite R))\<^sup>*"
  using steps
proof (induction rule: rtrancl_induct)
  case base

  show ?case
    using sort_s
    by simp
next
  case (step t u)

  have
    "term_sort u = view_sort \<and>
      (to t, to u) \<in> view.rewrite_in_context (map_prod to to ` root_rewrite R)"
    using sorts step.hyps(2) conjunct1[OF step.IH]
    by (rule rewrite_view_context)

  then show ?case
    using rtrancl_into_rtrancl[OF conjunct2[OF step.IH]]
    by simp
qed

lemma view_join_rewrite:
  assumes
    sorts: "\<And>l r. (l, r) \<in> R \<Longrightarrow> term_sort l = view_sort \<and> term_sort r = view_sort" and
    join: "(a, b) \<in> (view.rewrite_in_context (map_prod to to ` root_rewrite R))\<^sup>\<down>"
  shows "(from a, from b) \<in> (rewrite R)\<^sup>\<down>"
  using join view_rewrites_in_context_rewrites[OF sorts]
  by (meson joinI joinE)

lemma WCR_view_rewrite_in_context:
  assumes
    sorts: "\<And>l r. (l, r) \<in> R \<Longrightarrow> term_sort l = view_sort \<and> term_sort r = view_sort" and
    WCR: "WCR (rewrite R)"
  shows "WCR (view.rewrite_in_context (map_prod to to ` root_rewrite R))"
proof (rule WCR_onI)
  fix a b c
  assume
    "(a, b) \<in> view.rewrite_in_context (map_prod to to ` root_rewrite R)"
    "(a, c) \<in> view.rewrite_in_context (map_prod to to ` root_rewrite R)"

  then have "(from b, from c) \<in> (rewrite R)\<^sup>\<down>"
    using WCR_onD[OF WCR UNIV_I] view_rewrite_in_context_rewrite[OF sorts]
    by blast

  then obtain d where "(from b, d) \<in> (rewrite R)\<^sup>*" and "(from c, d) \<in> (rewrite R)\<^sup>*"
    by (rule joinE)

  then show "(b, c) \<in> (view.rewrite_in_context (map_prod to to ` root_rewrite R))\<^sup>\<down>"
    using rewrites_view_rewrites_in_context[OF sorts _ view.from_is_viewable]
    by (metis joinI view.to_from)
qed

lemma view_rules_sort:
  assumes "(l, r) \<in> map_prod from from ` R"
  shows "term_sort l = view_sort \<and> term_sort r = view_sort"
  using assms
  by auto

lemma view_rules_to:
  assumes "(l, r) \<in> map_prod from from ` R"
  shows "(to l, to r) \<in> R"
  using assms
  by auto

lemma sorted_trs_view_rules: "sorted_trs (map_prod from from ` R)"
  by (auto simp: sorted_trs_def)

end


section \<open>Ground critical pairs of view contexts\<close>

locale sorted_free_term_ground_context_critical_pairs =
  sorted_free_term_context_view where
    map_node = map_node and term_sort = term_sort and var_sort = var_sort and
    id_subst = id_subst and node_shape = node_shape and plug = plug +
  sorted_free_term_critical_pairs where
    map_node = map_node and term_sort = term_sort and var_sort = var_sort and
    id_subst = id_subst and node_shape = node_shape +
  all_ground where subst = subst and is_ground = is_ground and id_subst = id_subst
  for
    map_node :: "'node \<Rightarrow> 'arrow \<Rightarrow> 'node" and
    term_sort :: "'ts \<Rightarrow> 'sort" and
    var_sort :: "'vs \<Rightarrow> 'sort" and
    id_subst :: 'subst and
    node_shape :: "'node \<Rightarrow> 'shape" and
    plug :: "'frame \<Rightarrow> 'ts \<Rightarrow> 'node"
begin

lemma root_rewrite_ground: "root_rewrite R = R"
  by (simp add: root_rewrite_def subst_ground)

lemma view_rules_ground: "map_prod to to ` root_rewrite (map_prod from from ` R) = R"
  unfolding
    root_rewrite_ground image_image prod.map_comp comp_def view.to_from prod.map_ident
    image_ident
  ..

lemma critical_pairs_ground_critical_pairs:
  assumes "(b, s, u) \<in> critical_pairs (map_prod from from ` R) (map_prod from from ` R)"
  shows
    "term_sort s = view_sort"
    "term_sort u = view_sort"
    "(to s, to u) \<in> view.ground_critical_pairs R"
proof -

  obtain l r l' r' p \<rho> \<mu>\<^sub>1 \<mu>\<^sub>2 where
    lr: "(l, r) \<in> map_prod from from ` R" and
    lr': "(l', r') \<in> map_prod from from ` R" and
    p: "p \<in> positions l" and
    mgu: "mgu_renamed_apart \<rho> (l !\<^sub>t p) l' = Some (\<mu>\<^sub>1, \<mu>\<^sub>2)" and
    s: "s = (l \<cdot>ts \<mu>\<^sub>1)\<lbrakk>p \<leftarrow> r' \<cdot>ts \<mu>\<^sub>2\<rbrakk>" and
    u: "u = r \<cdot>ts \<mu>\<^sub>1"
    using assms
    unfolding critical_pairs_def
    by blast

  have l_p: "l !\<^sub>t p = l'"
    using mgu_renamed_apart_sound[OF mgu]
    unfolding subst_ground .

  have
    sort_l: "term_sort l = view_sort" and sort_r: "term_sort r = view_sort" and
    sort_l': "term_sort l' = view_sort" and sort_r': "term_sort r' = view_sort"
    using view_rules_sort[OF lr] view_rules_sort[OF lr']
    by simp_all

  have sort_r'_p: "term_sort r' = term_sort (l !\<^sub>t p)"
    unfolding l_p sort_l' sort_r' ..

  let ?c\<^sub>1 = "l !\<^sub>c p"
  let ?c = "context_to ?c\<^sub>1"

  have from_c: "context_from ?c = ?c\<^sub>1"
    using is_view_context_context_at[OF sort_l p sort_l'[folded l_p]]
    by (rule context_view.from_to)

  have l_c: "apply_context ?c\<^sub>1 l' = l"
    using apply_context_at_subterm_at[OF p]
    unfolding l_p .

  have s_c: "apply_context ?c\<^sub>1 r' = s"
    unfolding s subst_ground
    using p sort_r'_p
    by (rule replace_at_context_at[symmetric])

  show "term_sort s = view_sort"
    unfolding s subst_ground sort_replace_at[OF p sort_r'_p]
    by (rule sort_l)

  show "term_sort u = view_sort"
    unfolding u subst_ground
    by (rule sort_r)

  have to_l: "view_apply_context ?c (to l') = to l"
    unfolding view_apply_context_eq from_c view.from_to[OF sort_l'] l_c ..

  have to_s: "view_apply_context ?c (to r') = to s"
    unfolding view_apply_context_eq from_c view.from_to[OF sort_r'] s_c ..

  show "(to s, to u) \<in> view.ground_critical_pairs R"
    unfolding view.ground_critical_pairs_def mem_Collect_eq u subst_ground to_s[symmetric]
    using lr lr' to_l view_rules_to
    by metis
qed

lemma view_join_rewrite_ground:
  assumes "(a, b) \<in> (view.rewrite_in_context R)\<^sup>\<down>"
  shows "(from a, from b) \<in> (rewrite (map_prod from from ` R))\<^sup>\<down>"
  using view_rules_sort assms
  by (rule view_join_rewrite[where R = "map_prod from from ` R", unfolded view_rules_ground])

sublocale view: ground_critical_pairs where
  apply_context = view_apply_context and hole = view_hole and
  compose_context = view_compose_context
proof unfold_locales
  fix R

  show "view.ground_critical_pair_theorem R"
  proof (rule iffI)
    assume WCR: "WCR (view.rewrite_in_context R)"

    show "view.ground_critical_pairs R \<subseteq> (view.rewrite_in_context R)\<^sup>\<down>"
    proof (rule subrelI)
      fix s t
      assume "(s, t) \<in> view.ground_critical_pairs R"

      then show "(s, t) \<in> (view.rewrite_in_context R)\<^sup>\<down>"
        using WCR view.ground_critical_pairs_complete
        by blast
    qed
  next
    assume join: "view.ground_critical_pairs R \<subseteq> (view.rewrite_in_context R)\<^sup>\<down>"

    have "WCR (rewrite (map_prod from from ` R))"
      using sorted_trs_view_rules
    proof (rule critical_pairs_imp_WCR)
      fix b s u
      assume cp: "(b, s, u) \<in> critical_pairs (map_prod from from ` R) (map_prod from from ` R)"

      have "(to s, to u) \<in> (view.rewrite_in_context R)\<^sup>\<down>"
        using join critical_pairs_ground_critical_pairs(3)[OF cp]
        by (rule subsetD)

      then have "(from (to s), from (to u)) \<in> (rewrite (map_prod from from ` R))\<^sup>\<down>"
        by (rule view_join_rewrite_ground)

      then show "(s, u) \<in> (rewrite (map_prod from from ` R))\<^sup>\<down>"
        unfolding
          view.from_to[OF critical_pairs_ground_critical_pairs(1)[OF cp]]
          view.from_to[OF critical_pairs_ground_critical_pairs(2)[OF cp]] .
    qed

    with view_rules_sort show "WCR (view.rewrite_in_context R)"
      by (rule WCR_view_rewrite_in_context[where R = "map_prod from from ` R",
            unfolded view_rules_ground])
  qed
qed

end


section \<open>Critical pairs of view contexts with substitutions\<close>

locale sorted_free_term_context_view_critical_pairs =
  sorted_free_term_context_view_substitution where
    map_node = map_node and term_sort = term_sort and var_sort = var_sort and
    id_subst = id_subst and node_shape = node_shape and plug = plug +
  sorted_free_term_critical_pairs where
    map_node = map_node and term_sort = term_sort and var_sort = var_sort and
    id_subst = id_subst and node_shape = node_shape
  for
    map_node :: "'node \<Rightarrow> 'arrow \<Rightarrow> 'node" and
    term_sort :: "'ts \<Rightarrow> 'sort" and
    var_sort :: "'vs \<Rightarrow> 'sort" and
    id_subst :: 'subst and
    node_shape :: "'node \<Rightarrow> 'shape" and
    plug :: "'frame \<Rightarrow> 'ts \<Rightarrow> 'node"
begin

interpretation sorted_free_term_context_view_liftings
  by unfold_locales

sublocale view: nonground_term_rewrite_system where
  subst = "(\<cdot>t)" and vars = sort_vars and apply_subst = view_apply_subst and
  is_ground = view_is_ground and apply_context = view_apply_context and hole = view_hole and
  compose_context = view_compose_context and context_subst = view_context.encoded_map and
  context_is_ground = view_context_is_ground
  by unfold_locales

lemma view_instances:
  "{(l \<cdot>t \<sigma>, r \<cdot>t \<sigma>) | l r \<sigma>. (l, r) \<in> R} = map_prod to to ` root_rewrite (map_prod from from ` R)"
  by (auto simp: root_rewrite_def view_subst_eq)

lemma view_rewrite:
  "view.rewrite R =
    view.rewrite_in_context (map_prod to to ` root_rewrite (map_prod from from ` R))"
  unfolding view.rewrite_def view_instances ..

lemma view_join_rewrite_subst:
  assumes "(a, b) \<in> (view.rewrite R)\<^sup>\<down>"
  shows "(from a, from b) \<in> (rewrite (map_prod from from ` R))\<^sup>\<down>"
  using view_rules_sort assms
  unfolding view_rewrite
  by (rule view_join_rewrite)

lemma critical_pairs_view_critical_pairs:
  assumes "(b, s, u) \<in> critical_pairs (map_prod from from ` R) (map_prod from from ` R)"
  shows
    "term_sort s = view_sort"
    "term_sort u = view_sort"
    "\<exists>b'. (b', to s, to u) \<in> view.critical_pairs R R"
proof -

  obtain l r l' r' p \<rho> \<mu>\<^sub>1 \<mu>\<^sub>2 where
    lr: "(l, r) \<in> map_prod from from ` R" and
    lr': "(l', r') \<in> map_prod from from ` R" and
    p: "p \<in> positions l" and
    not_var: "\<not> is_var (l !\<^sub>t p)" and
    apart: "renames_apart \<rho> (all_vars l \<union> all_vars r) (all_vars l' \<union> all_vars r')" and
    mgu: "mgu_renamed_apart \<rho> (l !\<^sub>t p) l' = Some (\<mu>\<^sub>1, \<mu>\<^sub>2)" and
    s: "s = (l \<cdot>ts \<mu>\<^sub>1)\<lbrakk>p \<leftarrow> r' \<cdot>ts \<mu>\<^sub>2\<rbrakk>" and
    u: "u = r \<cdot>ts \<mu>\<^sub>1"
    using assms
    unfolding critical_pairs_def
    by blast

  obtain \<mu> where
    mgu_\<mu>: "mgu (l !\<^sub>t p) (l' \<cdot>ts \<rho>) = Some \<mu>" and
    \<mu>\<^sub>1: "\<mu>\<^sub>1 = \<mu>" and
    \<mu>\<^sub>2: "\<mu>\<^sub>2 = \<rho> \<odot> \<mu>"
    using mgu
    unfolding mgu_renamed_apart_def
    by blast

  have imgu: "is_imgu \<mu> {{l !\<^sub>t p, l' \<cdot>ts \<rho>}}"
    using mgu_\<mu>
    by (rule mgu_sound)

  have sort_l: "term_sort l = view_sort" and sort_r: "term_sort r = view_sort" and
    sort_l': "term_sort l' = view_sort" and sort_r': "term_sort r' = view_sort"
    using view_rules_sort[OF lr] view_rules_sort[OF lr']
    by simp_all

  have sort_l'\<rho>: "term_sort (l' \<cdot>ts \<rho>) = view_sort" and
    sort_r'\<rho>: "term_sort (r' \<cdot>ts \<rho>) = view_sort" and
    sort_r'\<rho>\<mu>: "term_sort (r' \<cdot>ts \<rho> \<cdot>ts \<mu>) = view_sort"
    using sort_l' sort_r'
    by simp_all

  have sort_l_p: "term_sort (l !\<^sub>t p) = view_sort"
    using arg_cong[OF is_imgu_unifies_pair[OF imgu], of term_sort] sort_l'
    by simp

  have sort_r'\<rho>_p: "term_sort (r' \<cdot>ts \<rho>) = term_sort (l !\<^sub>t p)"
    unfolding sort_l_p
    by (rule sort_r'\<rho>)

  let ?c\<^sub>1 = "l !\<^sub>c p"
  let ?c = "context_to ?c\<^sub>1"

  have view_context: "is_view_context ?c\<^sub>1"
    using sort_l p sort_l_p
    by (rule is_view_context_context_at)

  have from_c: "context_from ?c = ?c\<^sub>1"
    using view_context
    by (rule context_view.from_to)

  have fits: "context_fits ?c\<^sub>1 (term_sort (r' \<cdot>ts \<rho>))"
    using p sort_r'\<rho>_p
    by (rule fits_context_at)

  have s_c: "apply_context (?c\<^sub>1 \<cdot>c \<mu>) (r' \<cdot>ts \<rho> \<cdot>ts \<mu>) = s"
    unfolding s \<mu>\<^sub>1 \<mu>\<^sub>2 subst_comp_subst replace_at_subst[OF p sort_r'\<rho>_p, symmetric]
      replace_at_context_at[OF p sort_r'\<rho>_p] apply_context_subst[OF fits] ..

  show "term_sort s = view_sort"
    unfolding s_c[symmetric]
    using context_view.is_viewable_subst[OF view_context] sort_r'\<rho>\<mu>
    by (simp add: term_sort_apply_context)

  show "term_sort u = view_sort"
    unfolding u
    using sort_r
    by simp

  have to_s: "view_apply_context (?c \<cdot>t\<^sub>c \<mu>) (to r' \<cdot>t \<rho> \<cdot>t \<mu>) = to s"
    unfolding view_apply_context_eq context_view.view_subst_eq context_view.from_view_to_view_subst
    unfolding from_c view_subst_eq view.from_to[OF sort_r'] view.from_to[OF sort_r'\<rho>]
      view.from_to[OF sort_r'\<rho>\<mu>] s_c ..

  have to_u: "to r \<cdot>t \<mu> = to u"
    unfolding u \<mu>\<^sub>1 view_subst_eq view.from_to[OF sort_r] ..

  have to_l: "view_apply_context ?c (to (l !\<^sub>t p)) = to l"
    unfolding view_apply_context_eq from_c view.from_to[OF sort_l_p]
      apply_context_at_subterm_at[OF p] ..

  have to_l'\<rho>: "to l' \<cdot>t \<rho> = to (l' \<cdot>ts \<rho>)"
    unfolding view_subst_eq view.from_to[OF sort_l'] ..

  have not_Var: "\<not> view.is_Var (to (l !\<^sub>t p))"
    by (rule not_view_is_Var[of "to (l !\<^sub>t p)", unfolded view.from_to[OF sort_l_p], OF not_var])

  have apart_view:
    "view.renames_apart \<rho>
      (sort_vars (to l) \<union> sort_vars (to r)) (sort_vars (to l') \<union> sort_vars (to r'))"
    using apart
  proof (rule view_renames_apart)

    show "from_var ` (sort_vars (to l) \<union> sort_vars (to r)) \<subseteq> all_vars l \<union> all_vars r"
      using from_var_sort_vars[of "to l"] from_var_sort_vars[of "to r"] sort_l sort_r
      by auto

    show "from_var ` (sort_vars (to l') \<union> sort_vars (to r')) \<subseteq> all_vars l' \<union> all_vars r'"
      using from_var_sort_vars[of "to l'"] from_var_sort_vars[of "to r'"] sort_l' sort_r'
      by auto
  qed

  have imgu_view: "view.is_imgu \<mu> {{to (l !\<^sub>t p), to l' \<cdot>t \<rho>}}"
    unfolding to_l'\<rho>
    using imgu sort_l_p sort_l'\<rho>
    by (rule view_is_imgu)

  show "\<exists>b'. (b', to s, to u) \<in> view.critical_pairs R R"
    unfolding view.critical_pairs_def mem_Collect_eq to_s[symmetric] to_u[symmetric]
    by
      (rule exI[of _ "?c = view_hole"], rule exI[of _ "to l"], rule exI[of _ "to r"],
        rule exI[of _ "to l'"], rule exI[of _ "to r'"], rule exI[of _ ?c],
        rule exI[of _ "to (l !\<^sub>t p)"], rule exI[of _ \<rho>], rule exI[of _ \<mu>],
        intro conjI refl view_rules_to[OF lr] view_rules_to[OF lr'] to_l[symmetric] not_Var
          apart_view imgu_view)
qed

sublocale view: nonground_critical_pairs where
  subst = "(\<cdot>t)" and vars = sort_vars and apply_subst = view_apply_subst and
  is_ground = view_is_ground and apply_context = view_apply_context and hole = view_hole and
  compose_context = view_compose_context and context_subst = view_context.encoded_map and
  context_is_ground = view_context_is_ground
proof unfold_locales
  fix R

  show "view.critical_pair_theorem R"
  proof (rule iffI)
    assume WCR: "WCR (view.rewrite R)"

    show "\<forall>(b, s, t) \<in> view.critical_pairs R R. (s, t) \<in> (view.rewrite R)\<^sup>\<down>"
      using WCR view.critical_pairs_complete
      by blast
  next
    assume join: "\<forall>(b, s, t) \<in> view.critical_pairs R R. (s, t) \<in> (view.rewrite R)\<^sup>\<down>"

    have "WCR (rewrite (map_prod from from ` R))"
      using sorted_trs_view_rules
    proof (rule critical_pairs_imp_WCR)
      fix b s u
      assume cp: "(b, s, u) \<in> critical_pairs (map_prod from from ` R) (map_prod from from ` R)"

      obtain b' where cp': "(b', to s, to u) \<in> view.critical_pairs R R"
        using critical_pairs_view_critical_pairs(3)[OF cp]
        by (rule exE)

      have "(to s, to u) \<in> (view.rewrite R)\<^sup>\<down>"
        using bspec[OF join cp']
        unfolding prod.case .

      then have "(from (to s), from (to u)) \<in> (rewrite (map_prod from from ` R))\<^sup>\<down>"
        by (rule view_join_rewrite_subst)

      then show "(s, u) \<in> (rewrite (map_prod from from ` R))\<^sup>\<down>"
        unfolding
          view.from_to[OF critical_pairs_view_critical_pairs(1)[OF cp]]
          view.from_to[OF critical_pairs_view_critical_pairs(2)[OF cp]] .
    qed

    with view_rules_sort show "WCR (view.rewrite R)"
      unfolding view_rewrite
      by (rule WCR_view_rewrite_in_context)
  qed
qed

end

end
