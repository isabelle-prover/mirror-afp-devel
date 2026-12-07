theory Critical_Pair_Theorem_Sanity
  imports
    First_Order_Rewriting.Critical_Pairs
    Nonground_Term_Unification
begin


section \<open>Sanity: the critical-pair theorem at first-order terms\<close>

text \<open>A sanity check for the critical-pair theorem of
  \<^theory>\<open>Sorted_Free_Term.Sorted_Free_Term_Context_Critical_Pairs\<close>: at first-order terms it is equivalent
  to \<open>critical_pair_lemma\<close> of \<^theory>\<open>First_Order_Rewriting.Critical_Pairs\<close>. Both rewrite relations put
  instances of the rules into contexts, so they are equal, both theorems characterise weak
  confluence of the \<^emph>\<open>same\<close> relation, and the two joinability criteria are therefore equivalent, for
  every renaming scheme \<open>ren\<close> of First_Order_Rewriting.\<close>

lemma term_rewrite_eq: "term.view.rewrite R = rstep R"
proof (intro subset_antisym subrelI)
  fix s t
  assume "(s, t) \<in> term.view.rewrite R"

  then show "(s, t) \<in> rstep R"
    unfolding term.view.rewrite_def term.view.rewrite_in_context_def
    by auto
next
  fix s t
  assume "(s, t) \<in> rstep R"

  then show "(s, t) \<in> term.view.rewrite R"
    by (induction rule: rstep_induct_rule) (rule term.view.rewriteI)
qed

theorem term_critical_pair_theorem_sanity:
  fixes R :: "('f, 'v :: infinite) trs" and ren :: "'v renaming2"
  shows
    "(\<forall>(b, s, u) \<in> term.view.critical_pairs R R. (s, u) \<in> (term.view.rewrite R)\<^sup>\<down>) \<longleftrightarrow>
      (\<forall>(b, s, t) \<in> Critical_Pairs.critical_pairs ren R R. (s, t) \<in> (rstep R)\<^sup>\<down>)"
  using term.view.critical_pair_theorem[of R] critical_pair_lemma[of R ren]
  unfolding term_rewrite_eq
  by meson


subsection \<open>The critical pairs\<close>

text \<open>The critical pairs themselves agree up to instances. The stack renames the second rule apart
  with any renaming and takes any idempotent most general unifier, First_Order_Rewriting renames
  both rules with \<open>ren\<close> and uses \<open>mgu_vd\<close>. A critical pair of one definition is an instance of
  the critical pair of the other one from the same overlap, and vice versa.\<close>

lemma vars_exist: "\<exists>e. vars_term (e :: ('f, 'v) term) \<noteq> {}"
  by (rule exI[of _ "Var undefined"]) simp

lemma view_renames_apart_iff: "term.view.renames_apart \<rho> V W \<longleftrightarrow> term.renames_apart \<rho> V W"
  using vars_exist
  by (simp add: term.view.renames_apart_def term.renames_apart_def)

text \<open>Substitutions for both sides of a variable-disjoint unification problem merge into one
  substitution for the problem after renaming apart.\<close>

lemma renames_apart_merge:
  fixes \<sigma> \<tau> :: "('f, 'v) subst"
  assumes "term.renames_apart \<rho> V W"
  obtains \<theta> where "\<And>x. x \<in> V \<Longrightarrow> \<theta> x = \<sigma> x" "\<And>t. vars_term t \<subseteq> W \<Longrightarrow> t \<cdot> \<rho> \<cdot> \<theta> = t \<cdot> \<tau>"
proof

  have \<rho>: "term.is_renaming \<rho>" and apart: "\<And>y. y \<in> W \<Longrightarrow> term.type.rename \<rho> y \<notin> V"
    using assms vars_exist
    unfolding term.renames_apart_def
    by auto

  define \<theta> where "\<theta> z = (if z \<in> V then \<sigma> z else \<tau> (inv (term.type.rename \<rho>) z))" for z

  show "\<theta> x = \<sigma> x" if "x \<in> V" for x
    using that
    by (simp add: \<theta>_def)

  have \<rho>\<theta>: "\<rho> y \<cdot> \<theta> = \<tau> y" if "y \<in> W" for y
    using
      apart[OF that]
      term.id_subst_rename[OF vars_exist[folded term_all_vars] \<rho>, of y, symmetric]
      inv_f_f[OF term.inj_rename[OF vars_exist[folded term_all_vars] \<rho>], of y]
    by (simp add: \<theta>_def)

  show "t \<cdot> \<rho> \<cdot> \<theta> = t \<cdot> \<tau>" if "vars_term t \<subseteq> W" for t
  proof -

    have "t \<cdot> (\<rho> \<circ>\<^sub>s \<theta>) = t \<cdot> \<tau>"
      by (rule term_subst_eq) (use that \<rho>\<theta> in \<open>auto simp: subst_compose\<close>)

    then show ?thesis
      by simp
  qed
qed

lemma overlap_instances:
  fixes l r l' r' u :: "('f, 'v :: infinite) term"
  assumes
    l: "l = C\<langle>u\<rangle>" and
    apart: "term.renames_apart \<rho> (vars_term l \<union> vars_term r) (vars_term l' \<union> vars_term r')" and
    imgu: "term.view.is_imgu \<mu> {{u, l' \<cdot> \<rho>}}" and
    vd: "mgu_vd ren u l' = Some (\<sigma>, \<tau>)"
  shows
    "\<exists>\<delta>. (C \<cdot>\<^sub>c \<mu>)\<langle>r' \<cdot> \<rho> \<cdot> \<mu>\<rangle> = (C \<cdot>\<^sub>c \<sigma>)\<langle>r' \<cdot> \<tau>\<rangle> \<cdot> \<delta> \<and> r \<cdot> \<mu> = r \<cdot> \<sigma> \<cdot> \<delta>"
    "\<exists>\<delta>. (C \<cdot>\<^sub>c \<sigma>)\<langle>r' \<cdot> \<tau>\<rangle> = (C \<cdot>\<^sub>c \<mu>)\<langle>r' \<cdot> \<rho> \<cdot> \<mu>\<rangle> \<cdot> \<delta> \<and> r \<cdot> \<sigma> = r \<cdot> \<mu> \<cdot> \<delta>"
proof -

  have "u \<cdot> \<mu> = l' \<cdot> (\<rho> \<circ>\<^sub>s \<mu>)"
    using imgu
    by (simp add: term.view.is_imgu_def term.view.is_unifier_set_def)

  then obtain \<delta> where \<mu>: "\<mu> = \<sigma> \<circ>\<^sub>s \<delta>" and \<rho>\<mu>: "\<rho> \<circ>\<^sub>s \<mu> = \<tau> \<circ>\<^sub>s \<delta>"
    using mgu_vd_complete[of u \<mu> l' "\<rho> \<circ>\<^sub>s \<mu>" ren] vd
    by auto

  have "r' \<cdot> \<rho> \<cdot> \<mu> = r' \<cdot> \<tau> \<cdot> \<delta>"
    using arg_cong[OF \<rho>\<mu>, of "subst_apply_term r'"]
    by simp

  then show "\<exists>\<delta>. (C \<cdot>\<^sub>c \<mu>)\<langle>r' \<cdot> \<rho> \<cdot> \<mu>\<rangle> = (C \<cdot>\<^sub>c \<sigma>)\<langle>r' \<cdot> \<tau>\<rangle> \<cdot> \<delta> \<and> r \<cdot> \<mu> = r \<cdot> \<sigma> \<cdot> \<delta>"
    using \<mu>
    by auto
next

  obtain \<theta> where
    \<sigma>: "\<And>x. x \<in> vars_term l \<union> vars_term r \<Longrightarrow> \<theta> x = \<sigma> x" and
    \<tau>: "\<And>t. vars_term t \<subseteq> vars_term l' \<union> vars_term r' \<Longrightarrow> t \<cdot> \<rho> \<cdot> \<theta> = t \<cdot> \<tau>"
    using renames_apart_merge[OF apart, where \<sigma> = \<sigma> and \<tau> = \<tau>]
    by blast

  have "u \<cdot> \<theta> = u \<cdot> \<sigma>"
    by (rule term_subst_eq) (use \<sigma> in \<open>auto simp: l vars_term_ctxt_apply\<close>)

  moreover have "l' \<cdot> \<rho> \<cdot> \<theta> = l' \<cdot> \<tau>"
    by (rule \<tau>) simp

  ultimately have "u \<cdot> \<theta> = l' \<cdot> \<rho> \<cdot> \<theta>"
    using mgu_vd_sound[OF vd]
    by simp

  then have "\<mu> \<circ>\<^sub>s \<theta> = \<theta>"
    using imgu
    unfolding term.view.is_imgu_def
    by (simp add: term.view.is_unifier_set_def)

  then have \<theta>: "t \<cdot> \<mu> \<cdot> \<theta> = t \<cdot> \<theta>" for t
    by (metis subst_subst_compose)

  have "C \<cdot>\<^sub>c \<sigma> = C \<cdot>\<^sub>c \<theta>" "r \<cdot> \<sigma> = r \<cdot> \<theta>"
    using \<sigma>
    by (auto simp: l vars_term_ctxt_apply intro!: ctxt_subst_eq term_subst_eq)

  then show "\<exists>\<delta>. (C \<cdot>\<^sub>c \<sigma>)\<langle>r' \<cdot> \<tau>\<rangle> = (C \<cdot>\<^sub>c \<mu>)\<langle>r' \<cdot> \<rho> \<cdot> \<mu>\<rangle> \<cdot> \<delta> \<and> r \<cdot> \<sigma> = r \<cdot> \<mu> \<cdot> \<delta>"
    using \<tau>[of r', symmetric] \<theta>
    by (intro exI[of _ \<theta>]) simp
qed

theorem critical_pairs_instances:
  fixes R :: "('f, 'v :: infinite) trs" and ren :: "'v renaming2"
  shows
    "(b, s, t) \<in> term.view.critical_pairs R R \<Longrightarrow>
      \<exists>s' t'. (b, s', t') \<in> Critical_Pairs.critical_pairs ren R R \<and>
        (\<exists>\<delta>. s = s' \<cdot> \<delta> \<and> t = t' \<cdot> \<delta>) \<and> (\<exists>\<delta>. s' = s \<cdot> \<delta> \<and> t' = t \<cdot> \<delta>)"
    "(b, s', t') \<in> Critical_Pairs.critical_pairs ren R R \<Longrightarrow>
      \<exists>s t. (b, s, t) \<in> term.view.critical_pairs R R \<and>
        (\<exists>\<delta>. s = s' \<cdot> \<delta> \<and> t = t' \<cdot> \<delta>) \<and> (\<exists>\<delta>. s' = s \<cdot> \<delta> \<and> t' = t \<cdot> \<delta>)"
proof -
  assume "(b, s, t) \<in> term.view.critical_pairs R R"

  then obtain l r l' r' C u \<rho> \<mu> where
    b: "b = (C = \<box>)" and s: "s = (C \<cdot>\<^sub>c \<mu>)\<langle>r' \<cdot> \<rho> \<cdot> \<mu>\<rangle>" and t: "t = r \<cdot> \<mu>" and
    rules: "(l, r) \<in> R" "(l', r') \<in> R" and l: "l = C\<langle>u\<rangle>" and u: "is_Fun u" and
    apart: "term.renames_apart \<rho> (vars_term l \<union> vars_term r) (vars_term l' \<union> vars_term r')" and
    imgu: "term.view.is_imgu \<mu> {{u, l' \<cdot> \<rho>}}"
    unfolding term.view.critical_pairs_def view_renames_apart_iff
    using vars_exist
    by (auto simp: is_Var_def term.view_context.encoded_map_def)

  have "u \<cdot> \<mu> = l' \<cdot> (\<rho> \<circ>\<^sub>s \<mu>)"
    using imgu
    by (simp add: term.view.is_imgu_def term.view.is_unifier_set_def)

  then obtain \<sigma> \<tau> where vd: "mgu_vd ren u l' = Some (\<sigma>, \<tau>)"
    using mgu_vd_complete
    by blast

  show
    "\<exists>s' t'. (b, s', t') \<in> Critical_Pairs.critical_pairs ren R R \<and>
      (\<exists>\<delta>. s = s' \<cdot> \<delta> \<and> t = t' \<cdot> \<delta>) \<and> (\<exists>\<delta>. s' = s \<cdot> \<delta> \<and> t' = t \<cdot> \<delta>)"
    using overlap_instances[OF l apart imgu vd] critical_pairsI[OF rules l u vd refl refl b]
    unfolding s t
    by blast
next
  assume "(b, s', t') \<in> Critical_Pairs.critical_pairs ren R R"

  then obtain l r l' r' C u \<sigma> \<tau> where
    b: "b = (C = \<box>)" and s': "s' = (C \<cdot>\<^sub>c \<sigma>)\<langle>r' \<cdot> \<tau>\<rangle>" and t': "t' = r \<cdot> \<sigma>" and
    rules: "(l, r) \<in> R" "(l', r') \<in> R" and l: "l = C\<langle>u\<rangle>" and u: "is_Fun u" and
    vd: "mgu_vd ren u l' = Some (\<sigma>, \<tau>)"
    unfolding Critical_Pairs.critical_pairs_def
    by blast

  obtain \<rho> :: "('f, 'v) subst" where
    apart: "term.renames_apart \<rho> (vars_term l \<union> vars_term r) (vars_term l' \<union> vars_term r')"
    by
      (rule term.obtain_renames_apart[of
        "vars_term l \<union> vars_term r" "vars_term l' \<union> vars_term r'"])
      auto

  obtain \<theta> where
    \<sigma>: "\<And>x. x \<in> vars_term l \<union> vars_term r \<Longrightarrow> \<theta> x = \<sigma> x" and
    \<tau>: "\<And>t. vars_term t \<subseteq> vars_term l' \<union> vars_term r' \<Longrightarrow> t \<cdot> \<rho> \<cdot> \<theta> = t \<cdot> \<tau>"
    using renames_apart_merge[OF apart, where \<sigma> = \<sigma> and \<tau> = \<tau>]
    by blast

  have "u \<cdot> \<theta> = u \<cdot> \<sigma>"
    by (rule term_subst_eq) (use \<sigma> in \<open>auto simp: l vars_term_ctxt_apply\<close>)

  moreover have "l' \<cdot> \<rho> \<cdot> \<theta> = l' \<cdot> \<tau>"
    by (rule \<tau>) simp

  ultimately have "u \<cdot> \<theta> = l' \<cdot> \<rho> \<cdot> \<theta>"
    using mgu_vd_sound[OF vd]
    by simp

  then obtain \<mu> where imgu: "term.view.is_imgu \<mu> {{u, l' \<cdot> \<rho>}}"
    using term.exists_imgu
    by blast

  have "(b, (C \<cdot>\<^sub>c \<mu>)\<langle>r' \<cdot> \<rho> \<cdot> \<mu>\<rangle>, r \<cdot> \<mu>) \<in> term.view.critical_pairs R R"
    unfolding term.view.critical_pairs_def mem_Collect_eq view_renames_apart_iff
    by (rule exI[of _ l], rule exI[of _ r], rule exI[of _ l'], rule exI[of _ r'], rule exI[of _ C],
        rule exI[of _ u], rule exI[of _ \<rho>], rule exI[of _ \<mu>])
      (use rules l u apart imgu in \<open>auto simp: b is_Var_def term.view_context.encoded_map_def\<close>)

  then show
    "\<exists>s t. (b, s, t) \<in> term.view.critical_pairs R R \<and>
      (\<exists>\<delta>. s = s' \<cdot> \<delta> \<and> t = t' \<cdot> \<delta>) \<and> (\<exists>\<delta>. s' = s \<cdot> \<delta> \<and> t' = t \<cdot> \<delta>)"
    using overlap_instances[OF l apart imgu vd]
    unfolding s' t'
    by blast
qed

end
