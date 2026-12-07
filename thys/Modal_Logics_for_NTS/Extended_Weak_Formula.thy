theory Extended_Weak_Formula
imports
  Weak_Logical_Equivalence
begin

section \<open>Extended Weak Formulas\<close>

text \<open>This theory formalizes Section~7.4 (Disjunction elimination) of the journal version of
\emph{Modal Logics for Nominal Transition Systems}~\cite{DBLP:journals/lmcs/ParrowBEGW21}.
Throughout this theory, ``the paper'' refers to this journal version, and numbered definitions and
results (e.g., Definition~7.23) are those of the journal version.\<close>

subsection \<open>Auxiliary lemmas about bounded sets\<close>

lemma permute_map_bset_pointwise:
  assumes "\<And>x. x \<in> set_bset xset \<Longrightarrow> p \<bullet> f x = g (p \<bullet> x)"
  shows "p \<bullet> map_bset f xset = map_bset g (p \<bullet> xset)"
proof -
  have "set_bset (p \<bullet> map_bset f xset) = permute p ` f ` set_bset xset"
    by (metis map_bset.rep_eq permute_set_eq_image set_bset_eqvt)
  also have "\<dots> = g ` permute p ` set_bset xset"
    unfolding image_image by (rule image_cong) (simp_all add: assms)
  also have "\<dots> = set_bset (map_bset g (p \<bullet> xset))"
    by (metis map_bset.rep_eq permute_set_eq_image set_bset_eqvt)
  finally show ?thesis
    by (metis set_bset_inject)
qed

text \<open>The support of the image of a bounded set under a function~@{term "f c"} that is
equivariant (as a function of~@{term c} and its argument) on the set.\<close>

lemma supp_map_bset_param_subset:
  fixes c :: "'c::fs"
  assumes "finite (supp xset)"
    and "\<And>x p. x \<in> set_bset xset \<Longrightarrow> p \<bullet> f c x = f (p \<bullet> c) (p \<bullet> x)"
  shows "supp (map_bset (f c) xset) \<subseteq> supp c \<union> supp xset"
proof (rule supp_is_subset)
  show "(supp c \<union> supp xset) supports map_bset (f c) xset"
    unfolding supports_def
  proof (intro allI impI, elim conjE)
    fix a b
    assume "a \<notin> supp c \<union> supp xset" and "b \<notin> supp c \<union> supp xset"
    then have "(a \<rightleftharpoons> b) \<bullet> c = c" and "(a \<rightleftharpoons> b) \<bullet> xset = xset"
      by (simp_all add: fresh_def swap_fresh_fresh)
    moreover have "(a \<rightleftharpoons> b) \<bullet> map_bset (f c) xset = map_bset (f ((a \<rightleftharpoons> b) \<bullet> c)) ((a \<rightleftharpoons> b) \<bullet> xset)"
      by (rule permute_map_bset_pointwise) (rule assms(2))
    ultimately show "(a \<rightleftharpoons> b) \<bullet> map_bset (f c) xset = map_bset (f c) xset"
      by simp
  qed
next
  from assms(1) show "finite (supp c \<union> supp xset)"
    by (simp add: finite_supp)
qed

lemma supp_map_bset_subset:
  assumes "finite (supp xset)"
    and "\<And>x p. x \<in> set_bset xset \<Longrightarrow> p \<bullet> f x = f (p \<bullet> x)"
  shows "supp (map_bset f xset) \<subseteq> supp xset"
proof -
  have "supp (map_bset ((\<lambda>_. f) ()) xset) \<subseteq> supp () \<union> supp xset"
    using assms(1) by (rule supp_map_bset_param_subset) (simp add: assms(2))
  then show ?thesis
    by (simp add: pure_supp)
qed

lemma mem_set_bset_permute_iff:
  "x \<in> set_bset (p \<bullet> xset) \<longleftrightarrow> -p \<bullet> x \<in> set_bset xset"
  by (metis mem_permute_iff permute_minus_cancel(1) set_bset_eqvt)

lemma supp_bempty [simp]: "supp (bempty :: 'a::pt set['k]) = {}"
  by (simp add: supp_def bempty_eqvt)

lemma binsert_bsingleton_commute: "binsert x (bsingleton y) = binsert y (bsingleton x)"
  by (metis binsert.rep_eq insert_commute set_bset_bsingleton set_bset_inject)

lemma binsert_bsingleton_eq_iff:
  "binsert a (bsingleton b) = binsert c (bsingleton d) \<longleftrightarrow> (a = c \<and> b = d) \<or> (a = d \<and> b = c)"
  by (simp add: set_bset_inject[symmetric] binsert.rep_eq doubleton_eq_iff)


subsection \<open>Preliminaries\<close>

context nominal_ts
begin

  text \<open>A well-founded relation on formulas, to prove termination of ``structural'' recursion. (This
  should perhaps go into @{theory Modal_Logics_for_NTS.Formula} instead.)\<close>

  inductive_set formula_wf :: "(('idx,'pred,'act) formula \<times> ('idx,'pred,'act) formula) set"
    where
      Conj: "finite (supp xset) \<Longrightarrow> x \<in> set_bset xset \<Longrightarrow> (x, Conj xset) \<in> formula_wf"
    | Not: "(x, Not x) \<in> formula_wf"
    | Act: "(x, Act \<alpha> x) \<in> formula_wf"

  text \<open>Since @{const Act} is not injective (formulas are equal modulo $\alpha$-equivalence), the
  predecessors of @{term "Act \<alpha> x"} are all $\alpha$-variants of~@{term x}. We therefore prove
  well-foundedness by induction over formulas, generalized over all permutations.\<close>

  lemma wf_formula_wf: "wf formula_wf"
  proof (rule wfUNIVI)
    fix P :: "('idx,'pred,'act) formula \<Rightarrow> bool" and x :: "('idx,'pred,'act) formula"
    assume step: "\<forall>x. (\<forall>y. (y, x) \<in> formula_wf \<longrightarrow> P y) \<longrightarrow> P x"
    have "\<forall>p. P (p \<bullet> x)"
    proof (induct x)
      case (Conj xset)
      show ?case
      proof
        fix p
        from Conj.hyps have fin: "finite (supp (p \<bullet> xset))"
          by (metis permute_finite supp_eqvt)
        have "P y" if "(y, Conj (p \<bullet> xset)) \<in> formula_wf" for y
        proof -
          from that and fin have "y \<in> set_bset (p \<bullet> xset)"
            by (cases rule: formula_wf.cases) (metis Conj_eq_iff, metis Tree_free(1), metis Tree_free(3))
          then have "-p \<bullet> y \<in> set_bset xset"
            by (metis mem_permute_iff permute_minus_cancel(1) set_bset_eqvt)
          with Conj have "P (p \<bullet> -p \<bullet> y)"
            by blast
          then show "P y"
            by simp
        qed
        then have "P (Conj (p \<bullet> xset))"
          using step by blast
        with Conj.hyps show "P (p \<bullet> Conj xset)"
          by simp
      qed
    next
      case (Not x)
      show ?case
      proof
        fix p
        have "P y" if "(y, Not (p \<bullet> x)) \<in> formula_wf" for y
        proof -
          from that have "y = p \<bullet> x"
            by (cases rule: formula_wf.cases) (metis Tree_free(1), metis Not_eq_iff, metis Tree_free(5))
          with Not show "P y"
            by blast
        qed
        then have "P (Not (p \<bullet> x))"
          using step by blast
        then show "P (p \<bullet> Not x)"
          by simp
      qed
    next
      case (Pred \<phi>)
      show ?case
      proof
        fix p
        have "P y" if "(y, Pred (p \<bullet> \<phi>)) \<in> formula_wf" for y
          using that by (cases rule: formula_wf.cases) (metis Tree_free(2), metis Tree_free(4), metis Tree_free(6))
        then have "P (Pred (p \<bullet> \<phi>))"
          using step by blast
        then show "P (p \<bullet> Pred \<phi>)"
          by simp
      qed
    next
      case (Act \<alpha> x)
      show ?case
      proof
        fix p
        have "P y" if "(y, Act (p \<bullet> \<alpha>) (p \<bullet> x)) \<in> formula_wf" for y
        proof -
          from that obtain \<alpha>' where "Act \<alpha>' y = Act (p \<bullet> \<alpha>) (p \<bullet> x)"
            by (cases rule: formula_wf.cases) (metis Tree_free(3), metis Tree_free(5), metis)
          then obtain q where "q \<bullet> y = p \<bullet> x"
            by (metis Act_eq_iff_perm)
          then have "y = (- q + p) \<bullet> x"
            by (metis permute_minus_cancel(2) permute_plus)
          with Act show "P y"
            by blast
        qed
        then have "P (Act (p \<bullet> \<alpha>) (p \<bullet> x))"
          using step by blast
        then show "P (p \<bullet> Act \<alpha> x)"
          by simp
      qed
    qed
    then show "P x"
      by (metis permute_zero)
  qed

  lemma trancl_formula_wf_Disj:
    assumes "finite (supp xset)" and "x \<in> set_bset xset"
    shows "(x, Disj xset) \<in> formula_wf\<^sup>+"
    using assms by (metis (no_types, opaque_lifting) Disj_def finite_supp_map_bset_Not formula_wf.Conj formula_wf.Not image_eqI map_bset.rep_eq r_r_into_trancl trancl_into_trancl)

  text \<open>Two formulas are logically equivalent if they are validated by the same states.\<close>

  definition logically_equivalent :: "('idx,'pred,'act) formula \<Rightarrow> ('idx,'pred,'act) formula \<Rightarrow> bool" where
    "logically_equivalent x y \<equiv> (\<forall>P. P \<Turnstile> x \<longleftrightarrow> P \<Turnstile> y)"

  notation logically_equivalent (infix \<open>=\<cdot>\<close> 50)

  lemma logically_equivalent_refl [simp]: "x =\<cdot> x"
    using logically_equivalent_def by blast

end

context indexed_weak_nominal_ts
begin

  lemma supp_map_bset_weak_tau_modality [simp]: "supp (map_bset weak_tau_modality xset) = supp xset"
  proof -
    have "inj weak_tau_modality"
      by (simp add: inj_def)
    then have "\<And>xset yset :: _ set['a]. map_bset weak_tau_modality xset = map_bset weak_tau_modality yset \<longleftrightarrow> xset = yset"
      by (meson bset.inj_map injD)
    moreover have "\<And>p. p \<bullet> weak_tau_modality = weak_tau_modality"
      by (rule ext, simp add: permute_fun_def)
    ultimately show ?thesis
      unfolding supp_def by (simp add: map_bset_eqvt)
  qed

  text \<open>The weak $\tau$-modality distributes over disjunction (Lemma~7.24 of the paper).\<close>

  lemma tau_distributes_over_disjunction:
    assumes "finite (supp xset)"
    shows "(\<langle>\<langle>\<tau>\<rangle>\<rangle>(Disj xset)) =\<cdot> Disj (map_bset (\<lambda>x. \<langle>\<langle>\<tau>\<rangle>\<rangle>x) xset)"
    using assms by (auto simp add: logically_equivalent_def map_bset.rep_eq valid_weak_tau_modality
        weak_action_modality_tau)

end


subsection \<open>Extended weak formulas and (normal) preformulas\<close>

context indexed_weak_nominal_ts
begin

  text \<open>Extended weak formulas and preformulas are defined by simultaneous induction
  (Definition~7.23 of the paper).\<close>

  inductive extended_weak_formula :: "('idx,'pred,'act) formula \<Rightarrow> bool"
        and preformula :: "('idx,'pred,'act) formula \<Rightarrow> bool"
    where
      ewf_Conj: "finite (supp xset) \<Longrightarrow> (\<And>x. x \<in> set_bset xset \<Longrightarrow> extended_weak_formula x)
                     \<Longrightarrow> extended_weak_formula (Conj xset)"
    | ewf_Not: "extended_weak_formula x \<Longrightarrow> extended_weak_formula (Not x)"
    | ewf_Act: "extended_weak_formula x \<Longrightarrow> extended_weak_formula (\<langle>\<langle>\<alpha>\<rangle>\<rangle>x)"
    | ewf_Tau: "preformula x \<Longrightarrow> extended_weak_formula (\<langle>\<langle>\<tau>\<rangle>\<rangle>x)"
    | pf_Conj: "extended_weak_formula x \<Longrightarrow> preformula y \<Longrightarrow> preformula (Conj (binsert x (bsingleton y)))"
    | pf_Pred: "preformula (Pred \<phi>)"
    | pf_Disj: "finite (supp xset) \<Longrightarrow> (\<And>x. x \<in> set_bset xset \<Longrightarrow> preformula x) \<Longrightarrow> preformula (Disj xset)"

  lemma extended_weak_formula_preformula_eqvt:
    "(extended_weak_formula x \<longrightarrow> extended_weak_formula (p \<bullet> x)) \<and> (preformula x \<longrightarrow> preformula (p \<bullet> x))"
  proof (induct rule: extended_weak_formula_preformula.induct)
    case (ewf_Conj xset)
    then show ?case
      by (metis (no_types, opaque_lifting) Conj_eqvt extended_weak_formula_preformula.intros(1) mem_permute_iff permute_finite permute_minus_cancel(1) set_bset_eqvt supp_eqvt)
  next
    case (ewf_Not x)
    then show ?case
      by (simp add: extended_weak_formula_preformula.ewf_Not)
  next
    case (ewf_Act x \<alpha>)
    then show ?case
      by (simp add: extended_weak_formula_preformula.ewf_Act)
  next
    case (ewf_Tau x)
    then show ?case
      by (simp add: extended_weak_formula_preformula.ewf_Tau tau_eqvt)
  next
    case (pf_Conj x y)
    then show ?case
      by (simp add: extended_weak_formula_preformula.pf_Conj)
  next
    case (pf_Pred \<phi>)
    then show ?case
      by (simp add: extended_weak_formula_preformula.pf_Pred)
  next
    case (pf_Disj xset)
    then show ?case
      by (metis (mono_tags, lifting) Disj_eqvt extended_weak_formula_preformula.pf_Disj imageE map_bset.rep_eq map_bset_permute permute_finite supp_eqvt)
  qed                                            

  lemma extended_weak_formula_eqvt [eqvt]: "extended_weak_formula x \<Longrightarrow> extended_weak_formula (p \<bullet> x)"
    using extended_weak_formula_preformula_eqvt by blast

  lemma preformula_eqvt [eqvt]: "preformula x \<Longrightarrow> preformula (p \<bullet> x)"
    using extended_weak_formula_preformula_eqvt by blast

  inductive normal_preformula :: "('idx,'pred,'act) formula \<Rightarrow> bool"
    where
    npf_Conj: "weak_formula x \<Longrightarrow> normal_preformula (Conj (binsert (Pred \<phi>) (bsingleton x)))"
  | npf_Disj: "finite (supp xset) \<Longrightarrow> (\<And>x. x \<in> set_bset xset \<Longrightarrow> normal_preformula x) \<Longrightarrow> normal_preformula (Disj xset)"

  lemma normal_preformula_eqvt [eqvt]: "normal_preformula x \<Longrightarrow> normal_preformula (p \<bullet> x)"
  proof (induct rule: normal_preformula.induct)
    case (npf_Conj x \<phi>)
    then show ?case
      by (simp add: normal_preformula.npf_Conj)
  next
    case (npf_Disj xset)
    then show ?case
      by (metis (mono_tags, lifting) Disj_eqvt imageE map_bset.rep_eq map_bset_permute normal_preformula.npf_Disj permute_finite supp_eqvt)
  qed

end


subsection \<open>Translation functions\<close>

context indexed_weak_nominal_ts
begin

  text \<open>This is merely an auxiliary construction to distinguish between disjunctions and other
  formulas. Note that a formula of the form @{term "Not x"} could be a disjunction.\<close>

  definition is_Disj :: "('idx,'pred,'act) formula \<Rightarrow> bool"
    where "is_Disj x = (\<exists>xset. finite (supp xset) \<and> x = Disj xset)"

  lemma is_DisjI [intro]:
    assumes "finite (supp xset)" shows "is_Disj (Disj xset)"
    using assms unfolding is_Disj_def by auto

  lemma is_DisjE [elim]:
    assumes "is_Disj x"
    obtains xset where "finite (supp xset)" and "x = Disj xset"
    using assms unfolding is_Disj_def by auto

  lemma is_Disj_eqvt [eqvt]: "is_Disj x \<Longrightarrow> is_Disj (p \<bullet> x)"
    by (metis Disj_eqvt is_Disj_def permute_finite supp_eqvt)

  text \<open>@{term \<delta>} is a function from normal preformulas to (ordinary) weak formulas.\<close>

  text \<open>We keep this and similar definitions as simple as possible. The alternative would be to
  formulate them with assumptions on the kind of formula arguments, as phrased in the paper.\<close>

  function \<delta> :: "('idx,'pred,'act) formula \<Rightarrow> ('idx,'pred,'act) formula"
    where
      \<delta>_Disj: "finite (supp xset) \<Longrightarrow> \<delta> (Disj xset) = Disj (map_bset \<delta> xset)"
    | \<delta>_other: "\<not> is_Disj x \<Longrightarrow> \<delta> x = (\<langle>\<langle>\<tau>\<rangle>\<rangle>x)"
    by auto
  termination
    by (relation "formula_wf\<^sup>+") (metis wf_formula_wf wf_trancl, metis trancl_formula_wf_Disj)

  lemma \<delta>_eqvt [eqvt]: "p \<bullet> \<delta> x = \<delta> (p \<bullet> x)"
  proof (induct x arbitrary: p rule: \<delta>.induct)
    case (1 xset)
    have "supp (map_bset \<delta> xset) \<subseteq> supp xset"
      using "1.hyps" by (rule supp_map_bset_subset)
    then have fin: "finite (supp (map_bset \<delta> xset))"
      using "1.hyps"(1) by (rule finite_subset)
    have pfin: "finite (supp (p \<bullet> xset))"
      using "1.hyps"(1) by (simp only: supp_eqvt[symmetric] permute_finite)
    have meq: "p \<bullet> map_bset \<delta> xset = map_bset \<delta> (p \<bullet> xset)"
      by (rule permute_map_bset_pointwise) (rule "1.hyps"(2))
    have "p \<bullet> \<delta> (Disj xset) = Disj (map_bset \<delta> (p \<bullet> xset))"
      by (simp only: \<delta>_Disj[OF "1.hyps"(1)] Disj_eqvt[OF fin] meq)
    also have "\<dots> = \<delta> (p \<bullet> Disj xset)"
      by (simp only: \<delta>_Disj[OF pfin] Disj_eqvt[OF "1.hyps"(1)])
    finally show ?case .
  next
    case (2 x)
    then have "\<not> is_Disj (p \<bullet> x)"
      by (metis is_Disj_eqvt permute_minus_cancel(1))
    then show ?case
      using "2.hyps" by (simp add: tau_eqvt)
  qed

  lemma finite_supp_map_bset_\<delta> [simp]:
    assumes "finite (supp xset)"
    shows "finite (supp (map_bset \<delta> xset))"
  proof -
    have "supp (map_bset \<delta> xset) \<subseteq> supp xset"
      using assms by (rule supp_map_bset_subset) (rule \<delta>_eqvt)
    then show ?thesis
      using assms by (rule finite_subset)
  qed

  lemma \<delta>_of_normal_preformula_is_weak_formula:
    assumes "normal_preformula x"
    shows "weak_formula (\<delta> x)"
  using assms
  proof (induct x)
    case (npf_Conj x \<phi>)
    then show ?case
      by (simp add: Disj_def is_Disj_def wf_Pred)
  next
    case (npf_Disj xset)
    then show ?case
      by (metis (mono_tags, lifting) finite_supp_map_bset_\<delta> imageE \<delta>_Disj map_bset.rep_eq weak_formula_Disj)
  qed

  lemma \<delta>_equiv_weak_tau_modality: "\<delta> x =\<cdot> \<langle>\<langle>\<tau>\<rangle>\<rangle>x"
  proof (induct x rule: \<delta>.induct)
    case (1 xset)
    then show ?case
      by (auto simp add: logically_equivalent_def map_bset.rep_eq valid_weak_tau_modality
          weak_action_modality_tau)
  next
    case (2 x)
    then show ?case by simp
  qed

  text \<open>Lemmas to show that @{term \<epsilon>} below is well-defined.\<close>

  lemma not_weak_formula_Pred [simp]: "\<not> weak_formula (Pred \<phi>)"
  proof
    assume "weak_formula (Pred \<phi>)"
    then show "False"
    proof (cases)
      case (wf_Conj xset)
      then show ?thesis by (metis Tree_free(2))
    next
      case (wf_Not x)
      then show ?thesis by (metis Tree_free(4))
    next
      case (wf_Act x \<alpha>)
      then show ?thesis by (metis Disj_def Tree_free(4) weak_action_modality_def weak_tau_modality_def)
    next
      case (wf_Pred x \<phi>)
      then show ?thesis by (metis Disj_def Tree_free(4) weak_action_modality_tau weak_tau_modality_def)
    qed
  qed

  text \<open>@{term \<epsilon>} is a function from (ordinary) weak formulas and normal preformulas to normal
  preformulas.\<close>

  function \<epsilon> :: "('idx,'pred,'act) formula \<Rightarrow> ('idx,'pred,'act) formula \<Rightarrow> ('idx,'pred,'act) formula"
    where
      \<epsilon>_Conj: "weak_formula y \<Longrightarrow> \<epsilon> x (Conj (binsert (Pred \<phi>) (bsingleton y))) = Conj (binsert (Pred \<phi>) (bsingleton (Conj (binsert y (bsingleton x)))))"
    | \<epsilon>_Disj: "finite (supp yset) \<Longrightarrow> \<epsilon> x (Disj yset) = Disj (map_bset (\<epsilon> x) yset)"
    | \<epsilon>_other: "\<not> is_Disj y \<Longrightarrow> \<not> normal_preformula y \<Longrightarrow> \<epsilon> x y = Conj (binsert y (bsingleton x))"  \<comment> \<open>dummy to make the clauses exhaustive\<close>
  proof goal_cases
    case (1 P z)
    obtain x y where z: "z = (x, y)"
      by fastforce
    show ?case
    proof (cases "is_Disj y")
      case True
      then obtain yset where "finite (supp yset)" and "y = Disj yset"
        by (rule is_DisjE)
      with z show P
        by (intro "1"(2)[of yset x]) simp_all
    next
      case False
      show P
      proof (cases "normal_preformula y")
        case True
        then show P
        proof (cases rule: normal_preformula.cases)
          case (npf_Conj w \<phi>)
          with z show P
            by (intro "1"(1)[of w x \<phi>]) simp_all
        next
          case (npf_Disj yset)
          with False show P
            by (simp add: is_DisjI)
        qed
      next
        case False
        with \<open>\<not> is_Disj y\<close> and z show P
          by (intro "1"(3)[of y x]) simp_all
      qed
    qed
  next
    case 2
    then show ?case
      by (auto simp add: binsert_bsingleton_eq_iff)
  next
    case 3
    then show ?case
      by (simp add: Disj_def)
  next
    case 4
    then show ?case
      by (auto simp add: npf_Conj)
  qed auto
  termination
  proof (relation "inv_image (formula_wf\<^sup>+) snd")
    show "wf (inv_image (formula_wf\<^sup>+) snd)"
      by (simp add: wf_formula_wf wf_trancl)
  qed (simp add: trancl_formula_wf_Disj)

  lemma \<epsilon>_eqvt [eqvt]: "p \<bullet> \<epsilon> x y = \<epsilon> (p \<bullet> x) (p \<bullet> y)"
  proof (induct x y arbitrary: p rule: \<epsilon>.induct)
    case (1 y x \<phi>)
    then show ?case
      by (simp add: binsert_eqvt bsingleton_eqvt)
  next
    case (2 yset x)
    have "supp (map_bset (\<epsilon> x) yset) \<subseteq> supp x \<union> supp yset"
      using "2.hyps" by (rule supp_map_bset_param_subset)
    then have fin: "finite (supp (map_bset (\<epsilon> x) yset))"
      using "2.hyps"(1) by (simp add: finite_subset finite_supp)
    have pfin: "finite (supp (p \<bullet> yset))"
      using "2.hyps"(1) by (simp only: supp_eqvt[symmetric] permute_finite)
    have meq: "p \<bullet> map_bset (\<epsilon> x) yset = map_bset (\<epsilon> (p \<bullet> x)) (p \<bullet> yset)"
      by (rule permute_map_bset_pointwise) (rule "2.hyps"(2))
    have "p \<bullet> \<epsilon> x (Disj yset) = Disj (map_bset (\<epsilon> (p \<bullet> x)) (p \<bullet> yset))"
      by (simp only: \<epsilon>_Disj[OF "2.hyps"(1)] Disj_eqvt[OF fin] meq)
    also have "\<dots> = \<epsilon> (p \<bullet> x) (p \<bullet> Disj yset)"
      by (simp only: \<epsilon>_Disj[OF pfin] Disj_eqvt[OF "2.hyps"(1)])
    finally show ?case .
  next
    case (3 y x)
    then moreover have "\<not> is_Disj (p \<bullet> y)" and "\<not> normal_preformula (p \<bullet> y)"
      by (metis is_Disj_eqvt permute_minus_cancel(2), metis normal_preformula_eqvt permute_minus_cancel(2))
    ultimately show ?case
      by simp
  qed

  lemma finite_supp_map_bset_\<epsilon> [simp]:
    assumes "finite (supp xset)"
    shows "finite (supp (map_bset (\<epsilon> x) xset))"
  proof -
    have "supp (map_bset (\<epsilon> x) xset) \<subseteq> supp x \<union> supp xset"
      using assms by (rule supp_map_bset_param_subset) (rule \<epsilon>_eqvt)
    with assms show ?thesis
      by (simp add: finite_subset finite_supp)
  qed

  lemma \<epsilon>_of_weak_formula_normal_preformula_is_normal_preformula:
    assumes "weak_formula x"
        and "normal_preformula y"
      shows "normal_preformula (\<epsilon> x y)"
    using assms(2) assms(1)
  proof (induct y)
    case (npf_Conj y' \<phi>)
    from npf_Conj have "weak_formula (Conj (binsert y' (bsingleton x)))"
      by (intro weak_formula.wf_Conj) (auto simp add: binsert.rep_eq)
    then have "normal_preformula (Conj (binsert (Pred \<phi>) (bsingleton (Conj (binsert y' (bsingleton x))))))"
      by (rule normal_preformula.npf_Conj)
    with npf_Conj show ?case
      by simp
  next
    case (npf_Disj xset)
    have "normal_preformula (Disj (map_bset (\<epsilon> x) xset))"
    proof (rule normal_preformula.npf_Disj)
      from npf_Disj show "finite (supp (map_bset (\<epsilon> x) xset))"
        by simp
    next
      fix y
      assume "y \<in> set_bset (map_bset (\<epsilon> x) xset)"
      then obtain y' where "y' \<in> set_bset xset" and "y = \<epsilon> x y'"
        by (auto simp add: map_bset.rep_eq)
      with npf_Disj show "normal_preformula y"
        by blast
    qed
    with npf_Disj show ?case
      by simp
  qed

  lemma \<epsilon>_equiv_Conj: "\<epsilon> x y =\<cdot> Conj (binsert y (bsingleton x))"
  proof (induct x y rule: \<epsilon>.induct)
    case (1 y x \<phi>)
    then show ?case
      by (auto simp add: logically_equivalent_def binsert.rep_eq)
  next
    case (2 yset x)
    then show ?case
      by (auto simp add: logically_equivalent_def map_bset.rep_eq binsert.rep_eq)
  next
    case (3 y x)
    then show ?case
      by simp
  qed


  subsection \<open>Auxiliary lemmas\<close>

  text \<open>Logical equivalence of formulas.\<close>

  lemma logically_equivalent_sym: "x =\<cdot> y \<Longrightarrow> y =\<cdot> x"
    by (simp add: logically_equivalent_def)

  lemma logically_equivalent_trans: "x =\<cdot> y \<Longrightarrow> y =\<cdot> z \<Longrightarrow> x =\<cdot> z"
    by (simp add: logically_equivalent_def)

  lemma logically_equivalent_eqvt:
    assumes "x =\<cdot> y"
    shows "p \<bullet> x =\<cdot> p \<bullet> y"
    unfolding logically_equivalent_def
  proof
    fix P :: 'state
    have "\<And>z. P \<Turnstile> p \<bullet> z \<longleftrightarrow> (-p \<bullet> P) \<Turnstile> z"
      by (metis permute_minus_cancel(1) permute_minus_cancel(2) valid_eqvt)
    moreover from assms have "(-p \<bullet> P) \<Turnstile> x \<longleftrightarrow> (-p \<bullet> P) \<Turnstile> y"
      by (simp add: logically_equivalent_def)
    ultimately show "P \<Turnstile> p \<bullet> x \<longleftrightarrow> P \<Turnstile> p \<bullet> y"
      by blast
  qed

  lemma Not_cong: "x =\<cdot> y \<Longrightarrow> Not x =\<cdot> Not y"
    by (simp add: logically_equivalent_def)

  lemma Conj_map_bset_cong:
    assumes "finite (supp xset)" and "finite (supp (map_bset f xset))"
      and "\<And>x. x \<in> set_bset xset \<Longrightarrow> x =\<cdot> f x"
    shows "Conj xset =\<cdot> Conj (map_bset f xset)"
    using assms by (auto simp add: logically_equivalent_def map_bset.rep_eq)

  lemma Disj_map_bset_cong:
    assumes "finite (supp xset)" and "finite (supp (map_bset f xset))"
      and "\<And>x. x \<in> set_bset xset \<Longrightarrow> x =\<cdot> f x"
    shows "Disj xset =\<cdot> Disj (map_bset f xset)"
    using assms by (auto simp add: logically_equivalent_def map_bset.rep_eq)

  lemma valid_Conj_pair [simp]:
    "P \<Turnstile> Conj (binsert x (bsingleton (y :: ('idx,'pred,'act) formula))) \<longleftrightarrow> P \<Turnstile> x \<and> P \<Turnstile> y"
    by (simp add: binsert.rep_eq)

  lemma valid_Disj_pair [simp]:
    "P \<Turnstile> Disj (binsert x (bsingleton (y :: ('idx,'pred,'act) formula))) \<longleftrightarrow> P \<Turnstile> x \<or> P \<Turnstile> y"
    by (simp add: binsert.rep_eq)

  lemma bn_fresh_weak_action_modality: "bn \<alpha> \<sharp>* (\<langle>\<langle>\<alpha>\<rangle>\<rangle>x)"
  proof (cases "\<alpha> = \<tau>")
    case True
    then show ?thesis
      by (simp add: fresh_star_def)
  next
    case False
    have "bn \<alpha> \<sharp>* Act \<alpha> (weak_tau_modality x)"
      by (fact bn_fresh_Act)
    with False show ?thesis
      by (simp add: weak_action_modality_not_tau fresh_star_def fresh_def)
  qed

  lemma weak_action_modality_cong:
    assumes "x =\<cdot> y"
    shows "(\<langle>\<langle>\<alpha>\<rangle>\<rangle>x) =\<cdot> (\<langle>\<langle>\<alpha>\<rangle>\<rangle>y)"
    unfolding logically_equivalent_def
  proof
    fix P :: 'state
    obtain q where 1: "(q \<bullet> bn \<alpha>) \<sharp>* P" and 2: "supp (\<langle>\<langle>\<alpha>\<rangle>\<rangle>x, \<langle>\<langle>\<alpha>\<rangle>\<rangle>y) \<sharp>* q"
    proof (rule at_set_avoiding2[of "bn \<alpha>" P "(\<langle>\<langle>\<alpha>\<rangle>\<rangle>x, \<langle>\<langle>\<alpha>\<rangle>\<rangle>y)", THEN exE])
      show "finite (bn \<alpha>)" by (fact bn_finite)
    next
      show "finite (supp P)" by (fact finite_supp)
    next
      show "finite (supp (\<langle>\<langle>\<alpha>\<rangle>\<rangle>x, \<langle>\<langle>\<alpha>\<rangle>\<rangle>y))" by (fact finite_supp)
    next
      show "bn \<alpha> \<sharp>* (\<langle>\<langle>\<alpha>\<rangle>\<rangle>x, \<langle>\<langle>\<alpha>\<rangle>\<rangle>y)"
        by (simp add: fresh_star_Pair bn_fresh_weak_action_modality)
    qed metis
    from 2 have "supp (\<langle>\<langle>\<alpha>\<rangle>\<rangle>x) \<sharp>* q" and "supp (\<langle>\<langle>\<alpha>\<rangle>\<rangle>y) \<sharp>* q"
      by (simp_all add: supp_Pair fresh_star_Un)
    then have ex: "(\<langle>\<langle>\<alpha>\<rangle>\<rangle>x) = (\<langle>\<langle>q \<bullet> \<alpha>\<rangle>\<rangle>(q \<bullet> x))" and ey: "(\<langle>\<langle>\<alpha>\<rangle>\<rangle>y) = (\<langle>\<langle>q \<bullet> \<alpha>\<rangle>\<rangle>(q \<bullet> y))"
      by (metis supp_perm_eq weak_action_modality_eqvt)+
    from 1 have fresh: "bn (q \<bullet> \<alpha>) \<sharp>* P"
      by (simp add: bn_eqvt)
    from assms have "q \<bullet> x =\<cdot> q \<bullet> y"
      by (rule logically_equivalent_eqvt)
    with fresh show "P \<Turnstile> \<langle>\<langle>\<alpha>\<rangle>\<rangle>x \<longleftrightarrow> P \<Turnstile> \<langle>\<langle>\<alpha>\<rangle>\<rangle>y"
      unfolding ex ey by (simp add: valid_weak_action_modality_fresh logically_equivalent_def)
  qed

  text \<open>Each formula is a proper subformula of its weak action modality.\<close>

  lemma trancl_formula_wf_weak_tau_modality: "(x, weak_tau_modality x) \<in> formula_wf\<^sup>+"
  proof -
    have "set_bset (Abs_bset UNIV :: nat set['idx]) = UNIV"
      by simp
    then have "x \<in> set_bset (map_bset (tau_steps x) (Abs_bset UNIV :: nat set['idx]))"
      by (metis UNIV_I image_eqI map_bset.rep_eq tau_steps.simps(1))
    then show ?thesis
      unfolding weak_tau_modality_def by (metis finite_supp_map_bset_tau_steps trancl_formula_wf_Disj)
  qed

  lemma trancl_formula_wf_weak_action_modality: "(x, \<langle>\<langle>\<alpha>\<rangle>\<rangle>x) \<in> formula_wf\<^sup>+"
  proof (cases "\<alpha> = \<tau>")
    case True
    then show ?thesis
      by (simp add: weak_action_modality_tau trancl_formula_wf_weak_tau_modality)
  next
    case False
    have "(x, weak_tau_modality x) \<in> formula_wf\<^sup>+"
      by (fact trancl_formula_wf_weak_tau_modality)
    moreover have "(weak_tau_modality x, Act \<alpha> (weak_tau_modality x)) \<in> formula_wf\<^sup>+"
      by (simp add: formula_wf.Act r_into_trancl')
    moreover have "(Act \<alpha> (weak_tau_modality x), weak_tau_modality (Act \<alpha> (weak_tau_modality x))) \<in> formula_wf\<^sup>+"
      by (fact trancl_formula_wf_weak_tau_modality)
    ultimately show ?thesis
      using False by (metis trancl_trans weak_action_modality_not_tau)
  qed

  lemma trancl_formula_wf_Conj_pair:
    "(x, Conj (binsert x (bsingleton (y :: ('idx,'pred,'act) formula)))) \<in> formula_wf\<^sup>+"
    "(y, Conj (binsert x (bsingleton (y :: ('idx,'pred,'act) formula)))) \<in> formula_wf\<^sup>+"
    by (simp_all add: r_into_trancl' formula_wf.Conj binsert.rep_eq)

  text \<open>Properties of extended weak formulas and preformulas.\<close>

  lemma extended_weak_formula_eqvt_iff [simp]:
    "extended_weak_formula (p \<bullet> x) \<longleftrightarrow> extended_weak_formula x"
    by (metis extended_weak_formula_eqvt permute_minus_cancel(2))

  lemma preformula_eqvt_iff [simp]:
    "preformula (p \<bullet> x) \<longleftrightarrow> preformula x"
    by (metis preformula_eqvt permute_minus_cancel(2))

  lemma weak_action_modality_neq_Act: "(\<langle>\<langle>\<alpha>\<rangle>\<rangle>x) \<noteq> Act \<beta> y"
    by (simp add: weak_action_modality_def weak_tau_modality_def Disj_def)

  lemma not_extended_weak_formula_Act: "\<not> extended_weak_formula (Act \<alpha> x)"
  proof
    assume "extended_weak_formula (Act \<alpha> x)"
    then show False
      by (cases rule: extended_weak_formula.cases)
         (metis Tree_free(3), metis Tree_free(5), metis weak_action_modality_neq_Act, metis weak_action_modality_neq_Act)
  qed


  lemma Conj_neq_weak_action_modality:
    assumes "finite (supp xset)"
    shows "Conj xset \<noteq> \<langle>\<langle>\<alpha>\<rangle>\<rangle>x"
    using assms by (simp add: weak_action_modality_def weak_tau_modality_def Disj_def)

  lemma Pred_neq_weak_action_modality: "Pred \<phi> \<noteq> \<langle>\<langle>\<alpha>\<rangle>\<rangle>x"
    unfolding weak_action_modality_def weak_tau_modality_def Disj_def by (simp, metis Tree_free(4))

  lemma Conj_pair_neq_Disj:
    assumes "finite (supp xset)"
    shows "Conj (binsert x (bsingleton (y :: ('idx,'pred,'act) formula))) \<noteq> Disj xset"
    by (simp add: Disj_def)

  lemma not_preformula_Act: "\<not> preformula (Act \<alpha> x)"
  proof
    assume "preformula (Act \<alpha> x)"
    then show False
      by (cases rule: preformula.cases) (metis Tree_free(3) finite_supp_binsert_bsingleton, metis Tree_free(6), metis Disj_def Tree_free(5))
  qed

  lemma weak_action_modality_eq_tau:
    assumes "(\<langle>\<langle>\<alpha>\<rangle>\<rangle>x) = (\<langle>\<langle>\<tau>\<rangle>\<rangle>y)"
    shows "(\<alpha> = \<tau> \<and> y = x) \<or> y = Act \<alpha> (weak_tau_modality x)"
    using assms by (simp add: weak_action_modality_def split: if_splits)

  lemma weak_action_modality_SOME_witness:
    assumes "extended_weak_formula x"
    obtains \<alpha>' x' where "extended_weak_formula x'" and "(\<langle>\<langle>\<alpha>'\<rangle>\<rangle>x') = (\<langle>\<langle>\<alpha>\<rangle>\<rangle>x)"
      and "(\<alpha>',x') = (SOME (\<alpha>'',x''). extended_weak_formula x'' \<and> (\<langle>\<langle>\<alpha>''\<rangle>\<rangle>x'') = (\<langle>\<langle>\<alpha>'\<rangle>\<rangle>x'))"
  proof -
    define z where "z = (SOME (\<alpha>',x'). extended_weak_formula x' \<and> (\<langle>\<langle>\<alpha>'\<rangle>\<rangle>x') = (\<langle>\<langle>\<alpha>\<rangle>\<rangle>x))"
    obtain \<alpha>' x' where "(\<alpha>',x') = z"
      by (cases z) blast
    with z_def have some: "(\<alpha>',x') = (SOME (\<alpha>',x'). extended_weak_formula x' \<and> (\<langle>\<langle>\<alpha>'\<rangle>\<rangle>x') = (\<langle>\<langle>\<alpha>\<rangle>\<rangle>x))"
      by simp
    from assms have "\<exists>z. case z of (\<alpha>',x') \<Rightarrow> extended_weak_formula x' \<and> (\<langle>\<langle>\<alpha>'\<rangle>\<rangle>x') = (\<langle>\<langle>\<alpha>\<rangle>\<rangle>x)"
      by (intro exI[of _ "(\<alpha>,x)"]) simp
    then have "case (\<alpha>',x') of (\<alpha>',x') \<Rightarrow> extended_weak_formula x' \<and> (\<langle>\<langle>\<alpha>'\<rangle>\<rangle>x') = (\<langle>\<langle>\<alpha>\<rangle>\<rangle>x)"
      unfolding some by (rule someI_ex)
    then have 1: "extended_weak_formula x'" and 2: "(\<langle>\<langle>\<alpha>'\<rangle>\<rangle>x') = (\<langle>\<langle>\<alpha>\<rangle>\<rangle>x)"
      by (simp_all only: prod.case)
    have "(\<alpha>',x') = (SOME (\<alpha>'',x''). extended_weak_formula x'' \<and> (\<langle>\<langle>\<alpha>''\<rangle>\<rangle>x'') = (\<langle>\<langle>\<alpha>'\<rangle>\<rangle>x'))"
      by (subst 2) (rule some)
    with 1 and 2 show thesis
      by (rule that)
  qed


subsection \<open>Translation of extended weak formulas into weak formulas\<close>

  text \<open>@{term \<Delta>} is a function from extended weak formulas to (ordinary) weak formulas.
  @{term \<Delta>\<^sub>p\<^sub>r\<^sub>e} is a function from preformulas to normal preformulas.

  A formula may be both an extended weak formula and a preformula (e.g., the empty disjunction,
  or the conjunction of an extended weak formula with the empty disjunction).  Hence a conjunction
  @{term "Conj (binsert x (bsingleton y))"} may be decomposable as~$E \wedge B$ in two ways.  The
  paper's definition of $\Delta_{\mathit{pre}}(E \wedge B)$ is ambiguous in this case.  We resolve
  the ambiguity symmetrically, by taking the disjunction of both translations.  This keeps
  @{term \<Delta>\<^sub>p\<^sub>r\<^sub>e} equivariant, which is needed to show that the conjunctions and disjunctions
  produced by the translation are finitely supported.\<close>

  function \<Delta> :: "('idx,'pred,'act) formula \<Rightarrow> ('idx,'pred,'act) formula"
     and \<Delta>\<^sub>p\<^sub>r\<^sub>e :: "('idx,'pred,'act) formula \<Rightarrow> ('idx,'pred,'act) formula"
  where
    \<Delta>_Conj: "finite (supp xset) \<Longrightarrow> (\<And>x. x \<in> set_bset xset \<Longrightarrow> extended_weak_formula x)
                \<Longrightarrow> \<Delta> (Conj xset) = Conj (map_bset \<Delta> xset)"
  | \<Delta>_Not:  "extended_weak_formula x \<Longrightarrow> (\<And>\<alpha> y. extended_weak_formula y \<Longrightarrow> Not x \<noteq> \<langle>\<langle>\<alpha>\<rangle>\<rangle>y)
                \<Longrightarrow> (\<And>y. preformula y \<Longrightarrow> Not x \<noteq> \<langle>\<langle>\<tau>\<rangle>\<rangle>y) \<Longrightarrow> \<Delta> (Not x) = Not (\<Delta> x)"
      \<comment> \<open>note the additional assumptions to make this clause disjoint from the next two\<close>
  | \<Delta>_Act:  "extended_weak_formula x
                \<Longrightarrow> (\<alpha>,x) = (SOME (\<alpha>',x'). extended_weak_formula x' \<and> (\<langle>\<langle>\<alpha>'\<rangle>\<rangle>x') = (\<langle>\<langle>\<alpha>\<rangle>\<rangle>x))
                \<Longrightarrow> \<Delta> (\<langle>\<langle>\<alpha>\<rangle>\<rangle>x) = \<langle>\<langle>\<alpha>\<rangle>\<rangle>(\<Delta> x)"
      \<comment> \<open>note the additional assumption (using SOME) to make the pattern match unique\<close>
  | \<Delta>_Tau:  "preformula x \<Longrightarrow> \<not> extended_weak_formula x \<Longrightarrow> \<Delta> (\<langle>\<langle>\<tau>\<rangle>\<rangle>x) = \<delta> (\<Delta>\<^sub>p\<^sub>r\<^sub>e x)"
      \<comment> \<open>note the additional assumption to make this clause disjoint from the previous one\<close>
  | \<Delta>_other: "\<not> extended_weak_formula x \<Longrightarrow> \<Delta> x = x"
      \<comment> \<open>dummy to make the clauses exhaustive\<close>
  | \<Delta>\<^sub>p\<^sub>r\<^sub>e_Conj: "extended_weak_formula x \<Longrightarrow> preformula y
                  \<Longrightarrow> \<Delta>\<^sub>p\<^sub>r\<^sub>e (Conj (binsert x (bsingleton y))) =
                        (if extended_weak_formula y \<and> preformula x
                         then Disj (binsert (\<epsilon> (\<Delta> x) (\<Delta>\<^sub>p\<^sub>r\<^sub>e y)) (bsingleton (\<epsilon> (\<Delta> y) (\<Delta>\<^sub>p\<^sub>r\<^sub>e x))))
                         else \<epsilon> (\<Delta> x) (\<Delta>\<^sub>p\<^sub>r\<^sub>e y))"
      \<comment> \<open>symmetric in case the conjunction can be decomposed in two ways\<close>
  | \<Delta>\<^sub>p\<^sub>r\<^sub>e_Pred: "\<Delta>\<^sub>p\<^sub>r\<^sub>e (Pred \<phi>) = Conj (binsert (Pred \<phi>) (bsingleton (Conj bempty)))"
  | \<Delta>\<^sub>p\<^sub>r\<^sub>e_Disj: "finite (supp xset) \<Longrightarrow> (\<And>x. x \<in> set_bset xset \<Longrightarrow> preformula x)
                  \<Longrightarrow> \<Delta>\<^sub>p\<^sub>r\<^sub>e (Disj xset) = Disj (map_bset \<Delta>\<^sub>p\<^sub>r\<^sub>e xset)"
  | \<Delta>\<^sub>p\<^sub>r\<^sub>e_other: "\<not> preformula x \<Longrightarrow> \<Delta>\<^sub>p\<^sub>r\<^sub>e x = x"
      \<comment> \<open>dummy to make the clauses exhaustive\<close>
  proof goal_cases
  case (1 P x)
  note prems = "1"
  show ?case
  proof (cases x)
    case (Inl a)
    show P
    proof (cases "extended_weak_formula a")
      case False
      with Inl show P
        by (intro prems(5)[of a]) simp_all
    next
      case True
      then show P
      proof (cases rule: extended_weak_formula.cases)
        case (ewf_Conj xset)
        with Inl show P
          by (intro prems(1)[of xset]) simp_all
      next
        case (ewf_Not y)
        show P
        proof (cases "\<exists>\<alpha> z. extended_weak_formula z \<and> Not y = \<langle>\<langle>\<alpha>\<rangle>\<rangle>z")
          case True
          then obtain \<alpha> z where "extended_weak_formula z" and eq: "Not y = \<langle>\<langle>\<alpha>\<rangle>\<rangle>z"
            by blast
          from this(1) obtain \<alpha>' z' where "extended_weak_formula z'" and "(\<langle>\<langle>\<alpha>'\<rangle>\<rangle>z') = (\<langle>\<langle>\<alpha>\<rangle>\<rangle>z)"
            and "(\<alpha>',z') = (SOME (\<alpha>'',z''). extended_weak_formula z'' \<and> (\<langle>\<langle>\<alpha>''\<rangle>\<rangle>z'') = (\<langle>\<langle>\<alpha>'\<rangle>\<rangle>z'))"
            by (rule weak_action_modality_SOME_witness)
          moreover from this(2) and eq and Inl and ewf_Not(1) have "x = Inl (\<langle>\<langle>\<alpha>'\<rangle>\<rangle>z')"
            by simp
          ultimately show P
            by (intro prems(3)[of z' \<alpha>']) assumption+
        next
          case False
          note no_act = this
          show P
          proof (cases "\<exists>z. preformula z \<and> Not y = \<langle>\<langle>\<tau>\<rangle>\<rangle>z")
            case True
            then obtain z where pf: "preformula z" and eq: "Not y = \<langle>\<langle>\<tau>\<rangle>\<rangle>z"
              by blast
            with no_act have "\<not> extended_weak_formula z"
              by blast
            moreover from eq and Inl and ewf_Not(1) have "x = Inl (\<langle>\<langle>\<tau>\<rangle>\<rangle>z)"
              by simp
            ultimately show P
              using pf by (intro prems(4)[of z]) simp_all
          next
            case False
            show P
            proof (rule prems(2)[of y])
              show "extended_weak_formula y" by (fact ewf_Not(2))
            next
              fix \<alpha> z
              assume "extended_weak_formula z"
              with no_act show "Not y \<noteq> \<langle>\<langle>\<alpha>\<rangle>\<rangle>z"
                by blast
            next
              fix z
              assume "preformula z"
              with False show "Not y \<noteq> \<langle>\<langle>\<tau>\<rangle>\<rangle>z"
                by blast
            next
              from Inl and ewf_Not(1) show "x = Inl (Not y)"
                by simp
            qed
          qed
        qed
      next
        case (ewf_Act z \<alpha>)
        from ewf_Act(2) obtain \<alpha>' z' where "extended_weak_formula z'" and "(\<langle>\<langle>\<alpha>'\<rangle>\<rangle>z') = (\<langle>\<langle>\<alpha>\<rangle>\<rangle>z)"
          and "(\<alpha>',z') = (SOME (\<alpha>'',z''). extended_weak_formula z'' \<and> (\<langle>\<langle>\<alpha>''\<rangle>\<rangle>z'') = (\<langle>\<langle>\<alpha>'\<rangle>\<rangle>z'))"
          by (rule weak_action_modality_SOME_witness)
        moreover from this(2) and Inl and ewf_Act(1) have "x = Inl (\<langle>\<langle>\<alpha>'\<rangle>\<rangle>z')"
          by simp
        ultimately show P
          by (intro prems(3)[of z' \<alpha>']) assumption+
      next
        case (ewf_Tau z)
        show P
        proof (cases "extended_weak_formula z")
          case True
          then obtain \<alpha>' z' where "extended_weak_formula z'" and "(\<langle>\<langle>\<alpha>'\<rangle>\<rangle>z') = (\<langle>\<langle>\<tau>\<rangle>\<rangle>z)"
            and "(\<alpha>',z') = (SOME (\<alpha>'',z''). extended_weak_formula z'' \<and> (\<langle>\<langle>\<alpha>''\<rangle>\<rangle>z'') = (\<langle>\<langle>\<alpha>'\<rangle>\<rangle>z'))"
            by (rule weak_action_modality_SOME_witness)
          moreover from this(2) and Inl and ewf_Tau(1) have "x = Inl (\<langle>\<langle>\<alpha>'\<rangle>\<rangle>z')"
            by simp
          ultimately show P
            by (intro prems(3)[of z' \<alpha>']) assumption+
        next
          case False
          with ewf_Tau and Inl show P
            by (intro prems(4)[of z]) simp_all
        qed
      qed
    qed
  next
    case (Inr b)
    show P
    proof (cases "preformula b")
      case False
      with Inr show P
        by (intro prems(9)[of b]) simp_all
    next
      case True
      then show P
      proof (cases rule: preformula.cases)
        case (pf_Conj y z)
        with Inr show P
          by (intro prems(6)[of y z]) simp_all
      next
        case (pf_Pred \<phi>)
        with Inr show P
          by (intro prems(7)[of \<phi>]) simp
      next
        case (pf_Disj xset)
        with Inr show P
          by (intro prems(8)[of xset]) simp_all
      qed
    qed
  qed
next
  case 19
  then show ?case
    by (auto simp add: weak_action_modality_tau) (metis Pair_inject)
next
  case 20
  then show ?case
    by (metis sum.inject(1) weak_action_modality_eq_tau not_preformula_Act)
next
  case 26
  then show ?case
    by (simp add: weak_action_modality_tau)
next
  case 42
  then show ?case
    by (metis sum.inject(2) Disj_def Tree_free(4))
qed (auto simp add: extended_weak_formula_preformula.intros Conj_neq_weak_action_modality
      Conj_neq_weak_action_modality[symmetric] Pred_neq_weak_action_modality Pred_neq_weak_action_modality[symmetric]
      not_extended_weak_formula_Act not_preformula_Act Conj_pair_neq_Disj Conj_pair_neq_Disj[symmetric]
      binsert_bsingleton_eq_iff binsert_bsingleton_commute)
  termination
  proof (relation "inv_image (formula_wf\<^sup>+) (case_sum id id)")
    show "wf (inv_image (formula_wf\<^sup>+) (case_sum id id))"
      by (simp add: wf_formula_wf wf_trancl)
  qed (auto simp add: trancl_formula_wf_Conj_pair intro: r_into_trancl' formula_wf.intros
         trancl_formula_wf_weak_action_modality trancl_formula_wf_Disj)

  text \<open>The defining equations are conditional; we use them explicitly.\<close>

  declare \<Delta>_Conj [simp del] \<Delta>_Not [simp del] \<Delta>_Act [simp del] \<Delta>_Tau [simp del] \<Delta>_other [simp del]
    \<Delta>\<^sub>p\<^sub>r\<^sub>e_Conj [simp del] \<Delta>\<^sub>p\<^sub>r\<^sub>e_Pred [simp del] \<Delta>\<^sub>p\<^sub>r\<^sub>e_Disj [simp del] \<Delta>\<^sub>p\<^sub>r\<^sub>e_other [simp del]

  text \<open>Equivariance of @{term \<Delta>} and @{term \<Delta>\<^sub>p\<^sub>r\<^sub>e}.\<close>

  lemma \<Delta>_weak_action_modality_exists:
    assumes "extended_weak_formula x"
    obtains \<alpha>' x' where "extended_weak_formula x'" and "(\<langle>\<langle>\<alpha>'\<rangle>\<rangle>x') = (\<langle>\<langle>\<alpha>\<rangle>\<rangle>x)"
      and "\<Delta> (\<langle>\<langle>\<alpha>\<rangle>\<rangle>x) = \<langle>\<langle>\<alpha>'\<rangle>\<rangle>(\<Delta> x')"
  proof -
    from assms obtain \<alpha>' x' where 1: "extended_weak_formula x'" and 2: "(\<langle>\<langle>\<alpha>'\<rangle>\<rangle>x') = (\<langle>\<langle>\<alpha>\<rangle>\<rangle>x)"
      and some: "(\<alpha>',x') = (SOME (\<alpha>'',x''). extended_weak_formula x'' \<and> (\<langle>\<langle>\<alpha>''\<rangle>\<rangle>x'') = (\<langle>\<langle>\<alpha>'\<rangle>\<rangle>x'))"
      by (rule weak_action_modality_SOME_witness)
    from 1 and some have "\<Delta> (\<langle>\<langle>\<alpha>'\<rangle>\<rangle>x') = \<langle>\<langle>\<alpha>'\<rangle>\<rangle>(\<Delta> x')"
      by (rule \<Delta>_Act)
    then have "\<Delta> (\<langle>\<langle>\<alpha>\<rangle>\<rangle>x) = \<langle>\<langle>\<alpha>'\<rangle>\<rangle>(\<Delta> x')"
      by (simp only: 2)
    with 1 and 2 show thesis
      by (rule that)
  qed

  lemma \<Delta>_weak_action_modality_respects:
    assumes eq: "(\<langle>\<langle>\<alpha>1\<rangle>\<rangle>x1) = (\<langle>\<langle>\<alpha>2\<rangle>\<rangle>x2)"
      and ewf1: "extended_weak_formula x1" and ewf2: "extended_weak_formula x2"
      and eqvt: "\<And>p. p \<bullet> \<Delta> x1 = \<Delta> (p \<bullet> x1)"
    shows "(\<langle>\<langle>\<alpha>1\<rangle>\<rangle>(\<Delta> x1)) = (\<langle>\<langle>\<alpha>2\<rangle>\<rangle>(\<Delta> x2))"
  proof (cases "\<alpha>1 = \<tau>"; cases "\<alpha>2 = \<tau>")
    assume "\<alpha>1 = \<tau>" and "\<alpha>2 = \<tau>"
    with eq show ?thesis
      by (simp add: weak_action_modality_tau)
  next
    assume "\<alpha>1 = \<tau>" and "\<alpha>2 \<noteq> \<tau>"
    with eq have "x1 = Act \<alpha>2 (weak_tau_modality x2)"
      by (simp add: weak_action_modality_tau weak_action_modality_not_tau)
    with ewf1 show ?thesis
      by (simp add: not_extended_weak_formula_Act)
  next
    assume "\<alpha>1 \<noteq> \<tau>" and "\<alpha>2 = \<tau>"
    with eq have "x2 = Act \<alpha>1 (weak_tau_modality x1)"
      by (simp add: weak_action_modality_tau weak_action_modality_not_tau)
    with ewf2 show ?thesis
      by (simp add: not_extended_weak_formula_Act)
  next
    assume "\<alpha>1 \<noteq> \<tau>" and "\<alpha>2 \<noteq> \<tau>"
    with eq have "Act \<alpha>1 x1 = Act \<alpha>2 x2"
      by (simp add: weak_action_modality_not_tau)
    then obtain q where q1: "(supp x1 - bn \<alpha>1) \<sharp>* q" and q2: "q \<bullet> x1 = x2"
      and q3: "(supp \<alpha>1 - bn \<alpha>1) \<sharp>* q" and q4: "q \<bullet> \<alpha>1 = \<alpha>2"
      unfolding Act_eq_iff_perm by blast
    from eqvt have "eqvt_at \<Delta> x1"
      by (simp add: eqvt_at_def)
    then have "supp (\<Delta> x1) \<subseteq> supp x1"
      using finite_supp by (rule supp_eqvt_at)
    with q1 and q3 have "supp (Act \<alpha>1 (\<Delta> x1)) \<sharp>* q"
      by (auto simp add: fresh_star_def)
    then have "q \<bullet> Act \<alpha>1 (\<Delta> x1) = Act \<alpha>1 (\<Delta> x1)"
      by (rule supp_perm_eq)
    moreover from q2 and q4 have "q \<bullet> Act \<alpha>1 (\<Delta> x1) = Act \<alpha>2 (\<Delta> x2)"
      by (simp add: eqvt)
    ultimately have "Act \<alpha>1 (\<Delta> x1) = Act \<alpha>2 (\<Delta> x2)"
      by simp
    then show ?thesis
      by (rule weak_action_modality_eq)
  qed

  lemma \<Delta>_\<Delta>\<^sub>p\<^sub>r\<^sub>e_eqvt_aux:
    "\<forall>p. p \<bullet> \<Delta> x = \<Delta> (p \<bullet> x)"
    "\<forall>p. p \<bullet> \<Delta>\<^sub>p\<^sub>r\<^sub>e y = \<Delta>\<^sub>p\<^sub>r\<^sub>e (p \<bullet> y)"
  proof (induct x and y rule: \<Delta>_\<Delta>\<^sub>p\<^sub>r\<^sub>e.induct)
    case (1 xset)
    show ?case
    proof
      fix p
      have eq: "\<And>x q. x \<in> set_bset xset \<Longrightarrow> q \<bullet> \<Delta> x = \<Delta> (q \<bullet> x)"
        using "1.hyps"(3) by blast
      have "supp (map_bset \<Delta> xset) \<subseteq> supp xset"
        using "1.hyps"(1) eq by (rule supp_map_bset_subset)
      from this and "1.hyps"(1) have fin: "finite (supp (map_bset \<Delta> xset))"
        by (rule finite_subset)
      have pfin: "finite (supp (p \<bullet> xset))"
        using "1.hyps"(1) by (simp only: supp_eqvt[symmetric] permute_finite)
      have pewf: "extended_weak_formula x" if "x \<in> set_bset (p \<bullet> xset)" for x
      proof -
        from that have "-p \<bullet> x \<in> set_bset xset"
          by (simp add: mem_set_bset_permute_iff)
        then have "extended_weak_formula (-p \<bullet> x)"
          by (rule "1.hyps"(2))
        then show ?thesis
          by simp
      qed
      have meq: "p \<bullet> map_bset \<Delta> xset = map_bset \<Delta> (p \<bullet> xset)"
        by (rule permute_map_bset_pointwise) (rule eq)
      have "p \<bullet> \<Delta> (Conj xset) = p \<bullet> Conj (map_bset \<Delta> xset)"
        by (simp only: \<Delta>_Conj[OF "1.hyps"(1,2)])
      also have "\<dots> = Conj (map_bset \<Delta> (p \<bullet> xset))"
        by (simp only: Conj_eqvt[OF fin] meq)
      also have "\<dots> = \<Delta> (Conj (p \<bullet> xset))"
        by (simp only: \<Delta>_Conj[OF pfin pewf])
      also have "\<dots> = \<Delta> (p \<bullet> Conj xset)"
        by (simp only: Conj_eqvt[OF "1.hyps"(1)])
      finally show "p \<bullet> \<Delta> (Conj xset) = \<Delta> (p \<bullet> Conj xset)" .
    qed
  next
    case (2 x)
    show ?case
    proof
      fix p
      have 1: "extended_weak_formula (p \<bullet> x)"
        using "2.hyps"(1) by simp
      have 2: "Not (p \<bullet> x) \<noteq> \<langle>\<langle>\<alpha>\<rangle>\<rangle>y" if "extended_weak_formula y" for \<alpha> y
      proof
        assume "Not (p \<bullet> x) = \<langle>\<langle>\<alpha>\<rangle>\<rangle>y"
        then have "-p \<bullet> Not (p \<bullet> x) = -p \<bullet> (\<langle>\<langle>\<alpha>\<rangle>\<rangle>y)"
          by (rule arg_cong)
        then have "Not x = \<langle>\<langle>-p \<bullet> \<alpha>\<rangle>\<rangle>(-p \<bullet> y)"
          by simp
        moreover from that have "extended_weak_formula (-p \<bullet> y)"
          by simp
        ultimately show False
          using "2.hyps"(2) by blast
      qed
      have 3: "Not (p \<bullet> x) \<noteq> \<langle>\<langle>\<tau>\<rangle>\<rangle>y" if "preformula y" for y
      proof
        assume "Not (p \<bullet> x) = \<langle>\<langle>\<tau>\<rangle>\<rangle>y"
        then have "-p \<bullet> Not (p \<bullet> x) = -p \<bullet> (\<langle>\<langle>\<tau>\<rangle>\<rangle>y)"
          by (rule arg_cong)
        then have "Not x = \<langle>\<langle>\<tau>\<rangle>\<rangle>(-p \<bullet> y)"
          by (simp add: tau_eqvt)
        moreover from that have "preformula (-p \<bullet> y)"
          by simp
        ultimately show False
          using "2.hyps"(3) by blast
      qed
      show "p \<bullet> \<Delta> (Not x) = \<Delta> (p \<bullet> Not x)"
        using "2.hyps"(4) by (simp add: \<Delta>_Not[OF "2.hyps"(1-3)] \<Delta>_Not[OF 1 2 3])
    qed
  next
    case (3 x \<alpha>)
    show ?case
    proof
      fix p
      have eqvt: "q \<bullet> \<Delta> (p \<bullet> x) = \<Delta> (q \<bullet> p \<bullet> x)" for q
      proof -
        have "q \<bullet> \<Delta> (p \<bullet> x) = q \<bullet> p \<bullet> \<Delta> x"
          using "3.hyps"(3) by simp
        also have "\<dots> = (q + p) \<bullet> \<Delta> x"
          by (simp only: permute_plus)
        also have "\<dots> = \<Delta> ((q + p) \<bullet> x)"
          using "3.hyps"(3) by blast
        also have "\<dots> = \<Delta> (q \<bullet> p \<bullet> x)"
          by (simp only: permute_plus)
        finally show ?thesis .
      qed
      from "3.hyps"(1) have ewf: "extended_weak_formula (p \<bullet> x)"
        by simp
      then obtain \<beta> z where z1: "extended_weak_formula z" and z2: "(\<langle>\<langle>\<beta>\<rangle>\<rangle>z) = (\<langle>\<langle>p \<bullet> \<alpha>\<rangle>\<rangle>(p \<bullet> x))"
        and z3: "\<Delta> (\<langle>\<langle>p \<bullet> \<alpha>\<rangle>\<rangle>(p \<bullet> x)) = \<langle>\<langle>\<beta>\<rangle>\<rangle>(\<Delta> z)"
        by (rule \<Delta>_weak_action_modality_exists)
      have "p \<bullet> \<Delta> (\<langle>\<langle>\<alpha>\<rangle>\<rangle>x) = \<langle>\<langle>p \<bullet> \<alpha>\<rangle>\<rangle>(\<Delta> (p \<bullet> x))"
        using "3.hyps"(3) by (simp add: \<Delta>_Act[OF "3.hyps"(1,2)])
      also have "\<dots> = \<langle>\<langle>\<beta>\<rangle>\<rangle>(\<Delta> z)"
        using z2[symmetric] ewf z1 eqvt by (rule \<Delta>_weak_action_modality_respects)
      also have "\<dots> = \<Delta> (p \<bullet> \<langle>\<langle>\<alpha>\<rangle>\<rangle>x)"
        using z3 by simp
      finally show "p \<bullet> \<Delta> (\<langle>\<langle>\<alpha>\<rangle>\<rangle>x) = \<Delta> (p \<bullet> \<langle>\<langle>\<alpha>\<rangle>\<rangle>x)" .
    qed
  next
    case (4 x)
    then show ?case
      by (simp add: \<Delta>_Tau \<delta>_eqvt tau_eqvt)
  next
    case (5 x)
    then show ?case
      by (simp add: \<Delta>_other)
  next
    case (6 x y)
    then show ?case
      by (auto simp add: \<Delta>\<^sub>p\<^sub>r\<^sub>e_Conj binsert_eqvt bsingleton_eqvt \<epsilon>_eqvt)
  next
    case (7 \<phi>)
    then show ?case
      by (simp add: \<Delta>\<^sub>p\<^sub>r\<^sub>e_Pred bempty_eqvt binsert_eqvt bsingleton_eqvt)
  next
    case (8 xset)
    show ?case
    proof
      fix p
      have eq: "\<And>x q. x \<in> set_bset xset \<Longrightarrow> q \<bullet> \<Delta>\<^sub>p\<^sub>r\<^sub>e x = \<Delta>\<^sub>p\<^sub>r\<^sub>e (q \<bullet> x)"
        using "8.hyps"(3) by blast
      have "supp (map_bset \<Delta>\<^sub>p\<^sub>r\<^sub>e xset) \<subseteq> supp xset"
        using "8.hyps"(1) eq by (rule supp_map_bset_subset)
      from this and "8.hyps"(1) have fin: "finite (supp (map_bset \<Delta>\<^sub>p\<^sub>r\<^sub>e xset))"
        by (rule finite_subset)
      have pfin: "finite (supp (p \<bullet> xset))"
        using "8.hyps"(1) by (simp only: supp_eqvt[symmetric] permute_finite)
      have ppf: "preformula x" if "x \<in> set_bset (p \<bullet> xset)" for x
      proof -
        from that have "-p \<bullet> x \<in> set_bset xset"
          by (simp add: mem_set_bset_permute_iff)
        then have "preformula (-p \<bullet> x)"
          by (rule "8.hyps"(2))
        then show ?thesis
          by simp
      qed
      have meq: "p \<bullet> map_bset \<Delta>\<^sub>p\<^sub>r\<^sub>e xset = map_bset \<Delta>\<^sub>p\<^sub>r\<^sub>e (p \<bullet> xset)"
        by (rule permute_map_bset_pointwise) (rule eq)
      have "p \<bullet> \<Delta>\<^sub>p\<^sub>r\<^sub>e (Disj xset) = p \<bullet> Disj (map_bset \<Delta>\<^sub>p\<^sub>r\<^sub>e xset)"
        by (simp only: \<Delta>\<^sub>p\<^sub>r\<^sub>e_Disj[OF "8.hyps"(1,2)])
      also have "\<dots> = Disj (map_bset \<Delta>\<^sub>p\<^sub>r\<^sub>e (p \<bullet> xset))"
        by (simp only: Disj_eqvt[OF fin] meq)
      also have "\<dots> = \<Delta>\<^sub>p\<^sub>r\<^sub>e (Disj (p \<bullet> xset))"
        by (simp only: \<Delta>\<^sub>p\<^sub>r\<^sub>e_Disj[OF pfin ppf])
      also have "\<dots> = \<Delta>\<^sub>p\<^sub>r\<^sub>e (p \<bullet> Disj xset)"
        by (simp only: Disj_eqvt[OF "8.hyps"(1)])
      finally show "p \<bullet> \<Delta>\<^sub>p\<^sub>r\<^sub>e (Disj xset) = \<Delta>\<^sub>p\<^sub>r\<^sub>e (p \<bullet> Disj xset)" .
    qed
  next
    case (9 x)
    then show ?case
      by (simp add: \<Delta>\<^sub>p\<^sub>r\<^sub>e_other)
  qed

  lemma \<Delta>_eqvt [eqvt]: "p \<bullet> \<Delta> x = \<Delta> (p \<bullet> x)"
    using \<Delta>_\<Delta>\<^sub>p\<^sub>r\<^sub>e_eqvt_aux(1) by blast

  lemma \<Delta>\<^sub>p\<^sub>r\<^sub>e_eqvt [eqvt]: "p \<bullet> \<Delta>\<^sub>p\<^sub>r\<^sub>e x = \<Delta>\<^sub>p\<^sub>r\<^sub>e (p \<bullet> x)"
    using \<Delta>_\<Delta>\<^sub>p\<^sub>r\<^sub>e_eqvt_aux(2) by blast

  lemma finite_supp_map_bset_\<Delta> [simp]:
    assumes "finite (supp xset)"
    shows "finite (supp (map_bset \<Delta> xset))"
  proof -
    have "supp (map_bset \<Delta> xset) \<subseteq> supp xset"
      using assms by (rule supp_map_bset_subset) (simp add: \<Delta>_eqvt)
    from this and assms show ?thesis
      by (rule finite_subset)
  qed

  lemma finite_supp_map_bset_\<Delta>\<^sub>p\<^sub>r\<^sub>e [simp]:
    assumes "finite (supp xset)"
    shows "finite (supp (map_bset \<Delta>\<^sub>p\<^sub>r\<^sub>e xset))"
  proof -
    have "supp (map_bset \<Delta>\<^sub>p\<^sub>r\<^sub>e xset) \<subseteq> supp xset"
      using assms by (rule supp_map_bset_subset) (simp add: \<Delta>\<^sub>p\<^sub>r\<^sub>e_eqvt)
    from this and assms show ?thesis
      by (rule finite_subset)
  qed


subsection \<open>Disjunction elimination\<close>

  text \<open>Every extended weak formula is logically equivalent to an (ordinary) weak formula, namely
  its translation under~@{term \<Delta>} (Theorem~7.25 of the paper).\<close>

  lemma \<Delta>_\<Delta>\<^sub>p\<^sub>r\<^sub>e_correct:
    "extended_weak_formula x \<longrightarrow> weak_formula (\<Delta> x) \<and> x =\<cdot> \<Delta> x"
    "preformula y \<longrightarrow> normal_preformula (\<Delta>\<^sub>p\<^sub>r\<^sub>e y) \<and> y =\<cdot> \<Delta>\<^sub>p\<^sub>r\<^sub>e y"
  proof (induct x and y rule: \<Delta>_\<Delta>\<^sub>p\<^sub>r\<^sub>e.induct)
    case (1 xset)
    show ?case
    proof
      have \<Delta>: "\<Delta> (Conj xset) = Conj (map_bset \<Delta> xset)"
        by (rule \<Delta>_Conj[OF "1.hyps"(1,2)])
      have fin: "finite (supp (map_bset \<Delta> xset))"
        using "1.hyps"(1) by simp
      have "weak_formula (Conj (map_bset \<Delta> xset))"
      proof (rule wf_Conj)
        show "finite (supp (map_bset \<Delta> xset))" by (fact fin)
      next
        fix x
        assume "x \<in> set_bset (map_bset \<Delta> xset)"
        then obtain x' where "x' \<in> set_bset xset" and "x = \<Delta> x'"
          by (auto simp add: map_bset.rep_eq)
        with "1.hyps"(2,3) show "weak_formula x"
          by blast
      qed
      moreover have "Conj xset =\<cdot> Conj (map_bset \<Delta> xset)"
        using "1.hyps"(1) fin by (rule Conj_map_bset_cong) (use "1.hyps"(2,3) in blast)
      ultimately show "weak_formula (\<Delta> (Conj xset)) \<and> Conj xset =\<cdot> \<Delta> (Conj xset)"
        by (simp add: \<Delta>)
    qed
  next
    case (2 x)
    have "\<Delta> (Not x) = Not (\<Delta> x)"
      by (rule \<Delta>_Not[OF "2.hyps"(1-3)])
    with "2.hyps"(1,4) show ?case
      by (simp add: wf_Not Not_cong)
  next
    case (3 x \<alpha>)
    have "\<Delta> (\<langle>\<langle>\<alpha>\<rangle>\<rangle>x) = \<langle>\<langle>\<alpha>\<rangle>\<rangle>(\<Delta> x)"
      by (rule \<Delta>_Act[OF "3.hyps"(1,2)])
    with "3.hyps"(1,3) show ?case
      by (simp add: wf_Act weak_action_modality_cong)
  next
    case (4 x)
    have \<Delta>: "\<Delta> (\<langle>\<langle>\<tau>\<rangle>\<rangle>x) = \<delta> (\<Delta>\<^sub>p\<^sub>r\<^sub>e x)"
      by (rule \<Delta>_Tau[OF "4.hyps"(1,2)])
    from "4.hyps"(1,3) have n: "normal_preformula (\<Delta>\<^sub>p\<^sub>r\<^sub>e x)" and e: "x =\<cdot> \<Delta>\<^sub>p\<^sub>r\<^sub>e x"
      by simp_all
    from n have "weak_formula (\<delta> (\<Delta>\<^sub>p\<^sub>r\<^sub>e x))"
      by (rule \<delta>_of_normal_preformula_is_weak_formula)
    moreover have "(\<langle>\<langle>\<tau>\<rangle>\<rangle>x) =\<cdot> \<delta> (\<Delta>\<^sub>p\<^sub>r\<^sub>e x)"
      using weak_action_modality_cong[OF e, of \<tau>] \<delta>_equiv_weak_tau_modality[of "\<Delta>\<^sub>p\<^sub>r\<^sub>e x"]
      by (metis logically_equivalent_sym logically_equivalent_trans)
    ultimately show ?case
      by (simp add: \<Delta>)
  next
    case (5 x)
    then show ?case
      by simp
  next
    case (6 x y)
    let ?C = "Conj (binsert x (bsingleton y))"
    have xy: "normal_preformula (\<epsilon> (\<Delta> x) (\<Delta>\<^sub>p\<^sub>r\<^sub>e y)) \<and> ?C =\<cdot> \<epsilon> (\<Delta> x) (\<Delta>\<^sub>p\<^sub>r\<^sub>e y)"
      if x: "weak_formula (\<Delta> x)" "x =\<cdot> \<Delta> x" and y: "normal_preformula (\<Delta>\<^sub>p\<^sub>r\<^sub>e y)" "y =\<cdot> \<Delta>\<^sub>p\<^sub>r\<^sub>e y"
    proof
      from x(1) y(1) show "normal_preformula (\<epsilon> (\<Delta> x) (\<Delta>\<^sub>p\<^sub>r\<^sub>e y))"
        by (rule \<epsilon>_of_weak_formula_normal_preformula_is_normal_preformula)
    next
      show "?C =\<cdot> \<epsilon> (\<Delta> x) (\<Delta>\<^sub>p\<^sub>r\<^sub>e y)"
        using \<epsilon>_equiv_Conj[of "\<Delta> x" "\<Delta>\<^sub>p\<^sub>r\<^sub>e y"] x(2) y(2) by (auto simp add: logically_equivalent_def)
    qed
    show ?case
    proof
      show "normal_preformula (\<Delta>\<^sub>p\<^sub>r\<^sub>e ?C) \<and> ?C =\<cdot> \<Delta>\<^sub>p\<^sub>r\<^sub>e ?C"
      proof (cases "extended_weak_formula y \<and> preformula x")
        case True
        with "6.hyps" have x: "weak_formula (\<Delta> x)" "x =\<cdot> \<Delta> x"
          and y: "normal_preformula (\<Delta>\<^sub>p\<^sub>r\<^sub>e y)" "y =\<cdot> \<Delta>\<^sub>p\<^sub>r\<^sub>e y"
          and y': "weak_formula (\<Delta> y)" "y =\<cdot> \<Delta> y"
          and x': "normal_preformula (\<Delta>\<^sub>p\<^sub>r\<^sub>e x)" "x =\<cdot> \<Delta>\<^sub>p\<^sub>r\<^sub>e x"
          by simp_all
        from x y have a: "normal_preformula (\<epsilon> (\<Delta> x) (\<Delta>\<^sub>p\<^sub>r\<^sub>e y))" and a': "?C =\<cdot> \<epsilon> (\<Delta> x) (\<Delta>\<^sub>p\<^sub>r\<^sub>e y)"
          by (simp_all add: xy)
        have b: "normal_preformula (\<epsilon> (\<Delta> y) (\<Delta>\<^sub>p\<^sub>r\<^sub>e x))"
          using y'(1) x'(1) by (rule \<epsilon>_of_weak_formula_normal_preformula_is_normal_preformula)
        have b': "?C =\<cdot> \<epsilon> (\<Delta> y) (\<Delta>\<^sub>p\<^sub>r\<^sub>e x)"
          using \<epsilon>_equiv_Conj[of "\<Delta> y" "\<Delta>\<^sub>p\<^sub>r\<^sub>e x"] x'(2) y'(2) by (auto simp add: logically_equivalent_def)
        have "normal_preformula (Disj (binsert (\<epsilon> (\<Delta> x) (\<Delta>\<^sub>p\<^sub>r\<^sub>e y)) (bsingleton (\<epsilon> (\<Delta> y) (\<Delta>\<^sub>p\<^sub>r\<^sub>e x)))))"
          using a b by (auto intro!: npf_Disj simp add: binsert.rep_eq)
        moreover have "?C =\<cdot> Disj (binsert (\<epsilon> (\<Delta> x) (\<Delta>\<^sub>p\<^sub>r\<^sub>e y)) (bsingleton (\<epsilon> (\<Delta> y) (\<Delta>\<^sub>p\<^sub>r\<^sub>e x))))"
          using a' b' by (auto simp add: logically_equivalent_def)
        moreover have "\<Delta>\<^sub>p\<^sub>r\<^sub>e ?C = Disj (binsert (\<epsilon> (\<Delta> x) (\<Delta>\<^sub>p\<^sub>r\<^sub>e y)) (bsingleton (\<epsilon> (\<Delta> y) (\<Delta>\<^sub>p\<^sub>r\<^sub>e x))))"
          by (simp only: \<Delta>\<^sub>p\<^sub>r\<^sub>e_Conj[OF "6.hyps"(1,2)] if_P[OF True])
        ultimately show ?thesis
          by simp
      next
        case False
        with "6.hyps" have x: "weak_formula (\<Delta> x)" "x =\<cdot> \<Delta> x"
          and y: "normal_preformula (\<Delta>\<^sub>p\<^sub>r\<^sub>e y)" "y =\<cdot> \<Delta>\<^sub>p\<^sub>r\<^sub>e y"
          by simp_all
        moreover have "\<Delta>\<^sub>p\<^sub>r\<^sub>e ?C = \<epsilon> (\<Delta> x) (\<Delta>\<^sub>p\<^sub>r\<^sub>e y)"
          by (simp only: \<Delta>\<^sub>p\<^sub>r\<^sub>e_Conj[OF "6.hyps"(1,2)] if_not_P[OF False])
        ultimately show ?thesis
          by (simp add: xy)
      qed
    qed
  next
    case (7 \<phi>)
    have "weak_formula (Conj bempty)"
      by (rule wf_Conj) (simp_all add: bempty.rep_eq)
    then have "normal_preformula (Conj (binsert (Pred \<phi>) (bsingleton (Conj bempty))))"
      by (rule npf_Conj)
    moreover have "(Pred \<phi> :: ('idx,'pred,'act) formula) =\<cdot> Conj (binsert (Pred \<phi>) (bsingleton (Conj bempty)))"
      by (simp add: logically_equivalent_def bempty.rep_eq)
    ultimately show ?case
      by (simp add: \<Delta>\<^sub>p\<^sub>r\<^sub>e_Pred)
  next
    case (8 xset)
    show ?case
    proof
      have \<Delta>: "\<Delta>\<^sub>p\<^sub>r\<^sub>e (Disj xset) = Disj (map_bset \<Delta>\<^sub>p\<^sub>r\<^sub>e xset)"
        by (rule \<Delta>\<^sub>p\<^sub>r\<^sub>e_Disj[OF "8.hyps"(1,2)])
      have fin: "finite (supp (map_bset \<Delta>\<^sub>p\<^sub>r\<^sub>e xset))"
        using "8.hyps"(1) by simp
      have "normal_preformula (Disj (map_bset \<Delta>\<^sub>p\<^sub>r\<^sub>e xset))"
      proof (rule npf_Disj)
        show "finite (supp (map_bset \<Delta>\<^sub>p\<^sub>r\<^sub>e xset))" by (fact fin)
      next
        fix x
        assume "x \<in> set_bset (map_bset \<Delta>\<^sub>p\<^sub>r\<^sub>e xset)"
        then obtain x' where "x' \<in> set_bset xset" and "x = \<Delta>\<^sub>p\<^sub>r\<^sub>e x'"
          by (auto simp add: map_bset.rep_eq)
        with "8.hyps"(2,3) show "normal_preformula x"
          by blast
      qed
      moreover have "Disj xset =\<cdot> Disj (map_bset \<Delta>\<^sub>p\<^sub>r\<^sub>e xset)"
        using "8.hyps"(1) fin by (rule Disj_map_bset_cong) (use "8.hyps"(2,3) in blast)
      ultimately show "normal_preformula (\<Delta>\<^sub>p\<^sub>r\<^sub>e (Disj xset)) \<and> Disj xset =\<cdot> \<Delta>\<^sub>p\<^sub>r\<^sub>e (Disj xset)"
        by (simp add: \<Delta>)
    qed
  next
    case (9 x)
    then show ?case
      by simp
  qed

  lemma \<Delta>_of_extended_weak_formula_is_weak_formula:
    assumes "extended_weak_formula x"
    shows "weak_formula (\<Delta> x)"
    using assms \<Delta>_\<Delta>\<^sub>p\<^sub>r\<^sub>e_correct by blast

  lemma \<Delta>\<^sub>p\<^sub>r\<^sub>e_of_preformula_is_normal_preformula:
    assumes "preformula x"
    shows "normal_preformula (\<Delta>\<^sub>p\<^sub>r\<^sub>e x)"
    using assms \<Delta>_\<Delta>\<^sub>p\<^sub>r\<^sub>e_correct by blast

  lemma \<Delta>_equivalent:
    assumes "extended_weak_formula x"
    shows "x =\<cdot> \<Delta> x"
    using assms \<Delta>_\<Delta>\<^sub>p\<^sub>r\<^sub>e_correct by blast

  lemma \<Delta>\<^sub>p\<^sub>r\<^sub>e_equivalent:
    assumes "preformula x"
    shows "x =\<cdot> \<Delta>\<^sub>p\<^sub>r\<^sub>e x"
    using assms \<Delta>_\<Delta>\<^sub>p\<^sub>r\<^sub>e_correct by blast

  text \<open>Every extended weak formula is logically equivalent to an (ordinary) weak formula.\<close>

  theorem extended_weak_formula_equivalent_weak_formula:
    assumes "extended_weak_formula x"
    obtains y where "weak_formula y" and "x =\<cdot> y"
    using assms \<Delta>_of_extended_weak_formula_is_weak_formula \<Delta>_equivalent by blast

end

end
