theory Ground_Ordered_Resolution_Extra
  imports
    Typed_Ordered_Resolution_Instances.Ground_Term_Ground_Ordered_Resolution
    First_Order_Terms.Subterm_and_Context
    Min_Max_Least_Greatest.Min_Max_Least_Greatest_FSet
begin

abbreviation (input) GHole (\<open>\<box>\<^sub>G\<close>) where
  "GHole \<equiv> \<box>"

abbreviation apply_ground_context (\<open>_\<langle>_\<rangle>\<^sub>G\<close> [1000, 0] 1000) where
  "c\<langle>t\<rangle>\<^sub>G \<equiv> GFun\<langle>c;t\<rangle>"


section \<open>Ground ordered resolution on ground terms\<close>

text \<open>The simulation reasons about the orders on terms, literals and clauses with the theory of
  linear orders of HOL and its library.\<close>

sublocale gterm_ground_ordered_resolution_calculus \<subseteq> term.order: linorder term.order.less_eq less\<^sub>t
  by (rule term.order.class_linorder)

sublocale gterm_ground_ordered_resolution_calculus \<subseteq>
  literal.order: linorder literal.order.less_eq literal.order.multiset_extension
  by (rule literal.order.class_linorder)

sublocale gterm_ground_ordered_resolution_calculus \<subseteq>
  clause.order: linorder clause.order.less_eq clause.order.multiset_extension
  by (rule clause.order.class_linorder)

context gterm_ground_ordered_resolution_calculus
begin

lemma less_lit_simps[simp]:
  "Pos A\<^sub>1 \<prec>\<^sub>l Pos A\<^sub>2 \<longleftrightarrow> A\<^sub>1 \<prec>\<^sub>t A\<^sub>2"
  "Pos A\<^sub>1 \<prec>\<^sub>l Neg A\<^sub>2 \<longleftrightarrow> A\<^sub>1 \<preceq>\<^sub>t A\<^sub>2"
  "Neg A\<^sub>1 \<prec>\<^sub>l Neg A\<^sub>2 \<longleftrightarrow> A\<^sub>1 \<prec>\<^sub>t A\<^sub>2"
  "Neg A\<^sub>1 \<prec>\<^sub>l Pos A\<^sub>2 \<longleftrightarrow> A\<^sub>1 \<prec>\<^sub>t A\<^sub>2"
  by (auto simp add: less\<^sub>l_def)

lemma is_strictly_maximal_iff_is_greatest_in_mset:
  "is_strictly_maximal L C \<longleftrightarrow> literal.order.is_greatest_in_mset C L"
  using is_strictly_maximal_in_mset_wrt_iff_is_greatest_in_mset_wrt[OF literal.order.transp_on_less
      literal.order.asymp_on_less literal.order.totalp_on_less]
  by simp

lemma less_cls_if_maximal_less_that_maximal:
  assumes "is_maximal L\<^sub>1 C\<^sub>1" and "is_maximal L\<^sub>2 C\<^sub>2" and "L\<^sub>1 \<prec>\<^sub>l L\<^sub>2"
  shows "C\<^sub>1 \<prec>\<^sub>c C\<^sub>2"
  unfolding less\<^sub>c_def
  using literal.order.multp_if_maximal_less_that_maximal[OF assms] .

lemma lesseq_cls_if_subset_mset:
  assumes "C \<subseteq># D"
  shows "C \<preceq>\<^sub>c D"
proof (cases "C = D")
  case False

  with assms have "C \<subset># D"
    by (simp add: subset_mset.le_neq_trans)

  hence "C \<prec>\<^sub>c D"
    unfolding less\<^sub>c_def
    by (rule subset_implies_multp)

  thus ?thesis
    by simp
qed simp

lemma multp_if_all_left_smaller: "M2 \<noteq> {#} \<Longrightarrow> \<forall>k\<in>#M1. \<exists>j\<in>#M2. R k j \<Longrightarrow> multp R M1 M2"
  using one_step_implies_multp
  by (metis add_0)


subsection \<open>Rules\<close>

lemma unique_ground_resolution: "\<exists>\<^sub>\<le>\<^sub>1C. resolution D E C"
proof (rule Uniq_I)
  fix C C'
  assume "resolution D E C" and "resolution D E C'"

  from \<open>resolution D E C\<close> obtain t E' D' where
    "is_strictly_maximal (Pos t) D" and
    E_def: "E = add_mset (Neg t) E'" and
    D_def: "D = add_mset (Pos t) D'" and
    "C = E' + D'"
    by (cases rule: resolution.cases) blast

  from \<open>resolution D E C'\<close> obtain t' E'' D'' where
    "is_strictly_maximal (Pos t') D" and
    "E = add_mset (Neg t') E''" and
    "D = add_mset (Pos t') D''" and
    "C' = E'' + D''"
    by (cases rule: resolution.cases) blast

  have "Pos t = Pos t'"
    using Uniq_D[OF literal.order.Uniq_is_strictly_maximal_in_mset]
      \<open>is_strictly_maximal (Pos t) D\<close> \<open>is_strictly_maximal (Pos t') D\<close> .

  then show "C = C'"
    using \<open>C = E' + D'\<close> \<open>C' = E'' + D''\<close> \<open>E = add_mset (Neg t') E''\<close>
      \<open>D = add_mset (Pos t') D''\<close>
    unfolding E_def D_def
    by simp
qed

lemma unique_ground_factoring: "\<exists>\<^sub>\<le>\<^sub>1C. factoring P C"
proof (rule Uniq_I)
  fix C C'
  assume "factoring P C" and "factoring P C'"

  from \<open>factoring P C\<close> obtain t P' where
    "is_maximal (Pos t) P" and
    P_def: "P = add_mset (Pos t) (add_mset (Pos t) P')" and
    "C = add_mset (Pos t) P'"
    by (cases rule: factoring.cases) blast

  from \<open>factoring P C'\<close> obtain t' P'' where
    "is_maximal (Pos t') P" and
    "P = add_mset (Pos t') (add_mset (Pos t') P'')" and
    "C' = add_mset (Pos t') P''"
    by (cases rule: factoring.cases) blast

  have "Pos t = Pos t'"
    using Uniq_D[OF literal.order.Uniq_is_maximal_in_mset]
      \<open>is_maximal (Pos t) P\<close> \<open>is_maximal (Pos t') P\<close> .

  then show "C = C'"
    using \<open>C = add_mset (Pos t) P'\<close> \<open>C' = add_mset (Pos t') P''\<close>
      \<open>P = add_mset (Pos t') (add_mset (Pos t') P'')\<close>
    unfolding P_def
    by simp
qed

lemma termination_ground_factoring:
  shows "wfP factoring\<inverse>\<inverse>"
proof (rule wfp_if_convertible_to_wfp)
  show "\<And>x y. factoring\<inverse>\<inverse> x y \<Longrightarrow> x \<prec>\<^sub>c y"
    using ground_factoring_smaller_conclusion by simp
next
  show "wfP (\<prec>\<^sub>c)"
    by (rule clause.order.wfp)
qed

lemma atms_of_concl_subset_if_ground_resolution:
  assumes "resolution D E C"
  shows "atms_of C \<subseteq> atms_of E \<union> atms_of D"
  using assms by (cases D E C rule: resolution.cases) (auto simp add: atms_of_def)

lemma strict_subset_mset_if_ground_factoring:
  assumes "factoring P C"
  shows "C \<subset># P"
  using assms by (cases P C rule: factoring.cases) simp

lemma set_mset_eq_set_mset_if_ground_factoring:
  assumes "factoring P C"
  shows "set_mset P = set_mset C"
  using assms by (cases P C rule: factoring.cases) simp

lemma atms_of_concl_eq_if_ground_factoring:
  assumes "factoring P C"
  shows "atms_of C = atms_of P"
  using assms by (cases P C rule: factoring.cases) simp

lemma ground_factoring_preserves_maximal_literal:
  assumes "factoring P C"
  shows "is_maximal L P = is_maximal L C"
  using assms by (cases P C rule: factoring.cases) (simp add: is_maximal_def)

lemma ground_factorings_preserves_maximal_literal:
  assumes "factoring\<^sup>*\<^sup>* P C"
  shows "is_maximal L P = is_maximal L C"
  using assms
  by (induction P rule: converse_rtranclp_induct)
    (simp_all add: ground_factoring_preserves_maximal_literal)

lemma ground_factoring_reduces_maximal_pos_lit:
  assumes "factoring P C" and "is_pos L" and
    "is_maximal L P" and "count P L = Suc (Suc n)"
  shows "is_maximal L C" and "count C L = Suc n"
  unfolding atomize_conj
  using \<open>factoring P C\<close>
proof (cases P C rule: factoring.cases)
  case (factoringI l P' t)

  have "L = l"
    using Uniq_D[OF literal.order.Uniq_is_maximal_in_mset] \<open>is_maximal L P\<close> \<open>is_maximal l P\<close> .

  then show "is_maximal L C \<and> count C L = Suc n"
    using assms(1, 3, 4) factoringI(3, 5) ground_factoring_preserves_maximal_literal
    by simp
qed

lemma ground_factorings_reduces_maximal_pos_lit:
  assumes "(factoring ^^ m) P C" and "m \<le> Suc n" and "is_pos L" and
    "is_maximal L P" and "count P L = Suc (Suc n)"
  shows "is_maximal L C" and "count C L = Suc (Suc n - m)"
  unfolding atomize_conj
  using \<open>(factoring ^^ m) P C\<close> \<open>m \<le> Suc n\<close>
proof (induction m arbitrary: C)
  case 0
  hence "P = C"
    by simp
  then show ?case
    using assms(4,5) by simp
next
  case (Suc m')
  then show ?case
    by (metis Suc_diff_le Suc_leD assms(3) diff_Suc_Suc ground_factoring_reduces_maximal_pos_lit(2)
        ground_factorings_preserves_maximal_literal relpowp_Suc_E relpowp_imp_rtranclp)
qed

lemma full_ground_factorings_reduces_maximal_pos_lit:
  assumes steps: "(factoring ^^ Suc n) P C" and L_pos: "is_pos L" and
    L_max: "is_maximal L P" and L_count: "count P L = Suc (Suc n)"
  shows "is_maximal L C" and "count C L = Suc 0"
  unfolding atomize_conj
  using steps L_max L_count
proof (induction n arbitrary: P)
  case 0
  then show ?case
    using L_pos ground_factorings_reduces_maximal_pos_lit[of "Suc 0" P C 0] by simp
next
  case (Suc n)
  from Suc.prems obtain P' where
    "factoring P P'" and "(factoring ^^ Suc n) P' C"
    by (metis relpowp_Suc_D2)

  from Suc.prems have "is_maximal L P'" and "count P' L = Suc (Suc n)"
    using ground_factoring_reduces_maximal_pos_lit[OF \<open>factoring P P'\<close> L_pos] by simp_all

  thus ?case
    using Suc.IH[OF \<open>(factoring ^^ Suc n) P' C\<close>] by metis
qed


subsection \<open>Model construction\<close>

lemma Uniq_production_eq_singleton: "\<exists>\<^sub>\<le>\<^sub>1 C. production N C = {A}"
proof (rule Uniq_I)
  fix C D
  assume "production N C = {A}"
  hence "A \<in> production N C"
    by simp
  then obtain C' where
    "C \<in> N"
    "C = add_mset (Pos A) C'"
    "is_strictly_maximal (Pos A) C"
    "\<not> interp N C \<TTurnstile> C"
    by (auto elim!: mem_productionE)

  assume "production N D = {A}"
  hence "A \<in> production N D"
    by simp
  then obtain D' where
    "D \<in> N"
    "D = add_mset (Pos A) D'"
    "is_strictly_maximal (Pos A) D"
    "\<not> interp N D \<TTurnstile> D"
    by (auto elim!: mem_productionE)

  have "\<not> (C \<prec>\<^sub>c D)"
  proof (rule notI)
    assume "C \<prec>\<^sub>c D"
    hence "production N C \<subseteq> interp N D"
      using production_subset_if_less_cls by metis
    hence "A \<in> interp N D"
      unfolding \<open>production N C = {A}\<close> by simp
    hence "interp N D \<TTurnstile> D"
      unfolding \<open>D = add_mset (Pos A) D'\<close> by simp
    with \<open>\<not> interp N D \<TTurnstile> D\<close> show False
      by metis
  qed

  moreover have "\<not> (D \<prec>\<^sub>c C)"
  proof (rule notI)
    assume "D \<prec>\<^sub>c C"
    hence "production N D \<subseteq> interp N C"
      using production_subset_if_less_cls by metis
    hence "A \<in> interp N C"
      unfolding \<open>production N D = {A}\<close> by simp
    hence "interp N C \<TTurnstile> C"
      unfolding \<open>C = add_mset (Pos A) C'\<close> by simp
    with \<open>\<not> interp N C \<TTurnstile> C\<close> show False
      by metis
  qed

  ultimately show "C = D"
    by order
qed

lemma interp_mempty[simp]: "interp N {#} = {}"
proof -
  have "\<nexists>C. C \<prec>\<^sub>c {#}"
    using lesseq_cls_if_subset_mset[OF empty_le] clause.order.leD
    by blast

  thus ?thesis
    unfolding interp_def
    by simp
qed

lemma less_imp_Interp_subseteq_interp: "C \<prec>\<^sub>c D \<Longrightarrow> interp N C \<union> production N C \<subseteq> interp N D"
  using interp_subset_if_less_cls production_subset_if_less_cls
  by blast

lemma not_interp_to_Interp_imp_le: "A \<notin> interp N C \<Longrightarrow> A \<in> interp N D \<union> production N D \<Longrightarrow> C \<preceq>\<^sub>c D"
  using less_imp_Interp_subseteq_interp clause.order.not_le
  by blast

lemma neg_lits_not_in_model_stay_out_of_model:
  assumes
    L_in: "L \<in># C" and
    L_neg: "is_neg L" and
    atm_L_not_in: "atm_of L \<notin> interp N C"
  shows "atm_of L \<notin> (\<Union>D \<in> N. production N D)"
  using assms produces_imp_in_interp by force

lemma lesser_atoms_not_in_previous_interp_are_not_in_final_interp_if_productive:
  assumes "A \<in> production (fset N) C"
  shows "\<And>A'. A' \<prec>\<^sub>t A \<Longrightarrow> A' \<notin> interp (fset N) C \<Longrightarrow> A' \<notin> (\<Union>D \<in> fset N. production (fset N) D)"
  using assms production_subset_if_less_cls less_trm_iff_less_cls_if_mem_production by fastforce

lemma lesser_atoms_in_previous_interp_are_in_final_interp:
  fixes A
  assumes
    L_max: "is_maximal L C" and
    A_less: "A \<prec>\<^sub>t atm_of L" and
    A_in: "A \<in> interp N C"
  shows "A \<in> (\<Union>D \<in> N. production N D)"
  using A_in interp_def by fastforce

lemma interp_fixed_for_smaller_literals:
  fixes A
  assumes
    L_max: "is_maximal L C" and
    A_less: "A \<prec>\<^sub>t atm_of L" and
    "C \<prec>\<^sub>c D"
  shows "A \<in> interp N C \<longleftrightarrow> A \<in> interp N D"
proof (rule iffI)
  show "A \<in> interp N C \<Longrightarrow> A \<in> interp N D"
    using assms(3) interp_subset_if_less_cls by auto
next
  assume "A \<in> interp N D"

  then obtain E where "A \<in> production N E" and "E \<in> N" and "E \<prec>\<^sub>c D"
    unfolding interp_def by auto

  hence "literal.order.is_greatest_in_mset E (Pos A)"
    unfolding is_strictly_maximal_iff_is_greatest_in_mset[symmetric]
    by (auto elim: mem_productionE)

  moreover have "Pos A \<prec>\<^sub>l L"
    by (metis A_less Neg_atm_of_iff less_lit_simps(1) less_lit_simps(2)
        literal.order.dual_order.strict_trans term.order.order_eq_iff literal.collapse(1))

  ultimately have "E \<prec>\<^sub>c C"
    using L_max
    unfolding less\<^sub>c_def
    using literal.order.multp\<^sub>H\<^sub>O_if_maximal_less_that_maximal multp\<^sub>D\<^sub>M_imp_multp
        multp\<^sub>H\<^sub>O_imp_multp\<^sub>D\<^sub>M
    by blast

  hence "production N E \<subseteq> interp N C"
    by (simp add: production_subset_if_less_cls)

  thus "A \<in> interp N C"
    using \<open>A \<in> production N E\<close> by auto
qed

lemma image_eq_imageI:
  assumes "\<And>x. x \<in> X \<Longrightarrow> f x = g x"
  shows "f ` X = g ` X"
  using assms by auto

lemma production_swap_clause_set:
  assumes
    agree: "{D \<in> N1. D \<preceq>\<^sub>c C} = {D \<in> N2. D \<preceq>\<^sub>c C}"
  shows "production N1 C = production N2 C"
  using agree
proof (induction C rule: wfp_induct_rule[OF clause.order.wfp])
  case hyps: (1 C)
  from hyps have AAA: "C \<in> N1 \<longleftrightarrow> C \<in> N2"
    by auto

  from hyps have "{D \<in> N1. D \<prec>\<^sub>c C} = {D \<in> N2. D \<prec>\<^sub>c C}"
    by blast

  have "production N1 ` {D \<in> N2. D \<prec>\<^sub>c C} = production N2 ` {D \<in> N2. D \<prec>\<^sub>c C}"
  proof (rule image_eq_imageI)
    fix x assume "x \<in> {D \<in> N2. D \<prec>\<^sub>c C}"
    hence "x \<in> N2" and "x \<prec>\<^sub>c C"
      by simp_all
    moreover have "{D \<in> N1. (\<prec>\<^sub>c)\<^sup>=\<^sup>= D x} = {D \<in> N2. (\<prec>\<^sub>c)\<^sup>=\<^sup>= D x}"
      using hyps.prems \<open>x \<prec>\<^sub>c C\<close> clause.order.order.strict_trans1 by blast
    ultimately show "production N1 x = production N2 x"
      using hyps.IH[rule_format, of x] by metis
  qed
  hence BBB: "interp N1 C = interp N2 C"
    unfolding interp_def \<open>{D \<in> N1. D \<prec>\<^sub>c C} = {D \<in> N2. D \<prec>\<^sub>c C}\<close>
    by argo

  show ?case
    unfolding production_unfold
    unfolding AAA BBB
    by simp
qed

lemma interp_swap_clause_set:
  assumes agree: "{D \<in> N1. D \<prec>\<^sub>c C} = {D \<in> N2. D \<prec>\<^sub>c C}"
  shows "interp N1 C = interp N2 C"
proof -
  have BBB: "production N1 ` {D \<in> N2. D \<prec>\<^sub>c C} = production N2 ` {D \<in> N2. D \<prec>\<^sub>c C}"
  proof (intro image_eq_imageI production_swap_clause_set)
    fix x
    assume "x \<in> {D \<in> N2. D \<prec>\<^sub>c C}"
    thus "{D \<in> N1. (\<prec>\<^sub>c)\<^sup>=\<^sup>= D x} = {D \<in> N2. (\<prec>\<^sub>c)\<^sup>=\<^sup>= D x}"
      using agree clause.order.le_less_trans by blast
  qed

  show ?thesis
    unfolding interp_def
    unfolding agree BBB
    by argo
qed

lemma Interp_swap_clause_set:
  assumes agree: "{D \<in> N1. D \<preceq>\<^sub>c C} = {D \<in> N2. D \<preceq>\<^sub>c C}"
  shows "interp N1 C \<union> production N1 C = interp N2 C \<union> production N2 C"
  using production_swap_clause_set[OF agree]
  using interp_swap_clause_set
  using agree
  by blast

lemma production_insert_greater_clause:
  assumes "C \<prec>\<^sub>c D"
  shows "production (insert D N) C = production N C"
proof (rule production_swap_clause_set)
  show "{Da \<in> insert D N. (\<prec>\<^sub>c)\<^sup>=\<^sup>= Da C} = {D \<in> N. (\<prec>\<^sub>c)\<^sup>=\<^sup>= D C}"
    using \<open>C \<prec>\<^sub>c D\<close> by auto
qed

lemma interp_insert_greater_clause_strong:
  assumes "C \<preceq>\<^sub>c D"
  shows "interp (insert D N) C = interp N C"
proof (rule interp_swap_clause_set)
  show "{x \<in> insert D N. x \<prec>\<^sub>c C} = {x \<in> N. x \<prec>\<^sub>c C}"
    using \<open>C \<preceq>\<^sub>c D\<close> by auto
qed

lemma interp_insert_greater_clause:
  assumes "C \<prec>\<^sub>c D"
  shows "interp (insert D N) C = interp N C"
proof (rule interp_swap_clause_set)
  show "{x \<in> insert D N. x \<prec>\<^sub>c C} = {x \<in> N. x \<prec>\<^sub>c C}"
    using \<open>C \<prec>\<^sub>c D\<close> by auto
qed

lemma Interp_insert_greater_clause:
  assumes "C \<prec>\<^sub>c D"
  shows "interp (insert D N) C \<union> production (insert D N) C = interp N C \<union> production N C"
proof (rule Interp_swap_clause_set)
  show "{Da \<in> insert D N. (\<prec>\<^sub>c)\<^sup>=\<^sup>= Da C} = {D \<in> N. (\<prec>\<^sub>c)\<^sup>=\<^sup>= D C}"
    using \<open>C \<prec>\<^sub>c D\<close> by auto
qed

lemma production_add_irrelevant_clause_to_set0:
  assumes
    fin: "finite N" and
    D_irrelevant: "E \<in> N" "E \<subset># D" "set_mset D = set_mset E" and
    no_select: "select E = {#}"
  shows "production (insert D N) D = {}"
proof -
  from D_irrelevant have "E \<prec>\<^sub>c D"
    unfolding less\<^sub>c_def
    using subset_implies_multp by metis
  hence prod_E_subset: "production (insert D N) E \<subseteq> interp (insert D N) D"
    using production_subset_if_less_cls by metis

  show ?thesis
  proof (cases "production (insert D N) E = {}")
    case True
    hence "(\<nexists>A. is_strictly_maximal (Pos A) E) \<or> interp (insert D N) E \<TTurnstile> E"
      unfolding production_unfold
      using no_select
      by (smt (verit, del_insts) Collect_empty_eq \<open>E \<in> N\<close> diff_single_eq_union insertI2
          is_strictly_maximal_iff_is_greatest_in_mset literal.order.is_greatest_in_mset_iff)
    hence "(\<nexists>A. is_strictly_maximal (Pos A) D) \<or> interp (insert D N) D \<TTurnstile> D"
    proof (elim disjE)
      assume "\<nexists>A. is_strictly_maximal (Pos A) E"
      hence "\<nexists>A. is_strictly_maximal (Pos A) D"
      proof (rule contrapos_nn)
        show "\<exists>A. is_strictly_maximal (Pos A) D \<Longrightarrow> \<exists>A. is_strictly_maximal (Pos A) E"
          using \<open>E \<subset># D\<close> \<open>set_mset D = set_mset E\<close>
          unfolding is_strictly_maximal_iff_is_greatest_in_mset
              literal.order.is_greatest_in_mset_iff
          by (metis (no_types, opaque_lifting) add_mset_remove_trivial_eq
              insert_union_subset_iff)
      qed
      thus ?thesis ..
    next
      assume "interp (insert D N) E \<TTurnstile> E"
      hence "interp (insert D N) D \<TTurnstile> D"
        using lift_interp_entails \<open>E \<in> N\<close> \<open>E \<prec>\<^sub>c D\<close>
        by (metis \<open>set_mset D = set_mset E\<close> insert_iff true_cls_def)
      thus ?thesis ..
    qed
    thus ?thesis
      unfolding production_unfold by auto
  next
    case False
    hence "interp (insert D N) D \<TTurnstile> D"
      using prod_E_subset
      by (metis \<open>set_mset D = set_mset E\<close> mem_productionE production_eq_empty_or_singleton
          insertCI insert_subset is_strictly_maximal_iff_is_greatest_in_mset
          literal.order.is_greatest_in_mset_iff pos_literal_in_imp_true_cls)
    thus ?thesis
      unfolding production_unfold by simp
  qed
qed

lemma production_add_irrelevant_clause_to_set:
  assumes
    fin: "finite N" and
    C_in: "C \<in> N" and
    D_irrelevant: "\<exists>E \<in> N. E \<subset># D \<and> set_mset D = set_mset E" and
    no_select: "\<And>C. select C = {#}"
  shows "production (insert D N) C = production N C"
    using clause.order.wfp C_in
proof (induction C rule: wfp_induct_rule)
  case (less C)
  hence C_in_iff: "C \<in> insert D N \<longleftrightarrow> C \<in> N"
    by simp

  have interp_insert_eq: "interp (insert D N) C = interp N C"
  proof (cases "D \<prec>\<^sub>c C")
    case True
    hence "{x \<in> insert D N. x \<prec>\<^sub>c C} = insert D {x \<in> N. x \<prec>\<^sub>c C}"
      by auto
    hence "\<Union> (production (insert D N) ` {x \<in> insert D N. x \<prec>\<^sub>c C}) =
      production (insert D N) D \<union> \<Union> (production (insert D N) ` {D \<in> N. D \<prec>\<^sub>c C})"
      by simp
    also have "\<dots> = \<Union> (production (insert D N) ` {D \<in> N. D \<prec>\<^sub>c C})"
      using production_add_irrelevant_clause_to_set0
      using D_irrelevant fin no_select by force
    also have "\<dots> = \<Union> (production N ` {D \<in> N. D \<prec>\<^sub>c C})"
      using less.IH by simp
    finally show ?thesis
      unfolding interp_def .
  next
    case False
    then show ?thesis
      unfolding interp_def
      by (smt (verit, best) Collect_cong image_eq_imageI insert_iff less.IH mem_Collect_eq)
  qed

  show ?case
    unfolding production_unfold C_in_iff interp_insert_eq by argo
qed

lemma production_add_irrelevant_clauses_to_set0:
  assumes
    fin: "finite N" "finite N'" and
    D_in: "D \<in> N'" and
    irrelevant: "\<forall>D \<in> N'. \<exists>E \<in> N. E \<subset># D \<and> set_mset D = set_mset E" and
    no_select: "\<And>C. select C = {#}"
  shows "production (N \<union> N') D = {}"
  using \<open>finite N'\<close> D_in irrelevant
proof (induction N' rule: finite_induct)
  case empty
  hence False
    by simp
  thus ?case ..
next
  case (insert x F)
  then show ?case
    using production_add_irrelevant_clause_to_set0
    by (metis UnCI fin(1) finite_Un finite_insert production_add_irrelevant_clause_to_set no_select)
qed

lemma production_add_irrelevant_clauses_to_set:
  assumes
    fin: "finite N" "finite N'" and
    C_in: "C \<in> N" and
    irrelevant: "\<forall>D \<in> N'. \<exists>E \<in> N. E \<subset># D \<and> set_mset D = set_mset E" and
    no_select: "\<And>C. select C = {#}"
  shows "production (N \<union> N') C = production N C"
  using \<open>finite N'\<close> irrelevant
proof (induction N' rule: finite_induct)
  case empty
  show ?case
    by simp
next
  case (insert x F)
  then show ?case
    using production_add_irrelevant_clause_to_set
    by (metis C_in UnI1 Un_insert_right fin(1) finite_Un insertCI no_select)
qed

lemma interp_add_irrelevant_clauses_to_set:
  assumes
    fin: "finite N" "finite N'" and
    C_in: "C \<in> N" and
    irrelevant: "\<forall>D \<in> N'. \<exists>E \<in> N. E \<subset># D \<and> set_mset D = set_mset E" and
    no_select: "\<And>C. select C = {#}"
  shows "interp (N \<union> N') C = interp N C"
proof -
  have "interp (N \<union> N') C = \<Union> (production (N \<union> N') ` {D \<in> N \<union> N'. D \<prec>\<^sub>c C})"
    unfolding interp_def ..
  also have "\<dots> = \<Union> (production (N \<union> N') ` {D \<in> N. D \<prec>\<^sub>c C} \<union>
    production (N \<union> N') ` {D \<in> N'. D \<prec>\<^sub>c C})"
    by auto
  also have "\<dots> = \<Union> (production (N \<union> N') ` {D \<in> N. D \<prec>\<^sub>c C})"
    using production_add_irrelevant_clauses_to_set0[OF fin _ irrelevant no_select] by simp
  also have "\<dots> = \<Union> (production N ` {D \<in> N. D \<prec>\<^sub>c C})"
    using production_add_irrelevant_clauses_to_set[OF fin _ _ no_select] irrelevant
    using subset_mset.less_le by fastforce
  also have "\<dots> = interp N C"
    unfolding interp_def ..
  finally show ?thesis .
qed

lemma lesser_entailed_clause_stays_entailed':
  assumes "C \<preceq>\<^sub>c D" and D_lt: "D \<prec>\<^sub>c E" and C_entailed: "interp N D \<union> production N D \<TTurnstile> C"
  shows "interp N E \<TTurnstile> C"
proof -
  from C_entailed obtain L where "L \<in># C" and "interp N D \<union> production N D \<TTurnstile>l L"
    by (auto simp: true_cls_def)

  show ?thesis
  proof (cases L)
    case (Pos A)
    hence "A \<in> interp N D \<union> production N D"
      using \<open>interp N D \<union> production N D \<TTurnstile>l L\<close> by simp
    moreover from D_lt have "interp N D \<union> production N D \<subseteq> interp N E"
      using less_imp_Interp_subseteq_interp by blast
    ultimately have "A \<in> interp N E"
      by auto
    thus ?thesis
      using Pos \<open>L \<in># C\<close> by auto
  next
    case (Neg A)
    then show ?thesis
      using neg_lits_not_in_model_stay_out_of_model
      by (smt (verit, best) UN_E Un_iff \<open>L \<in># C\<close> \<open>interp N D \<union> production N D \<TTurnstile>l L\<close> assms(1)
          interp_def clause.order.antisym_conv neg_literal_notin_imp_true_cls
          not_interp_to_Interp_imp_le produces_imp_in_interp true_lit_simps(2))
  qed
qed

lemma lesser_entailed_clause_stays_entailed:
  assumes C_le: "C \<preceq>\<^sub>c D" and D_lt: "D \<prec>\<^sub>c E" and C_entailed: "interp N D \<union> production N D \<TTurnstile> C"
  shows "interp N E \<union> production N E \<TTurnstile> C"
proof -
  from C_entailed obtain L where "L \<in># C" and "interp N D \<union> production N D \<TTurnstile>l L"
    by (auto simp: true_cls_def)

  show ?thesis
  proof (cases L)
    case (Pos A)
    hence "A \<in> interp N D \<union> production N D"
      using \<open>interp N D \<union> production N D \<TTurnstile>l L\<close> by simp
    moreover from D_lt have "interp N D \<union> production N D \<subseteq> interp N E \<union> production N E"
      using less_imp_Interp_subseteq_interp by blast
    ultimately have "A \<in> interp N E \<union> production N E"
      by auto
    thus ?thesis
      using Pos \<open>L \<in># C\<close> by auto
  next
    case (Neg A)
    then show ?thesis
      using neg_lits_not_in_model_stay_out_of_model
      by (smt (verit, best) UN_E Un_iff \<open>L \<in># C\<close> \<open>interp N D \<union> production N D \<TTurnstile>l L\<close> assms(1)
          interp_def clause.order.antisym_conv neg_literal_notin_imp_true_cls
          not_interp_to_Interp_imp_le produces_imp_in_interp true_lit_simps(2))
  qed
qed

lemma entailed_clause_stays_entailed':
  assumes C_lt: "C \<prec>\<^sub>c D" and C_entailed: "interp N C \<union> production N C \<TTurnstile> C"
  shows "interp N D \<TTurnstile> C"
  using lesser_entailed_clause_stays_entailed'[OF clause.order.order_refl assms] .

lemma entailed_clause_stays_entailed:
  assumes C_lt: "C \<prec>\<^sub>c D" and C_entailed: "interp N C \<union> production N C \<TTurnstile> C"
  shows "interp N D \<union> production N D \<TTurnstile> C"
  using lesser_entailed_clause_stays_entailed[OF clause.order.order_refl assms] .

end

end
