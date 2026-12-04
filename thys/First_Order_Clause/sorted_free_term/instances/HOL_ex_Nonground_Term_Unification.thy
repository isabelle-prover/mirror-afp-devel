theory HOL_ex_Nonground_Term_Unification
  imports HOL_ex_Nonground_Term
begin


section \<open>The unification of the stack and of HOL-ex\<close>

text \<open>The unification of the stack (\<^theory>\<open>Sorted_Free_Term.Sorted_Free_Term_Unification\<close>) and
  the algorithm of \<^theory>\<open>HOL-ex.Unification\<close> fail on the same binary trees, and their most
  general unifiers are instances of each other.\<close>

lemma Unifier_iff: "Unifier \<upsilon> t t' \<longleftrightarrow> t \<cdot> \<upsilon> = t' \<cdot> \<upsilon>"
  by transfer (simp add: Unification.Unifier_def)

lemma IMGU_iff: "IMGU \<mu> t t' \<longleftrightarrow> t \<cdot> \<mu> = t' \<cdot> \<mu> \<and> (\<forall>\<upsilon>. t \<cdot> \<upsilon> = t' \<cdot> \<upsilon> \<longrightarrow> \<upsilon> = \<mu> \<odot> \<upsilon>)"
  by transfer (simp add: Unification.IMGU_def Unification.Unifier_def subst_eq_def)

lemma IMGU_iff': "IMGU \<mu> t t' \<longleftrightarrow> trm.is_imgu \<mu> {{t, t'}}"
  unfolding IMGU_iff trm.view.is_imgu_def
  by auto

lemma trm_mgu_unify:
  "rel_option (\<lambda>\<mu> \<mu>'. \<mu> \<odot> \<mu>' = \<mu>' \<and> \<mu>' \<odot> \<mu> = \<mu>) (trm.mgu t t') (unify t t')"
proof (cases "trm.mgu t t'")
  case None

  have "t \<cdot> \<sigma> \<noteq> t' \<cdot> \<sigma>" for \<sigma>
  proof
    assume "t \<cdot> \<sigma> = t' \<cdot> \<sigma>"

    then obtain \<mu> where "trm.mgu t t' = Some \<mu>"
      by (rule trm.mgu_complete)

    with None show False
      by simp
  qed

  then show ?thesis
    using None unify_computes_IMGU[of t t']
    by (cases "unify t t'") (auto simp: IMGU_iff)
next
  case (Some \<mu>)

  then have \<mu>: "trm.is_imgu \<mu> {{t, t'}}"
    by (rule trm.mgu_sound)

  then obtain \<mu>' where \<mu>': "unify t t' = Some \<mu>'"
    using unify_eq_Some_if_Unifier[of \<mu> t t'] trm.is_imgu_unifies_pair[OF \<mu>]
    by (auto simp: Unifier_iff)

  then show ?thesis
    using Some \<mu> unify_computes_IMGU[OF \<mu>'] trm.is_imgu_unifies_pair[OF \<mu>]
    by (auto simp: IMGU_iff trm.is_imgu_def)
qed

end
