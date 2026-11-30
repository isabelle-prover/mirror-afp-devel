\<^marker>\<open>creator "Kevin Kappelmann"\<close>
section \<open>Example Transports for Dependent Function Relator\<close>
theory Transport_Dep_Fun_Rel_Examples
  imports
    Transport_Prototype
    Galois_Relator_Syntax
    HOL_Alignment_Binary_Relations
    "HOL-Library.IArray"
begin

unbundle no HOL_ascii_syntax

paragraph \<open>Summary\<close>
text \<open>Dependent function relator examples from \<^cite>\<open>"transport"\<close>.
Refer to the paper for more details.\<close>
context
  includes galois_rel_Galois_syntax and transport_equivalences_syntax
  notes
    transport_rel_if.partial_equivalence_rel_equivalence_if_iff_if_partial_equivalence_rel_equivalence
      [rotated, per_intro]
    transport_Dep_Fun_Rel_no_dep_fun.partial_equivalence_rel_equivalenceI
      [ML_attr \<open>Thm.rule_attribute []
        (K (Drule.rearrange_prems [1] #> Drule.rearrange_prems [2]))\<close>, per_intro]
begin

interpretation transport L R l r for L R l r .

abbreviation "Zpos \<equiv> ((=\<^bsub>(\<le>)(0 :: int)\<^esub>) :: int \<Rightarrow> _)"

lemma Zpos_per [per_intro]: "(Zpos \<equiv>\<^bsub>PER\<^esub> (=)) nat int"
  by fastforce

lemma sub_parametric [trp_in_dom]:
  "((i _ \<Colon> Zpos) \<Rrightarrow> (j _ \<Colon> Zpos | j \<le> i) \<Rrightarrow> Zpos) (-) (-)"
  by fastforce

trp_term nat_sub :: "nat \<Rightarrow> nat \<Rightarrow> nat" where x = "(-) :: int \<Rightarrow> _"
  and L = "(i _ \<Colon> Zpos) \<Rrightarrow> (j _ \<Colon> Zpos | j \<le> i) \<Rrightarrow> Zpos"
  and R = "(n _ \<Colon> (=)) \<Rrightarrow> (m _ \<Colon> (=) | m \<le> n) \<Rrightarrow> (=)"
  (*fastforce discharges the remaining side-conditions*)
  by trp_prover (fastforce intro: transport_Dep_Fun_Rel.mono_cond_intros)+

thm nat_sub_app_eq
text \<open>Note: as of now, @{command trp_term} does not rewrite the
Galois relator of dependent function relators.\<close>
thm nat_sub_related'

abbreviation "LRel \<equiv> list_all2"
abbreviation "IARel \<equiv> rel_iarray"

lemma [per_intro]:
  assumes "partial_equivalence_rel R"
  shows "(LRel R \<equiv>\<^bsub>PER\<^esub> IARel R) IArray.IArray IArray.list_of"
  using assms by (fastforce simp flip: transp_eq_transitive symp_eq_symmetric
    intro: list.rel_transp list.rel_symp iarray.rel_transp iarray.rel_symp
    elim: iarray.rel_cases)+

lemma [trp_in_dom]:
  "((xs _ \<Colon> LRel R) \<Rrightarrow> (i _ \<Colon> (=) | i < length xs) \<Rrightarrow> R) (!) (!)"
  by (fastforce simp: list_all2_lengthD list_all2_nthD2)

context
  fixes R :: "'a \<Rightarrow> 'a \<Rightarrow> bool" assumes [per_intro]: "partial_equivalence_rel R"
begin

interpretation Rper : transport_partial_equivalence_rel_id R
  by unfold_locales per_prover

declare Rper.partial_equivalence_rel_equivalence [per_intro]

trp_term iarray_index where x = "(!) :: 'a list \<Rightarrow> _"
  and L = "((xs _ \<Colon> LRel R) \<Rrightarrow> (i _ \<Colon> (=) | i < length xs) \<Rrightarrow> R)"
  and R = "((xs _ \<Colon> IARel R) \<Rrightarrow> (i _ \<Colon> (=) | i < IArray.length xs) \<Rrightarrow> R)"
  by trp_prover
  (*fastforce discharges the remaining side-conditions*)
  (fastforce simp: list_all2_lengthD elim: iarray.rel_cases
    intro: transport_Dep_Fun_Rel.mono_cond_intros)+
end
end

end
