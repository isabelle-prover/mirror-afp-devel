theory Typed_Tiebreakers
  imports Tiebreakers
begin

context tiebreakers
begin

abbreviation typed_tiebreakers :: "'g clause \<Rightarrow> '\<V> \<times> 'a clause  \<Rightarrow> '\<V> \<times> 'a clause \<Rightarrow> bool" where
  "typed_tiebreakers C\<^sub>G C\<^sub>1 C\<^sub>2 \<equiv> tiebreakers C\<^sub>G (snd C\<^sub>1) (snd C\<^sub>2)"

text \<open>The typed tiebreakers are the pullback of the tiebreakers along the projection to the
  clauses.\<close>

sublocale typed_tiebreakers: wellfounded_strict_order_pullback where
  R = "tiebreakers C\<^sub>G" and lift = snd and less = "typed_tiebreakers C\<^sub>G" for C\<^sub>G
proof unfold_locales
  fix C C' :: "'\<V> \<times> 'a clause"

  show "typed_tiebreakers C\<^sub>G C C' \<longleftrightarrow> tiebreakers C\<^sub>G (snd C) (snd C')"
    by (rule refl)
next

  show "wfp_on (range snd) (tiebreakers C\<^sub>G)"
    using wfp subset_UNIV
    by (rule wfp_on_subset)
qed

end

end
