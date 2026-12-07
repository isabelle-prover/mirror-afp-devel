theory Bipointed
  imports Monoid_Action_Notation
begin

locale bipointed =
  fixes first second :: 'a
  assumes first_neq_second [intro]: "first \<noteq> second"
begin

primrec sort where
  "sort (Inl _) = first"
| "sort (Inr _) = second"

lemma infinite_sort:
  assumes
    infinite_left: "infinite (UNIV :: 'b set)" and
    infinite_right: "infinite (UNIV :: 'c set)" and
    s: "s \<in> range (sort :: 'b + 'c \<Rightarrow> 'a)"
  shows "infinite {x :: 'b + 'c. sort x = s}"
proof -

  obtain x :: "'b + 'c" where s: "s = sort x"
    using s
    by blast

  show ?thesis
  proof (cases x)
    case (Inl a)

    have "range (Inl :: 'b \<Rightarrow> 'b + 'c) \<subseteq> {x. sort x = s}"
      unfolding s Inl
      by auto

    moreover have "infinite (range (Inl :: 'b \<Rightarrow> 'b + 'c))"
      using infinite_left
      by (simp add: finite_image_iff)

    ultimately show ?thesis
      using infinite_super
      by blast
  next
    case (Inr b)

    have "range (Inr :: 'c \<Rightarrow> 'b + 'c) \<subseteq> {x. sort x = s}"
      unfolding s Inr
      by auto

    moreover have "infinite (range (Inr :: 'c \<Rightarrow> 'b + 'c))"
      using infinite_right
      by (simp add: finite_image_iff)

    ultimately show ?thesis
      using infinite_super
      by blast
  qed
qed

end

interpretation bool: bipointed True False
  by unfold_locales auto

end
