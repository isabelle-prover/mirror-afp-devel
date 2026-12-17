theory EF_Applications
  imports EF_Hintikka
begin

section \<open>Application: identity and pure sets\<close>

text \<open>
  The syntax of @{text FOL_Compactness} has no equality atom. We reserve predicate @{text 0}
  of arity @{text 2} as identity, and consider only structures interpreting it as the identity
  relation. With vocabulary @{text "{(0, 2)}"} the game then becomes the usual
  Ehrenfeucht-Fraisse game for pure sets with equality \<^cite>\<open>Libkin2004\<close>. We show that
  structures with at least @{text n} elements are @{text n}-round equivalent, hence that
  evenness of the cardinality is not first-order definable.
\<close>

definition eq_voc :: "(nat \<times> nat) set" where
  "eq_voc = {(0, 2)}"

definition is_eq :: "'m intrp \<Rightarrow> bool" where
  "is_eq M \<longleftrightarrow> (\<forall>a b. [a, b] \<in> intrp_rel M 0 \<longleftrightarrow> a = b)"

lemma finite_eq_voc: "finite eq_voc"
  by (simp add: eq_voc_def)

lemma length2_ex:
  assumes "length l = 2"
  shows "\<exists>i j. l = [i, j]"
proof -
  obtain i l1 where l1: "l = i # l1" "length l1 = 1"
    using assms by (cases l) auto
  then obtain j l2 where "l1 = j # l2" "length l2 = 0"
    by (cases l1) auto
  then show ?thesis using l1 by auto
qed

lemma mem_atom_set_eq_voc:
  "q \<in> atom_set eq_voc k \<longleftrightarrow> fst q = 0 \<and> length (snd q) = 2 \<and> set (snd q) \<subseteq> {..<k}"
  by (auto simp: atom_set_def eq_voc_def)

lemma eq_atom:
  assumes "is_eq M" and "i < length xs" and "j < length xs"
  shows "(0, [i, j]) \<in> atom_type eq_voc M xs \<longleftrightarrow> xs ! i = xs ! j"
proof -
  have "(0, [i, j]) \<in> atom_set eq_voc (length xs)"
    using assms(2,3) by (simp add: mem_atom_set_eq_voc)
  then show ?thesis
    using assms(1) by (simp add: mem_atom_type is_eq_def)
qed

lemma atom_type_eq_iff:
  assumes "is_eq M" and "is_eq N" and "length xs = length ys"
  shows "atom_type eq_voc M xs = atom_type eq_voc N ys \<longleftrightarrow>
         (\<forall>i<length xs. \<forall>j<length xs. xs ! i = xs ! j \<longleftrightarrow> ys ! i = ys ! j)"
proof
  assume H: "atom_type eq_voc M xs = atom_type eq_voc N ys"
  show "\<forall>i<length xs. \<forall>j<length xs. xs ! i = xs ! j \<longleftrightarrow> ys ! i = ys ! j"
  proof (intro allI impI)
    fix i j assume i: "i < length xs" and j: "j < length xs"
    have i': "i < length ys" and j': "j < length ys" using i j assms(3) by simp_all
    have "xs ! i = xs ! j \<longleftrightarrow> (0, [i, j]) \<in> atom_type eq_voc M xs"
      using eq_atom[OF assms(1) i j] by simp
    also have "\<dots> \<longleftrightarrow> (0, [i, j]) \<in> atom_type eq_voc N ys" using H by simp
    also have "\<dots> \<longleftrightarrow> ys ! i = ys ! j" using eq_atom[OF assms(2) i' j'] by simp
    finally show "xs ! i = xs ! j \<longleftrightarrow> ys ! i = ys ! j" .
  qed
next
  assume H: "\<forall>i<length xs. \<forall>j<length xs. xs ! i = xs ! j \<longleftrightarrow> ys ! i = ys ! j"
  show "atom_type eq_voc M xs = atom_type eq_voc N ys"
  proof (rule set_eqI)
    fix q
    show "q \<in> atom_type eq_voc M xs \<longleftrightarrow> q \<in> atom_type eq_voc N ys"
    proof (cases "q \<in> atom_set eq_voc (length xs)")
      case False
      have "q \<notin> atom_type eq_voc M xs" using False atom_type_subset[of eq_voc M xs] by blast
      moreover have "q \<notin> atom_type eq_voc N ys"
        using False atom_type_subset[of eq_voc N ys] assms(3) by auto
      ultimately show ?thesis by simp
    next
      case True
      then have q0: "fst q = 0" and q2: "length (snd q) = 2"
        and qs: "set (snd q) \<subseteq> {..<length xs}"
        by (simp_all add: mem_atom_set_eq_voc)
      obtain i j where ij: "snd q = [i, j]" using length2_ex[OF q2] by blast
      have i: "i < length xs" and j: "j < length xs" using qs ij by auto
      have i': "i < length ys" and j': "j < length ys" using i j assms(3) by simp_all
      have qq: "q = (0, [i, j])" using q0 ij by (cases q) simp
      have "q \<in> atom_type eq_voc M xs \<longleftrightarrow> xs ! i = xs ! j"
        unfolding qq by (rule eq_atom[OF assms(1) i j])
      also have "\<dots> \<longleftrightarrow> ys ! i = ys ! j" by (rule H[rule_format, OF i j])
      also have "\<dots> \<longleftrightarrow> q \<in> atom_type eq_voc N ys"
        unfolding qq by (rule eq_atom[OF assms(2) i' j', symmetric])
      finally show ?thesis .
    qed
  qed
qed

lemma legal_pos_eq_iff:
  assumes "is_eq M" and "is_eq N"
  shows "legal_pos eq_voc M N xs ys \<longleftrightarrow>
     length xs = length ys \<and> set xs \<subseteq> dom_of M \<and> set ys \<subseteq> dom_of N \<and>
     (\<forall>i<length xs. \<forall>j<length xs. xs ! i = xs ! j \<longleftrightarrow> ys ! i = ys ! j)"
proof (cases "length xs = length ys")
  case True
  then show ?thesis
    using atom_type_eq_iff[OF assms True] by (auto simp: legal_pos_def)
next
  case False
  then show ?thesis by (simp add: legal_pos_def)
qed

lemma legal_pos_sym: "legal_pos V N M ys xs \<longleftrightarrow> legal_pos V M N xs ys"
  by (auto simp: legal_pos_def)

lemma legal_ext:
  assumes eM: "is_eq M" and eN: "is_eq N" and lg: "legal_pos eq_voc M N xs ys"
    and a: "a \<in> dom_of M" and b: "b \<in> dom_of N"
    and H: "\<forall>k<length xs. xs ! k = a \<longleftrightarrow> ys ! k = b"
  shows "legal_pos eq_voc M N (xs @ [a]) (ys @ [b])"
proof -
  from lg have l: "length xs = length ys" and sx: "set xs \<subseteq> dom_of M"
    and sy: "set ys \<subseteq> dom_of N"
    and P: "\<forall>i<length xs. \<forall>j<length xs. xs ! i = xs ! j \<longleftrightarrow> ys ! i = ys ! j"
    unfolding legal_pos_eq_iff[OF eM eN] by blast+
  have l': "length ys = length xs" using l by simp
  show ?thesis
    unfolding legal_pos_eq_iff[OF eM eN]
  proof (intro conjI)
    show "length (xs @ [a]) = length (ys @ [b])" using l by simp
    show "set (xs @ [a]) \<subseteq> dom_of M" using sx a by auto
    show "set (ys @ [b]) \<subseteq> dom_of N" using sy b by auto
    show "\<forall>i<length (xs @ [a]). \<forall>j<length (xs @ [a]).
            (xs @ [a]) ! i = (xs @ [a]) ! j \<longleftrightarrow> (ys @ [b]) ! i = (ys @ [b]) ! j"
    proof (intro allI impI)
      fix i j
      assume i: "i < length (xs @ [a])" and j: "j < length (xs @ [a])"
      have i2: "i < Suc (length xs)" and j2: "j < Suc (length xs)" using i j by simp_all
      consider (ii) "i < length xs" "j < length xs"
        | (ij) "i < length xs" "j = length xs"
        | (ji) "i = length xs" "j < length xs"
        | (jj) "i = length xs" "j = length xs"
        using i2 j2 by linarith
      then show "(xs @ [a]) ! i = (xs @ [a]) ! j \<longleftrightarrow> (ys @ [b]) ! i = (ys @ [b]) ! j"
      proof cases
        case ii
        then show ?thesis using P by (simp add: nth_append l')
      next
        case ij
        then show ?thesis using H by (simp add: nth_append l')
      next
        case ji
        then show ?thesis using H by (auto simp: nth_append l')
      next
        case jj
        then show ?thesis by (simp add: nth_append l')
      qed
    qed
  qed
qed

subsection \<open>Having enough free elements\<close>

definition free_ge :: "nat \<Rightarrow> 'a set \<Rightarrow> 'a set \<Rightarrow> bool" where
  "free_ge r A S \<longleftrightarrow> infinite (A - S) \<or> r \<le> card (A - S)"

lemma free_ge_mono: "free_ge (Suc r) A S \<Longrightarrow> free_ge r A S"
  by (auto simp: free_ge_def)

lemma free_ge_ex:
  assumes "free_ge (Suc r) A S"
  shows "\<exists>a\<in>A. a \<notin> S"
proof (rule ccontr)
  assume "\<not> (\<exists>a\<in>A. a \<notin> S)"
  then have e: "A - S = {}" by auto
  from assms have "infinite (A - S) \<or> Suc r \<le> card (A - S)" by (simp add: free_ge_def)
  then show False by (simp add: e)
qed

lemma free_ge_step:
  assumes "free_ge (Suc r) A S" and "a \<in> A" and "a \<notin> S"
  shows "free_ge r A (insert a S)"
proof (cases "infinite (A - S)")
  case True
  have "A - insert a S = (A - S) - {a}" by auto
  moreover have "infinite ((A - S) - {a})"
    using Diff_infinite_finite[of "{a}" "A - S"] True by simp
  ultimately show ?thesis by (simp add: free_ge_def)
next
  case False
  then have "Suc r \<le> card (A - S)" using assms(1) by (simp add: free_ge_def)
  moreover have "a \<in> A - S" using assms(2,3) by simp
  ultimately have "r \<le> card ((A - S) - {a})" by (simp add: card_Diff_singleton)
  moreover have "A - insert a S = (A - S) - {a}" by auto
  ultimately show ?thesis by (simp add: free_ge_def)
qed

subsection \<open>Pure sets with identity\<close>

lemma pure_step:
  assumes eM: "is_eq M" and eN: "is_eq N" and lg: "legal_pos eq_voc M N xs ys"
    and fM: "free_ge (Suc r) (dom_of M) (set xs)"
    and fN: "free_ge (Suc r) (dom_of N) (set ys)"
    and a: "a \<in> dom_of M"
  shows "\<exists>b\<in>dom_of N. legal_pos eq_voc M N (xs @ [a]) (ys @ [b]) \<and>
           free_ge r (dom_of M) (set (xs @ [a])) \<and> free_ge r (dom_of N) (set (ys @ [b]))"
proof -
  from lg have l: "length xs = length ys" and sx: "set xs \<subseteq> dom_of M"
    and sy: "set ys \<subseteq> dom_of N"
    and P: "\<forall>i<length xs. \<forall>j<length xs. xs ! i = xs ! j \<longleftrightarrow> ys ! i = ys ! j"
    unfolding legal_pos_eq_iff[OF eM eN] by blast+
  show ?thesis
  proof (cases "a \<in> set xs")
    case True
    then obtain i where i: "i < length xs" and xi: "xs ! i = a"
      by (auto simp: in_set_conv_nth)
    have i': "i < length ys" using i l by simp
    define b where "b = ys ! i"
    have bN: "b \<in> dom_of N" using sy i' unfolding b_def by auto
    have bys: "b \<in> set ys" using i' unfolding b_def by simp
    have H: "\<forall>k<length xs. xs ! k = a \<longleftrightarrow> ys ! k = b"
    proof (intro allI impI)
      fix k assume k: "k < length xs"
      have e: "xs ! k = xs ! i \<longleftrightarrow> ys ! k = ys ! i" by (rule P[rule_format, OF k i])
      show "xs ! k = a \<longleftrightarrow> ys ! k = b" using e by (simp add: xi b_def)
    qed
    have lg': "legal_pos eq_voc M N (xs @ [a]) (ys @ [b])"
      by (rule legal_ext[OF eM eN lg a bN H])
    have sa: "set (xs @ [a]) = set xs" using True by auto
    have sb: "set (ys @ [b]) = set ys" using bys by auto
    have f1: "free_ge r (dom_of M) (set (xs @ [a]))"
      unfolding sa by (rule free_ge_mono[OF fM])
    have f2: "free_ge r (dom_of N) (set (ys @ [b]))"
      unfolding sb by (rule free_ge_mono[OF fN])
    show ?thesis using bN lg' f1 f2 by blast
  next
    case False
    obtain b where bN: "b \<in> dom_of N" and bn: "b \<notin> set ys"
      using free_ge_ex[OF fN] by blast
    have H: "\<forall>k<length xs. xs ! k = a \<longleftrightarrow> ys ! k = b"
    proof (intro allI impI)
      fix k assume k: "k < length xs"
      have "xs ! k \<noteq> a" using False k by auto
      moreover have "ys ! k \<noteq> b" using bn k l by auto
      ultimately show "xs ! k = a \<longleftrightarrow> ys ! k = b" by simp
    qed
    have lg': "legal_pos eq_voc M N (xs @ [a]) (ys @ [b])"
      by (rule legal_ext[OF eM eN lg a bN H])
    have fM': "free_ge r (dom_of M) (insert a (set xs))"
      by (rule free_ge_step[OF fM a False])
    have fN': "free_ge r (dom_of N) (insert b (set ys))"
      by (rule free_ge_step[OF fN bN bn])
    have sa: "set (xs @ [a]) = insert a (set xs)" by auto
    have sb: "set (ys @ [b]) = insert b (set ys)" by auto
    have f1: "free_ge r (dom_of M) (set (xs @ [a]))" unfolding sa by (rule fM')
    have f2: "free_ge r (dom_of N) (set (ys @ [b]))" unfolding sb by (rule fN')
    show ?thesis using bN lg' f1 f2 by blast
  qed
qed

lemma pure_ef:
  assumes eM: "is_eq M" and eN: "is_eq N"
  shows "legal_pos eq_voc M N xs ys \<Longrightarrow> free_ge r (dom_of M) (set xs) \<Longrightarrow>
         free_ge r (dom_of N) (set ys) \<Longrightarrow> ef r eq_voc M N xs ys"
proof (induction r arbitrary: xs ys)
  case 0
  then show ?case by simp
next
  case (Suc r)
  show ?case
  proof (rule ef_SucI[OF Suc.prems(1)])
    fix a assume a: "a \<in> dom_of M"
    obtain b where b: "b \<in> dom_of N"
      and lg: "legal_pos eq_voc M N (xs @ [a]) (ys @ [b])"
      and f1: "free_ge r (dom_of M) (set (xs @ [a]))"
      and f2: "free_ge r (dom_of N) (set (ys @ [b]))"
      using pure_step[OF eM eN Suc.prems a] by blast
    have "ef r eq_voc M N (xs @ [a]) (ys @ [b])" by (rule Suc.IH[OF lg f1 f2])
    with b show "\<exists>b\<in>dom_of N. ef r eq_voc M N (xs @ [a]) (ys @ [b])" by blast
  next
    fix b assume b: "b \<in> dom_of N"
    have lgs: "legal_pos eq_voc N M ys xs" by (rule iffD2[OF legal_pos_sym Suc.prems(1)])
    obtain a where a: "a \<in> dom_of M"
      and lg: "legal_pos eq_voc N M (ys @ [b]) (xs @ [a])"
      and f2: "free_ge r (dom_of N) (set (ys @ [b]))"
      and f1: "free_ge r (dom_of M) (set (xs @ [a]))"
      using pure_step[OF eN eM lgs Suc.prems(3) Suc.prems(2) b] by blast
    have lg': "legal_pos eq_voc M N (xs @ [a]) (ys @ [b])"
      by (rule iffD1[OF legal_pos_sym lg])
    have "ef r eq_voc M N (xs @ [a]) (ys @ [b])" by (rule Suc.IH[OF lg' f1 f2])
    with a show "\<exists>a\<in>dom_of M. ef r eq_voc M N (xs @ [a]) (ys @ [b])" by blast
  qed
qed

theorem pure_sets_ef_equiv:
  assumes "is_eq M" and "is_eq N"
    and "infinite (dom_of M) \<or> n \<le> card (dom_of M)"
    and "infinite (dom_of N) \<or> n \<le> card (dom_of N)"
  shows "ef_equiv n eq_voc M N"
proof -
  have lg: "legal_pos eq_voc M N [] []"
    using assms(1,2) by (simp add: legal_pos_eq_iff)
  have f1: "free_ge n (dom_of M) (set [])" using assms(3) by (simp add: free_ge_def)
  have f2: "free_ge n (dom_of N) (set [])" using assms(4) by (simp add: free_ge_def)
  show ?thesis
    unfolding ef_equiv_def by (rule pure_ef[OF assms(1,2) lg f1 f2])
qed

subsection \<open>Evenness is not first-order definable\<close>

text \<open>Concrete pure structures over @{typ nat}.\<close>

definition pure_intrp :: "nat set \<Rightarrow> nat intrp" where
  "pure_intrp A = Abs_intrp (A, (\<lambda>_ _. 0),
                             (\<lambda>p. if p = 0 then {zs. \<exists>a. zs = [a, a]} else {}))"

lemma struct_pure:
  assumes "A \<noteq> {}"
  shows "struct A"
  unfolding struct_def using assms by simp

lemma dom_pure:
  assumes "A \<noteq> {}"
  shows "dom_of (pure_intrp A) = A"
  using assms by (simp add: pure_intrp_def struct_pure)

lemma rel_pure:
  assumes "A \<noteq> {}"
  shows "intrp_rel (pure_intrp A) p = (if p = 0 then {zs. \<exists>a. zs = [a, a]} else {})"
  using assms by (simp add: pure_intrp_def struct_pure)

lemma is_eq_pure:
  assumes "A \<noteq> {}"
  shows "is_eq (pure_intrp A)"
  using assms by (auto simp: is_eq_def rel_pure)

theorem even_not_definable:
  assumes "is_relational \<phi>" and "predicates_form \<phi> \<subseteq> eq_voc" and "FV \<phi> = {}"
  shows "\<exists>A B :: nat set. finite A \<and> finite B \<and> A \<noteq> {} \<and> B \<noteq> {} \<and>
           even (card A) \<and> odd (card B) \<and>
           (holds (pure_intrp A) \<beta> \<phi> \<longleftrightarrow> holds (pure_intrp B) \<gamma> \<phi>)"
proof -
  define n where "n = qdepth \<phi>"
  define A :: "nat set" where "A = {..<2 * n + 2}"
  define B :: "nat set" where "B = {..<2 * n + 3}"
  have nA: "A \<noteq> {}" unfolding A_def by (simp add: lessThan_empty_iff)
  have nB: "B \<noteq> {}" unfolding B_def by (simp add: lessThan_empty_iff)
  have cA: "card A = 2 * n + 2" and cB: "card B = 2 * n + 3"
    unfolding A_def B_def by simp_all
  have ef: "ef_equiv n eq_voc (pure_intrp A) (pure_intrp B)"
    by (rule pure_sets_ef_equiv[OF is_eq_pure[OF nA] is_eq_pure[OF nB]])
       (use nA nB cA cB in \<open>simp_all add: dom_pure\<close>)
  have "holds (pure_intrp A) \<beta> \<phi> \<longleftrightarrow> holds (pure_intrp B) \<gamma> \<phi>"
    by (rule ef_equiv_sound[OF ef _ assms(1,2,3)]) (simp add: n_def)
  moreover have "finite A" "finite B" unfolding A_def B_def by simp_all
  moreover have "even (card A)" "odd (card B)" using cA cB by simp_all
  ultimately show ?thesis using nA nB by blast
qed

end
