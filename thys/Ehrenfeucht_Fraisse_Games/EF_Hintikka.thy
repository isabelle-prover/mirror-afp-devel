theory EF_Hintikka
  imports EF_Games
begin

section \<open>The converse direction: Fraisse's theorem for finite vocabularies\<close>

text \<open>
  Soundness (theory @{text EF_Games}) shows that a duplicator win for @{text n} rounds implies
  agreement on all relational formulas of quantifier depth at most @{text n}. For a
  \emph{finite} vocabulary the converse holds as well \<^cite>\<open>Libkin2004 and EbbinghausFlum1995\<close>.
  The proof uses Hintikka formulas: for a tuple @{text xs} in a structure @{text M} we build a
  formula @{text "hint n V M xs"} of quantifier depth @{text n} that describes the
  @{text n}-round type of @{text xs}. Variable @{text i} stands for position @{text i} of the tuple.
  Finiteness of the vocabulary guarantees that the conjunctions and disjunctions occurring in
  these formulas are finite, since there are only finitely many such formulas for each
  @{text n} and each tuple length (lemma @{text finite_HS}).
\<close>

subsection \<open>Derived connectives\<close>

definition ef_neg :: "form \<Rightarrow> form" where
  "ef_neg \<phi> = form.Implies \<phi> form.Bot"

definition ef_conj :: "form \<Rightarrow> form \<Rightarrow> form" where
  "ef_conj \<phi> \<psi> = ef_neg (form.Implies \<phi> (ef_neg \<psi>))"

definition ef_ex :: "nat \<Rightarrow> form \<Rightarrow> form" where
  "ef_ex x \<phi> = ef_neg (form.Forall x (ef_neg \<phi>))"

primrec ef_big_and :: "form list \<Rightarrow> form" where
  "ef_big_and [] = ef_neg form.Bot"
| "ef_big_and (f # fs) = ef_conj f (ef_big_and fs)"

definition ef_big_or :: "form list \<Rightarrow> form" where
  "ef_big_or fs = ef_neg (ef_big_and (map ef_neg fs))"

lemma holds_neg [simp]: "holds M \<beta> (ef_neg \<phi>) \<longleftrightarrow> \<not> holds M \<beta> \<phi>"
  by (simp add: ef_neg_def)

lemma holds_conj [simp]: "holds M \<beta> (ef_conj \<phi> \<psi>) \<longleftrightarrow> holds M \<beta> \<phi> \<and> holds M \<beta> \<psi>"
  by (simp add: ef_conj_def)

lemma holds_ex [simp]: "holds M \<beta> (ef_ex x \<phi>) \<longleftrightarrow> (\<exists>a\<in>dom_of M. holds M (\<beta>(x := a)) \<phi>)"
  by (simp add: ef_ex_def)

lemma holds_big_and: "holds M \<beta> (ef_big_and fs) \<longleftrightarrow> (\<forall>f\<in>set fs. holds M \<beta> f)"
  by (induction fs) simp_all

lemma holds_big_or: "holds M \<beta> (ef_big_or fs) \<longleftrightarrow> (\<exists>f\<in>set fs. holds M \<beta> f)"
  by (simp add: ef_big_or_def holds_big_and)

subsection \<open>Well-formedness of the formulas we build\<close>

definition good :: "(nat \<times> nat) set \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> form \<Rightarrow> bool" where
  "good V k n \<phi> \<longleftrightarrow>
     qdepth \<phi> \<le> n \<and> is_relational \<phi> \<and> predicates_form \<phi> \<subseteq> V \<and> FV \<phi> \<subseteq> {..<k}"

lemma good_bot: "good V k n form.Bot"
  by (simp add: good_def)

lemma good_mono: "good V k n \<phi> \<Longrightarrow> n \<le> m \<Longrightarrow> good V k m \<phi>"
  by (auto simp: good_def)

lemma good_neg: "good V k n \<phi> \<Longrightarrow> good V k n (ef_neg \<phi>)"
  by (auto simp: good_def ef_neg_def max.bounded_iff)

lemma good_conj: "good V k n \<phi> \<Longrightarrow> good V k n \<psi> \<Longrightarrow> good V k n (ef_conj \<phi> \<psi>)"
  by (auto simp: good_def ef_conj_def ef_neg_def max.bounded_iff)

lemma good_big_and:
  "\<forall>f\<in>set fs. good V k n f \<Longrightarrow> good V k n (ef_big_and fs)"
  by (induction fs) (auto intro: good_neg good_bot good_conj)

lemma good_big_or:
  "\<forall>f\<in>set fs. good V k n f \<Longrightarrow> good V k n (ef_big_or fs)"
  unfolding ef_big_or_def by (intro good_neg good_big_and) (auto intro: good_neg)

lemma good_all:
  assumes "good V (Suc k) n \<phi>"
  shows "good V k (Suc n) (form.Forall k \<phi>)"
  using assms by (auto simp: good_def)

lemma good_ex:
  assumes "good V (Suc k) n \<phi>"
  shows "good V k (Suc n) (ef_ex k \<phi>)"
  unfolding ef_ex_def by (intro good_neg good_all good_neg assms)

subsection \<open>Atomic formulas and atomic types\<close>

definition atm :: "nat \<times> nat list \<Rightarrow> form" where
  "atm q = form.Atom (fst q) (map Var (snd q))"

definition lit :: "(nat \<times> nat list) set \<Rightarrow> nat \<times> nat list \<Rightarrow> form" where
  "lit S q = (if q \<in> S then atm q else ef_neg (atm q))"

text \<open>An arbitrary enumeration of a finite set.\<close>

definition fl :: "'a set \<Rightarrow> 'a list" where
  "fl S = (SOME l. set l = S \<and> distinct l)"

lemma set_fl:
  assumes "finite S"
  shows "set (fl S) = S"
proof -
  obtain l where l: "set l = S \<and> distinct l"
    using finite_distinct_list[OF assms] by blast
  have "set (fl S) = S \<and> distinct (fl S)"
    unfolding fl_def by (rule someI_ex[where P = "\<lambda>l. set l = S \<and> distinct l"]) (use l in blast)
  then show ?thesis by simp
qed

definition atp_form :: "(nat \<times> nat) set \<Rightarrow> nat \<Rightarrow> (nat \<times> nat list) set \<Rightarrow> form" where
  "atp_form V k S = ef_big_and (map (lit S) (fl (atom_set V k)))"

lemma good_atm:
  assumes "q \<in> atom_set V k"
  shows "good V k n (atm q)"
proof -
  have p: "(fst q, length (snd q)) \<in> V" and s: "set (snd q) \<subseteq> {..<k}"
    using assms by (simp_all add: atom_set_def)
  have rl: "is_relational (atm q)" by (simp add: atm_def)
  show ?thesis using p s rl by (auto simp: good_def atm_def FV_Atom_vars)
qed

lemma good_atp:
  assumes "finite V" and "S \<subseteq> atom_set V k"
  shows "good V k n (atp_form V k S)"
proof -
  have fin: "finite (atom_set V k)" by (rule finite_atom_set[OF assms(1)])
  have "\<forall>f\<in>set (map (lit S) (fl (atom_set V k))). good V k n f"
  proof
    fix f assume "f \<in> set (map (lit S) (fl (atom_set V k)))"
    then obtain q where q: "q \<in> atom_set V k" and f: "f = lit S q"
      by (auto simp: set_fl[OF fin])
    show "good V k n f"
      unfolding f lit_def
      by (cases "q \<in> S") (use good_atm[OF q] good_neg[OF good_atm[OF q]] in simp_all)
  qed
  then show ?thesis unfolding atp_form_def by (rule good_big_and)
qed

lemma holds_atp:
  assumes "finite V" and "S \<subseteq> atom_set V k" and "length ys = k"
    and "\<forall>i<k. \<beta> i = ys ! i"
  shows "holds N \<beta> (atp_form V k S) \<longleftrightarrow> atom_type V N ys = S"
proof -
  have fin: "finite (atom_set V k)" by (rule finite_atom_set[OF assms(1)])
  have sub: "atom_type V N ys \<subseteq> atom_set V k"
    using atom_type_subset[of V N ys] by (simp add: assms(3))
  have lit_holds: "\<And>q. q \<in> atom_set V k \<Longrightarrow>
      holds N \<beta> (lit S q) \<longleftrightarrow> (q \<in> S \<longleftrightarrow> q \<in> atom_type V N ys)"
  proof -
    fix q assume q: "q \<in> atom_set V k"
    have js: "set (snd q) \<subseteq> {..<k}" using q by (simp add: atom_set_def)
    have mp: "map \<beta> (snd q) = map (nth ys) (snd q)"
      by (rule map_cong[OF refl]) (use js assms(4) in auto)
    have mem: "q \<in> atom_type V N ys \<longleftrightarrow> map \<beta> (snd q) \<in> intrp_rel N (fst q)"
      using q by (simp add: mem_atom_type mp assms(3))
    have hatm: "holds N \<beta> (atm q) \<longleftrightarrow> map \<beta> (snd q) \<in> intrp_rel N (fst q)"
      unfolding atm_def by (rule holds_Atom_vars)
    show "holds N \<beta> (lit S q) \<longleftrightarrow> (q \<in> S \<longleftrightarrow> q \<in> atom_type V N ys)"
      using mem hatm by (simp add: lit_def)
  qed
  have "holds N \<beta> (atp_form V k S) \<longleftrightarrow> (\<forall>q\<in>atom_set V k. holds N \<beta> (lit S q))"
    by (simp add: atp_form_def holds_big_and set_fl[OF fin])
  also have "\<dots> \<longleftrightarrow> (\<forall>q\<in>atom_set V k. q \<in> S \<longleftrightarrow> q \<in> atom_type V N ys)"
    by (rule ball_cong[OF refl lit_holds])
  also have "\<dots> \<longleftrightarrow> atom_type V N ys = S"
  proof
    assume H: "\<forall>q\<in>atom_set V k. q \<in> S \<longleftrightarrow> q \<in> atom_type V N ys"
    show "atom_type V N ys = S"
    proof (rule set_eqI)
      fix q
      show "q \<in> atom_type V N ys \<longleftrightarrow> q \<in> S"
      proof (cases "q \<in> atom_set V k")
        case True
        then show ?thesis using H by blast
      next
        case False
        then have "q \<notin> atom_type V N ys" and "q \<notin> S" using sub assms(2) by blast+
        then show ?thesis by simp
      qed
    qed
  next
    assume "atom_type V N ys = S"
    then show "\<forall>q\<in>atom_set V k. q \<in> S \<longleftrightarrow> q \<in> atom_type V N ys" by blast
  qed
  finally show ?thesis .
qed

lemma holds_atp_self:
  assumes "finite V" and "\<forall>i<length xs. \<beta> i = xs ! i"
  shows "holds M \<beta> (atp_form V (length xs) (atom_type V M xs))"
proof -
  have sub: "atom_type V M xs \<subseteq> atom_set V (length xs)" by (rule atom_type_subset)
  have "holds M \<beta> (atp_form V (length xs) (atom_type V M xs)) \<longleftrightarrow>
        atom_type V M xs = atom_type V M xs"
    by (rule holds_atp[OF assms(1) sub refl assms(2)])
  then show ?thesis by simp
qed

subsection \<open>Hintikka formulas\<close>

definition chi ::
  "(nat \<times> nat) set \<Rightarrow> nat \<Rightarrow> (nat \<times> nat list) set \<Rightarrow> form set \<Rightarrow> form" where
  "chi V k S Th =
     ef_conj (atp_form V k S)
       (ef_conj (ef_big_and (map (ef_ex k) (fl Th)))
                (form.Forall k (ef_big_or (fl Th))))"

lemma holds_chi:
  assumes "finite Th"
  shows "holds N \<beta> (chi V k S Th) \<longleftrightarrow>
     holds N \<beta> (atp_form V k S) \<and>
     (\<forall>\<theta>\<in>Th. \<exists>b\<in>dom_of N. holds N (\<beta>(k := b)) \<theta>) \<and>
     (\<forall>b\<in>dom_of N. \<exists>\<theta>\<in>Th. holds N (\<beta>(k := b)) \<theta>)"
  by (simp add: chi_def holds_big_and holds_big_or set_fl[OF assms])

text \<open>
  @{text "hint n V M xs"} is the Hintikka formula of the tuple @{text xs}. At level
  @{text "Suc n"} it records the atomic type of @{text xs} together with the set of Hintikka
  formulas of level @{text n} of all one-element extensions of @{text xs}: every
  such formula must be realised in the other structure (the existential conjuncts), and every
  element of the other structure must realise one of them (the universal conjunct).
\<close>

primrec hint :: "nat \<Rightarrow> (nat \<times> nat) set \<Rightarrow> 'm intrp \<Rightarrow> 'm list \<Rightarrow> form" where
  "hint 0 V M xs = atp_form V (length xs) (atom_type V M xs)"
| "hint (Suc n) V M xs =
     chi V (length xs) (atom_type V M xs) ((\<lambda>a. hint n V M (xs @ [a])) ` dom_of M)"

text \<open>A type-independent finite set of candidate formulas.\<close>

primrec HS :: "nat \<Rightarrow> (nat \<times> nat) set \<Rightarrow> nat \<Rightarrow> form set" where
  "HS 0 V k = (\<lambda>S. atp_form V k S) ` Pow (atom_set V k)"
| "HS (Suc n) V k =
     (\<lambda>p. chi V k (fst p) (snd p)) ` (Pow (atom_set V k) \<times> Pow (HS n V (Suc k)))"

lemma finite_HS:
  assumes "finite V"
  shows "finite (HS n V k)"
proof (induction n arbitrary: k)
  case 0
  have fa: "finite (Pow (atom_set V k))"
    by (simp add: finite_atom_set[OF assms])
  show ?case unfolding HS.simps by (rule finite_imageI[OF fa])
next
  case (Suc n)
  have fa: "finite (Pow (atom_set V k))"
    by (simp add: finite_atom_set[OF assms])
  have fb: "finite (Pow (HS n V (Suc k)))"
    using Suc.IH by simp
  show ?case
    unfolding HS.simps by (rule finite_imageI[OF finite_cartesian_product[OF fa fb]])
qed

lemma hint_in_HS: "hint n V M xs \<in> HS n V (length xs)"
proof (induction n arbitrary: xs)
  case 0
  have p1: "atom_type V M xs \<in> Pow (atom_set V (length xs))"
    by (simp add: atom_type_subset)
  show ?case
    unfolding hint.simps HS.simps
    by (rule image_eqI[of _ _ "atom_type V M xs"]) (use p1 in simp_all)
next
  case (Suc n)
  have mem: "\<And>a. hint n V M (xs @ [a]) \<in> HS n V (Suc (length xs))"
  proof -
    fix a
    show "hint n V M (xs @ [a]) \<in> HS n V (Suc (length xs))"
      using Suc.IH[of "xs @ [a]"] by simp
  qed
  have p1: "atom_type V M xs \<in> Pow (atom_set V (length xs))"
    by (simp add: atom_type_subset)
  have p2: "(\<lambda>a. hint n V M (xs @ [a])) ` dom_of M \<in> Pow (HS n V (Suc (length xs)))"
    using mem by auto
  show ?case
    unfolding hint.simps HS.simps
    by (rule image_eqI[of _ _
          "(atom_type V M xs, (\<lambda>a. hint n V M (xs @ [a])) ` dom_of M)"])
       (use p1 p2 in simp_all)
qed

lemma finite_theta:
  assumes "finite V"
  shows "finite ((\<lambda>a. hint n V M (xs @ [a])) ` dom_of M)"
proof (rule finite_subset)
  show "(\<lambda>a. hint n V M (xs @ [a])) ` dom_of M \<subseteq> HS n V (Suc (length xs))"
  proof (rule image_subsetI)
    fix a assume "a \<in> dom_of M"
    show "hint n V M (xs @ [a]) \<in> HS n V (Suc (length xs))"
      using hint_in_HS[of n V M "xs @ [a]"] by simp
  qed
next
  show "finite (HS n V (Suc (length xs)))" by (rule finite_HS[OF assms])
qed

lemma HS_good:
  assumes "finite V" and "\<phi> \<in> HS n V k"
  shows "good V k n \<phi>"
  using assms(2)
proof (induction n arbitrary: k \<phi>)
  case 0
  then obtain S where S: "S \<subseteq> atom_set V k" and \<phi>: "\<phi> = atp_form V k S"
    by auto
  show ?case unfolding \<phi> by (rule good_atp[OF assms(1) S])
next
  case (Suc n)
  have mem: "\<phi> \<in> (\<lambda>p. chi V k (fst p) (snd p)) ` (Pow (atom_set V k) \<times> Pow (HS n V (Suc k)))"
    using Suc.prems by simp
  then obtain p where p: "p \<in> Pow (atom_set V k) \<times> Pow (HS n V (Suc k))"
    and \<phi>: "\<phi> = chi V k (fst p) (snd p)" by blast
  have S: "fst p \<subseteq> atom_set V k" and Th: "snd p \<subseteq> HS n V (Suc k)"
    using p by (simp_all add: mem_Times_iff)
  have finTh: "finite (snd p)"
    by (rule finite_subset[OF Th finite_HS[OF assms(1)]])
  have gth: "\<forall>\<theta>\<in>set (fl (snd p)). good V (Suc k) n \<theta>"
  proof
    fix \<theta> assume "\<theta> \<in> set (fl (snd p))"
    then have "\<theta> \<in> snd p" by (simp add: set_fl[OF finTh])
    then have "\<theta> \<in> HS n V (Suc k)" using Th by blast
    then show "good V (Suc k) n \<theta>" by (rule Suc.IH)
  qed
  have g1: "good V k (Suc n) (atp_form V k (fst p))"
    by (rule good_mono[OF good_atp[OF assms(1) S, where n = 0]]) simp
  have g2: "good V k (Suc n) (ef_big_and (map (ef_ex k) (fl (snd p))))"
  proof (rule good_big_and, intro ballI)
    fix f assume "f \<in> set (map (ef_ex k) (fl (snd p)))"
    then obtain \<theta> where "\<theta> \<in> set (fl (snd p))" and "f = ef_ex k \<theta>" by auto
    then show "good V k (Suc n) f" using gth good_ex by blast
  qed
  have g3: "good V k (Suc n) (form.Forall k (ef_big_or (fl (snd p))))"
    by (rule good_all, rule good_big_or) (use gth in blast)
  show ?case unfolding \<phi> chi_def
    by (intro good_conj g1 g2 g3)
qed

subsection \<open>Hintikka formulas describe the position\<close>

lemma ext_val:
  assumes "k = length zs" and "\<forall>i<length zs. \<beta> i = zs ! i"
  shows "\<forall>i<length (zs @ [a]). (\<beta>(k := a)) i = (zs @ [a]) ! i"
proof (intro allI impI)
  fix i assume i: "i < length (zs @ [a])"
  show "(\<beta>(k := a)) i = (zs @ [a]) ! i"
  proof (cases "i < length zs")
    case True
    then have ne: "i \<noteq> k" using assms(1) by simp
    show ?thesis using True ne assms(2) by (simp add: nth_append)
  next
    case False
    have i2: "i < Suc (length zs)" using i by simp
    then have "i = length zs" using False by linarith
    then show ?thesis using assms(1) by (simp add: nth_append)
  qed
qed

lemma hint_true:
  assumes "finite V"
  shows "set xs \<subseteq> dom_of M \<Longrightarrow> (\<forall>i<length xs. \<beta> i = xs ! i) \<Longrightarrow>
         holds M \<beta> (hint n V M xs)"
proof (induction n arbitrary: xs \<beta>)
  case 0
  have "holds M \<beta> (atp_form V (length xs) (atom_type V M xs))"
    by (rule holds_atp_self[OF assms "0.prems"(2)])
  then show ?case by simp
next
  case (Suc n)
  define Th where "Th = (\<lambda>a. hint n V M (xs @ [a])) ` dom_of M"
  have fth: "finite Th" unfolding Th_def by (rule finite_theta[OF assms])
  have hs: "hint (Suc n) V M xs = chi V (length xs) (atom_type V M xs) Th"
    by (simp add: Th_def)
  have atp: "holds M \<beta> (atp_form V (length xs) (atom_type V M xs))"
    by (rule holds_atp_self[OF assms Suc.prems(2)])
  have ext: "\<And>a. a \<in> dom_of M \<Longrightarrow>
      holds M (\<beta>(length xs := a)) (hint n V M (xs @ [a]))"
  proof -
    fix a assume a: "a \<in> dom_of M"
    have s: "set (xs @ [a]) \<subseteq> dom_of M" using Suc.prems(1) a by auto
    have v: "\<forall>i<length (xs @ [a]). (\<beta>(length xs := a)) i = (xs @ [a]) ! i"
      by (rule ext_val[OF refl Suc.prems(2)])
    show "holds M (\<beta>(length xs := a)) (hint n V M (xs @ [a]))"
      by (rule Suc.IH[OF s v])
  qed
  have ex_part: "\<forall>\<theta>\<in>Th. \<exists>b\<in>dom_of M. holds M (\<beta>(length xs := b)) \<theta>"
  proof
    fix \<theta> assume "\<theta> \<in> Th"
    then obtain a where a: "a \<in> dom_of M" and \<theta>: "\<theta> = hint n V M (xs @ [a])"
      unfolding Th_def by blast
    show "\<exists>b\<in>dom_of M. holds M (\<beta>(length xs := b)) \<theta>"
      using a \<theta> ext by blast
  qed
  have all_part: "\<forall>b\<in>dom_of M. \<exists>\<theta>\<in>Th. holds M (\<beta>(length xs := b)) \<theta>"
  proof
    fix b assume b: "b \<in> dom_of M"
    have "hint n V M (xs @ [b]) \<in> Th"
      unfolding Th_def by (rule image_eqI[OF _ b]) simp
    then show "\<exists>\<theta>\<in>Th. holds M (\<beta>(length xs := b)) \<theta>" using ext[OF b] by blast
  qed
  show ?case
    unfolding hs holds_chi[OF fth] using atp ex_part all_part by blast
qed

lemma hint_ef:
  assumes "finite V"
  shows "set xs \<subseteq> dom_of M \<Longrightarrow> set ys \<subseteq> dom_of N \<Longrightarrow> length xs = length ys \<Longrightarrow>
         (\<forall>i<length ys. \<gamma> i = ys ! i) \<Longrightarrow> holds N \<gamma> (hint n V M xs) \<Longrightarrow>
         ef n V M N xs ys"
proof (induction n arbitrary: xs ys \<gamma>)
  case 0
  have l: "length xs = length ys" using "0.prems"(3) .
  have gv: "\<forall>i<length xs. \<gamma> i = ys ! i" using "0.prems"(4) l by simp
  have sub: "atom_type V M xs \<subseteq> atom_set V (length xs)" by (rule atom_type_subset)
  have h: "holds N \<gamma> (atp_form V (length xs) (atom_type V M xs)) \<longleftrightarrow>
           atom_type V N ys = atom_type V M xs"
    by (rule holds_atp[OF assms sub l[symmetric] gv])
  have aty: "atom_type V N ys = atom_type V M xs"
    by (rule iffD1[OF h]) (use "0.prems"(5) in simp)
  show ?case
    using "0.prems"(1,2,3) aty by (simp add: legal_pos_def)
next
  case (Suc n)
  note P = Suc.prems
  define Th where "Th = (\<lambda>a. hint n V M (xs @ [a])) ` dom_of M"
  have fth: "finite Th" unfolding Th_def by (rule finite_theta[OF assms])
  have hs: "hint (Suc n) V M xs = chi V (length xs) (atom_type V M xs) Th"
    by (simp add: Th_def)
  have l: "length xs = length ys" using P(3) .
  have gv: "\<forall>i<length xs. \<gamma> i = ys ! i" using P(4) l by simp
  have h5: "holds N \<gamma> (chi V (length xs) (atom_type V M xs) Th)"
    by (rule iffD1[OF arg_cong[where f = "holds N \<gamma>", OF hs] P(5)])
  note hc = iffD1[OF holds_chi[OF fth] h5]
  have h_atp: "holds N \<gamma> (atp_form V (length xs) (atom_type V M xs))"
    using hc by blast
  have h_ex: "\<forall>\<theta>\<in>Th. \<exists>b\<in>dom_of N. holds N (\<gamma>(length xs := b)) \<theta>"
    using hc by blast
  have h_all: "\<forall>b\<in>dom_of N. \<exists>\<theta>\<in>Th. holds N (\<gamma>(length xs := b)) \<theta>"
    using hc by blast
  have sub: "atom_type V M xs \<subseteq> atom_set V (length xs)" by (rule atom_type_subset)
  have h1: "holds N \<gamma> (atp_form V (length xs) (atom_type V M xs)) \<longleftrightarrow>
            atom_type V N ys = atom_type V M xs"
    by (rule holds_atp[OF assms sub l[symmetric] gv])
  have aty: "atom_type V N ys = atom_type V M xs" by (rule iffD1[OF h1 h_atp])
  have lg: "legal_pos V M N xs ys"
    using P(1,2,3) aty by (simp add: legal_pos_def)
  have v: "\<And>b. \<forall>i<length (ys @ [b]). (\<gamma>(length xs := b)) i = (ys @ [b]) ! i"
    by (rule ext_val[OF l P(4)])
  show ?case
  proof (rule ef_SucI[OF lg])
    fix a assume a: "a \<in> dom_of M"
    have th: "hint n V M (xs @ [a]) \<in> Th"
      unfolding Th_def by (rule image_eqI[OF _ a]) simp
    obtain b where b: "b \<in> dom_of N"
      and hb: "holds N (\<gamma>(length xs := b)) (hint n V M (xs @ [a]))"
      using h_ex th by blast
    have s1: "set (xs @ [a]) \<subseteq> dom_of M" using P(1) a by auto
    have s2: "set (ys @ [b]) \<subseteq> dom_of N" using P(2) b by auto
    have l2: "length (xs @ [a]) = length (ys @ [b])" using l by simp
    have "ef n V M N (xs @ [a]) (ys @ [b])"
      by (rule Suc.IH[OF s1 s2 l2 v hb])
    with b show "\<exists>b\<in>dom_of N. ef n V M N (xs @ [a]) (ys @ [b])" by blast
  next
    fix b assume b: "b \<in> dom_of N"
    obtain \<theta> where th: "\<theta> \<in> Th" and hb: "holds N (\<gamma>(length xs := b)) \<theta>"
      using h_all b by blast
    obtain a where a: "a \<in> dom_of M" and \<theta>: "\<theta> = hint n V M (xs @ [a])"
      using th unfolding Th_def by blast
    have s1: "set (xs @ [a]) \<subseteq> dom_of M" using P(1) a by auto
    have s2: "set (ys @ [b]) \<subseteq> dom_of N" using P(2) b by auto
    have l2: "length (xs @ [a]) = length (ys @ [b])" using l by simp
    have hb': "holds N (\<gamma>(length xs := b)) (hint n V M (xs @ [a]))"
      using hb \<theta> by simp
    have "ef n V M N (xs @ [a]) (ys @ [b])"
      by (rule Suc.IH[OF s1 s2 l2 v hb'])
    with a show "\<exists>a\<in>dom_of M. ef n V M N (xs @ [a]) (ys @ [b])" by blast
  qed
qed

subsection \<open>Fraisse's theorem\<close>

text \<open>
  If two structures agree on all relational sentences of quantifier depth at most @{text n}
  over a finite vocabulary @{text V}, then the duplicator wins the @{text n}-round game.
\<close>

theorem ef_equiv_if_sentences:
  assumes "finite V"
    and "\<And>\<phi>. qdepth \<phi> \<le> n \<Longrightarrow> is_relational \<phi> \<Longrightarrow> predicates_form \<phi> \<subseteq> V \<Longrightarrow> FV \<phi> = {} \<Longrightarrow>
          holds M \<beta> \<phi> \<longleftrightarrow> holds N \<gamma> \<phi>"
  shows "ef_equiv n V M N"
proof -
  have mem: "hint n V M [] \<in> HS n V 0"
    using hint_in_HS[of n V M "[]"] by simp
  have g: "good V 0 n (hint n V M [])" by (rule HS_good[OF assms(1) mem])
  then have d: "qdepth (hint n V M []) \<le> n" and r: "is_relational (hint n V M [])"
    and p: "predicates_form (hint n V M []) \<subseteq> V" and f: "FV (hint n V M []) = {}"
    by (auto simp: good_def)
  have h1: "holds M \<beta> (hint n V M [])"
    by (rule hint_true[OF assms(1)]) simp_all
  have h2: "holds N \<gamma> (hint n V M [])"
    by (rule iffD1[OF assms(2)[OF d r p f] h1])
  have "ef n V M N [] []"
    by (rule hint_ef[OF assms(1) _ _ _ _ h2]) simp_all
  then show ?thesis by (simp add: ef_equiv_def)
qed

theorem ef_equiv_iff_sentences:
  assumes "finite V"
  shows "ef_equiv n V M N \<longleftrightarrow>
    (\<forall>\<phi>. qdepth \<phi> \<le> n \<longrightarrow> is_relational \<phi> \<longrightarrow> predicates_form \<phi> \<subseteq> V \<longrightarrow> FV \<phi> = {} \<longrightarrow>
        (\<forall>\<beta> \<gamma>. holds M \<beta> \<phi> \<longleftrightarrow> holds N \<gamma> \<phi>))"
proof
  assume e: "ef_equiv n V M N"
  show "\<forall>\<phi>. qdepth \<phi> \<le> n \<longrightarrow> is_relational \<phi> \<longrightarrow> predicates_form \<phi> \<subseteq> V \<longrightarrow> FV \<phi> = {} \<longrightarrow>
        (\<forall>\<beta> \<gamma>. holds M \<beta> \<phi> \<longleftrightarrow> holds N \<gamma> \<phi>)"
  proof (intro allI impI)
    fix \<phi> \<beta> \<gamma>
    assume "qdepth \<phi> \<le> n" "is_relational \<phi>" "predicates_form \<phi> \<subseteq> V" "FV \<phi> = {}"
    then show "holds M \<beta> \<phi> \<longleftrightarrow> holds N \<gamma> \<phi>"
      by (rule ef_equiv_sound[OF e])
  qed
next
  assume H: "\<forall>\<phi>. qdepth \<phi> \<le> n \<longrightarrow> is_relational \<phi> \<longrightarrow> predicates_form \<phi> \<subseteq> V \<longrightarrow> FV \<phi> = {} \<longrightarrow>
        (\<forall>\<beta> \<gamma>. holds M \<beta> \<phi> \<longleftrightarrow> holds N \<gamma> \<phi>)"
  show "ef_equiv n V M N"
    by (rule ef_equiv_if_sentences[OF assms, where \<beta> = "\<lambda>_. undefined" and \<gamma> = "\<lambda>_. undefined"])
       (use H in blast)
qed

text \<open>
  Elementary equivalence for the relational fragment over a finite vocabulary: the structures
  are @{text n}-round equivalent for all @{text n} iff they satisfy the same relational
  sentences.
\<close>

theorem ef_equiv_all_iff_sentences:
  assumes "finite V"
  shows "(\<forall>n. ef_equiv n V M N) \<longleftrightarrow>
    (\<forall>\<phi>. is_relational \<phi> \<longrightarrow> predicates_form \<phi> \<subseteq> V \<longrightarrow> FV \<phi> = {} \<longrightarrow>
        (\<forall>\<beta> \<gamma>. holds M \<beta> \<phi> \<longleftrightarrow> holds N \<gamma> \<phi>))"
proof
  assume H: "\<forall>n. ef_equiv n V M N"
  show "\<forall>\<phi>. is_relational \<phi> \<longrightarrow> predicates_form \<phi> \<subseteq> V \<longrightarrow> FV \<phi> = {} \<longrightarrow>
        (\<forall>\<beta> \<gamma>. holds M \<beta> \<phi> \<longleftrightarrow> holds N \<gamma> \<phi>)"
  proof (intro allI impI)
    fix \<phi> \<beta> \<gamma>
    assume r: "is_relational \<phi>" and p: "predicates_form \<phi> \<subseteq> V" and f: "FV \<phi> = {}"
    have e: "ef_equiv (qdepth \<phi>) V M N" using H by blast
    show "holds M \<beta> \<phi> \<longleftrightarrow> holds N \<gamma> \<phi>"
      by (rule ef_equiv_sound[OF e order_refl r p f])
  qed
next
  assume H: "\<forall>\<phi>. is_relational \<phi> \<longrightarrow> predicates_form \<phi> \<subseteq> V \<longrightarrow> FV \<phi> = {} \<longrightarrow>
        (\<forall>\<beta> \<gamma>. holds M \<beta> \<phi> \<longleftrightarrow> holds N \<gamma> \<phi>)"
  show "\<forall>n. ef_equiv n V M N"
  proof
    fix n
    show "ef_equiv n V M N"
      unfolding ef_equiv_iff_sentences[OF assms] using H by blast
  qed
qed

end
