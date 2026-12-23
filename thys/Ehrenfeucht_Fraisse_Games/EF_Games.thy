theory EF_Games
  imports FOL_Compactness.FOL_Semantics
begin

section \<open>Ehrenfeucht-Fraisse games: definition and soundness\<close>

text \<open>
  We formalise Ehrenfeucht-Fraisse games on top of the first-order syntax and semantics of the
  AFP entry \<^verbatim>\<open>FOL_Compactness\<close>. That syntax has numbered predicates, numbered variables,
  and no equality atom; interpretations have non-empty domains.

  Design decisions:
  \<^item> The game is parametrised by a vocabulary @{text V}, a set of pairs (predicate, arity).
    This is needed for the converse direction (Fraisse's theorem), which fails for infinite
    vocabularies; soundness holds for every @{text V}.
  \<^item> A position is a pair of lists of elements (a ``tuple game''). Variable names do not occur in
    the game. Soundness is shown for formulas that reuse variable names.
  \<^item> Only the relational fragment is covered: atoms are applied to variables.
  \<^item> Equality is handled by reserving a predicate as identity (see @{text EF_Applications}).
\<close>

abbreviation dom_of :: "'m intrp \<Rightarrow> 'm set" where
  "dom_of M \<equiv> FOL_Semantics.dom M"

subsection \<open>Quantifier depth and the relational fragment\<close>

fun qdepth :: "form \<Rightarrow> nat" where
  "qdepth \<^bold>\<bottom> = 0"
| "qdepth (form.Atom p ts) = 0"
| "qdepth (\<phi> \<^bold>\<longrightarrow> \<psi>) = max (qdepth \<phi>) (qdepth \<psi>)"
| "qdepth (\<^bold>\<forall>x\<^bold>. \<phi>) = Suc (qdepth \<phi>)"

fun is_relational :: "form \<Rightarrow> bool" where
  "is_relational \<^bold>\<bottom> = True"
| "is_relational (form.Atom p ts) = (\<exists>xs. ts = map Var xs)"
| "is_relational (\<phi> \<^bold>\<longrightarrow> \<psi>) = (is_relational \<phi> \<and> is_relational \<psi>)"
| "is_relational (\<^bold>\<forall>x\<^bold>. \<phi>) = is_relational \<phi>"

lemma holds_Atom_vars:
  "holds M \<beta> (form.Atom p (map Var js)) \<longleftrightarrow> map \<beta> js \<in> intrp_rel M p"
  by (simp add: o_def)

lemma FV_Atom_vars: "FV (form.Atom p (map Var js)) = set js"
  by (induction js) simp_all

subsection \<open>Atomic types of tuples\<close>

definition atom_set :: "(nat \<times> nat) set \<Rightarrow> nat \<Rightarrow> (nat \<times> nat list) set" where
  "atom_set V k = {q. (fst q, length (snd q)) \<in> V \<and> set (snd q) \<subseteq> {..<k}}"

definition atom_type ::
  "(nat \<times> nat) set \<Rightarrow> 'm intrp \<Rightarrow> 'm list \<Rightarrow> (nat \<times> nat list) set" where
  "atom_type V M xs =
     {q \<in> atom_set V (length xs). map (nth xs) (snd q) \<in> intrp_rel M (fst q)}"

lemma mem_atom_type:
  "q \<in> atom_type V M xs \<longleftrightarrow>
     q \<in> atom_set V (length xs) \<and> map (nth xs) (snd q) \<in> intrp_rel M (fst q)"
  by (simp add: atom_type_def)

lemma atom_type_subset: "atom_type V M xs \<subseteq> atom_set V (length xs)"
  by (auto simp: atom_type_def)

lemma finite_atom_set:
  assumes "finite V"
  shows "finite (atom_set V k)"
proof -
  let ?B = "\<lambda>pm. (\<lambda>js. (fst pm, js)) ` {js. set js \<subseteq> {..<k} \<and> length js = snd pm}"
  have fB: "\<And>pm. finite (?B pm)"
    by (intro finite_imageI finite_lists_length_eq) simp
  have fU: "finite (\<Union>pm\<in>V. ?B pm)"
    by (rule finite_UN_I[OF assms fB])
  have sub: "atom_set V k \<subseteq> (\<Union>pm\<in>V. ?B pm)"
  proof
    fix q assume q: "q \<in> atom_set V k"
    then have q1: "(fst q, length (snd q)) \<in> V" and q2: "set (snd q) \<subseteq> {..<k}"
      by (simp_all add: atom_set_def)
    have "q \<in> ?B (fst q, length (snd q))"
      by (rule image_eqI[of _ _ "snd q"]) (use q2 in auto)
    with q1 show "q \<in> (\<Union>pm\<in>V. ?B pm)" by blast
  qed
  show ?thesis by (rule finite_subset[OF sub fU])
qed

lemma map_val_nth:
  assumes "\<forall>j\<in>set js. \<beta> j = xs ! \<rho> j"
  shows "map \<beta> js = map (nth xs) (map \<rho> js)"
proof -
  have "map \<beta> js = map (\<lambda>j. xs ! \<rho> j) js"
    using assms by (intro map_cong) auto
  also have "\<dots> = map (nth xs) (map \<rho> js)" by (simp add: o_def)
  finally show ?thesis .
qed

lemma atom_type_vars:
  assumes "(p, length js) \<in> V" and "\<forall>j\<in>set js. \<rho> j < length xs \<and> \<beta> j = xs ! \<rho> j"
  shows "(p, map \<rho> js) \<in> atom_type V M xs \<longleftrightarrow> map \<beta> js \<in> intrp_rel M p"
proof -
  have atm: "(p, map \<rho> js) \<in> atom_set V (length xs)"
    using assms unfolding atom_set_def by (auto simp: image_subset_iff)
  have mp: "map \<beta> js = map (nth xs) (map \<rho> js)"
    by (rule map_val_nth) (use assms(2) in blast)
  have h: "(p, map \<rho> js) \<in> atom_type V M xs \<longleftrightarrow> map (nth xs) (map \<rho> js) \<in> intrp_rel M p"
    using atm by (simp add: mem_atom_type)
  show ?thesis by (subst mp) (rule h)
qed

subsection \<open>The game\<close>

text \<open>
  A position @{text "(xs, ys)"} is legal when the tuples have equal length, lie in the domains,
  and satisfy the same atoms (over the vocabulary @{text V}) at all index tuples.
\<close>

definition legal_pos ::
  "(nat \<times> nat) set \<Rightarrow> 'm intrp \<Rightarrow> 'n intrp \<Rightarrow> 'm list \<Rightarrow> 'n list \<Rightarrow> bool" where
  "legal_pos V M N xs ys \<longleftrightarrow>
     length xs = length ys \<and> set xs \<subseteq> dom_of M \<and> set ys \<subseteq> dom_of N \<and>
     atom_type V M xs = atom_type V N ys"

text \<open>@{text "ef n V M N xs ys"}: the duplicator survives @{text n} rounds from position
  @{text "(xs, ys)"}.\<close>

primrec ef ::
  "nat \<Rightarrow> (nat \<times> nat) set \<Rightarrow> 'm intrp \<Rightarrow> 'n intrp \<Rightarrow> 'm list \<Rightarrow> 'n list \<Rightarrow> bool" where
  "ef 0 V M N xs ys = legal_pos V M N xs ys"
| "ef (Suc n) V M N xs ys =
     (legal_pos V M N xs ys \<and>
      (\<forall>a\<in>dom_of M. \<exists>b\<in>dom_of N. ef n V M N (xs @ [a]) (ys @ [b])) \<and>
      (\<forall>b\<in>dom_of N. \<exists>a\<in>dom_of M. ef n V M N (xs @ [a]) (ys @ [b])))"

definition ef_equiv :: "nat \<Rightarrow> (nat \<times> nat) set \<Rightarrow> 'm intrp \<Rightarrow> 'n intrp \<Rightarrow> bool" where
  "ef_equiv n V M N \<longleftrightarrow> ef n V M N [] []"

subsection \<open>Basic facts\<close>

lemma ef_legal: "ef n V M N xs ys \<Longrightarrow> legal_pos V M N xs ys"
  by (cases n) auto

lemma ef_length: "ef n V M N xs ys \<Longrightarrow> length xs = length ys"
  by (drule ef_legal) (simp add: legal_pos_def)

lemma ef_Suc_fwd:
  assumes "ef (Suc n) V M N xs ys" and "a \<in> dom_of M"
  shows "\<exists>b\<in>dom_of N. ef n V M N (xs @ [a]) (ys @ [b])"
  using assms unfolding ef.simps(2) by blast

lemma ef_Suc_bwd:
  assumes "ef (Suc n) V M N xs ys" and "b \<in> dom_of N"
  shows "\<exists>a\<in>dom_of M. ef n V M N (xs @ [a]) (ys @ [b])"
  using assms unfolding ef.simps(2) by blast

lemma ef_SucI:
  assumes "legal_pos V M N xs ys"
    and "\<And>a. a \<in> dom_of M \<Longrightarrow> \<exists>b\<in>dom_of N. ef n V M N (xs @ [a]) (ys @ [b])"
    and "\<And>b. b \<in> dom_of N \<Longrightarrow> \<exists>a\<in>dom_of M. ef n V M N (xs @ [a]) (ys @ [b])"
  shows "ef (Suc n) V M N xs ys"
proof -
  have f: "\<forall>a\<in>dom_of M. \<exists>b\<in>dom_of N. ef n V M N (xs @ [a]) (ys @ [b])"
    using assms(2) by blast
  have g: "\<forall>b\<in>dom_of N. \<exists>a\<in>dom_of M. ef n V M N (xs @ [a]) (ys @ [b])"
    using assms(3) by blast
  show ?thesis unfolding ef.simps(2) using assms(1) f g by blast
qed

lemma ef_Suc_imp: "ef (Suc n) V M N xs ys \<Longrightarrow> ef n V M N xs ys"
proof (induction n arbitrary: xs ys)
  case 0
  have "legal_pos V M N xs ys" by (rule ef_legal[OF "0.prems"])
  then show ?case by simp
next
  case (Suc n)
  have lg: "legal_pos V M N xs ys" by (rule ef_legal[OF Suc.prems])
  show ?case
  proof (rule ef_SucI[OF lg])
    fix a assume a: "a \<in> dom_of M"
    obtain b where b: "b \<in> dom_of N" and h: "ef (Suc n) V M N (xs @ [a]) (ys @ [b])"
      using ef_Suc_fwd[OF Suc.prems a] by blast
    from Suc.IH[OF h] b show "\<exists>b\<in>dom_of N. ef n V M N (xs @ [a]) (ys @ [b])" by blast
  next
    fix b assume b: "b \<in> dom_of N"
    obtain a where a: "a \<in> dom_of M" and h: "ef (Suc n) V M N (xs @ [a]) (ys @ [b])"
      using ef_Suc_bwd[OF Suc.prems b] by blast
    from Suc.IH[OF h] a show "\<exists>a\<in>dom_of M. ef n V M N (xs @ [a]) (ys @ [b])" by blast
  qed
qed

lemma ef_mono_add: "ef (m + k) V M N xs ys \<Longrightarrow> ef m V M N xs ys"
proof (induction k)
  case 0
  then show ?case by simp
next
  case (Suc k)
  have "ef (Suc (m + k)) V M N xs ys" using Suc.prems by simp
  then have "ef (m + k) V M N xs ys" by (rule ef_Suc_imp)
  then show ?case by (rule Suc.IH)
qed

lemma ef_mono:
  assumes "ef n V M N xs ys" and "m \<le> n"
  shows "ef m V M N xs ys"
proof -
  obtain k where "n = m + k" using assms(2) by (auto simp: le_iff_add)
  then have "ef (m + k) V M N xs ys" using assms(1) by simp
  then show ?thesis by (rule ef_mono_add)
qed

lemma ef_equiv_mono: "ef_equiv n V M N \<Longrightarrow> m \<le> n \<Longrightarrow> ef_equiv m V M N"
  unfolding ef_equiv_def by (rule ef_mono)

subsection \<open>Reflexivity, symmetry, transitivity\<close>

lemma ef_refl:
  "set xs \<subseteq> dom_of M \<Longrightarrow> ef n V M M xs xs"
proof (induction n arbitrary: xs)
  case 0
  then show ?case by (simp add: legal_pos_def)
next
  case (Suc n)
  have lg: "legal_pos V M M xs xs" using Suc.prems by (simp add: legal_pos_def)
  show ?case
  proof (rule ef_SucI[OF lg])
    fix a assume a: "a \<in> dom_of M"
    have "set (xs @ [a]) \<subseteq> dom_of M" using Suc.prems a by auto
    then have "ef n V M M (xs @ [a]) (xs @ [a])" by (rule Suc.IH)
    with a show "\<exists>b\<in>dom_of M. ef n V M M (xs @ [a]) (xs @ [b])" by blast
  next
    fix b assume b: "b \<in> dom_of M"
    have "set (xs @ [b]) \<subseteq> dom_of M" using Suc.prems b by auto
    then have "ef n V M M (xs @ [b]) (xs @ [b])" by (rule Suc.IH)
    with b show "\<exists>a\<in>dom_of M. ef n V M M (xs @ [a]) (xs @ [b])" by blast
  qed
qed

lemma ef_sym: "ef n V M N xs ys \<Longrightarrow> ef n V N M ys xs"
proof (induction n arbitrary: xs ys)
  case 0
  then show ?case by (auto simp: legal_pos_def)
next
  case (Suc n)
  have lg: "legal_pos V N M ys xs"
    using ef_legal[OF Suc.prems] by (auto simp: legal_pos_def)
  show ?case
  proof (rule ef_SucI[OF lg])
    fix a assume a: "a \<in> dom_of N"
    obtain b where b: "b \<in> dom_of M" and h: "ef n V M N (xs @ [b]) (ys @ [a])"
      using ef_Suc_bwd[OF Suc.prems a] by blast
    from Suc.IH[OF h] b show "\<exists>b\<in>dom_of M. ef n V N M (ys @ [a]) (xs @ [b])" by blast
  next
    fix b assume b: "b \<in> dom_of M"
    obtain a where a: "a \<in> dom_of N" and h: "ef n V M N (xs @ [b]) (ys @ [a])"
      using ef_Suc_fwd[OF Suc.prems b] by blast
    from Suc.IH[OF h] a show "\<exists>a\<in>dom_of N. ef n V N M (ys @ [a]) (xs @ [b])" by blast
  qed
qed

lemma ef_trans:
  "ef n V M N xs ys \<Longrightarrow> ef n V N P ys zs \<Longrightarrow> ef n V M P xs zs"
proof (induction n arbitrary: xs ys zs)
  case 0
  then show ?case by (auto simp: legal_pos_def)
next
  case (Suc n)
  have l1: "legal_pos V M N xs ys" by (rule ef_legal[OF Suc.prems(1)])
  have l2: "legal_pos V N P ys zs" by (rule ef_legal[OF Suc.prems(2)])
  have lg: "legal_pos V M P xs zs" using l1 l2 unfolding legal_pos_def by auto
  show ?case
  proof (rule ef_SucI[OF lg])
    fix a assume a: "a \<in> dom_of M"
    obtain b where b: "b \<in> dom_of N" and h1: "ef n V M N (xs @ [a]) (ys @ [b])"
      using ef_Suc_fwd[OF Suc.prems(1) a] by blast
    obtain c where c: "c \<in> dom_of P" and h2: "ef n V N P (ys @ [b]) (zs @ [c])"
      using ef_Suc_fwd[OF Suc.prems(2) b] by blast
    from Suc.IH[OF h1 h2] c show "\<exists>c\<in>dom_of P. ef n V M P (xs @ [a]) (zs @ [c])" by blast
  next
    fix c assume c: "c \<in> dom_of P"
    obtain b where b: "b \<in> dom_of N" and h2: "ef n V N P (ys @ [b]) (zs @ [c])"
      using ef_Suc_bwd[OF Suc.prems(2) c] by blast
    obtain a where a: "a \<in> dom_of M" and h1: "ef n V M N (xs @ [a]) (ys @ [b])"
      using ef_Suc_bwd[OF Suc.prems(1) b] by blast
    from Suc.IH[OF h1 h2] a show "\<exists>a\<in>dom_of M. ef n V M P (xs @ [a]) (zs @ [c])" by blast
  qed
qed

subsection \<open>Soundness: the Ehrenfeucht-Fraisse method\<close>

text \<open>
  Variables are linked to tuple positions by a map @{text \<rho>} from variable names to indices.
  Re-quantifying a variable simply points @{text \<rho>} at the newly added position, so formulas
  that reuse variable names are covered.
\<close>

lemma val_ext:
  assumes "length ys = length xs"
    and "\<forall>z\<in>FV (\<^bold>\<forall>x\<^bold>. \<phi>). \<rho> z < length xs \<and> \<beta> z = xs ! \<rho> z \<and> \<gamma> z = ys ! \<rho> z"
  shows "\<forall>z\<in>FV \<phi>. (\<rho>(x := length xs)) z < length (xs @ [a]) \<and>
           (\<beta>(x := a)) z = (xs @ [a]) ! ((\<rho>(x := length xs)) z) \<and>
           (\<gamma>(x := b)) z = (ys @ [b]) ! ((\<rho>(x := length xs)) z)"
proof
  fix z assume zF: "z \<in> FV \<phi>"
  show "(\<rho>(x := length xs)) z < length (xs @ [a]) \<and>
           (\<beta>(x := a)) z = (xs @ [a]) ! ((\<rho>(x := length xs)) z) \<and>
           (\<gamma>(x := b)) z = (ys @ [b]) ! ((\<rho>(x := length xs)) z)"
  proof (cases "z = x")
    case True
    then show ?thesis using assms(1) by (simp add: nth_append)
  next
    case False
    then have zin: "z \<in> FV (\<^bold>\<forall>x\<^bold>. \<phi>)" using zF by simp
    with assms(2) have h: "\<rho> z < length xs \<and> \<beta> z = xs ! \<rho> z \<and> \<gamma> z = ys ! \<rho> z" by blast
    then show ?thesis using False assms(1) by (simp add: nth_append)
  qed
qed

theorem ef_sound:
  assumes "ef n V M N xs ys" and "qdepth \<phi> \<le> n" and "is_relational \<phi>"
    and "predicates_form \<phi> \<subseteq> V"
    and "\<forall>x\<in>FV \<phi>. \<rho> x < length xs \<and> \<beta> x = xs ! \<rho> x \<and> \<gamma> x = ys ! \<rho> x"
  shows "holds M \<beta> \<phi> \<longleftrightarrow> holds N \<gamma> \<phi>"
  using assms
proof (induction \<phi> arbitrary: n xs ys \<rho> \<beta> \<gamma>)
  case Bot
  then show ?case by simp
next
  case (Atom p ts)
  have "\<exists>js. ts = map Var js" using Atom.prems(3) by simp
  then obtain js where ts: "ts = map Var js" by blast
  have fv: "FV (form.Atom p ts) = set js" by (simp add: ts FV_Atom_vars)
  have vj: "\<forall>j\<in>set js. \<rho> j < length xs \<and> \<beta> j = xs ! \<rho> j \<and> \<gamma> j = ys ! \<rho> j"
  proof
    fix j assume j: "j \<in> set js"
    have jF: "j \<in> FV (form.Atom p ts)" by (rule subsetD[OF equalityD2[OF fv] j])
    show "\<rho> j < length xs \<and> \<beta> j = xs ! \<rho> j \<and> \<gamma> j = ys ! \<rho> j"
      by (rule bspec[OF Atom.prems(5) jF])
  qed
  have pV: "(p, length js) \<in> V" using Atom.prems(4) by (simp add: ts)
  have lg: "atom_type V M xs = atom_type V N ys"
    using ef_legal[OF Atom.prems(1)] unfolding legal_pos_def by blast
  have ly: "length ys = length xs" using ef_length[OF Atom.prems(1)] by simp
  have e1: "(p, map \<rho> js) \<in> atom_type V M xs \<longleftrightarrow> map \<beta> js \<in> intrp_rel M p"
    by (rule atom_type_vars[OF pV]) (use vj in auto)
  have e2: "(p, map \<rho> js) \<in> atom_type V N ys \<longleftrightarrow> map \<gamma> js \<in> intrp_rel N p"
    by (rule atom_type_vars[OF pV]) (use vj ly in auto)
  have h1: "holds M \<beta> (form.Atom p ts) \<longleftrightarrow> map \<beta> js \<in> intrp_rel M p"
    unfolding ts by (rule holds_Atom_vars)
  have h2: "holds N \<gamma> (form.Atom p ts) \<longleftrightarrow> map \<gamma> js \<in> intrp_rel N p"
    unfolding ts by (rule holds_Atom_vars)
  have m1: "holds M \<beta> (form.Atom p ts) \<longleftrightarrow> (p, map \<rho> js) \<in> atom_type V M xs"
    using h1 e1 by blast
  have m2: "holds N \<gamma> (form.Atom p ts) \<longleftrightarrow> (p, map \<rho> js) \<in> atom_type V N ys"
    using h2 e2 by blast
  show ?case using m1 m2 lg by metis
next
  case (Implies \<phi> \<psi>)
  have d1: "qdepth \<phi> \<le> n" and d2: "qdepth \<psi> \<le> n"
    using Implies.prems(2) by (simp_all add: max.bounded_iff)
  have r1: "is_relational \<phi>" and r2: "is_relational \<psi>"
    using Implies.prems(3) by simp_all
  have p1: "predicates_form \<phi> \<subseteq> V" and p2: "predicates_form \<psi> \<subseteq> V"
    using Implies.prems(4) by simp_all
  have c1: "\<forall>x\<in>FV \<phi>. \<rho> x < length xs \<and> \<beta> x = xs ! \<rho> x \<and> \<gamma> x = ys ! \<rho> x"
    using Implies.prems(5) by auto
  have c2: "\<forall>x\<in>FV \<psi>. \<rho> x < length xs \<and> \<beta> x = xs ! \<rho> x \<and> \<gamma> x = ys ! \<rho> x"
    using Implies.prems(5) by auto
  have e1: "holds M \<beta> \<phi> \<longleftrightarrow> holds N \<gamma> \<phi>"
    by (rule Implies.IH(1)[OF Implies.prems(1) d1 r1 p1 c1])
  have e2: "holds M \<beta> \<psi> \<longleftrightarrow> holds N \<gamma> \<psi>"
    by (rule Implies.IH(2)[OF Implies.prems(1) d2 r2 p2 c2])
  show ?case using e1 e2 by simp
next
  case (Forall x \<phi>)
  have dq: "Suc (qdepth \<phi>) \<le> n" using Forall.prems(2) by simp
  obtain m where nm: "n = Suc m" using Suc_le_D[OF dq] by blast
  have dm: "qdepth \<phi> \<le> m" using dq nm by simp
  have rl: "is_relational \<phi>" using Forall.prems(3) by simp
  have pv: "predicates_form \<phi> \<subseteq> V" using Forall.prems(4) by simp
  have efS: "ef (Suc m) V M N xs ys" using Forall.prems(1) nm by simp
  have ly: "length ys = length xs" using ef_length[OF Forall.prems(1)] by simp
  have key: "\<And>a b. ef m V M N (xs @ [a]) (ys @ [b]) \<Longrightarrow>
      holds M (\<beta>(x := a)) \<phi> \<longleftrightarrow> holds N (\<gamma>(x := b)) \<phi>"
  proof -
    fix a b
    assume h: "ef m V M N (xs @ [a]) (ys @ [b])"
    have c: "\<forall>z\<in>FV \<phi>. (\<rho>(x := length xs)) z < length (xs @ [a]) \<and>
           (\<beta>(x := a)) z = (xs @ [a]) ! ((\<rho>(x := length xs)) z) \<and>
           (\<gamma>(x := b)) z = (ys @ [b]) ! ((\<rho>(x := length xs)) z)"
      by (rule val_ext[OF ly Forall.prems(5)])
    show "holds M (\<beta>(x := a)) \<phi> \<longleftrightarrow> holds N (\<gamma>(x := b)) \<phi>"
      by (rule Forall.IH[OF h dm rl pv c])
  qed
  have "(\<forall>a\<in>dom_of M. holds M (\<beta>(x := a)) \<phi>) \<longleftrightarrow> (\<forall>b\<in>dom_of N. holds N (\<gamma>(x := b)) \<phi>)"
  proof
    assume H: "\<forall>a\<in>dom_of M. holds M (\<beta>(x := a)) \<phi>"
    show "\<forall>b\<in>dom_of N. holds N (\<gamma>(x := b)) \<phi>"
    proof
      fix b assume hb: "b \<in> dom_of N"
      obtain a where ha: "a \<in> dom_of M" and hef: "ef m V M N (xs @ [a]) (ys @ [b])"
        using ef_Suc_bwd[OF efS hb] by blast
      from key[OF hef] H ha show "holds N (\<gamma>(x := b)) \<phi>" by blast
    qed
  next
    assume H: "\<forall>b\<in>dom_of N. holds N (\<gamma>(x := b)) \<phi>"
    show "\<forall>a\<in>dom_of M. holds M (\<beta>(x := a)) \<phi>"
    proof
      fix a assume ha: "a \<in> dom_of M"
      obtain b where hb: "b \<in> dom_of N" and hef: "ef m V M N (xs @ [a]) (ys @ [b])"
        using ef_Suc_fwd[OF efS ha] by blast
      from key[OF hef] H hb show "holds M (\<beta>(x := a)) \<phi>" by blast
    qed
  qed
  then show ?case by simp
qed

corollary ef_equiv_sound:
  assumes "ef_equiv n V M N" and "qdepth \<phi> \<le> n" and "is_relational \<phi>"
    and "predicates_form \<phi> \<subseteq> V" and "FV \<phi> = {}"
  shows "holds M \<beta> \<phi> \<longleftrightarrow> holds N \<gamma> \<phi>"
proof -
  have e: "ef n V M N [] []" using assms(1) by (simp add: ef_equiv_def)
  show ?thesis
    by (rule ef_sound[OF e assms(2) assms(3) assms(4), where \<rho> = "\<lambda>_. 0"]) (simp add: assms(5))
qed

end
