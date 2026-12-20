section \<open>Inherent ambiguity of $\{a^i b^j c^k \mid i=j \lor j=k\}$\<close>

theory Inherent_Ambiguity_Ogden
imports Ogden_Tree
begin

(* TODO Move to CFG session (?)
   Ideally in List with bundle, but abbreviations cannot be bundled :( *)
abbreviation Cons_power :: "'a \<Rightarrow> nat \<Rightarrow> 'a list" (infixl "#^" 70) where
"a #^ n \<equiv> replicate n a"

text \<open>
  The target language \<open>L = {a\<^sup>ib\<^sup>jc\<^sup>k | i = j \<or> j = k}\<close> is the classic inherently ambiguous
  context-free language (Ogden). We prove: no \<^emph>\<open>unambiguous\<close> grammar generates \<open>L\<close>.

  The toolkit: \<open>Ogden_Tree.Ogden_extract_tree\<close> (arbitrary-grammar marked Ogden
  extraction) composed with \<open>Ogden_Tree.pump_sub_pt\<close> turns a marked word into pumped parse trees
  with tracked \<open>fringe_span\<close>s, and \<open>Parse_Tree.ambiguous_if_not_laminar\<close> turns two parse trees of one word
  whose pumped \<open>fringe_span\<close>s overlap incomparably into a proof of \<open>\<not> unambiguous\<close>.

  This theory sets up the alphabet, the language, and the word-combinatorics needed, and then carries
  out the combining argument in \<open>L_inherently_ambiguous\<close>.
\<close>


subsection \<open>Alphabet and language\<close>

datatype letter = A | B | C

definition abcword :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> letter list" where
"abcword i j k = A#^i @ B#^j @ C#^k"

definition L :: "letter list set" where
"L = {abcword i j k | i j k. i = j \<or> j = k}"

text \<open>Letter counts of an \<open>abcword\<close> recover its three exponents, so the representation is unique.\<close>

lemma count_abcword[simp]:
  "count_list (abcword i j k) A = i"
  "count_list (abcword i j k) B = j"
  "count_list (abcword i j k) C = k"
  by (auto simp: abcword_def)

lemma abcword_inj: "abcword i j k = abcword i' j' k' \<Longrightarrow> i = i' \<and> j = j' \<and> k = k'"
  by (metis count_abcword)

lemma length_abcword[simp]: "length (abcword i j k) = i + j + k"
  by (simp add: abcword_def)

lemma in_L_iff: "w \<in> L \<longleftrightarrow> (\<exists>i j k. w = abcword i j k \<and> (i = j \<or> j = k))"
  by (auto simp: L_def)

lemma abcword_in_L_iff: "abcword i j k \<in> L \<longleftrightarrow> i = j \<or> j = k"
  by (auto simp: in_L_iff dest: abcword_inj)


subsection \<open>Words of \<open>L\<close> are sorted; squares inside them are uniform\<close>

text \<open>Order the alphabet \<open>A < B < C\<close>, so that being an \<open>abcword\<close> is exactly being \<open>sorted\<close>.\<close>

fun rank :: "letter \<Rightarrow> nat" where
"rank A = 0" | "rank B = Suc 0" | "rank C = Suc (Suc 0)"

lemma rank_inj: "rank x = rank y \<Longrightarrow> x = y"
  by (cases x; cases y) simp_all

instantiation letter :: linorder
begin

definition less_eq_letter :: "letter \<Rightarrow> letter \<Rightarrow> bool" where
"less_eq_letter x y \<longleftrightarrow> rank x \<le> rank y"

definition less_letter :: "letter \<Rightarrow> letter \<Rightarrow> bool" where
"less_letter x y \<longleftrightarrow> rank x < rank y"

instance
  by intro_classes (auto simp: less_eq_letter_def less_letter_def dest: rank_inj)

end

lemma abcword_sorted: "sorted (abcword i j k)"
  by (auto simp: abcword_def sorted_append less_eq_letter_def)

lemma L_sorted: "w \<in> L \<Longrightarrow> sorted w"
  using abcword_sorted by (auto simp: in_L_iff)

text \<open>A sorted square \<open>ys @ ys\<close> has all its letters equal.\<close>

lemma sorted_square_uniform:
  assumes "sorted (ys @ ys)" "a \<in> set ys" "b \<in> set ys"
  shows "a = b"
proof -
  from assms(1) have "\<forall>x\<in>set ys. \<forall>y\<in>set ys. x \<le> y" by (auto simp: sorted_append)
  thus ?thesis using assms(2,3) by (meson antisym)
qed


text \<open>Hence a block that occurs squared inside a word of \<open>L\<close> is uniform (all one letter).\<close>

lemma sorted_factor_uniform:
  assumes "sorted (u @ ys @ ys @ v)" "a \<in> set ys" "b \<in> set ys"
  shows "a = b"
proof -
  have "sorted (ys @ ys)" using assms(1) by (auto simp: sorted_append)
  thus ?thesis using sorted_square_uniform assms(2,3) by blast
qed

lemma L_pump_uniform:
  assumes "u @ ys ^^ 2 @ m @ zs ^^ 2 @ v \<in> L"
  shows "(\<forall>a\<in>set ys. \<forall>b\<in>set ys. a = b)" and "(\<forall>a\<in>set zs. \<forall>b\<in>set zs. a = b)"
proof -
  have srt: "sorted (u @ (ys @ ys) @ (m @ (zs @ zs) @ v))"
    using L_sorted[OF assms] by (simp)
  show "\<forall>a\<in>set ys. \<forall>b\<in>set ys. a = b"
    using srt sorted_factor_uniform by (metis append.assoc)
  show "\<forall>a\<in>set zs. \<forall>b\<in>set zs. a = b"
    using srt sorted_factor_uniform by (metis append.assoc)
qed


subsection \<open>Forcing the pump shape\<close>

text \<open>Two affine functions of \<open>i\<close> that agree at two different points are the same function.\<close>

lemma affine_two_points:
  fixes e e' d d' :: nat
  assumes "e + i*d = e' + i*d'" and "e + j*d = e' + j*d'" and "i \<noteq> j"
  shows "e = e' \<and> d = d'"
by (metis Nat.diff_cancel assms(1,2,3) diff_add_inverse2 diff_diff_cancel diff_is_0_eq
      left_diff_distrib' mult_cancel_left)

text \<open>An arithmetic core: three affine functions of \<open>i\<close>, two of which agree at every \<open>i\<close>. If neither
  pair involving the third one agrees identically, then the remaining pair does. (By
  @{thm[source] affine_two_points} each pair that does \<^emph>\<open>not\<close> agree identically agrees at no more
  than one point; three such pairs cannot cover the four points \<open>i = 0, 1, 2, 3\<close>.)\<close>

lemma affine_identity:
  fixes e1 e2 e3 d1 d2 d3 :: nat
  assumes disj: "\<And>i. e1 + i*d1 = e2 + i*d2 \<or> e1 + i*d1 = e3 + i*d3 \<or> e2 + i*d2 = e3 + i*d3"
    and n13: "\<not> (e1 = e3 \<and> d1 = d3)" and n23: "\<not> (e2 = e3 \<and> d2 = d3)"
  shows "e1 = e2 \<and> d1 = d2"
proof (rule ccontr)
  assume n12: "\<not> (e1 = e2 \<and> d1 = d2)"
  have u12: "x = y" if "e1 + x*d1 = e2 + x*d2" "e1 + y*d1 = e2 + y*d2" for x y
    using affine_two_points n12 that by blast
  have u13: "x = y" if "e1 + x*d1 = e3 + x*d3" "e1 + y*d1 = e3 + y*d3" for x y
    using affine_two_points n13 that by blast
  have u23: "x = y" if "e2 + x*d2 = e3 + x*d3" "e2 + y*d2 = e3 + y*d3" for x y
    using affine_two_points n23 that by blast
  have ne: "(0::nat) \<noteq> 1" "(0::nat) \<noteq> 2" "(0::nat) \<noteq> 3" "(1::nat) \<noteq> 2" "(1::nat) \<noteq> 3" "(2::nat) \<noteq> 3"
    by simp_all
  show False using disj[of 0] disj[of 1] disj[of 2] disj[of 3] u12 u13 u23 ne by blast
qed

text \<open>A list all of whose elements are equal is a \<open>replicate\<close>.\<close>

text \<open>The combinatorial core of the pump shape, for an arbitrary linear order: if \<open>vs\<close> and \<open>xs\<close> are
  uniform blocks with every element of \<open>vs\<close> below every element of \<open>xs\<close>, if they contain as many
  \<open>l1\<close>s as \<open>l2\<close>s in total, and if they contain at least one letter from \<open>{l1, l2}\<close> at all, then
  \<open>vs = l1#^s\<close> and \<open>xs = l2#^s\<close> for one and the same \<open>s > 0\<close>. Sortedness is only
  needed to rule out the ``swapped'' shape \<open>vs = l2 \<dots>\<close>, \<open>xs = l1 \<dots>\<close>.\<close>

lemma uniform_pair_shape:
  fixes l1 l2 :: "'a::linorder"
  assumes le: "\<And>a b. a \<in> set vs \<Longrightarrow> b \<in> set xs \<Longrightarrow> a \<le> b"
    and unifv: "\<forall>a\<in>set vs. \<forall>b\<in>set vs. a = b" and unifx: "\<forall>a\<in>set xs. \<forall>b\<in>set xs. a = b"
    and lt: "l1 < l2"
    and cnt: "count_list (vs @ xs) l1 = count_list (vs @ xs) l2"
    and marked: "0 < count_list (vs @ xs) l1 + count_list (vs @ xs) l2"
  shows "\<exists>s. 0 < s \<and> vs = l1 #^ s \<and> xs = l2 #^ s"
proof -
  have ne: "l1 \<noteq> l2" using lt by auto
  obtain p lv where v: "vs = lv #^ p" by (metis replicate_length_same unifv)
  obtain q lx where x: "xs = lx #^ q" by (metis replicate_length_same unifx)
  have c1: "0 < count_list (vs @ xs) l1" and c2: "0 < count_list (vs @ xs) l2"
    using cnt marked by linarith+
  have d1: "(l1 = lv \<and> 0 < p) \<or> (l1 = lx \<and> 0 < q)" using c1 by (simp add: v x split: if_splits)
  have d2: "(l2 = lv \<and> 0 < p) \<or> (l2 = lx \<and> 0 < q)" using c2 by (simp add: v x split: if_splits)
  have nle: "\<not> (l2 = lv \<and> 0 < p \<and> l1 = lx \<and> 0 < q)"
  proof
    assume a: "l2 = lv \<and> 0 < p \<and> l1 = lx \<and> 0 < q"
    hence "lv \<in> set vs" and "lx \<in> set xs" using v x by simp_all
    hence "l2 \<le> l1" using le a by auto
    thus False using lt by simp
  qed
  have key: "l1 = lv \<and> l2 = lx \<and> 0 < p" using d1 d2 nle ne by auto
  have "p = q" using cnt key ne by (simp add: v x)
  thus ?thesis using key v x by auto
qed

text \<open>The pump shape, once and for all. The two instances below only differ in which pair of
  adjacent letters \<open>l1 < l2\<close> is pumped; the third letter \<open>l3\<close> is the ``odd'' one, occurring a
  different number of times in the base word \<open>pv @ vv @ wv @ xv @ postv\<close> than \<open>l1\<close> and \<open>l2\<close> do (they
  occur equally often). For such a base word, any pump all of whose iterates stay in \<open>L\<close> and whose
  \<open>vv xv\<close> touches the pair \<open>{l1, l2}\<close> must be \<open>vv = l1#^s\<close>, \<open>xv = l2#^s\<close> with
  \<open>s > 0\<close>.\<close>

lemma pump_shape:
  fixes l1 l2 l3 :: letter
  assumes abc: "{l1, l2, l3} = {A, B, C}" and lt: "l1 < l2"
    and eq12: "count_list (pv @ vv @ wv @ xv @ postv) l1 = count_list (pv @ vv @ wv @ xv @ postv) l2"
    and ne3: "count_list (pv @ vv @ wv @ xv @ postv) l3 \<noteq> count_list (pv @ vv @ wv @ xv @ postv) l1"
    and pumps: "\<And>i. pv @ vv ^^ i @ wv @ xv ^^ i @ postv \<in> L"
    and marked: "0 < count_list (vv @ xv) l1 + count_list (vv @ xv) l2"
  shows "\<exists>s. 0 < s \<and> vv = l1#^s \<and> xv = l2#^s"
proof -
  let ?wd = "\<lambda>i. pv @ vv ^^ i @ wv @ xv ^^ i @ postv"
  define e where "e = (\<lambda>l. count_list pv l + count_list wv l + count_list postv l)"
  define d where "d = (\<lambda>l. count_list vv l + count_list xv l)"
  have base_cnt: "count_list (pv @ vv @ wv @ xv @ postv) l = e l + d l" for l
    by (simp add: e_def d_def algebra_simps)
  \<comment> \<open>membership in \<open>L\<close> equates two of the three counts, i.e. one of the three pairs\<close>
  have disj: "(e l1 + i * d l1 = e l2 + i * d l2) \<or> (e l1 + i * d l1 = e l3 + i * d l3) \<or>
              (e l2 + i * d l2 = e l3 + i * d l3)" for i
  proof -
    have "count_list (?wd i) A = count_list (?wd i) B \<or> count_list (?wd i) B = count_list (?wd i) C"
      using pumps[of i] by (metis count_abcword in_L_iff)
    hence "count_list (?wd i) l1 = count_list (?wd i) l2 \<or>
           count_list (?wd i) l1 = count_list (?wd i) l3 \<or>
           count_list (?wd i) l2 = count_list (?wd i) l3"
      using abc by (cases l1; cases l2; cases l3) auto
    thus ?thesis by (simp add: e_def d_def count_list_pow_list algebra_simps)
  qed
  \<comment> \<open>neither pair involving \<open>l3\<close> can hold identically: it already fails at \<open>i = 1\<close>\<close>
  have n13: "\<not> (e l1 = e l3 \<and> d l1 = d l3)" using ne3 base_cnt by metis
  have n23: "\<not> (e l2 = e l3 \<and> d l2 = d l3)" using ne3 eq12 base_cnt by metis
  have "d l1 = d l2" using affine_identity[OF disj n13 n23] by simp
  hence cnt12: "count_list (vv @ xv) l1 = count_list (vv @ xv) l2" by (simp add: d_def)
  \<comment> \<open>the pumped blocks are uniform, and \<open>vv\<close> precedes \<open>xv\<close> in the sorted base word\<close>
  note unif = L_pump_uniform[OF pumps[of 2]]
  have le: "a \<le> b" if "a \<in> set vv" "b \<in> set xv" for a b
  proof -
    have "sorted ((pv @ vv @ wv) @ (xv @ postv))" using L_sorted[OF pumps[of 1]] by simp
    thus ?thesis using that by (auto simp: sorted_append)
  qed
  show ?thesis by (rule uniform_pair_shape[OF le unif(1) unif(2) lt cnt12 marked])
qed


subsection \<open>Bridging the tree pumping to the letter level\<close>

text \<open>Mark exactly the \<open>l\<close>-positions of a word. Then \<open>mcount\<close> of the marking counts the \<open>l\<close>s, and
  the \<open>marks_pos\<close> slice under an address counts the \<open>l\<close>s in the corresponding slice of the word.\<close>

lemma mcount_marks: "mcount (map (\<lambda>x. x = l) zs) = count_list zs l"
  by (induction zs) auto

lemma mcount_marks_pos_marks:
  "mcount (marks_pos t (map (\<lambda>x. x = l) z) p)
   = count_list (take (length (fringe (sub_pt t p))) (drop (fringe_beg t p) z)) l"
proof -
  have "marks_pos t (map (\<lambda>x. x = l) z) p
      = map (\<lambda>x. x = l) (take (length (fringe (sub_pt t p))) (drop (fringe_beg t p) z))"
    unfolding marks_pos_def by (simp add: take_map drop_map)
  thus ?thesis by (metis mcount_marks)
qed

lemma map_Tm_split5: "map Tm z = a @ b @ c @ d @ e \<Longrightarrow>
  \<exists>za zb zc zd ze. z = za @ zb @ zc @ zd @ ze
    \<and> a = map Tm za \<and> b = map Tm zb \<and> c = map Tm zc \<and> d = map Tm zd \<and> e = map Tm ze"
by(force simp:append_eq_iffs)

text \<open>A \<open>sub_pt\<close>'s fringe is exactly the slice of the whole fringe between \<open>fringe_beg\<close> and \<open>fringe_end\<close> — the
  fact that aligns the \<open>marks_pos\<close>/letter slices with the \<open>pump_pt\<close> pieces.\<close>

lemma fringe_sub_pt_slice:
  assumes "pu \<in> Pos_pt t"
  shows "fringe (sub_pt t pu)
       = take (length (fringe (sub_pt t pu))) (drop (fringe_beg t pu) (fringe t))"
proof -
  from fringe_subst_pt[OF assms] obtain pre post where
    ft: "fringe t = pre @ fringe (sub_pt t pu) @ post" and lp: "length pre = fringe_beg t pu" by blast
  have "drop (fringe_beg t pu) (fringe t) = fringe (sub_pt t pu) @ post"
    using ft by (simp add: lp[symmetric])
  thus ?thesis by simp
qed


subsection \<open>The two pump families\<close>

text \<open>The pump family, once and for all. Fix a grammar for \<open>L\<close> with right-hand sides of length at
  most \<open>b\<close>, a base word \<open>z \<in> L\<close> in which the adjacent letters \<open>l1 < l2\<close> occur equally often but \<open>l3\<close>
  does not, and mark all occurrences of \<open>lm\<close>, one of the pair, of which \<open>z\<close> must contain more than
  \<open>b ^ card (Nts P)\<close>. Then @{thm[source] Ogden_extract_tree} + @{thm[source] pump_sub_pt} +
  @{thm[source] pump_shape} yield a single-letter \<open>l1\<close>/\<open>l2\<close> pump of step \<open>s > 0\<close>: for every \<open>i\<close> a
  parse tree of \<open>pre @ l1 #^ (s*i) @ mid @ l2 #^ (s*i) @ post\<close> whose pumped node
  occupies the \<open>fringe_span\<close> \<open>[length pre, length pre + (s i + length mid + s i))\<close>. The step \<open>s\<close> is
  bounded by the grammar-only constant \<open>b ^ Suc (card (Nts P))\<close>, which is what lets the two families
  below be iterated to a common word.\<close>

abbreviation "pump_family P S l1 l2 pre mid post s \<equiv>
  (\<forall>i. \<exists>ti pu. parse_tree P ti \<and> root ti = Nt S \<and>
        fringe ti = map Tm (pre @ l1 #^ (s * i) @ mid @ l2 #^ (s * i) @ post) \<and>
        pu \<in> Pos_pt ti \<and>
        fringe_span ti pu = {length pre ..< length pre + (s * i + length mid + s * i)})"

abbreviation "ex_pump_family P b S l1 l2 w \<equiv>
  (\<exists>pre mid post s. 0 < s \<and> s \<le> b ^ Suc (card (Nts P)) \<and>
     pre @ l1#^s @ mid @ l2#^s @ post = w
     \<and> pump_family P S l1 l2 pre mid post s)"

lemma pump_family:
  fixes P :: "('n, letter) Prods" and l1 l2 l3 lm :: letter
  assumes "finite P" and "Lang P S = L"
    and arity: "\<forall>(A, \<alpha>)\<in>P. length \<alpha> \<le> b" and b2: "2 \<le> b"
    and abc: "{l1, l2, l3} = {A, B, C}" and lt: "l1 < l2" and lmp: "lm \<in> {l1, l2}"
    and zL: "z \<in> L"
    and eq12: "count_list z l1 = count_list z l2"
    and ne3: "count_list z l3 \<noteq> count_list z l1"
    and thresh: "b ^ card (Nts P) < count_list z lm"
  shows "ex_pump_family P b S l1 l2 z"
proof -
  have inLang: "z \<in> Lang P S" using assms(2) zL by simp
  obtain t0 where t0: "parse_tree P t0" "root t0 = Nt S" "fringe t0 = map Tm z"
    using parse_tree_if_Lang[OF inLang] by blast
  define ms where "ms = map (\<lambda>l::letter. l = lm) z"
  have lenms: "length ms = length (fringe t0)" using t0(3) by (simp add: ms_def)
  have dcms: "mcount ms = count_list z lm" unfolding ms_def by (rule mcount_marks)
  have thresh': "b ^ card (Nts P) < mcount ms" using thresh dcms by simp
  obtain pu r where og:
     "pu \<in> Pos_pt t0" "r \<in> Pos_pt (sub_pt t0 pu)" "r \<noteq> []"
     "root (sub_pt (sub_pt t0 pu) r) = root (sub_pt t0 pu)"
     "mcount (marks_pos t0 ms (pu @ r)) < mcount (marks_pos t0 ms pu)"
     "mcount (marks_pos t0 ms pu) \<le> b ^ Suc (card (Nts P))"
    using Ogden_extract_tree[OF t0(1) \<open>finite P\<close> lenms arity b2 thresh'] by blast
  obtain pre v w x post where tp:
     "fringe t0 = pre @ v @ w @ x @ post" "fringe_beg t0 pu = length pre"
     "w = fringe (sub_pt (sub_pt t0 pu) r)" "fringe (sub_pt t0 pu) = v @ w @ x"
     "\<forall>i. \<exists>ti. parse_tree P ti \<and> root ti = Nt S \<and>
          fringe ti = pre @ (v ^^ i @ w @ x ^^ i) @ post \<and> pu \<in> Pos_pt ti \<and>
          fringe_span ti pu = {length pre ..< length pre + length (v ^^ i @ w @ x ^^ i)}"
    using pump_sub_pt[OF t0(1) t0(2) og(1-3) og(4)] by blast
  have "map Tm z = pre @ v @ w @ x @ post" using tp(1) t0(3) by simp
  from map_Tm_split5[OF this] obtain zpre zv zw zx zpost where zs:
     "z = zpre @ zv @ zw @ zx @ zpost"
     "pre = map Tm zpre" "v = map Tm zv" "w = map Tm zw" "x = map Tm zx" "post = map Tm zpost"
    by metis
  \<comment> \<open>every iterate stays in \<open>L\<close>\<close>
  have pumps: "zpre @ zv ^^ i @ zw @ zx ^^ i @ zpost \<in> L" for i
  proof -
    obtain ti where ti: "parse_tree P ti" "root ti = Nt S"
        "fringe ti = pre @ (v ^^ i @ w @ x ^^ i) @ post" using tp(5) by blast
    have "fringe ti = map Tm (zpre @ zv ^^ i @ zw @ zx ^^ i @ zpost)"
      using ti(3) zs(2-6) by simp
    hence "zpre @ zv ^^ i @ zw @ zx ^^ i @ zpost \<in> Lang P S"
      using derives_fringe_if_parse_tree[OF ti(1)] ti(2) by (simp add: Lang_def)
    thus ?thesis using assms(2) by simp
  qed
  \<comment> \<open>the \<open>v x\<close> context carries a marked letter\<close>
  have vadpur: "(pu @ r) \<in> Pos_pt t0" using Pos_pt_append[OF og(1,2)] .
  have Dpu: "mcount (marks_pos t0 ms pu) = count_list (zv @ zw @ zx) lm"
  proof -
    have "mcount (marks_pos t0 ms pu)
        = count_list (take (length (fringe (sub_pt t0 pu))) (drop (fringe_beg t0 pu) z)) lm"
      unfolding ms_def by (rule mcount_marks_pos_marks)
    also have "\<dots> = count_list (take (length (zv @ zw @ zx)) (drop (length zpre) z)) lm"
      using tp(2,4) zs(2,3,4,5) by simp
    also have "\<dots> = count_list (zv @ zw @ zx) lm" using zs(1) by simp
    finally show ?thesis .
  qed
  have Dpur: "mcount (marks_pos t0 ms (pu @ r)) = count_list zw lm"
  proof -
    let ?F = "fringe (sub_pt t0 (pu @ r))"
    have "?F = w" using sub_pt_append tp(3) by metis
    hence "w = map Tm (take (length ?F) (drop (fringe_beg t0 (pu @ r)) z))"
      using fringe_sub_pt_slice[OF vadpur] t0(3) by (simp add: take_map drop_map)
    thus ?thesis using zs(4) mcount_marks_pos_marks by (simp add: ms_def)
  qed
  have marked: "0 < count_list (zv @ zx) lm" using og(5) Dpu Dpur by simp
  have base: "zpre @ zv @ zw @ zx @ zpost = z" using zs(1) by simp
  \<comment> \<open>the letter-level pump shape applies\<close>
  have eq12': "count_list (zpre @ zv @ zw @ zx @ zpost) l1
             = count_list (zpre @ zv @ zw @ zx @ zpost) l2" using eq12 base by simp
  have ne3': "count_list (zpre @ zv @ zw @ zx @ zpost) l3
            \<noteq> count_list (zpre @ zv @ zw @ zx @ zpost) l1" using ne3 base by simp
  have marked': "0 < count_list (zv @ zx) l1 + count_list (zv @ zx) l2" using marked lmp by auto
  obtain s where s: "0 < s" "zv = l1#^s" "zx = l2#^s"
    using pump_shape[OF abc lt eq12' ne3' pumps marked'] by blast
  have sB: "s \<le> b ^ Suc (card (Nts P))"using lmp s(2,3) Dpu og(6) by auto
  \<comment> \<open>assemble the family with the pump shape substituted in\<close>
  have "zpre @ l1#^s @ zw @ l2#^s @ zpost = z" using base s(2,3) by simp
  moreover have "pump_family P S l1 l2 zpre zw zpost s"
  proof
    fix i
    obtain ti where ti: "parse_tree P ti" "root ti = Nt S"
        "fringe ti = pre @ (v ^^ i @ w @ x ^^ i) @ post" "pu \<in> Pos_pt ti"
        "fringe_span ti pu = {length pre ..< length pre + length (v ^^ i @ w @ x ^^ i)}"
      using tp(5) by blast
    have fr: "fringe ti = map Tm (zpre @ l1 #^ (s * i) @ zw @ l2 #^ (s * i) @ zpost)"
      using ti(3) zs(2-6) s(2,3) by (simp add: pow_list_mult flip: pow_list_single)
    have "length pre = length zpre" using zs(2) by simp
    moreover have "length (v ^^ i @ w @ x ^^ i) = s * i + length zw + s * i"
      using zs(3-5) s(2,3) by (simp add: length_pow_list)
    ultimately have "fringe_span ti pu = {length zpre ..< length zpre + (s * i + length zw + s * i)}"
      using ti(5) by simp
    thus "\<exists>ti pu'. parse_tree P ti \<and> root ti = Nt S \<and>
         fringe ti = map Tm (zpre @ l1 #^ (s * i) @ zw @ l2 #^ (s * i) @ zpost) \<and>
         pu' \<in> Pos_pt ti \<and>
         fringe_span ti pu' = {length zpre ..< length zpre + (s * i + length zw + s * i)}"
      using ti(1,2,4) fr by blast
    qed
    ultimately show ?thesis using s(1) sB by blast
qed


text \<open>The \<open>a\<close>/\<open>b\<close> \<^emph>\<open>family\<close>. From a grammar generating \<open>L\<close>, marking the \<open>a\<close>s of \<open>abcword n n M\<close>
  (with \<open>n > b ^ card (Nts P)\<close> and \<open>M \<noteq> n\<close>) yields a single-letter \<open>a\<close>/\<open>b\<close> pump of
  step \<open>s > 0\<close>: for every \<open>i\<close> a parse tree of \<open>pre a^i mid b^i post\<close> whose pumped node
  occupies the \<open>fringe_span\<close> \<open>[length pre, length pre + (s i + length mid + s i))\<close>. It is the
  \<open>l1 = A\<close>, \<open>l2 = B\<close>, \<open>l3 = C\<close>, \<open>lm = A\<close> instance of @{thm[source] pump_family}.\<close>

lemma ab_family:
  fixes P :: "('n, letter) Prods"
  assumes "finite P" "Lang P S = L" "\<forall>(A, \<alpha>)\<in>P. length \<alpha> \<le> b" "2 \<le> b"
    and Mn: "M \<noteq> n" and thresh: "b ^ card (Nts P) < n"
  shows "ex_pump_family P b S A B (abcword n n M)"
proof (rule pump_family[OF assms(1-4)])
  show "{A, B, C} = {A, B, C}" by simp
  show "A < B" by (simp add: less_letter_def)
  show "A \<in> {A, B}" by simp
  show "abcword n n M \<in> L" by (simp add: abcword_in_L_iff)
  show "count_list (abcword n n M) A = count_list (abcword n n M) B" by simp
  show "count_list (abcword n n M) C \<noteq> count_list (abcword n n M) A" using Mn by simp
  show "b ^ card (Nts P) < count_list (abcword n n M) A" using thresh by simp
qed


text \<open>The \<open>b\<close>/\<open>c\<close> \<^emph>\<open>family\<close>, symmetric to @{thm[source] ab_family}: marking the \<open>c\<close>s of
  \<open>abcword M n n\<close> yields a single-letter \<open>b\<close>/\<open>c\<close> pump. It is the \<open>l1 = B\<close>, \<open>l2 = C\<close>, \<open>l3 = A\<close>,
  \<open>lm = C\<close> instance of @{thm[source] pump_family}.\<close>

lemma bc_family:
  fixes P :: "('n, letter) Prods"
  assumes "finite P" "Lang P S = L" "\<forall>(A, \<alpha>)\<in>P. length \<alpha> \<le> b" "2 \<le> b"
    and Mn: "M \<noteq> n" and thresh: "b ^ card (Nts P) < n"
  shows "ex_pump_family P b S B C (abcword M n n)"
proof (rule pump_family[OF assms(1-4)])
  show "{B, C, A} = {A, B, C}" by auto
  show "B < C" by (simp add: less_letter_def)
  show "C \<in> {B, C}" by simp
  show "abcword M n n \<in> L" by (simp add: abcword_in_L_iff)
  show "count_list (abcword M n n) B = count_list (abcword M n n) C" by simp
  show "count_list (abcword M n n) A \<noteq> count_list (abcword M n n) B" using Mn by simp
  show "b ^ card (Nts P) < count_list (abcword M n n) C" using thresh by simp
qed


subsection \<open>Geometry of the pumped node's span\<close>

text \<open>The length of a letter word is the sum of its three letter counts.\<close>

lemma length_eq_counts: "length xs = count_list xs A + count_list xs B + count_list xs C"
proof (induction xs)
  case (Cons a xs) thus ?case by (cases a) auto
qed simp

text \<open>A word of \<open>L\<close> is the \<open>abcword\<close> of its own letter counts.\<close>

lemma L_eq_abcword: "w \<in> L \<Longrightarrow> w = abcword (count_list w A) (count_list w B) (count_list w C)"
  by (metis in_L_iff count_abcword)

text \<open>The alphabet order, as a \<open>simp\<close> set: each bound against an end of the alphabet says exactly
  which letters are excluded.\<close>

lemma le_letter_simps [simp]:
  "((y::letter) \<le> A) = (y = A)"
  "(B \<le> (y::letter)) = (y \<noteq> A)"
  "((y::letter) \<le> B) = (y \<noteq> C)"
  "(C \<le> (y::letter)) = (y = C)"
  by (cases y; simp add: less_eq_letter_def)+

text \<open>\<^emph>\<open>Position bounds for the \<open>a\<close>/\<open>b\<close> base.\<close> In \<open>pre a^n mid b^n post = abcword n n N\<close>
  (sorted, \<open>s > 0\<close>): \<open>pre\<close> is all \<open>a\<close>s (so \<open>length pre < n\<close>), and \<open>post\<close> contains all the \<open>c\<close>s but
  no \<open>a\<close>s (so \<open>N \<le> length post \<le> N + n\<close>).\<close>

lemma ab_pre_post:
  assumes base: "pre @ A#^s @ mid @ B#^s @ post = abcword n n N" and s: "0 < s"
  shows "length pre < n" and "N \<le> length post" and "length post \<le> N + n"
proof -
  have srt: "sorted (pre @ A#^s @ mid @ B#^s @ post)"
    using base by (simp add: abcword_sorted)
  have bA: "count_list (pre @ A#^s @ mid @ B#^s @ post) A = n"
    by (metis base count_abcword(1))
  have bB: "count_list (pre @ A#^s @ mid @ B#^s @ post) B = n"
    by (metis base count_abcword(2))
  have bC: "count_list (pre @ A#^s @ mid @ B#^s @ post) C = N"
    by (metis base count_abcword(3))
  have eqA: "count_list pre A + s + count_list mid A + count_list post A = n"
    using bA by (simp)
  have eqB: "count_list pre B + count_list mid B + s + count_list post B = n"
    using bB by (simp)
  have eqC: "count_list pre C + count_list mid C + count_list post C = N"
    using bC by (simp)
  \<comment> \<open>pre is all \<open>a\<close>s\<close>
  have preallA: "\<forall>y\<in>set pre. y = A" using s srt by (auto simp: sorted_append)
  hence "pre = A #^ (length pre)" by (metis replicate_length_same)
  hence preA: "count_list pre A = length pre" by (metis count_list_replicate)
  have preC: "count_list pre C = 0" using preallA by (auto simp: count_list_0_iff)
  \<comment> \<open>mid has no \<open>c\<close>s\<close>
  have "\<forall>y\<in>set mid. y \<noteq> C" using s srt by (auto simp: sorted_append)
  hence midC: "count_list mid C = 0" by (auto simp: count_list_0_iff)
  \<comment> \<open>post has no \<open>a\<close>s\<close>
  have "\<forall>y\<in>set post. y \<noteq> A" using s srt by (auto simp: sorted_append)
  hence postA: "count_list post A = 0" by (auto simp: count_list_0_iff)
  \<comment> \<open>the three conclusions\<close>
  show "length pre < n" using eqA preA s by linarith
  have postC: "count_list post C = N" using eqC preC midC by simp
  thus "N \<le> length post" by (meson count_le_length)
  show "length post \<le> N + n" using eqB postA eqC preC midC by (simp add: length_eq_counts)
qed

text \<open>\<^emph>\<open>Position bounds for the \<open>b\<close>/\<open>c\<close> base.\<close> In \<open>pre b^n mid c^n post = abcword N n n\<close>
  (sorted, \<open>s > 0\<close>): \<open>pre\<close> contains all the \<open>a\<close>s but no \<open>c\<close>s (so \<open>N \<le> length pre < N + n\<close>), and
  \<open>post\<close> is all \<open>c\<close>s (so \<open>length post \<le> n\<close>).\<close>

lemma bc_pre_post:
  assumes base: "pre @ B#^s @ mid @ C#^s @ post = abcword N n n" and s: "0 < s"
  shows "N \<le> length pre" and "length pre < N + n" and "length post \<le> n"
proof -
  have srt: "sorted (pre @ B#^s @ mid @ C#^s @ post)"
    using base by (simp add: abcword_sorted)
  have bA: "count_list (pre @ B#^s @ mid @ C#^s @ post) A = N"
    by (metis base count_abcword(1))
  have bB: "count_list (pre @ B#^s @ mid @ C#^s @ post) B = n"
    by (metis base count_abcword(2))
  have bC: "count_list (pre @ B#^s @ mid @ C#^s @ post) C = n"
    by (metis base count_abcword(3))
  have eqA: "count_list pre A + count_list mid A + count_list post A = N"
    using bA by (simp)
  have eqB: "count_list pre B + s + count_list mid B + count_list post B = n"
    using bB by (simp)
  have eqC: "count_list pre C + count_list mid C + s + count_list post C = n"
    using bC by (simp)
  \<comment> \<open>pre has no \<open>c\<close>s\<close>
  have "\<forall>y\<in>set pre. y \<noteq> C" using s srt by (auto simp: sorted_append)
  hence preC: "count_list pre C = 0" by (auto simp: count_list_0_iff)
  \<comment> \<open>mid has no \<open>a\<close>s, post is all \<open>c\<close>s\<close>
  have "\<forall>y\<in>set mid. y \<noteq> A" using s srt by (auto simp: sorted_append)
  hence midA: "count_list mid A = 0" by (auto simp: count_list_0_iff)
  have postallC: "\<forall>y\<in>set post. y = C" using s srt by (auto simp: sorted_append)
  hence postA: "count_list post A = 0" and postC: "count_list post B = 0"
    by (auto simp: count_list_0_iff)
  \<comment> \<open>conclusions\<close>
  have preAN: "count_list pre A = N" using eqA midA postA by simp
  thus "N \<le> length pre" by (metis length_eq_counts le_add1 add.assoc)
  have "count_list pre B < n" using eqB s by linarith
  thus "length pre < N + n" using preAN preC by (simp add: length_eq_counts)
  show "length post \<le> n" using eqC postA postC by (simp add: length_eq_counts)
qed


subsection \<open>Main theorem\<close>

text \<open>
  \<^item> \<^emph>\<open>Architecture.\<close> Assume \<open>finite P\<close>, \<open>Lang P S = L\<close>, and (for contradiction) \<open>unambiguous P S\<close>.
  Let \<open>b = max 2 (Max (length ` snd ` P))\<close>: it bounds the right-hand-side lengths of \<open>P\<close>, hence the
  node arities, and \<open>2 \<le> b\<close> holds by construction. Put \<open>c = card (Nts P)\<close>, \<open>n = Suc (b ^ c)\<close>,
  \<open>bnd = b ^ Suc c\<close> and \<open>N = n + fact bnd\<close>; in particular \<open>n < N\<close>.

  \<^item> \<^emph>\<open>\<open>a\<close>/\<open>b\<close> pump.\<close> Take \<open>z\<^sub>1 = abcword n n N\<close>; since \<open>N \<noteq> n\<close>, only \<open>i = j\<close> can hold for it.
    Mark all \<open>a\<close>s. A parse tree of \<open>z\<^sub>1\<close> exists; \<open>mcount\<close> of the marking is \<open>n\<close>;
    as \<open>n > b ^ c\<close>, \<open>Ogden_extract_tree\<close> + \<open>pump_sub_pt\<close> yield a pumped node whose iterates stay in
    \<open>L\<close>. Membership in \<open>L \<subseteq> a\<^sup>*b\<^sup>*c\<^sup>*\<close> forces the pump to be an \<open>a\<close>/\<open>b\<close> pump,
    its \<open>fringe_span\<close> straddling the \<open>a\<close>/\<open>b\<close> boundary.

  \<^item> \<^emph>\<open>\<open>b\<close>/\<open>c\<close> pump.\<close> Symmetrically from \<open>z\<^sub>2 = abcword N n n\<close> marking \<open>c\<close>s: a \<open>b\<close>/\<open>c\<close> pump whose
    \<open>fringe_span\<close> straddles the \<open>b\<close>/\<open>c\<close> boundary.

  \<^item> \<^emph>\<open>Collision.\<close> Iterating both families reaches a common word \<open>abcword N N N\<close>, giving two parse
    trees of it; the \<open>a\<close>/\<open>b\<close>-pump \<open>fringe_span\<close> and the \<open>b\<close>/\<open>c\<close>-pump \<open>fringe_span\<close> overlap incomparably, so
    \<open>Parse_Tree.ambiguous_if_not_laminar\<close> contradicts \<open>unambiguous P S\<close>.

The \<^emph>\<open>central step\<close> — that the two pumped \<open>fringe_span\<close>s on the common word are genuinely overlapping
and incomparable  — is discharged by the position bounds \<open>ab_pre_post\<close> and \<open>bc_pre_post\<close>:
as \<open>s1\<close> and \<open>s2\<close> both divide \<open>fact bnd\<close>, both families can be iterated to the very same word \<open>abcword N N N\<close>,
and there \<open>length pre2\<close> lies in both spans, \<open>length pre1\<close> only in the \<open>a\<close>/\<open>b\<close> span,
and \<open>2 * N\<close> only in the \<open>b\<close>/\<open>c\<close> span.
\<close>

theorem L_inherently_ambiguous:
  fixes P :: "('n, letter) Prods"
  assumes "finite P" and "Lang P S = L"
  shows "ambiguous P S"
proof (rule ccontr)
  assume U: "unambiguous P S"
  \<comment> \<open>grammar-only constants: \<open>b\<close> bounds arities, \<open>c\<close> the nonterminals, \<open>n > b\<^sup>c\<close>, \<open>N = n + fact bnd\<close>\<close>
  define b where "b = max 2 (Max (length ` snd ` P))"
  have arity: "length \<alpha> \<le> b" if "(X, \<alpha>) \<in> P" for X \<alpha>
  proof -
    have "length \<alpha> \<in> length ` snd ` P" using that by force
    thus ?thesis unfolding b_def by (simp add: \<open>finite P\<close> max.coboundedI2)
  qed
  have "2 \<le> b" unfolding b_def by simp
  define c where "c = card (Nts P)"
  define n where "n = Suc (b ^ c)"
  define bnd where "bnd = b ^ Suc c"
  define N where "N = n + fact bnd"
  have bndeq: "bnd = b ^ Suc (card (Nts P))" by (simp add: bnd_def c_def)
  have thresh: "b ^ card (Nts P) < n" by (simp add: n_def c_def)
  have "n \<le> bnd" unfolding bnd_def n_def using \<open>2 \<le> b\<close> less_eq_Suc_le n_less_m_mult_n by simp
  have bnd_le_fact: "bnd \<le> fact bnd" by (simp add: fact_ge_self)
  have "N \<noteq> n" by (simp add: N_def)
  have "n < N" by (simp add: N_def)
  have "2 * n \<le> N" using \<open>n \<le> bnd\<close> bnd_le_fact unfolding N_def by linarith
  \<comment> \<open>\<^emph>\<open>family 1\<close> (a/b pump) on \<open>abcword n n N\<close>\<close>
  have F1ex: "ex_pump_family P b S A B (abcword n n N)"
    using arity ab_family[OF assms _ \<open>2 \<le> b\<close> \<open>N \<noteq> n\<close> thresh] by blast
  from F1ex obtain pre1 mid1 post1 s1 where
    "0 < s1" and "s1 \<le> b ^ Suc (card (Nts P))"
    and F1base: "pre1 @ A#^s1 @ mid1 @ B#^s1 @ post1 = abcword n n N"
    and F1all: "pump_family P S A B pre1 mid1 post1 s1"
    by blast
  define i1 where "i1 = Suc (fact bnd div s1)"
  have "s1 \<le> bnd" using \<open>s1 \<le> _\<close> bndeq by linarith
  have s1dvd: "s1 dvd fact bnd" using dvd_fact[OF _ \<open>s1 \<le> bnd\<close>] \<open>0 < s1\<close> by simp
  have s1i1: "s1 * i1 = s1 + fact bnd" unfolding i1_def using s1dvd by (simp)
  define w1 where "w1 = pre1 @ A#^(s1*i1) @ mid1 @ B#^(s1*i1) @ post1"
  obtain T1 pu1 where T1: "parse_tree P T1" "root T1 = Nt S"
      "fringe T1 = map Tm (pre1 @ A#^(s1*i1) @ mid1 @ B#^(s1*i1) @ post1)"
      "pu1 \<in> Pos_pt T1" "fringe_span T1 pu1 = {length pre1 ..< length pre1 + (s1*i1 + length mid1 + s1*i1)}"
    using F1all by blast
  have fT1: "fringe T1 = map Tm w1" using T1(3) by (simp add: w1_def)
  have "w1 \<in> L"
    using derives_fringe_if_parse_tree[OF T1(1)] T1(2) fT1 \<open>Lang P S = L\<close> by (auto simp: Lang_def)
  let ?pABp = "pre1 @ A#^s1 @ mid1 @ B#^s1 @ post1"
  have "count_list w1 A = N"
  proof -
    have "count_list ?pABp A = n" by (metis F1base count_abcword(1))
    then show ?thesis using s1i1 by(simp add: N_def w1_def)
  qed
  moreover have "count_list w1 B = N"
  proof -
    have "count_list ?pABp B = n" by (metis F1base count_abcword(2))
    then show ?thesis using s1i1 by(simp add: N_def w1_def)
  qed
  moreover have "count_list w1 C = N"
  proof -
    have "count_list ?pABp C = N" by (metis F1base count_abcword(3))
    then show ?thesis using s1i1 by(simp add: N_def w1_def)
  qed
  ultimately have w1abc: "w1 = abcword N N N" using L_eq_abcword[OF \<open>w1 \<in> L\<close>] by simp
  have len1: "length pre1 + (s1*i1 + length mid1 + s1*i1) + length post1 = 3 * N"
  proof -
    have "length w1 = 3 * N" using w1abc by (simp)
    thus ?thesis by (simp add: w1_def)
  qed
  \<comment> \<open>\<^emph>\<open>family 2\<close> (b/c pump) on \<open>abcword N n n\<close>\<close>
  have F2ex: "ex_pump_family P b S B C (abcword N n n)"
    using arity bc_family[OF assms _ \<open>2 \<le> b\<close> \<open>N \<noteq> n\<close> thresh] by blast
  from F2ex obtain pre2 mid2 post2 s2 where
    F2a: "0 < s2" and F2b: "s2 \<le> b ^ Suc (card (Nts P))"
    and F2base: "pre2 @ B#^s2 @ mid2 @ C#^s2 @ post2 = abcword N n n"
    and F2all: "pump_family P S B C pre2 mid2 post2 s2"
    by blast
  define i2 where "i2 = Suc (fact bnd div s2)"
  have s2bnd: "s2 \<le> bnd" using F2b bndeq by simp
  have s2dvd: "s2 dvd fact bnd" using dvd_fact[OF _ s2bnd] F2a by simp
  have s2i2: "s2 * i2 = s2 + fact bnd"
    unfolding i2_def using s2dvd by (simp)
  define w2 where "w2 = pre2 @ B#^(s2*i2) @ mid2 @ C#^(s2*i2) @ post2"
  obtain T2 pu2 where T2: "parse_tree P T2" "root T2 = Nt S"
      "fringe T2 = map Tm (pre2 @ B#^(s2*i2) @ mid2 @ C#^(s2*i2) @ post2)"
      "pu2 \<in> Pos_pt T2" "fringe_span T2 pu2 = {length pre2 ..< length pre2 + (s2*i2 + length mid2 + s2*i2)}"
    using F2all by blast
  have fT2: "fringe T2 = map Tm w2" using T2(3) by (simp add: w2_def)
  have w2L: "w2 \<in> L"
    using Lang_def T2(1,2) assms(2) derives_fringe_if_parse_tree fT2 by fastforce
  let ?pBCp = "pre2 @ B#^s2 @ mid2 @ C#^s2 @ post2"
  have w2A: "count_list w2 A = N"
  proof -
    have "count_list ?pBCp A = N" by (metis F2base count_abcword(1))
    then show ?thesis by(simp add: N_def w2_def)
  qed
  have w2B: "count_list w2 B = N"
  proof -
    have "count_list ?pBCp B = n" by (metis F2base count_abcword(2))
    then show ?thesis using s2i2 by(simp add: N_def w2_def)
  qed
  have w2C: "count_list w2 C = N"
  proof -
    have "count_list ?pBCp C = n" by (metis F2base count_abcword(3))
    then show ?thesis using s2i2 by(simp add: N_def w2_def)
  qed
  have w2abc: "w2 = abcword N N N" using L_eq_abcword[OF w2L] w2A w2B w2C by simp
  have len2: "length pre2 + (s2*i2 + length mid2 + s2*i2) + length post2 = 3 * N"
  proof -
    have "length w2 = 3 * N" using w2abc by (simp)
    thus ?thesis by (simp add: w2_def)
  qed
  \<comment> \<open>position bounds from the two base words\<close>
  have pre1lt: "length pre1 < n" using ab_pre_post(1)[OF F1base \<open>0 < s1\<close>] .
  have post1ge: "N \<le> length post1" using ab_pre_post(2)[OF F1base \<open>0 < s1\<close>] .
  have post1le: "length post1 \<le> N + n" using ab_pre_post(3)[OF F1base \<open>0 < s1\<close>] .
  have pre2ge: "N \<le> length pre2" using bc_pre_post(1)[OF F2base F2a] .
  have pre2lt: "length pre2 < N + n" using bc_pre_post(2)[OF F2base F2a] .
  have post2le: "length post2 \<le> n" using bc_pre_post(3)[OF F2base F2a] .
  \<comment> \<open>the two spans overlap incomparably in the common word \<open>abcword N N N\<close>\<close>
  let ?b1 = "length pre1 + (s1*i1 + length mid1 + s1*i1)"
  let ?b2 = "length pre2 + (s2*i2 + length mid2 + s2*i2)"
  have ov: "fringe_span T1 pu1 \<inter> fringe_span T2 pu2 \<noteq> {}"
  proof -
    have "length pre1 \<le> length pre2" using pre1lt \<open>n<N\<close> pre2ge by linarith
    moreover have "length pre2 < ?b1" using pre2lt len1 post1le \<open>2 * n \<le> N\<close> by linarith
    moreover have "length pre2 < ?b2" using pre2lt \<open>n<N\<close> len2 post2le by linarith
    ultimately have "length pre2 \<in> fringe_span T1 pu1 \<inter> fringe_span T2 pu2"
      using T1(5) T2(5) by (simp)
    thus ?thesis by blast
  qed
  have nc1: "\<not> fringe_span T1 pu1 \<subseteq> fringe_span T2 pu2"
  proof -
    have "length pre1 < ?b1" using pre1lt \<open>n<N\<close> len1 post1le \<open>2 * n \<le> N\<close> by linarith
    moreover have "length pre1 < length pre2" using pre1lt \<open>n<N\<close> pre2ge by linarith
    ultimately have "length pre1 \<in> fringe_span T1 pu1 \<and> length pre1 \<notin> fringe_span T2 pu2"
      using T1(5) T2(5) by (simp)
    thus ?thesis by blast
  qed
  have nc2: "\<not> fringe_span T2 pu2 \<subseteq> fringe_span T1 pu1"
  proof -
    have "length pre2 \<le> 2 * N" using pre2lt \<open>n<N\<close> by linarith
    moreover have "2 * N < ?b2" using len2 post2le \<open>n<N\<close> by linarith
    moreover have "\<not> (2 * N < ?b1)" using len1 post1ge by linarith
    ultimately have "2 * N \<in> fringe_span T2 pu2 \<and> 2 * N \<notin> fringe_span T1 pu1"
      using T1(5) T2(5) by (simp)
    thus ?thesis by blast
  qed
  \<comment> \<open>both trees are valid parse trees of \<open>abcword N N N\<close>; the laminarity collision finishes\<close>
  have v1: "parse_tree_tms P T1 S (abcword N N N)"
    using T1(1,2) fT1 w1abc by (simp add: parse_tree_syms_def)
  have v2: "parse_tree_tms P T2 S (abcword N N N)"
    using T2(1,2) fT2 w2abc by (simp add: parse_tree_syms_def)
  have "abcword N N N \<in> Lang P S" using \<open>Lang P S = L\<close> by (simp add: abcword_in_L_iff)
  from ambiguous_if_not_laminar[OF v1 v2 this T1(4) T2(4) ov nc1 nc2] U
  show False by simp
qed

end
