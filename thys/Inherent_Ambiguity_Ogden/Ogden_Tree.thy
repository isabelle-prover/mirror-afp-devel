section \<open>Ogden's Lemma in Tree Form\<close>

theory Ogden_Tree
imports Context_Free_Grammar.Parse_Tree
begin

text \<open>
  This theory proves the \<^emph>\<open>parse tree\<close> form of Ogden's pumping lemma
  and it tracks the position (\<open>fringe_span\<close>) of the pumped node.

  \<^emph>\<open>Stage 1\<close> iterates \<open>subst_pt\<close> (as \<open>pump_pt\<close>) to realise \<open>v\<^sup>i w x\<^sup>i\<close> inside a tree; \<^emph>\<open>stages 2–3\<close> track
  the pumped position and perform Ogden's marked extraction, ending in \<open>Ogden_extract_tree\<close>.
\<close>


subsection \<open>Stage 1: iterated internal pumping\<close>

fun pump_pt :: "('n,'t) ptree \<Rightarrow> nat list \<Rightarrow> ('n,'t) ptree \<Rightarrow> nat \<Rightarrow> ('n,'t) ptree" where
"pump_pt C r D 0 = D" |
"pump_pt C r D (Suc i) = subst_pt C r (pump_pt C r D i)"

lemma root_pump_pt:
  assumes "r \<in> Pos_pt C" "r \<noteq> []" "root D = root C"
  shows "root (pump_pt C r D i) = root C"
  using assms by (cases i) (auto simp: root_subst_pt)

lemma parse_tree_pump_pt:
  assumes "r \<in> Pos_pt C" "r \<noteq> []" "parse_tree P C" "parse_tree P D"
    and "root D = root C" "root C = root (sub_pt C r)"
  shows "parse_tree P (pump_pt C r D i)"
proof (induction i)
  case 0 show ?case using assms(4) by simp
next
  case (Suc i)
  show ?case
    using parse_tree_subst_pt[OF assms(1,3) Suc.IH] root_pump_pt[OF assms(1,2,5)] assms(6) by simp
qed

lemma fringe_pump_pt:
  assumes "r \<in> Pos_pt C"
  shows "\<exists>pre post. fringe C = pre @ fringe (sub_pt C r) @ post \<and>
         (\<forall>i. fringe (pump_pt C r D i) = pre ^^ i @ fringe D @ post ^^ i)"
proof -
  from fringe_subst_pt[OF assms] obtain pre post where
    R: "\<And>t'. fringe (subst_pt C r t') = pre @ fringe t' @ post" and
    F: "fringe C = pre @ fringe (sub_pt C r) @ post" by blast
  have "fringe (pump_pt C r D i) = pre ^^ i @ fringe D @ post ^^ i" for i
  proof (induction i)
    case 0 show ?case by simp
  next
    case (Suc i)
    thus ?case using R Suc.IH by (simp add: pow_list_comm)
  qed
  with F show ?thesis by blast
qed


subsection \<open>Stage 2: tree-level pumping with tracked position\<close>

text \<open>Given two nested nodes carrying the same nonterminal — the upper one at address \<open>pu\<close>, the
  lower one at \<open>r\<close> inside it — we can pump: for every \<open>i\<close> there is a parse tree \<open>ti\<close> of the same
  root with fringe \<open>pre v\<^sup>i w x\<^sup>i post\<close>, in which the node at \<open>pu\<close> occupies exactly the
  \<open>fringe_span\<close> \<open>{length pre ..< length pre + length (v\<^sup>i w x\<^sup>i)}\<close>.\<close>

lemma pump_sub_pt:
  assumes t: "parse_tree P t" and St: "root t = Nt S"
    and pu: "pu \<in> Pos_pt t" and rv: "r \<in> Pos_pt (sub_pt t pu)" and rne: "r \<noteq> []"
    and rA: "root (sub_pt (sub_pt t pu) r) = root (sub_pt t pu)"
  shows "\<exists>pre v w x post.
     fringe t = pre @ v @ w @ x @ post \<and> fringe_beg t pu = length pre \<and>
       w = fringe (sub_pt (sub_pt t pu) r) \<and>
       fringe (sub_pt t pu) = v @ w @ x \<and>
     (\<forall>i. \<exists>ti. parse_tree P ti \<and> root ti = Nt S \<and>
          fringe ti = pre @ (v ^^ i @ w @ x ^^ i) @ post \<and>
          pu \<in> Pos_pt ti \<and>
          fringe_span ti pu = {length pre ..< length pre + length (v ^^ i @ w @ x ^^ i)})"
proof -
  let ?C = "sub_pt t pu"
  let ?D = "sub_pt ?C r"
  have ptC: "parse_tree P ?C" by (rule parse_tree_sub_pt[OF t pu])
  have ptD: "parse_tree P ?D" by (rule parse_tree_sub_pt[OF ptC rv])
  from fringe_subst_pt[OF pu] obtain preT postT where
    FR: "\<And>t'. fringe (subst_pt t pu t') = preT @ fringe t' @ postT" and
    FT: "fringe t = preT @ fringe ?C @ postT" and
    FL: "length preT = fringe_beg t pu" by blast
  from fringe_pump_pt[OF rv, of ?D] obtain pre post where
    GP: "fringe ?C = pre @ fringe ?D @ post" and
    GI: "\<And>i. fringe (pump_pt ?C r ?D i) = pre ^^ i @ fringe ?D @ post ^^ i" by blast
  have ptree_i: "parse_tree P (pump_pt ?C r ?D i)" for i
    by (rule parse_tree_pump_pt[OF rv rne ptC ptD rA rA[symmetric]])
  have root_i: "root (pump_pt ?C r ?D i) = root ?C" for i
    by (rule root_pump_pt[OF rv rne rA])
  have "parse_tree P (subst_pt t pu (pump_pt ?C r ?D i))" for i
    by (rule parse_tree_subst_pt[OF pu t ptree_i root_i])
  moreover have "root (subst_pt t pu (pump_pt ?C r ?D i)) = Nt S" for i
    using root_subst_pt'[OF pu root_i] St by simp
  moreover have "fringe (subst_pt t pu (pump_pt ?C r ?D i)) = preT @ (pre ^^ i @ fringe ?D @ post ^^ i) @ postT" for i
    using FR GI by simp
  moreover have "pu \<in> Pos_pt (subst_pt t pu (pump_pt ?C r ?D i))" for i by (rule Pos_pt_subst_pt[OF pu])
  moreover have "fringe_span (subst_pt t pu (pump_pt ?C r ?D i)) pu
       = {length preT ..< length preT + length (pre ^^ i @ fringe ?D @ post ^^ i)}" for i
    using sub_pt_subst_pt[OF pu] GI fringe_beg_subst_pt[OF pu] FL by (simp add: fringe_span_def)
  ultimately show ?thesis using FT GP FL by (metis append.assoc)
qed


subsection \<open>Stage 3: marked extraction\<close>

text \<open>We now head towards the \<^emph>\<open>extraction\<close>: given a parse tree of an arbitrary grammar whose
  fringe carries enough \<^emph>\<open>marked\<close> positions, locate two nested nodes with the same nonterminal and
  the Ogden marking conditions, i.e. exactly the data \<open>pump_sub_pt\<close> consumes. We first set up the
  reusable plumbing: the marking count \<open>mcount\<close>, the way a node's marking
  splits among its children (\<open>split_marks\<close>), and the marking slice \<open>marks_pos\<close> under an address;
  the extraction lemma \<open>Ogden_extract_tree\<close> itself closes the section.\<close>

text \<open>Counting distinguished (marked) positions, and how the count splits over a concatenation.\<close>

abbreviation mcount :: "bool list \<Rightarrow> nat" where "mcount ms \<equiv> count_list ms True"

text \<open>\<open>split_marks ts ms\<close> splits a marking aligned with \<^term>\<open>fringes ts\<close> into the markings of the
  individual children.\<close>

fun split_marks :: "('n,'t) ptree list \<Rightarrow> bool list \<Rightarrow> bool list list" where
"split_marks [] ms = []" |
"split_marks (t # ts) ms = take (length (fringe t)) ms # split_marks ts (drop (length (fringe t)) ms)"

lemma length_split_marks: "length (split_marks ts ms) = length ts"
  by (induction ts arbitrary: ms) auto

lemma concat_split_marks: "length ms = length (fringes ts) \<Longrightarrow> concat (split_marks ts ms) = ms"
proof (induction ts arbitrary: ms)
  case Nil thus ?case by simp
next
  case (Cons t ts) thus ?case by simp
qed

lemma mcount_split_marks:
  "length ms = length (fringes ts) \<Longrightarrow> sum_list (map mcount (split_marks ts ms)) = mcount ms"
  by (metis concat_split_marks count_list_concat)

text \<open>\<open>marks_pos t ms p\<close> is the marking slice aligned with the subtree at position \<open>p\<close>.\<close>

definition marks_pos :: "('n,'t) ptree \<Rightarrow> bool list \<Rightarrow> nat list \<Rightarrow> bool list" where
"marks_pos t ms p = take (length (fringe (sub_pt t p))) (drop (fringe_beg t p) ms)"

text \<open>Choosing the \<^emph>\<open>heaviest\<close> child — the one carrying the most marked leaves.\<close>

lemma argmax_exists:
  fixes f :: "nat \<Rightarrow> nat"
  assumes "0 < n"
  shows "\<exists>i<n. \<forall>j<n. f j \<le> f i"
proof -
  have "finite (f ` {..<n})" "f ` {..<n} \<noteq> {}" using assms by auto
  then have "Max (f ` {..<n}) \<in> f ` {..<n}" by (rule Max_in)
  then obtain i where i: "i < n" "f i = Max (f ` {..<n})" by auto
  have "\<forall>j<n. f j \<le> f i" using i(2) \<open>finite (f ` {..<n})\<close> by (auto intro: Max_ge)
  with i(1) show ?thesis by blast
qed

definition hidx :: "('n,'t) ptree list \<Rightarrow> bool list \<Rightarrow> nat" where
"hidx ts ms =
   (SOME i. i < length ts \<and> (\<forall>j < length ts. mcount (split_marks ts ms ! j) \<le> mcount (split_marks ts ms ! i)))"

lemma hidx_props:
  assumes "ts \<noteq> []"
  shows "hidx ts ms < length ts \<and>
         (\<forall>j < length ts. mcount (split_marks ts ms ! j) \<le> mcount (split_marks ts ms ! hidx ts ms))"
proof -
  have "\<exists>i. i < length ts \<and> (\<forall>j < length ts. mcount (split_marks ts ms ! j) \<le> mcount (split_marks ts ms ! i))"
    using argmax_exists[of "length ts" "\<lambda>i. mcount (split_marks ts ms ! i)"] assms by auto
  thus ?thesis unfolding hidx_def by (rule someI_ex)
qed

text \<open>Length of a child's marking slice (used to feed the induction hypothesis to each child).\<close>

lemma split_marks_nth_length:
  "\<lbrakk> i < length ts; length ms = length (fringes ts) \<rbrakk> \<Longrightarrow>
   length (split_marks ts ms ! i) = length (fringe (ts ! i))"
proof (induction ts arbitrary: ms i)
  case (Cons t ts)
  show ?case
  proof (cases i)
    case 0 thus ?thesis using Cons.prems by simp
  next
    case (Suc i')
    show ?thesis using Cons Suc by simp
  qed
qed simp

text \<open>\<open>heavy_path t ms\<close>: the addresses (relative to \<open>t\<close>, top to bottom) of the \<^emph>\<open>branch points\<close> met
  while descending the heavy path, i.e. while always moving into the heaviest child. A node counts as
  a branch point exactly when its heaviest child does \<^emph>\<open>not\<close> carry all of the node's marks —
  equivalently, when some mark lies off the heavy path. The nonterminal sitting at a branch point is
  not recorded: it is recovered as \<open>root (sub_pt t p)\<close> by \<open>heavy_path_entry\<close> below.\<close>

function heavy_path :: "('n,'t) ptree \<Rightarrow> bool list \<Rightarrow> nat list list" where
"heavy_path (Sym s) ms = []" |
"heavy_path (Prod A ts) ms =
  (if ts = [] then []
   else (let j = hidx ts ms;
             rec = map ((#) j) (heavy_path (ts ! j) (split_marks ts ms ! j))
         in if mcount (split_marks ts ms ! j) < mcount ms then [] # rec else rec))"
  by pat_completeness auto
termination
proof (relation "measure (\<lambda>(t, ms). size_pt t)")
  show "wf (measure (\<lambda>(t, ms). size_pt t))" by simp
next
  fix A ts and ms :: "bool list" and x
  assume ne: "ts \<noteq> []" and xeq: "x = hidx ts ms"
  from ne have "x < length ts" using hidx_props xeq by blast
  then have "size_pt (ts ! x) \<in> set (map size_pt ts)" by auto
  then have "size_pt (ts ! x) \<le> sum_list (map size_pt ts)" using member_le_sum_list by fastforce
  then show "((ts ! x, split_marks ts ms ! x), Prod A ts, ms) \<in> measure (\<lambda>(t, ms). size_pt t)" by simp
qed


text \<open>The key counting bound: a marking of size \<open>> b ^ k\<close> forces more than \<open>k\<close> branch points, where
  \<open>b\<close> bounds the node arities.\<close>

lemma mcount_le_pow_heavy_path:
  "\<lbrakk> parse_tree P t; length ms = length (fringe t); (\<forall>(A, \<alpha>) \<in> P. length \<alpha> \<le> b) \<rbrakk> \<Longrightarrow>
   mcount ms \<le> b ^ length (heavy_path t ms)"
proof (induction t arbitrary: ms)
  case (Sym s)
  then have "length ms = 1" by simp
  moreover have "mcount ms \<le> length ms" by (rule count_le_length)
  moreover have "b ^ length (heavy_path (Sym s) ms) = 1" by simp
  ultimately show ?case by linarith
next
  case (Prod A ts)
  show ?case
  proof (cases "ts = []")
    case True
    with Prod.prems(2) show ?thesis by simp
  next
    case tsne: False
    let ?j = "hidx ts ms"
    let ?sms = "split_marks ts ms"
    have lenms: "length ms = length (fringes ts)" using Prod.prems(2) by simp
    have inP: "(A, map root ts) \<in> P" using Prod.prems(1) by simp
    have arity: "length ts \<le> b" using inP Prod.prems(3) by fastforce
    have jlt: "?j < length ts" using hidx_props[OF tsne] by blast
    have ptj: "parse_tree P (ts ! ?j)" using Prod.prems(1) nth_mem[OF jlt] by auto
    have lenj: "length (?sms ! ?j) = length (fringe (ts ! ?j))"
      using split_marks_nth_length[OF jlt lenms] .
    have IHj: "mcount (?sms ! ?j) \<le> b ^ length (heavy_path (ts ! ?j) (?sms ! ?j))"
      using Prod.IH[OF nth_mem[OF jlt] ptj lenj Prod.prems(3)] .
    have sum_eq: "mcount ms = sum_list (map mcount ?sms)" using mcount_split_marks[OF lenms] by simp
    have each_le: "\<forall>x \<in> set (map mcount ?sms). x \<le> mcount (?sms ! ?j)"
    proof
      fix x assume "x \<in> set (map mcount ?sms)"
      then obtain m where "m < length ts" "x = mcount (?sms ! m)"
        by (auto simp: in_set_conv_nth length_split_marks)
      thus "x \<le> mcount (?sms ! ?j)" using hidx_props[OF tsne] by blast
    qed
    have sum_le: "mcount ms \<le> length ts * mcount (?sms ! ?j)"
      using sum_eq sum_list_bound[OF each_le] by (simp add: length_split_marks mult.commute)
    have termle: "mcount (?sms ! ?j) \<le> mcount ms"
    proof -
      have "mcount (?sms ! ?j) \<in> set (map mcount ?sms)"
        using jlt nth_mem by (auto simp add: length_split_marks)
      then have "mcount (?sms ! ?j) \<le> sum_list (map mcount ?sms)"
        using member_le_sum_list by fastforce
      thus ?thesis using sum_eq by simp
    qed
    show ?thesis
    proof (cases "mcount (?sms ! ?j) < mcount ms")
      case True
      have bl: "heavy_path (Prod A ts) ms = [] # map ((#) ?j) (heavy_path (ts ! ?j) (?sms ! ?j))"
        using tsne True by (simp add: Let_def)
      have "mcount ms \<le> length ts * mcount (?sms ! ?j)" by (rule sum_le)
      also have "\<dots> \<le> b * mcount (?sms ! ?j)" by (rule mult_le_mono1[OF arity])
      also have "\<dots> \<le> b * b ^ length (heavy_path (ts ! ?j) (?sms ! ?j))" by (rule mult_le_mono2[OF IHj])
      also have "\<dots> = b ^ length (heavy_path (Prod A ts) ms)" using bl by simp
      finally show ?thesis .
    next
      case False
      then have eq: "mcount (?sms ! ?j) = mcount ms" using termle by simp
      have bl: "heavy_path (Prod A ts) ms = map ((#) ?j) (heavy_path (ts ! ?j) (?sms ! ?j))"
        using tsne False by (simp add: Let_def)
      have "mcount ms = mcount (?sms ! ?j)" using eq by simp
      also have "\<dots> \<le> b ^ length (heavy_path (ts ! ?j) (?sms ! ?j))" by (rule IHj)
      also have "\<dots> = b ^ length (heavy_path (Prod A ts) ms)" using bl by simp
      finally show ?thesis .
    qed
  qed
qed


text \<open>Every branch point recorded by \<open>heavy_path\<close> is a genuine node of \<open>t\<close>, and (for a parse tree) it
  carries a nonterminal of the grammar.\<close>

lemma heavy_path_entry:
  "\<lbrakk> parse_tree P t; p \<in> set (heavy_path t ms) \<rbrakk> \<Longrightarrow>
   p \<in> Pos_pt t \<and> (\<exists>X \<in> Nts P. root (sub_pt t p) = Nt X)"
proof (induction t ms arbitrary: p rule: heavy_path.induct)
  case (1 s ms) thus ?case by simp
next
  case (2 A ts ms)
  show ?case
  proof (cases "ts = []")
    case True thus ?thesis using "2.prems"(2) by simp
  next
    case False
    have jlt: "hidx ts ms < length ts" using hidx_props[OF False] by blast
    have ptch: "parse_tree P (ts ! hidx ts ms)" using "2.prems"(1) nth_mem[OF jlt] by auto
    have inP: "(A, map root ts) \<in> P" using "2.prems"(1) by simp
    from "2.prems"(2) False
    have "p = [] \<or> p \<in> (#) (hidx ts ms) ` set (heavy_path (ts ! hidx ts ms) (split_marks ts ms ! hidx ts ms))"
         (is "?A \<or> ?B")
      by (auto simp: Let_def split: if_split_asm)
    then show ?thesis
    proof
      assume ?A
      thus ?thesis using inP by (auto simp: Nts_Lhss_Rhs_Nts Lhss_def)
    next
      assume ?B
      then obtain p' where p':
        "p = hidx ts ms # p'" "p' \<in> set (heavy_path (ts ! hidx ts ms) (split_marks ts ms ! hidx ts ms))"
        by auto
      from "2.IH"[OF False refl ptch p'(2)] show ?thesis using jlt p'(1) by simp
    qed
  qed
qed


text \<open>The branch points lie on a single root-to-leaf path, so their addresses form a strictly
  nested chain: a later entry's address properly extends an earlier one's.\<close>

lemma heavy_path_chain:
  "\<lbrakk> i < k; k < length (heavy_path t ms) \<rbrakk> \<Longrightarrow>
   \<exists>r. r \<noteq> [] \<and> heavy_path t ms ! k = heavy_path t ms ! i @ r"
proof (induction t ms arbitrary: i k rule: heavy_path.induct)
  case (1 s ms) thus ?case by simp
next
  case (2 A ts ms)
  show ?case
  proof (cases "ts = []")
    case True thus ?thesis using "2.prems"(2) by simp
  next
    case False
    let ?j = "hidx ts ms"
    let ?hp = "heavy_path (ts ! ?j) (split_marks ts ms ! ?j)"
    let ?rec = "map ((#) ?j) ?hp"
    have IHc: "\<And>i k. i < k \<Longrightarrow> k < length ?hp \<Longrightarrow> \<exists>r. r \<noteq> [] \<and> ?hp ! k = ?hp ! i @ r"
      using "2.IH"[OF False refl] by blast
    show ?thesis
    proof (cases "mcount (split_marks ts ms ! ?j) < mcount ms")
      case True
      have bl: "heavy_path (Prod A ts) ms = [] # ?rec" using False True by (simp add: Let_def)
      show ?thesis
      proof (cases i)
        case 0
        obtain m where k: "k = Suc m" using "2.prems"(1) 0 by (cases k) auto
        have m: "m < length ?hp" using "2.prems"(2) bl k by simp
        show ?thesis using bl k 0 m by (intro exI[of _ "?j # ?hp ! m"]) simp
      next
        case (Suc i')
        obtain k' where k: "k = Suc k'" using "2.prems"(1) Suc by (cases k) auto
        have ik: "i' < k'" using "2.prems"(1) Suc k by simp
        have kl: "k' < length ?hp" using "2.prems"(2) bl k by simp
        from IHc[OF ik kl] obtain r where r: "r \<noteq> []" "?hp ! k' = ?hp ! i' @ r" by blast
        show ?thesis using bl k Suc kl ik r by (intro exI[of _ r]) simp
      qed
    next
      case False
      have bl: "heavy_path (Prod A ts) ms = ?rec" using \<open>ts \<noteq> []\<close> False by (simp add: Let_def)
      have kl: "k < length ?hp" using "2.prems"(2) bl by simp
      from IHc[OF "2.prems"(1) kl] obtain r where r: "r \<noteq> []" "?hp ! k = ?hp ! i @ r" by blast
      show ?thesis using bl kl "2.prems"(1) r by (intro exI[of _ r]) simp
    qed
  qed
qed


text \<open>Aligning the global marking slice \<open>marks_pos\<close> with the child markings \<open>split_marks\<close> used by \<open>heavy_path\<close>:
  the explicit form of a child's slice, monotonicity of the mark count under slicing, and the
  one-step descent law for \<open>marks_pos\<close>.\<close>

lemma split_marks_nth:
  "\<lbrakk> i < length ts; length ms = length (fringes ts) \<rbrakk> \<Longrightarrow>
   split_marks ts ms ! i = take (length (fringe (ts ! i))) (drop (length (fringes (take i ts))) ms)"
proof (induction ts arbitrary: ms i)
  case Nil thus ?case by simp
next
  case (Cons t ts)
  show ?case
  proof (cases i)
    case 0 thus ?thesis by simp
  next
    case (Suc i')
    have a: "i' < length ts" using Cons.prems(1) Suc by simp
    have b: "length (drop (length (fringe t)) ms) = length (fringes ts)" using Cons.prems(2) by simp
    have "split_marks (t # ts) ms ! i = split_marks ts (drop (length (fringe t)) ms) ! i'"
      using Suc by simp
    also have "\<dots> = take (length (fringe (ts ! i')))
                      (drop (length (fringes (take i' ts))) (drop (length (fringe t)) ms))"
      using Cons.IH[OF a b] .
    also have "\<dots> = take (length (fringe ((t # ts) ! i)))
                      (drop (length (fringes (take i (t # ts)))) ms)"
      using Suc by (simp add: add.commute)
    finally show ?thesis .
  qed
qed

lemma mcount_marks_pos_le: "mcount (marks_pos t ms p) \<le> mcount ms"
  unfolding marks_pos_def
  by (metis append_take_drop_id count_list_append le_add1 trans_le_add2)

lemma marks_pos_split_marks:
  assumes "i < length ts" "length ms = length (fringes ts)" "q \<in> Pos_pt (ts ! i)"
  shows "marks_pos (Prod A ts) ms (i # q) = marks_pos (ts ! i) (split_marks ts ms ! i) q"
using fringe_end_bound[OF assms(3)] split_marks_nth[OF assms(1,2)]
by (simp add: marks_pos_def min_def drop_take add.commute)

text \<open>Marks strictly decrease down the chain of branch points: a later (deeper) entry has fewer
  marks under it than an earlier one — because each branch point's heaviest child (which contains
  all deeper entries) carries strictly fewer marks than the node itself.\<close>

lemma heavy_path_mark:
  "\<lbrakk> parse_tree P t; length ms = length (fringe t); i < k; k < length (heavy_path t ms) \<rbrakk> \<Longrightarrow>
   mcount (marks_pos t ms (heavy_path t ms ! k)) < mcount (marks_pos t ms (heavy_path t ms ! i))"
proof (induction t ms arbitrary: i k rule: heavy_path.induct)
  case (1 s ms) thus ?case by simp
next
  case (2 A ts ms)
  show ?case
  proof (cases "ts = []")
    case True thus ?thesis using "2.prems"(4) by simp
  next
    case False
    let ?j = "hidx ts ms"
    let ?smsj = "split_marks ts ms ! ?j"
    let ?hp = "heavy_path (ts ! ?j) ?smsj"
    let ?rec = "map ((#) ?j) ?hp"
    have jlt: "?j < length ts" using hidx_props[OF False] by blast
    have lenms: "length ms = length (fringes ts)" using "2.prems"(2) by simp
    have ptch: "parse_tree P (ts ! ?j)" using "2.prems"(1) nth_mem[OF jlt] by auto
    have lenj: "length ?smsj = length (fringe (ts ! ?j))" using split_marks_nth_length[OF jlt lenms] .
    have amc: "marks_pos (Prod A ts) ms (?j # ?hp ! m) = marks_pos (ts ! ?j) ?smsj (?hp ! m)"
      if "m < length ?hp" for m
    proof -
      have "?hp ! m \<in> Pos_pt (ts ! ?j)" using nth_mem[OF that] heavy_path_entry[OF ptch] by blast
      thus ?thesis using marks_pos_split_marks[OF jlt lenms] by blast
    qed
    have IHc: "\<And>i k. i < k \<Longrightarrow> k < length ?hp \<Longrightarrow>
                mcount (marks_pos (ts ! ?j) ?smsj (?hp ! k))
                  < mcount (marks_pos (ts ! ?j) ?smsj (?hp ! i))"
      using "2.IH"[OF False refl ptch lenj] by blast
    show ?thesis
    proof (cases "mcount ?smsj < mcount ms")
      case True
      have bl: "heavy_path (Prod A ts) ms = [] # ?rec" using False True by (simp add: Let_def)
      show ?thesis
      proof (cases i)
        case 0
        obtain m where "k = Suc m" using "2.prems"(3) 0 by (cases k) auto
        hence m: "m < length ?hp" using "2.prems"(4) bl by simp
        have "mcount (marks_pos (Prod A ts) ms (heavy_path (Prod A ts) ms ! k))
            = mcount (marks_pos (ts ! ?j) ?smsj (?hp ! m))"
          using bl \<open>k=_\<close> m amc[OF m] by simp
        also have "\<dots> \<le> mcount ?smsj" by (rule mcount_marks_pos_le)
        also have "\<dots> < mcount ms" using True .
        also have "mcount ms = mcount (marks_pos (Prod A ts) ms (heavy_path (Prod A ts) ms ! i))"
          using bl 0 "2.prems"(2) by (simp add: marks_pos_def)
        finally show ?thesis .
      next
        case (Suc i')
        obtain k' where "k = Suc k'" using "2.prems"(3) Suc by (cases k) auto
        have "i' < k'" using "2.prems"(3) Suc \<open>k=_\<close> by simp
        have kl: "k' < length ?hp" using "2.prems"(4) bl \<open>k=_\<close> by simp
        have il: "i' < length ?hp" using \<open>i' < k'\<close> kl by simp
        have "mcount (marks_pos (Prod A ts) ms (heavy_path (Prod A ts) ms ! k))
            = mcount (marks_pos (ts ! ?j) ?smsj (?hp ! k'))"
          using bl \<open>k=_\<close> kl amc[OF kl] by simp
        also note IHc[OF \<open>i' < k'\<close> kl]
        also have "mcount (marks_pos (ts ! ?j) ?smsj (?hp ! i'))
            = mcount (marks_pos (Prod A ts) ms (heavy_path (Prod A ts) ms ! i))"
          using bl Suc il amc[OF il] by simp
        finally show ?thesis .
      qed
    next
      case False
      have bl: "heavy_path (Prod A ts) ms = ?rec" using \<open>ts \<noteq> []\<close> False by (simp add: Let_def)
      have kl: "k < length ?hp" using "2.prems"(4) bl by simp
      have il: "i < length ?hp" using "2.prems"(3) kl by simp
      have "mcount (marks_pos (Prod A ts) ms (heavy_path (Prod A ts) ms ! k))
          = mcount (marks_pos (ts ! ?j) ?smsj (?hp ! k))"
        using bl kl amc[OF kl] by simp
      also have "\<dots> < mcount (marks_pos (ts ! ?j) ?smsj (?hp ! i))"
        using IHc[OF "2.prems"(3) kl] .
      also have "mcount (marks_pos (ts ! ?j) ?smsj (?hp ! i))
          = mcount (marks_pos (Prod A ts) ms (heavy_path (Prod A ts) ms ! i))"
        using bl il amc[OF il] by simp
      finally show ?thesis .
    qed
  qed
qed


text \<open>Marks under the \<open>i\<close>-th branch point are bounded by \<open>b ^ (number of branch points at or below
  it)\<close>, i.e. \<open>b ^ (length (heavy_path t ms) - i)\<close>. Choosing a branch point low on the path thus bounds
  the marks under it by a grammar-only constant.\<close>

lemma marks_bound:
  "\<lbrakk> parse_tree P t; length ms = length (fringe t); (\<forall>(A, \<alpha>) \<in> P. length \<alpha> \<le> b);
     i < length (heavy_path t ms) \<rbrakk> \<Longrightarrow>
   mcount (marks_pos t ms (heavy_path t ms ! i)) \<le> b ^ (length (heavy_path t ms) - i)"
proof (induction t ms arbitrary: i rule: heavy_path.induct)
  case (1 s ms) thus ?case by simp
next
  case (2 A ts ms)
  show ?case
  proof (cases "ts = []")
    case True thus ?thesis using "2.prems"(4) by simp
  next
    case False
    let ?j = "hidx ts ms"
    let ?smsj = "split_marks ts ms ! ?j"
    let ?hp = "heavy_path (ts ! ?j) ?smsj"
    let ?rec = "map ((#) ?j) ?hp"
    have jlt: "?j < length ts" using hidx_props[OF False] by blast
    have lenms: "length ms = length (fringes ts)" using "2.prems"(2) by simp
    have ptch: "parse_tree P (ts ! ?j)" using "2.prems"(1) nth_mem[OF jlt] by auto
    have lenj: "length ?smsj = length (fringe (ts ! ?j))" using split_marks_nth_length[OF jlt lenms] .
    have amc: "marks_pos (Prod A ts) ms (?j # ?hp ! m) = marks_pos (ts ! ?j) ?smsj (?hp ! m)"
      if "m < length ?hp" for m
    proof -
      have "?hp ! m \<in> Pos_pt (ts ! ?j)" using nth_mem[OF that] heavy_path_entry[OF ptch] by blast
      thus ?thesis using marks_pos_split_marks[OF jlt lenms] by blast
    qed
    have IHc: "\<And>i. i < length ?hp \<Longrightarrow>
                mcount (marks_pos (ts ! ?j) ?smsj (?hp ! i)) \<le> b ^ (length ?hp - i)"
      using "2.IH"[OF False refl ptch lenj "2.prems"(3)] by blast
    show ?thesis
    proof (cases "mcount ?smsj < mcount ms")
      case True
      have hp: "heavy_path (Prod A ts) ms = [] # ?rec" using False True by (simp add: Let_def)
      show ?thesis
      proof (cases i)
        case 0
        then show ?thesis
          using hp "2.prems"(2) mcount_le_pow_heavy_path[OF "2.prems"(1,2,3)]
          by (simp add: marks_pos_def)
      next
        case (Suc i')
        have il: "i' < length ?hp" using "2.prems"(4) hp Suc by simp
        show ?thesis using hp Suc il amc[OF il] IHc[OF il] by simp
      qed
    next
      case False
      have hp: "heavy_path (Prod A ts) ms = ?rec" using \<open>ts \<noteq> []\<close> False by (simp add: Let_def)
      have il: "i < length ?hp" using "2.prems"(4) hp by simp
      show ?thesis using hp il amc[OF il] IHc[OF il] by simp
    qed
  qed
qed

text \<open>\<^bold>\<open>The extraction lemma.\<close> For a parse tree whose fringe has more than \<open>b ^ card (Nts P)\<close> marked
  positions (where \<open>2 \<le> b\<close> bounds the right-hand-side lengths of \<open>P\<close>, hence the node arities), there
  are two nested nodes — the upper at \<open>pu\<close>, the lower at \<open>pu @ r\<close> with \<open>r \<noteq> []\<close> — carrying the
  \<^emph>\<open>same nonterminal\<close>, such that the marks strictly under the upper node but not under the lower one
  are nonempty (the context \<open>v x\<close> is marked) and the marks under the upper node are bounded by the
  grammar-only constant \<open>b ^ Suc (card (Nts P))\<close>.

  \<^emph>\<open>Proof.\<close> The mark threshold and \<open>mcount_le_pow_heavy_path\<close> force the heavy path to have more than
  \<open>card (Nts P)\<close> branch points; by \<open>heavy_path_entry\<close> their labels lie in \<open>Nts P\<close>, so pigeonhole on the
  bottom \<open>card (Nts P) + 1\<close> of them gives two with the same nonterminal. \<open>heavy_path_chain\<close> makes their
  addresses nested (\<open>pu\<close> and \<open>pu @ r\<close>); \<open>Pos_pt_decomp\<close>/\<open>sub_pt_append\<close> give the \<open>pump_pt\<close> shape;
  \<open>heavy_path_mark\<close> gives the marked context; \<open>marks_bound\<close> (with \<open>pu\<close> low on the path) gives the bound.\<close>

lemma Ogden_extract_tree:
  assumes pt: "parse_tree P t" and finP: "finite P"
    and lenfr: "length ms = length (fringe t)"
    and arity: "\<forall>(A, \<alpha>)\<in>P. length \<alpha> \<le> b"
    and b2: "2 \<le> b"
    and thresh: "b ^ card (Nts P) < mcount ms"
  shows "\<exists>pu r.
     pu \<in> Pos_pt t \<and> r \<in> Pos_pt (sub_pt t pu) \<and> r \<noteq> [] \<and>
     root (sub_pt (sub_pt t pu) r) = root (sub_pt t pu) \<and>
     mcount (marks_pos t ms (pu @ r)) < mcount (marks_pos t ms pu) \<and>
     mcount (marks_pos t ms pu) \<le> b ^ Suc (card (Nts P))"
proof -
  let ?hp = "heavy_path t ms"
  let ?L = "length ?hp"
  let ?c = "card (Nts P)"
  let ?S = "{?L - Suc ?c ..< ?L}"
  have finNts: "finite (Nts P)" using finP finite_Nts by blast
  have cL: "?c < ?L"
  proof -
    have "b ^ ?c < b ^ ?L"
      using thresh mcount_le_pow_heavy_path[OF pt lenfr arity] by (rule order.strict_trans2)
    thus ?thesis using b2 by (simp)
  qed
  have cardS: "card ?S = Suc ?c" using cL by simp
  \<comment> \<open>the nonterminal at a branch point is read off the tree, not stored in the path\<close>
  let ?lab = "\<lambda>m. root (sub_pt t (?hp ! m))"
  have labels: "?lab m \<in> Nt ` Nts P" if "m < ?L" for m
    using nth_mem[OF that] heavy_path_entry[OF pt] by blast
  have "\<not> inj_on ?lab ?S"
  proof
    assume inj: "inj_on ?lab ?S"
    have sub: "?lab ` ?S \<subseteq> Nt ` Nts P" using labels by fastforce
    have "card (?lab ` ?S) \<le> ?c" by (metis finNts sub surj_card_le)
    moreover have "card (?lab ` ?S) = Suc ?c" using inj cardS by (simp add: card_image)
    ultimately show False by simp
  qed
  then obtain x y where xy: "x \<in> ?S" "y \<in> ?S" "x \<noteq> y" "?lab x = ?lab y"
    unfolding inj_on_def by blast
  have "\<exists>i k. i < k \<and> i \<in> ?S \<and> k \<in> ?S \<and> ?lab i = ?lab k"
    using xy by (metis linorder_neqE_nat)
  then obtain i k where ik: "i < k" "i \<in> ?S" "k \<in> ?S" "?lab i = ?lab k" by blast
  have iL: "i < ?L" and kL: "k < ?L" using ik by auto
  let ?pu = "?hp ! i"
  from heavy_path_chain[OF ik(1) kL] obtain r where r: "r \<noteq> []" "?hp ! k = ?pu @ r" by blast
  have ei: "?pu \<in> Pos_pt t" using nth_mem[OF iL] heavy_path_entry[OF pt] by blast
  have "?hp ! k \<in> Pos_pt t" using nth_mem[OF kL] heavy_path_entry[OF pt] by blast
  hence ek: "?pu @ r \<in> Pos_pt t" using r(2) by simp
  have roots: "root (sub_pt (sub_pt t ?pu) r) = root (sub_pt t ?pu)"
    using ik(4) r(2) by (simp add: sub_pt_append)
  have m1: "mcount (marks_pos t ms (?pu @ r)) < mcount (marks_pos t ms ?pu)"
    using heavy_path_mark[OF pt lenfr ik(1) kL] r(2) by simp
  have m2: "mcount (marks_pos t ms ?pu) \<le> b ^ Suc ?c"
  proof -
    have "mcount (marks_pos t ms ?pu) \<le> b ^ (?L - i)" using marks_bound[OF pt lenfr arity iL] .
    also have "b ^ (?L - i) \<le> b ^ Suc ?c"
    proof (rule power_increasing)
      show "?L - i \<le> Suc ?c" using ik(2) by auto
      show "1 \<le> b" using b2 by simp
    qed
    finally show ?thesis .
  qed
  show ?thesis
    using ei ek r(1) roots m1 m2 Pos_pt_decomp by blast
qed

end
