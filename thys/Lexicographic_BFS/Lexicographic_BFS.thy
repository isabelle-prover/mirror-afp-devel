(*<*)
theory Lexicographic_BFS
  imports
    "HOL-Library.List_Lexorder"
    "Collections.ICF_Refine_Monadic"
    "Tree_Decomposition.Graph"
begin
(*>*)

section Preliminaries
subsection Triples
text \<open>Three indices meaning \<^term>\<open>c\<close> picked before \<^term>\<open>b\<close>, picked before \<^term>\<open>a\<close>.\<close>

abbreviation "triple \<sigma> ci bi ai \<equiv> ci < bi \<and> bi < ai \<and> ai < length \<sigma>"

subsection Lists
lemma nth_not_mem_take_if_ge: "\<lbrakk>i \<le> j; j < length xs; distinct xs\<rbrakk> \<Longrightarrow> xs ! j \<notin> set (take i xs)"
  by (metis distinct_take id_take_nth_drop not_distinct_conv_prefix set_take_subset_set_take 
      subset_code(1))

text \<open>We compare lists lexicographically.\<close>
lemma list_lt_iff_ind_lt: 
  fixes xs::"('c::linorder list)"
  assumes len_eq: "length xs = length ys"
  shows "xs < ys \<longleftrightarrow> (\<exists> i < length xs. xs ! i < ys ! i \<and> (\<forall>j<i . xs ! j = ys ! j))"
  using len_eq
proof (induct xs ys rule: list_induct2)
  case Nil thus ?case by simp
next
  \<comment> \<open>Shorthand for conclusion\<close>
  let ?exists_first_less = "\<lambda> xs ys. \<exists>i<length xs. xs ! i < ys ! i \<and> (\<forall>j<i. xs ! j = ys ! j)"
  case (Cons x xs y ys) 
  from Cons show ?case
  proof (intro iffI)
  next 
    assume "?exists_first_less (x#xs) (y#ys)"
    then obtain i where i_hyp: 
      "i<length (x#xs)" 
      "(x#xs) ! i < (y#ys)!i"  
      "\<forall>j<i. (x # xs) ! j = (y # ys) ! j"
      by blast
    then show "x # xs < y # ys"
    proof (cases i)
      case (Suc k)
      with i_hyp len_eq have "k < length xs"  
        and "xs ! k < ys ! k"  
        and "\<forall> j < k . xs ! j = ys ! j"
        by auto
      with Cons.hyps have "xs < ys" 
        by blast

      moreover from i_hyp Suc len_eq have "x = y" 
        by auto

      ultimately show ?thesis 
        by simp
    qed (simp add: i_hyp)
  next
    assume "x # xs < y # ys"
    with Cons.prems Cons_less_Cons consider "x < y" | (non_triv) "x = y" "xs < ys" 
      by blast
    then show "?exists_first_less (x#xs) (y#ys)"
    proof cases
      case non_triv
      have **: "\<forall> j < length xs . (x # xs) ! Suc j = xs ! j"  
        by simp
      with Cons.hyps non_triv obtain i 
        where "i < length xs" "xs!i < ys!i" 
          and *: "\<forall> j<i . xs ! j = ys ! j" 
        by blast
      hence "(x # xs) ! 0 = (y # ys) ! 0" 
        using \<open>x =y\<close> 
        by simp
      moreover have "\<forall> z zs . \<forall> i < length zs . zs ! i = (z # zs) ! Suc i" 
        by simp
      hence "\<forall> j < i . (x # xs) ! Suc j = (y # ys) ! Suc j" 
        using * \<open>i < length xs\<close> \<open>length xs = length ys\<close> 
        by auto
      ultimately have "\<forall> j < Suc i . (x#xs) ! j = (y # ys) ! j" 
        by (metis Suc_less_eq old.nat.exhaust)

      with \<open>i < length xs\<close> \<open>xs!i < ys ! i\<close> show ?thesis 
        by (intro exI[where x="Suc i"]) simp
    qed (auto)
  qed
qed

lemma prev_lt_if_ind_gt:
  fixes xs :: "'c::linorder list"
  assumes "length xs = length ys"
    and "i < length xs"
    and "xs \<le> ys"
    and "xs!i > ys!i"
  shows "\<exists> j < i . xs!j < ys!j"
  using assms(1,3,4) by (metis list_lt_iff_ind_lt not_less_iff_gr_or_eq order_le_imp_less_or_eq)

context Graph
begin

abbreviation is_arc :: "'a \<Rightarrow> 'a \<Rightarrow> bool" (infixl "\<sim>" 60) where "v\<sim>w \<equiv> (v,w) \<in> E"
abbreviation is_not_arc :: "'a \<Rightarrow> 'a \<Rightarrow> bool" (infixl "\<sim>*" 60) where "v \<sim>* w \<equiv> \<not> v\<sim>w"

section \<open>Implementation and Characterization\<close>

text \<open>The LexBFS algorithm, adapted as closely as possible from Algorithm 1 of Corneil et al.~\<^cite>\<open>CorneilHPT24\<close>:\<close>
definition lexbfs where "lexbfs = do { 
  (i, U, \<L>, \<sigma>) \<leftarrow> WHILE\<^sub>T (\<lambda>(i, U, \<L>, \<sigma>). U \<noteq> {}) (\<lambda>(i, U, \<L>, \<sigma>). do {
    x <- RES {x \<in> U. \<L> x = Max (\<L> ` U)};
    let U = U - {x};
    let \<L> = (\<lambda>y. if y \<in> U \<and> x \<sim> y then \<L> y @ [i] else \<L> y);
    RETURN (i - 1, U, \<L>, \<sigma> @ [x]) 
}) (card V, V, \<lambda> _ . [], []);
  RETURN \<sigma> 
}"

text \<open>The LexBFS property.\<close>
definition "lexbfs_prop \<sigma> \<equiv>
  \<forall> ic ib ia. triple \<sigma> ic ib ia \<and> \<sigma>!ic \<sim> \<sigma>!ia \<and> \<sigma>!ic \<sim>* \<sigma>!ib 
    \<longrightarrow> (\<exists>id<ic.  \<sigma>!id \<sim>* \<sigma>!ia  \<and>  \<sigma>!id \<sim> \<sigma>!ib)"

text \<open>For \<^term>\<open>lexbfs_prop\<close> to be an actual characterization, we need the additional assumption that
the elements of \<^term>\<open>\<sigma>\<close> correspond precisely to the vertices of \<^term>\<open>V\<close>.\<close>
definition "is_lexbfs \<sigma> \<longleftrightarrow> distinct \<sigma> \<and> set \<sigma> = V \<and> lexbfs_prop \<sigma>"


section \<open>Soundness\<close>
text \<open>In this section we prove soundness of the LexBFS algorithm with respect to the specification
\<^term>\<open>is_lexbfs\<close>. In other words, we show \<^term>\<open>lexbfs \<le> SPEC is_lexbfs\<close>.\<close>


subsection \<open>The binary algorithm and its soundness\<close>

text \<open>The algorithm with \<^term>\<open>\<L>\<close> replaced by the binary label function \<^term>\<open>\<B>\<close>. We will, however,
define the algorithm's invariants before defining the algorithm.\<close>
text \<open>Convention: We use \<^term>\<open>\<B>\<close> for the binary label function, and \<^term>\<open>\<L>\<close> for the ordinary label function.\<close>

definition "partition_V U \<sigma> \<equiv> distinct \<sigma> \<and> U \<union> set \<sigma> = V \<and> U \<inter> set \<sigma> = {}"
lemma partition_V_empty[simp]: "partition_V V []"
  by (simp add: partition_V_def)

lemma U_finite_if_partition_V: "partition_V U \<sigma> \<Longrightarrow> finite U"
  by (metis partition_V_def Un_upper1 finite_subset finite_vertex_set)

lemma len_sigma_if_partition_V: "partition_V U \<sigma> \<Longrightarrow> length \<sigma> = card (set \<sigma>)"
  by (metis partition_V_def distinct_card)

lemma card_V_split_if_partition_V: "partition_V U \<sigma> \<Longrightarrow> card V = card U + length \<sigma>" 
  using card_Un_disjoint[where A=U and B="set \<sigma>"]
  by (auto simp add: partition_V_def U_finite_if_partition_V len_sigma_if_partition_V)

text \<open>This states that, if we look at any element \<^text>\<open>y \<in> \<sigma>\<close>
and \<^term>\<open>x\<close> later than \<^term>\<open>y\<close> (either to the right of \<^term>\<open>y\<close> in \<^term>\<open>\<sigma>\<close>, or not in \<^term>\<open>\<sigma>\<close> at all),
then \<^term>\<open>x\<close> must have a less-or-equal \<^term>\<open>\<B>\<close>-label value, if we truncate \<^term>\<open>\<B>\<close> to the point where \<^term>\<open>y\<close> was added.\<close>

definition "label_le_earlier \<B> \<sigma> \<equiv>
  \<forall>iy<length \<sigma>. \<forall>x\<in>V - set (take iy \<sigma>). take iy (\<B> (\<sigma> ! iy)) \<ge> take iy (\<B> x)"

lemma label_le_earlierD[simp]:
  "\<lbrakk>label_le_earlier \<B> \<sigma>; iy < length \<sigma>; x \<in> V - set (take iy \<sigma>)\<rbrakk> 
  \<Longrightarrow> take iy (\<B> (\<sigma>!iy)) \<ge> take iy (\<B> x)"
  by (simp add: label_le_earlier_def)



text \<open>States that each entry of \<^term>\<open>\<B> x\<close> determines whether a particular
vertex in \<^term>\<open>\<sigma>\<close> is connected to \<^term>\<open>x\<close> or not.\<close>
definition "label_iff_connected \<B> \<sigma> \<equiv> \<forall> ix<length \<sigma>. \<forall>y. (\<B> y)!ix \<longleftrightarrow> (\<sigma>!ix)\<sim>y"
lemma label_iff_connectedD[simp]:
  "\<lbrakk>label_iff_connected \<B> \<sigma>; iy < length \<sigma>\<rbrakk> \<Longrightarrow> \<B> x!iy \<longleftrightarrow> (\<sigma>!iy)\<sim>x"
  by (simp add: label_iff_connected_def)

definition "label_len_eq \<B> \<sigma> \<equiv> \<forall> x . length (\<B> x) = length \<sigma>"
text \<open>This simp rule chooses \<^term>\<open>length \<sigma>\<close> as simplest representation, and helps a lot in
automating the proofs.\<close>
lemma len_eq_sigma_if_label_len_eq[simp]: "label_len_eq \<B> \<sigma> \<Longrightarrow> length (\<B> x) = length \<sigma>"
  by (simp add: label_len_eq_def)

lemma len_take_eq_if_label_len_eq: 
  "label_len_eq \<B> \<sigma> \<Longrightarrow> length (take i (\<B> x)) = length (take i (\<B> y))"  
  by simp


text \<open>Combining the invariants.\<close>
definition "lexbfs_bin_INV \<equiv> \<lambda>(U, \<B>, \<sigma>) .
  partition_V U \<sigma>
  \<and> label_le_earlier \<B> \<sigma>
  \<and> label_iff_connected \<B> \<sigma>
  \<and> label_len_eq \<B> \<sigma>"

text \<open>The refine WHILE procedure requires writing \<^term>\<open>lexbfs_bin_INV\<close> as a function on a tuple.
This unfortunately turns unfolding \<^term>\<open>lexbfs_bin_INV\<close> into a case statement with a single case.
This lemma automatically unfolds \<^term>\<open>lexbfs_bin_INV\<close> into the auxiliary invariants.\<close>
lemma INV_iff[iff]: 
  "lexbfs_bin_INV (U, \<B>, \<sigma>) 
  \<longleftrightarrow> partition_V U \<sigma> \<and> label_le_earlier \<B> \<sigma> \<and> label_iff_connected \<B> \<sigma> \<and> label_len_eq \<B> \<sigma>"
  by (simp add: lexbfs_bin_INV_def)


text \<open>Finally, the binary version of the LexBFS algorithm.\<close>
definition lexbfs_bin where "lexbfs_bin = do {
      (U, \<B>, \<sigma>) \<leftarrow> WHILE\<^sub>T\<^bsup>lexbfs_bin_INV\<^esup> (\<lambda>(U, \<B>, \<sigma>). U \<noteq> {}) (\<lambda>(U, \<B>, \<sigma>). do {
      x <- RES {x \<in> U. \<B> x = Max (\<B> ` U)};
      let U = U - {x};
      let \<B> = (\<lambda>y. \<B> y @ [x\<sim>y]);
      RETURN (U, \<B>, \<sigma> @ [x])
}) (V, \<lambda> _ . [], []);
     RETURN \<sigma> 
}"



subsubsection \<open>Preservation of invariants\<close>
text \<open>We start with the main point of the invariants -- if the invariants hold for the terminal
case (where \<^term>\<open>U = {}\<close>), then the output satisfies \<^term>\<open>is_lexbfs\<close>. The remaining work will then be showing
that the invariants are preserved.\<close>
lemma lexbfs_prop_if_INV:
  assumes eq_V: "partition_V {} \<sigma>" 
    and aux1: "label_le_earlier \<B> \<sigma>" 
    and aux2: "label_iff_connected \<B> \<sigma>" 
    and aux3: "label_len_eq \<B> \<sigma>" 
  shows "lexbfs_prop \<sigma>" 
  unfolding lexbfs_prop_def
proof (intro allI impI)
  fix ic ib ia 
  let ?a = "\<sigma>!ia" and ?b = "\<sigma>!ib" and ?c = "\<sigma>!ic" 
    and ?\<B>_b = "\<lambda>x . take ib (\<B> x)" \<comment> \<open>\<^term>\<open>\<B>\<close> function truncated at moment before \<^text>\<open>?b\<close> added\<close>
  assume "triple \<sigma> ic ib ia \<and>  ?c \<sim> ?a \<and> ?c \<sim>* ?b"
  hence triple: "triple \<sigma> ic ib ia" and "?c \<sim> ?a" "?c \<sim>* ?b" 
    by simp_all
  from triple eq_V have "?a \<notin> set (take ib \<sigma>)" 
    using partition_V_def 
    by (simp add: nth_not_mem_take_if_ge)
  with triple eq_V have "?a \<in> V - set (take ib \<sigma>)"  
    using partition_V_def 
    by auto
  with aux1 triple have "?\<B>_b ?b \<ge> ?\<B>_b ?a" 
    by simp 

  moreover from aux2 triple \<open>?c\<sim>?a\<close> \<open>?c\<sim>*?b\<close> have "\<B> ?b !ic < \<B> ?a !ic" 
    by simp
  with triple have "?\<B>_b ?b !ic < ?\<B>_b ?a !ic" 
    by simp  

  moreover from aux3 triple have "ic < length (?\<B>_b ?b)"
    by simp

  ultimately have "\<exists> id < ic . ?\<B>_b ?b !id > ?\<B>_b ?a !id"
    by (metis aux3 len_take_eq_if_label_len_eq prev_lt_if_ind_gt)
  then obtain id where "id < ic" "?\<B>_b ?a !id < ?\<B>_b ?b !id" 
    by metis
  from \<open>id < ic\<close> triple have \<open>triple \<sigma> id ib ia\<close> 
    by simp
  let ?d = "\<sigma>!id"
  from \<open>?\<B>_b ?a !id < ?\<B>_b ?b !id\<close> \<open>triple \<sigma> id ib ia\<close> have "\<B> ?a !id < \<B> ?b !id" 
    by simp
  with \<open>triple \<sigma> id ib ia\<close>  aux2 have "?d\<sim>?b \<and> ?d\<sim>*?a" 
    by simp
  with \<open>id < ic\<close> show "\<exists>id<ic. \<sigma>!id \<sim>* \<sigma>!ia \<and> \<sigma>!id \<sim> \<sigma>!ib" 
    by metis
qed


lemma is_lexbfs_if_INV: 
  "lexbfs_bin_INV ({}, \<B>, \<sigma>) \<Longrightarrow> is_lexbfs \<sigma>"
  unfolding is_lexbfs_def using lexbfs_prop_if_INV partition_V_def 
  by blast


text \<open>The following lemmas show that if an auxiliary invariant holds, then it also holds during the
next step of the while loop.\<close>
lemma partition_V_next:
  "\<lbrakk>partition_V U \<sigma>; x \<in> U\<rbrakk> \<Longrightarrow> partition_V (U - {x}) (\<sigma>@[x])"
  by (auto simp add: partition_V_def)

lemma label_le_earlier_next: 
  assumes partition: "partition_V U \<sigma>"
    and aux1: "label_le_earlier \<B> \<sigma>" 
    and aux3: "label_len_eq \<B> \<sigma>"
    and "\<B> a = Max (\<B> ` U)"
  shows "label_le_earlier (\<lambda>y. \<B> y @[a\<sim>y]) (\<sigma>@[a])"
  unfolding label_le_earlier_def 
proof safe
  fix iy x 
  let ?y = "(\<sigma> @ [a]) !iy" \<comment> \<open>Vertex obtained from index \<^term>\<open>iy\<close>\<close>
  let ?\<B>_next = "\<lambda>z . \<B> z @[a\<sim>z]" \<comment> \<open>\<^term>\<open>\<B>\<close> updated by appending whether vertex is connected to \<^term>\<open>a\<close>\<close>
  assume "iy < length (\<sigma> @ [a])" 
    and "x \<notin> set (take iy (\<sigma> @ [a]))" 
    and "x \<in> V"
  show "take iy (?\<B>_next x) \<le> take iy (?\<B>_next ?y)" 
  proof cases
    assume "length \<sigma> = iy" 
    with partition \<open>x \<in> V\<close> \<open>x \<notin> set (take iy (\<sigma>@[a]))\<close>  have "x \<in> U" 
      by (auto simp add: partition_V_def)
    with \<open>\<B> a = Max (\<B> ` U)\<close> have "\<B> x  \<le> \<B> a" 
      using partition 
      by (simp add: U_finite_if_partition_V)

    moreover from \<open>length \<sigma> = iy\<close> aux3 have "\<forall> z . take iy (?\<B>_next z) = \<B> z"
      by simp

    moreover from \<open>length \<sigma> = iy\<close> have "?y = a" 
      by auto

    ultimately show ?thesis 
      by simp
  next
    assume "length \<sigma> \<noteq> iy"
    with \<open>iy < length (\<sigma> @ [a])\<close> have "iy < length \<sigma>" 
      by simp
    with aux1 \<open>x \<in> V\<close> \<open>x \<notin> set (take iy (\<sigma> @ [a]))\<close> have "take iy (\<B> ?y) \<ge> take iy (\<B> x)" 
      by simp
    with \<open>iy < length \<sigma>\<close> aux3 show ?thesis 
      by simp
  qed
qed


lemma label_iff_connected_next: 
  assumes aux2: "label_iff_connected \<B> \<sigma>" and aux3: "label_len_eq \<B> \<sigma>"
  shows "label_iff_connected (\<lambda>y. \<B> y @[a\<sim>y]) (\<sigma>@[a])"
  unfolding label_iff_connected_def
proof (intro allI impI)
  fix iy x assume "iy < length (\<sigma>@[a])"
  then consider (lt) "iy < length \<sigma>" | (eq) "iy = length \<sigma>" 
    by fastforce
  thus "(\<B> x @[a\<sim>x])!iy = (\<sigma>@[a])!iy \<sim>x"
  proof cases
    case lt
    with aux2 aux3 show ?thesis 
      by simp
  next 
    case eq
    with aux3 have "length (\<B> x) = iy" 
      by simp
    with eq show ?thesis 
      by (metis nth_append_length)
  qed
qed


lemma label_len_eq_next:
  "label_len_eq \<B> \<sigma> \<Longrightarrow> label_len_eq (\<lambda>y. \<B> y @ [x\<sim>y]) (\<sigma>@[x])"
  unfolding label_len_eq_def 
  by simp

subsection \<open>Soundness of \<^term>\<open>lexbfs_bin\<close>\<close>
proposition lexbfs_bin_sound: "lexbfs_bin \<le> SPEC is_lexbfs" 
  unfolding lexbfs_bin_def  
  apply (refine_vcg WHILEIT_rule[where I="lexbfs_bin_INV" and R="measure (\<lambda> (U, \<B>, \<sigma>) . card U)"])
  subgoal \<comment> \<open>Wellfoundedness of measure\<close>
    by simp           
  subgoal \<comment> \<open>Initialization: \<^term>\<open>lexbfs_bin_INV\<close> holds for initial state\<close>
    by (simp add: partition_V_def label_le_earlier_def 
        label_iff_connected_def label_len_eq_def) 
  subgoal \<comment> \<open>Preservation: \<^term>\<open>lexbfs_bin_INV\<close> preserved at each WHILE-step\<close>
    by (auto simp add: partition_V_next label_le_earlier_next 
        label_iff_connected_next label_len_eq_next)
  subgoal \<comment> \<open>Termination: measure strictly decreases\<close> 
    by clarify (simp add: U_finite_if_partition_V card_gt_0_iff)
  subgoal \<comment> \<open>Soundness: \<^term>\<open>lexbfs_bin_INV\<close> on terminal state implies \<^term>\<open>is_lexbfs\<close>\<close>
    by (auto simp add: is_lexbfs_if_INV)
  done


subsection \<open>\<^term>\<open>lexbfs\<close> refines \<^term>\<open>lexbfs_bin\<close>\<close>
text \<open>For ease, we use an intermediate algorithm, where each label is also updated outside of \<^term>\<open>U\<close>.\<close>
definition lexbfs_helper where "lexbfs_helper = do {
      (i, U, \<L>, \<sigma>) \<leftarrow> WHILE\<^sub>T (\<lambda>(i, U, \<L>, \<sigma>). U \<noteq> {}) (\<lambda>(i, U, \<L>, \<sigma>). do {
       x <- RES {x \<in> U. \<L> x = Max (\<L> ` U)};
       let U = U - {x};
       \<comment> \<open>Also updates vertices already checked\<close>
       let \<L> = (\<lambda>y. if x \<sim> y then \<L> y @ [i] else \<L> y);
       RETURN (i - 1, U, \<L>, \<sigma> @ [x])
}) (card V, V, \<lambda> _ . [], []);
     RETURN \<sigma> 
}"


text \<open>Transforms the list of Booleans by placing \<^term>\<open>V\<close>-index on \<^term>\<open>True\<close>, and removing \<^term>\<open>False\<close>.\<close>
fun transform_bin :: "nat \<Rightarrow> bool list \<Rightarrow> nat list" where
  "transform_bin _ [] = []" |
  "transform_bin n (False#xs) = transform_bin (n-1) xs"|
  "transform_bin n (True#xs) = n # transform_bin (n-1) xs"


lemma transform_bin_split[simp]: "transform_bin n (xs @ ys) = transform_bin n xs @ transform_bin (n - length xs) ys"
  by (induct n xs rule: transform_bin.induct) simp_all

lemma hd_transform_bin_le[dest]: "transform_bin n xs = a # as \<Longrightarrow> a \<le> n"
  by (induction n xs rule: transform_bin.induct) simp_all

text \<open>A rephrasing of \<^term>\<open>transform_bin (Suc n) (x#xs)\<close> and \<^term>\<open>transform_bin (Suc n) (y#ys)\<close>,
  when \<^term>\<open>x<y\<close>, i.e. \<^term>\<open>x=False\<close> and \<^term>\<open>y=True\<close>.\<close>
lemma transform_bin_decreasing[simp]: "transform_bin n xs < Suc n # transform_bin n ys" 
  by (cases "transform_bin n xs") auto

proposition transform_bin_le_iff: 
  "\<lbrakk>length xs = length ys; length ys \<le> n\<rbrakk> \<Longrightarrow>  xs \<le> ys \<longleftrightarrow> transform_bin n xs \<le> transform_bin n ys"
proof (induct xs ys arbitrary: n rule: list_induct2)
  case (Cons x xs y ys)
  thus ?case proof (cases n)
    case (Suc k) \<comment> \<open>\<^term>\<open>n = Suc k\<close>\<close>
    with Cons have hyp: "transform_bin k xs \<le> transform_bin k ys \<longleftrightarrow> xs \<le> ys" 
      by simp
    from Cons_le_Cons have
      "x#xs \<le> y#ys \<longleftrightarrow> x < y \<or> x = y \<and> xs \<le> ys" 
      "\<not> x#xs \<le> y#ys \<longleftrightarrow> x > y \<or> x = y \<and> xs > ys" 
      by auto
    moreover {
      assume  "x<y"  
      hence "transform_bin n (x#xs) < transform_bin n (y#ys)" 
        by (simp add: Suc)
      hence   "transform_bin n (x#xs) \<le> transform_bin n (y#ys)" 
        by simp
    }
    moreover { 
      assume "x=y" "xs\<le>ys"
      with hyp have "transform_bin n (x#xs) \<le> transform_bin n (y#ys)" 
        by (auto simp add: Suc)
    }
    moreover {
      assume "x=y" "xs > ys"
      with hyp have "transform_bin n (x#xs) > transform_bin n (y#ys)" 
        by (auto simp add: Suc)
    }
    moreover {
      assume  "x>y"  
      hence "transform_bin n (x#xs) > transform_bin n (y#ys)" 
        by (simp add: Suc)
    }
    ultimately show ?thesis using not_le by blast
  qed simp
qed simp

text \<open>Maps the binary label function \<^term>\<open>\<B>\<close> to the ordinary label function \<^term>\<open>\<L>\<close>,
  except this \<^term>\<open>\<L>\<close> also updates value of vertices already processed.\<close>
abbreviation "transform_B \<B> x \<equiv> transform_bin (card V) (\<B> x)"

lemma transform_B_refl_Max: "\<lbrakk>partition_V U \<sigma>; label_len_eq \<B> \<sigma>; x \<in> U\<rbrakk> 
  \<Longrightarrow> \<B> x = Max (\<B> ` U) \<longleftrightarrow>  transform_B \<B> x = Max (transform_B \<B> ` U)"
  using transform_bin_le_iff[where xs = "\<B> _" and ys ="\<B> _" and n="card V"]
  by (simp add: card_V_split_if_partition_V  U_finite_if_partition_V len_sigma_if_partition_V 
      eq_Max_iff memb_imp_not_empty)


text \<open>Note: The \<^term>\<open>Id\<close> allows us to specify what relation these algorithms are equal through.
So the outer monad (that returns \<^term>\<open>\<sigma>\<close> after while loop exits) is completely equal, while the WHILE
loops are refined through the relation below.\<close>
abbreviation "R_helper_bin \<equiv> {(b, (U, \<B>, \<sigma>)). b = (card U, U, transform_B \<B>, \<sigma>)}"

lemma lexbfs_helper_refines_lexbfs_bin: "lexbfs_helper \<le> \<Down> Id lexbfs_bin"
  unfolding lexbfs_helper_def lexbfs_bin_def
  apply (refine_rcg WHILET_refine'[where R = R_helper_bin])
  subgoal \<comment> \<open>Initialization: Initial states related\<close>
    by simp
  subgoal \<comment> \<open>Termination: Related states exit WHILE loop at same time\<close>
    by simp
  subgoal \<comment> \<open>Step: Related states refine\<close> 
    by (auto simp add: transform_B_refl_Max) 
  subgoal \<comment> \<open>Preservation: WHILE loop preserves relation\<close>
    by (auto simp add: card_V_split_if_partition_V)
  subgoal \<comment> \<open>Return: Related states return same list at end\<close>
    by simp
  done

text \<open>The relation that identifies \<^term>\<open>lexbfs_helper\<close> and \<^term>\<open>lexbfs\<close>. Note that this relation is symmetric,
so we can reuse it later when we show \<^term>\<open>lexbfs_helper \<le> lexbfs\<close>.\<close>
abbreviation "R_lexbfs_helper \<equiv> {((i, U, \<L>, \<sigma>), (i', U', \<L>', \<sigma>')) . 
  i = i' \<and> U = U' \<and> \<sigma> = \<sigma>' \<and> (\<forall> x \<in> U' . \<L> x = \<L>' x)}"

lemma lexbfs_refines_lexbfs_helper: "lexbfs \<le> \<Down> Id lexbfs_helper"
  unfolding lexbfs_def lexbfs_helper_def
  by (refine_rcg  WHILET_refine[where R = R_lexbfs_helper]) auto 

subsection \<open>Soundness of \<^term>\<open>lexbfs\<close>\<close>
text \<open>Combining the previous results, and using transitivity of refinement, we can now show that
LexBFS is sound with regard to the specification \<^term>\<open>is_lexbfs\<close>. In other words: Any list that can be
produced by the \<^term>\<open>lexbfs\<close> algorithm satisfies the \<^term>\<open>lexbfs_prop\<close>.\<close>
theorem lexbfs_sound: "lexbfs \<le> SPEC is_lexbfs"
  using 
    lexbfs_bin_sound 
    lexbfs_helper_refines_lexbfs_bin
    lexbfs_refines_lexbfs_helper
  by simp



section \<open>Completeness\<close>
subsection \<open>Completeness of \<^term>\<open>lexbfs_bin\<close>\<close>
subsubsection \<open>Reconstructing the state of \<^term>\<open>lexbfs_bin\<close>\<close>
text \<open>By definition of the binary label-function \<^term>\<open>\<B>\<close>, and as indicated by the invariant
\<^term>\<open>label_iff_connected\<close>, it is possible and easy to obtain \<^term>\<open>\<B>\<close> from the currently picked vertices \<^term>\<open>\<sigma>\<close>.\<close>
definition "construct_B \<sigma> y \<equiv>  map (\<lambda>x. x\<sim>y) \<sigma>"

lemma construct_B_empty[simp]: "construct_B [] = (\<lambda> _ . []) "
  unfolding construct_B_def 
  by simp_all

lemma construct_B_tail[simp]: "construct_B (\<sigma>@[x]) y = construct_B \<sigma> y @ [x\<sim>y]"
  by (simp add: construct_B_def)

text \<open>The constructed \<^term>\<open>\<B>\<close> automatically satisfies two of our auxiliary invariants:
\<^term>\<open>label_len_eq\<close> and \<^term>\<open>label_iff_connected\<close>.\<close>
lemma construct_B_iff_connected: 
  "i < length \<sigma> \<Longrightarrow> construct_B \<sigma> a ! i < construct_B \<sigma> b ! i \<longleftrightarrow> \<sigma>!i \<sim>* a \<and> \<sigma>!i \<sim>b"
  by (simp add: construct_B_def)

lemma construct_B_label_iff_connected: "label_iff_connected (construct_B \<sigma>) \<sigma>"
  by (simp add: construct_B_def label_iff_connected_def)

text \<open>By making this a simp rule, we also easily obtain that
  \<^term>\<open>length (construct_B \<sigma> x) = length (construct_B \<sigma> y)\<close>,
  for any \<^term>\<open>x\<close>, \<^term>\<open>y\<close>.\<close>
lemma construct_B_len_eq_sigma[simp]: "length (construct_B \<sigma> x) = length \<sigma>"
  by (simp add: construct_B_def)

lemma construct_B_len_eq[simp]: "label_len_eq (construct_B \<sigma>) \<sigma>"
  by (simp add: label_len_eq_def)


text \<open>Reconstruction of \<^term>\<open>U\<close> given the currently picked vertices \<^term>\<open>\<sigma>\<close>. We hide this behind a definition,
as being able to control what is expanded through the simp rules below is very useful in the
@{method refine_rcg} proofs, as those have a lot of assumptions and statements in them.\<close>
definition "U_at \<sigma> \<equiv> V - set \<sigma>"

lemma U_at_finite[simp]: "finite (U_at \<sigma>)"
  by (simp add: finite_vertex_set U_at_def)

lemma U_at_eq_rest: "is_lexbfs (\<sigma> @ \<sigma>_rest) \<Longrightarrow> U_at \<sigma> = set \<sigma>_rest"
  by (auto simp add: U_at_def is_lexbfs_def)

lemma U_at_not_empty: "is_lexbfs (\<sigma> @ a # \<sigma>_rest) \<Longrightarrow> U_at \<sigma> \<noteq> {}"
  by (auto simp add: U_at_def is_lexbfs_def)

lemma U_at_empty[simp]: "is_lexbfs \<sigma> \<Longrightarrow> U_at \<sigma> = {}"
  by (simp add: is_lexbfs_def U_at_def)

lemma U_at_empty_eq_V[simp]: "U_at [] = V"
  by (simp add: U_at_def)

lemma U_at_next: "x \<in> U_at \<sigma> \<Longrightarrow> U_at (\<sigma> @ [x]) = U_at \<sigma> - {x}"
  by (auto simp add: U_at_def)

text \<open>We also add an abbreviation for the reconstructed state.\<close>
abbreviation "bin_state_at \<sigma> \<equiv> (U_at \<sigma>, construct_B \<sigma>, \<sigma>)"



text \<open>By \<^emph>\<open>candidate\<close> we mean that it can be picked in a given step of the algorithm.\<close>
abbreviation "candidates \<sigma> \<equiv> {x \<in> U_at \<sigma> . construct_B \<sigma> x = Max (construct_B \<sigma> ` U_at \<sigma>)}"



text \<open>This shows that it is always possible to pick a next element to add to \<^term>\<open>\<sigma>\<close>, i.e. that the
algorithm can't fail.\<close>
lemma obtains_candidate: assumes "is_lexbfs (\<sigma> @ a # \<sigma>_rest)"
  obtains x where "x \<in> candidates \<sigma>"
proof atomize_elim
  from assms have "finite (U_at \<sigma>)" "U_at \<sigma> \<noteq> {}" 
    by(simp_all add: U_at_eq_rest)
  thus "\<exists>x. x \<in> candidates \<sigma>"
    by (metis (mono_tags, lifting) obtains_MAX mem_Collect_eq)
qed

text \<open>The main lemma of this section -- if a full list satisfies the LexBFS property, then
any element inside this list is a possible pick by the algorithm, if we reconstruct the state from
the elements preceding it. This is the major step in showing completeness of the Binary LexBFS,
i.e. that any list satisfying \<^term>\<open>is_lexbfs\<close> can be produced by \<^term>\<open>lexbfs_bin\<close>. The proof follows the
mathematical proof from Brandst{\"{a}}dt et al.~\<^cite>\<open>DraganNB97\<close>.\<close>
lemma candidate_if_is_lexbfs:
  assumes is_lexbfs: "is_lexbfs (\<sigma> @ a # \<sigma>_rest)" (is "is_lexbfs ?\<sigma>_all")
  shows "a \<in> candidates \<sigma>"
proof (rule ccontr)
  let ?ia = "length \<sigma>" and ?\<B> = "construct_B \<sigma>"
  let ?a = "?\<sigma>_all!?ia"
  assume "a \<notin> candidates \<sigma>" \<comment> \<open>Contradiction-assumption\<close>

  moreover from is_lexbfs have "U_at \<sigma> = set (a # \<sigma>_rest)"
    by (simp add: U_at_eq_rest)

  moreover from is_lexbfs obtain x where "x \<in> candidates \<sigma>"
    using obtains_candidate 
    by blast

  ultimately have "x \<in> set \<sigma>_rest" by auto
  then obtain i where "i < length \<sigma>_rest" "\<sigma>_rest!i = x" 
    by (meson in_set_conv_nth)
  hence "?\<sigma>_all! (length \<sigma> + Suc i) = x" (is "?x = x")
    by (metis nth_Cons_Suc nth_append_length_plus)
  let ?ix = "length \<sigma> + Suc i"
  from \<open>U_at \<sigma> = set (a # \<sigma>_rest)\<close> have "a \<in> U_at \<sigma>"
    by simp
  with \<open>x \<in> candidates \<sigma>\<close> \<open>a \<notin> candidates \<sigma>\<close> have "?\<B> a < ?\<B> x"
    by (fastforce simp add: order_less_le)  
  hence "?\<B> ?a < ?\<B> ?x"
    using \<open>?x = x\<close>
    by simp
  then obtain ib
    where "ib < length \<sigma>" 
      and "?\<B> ?a ! ib < ?\<B> ?x ! ib" 
      and "\<forall> j < ib . ?\<B> ?a ! j = ?\<B> ?x ! j"
    by (metis list_lt_iff_ind_lt construct_B_len_eq_sigma)
  let ?b = "?\<sigma>_all!ib"  
  from \<open>ib < length \<sigma>\<close> \<open>?\<B> ?a ! ib < ?\<B> ?x ! ib\<close> have "?b \<sim> ?x" and "?b \<sim>* ?a"
    using construct_B_iff_connected
    by fastforce+

  moreover from  \<open>i < length \<sigma>_rest\<close> \<open>ib < length \<sigma>\<close> have "triple ?\<sigma>_all ib ?ia ?ix"
    by simp

  ultimately obtain iz where "iz < ib" "?\<sigma>_all!iz \<sim>* ?x" "?\<sigma>_all!iz \<sim> ?a" 
    using is_lexbfs lexbfs_prop_def unfolding is_lexbfs_def
    by blast
  hence "?\<B> ?a ! iz > ?\<B> ?x ! iz" using \<open>ib < length \<sigma>\<close> 
    using construct_B_iff_connected
    by fastforce
  thus False using \<open>\<forall>j<ib. ?\<B> ?a ! j = ?\<B> ?x ! j\<close> \<open>iz < ib\<close> 
    by simp
qed



subsubsection \<open>Preservation of the constructed state\<close>


text \<open>For this step, we want to talk about specific steps of the \<^emph>\<open>binary\<close> algorithm.
In the following, we need to show that the reconstructed state is preserved at each step,
i.e. that what we reconstruct corresponds to what the algorithm outputs. For this, it will be
useful to be able to keep parts of the loop from unfolding, and enabling starting the algorithm at
a separate step, hence the three sub-definitions in the following.\<close>
definition "bin_step \<equiv> \<lambda> (U, \<B>, \<sigma>) . do {
  x <- RES {x \<in> U . \<B> x = Max (\<B> ` U)};
  let U = U - {x};
  let \<B> = (\<lambda>y . \<B> y @ [x \<sim> y]);
  RETURN (U, \<B>, \<sigma> @ [x])
}"

definition "bin_loop \<equiv>  WHILE\<^sub>T (\<lambda>(U, \<B>, \<sigma>) . U \<noteq> {}) bin_step"

text \<open>Note that, disregarding the added invariant, \<^text>\<open>lexbfs_bin_in_steps = lexbfs_bin\<close>. We therefore
name any theorem relating to \<^text>\<open>lexbfs_bin_in_steps\<close> with the name \<^text>\<open>lexbfs_bin\<close>. At the end, when we
have shown LexBFS to be correct (i.e. sound and complete), we will use this to prove that
\<^text>\<open>lexbfs_bin_in_steps = lexbfs_bin\<close>.\<close>
definition "lexbfs_bin_in_steps \<equiv> do {
  (U, \<B>, \<sigma>) <- bin_loop (bin_state_at []);
  RETURN \<sigma>
}"

text \<open>We also need that \<^term>\<open>bin_loop\<close> cannot fail. This amounts to just carefully unfolding the
definition the right amount, as it follows from \<^term>\<open>U\<close> being finite and not empty.\<close>
lemma nofail_bin_loop: "finite U \<Longrightarrow> nofail (bin_loop (U, \<B>, \<sigma>))"
  apply (induct "card U" arbitrary: U \<B> \<sigma>)
  subgoal by (simp add: bin_loop_def WHILET_unfold) 
  subgoal 
    by (subst bin_loop_def,
        subst WHILET_unfold,
        subst bin_loop_def[symmetric],
        simp add: pw_bind_nofail bin_step_def)
  done

text \<open>The following are many lemmas that show that
the possible results starting at the constructed state at \<^term>\<open>\<sigma> @ [a]\<close> are contained in the
results starting at \<^term>\<open>\<sigma>\<close>.\<close>

text \<open>Abbreviation for \<^term>\<open>inres\<close>, that flips order and adds infix notation, to make results
more readable. Note that the \<^text>\<open>\<^bold>\<in>\<close> is bold, unlike normal set-membership.\<close>
abbreviation inres_rev (infix "\<^bold>\<in>" 50) where "inres_rev x y \<equiv> inres y x "

text \<open>Next element in list can be picked by \<^term>\<open>bin_step\<close>.\<close>
lemma inres_bin_step_if_is_lexbfs: 
  "is_lexbfs (\<sigma> @ a#\<sigma>') \<Longrightarrow> bin_state_at (\<sigma> @ [a]) \<^bold>\<in> bin_step (bin_state_at \<sigma>)"
  using candidate_if_is_lexbfs
  by(auto simp add: U_at_next bin_step_def pw_bind_inres)

text \<open>Full list can be output, starting at any split.\<close>
lemma inres_bin_loop_if_is_lexbfs: 
  "is_lexbfs (\<sigma> @ \<sigma>') \<Longrightarrow> bin_state_at (\<sigma> @ \<sigma>') \<^bold>\<in> bin_loop (bin_state_at \<sigma>)"
proof (induct \<sigma>' arbitrary: \<sigma>)
  case (Cons a \<sigma>' \<sigma>) \<comment> \<open>Full list is \<^term>\<open>\<sigma> @ a#\<sigma>'\<close>, induction hypothesis applies to \<^term>\<open>\<sigma> @ [a]\<close>\<close>
  then have "bin_step (bin_state_at \<sigma>) \<bind> bin_loop \<le> bin_loop (bin_state_at \<sigma>)"
    by(simp add: WHILET_unfold bin_loop_def U_at_not_empty)

  moreover from Cons.prems have "bin_state_at (\<sigma> @ [a]) \<^bold>\<in> bin_step (bin_state_at \<sigma>)"
    using inres_bin_step_if_is_lexbfs 
    by simp

  ultimately have "bin_loop (bin_state_at (\<sigma> @ [a])) \<le> bin_loop (bin_state_at \<sigma>)"
    by (auto simp add: pw_bind_le_iff nofail_bin_loop finite_vertex_set)

  moreover from Cons have "bin_state_at (\<sigma> @ a#\<sigma>') \<^bold>\<in> bin_loop (bin_state_at (\<sigma> @ [a]))"
    by (metis append.assoc append_Cons empty_append_eq_id)

  ultimately show  "bin_state_at (\<sigma> @ a # \<sigma>') \<^bold>\<in> bin_loop (bin_state_at \<sigma>)"
    by (simp add: pwD2) 
qed (simp add: WHILET_unfold is_lexbfs_def bin_loop_def)

text \<open>Full list is valid output.\<close>
lemma inres_lexbfs_bin_if_is_lexbfs: "is_lexbfs \<sigma> \<Longrightarrow> \<sigma> \<^bold>\<in> lexbfs_bin_in_steps"
  using inres_bin_loop_if_is_lexbfs[of "[]" \<sigma>]
  by (auto simp add: pw_bind_inres lexbfs_bin_in_steps_def)

lemma lexbfs_bin_complete: "SPEC is_lexbfs \<le> lexbfs_bin_in_steps"
  by (simp add: lhs_step_SPEC[folded inres_def] inres_lexbfs_bin_if_is_lexbfs)



subsection \<open>\<^term>\<open>lexbfs_bin\<close> refines \<^term>\<open>lexbfs\<close>\<close>
text \<open>The inverse sequence of refinements.
We construct the ordinary label function \<^term>\<open>\<L>\<close> by first constructing \<^term>\<open>\<B>\<close>, and then transforming it.\<close>
abbreviation "R_bin_helper \<equiv> {((U, \<B>, \<sigma>), b).
  b = (card U, U, transform_B (construct_B \<sigma>), \<sigma>) \<and> 
  \<B> = construct_B \<sigma> \<and> 
  U = U_at \<sigma> \<and> 
  partition_V U \<sigma>}"

lemma lexbfs_bin_refines_lexbfs_helper: "lexbfs_bin_in_steps \<le> \<Down> Id lexbfs_helper"
  unfolding lexbfs_helper_def lexbfs_bin_in_steps_def bin_loop_def bin_step_def
  apply (refine_rcg WHILET_refine[where R = "R_bin_helper"])
  subgoal by (simp) 
  subgoal by simp 
  subgoal by (auto simp add: transform_B_refl_Max) 
  subgoal by (auto simp add: partition_V_next U_at_next card_V_split_if_partition_V)
  subgoal by simp
  done


lemma lexbfs_helper_refines_lexbfs: "lexbfs_helper \<le> \<Down> Id lexbfs"
  unfolding lexbfs_def lexbfs_helper_def 
  by (refine_rcg WHILET_refine[where R = "R_lexbfs_helper"]) auto


subsection \<open>Completeness of \<^term>\<open>lexbfs\<close>\<close>
theorem lexbfs_complete: "SPEC is_lexbfs \<le> lexbfs"
  using 
    lexbfs_helper_refines_lexbfs
    lexbfs_bin_refines_lexbfs_helper
    lexbfs_bin_complete
  by simp

section \<open>Correctness\<close>
corollary lexbfs_correct: "lexbfs = SPEC is_lexbfs"
  using lexbfs_complete lexbfs_sound 
  by simp

text \<open>By squeezing the different algorithms in between \<^term>\<open>lexbfs\<close> and \<^term>\<open>SPEC is_lexbfs\<close>, we can show they
are all equivalent. In particular, none of the algorithms can fail.\<close>
corollary lexbfs_equiv: 
  "lexbfs = lexbfs_bin"
  "lexbfs = lexbfs_helper"
  "lexbfs = lexbfs_bin_in_steps"
  using
    lexbfs_bin_complete
    lexbfs_bin_refines_lexbfs_helper
    lexbfs_helper_refines_lexbfs_bin
    lexbfs_bin_sound
    lexbfs_correct
  by simp_all

corollary lexbfs_nofail:
  "nofail lexbfs"
  "nofail lexbfs_helper"
  "nofail lexbfs_bin"
  "nofail lexbfs_bin_in_steps"
  using lexbfs_correct lexbfs_equiv
  by simp_all

end \<comment> \<open>Graph locale end\<close>

(*<*)
end
(*>*)