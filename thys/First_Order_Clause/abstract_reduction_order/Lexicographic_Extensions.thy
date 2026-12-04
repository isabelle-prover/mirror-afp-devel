theory Lexicographic_Extensions
  imports Restricted_Order
begin


section \<open>Lexicographic Extensions\<close>

text \<open>The lexicographic extension compares the encodings into pairs first by their first components
  and then by their second components. It is the pullback of the lexicographic order on pairs along
  the encoding.\<close>

locale lexicographic_extension =
  first: strict_order where less = less\<^sub>1 +
  second: strict_order where less = less\<^sub>2
  for
    less\<^sub>1 :: "'a \<Rightarrow> 'a \<Rightarrow> bool" and
    less\<^sub>2 :: "'b \<Rightarrow> 'b \<Rightarrow> bool" +
  fixes to_pair :: "'c \<Rightarrow> 'a \<times> 'b"
begin

definition lexicographic_order :: "'a \<times> 'b \<Rightarrow> 'a \<times> 'b \<Rightarrow> bool" where
  "lexicographic_order p p' \<equiv> (p, p') \<in> {(a, a'). less\<^sub>1 a a'} <*lex*> {(b, b'). less\<^sub>2 b b'}"

definition lexicographic_extension :: "'c \<Rightarrow> 'c \<Rightarrow> bool" where
  "lexicographic_extension c c' \<equiv> lexicographic_order (to_pair c) (to_pair c')"

sublocale strict_order_pullback where
  R = lexicographic_order and lift = to_pair and less = lexicographic_extension
proof unfold_locales
  fix c c'

  show "lexicographic_extension c c' \<longleftrightarrow> lexicographic_order (to_pair c) (to_pair c')"
    unfolding lexicographic_extension_def ..
next

  show "transp lexicographic_order"
    using
      trans_lex_prod[OF first.transp[unfolded transp_trans] second.transp[unfolded transp_trans]]
    unfolding lexicographic_order_def transp_on_def trans_def
    by blast
next

  have "asym ({(a, a'). less\<^sub>1 a a'} <*lex*> {(b, b'). less\<^sub>2 b b'})"
    using first.asymp second.asymp
    unfolding asymp_on_def
    by (intro asym_lex_prod) (simp_all add: asym_on_def)

  then show "asymp lexicographic_order"
    unfolding lexicographic_order_def asymp_on_def asym_on_def
    by blast
qed

end

locale wellfounded_lexicographic_extension =
  first: wellfounded_strict_order where less = less\<^sub>1 +
  second: wellfounded_strict_order where less = less\<^sub>2 +
  lexicographic_extension
begin

sublocale wellfounded_strict_order_pullback where
  R = lexicographic_order and lift = to_pair and less = lexicographic_extension
proof unfold_locales

  have "wfp lexicographic_order"
    using wf_lex_prod[OF first.wfp[unfolded wfp_def] second.wfp[unfolded wfp_def]]
    unfolding lexicographic_order_def wfp_def
    by simp

  then show "wfp_on (range to_pair) lexicographic_order"
    using subset_UNIV
    by (rule wfp_on_subset)
qed

end

text \<open>The lexicographic extension of total orders is total if the encoding into pairs is
  injective.\<close>

locale total_lexicographic_extension =
  first: total_strict_order where less = less\<^sub>1 +
  second: total_strict_order where less = less\<^sub>2 +
  lexicographic_extension +
  injection where f = to_pair
begin

sublocale total_strict_order_pullback where
  R = lexicographic_order and lift = to_pair and less = lexicographic_extension
proof unfold_locales

  have "total ({(a, a'). less\<^sub>1 a a'} <*lex*> {(b, b'). less\<^sub>2 b b'})"
    using first.totalp second.totalp
    by (intro total_lex_prod) (simp_all add: totalp_on_def total_on_def)

  then show "totalp_on (range to_pair) lexicographic_order"
    unfolding lexicographic_order_def totalp_on_def total_on_def
    by blast
qed

end

locale total_wellfounded_lexicographic_extension =
  wellfounded_lexicographic_extension +
  total_lexicographic_extension


section \<open>Length-Lexicographic Extensions\<close>

text \<open>The length-lexicographic extension compares the encodings into lists first by their lengths
  and then lexicographically. It is the pullback of the length-lexicographic order on lists along
  the encoding.\<close>

locale length_lexicographic_extension = base: strict_order +
  fixes to_list :: "'b \<Rightarrow> 'a list"
begin

definition length_lexicographic_order :: "'a list \<Rightarrow> 'a list \<Rightarrow> bool" where
  "length_lexicographic_order xs xs' \<equiv> (xs, xs') \<in> lenlex {(a, a'). a \<prec> a'}"

definition length_lexicographic_extension :: "'b \<Rightarrow> 'b \<Rightarrow> bool" where
  "length_lexicographic_extension b b' \<equiv> length_lexicographic_order (to_list b) (to_list b')"

sublocale list: strict_order length_lexicographic_order
proof unfold_locales

  show "transp length_lexicographic_order"
    using lenlex_transI[OF base.transp[unfolded transp_trans]]
    unfolding length_lexicographic_order_def transp_on_def trans_def
    by blast
next

  have "asym {(a, a'). a \<prec> a'}"
    using base.asymp
    unfolding asymp_on_def asym_on_def
    by simp

  then show "asymp length_lexicographic_order"
    using asym_lenlex
    unfolding length_lexicographic_order_def asymp_on_def asym_on_def
    by blast
qed

sublocale strict_order_pullback where
  R = length_lexicographic_order and lift = to_list and less = length_lexicographic_extension
proof unfold_locales
  fix b b'

  show
    "length_lexicographic_extension b b' \<longleftrightarrow> length_lexicographic_order (to_list b) (to_list b')"
    unfolding length_lexicographic_extension_def ..
qed

no_named_notation less_eq: less_eq

end

locale wellfounded_length_lexicographic_extension =
  base: wellfounded_strict_order +
  length_lexicographic_extension
begin

sublocale list: restricted_wellfounded_strict_order length_lexicographic_order "range to_list"
proof unfold_locales

  have "wfp length_lexicographic_order"
    using wf_lenlex[OF base.wfp[unfolded wfp_def]]
    unfolding length_lexicographic_order_def wfp_def
    by simp

  then show "wfp_on (range to_list) length_lexicographic_order"
    using subset_UNIV
    by (rule wfp_on_subset)
qed

sublocale wellfounded_strict_order_pullback where
  R = length_lexicographic_order and lift = to_list and less = length_lexicographic_extension
  by unfold_locales

end

text \<open>The length-lexicographic extension of a total order is total if the encoding into lists is
  injective.\<close>

locale total_length_lexicographic_extension =
  base: total_strict_order +
  length_lexicographic_extension +
  injection where f = to_list
begin

sublocale list: restricted_total_strict_order length_lexicographic_order "range to_list"
proof unfold_locales

  have "total (lenlex {(a, a'). a \<prec> a'})"
    using base.totalp
    unfolding totalp_on_def
    by (intro total_lenlex) (simp add: total_on_def)

  then show "totalp_on (range to_list) length_lexicographic_order"
    unfolding length_lexicographic_order_def totalp_on_def total_on_def
    by blast
qed

sublocale total_strict_order_pullback where
  R = length_lexicographic_order and lift = to_list and less = length_lexicographic_extension
  by unfold_locales

end

locale total_wellfounded_length_lexicographic_extension =
  wellfounded_length_lexicographic_extension +
  total_length_lexicographic_extension

end
