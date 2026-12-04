theory Literal_Functor
  imports
    Monoid_Action.BNF_Setup
    First_Order_Clause_Notation
    Saturation_Framework_Extensions.Clausal_Calculus
    Abstract_Reduction_Order.Multiset_Extension
begin

natural_functor_interpretations literal

lemma literal_cases: "\<lbrakk>\<P> \<in> {Pos, Neg}; \<P> = Pos \<Longrightarrow> P; \<P> = Neg \<Longrightarrow> P\<rbrakk> \<Longrightarrow> P"
  by blast

lemma literals_distinct [simp]: "Pos \<noteq> Neg" "Neg \<noteq> Pos"
  by (metis literal.distinct(1))+

lemma set_literal_not_empty [iff]: "set_literal l \<noteq> {}"
  by (cases l) simp_all


section \<open>Multiset encoding of literals\<close>

text \<open>The encoding of literals as multisets of Bachmair and Ganzinger: a positive literal is the
  multiset of its atom and a negative literal that multiset twice, so that a negative literal is
  bigger than the positive literal with the same atom.\<close>

locale literal_encoding =
  injection where f = literal_to_mset
  for literal_to_mset :: "'a literal \<Rightarrow> 'b multiset" +
  assumes
    literal_to_mset_Neg:
      "\<And>a. literal_to_mset (Neg a) = literal_to_mset (Pos a) + literal_to_mset (Pos a)" and
    literal_to_mset_Pos_not_empty: "\<And>a. literal_to_mset (Pos a) \<noteq> {#}"

primrec mset_literal :: "'a literal \<Rightarrow> 'a multiset" where
  "mset_literal (Pos a) = {#a#}"
| "mset_literal (Neg a) = {#a, a#}"

lemma set_mset_mset_literal [simp]: "set_mset (mset_literal l) = set_literal l"
  by (cases l) simp_all

lemma mset_literal_map_literal: "mset_literal (map_literal f l) = image_mset f (mset_literal l)"
  by (cases l) simp_all

global_interpretation mset_literal: literal_encoding mset_literal
proof (unfold_locales, rule injI)
  fix l l' :: "'a literal"
  assume "mset_literal l = mset_literal l'"

  then show "l = l'"
    by (cases l; cases l') (auto simp: add_mset_eq_add_mset)
qed simp_all

end
