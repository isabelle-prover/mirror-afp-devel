theory Typing
  imports Abstract_Substitution_Notation
begin


section \<open>Typing Judgements\<close>

text \<open>A typing judgement assigns at most one type to an expression.\<close>

locale typing =
  fixes welltyped :: "'expr \<Rightarrow> 'ty \<Rightarrow> bool"
  assumes right_unique: "right_unique welltyped"
begin

lemmas right_uniqueD [dest] = right_uniqueD[OF right_unique]

abbreviation is_welltyped where
  "is_welltyped e \<equiv> \<exists>\<tau>. welltyped e \<tau>"

definition type_of :: "'expr \<Rightarrow> 'ty option" where
  "type_of e \<equiv> if is_welltyped e then Some (THE \<tau>. welltyped e \<tau>) else None"

lemma type_of_Some_iff: "type_of e = Some \<tau> \<longleftrightarrow> welltyped e \<tau>"
  by (auto simp: type_of_def intro: theI)

lemma type_of_None_iff: "type_of e = None \<longleftrightarrow> \<not> is_welltyped e"
  by (simp add: type_of_def)

lemma type_of_iff_is_welltyped: "type_of e \<noteq> None \<longleftrightarrow> is_welltyped e"
  by (simp add: type_of_def)

end

end
