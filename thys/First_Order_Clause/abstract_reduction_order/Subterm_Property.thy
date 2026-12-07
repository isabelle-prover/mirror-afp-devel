theory Subterm_Property
  imports
    Abstract_Critical_Pairs.Context
    Term_Order_Notation
    Transitive_Closure_Extra
begin


section \<open>The subterm property\<close>

text \<open>An order has the subterm property if each term is smaller than every term that contains it
  below a non-empty context.\<close>

locale subterm_property =
  "context" +
  fixes less\<^sub>t :: "'t \<Rightarrow> 't \<Rightarrow> bool"
  assumes subterm_property [simp]: "\<And>t c. c \<noteq> \<box> \<Longrightarrow> less\<^sub>t t c\<langle>t\<rangle>"
begin

interpretation term_order_notation .

lemma less_eq_subterm_property: "t \<preceq>\<^sub>t c\<langle>t\<rangle>"
  using apply_hole subterm_property
  by (metis reflclp_iff)

end

end
