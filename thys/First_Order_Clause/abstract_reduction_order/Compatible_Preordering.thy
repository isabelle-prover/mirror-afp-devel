theory Compatible_Preordering
  imports
    (* TODO: quasi_ordering UNIV of Complete_Non_Orders.Binary_Relations, see Restricted_Order *)
    Main
begin


section \<open>Compatible Preorders\<close>

text \<open>A preorder \<open>\<preceq>\<close> with a relation \<open>\<prec>\<close> that is contained in it and compatible with it on both
  sides. Unlike in @{locale preordering}, \<open>\<prec>\<close> need not be the strict part of \<open>\<preceq>\<close>.\<close>

locale compatible_preordering =
  partial_preordering where less_eq = less_eq
  for less_eq :: "'a \<Rightarrow> 'a \<Rightarrow> bool" (infix \<open>\<preceq>\<close> 50) +
  fixes less :: "'a \<Rightarrow> 'a \<Rightarrow> bool" (infix \<open>\<prec>\<close> 50)
  assumes
    strict_implies_order: "a \<prec> b \<Longrightarrow> a \<preceq> b" and
    strict_trans1: "a \<preceq> b \<Longrightarrow> b \<prec> c \<Longrightarrow> a \<prec> c" and
    strict_trans2: "a \<prec> b \<Longrightarrow> b \<preceq> c \<Longrightarrow> a \<prec> c"
begin

lemma strict_trans: "a \<prec> b \<Longrightarrow> b \<prec> c \<Longrightarrow> a \<prec> c"
  by (rule strict_trans1[OF strict_implies_order])

end

end
