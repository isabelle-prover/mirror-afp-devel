theory Context_Compatible_Order
  imports
    Abstract_Critical_Pairs.Context
    Restricted_Order
begin


section \<open>Orders compatible with contexts\<close>

text \<open>An order is compatible with contexts if putting two terms into the same context preserves
  their order.\<close>

locale context_compatible_order =
  strict_order +
  apply_context_notation +
  assumes less_context_compatible: "t\<^sub>1 \<prec> t\<^sub>2 \<Longrightarrow> c\<langle>t\<^sub>1\<rangle> \<prec> c\<langle>t\<^sub>2\<rangle>"
begin

lemma less_eq_context_compatible: "t\<^sub>1 \<preceq> t\<^sub>2 \<Longrightarrow> c\<langle>t\<^sub>1\<rangle> \<preceq> c\<langle>t\<^sub>2\<rangle>"
  using less_context_compatible
  by blast

lemma context_less_term_less_eq:
  assumes
    "\<And>t. c\<langle>t\<rangle> \<prec> c'\<langle>t\<rangle>"
    "t \<preceq> t'"
  shows "c\<langle>t\<rangle> \<prec> c'\<langle>t'\<rangle>"
  using assms(1,2) less_context_compatible local.dual_order.strict_trans
  by blast

lemma context_less_eq_term_less:
  assumes
    "\<And>t. c\<langle>t\<rangle> \<preceq> c'\<langle>t\<rangle>"
    "t \<prec> t'"
  shows "c\<langle>t\<rangle> \<prec> c'\<langle>t'\<rangle>"
  using assms(1,2) less_context_compatible local.dual_order.strict_trans1
  by meson

end

locale context_compatibility =
  apply_context_notation +
  fixes R :: "'t \<Rightarrow> 't \<Rightarrow> bool"
  assumes context_compatibility [simp]: "\<And>c t\<^sub>1 t\<^sub>2. R c\<langle>t\<^sub>1\<rangle> c\<langle>t\<^sub>2\<rangle> \<longleftrightarrow> R t\<^sub>1 t\<^sub>2"

text \<open>Contexts also reflect a total order compatible with them.\<close>

locale total_context_compatible_order =
  context_compatible_order +
  total_strict_order
begin

sublocale context_compatibility where R = "(\<prec>)"
proof unfold_locales
  fix c t\<^sub>1 t\<^sub>2

  show "c\<langle>t\<^sub>1\<rangle> \<prec> c\<langle>t\<^sub>2\<rangle> \<longleftrightarrow> t\<^sub>1 \<prec> t\<^sub>2"
    using less_context_compatible local.not_less_iff_gr_or_eq
    by blast
qed

sublocale less_eq: context_compatibility where R = "(\<preceq>)"
proof unfold_locales
  fix c t\<^sub>1 t\<^sub>2

  show "c\<langle>t\<^sub>1\<rangle> \<preceq> c\<langle>t\<^sub>2\<rangle> \<longleftrightarrow> t\<^sub>1 \<preceq> t\<^sub>2"
    using context_compatibility local.not_less
    by meson
qed

end

end
