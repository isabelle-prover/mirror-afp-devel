theory Typed_Context
  imports
    Context
    Abstract_Substitution.Typing
begin

locale welltyped_context_compatible =
  apply_context_notation +
  fixes welltyped
  assumes
   welltyped_context_compatible [intro]:
    "\<And>t t' c \<tau> \<tau>'.
      welltyped t \<tau>' \<Longrightarrow>
      welltyped t' \<tau>' \<Longrightarrow>
      welltyped c\<langle>t\<rangle> \<tau> \<Longrightarrow>
      welltyped c\<langle>t'\<rangle> \<tau>"

locale welltyped_subterm =
  apply_context_notation +
  fixes welltyped
  assumes
   welltyped_subterm [intro]:
    "\<And>c t \<tau>. welltyped c\<langle>t\<rangle> \<tau> \<Longrightarrow> \<exists>\<tau>'. welltyped t \<tau>'"

locale typed_context =
  typing +
  welltyped_context_compatible +
  welltyped_subterm

end
