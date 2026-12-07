theory Context
  imports
    Monoid_Action.Monoid_Action
    Abstract_Critical_Pairs_Notation
begin

locale apply_context_notation =
  fixes apply_context :: "'c \<Rightarrow> 't \<Rightarrow> 't"
begin

named_notation apply_context: apply_context

end


section \<open>Contexts\<close>

text \<open>Contexts form a monoid that acts on terms: the hole leaves a term unchanged, and putting a
  term into a composed context puts it into the inner and then into the outer context.\<close>

locale "context" =
  apply_context_notation +
  compose_context: left_monoid_action compose_context hole apply_context
  for
    hole :: 'c and
    compose_context :: "'c \<Rightarrow> 'c \<Rightarrow> 'c"
begin

named_notation hole: hole
named_notation compose_context: compose_context

lemmas compose_context_iff [simp] = compose_context.action_compatibility

lemmas compose_hole = compose_context.left_neutral compose_context.right_neutral

lemmas apply_hole = compose_context.action_neutral

end

text \<open>Putting two terms into the same context gives the same term only if the terms are the
  same.\<close>

locale injective_context =
  apply_context_notation +
  assumes apply_context_eq: "\<And>c t t'. c\<langle>t\<rangle> = c\<langle>t'\<rangle> \<Longrightarrow> t = t'"

text \<open>Only the hole leaves a term unchanged.\<close>

locale context_ident_iff_hole =
  "context" +
  assumes hole_if_context_ident: "\<And>c t. c\<langle>t\<rangle> = t \<Longrightarrow> c = \<box>"

end
