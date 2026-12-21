theory Polymorphic_Nonground_Term_Algebra
  imports
    Sorted_Free_Term_Instances.Polymorphic_Nonground_Term_Type_System
    Sorted_Free_Term.Sorted_Free_Term_Algebra_Context
begin


section \<open>Structures given by operations on polymorphic terms\<close>

text \<open>Operations for the shapes of the types and terms that respect the declarations of a TF1
  signature (\<^locale>\<open>sorted_free_term_algebra\<close>) give a typed evaluation for the typing of the
  signature. The type of the term variables is that of the type system: it is no parameter type
  of the locale. With the contexts of the terms, the kernel of the evaluation on the ground terms
  is a congruence (\<^locale>\<open>sorted_free_term_algebra_context_view_grounding\<close>).\<close>

locale_ext pterm_tf1_algebra =
  pterm_tf1_type_system where type_arity = type_arity and decl = decl +
  pterm: sorted_free_term_algebra_context_view_grounding where
    return = "pexpr_return :: 'tyv + 'v :: infinite \<Rightarrow> ('tyf, 'tyv, 'f, 'v) pexpr"
  for
    type_arity :: "'tyf \<Rightarrow> nat" and
    decl :: "'f \<Rightarrow> ('tyv list \<times> ('tyf, 'tyv) term list \<times> ('tyf, 'tyv) term) option"
  via pterm: sorted_free_term_type_system, pterm: sorted_free_term_context_view_grounding

end
