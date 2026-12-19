theory Monomorphic_Nonground_Term_Algebra
  imports
    Sorted_Free_Term_Instances.Monomorphic_Nonground_Term
    Sorted_Free_Term.Sorted_Free_Term_Algebra_Context
begin


section \<open>Structures given by operations on monomorphic first-order terms\<close>

text \<open>Operations for the shapes of the terms that respect a monomorphic signature
  (\<^locale>\<open>sorted_free_term_algebra\<close>) give a typed evaluation for the typing of the signature.
  With the contexts of the terms, the kernel of the evaluation on the ground terms is a congruence
  (\<^locale>\<open>sorted_free_term_algebra_context_view_grounding\<close>). The operations respect the signature
  for the valuations of one type of term variables, the type \<^typ>\<open>'v\<close> of the locale; it has
  infinitely many elements, as the terms of the calculus need.\<close>

locale_ext term_monomorphic_algebra =
  term_monomorphic_type_system where \<F> = \<F> +
  "term": sorted_free_term_algebra_context_view_grounding where
    return = "Var :: 'v :: infinite \<Rightarrow> ('f, 'v) term" and operation = operation
  for
    \<F> :: "'f \<Rightarrow> 'ty list \<Rightarrow> 'ty option" and
    operation :: "'f \<times> nat \<Rightarrow> 'val list \<Rightarrow> 'val"
  via "term": sorted_free_term_type_system, "term": sorted_free_term_context_view_grounding

end
