theory Monomorphic_Witness_Algebra
  imports
    Monomorphic_Witness_Signature
    Monomorphic_Nonground_Term_Algebra
    Sorted_Free_Term.Sorted_Free_Term_Pi_Algebra_Expansion
begin


section \<open>Operations for a monomorphic signature with witnesses\<close>

text \<open>Operations for a monomorphic signature expand to the signature with witnesses
  (\<^locale>\<open>sorted_free_term_operations_expansion\<close>): the witness of a type takes some value of
  the type. The expansion evaluates the embedded terms as the operations evaluate the terms.\<close>

locale_ext term_monomorphic_witness_algebra =
  term_monomorphic_witness_type_system where \<F> = \<F> +
  term_monomorphic_algebra where operation = operation
  for
    \<F> :: "'f \<Rightarrow> 'ty list \<Rightarrow> 'ty option" and
    operation :: "'f \<times> nat \<Rightarrow> 'val list \<Rightarrow> 'val"
  via term_monomorphic_type_system
begin

sublocale_ext embed: sorted_free_term_operations_expansion
  via
    embed: sorted_free_term_signature_homomorphism \<mapsto> sorted_free_term_signature_homomorphism,
    "term": sorted_free_term_operations \<mapsto> sorted_free_term_operations
  by unfold_locales

end

text \<open>If the types of the signature are non-empty, so are the carriers, and the expansion is an
  algebra of operations (\<^locale>\<open>sorted_free_term_pi_witness_algebra_expansion\<close>).\<close>

locale_ext term_monomorphic_nonempty_witness_algebra =
  term_monomorphic_witness_algebra where \<F> = \<F> and operation = operation +
  "term": nonempty_typed_valuation where welltyped = "term.welltyped :: ('v :: infinite \<Rightarrow> _) \<Rightarrow> _"
  for
    \<F> :: "'f \<Rightarrow> 'ty list \<Rightarrow> 'ty option" and
    operation :: "'f \<times> nat \<Rightarrow> 'val list \<Rightarrow> 'val"
  via "term": typed_valuation
begin

sublocale_ext embed: sorted_free_term_pi_witness_algebra_expansion
  via
    embed: sorted_free_term_pi_witness_extension \<mapsto> sorted_free_term_pi_witness_extension,
    "term": sorted_free_term_algebra \<mapsto> sorted_free_term_algebra
proof unfold_locales
  fix c

  show "const_elements c \<noteq> {}"
    using term.const_elements_nonempty_if_nonempty_types[OF term.nonempty_types has_vars_term_out]
    by simp
qed simp

sublocale_ext witness: term_monomorphic_algebra
  via witness: term_monomorphic_type_system, embed.target: sorted_free_term_algebra
  by unfold_locales

end

end
