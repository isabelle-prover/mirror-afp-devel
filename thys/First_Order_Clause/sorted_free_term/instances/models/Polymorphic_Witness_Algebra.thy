theory Polymorphic_Witness_Algebra
  imports
    Polymorphic_Witness_Signature
    Polymorphic_Nonground_Term_Algebra
    Sorted_Free_Term.Sorted_Free_Term_Pi_Algebra_Expansion
begin


section \<open>Operations for a signature with witnesses\<close>

text \<open>Operations for a signature expand to the signature with witnesses
  (\<^locale>\<open>sorted_free_term_operations_expansion\<close>): the type constant and the witness of a type
  take some value of their types. The expansion evaluates the embedded expressions as the
  operations evaluate the expressions.\<close>

locale_ext pterm_tf1_witness_algebra =
  pterm_tf1_witness_type_system where type_arity = type_arity and decl = decl +
  pterm_tf1_algebra where operation = operation
  for
    type_arity :: "'tyf \<Rightarrow> nat" and
    decl :: "'f \<Rightarrow> ('tyv list \<times> ('tyf, 'tyv) term list \<times> ('tyf, 'tyv) term) option" and
    operation :: "'tyf \<times> nat + 'f \<times> nat \<times> nat \<Rightarrow> 'val list \<Rightarrow> 'val"
  via pterm_tf1_type_system
begin

sublocale_ext embed: sorted_free_term_operations_expansion
  via
    embed: sorted_free_term_signature_homomorphism \<mapsto> sorted_free_term_signature_homomorphism,
    pterm: sorted_free_term_operations \<mapsto> sorted_free_term_operations
  by unfold_locales

end

text \<open>If the types of the signature are non-empty, so are the carriers, and the expansion is an
  algebra of operations (\<^locale>\<open>sorted_free_term_pi_witness_algebra_expansion\<close>).\<close>

locale_ext pterm_tf1_nonempty_witness_algebra =
  pterm_tf1_witness_algebra where
    type_arity = type_arity and decl = decl and operation = operation +
  pterm: nonempty_typed_valuation where
    welltyped = "pterm.welltyped :: ('tyv + 'v :: infinite \<Rightarrow> _) \<Rightarrow> _"
  for
    type_arity :: "'tyf \<Rightarrow> nat" and
    decl :: "'f \<Rightarrow> ('tyv list \<times> ('tyf, 'tyv) term list \<times> ('tyf, 'tyv) term) option" and
    operation :: "'tyf \<times> nat + 'f \<times> nat \<times> nat \<Rightarrow> 'val list \<Rightarrow> 'val"
  via pterm: typed_valuation
begin

sublocale_ext embed: sorted_free_term_pi_witness_algebra_expansion
  via
    embed: sorted_free_term_pi_witness_extension \<mapsto> sorted_free_term_pi_witness_extension,
    pterm: sorted_free_term_algebra \<mapsto> sorted_free_term_algebra
proof unfold_locales
  fix \<kappa>

  show "const_elements \<kappa> \<noteq> {}"
    using
      pterm.const_elements_nonempty_if_nonempty_types[
        OF pterm.nonempty_types has_vars_pexpr_out, of "Inl undefined"]
    by simp
next
  fix \<kappa> v
  assume "v \<in> const_elements \<kappa>"

  then show "elements v \<noteq> {}"
    using
      pterm.elements_nonempty_if_nonempty_types[
        OF pterm.nonempty_types has_vars_pexpr_out, of "Inl undefined" "Inr undefined"]
    by simp
qed

sublocale_ext witness: pterm_tf1_algebra
  via witness: pterm_tf1_type_system, embed.target: sorted_free_term_algebra
  by unfold_locales

end

end
