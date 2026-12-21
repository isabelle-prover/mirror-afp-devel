theory Polymorphic_Witness_Signature_Examples
  imports
    Sorted_Free_Term_Instances_Models.Polymorphic_Witness_Signature
    Sorted_Free_Term_Examples.Polymorphic_Nonground_Term_Type_System_Examples
begin


section \<open>The witness extension of the example signature\<close>

text \<open>The signature of \<open>Polymorphic_Nonground_Term_Type_System_Examples\<close> extends by a type
  constant and a symbol \<open>w : \<forall>\<alpha>. \<alpha>\<close>, the witness (\<^locale>\<open>pterm_tf1_witness_type_system\<close>),
  registered as in \<open>Monomorphic_Witness_Signature_Examples\<close>.\<close>

interpretation example: pterm_tf1_witness_type_system example_arity example_decl
  by unfold_locales

text \<open>Every kind of the extended signature has a ground type and every ground type a ground term,
  without an assumption on the example.\<close>

thm example.witness.kinds_have_ground_types example.witness.types_have_ground_terms

end
