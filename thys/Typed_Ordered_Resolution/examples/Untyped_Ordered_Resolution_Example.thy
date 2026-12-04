theory Untyped_Ordered_Resolution_Example
  imports
    Monomorphic_Ordered_Resolution_Example
    Sorted_Free_Term_Instances.Untyped_Term
begin


section \<open>Ordered resolution on untyped first-order terms\<close>

text \<open>The untyped calculus for the symbols of the monomorphic example, with the Knuth--Bendix order
  of the example, the selection of a maximal negative literal, and the tiebreaker of
  \<^theory>\<open>Typed_Ordered_Resolution_Examples.Monomorphic_Ordered_Resolution_Example\<close>. The typing comes
  from \<^theory>\<open>Sorted_Free_Term_Instances.Untyped_Term\<close>, with its single type as \<open>the_type\<close>.\<close>

interpretation untyped_example: term_untyped_ordered_resolution_calculus where
  base_welltyped = untyped.term.welltyped and
  welltyped = untyped.term.view_welltyped and the_type = "Inl ()" and
  less\<^sub>t = example.term.view_less and select_by = select_max and
  tiebreakers = "\<lambda>_. example.clause.strictly_generalizes"
  by unfold_locales

text \<open>With the environment that gives every variable the single type, the typed rules are the
  untyped rules. The untyped calculus is sound and statically complete.\<close>

thm
  untyped_example.factoring_the_type_env_iff
  untyped_example.resolution_the_type_env_iff

thm
  untyped_example.untyped.sound
  untyped_example.untyped.statically_complete
  untyped_example.untyped.dynamically_complete

end
