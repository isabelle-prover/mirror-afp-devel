theory Monomorphic_Witness_Signature_Examples
  imports
    Sorted_Free_Term_Instances_Models.Monomorphic_Witness_Signature
    Sorted_Free_Term_Examples.Monomorphic_Nonground_Term_Examples
begin


section \<open>The witness extension of the example signature\<close>

text \<open>The signature of \<open>Monomorphic_Nonground_Term_Examples\<close> extends by a constant of every
  type, the witness of the type (\<^locale>\<open>term_monomorphic_witness_type_system\<close>). The extended
  signature is registered under the qualifier \<open>example.witness\<close>, with its terms and its typing;
  the locale has no assumptions.\<close>

interpretation example: term_monomorphic_witness_type_system example_sig
  by unfold_locales

text \<open>Every type of the extended signature has a ground term, without an assumption on the example.\<close>

thm example.witness.types_have_ground_terms

text \<open>The precedence of the extended signature keeps the keys of the shapes of the example and
  gives the witnesses of \<open>Nat\<close> and \<open>Int\<close> the two ranks above them.\<close>

fun witness_shape_key :: "(example_symbol + example_type) \<times> nat \<Rightarrow> nat \<times> nat" where
  "witness_shape_key (Inl f, n) = shape_key (f, n)"
| "witness_shape_key (Inr Nat, n) = (n, 3)"
| "witness_shape_key (Inr Int, n) = (n, 4)"

lemma shape_key_neq_witness_key: "shape_key (f, m) \<noteq> (n, 3)" "shape_key (f, m) \<noteq> (n, 4)"
  by (cases f; simp)+

interpretation witness_prec: total_wellfounded_lexicographic_extension where
  less\<^sub>1 = "(<) :: nat \<Rightarrow> nat \<Rightarrow> bool" and less\<^sub>2 = "(<) :: nat \<Rightarrow> nat \<Rightarrow> bool" and
  to_pair = witness_shape_key
proof unfold_locales

  show "inj witness_shape_key"
  proof (rule injI)
    fix s s' :: "(example_symbol + example_type) \<times> nat"
    assume "witness_shape_key s = witness_shape_key s'"

    then show "s = s'"
      by (cases s rule: witness_shape_key.cases; cases s' rule: witness_shape_key.cases)
        (simp_all add: inj_eq[OF example_prec.inj] shape_key_neq_witness_key
          shape_key_neq_witness_key[symmetric] del: shape_key.simps)
  qed
qed

text \<open>The order of the extended signature is set up as that of the example.\<close>

interpretation example.witness: term_ground_total_kbo where
  less_prec = witness_prec.lexicographic_extension and shape_weight = "const 1" and
  var_weight = 1
  by unfold_locales simp_all

end
