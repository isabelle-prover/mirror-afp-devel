theory Monomorphic_HOL_ex_Nonground_Term_Examples
  imports
    Sorted_Free_Term_Instances.Monomorphic_HOL_ex_Nonground_Term
    Fresh_Identifiers.Fresh_Nat
    Abstract_Reduction_Order.Lexicographic_Extensions
begin


section \<open>Examples of monomorphic typings of binary trees\<close>

text \<open>Simple types: a constant has the type that a typing of the constants gives it, and an
  application of a function of type @{text "\<alpha> \<rightarrow> \<beta>"} to an argument of type @{text \<alpha>} has the type
  @{text \<beta>}.\<close>

datatype simple_type = Base | Arrow simple_type simple_type (infixr \<open>\<rightarrow>\<close> 55)

fun simple_sig :: "('v \<Rightarrow> simple_type) \<Rightarrow> 'v + unit \<Rightarrow> simple_type list \<Rightarrow> simple_type option"
where
  "simple_sig type_of_const (Inl c) [] = Some (type_of_const c)"
| "simple_sig type_of_const (Inr ()) [\<alpha> \<rightarrow> \<beta>, \<alpha>'] = (if \<alpha> = \<alpha>' then Some \<beta> else None)"
| "simple_sig type_of_const _ _ = None"

text \<open>The constants are numbered by their types: the constant @{text n} has the simple type with
  the number @{text n}. So every type is the type of a constant.\<close>

instance simple_type :: countable
  by countable_datatype

text \<open>The application of @{text M} to @{text N} is written @{text "M \<bullet> N"}. With
  @{text "succ : Base \<rightarrow> Base"} and @{text "zero : Base"}, the application
  @{text "succ \<bullet> (succ \<bullet> zero)"} has the type @{text Base}, and @{text "zero \<bullet> zero"} has no type.\<close>

abbreviation comb (infixl \<open>\<bullet>\<close> 70) where
  "M \<bullet> N \<equiv> Comb M N"

abbreviation succ_const (\<open>succ\<close>) where
  "succ \<equiv> Const (to_nat (Base \<rightarrow> Base))"

abbreviation zero_const (\<open>zero\<close>) where
  "zero \<equiv> Const (to_nat Base)"

text \<open>The typing is set up as in \<open>Monomorphic_Nonground_Term_Examples\<close>, with the constants
  \<open>Inl c\<close> and the application \<open>Inr ()\<close> as the symbols of the signature.\<close>

interpretation example: trm_monomorphic_type_system "simple_sig from_nat" .

named_notation welltyped: example.welltyped_trm

lemma "\<V> \<turnstile> succ \<bullet> (succ \<bullet> zero) : Base"
  by (auto simp: example.welltyped_Comb_iff example.welltyped_Const_iff)

lemma "\<not> \<V> \<turnstile> zero \<bullet> zero : \<tau>"
  by (auto simp: example.welltyped_Comb_iff example.welltyped_Const_iff)


section \<open>A Knuth--Bendix order for the example\<close>

text \<open>With infinitely many variables, the binary trees of the example are renamed apart.\<close>

interpretation example: trm_monomorphic_infinite_type_system where
  \<F> = "simple_sig from_nat" .

text \<open>The precedence puts the constants below the application and compares them by their numbers:
  it is the lexicographic extension of @{term "(<) :: nat \<Rightarrow> nat \<Rightarrow> bool"} along keys of the shapes,
  which distinct shapes do not share.\<close>

fun shape_key :: "nat + unit \<Rightarrow> nat \<times> nat" where
  "shape_key (Inl c) = (0, c)"
| "shape_key (Inr _) = (1, 0)"

interpretation example_prec: total_wellfounded_lexicographic_extension where
  less\<^sub>1 = "(<) :: nat \<Rightarrow> nat \<Rightarrow> bool" and less\<^sub>2 = "(<) :: nat \<Rightarrow> nat \<Rightarrow> bool" and
  to_pair = shape_key
proof unfold_locales

  show "inj shape_key"
  proof (rule injI)
    fix s s' :: "nat + unit"
    assume "shape_key s = shape_key s'"

    then show "s = s'"
      by (cases s; cases s') auto
  qed
qed

text \<open>The order is set up as in \<open>Monomorphic_Nonground_Term_Examples\<close>.\<close>

interpretation example: trm_ground_total_kbo where
  less_prec = example_prec.lexicographic_extension and shape_weight = "const 1" and
  var_weight = 1
  by unfold_locales simp_all

text \<open>Every simple type is the type of a constant, so every variable of a ground type has a ground
  instance of its type.\<close>

interpretation example: trm_monomorphic_inhabited_type_system "simple_sig from_nat"
proof unfold_locales
  fix \<V> c

  show "\<exists>t. trm.is_ground t \<and> \<V> \<turnstile> t : c"
    using trm.is_ground_Node[of "Const_Node (to_nat c)"]
    by (intro exI[of _ "Const (to_nat c)"]) (simp add: example.welltyped_Const_iff)
qed

end
