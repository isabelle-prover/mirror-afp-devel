theory Monomorphic_Nonground_Term_Examples
  imports
    Sorted_Free_Term_Instances.Monomorphic_Nonground_Term
    Abstract_Reduction_Order.Lexicographic_Extensions
begin


section \<open>Examples of monomorphic typings\<close>

text \<open>A monomorphic signature with an overloaded symbol: @{text \<oplus>} adds two natural numbers or
  two integers, but not a natural number and an integer. Each type has a constant, the natural
  number @{text zero} and the integer @{text izero}.\<close>

datatype example_type = Nat_type (\<open>Nat\<close>) | Int_type (\<open>Int\<close>)

datatype example_symbol = Zero | Int_zero | Add

abbreviation nat_zero (\<open>zero\<close>) where
  "zero \<equiv> Fun Zero []"

abbreviation int_zero (\<open>izero\<close>) where
  "izero \<equiv> Fun Int_zero []"

abbreviation add (infixl \<open>\<oplus>\<close> 65) where
  "t \<oplus> u \<equiv> Fun Add [t, u]"

fun example_sig :: "example_symbol \<Rightarrow> example_type list \<Rightarrow> example_type option" where
  "example_sig Zero [] = Some Nat"
| "example_sig Int_zero [] = Some Int"
| "example_sig Add [Nat, Nat] = Some Nat"
| "example_sig Add [Int, Int] = Some Int"
| "example_sig _ _ = None"

text \<open>Interpreting @{locale term_monomorphic_type_system} with a signature gives the typed free
  term stack of first-order terms under the qualifier \<open>example\<close>. The locale has no assumptions.\<close>

interpretation example: term_monomorphic_type_system example_sig .

text \<open>@{command named_notation} gives the typing judgement of the instance the notation
  \<open>\<V> \<turnstile> t : \<tau>\<close>.\<close>

named_notation welltyped: example.welltyped_term

text \<open>Judgements are decided by the typing rules of the instance, \<open>example.welltyped_Fun_iff\<close>
  and \<open>example.welltyped_Var_iff\<close>.\<close>

lemma
  assumes "\<V> \<turnstile> Var x : Int"
  shows "\<V> \<turnstile> Var x \<oplus> Var x : Int"
  using assms
  by (auto simp: example.welltyped_Fun_iff example.welltyped_Var_iff list_all2_Cons1)

lemma
  assumes "\<V> \<turnstile> Var x : Int"
  shows "\<not> \<V> \<turnstile> zero \<oplus> Var x : \<tau>"
  using assms
  by (auto simp: example.welltyped_Fun_iff example.welltyped_Var_iff list_all2_Cons1)


section \<open>A Knuth--Bendix order for the example\<close>

text \<open>The precedence compares the symbols by their arities and then by their ranks: it is the
  lexicographic extension of @{term "(<) :: nat \<Rightarrow> nat \<Rightarrow> bool"} along keys of the shapes, which
  distinct shapes do not share.\<close>

fun symbol_rank :: "example_symbol \<Rightarrow> nat" where
  "symbol_rank Zero = 0"
| "symbol_rank Int_zero = 1"
| "symbol_rank Add = 2"

fun shape_key :: "example_symbol \<times> nat \<Rightarrow> nat \<times> nat" where
  "shape_key (f, n) = (n, symbol_rank f)"

interpretation example_prec: total_wellfounded_lexicographic_extension where
  less\<^sub>1 = "(<) :: nat \<Rightarrow> nat \<Rightarrow> bool" and less\<^sub>2 = "(<) :: nat \<Rightarrow> nat \<Rightarrow> bool" and
  to_pair = shape_key
proof unfold_locales

  have "symbol_rank f = symbol_rank f' \<Longrightarrow> f = f'" for f f'
    by (cases f; cases f') simp_all

  then show "inj shape_key"
    unfolding inj_def
    by auto
qed

text \<open>Interpreting @{locale term_ground_total_kbo} with weights and this precedence on the shapes
  gives the Knuth--Bendix orders \<open>example.term.view_less\<close> on terms and \<open>example.gterm.view_less\<close>
  on ground terms. The goals are the totality of the precedence and the properties of the
  weights.\<close>

interpretation example: term_ground_total_kbo where
  less_prec = example_prec.lexicographic_extension and shape_weight = "const 1" and
  var_weight = 1
  by unfold_locales simp_all

text \<open>Both types of the example signature have a ground term, so every variable of a ground type
  has a ground instance of its type.\<close>

interpretation example: term_monomorphic_inhabited_type_system example_sig
proof unfold_locales
  fix c

  show "\<exists>t. example.gterm.welltyped Map.empty t (Inl c)"
    by
      (cases c)
      (auto simp: example.welltyped_GFun_iff
        intro: exI[of _ "GFun Zero []"] exI[of _ "GFun Int_zero []"])
qed

end
