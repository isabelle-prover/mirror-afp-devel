\<^marker>\<open>creator "Kevin Kappelmann"\<close>
\<^marker>\<open>contributor "Paul Bachmann"\<close>
subsection \<open>Higher-Order Pattern ML Unification Tests\<close>
theory Higher_Order_Pattern_ML_Unification_Tests
  imports
    ML_Unification_Tests_Base
begin

paragraph \<open>Summary\<close>
text \<open>Tests for @{ML_structure "Higher_Order_Pattern_Unification"}.\<close>

ML\<open>
  structure UC = Unification_Combinator
  structure UU = Unification_Util
  structure TIUHA = Term_Index_Unification_Hints_Args
  open Unification_Tests_Base
  structure Unif = Higher_Order_Pattern_Unification
  val match_types = Type_Unification.e_match
  val match = Unif.match |> match_types
  val closed_match = match []
  val match_hints =
    let fun match binders = UC.add_fallback_matcher
      (fn match_theory => Unif.e_match match_theory match_theory |> match_types)
      ((fn binders =>
        (Hints.map_retrieval (TIUHA.mk_retrieval_pair (K Hints.TI.generalisations) Hints.TI.norm_term |> K)
        #> Hints.UH.map_concl_unifier (match |> K)
        #> Hints.UH.map_norms (Unif.norms_match |> K)
        #> Hints.UH.map_prems_unifier (match |> K))
        |> Context.proof_map
        #> Test_Unification_Hints.try_hints binders)
        |> UC.norm_matcher (UU.inst_norm_terms Unif.norms_match)
        |> UC.fix_matcher
        |> UC.self_assign_matcher
          (K (fn (lhs, _) => (Term.add_tvars lhs [], Term.add_vars lhs []))))
      binders
    in match [] end

  val unif_types = Type_Unification.e_unify
  val unify = Unif.unify |> unif_types
  val closed_unify = unify []
  val unify_hints =
    let fun unif binders = UC.add_fallback_unifier
      (fn unif_theory => Unif.e_unify unif_theory unif_theory |> unif_types)
      ((fn binders =>
        (Hints.UH.map_concl_unifier (match |> K)
        #> Hints.UH.map_norms (Unif.norms_unify |> K)
        #> Hints.UH.map_prems_unifier (unif |> K))
        |> Context.proof_map
        #> Test_Unification_Hints.try_hints binders)
        |> UC.norm_unifier (UU.inst_norm_terms Unif.norms_unify))
      binders
    in unif [] end
  fun check_unit_tests_hints_unif tests = check_unit_tests_hints Unif.norms_unify tests
  fun check_unit_tests_hints_match tests = check_unit_tests_hints Unif.norms_match tests
  fun terms_unify_thms_correct_unif ctxt = terms_unify_thms_correct Unif.norms_unify ctxt
\<close>

subsubsection \<open>Matching\<close>
paragraph \<open>Unit Tests\<close>

ML_command\<open>
  let
    val ctxt = Proof_Context.set_mode Proof_Context.mode_schematic @{context}
      |> Variable.declare_term @{term "f :: nat \<Rightarrow> bool \<Rightarrow> nat"}
    val tests = map (apply2 (Syntax.read_term ctxt))[
      ("?x :: nat", "(?x + 1 :: nat)"),
      ("(g :: nat \<Rightarrow> nat \<Rightarrow> nat) ?x ?x", "(g :: nat \<Rightarrow> nat \<Rightarrow> nat) (?x + 1) (?x + 1)"),
      ("\<lambda>y. (?x :: nat \<Rightarrow> ?'Z) y", "\<lambda>y. f y"),
      ("(g :: ?'X \<Rightarrow> ?'Y \<Rightarrow> ?'Z) (x :: ?'X) (y :: ?'Y)", "(g :: ?'Y \<Rightarrow> ?'Z \<Rightarrow> ?'Z) (x :: ?'Y) (y :: ?'Z)"),
      ("(g :: ?'Z \<Rightarrow> ?'X)", "\<lambda>(x :: ?'X). (g :: ?'X \<Rightarrow> ?'Y) x"),
      ("\<lambda> (x :: nat). (0 :: nat)", "\<lambda> (x :: nat). (0 :: nat)"),
      ("\<lambda> (x :: nat). x", "\<lambda> (x :: nat). x"),
      ("\<lambda> (x :: nat) (y :: bool). (x, y)", "\<lambda> (x :: nat) (y :: bool). (x, y)"),
      ("\<lambda> (x :: ?'A) (y :: bool). (?x :: ?'A \<Rightarrow> bool \<Rightarrow> ?'Z) x y", "\<lambda> (x :: nat) (y :: bool). f x y"),
      ("\<lambda>(x :: ?'X). (g :: ?'X \<Rightarrow> ?'X) x", "(g :: ?'X \<Rightarrow> ?'X)"),
      ("\<lambda>y. (?x :: nat \<Rightarrow> bool \<Rightarrow> nat) y", "\<lambda>y. f y"),
      ("\<lambda>y z. (?x :: nat \<Rightarrow> bool \<Rightarrow> nat) y z", "f")
    ]
    val check = check_unit_tests_hints_match tests true []
  in
    Lecker.test_group ctxt () [
      check "match" closed_match,
      check "match_hints" match_hints
    ]
  end
\<close>

subparagraph \<open>Terms Not in \<open>\<beta>\<close>-Normal Form\<close>

ML_command\<open>
  let
    val ctxt = Proof_Context.set_mode Proof_Context.mode_schematic @{context}
    val (k, suc, zero) = (@{term "k :: nat \<Rightarrow> nat \<Rightarrow> nat"}, @{term Suc}, @{term "0 :: nat"})
    val nat = @{typ nat}
    val (x, y, f) = (Var (("x", 0), nat), Var (("y", 0), nat), Var (("f", 0), nat --> nat))
    val id = Abs ("z", nat, Bound 0)
    (*constructed manually since reading contracts beta-redexes*)
    val tests = [
      (k $ x $ x, k $ (suc $ zero) $ (suc $ (id $ zero))),
      (Abs ("x", nat, f $ (id $ Bound 0)), Abs ("x", nat, Bound 0)),
      (Abs ("x", nat, y), Abs ("x", nat, suc $ (Abs ("u", nat, zero) $ Bound 0)))
    ] @ [apply2 (Syntax.read_term ctxt) ("\<lambda>x. (?g :: nat \<Rightarrow> nat, (?f :: nat \<Rightarrow> nat) (?g x))",
      "\<lambda>x. (\<lambda>y :: nat. y, Suc x)")]
    val check = check_unit_tests_hints_match tests true []
  in
    Lecker.test_group ctxt () [
      check "match" closed_match,
      check "match_hints" match_hints
    ]
  end
\<close>

subparagraph \<open>Asymmetry\<close>
ML_command\<open>
  let
    val ctxt = Proof_Context.set_mode Proof_Context.mode_schematic @{context}
      |> Variable.declare_term @{term "f :: nat \<Rightarrow> bool \<Rightarrow> nat"}
    val tests = map (apply2 (Syntax.read_term ctxt))[
      ("\<lambda>y. f y", "\<lambda>y. (?x :: nat \<Rightarrow> bool \<Rightarrow> nat) y")
    ]
    val check = check_unit_tests_hints_match tests false []
  in
    Lecker.test_group ctxt () [
      check "match" closed_match,
      check "match_hints" match_hints
    ]
  end
\<close>

subparagraph \<open>Ground Hints\<close>

ML_command\<open>
  let
    val ctxt = Proof_Context.set_mode Proof_Context.mode_schematic @{context}
    val hints = map (Skip_Proof.make_thm (Proof_Context.theory_of ctxt) o Syntax.read_term ctxt) [
      "?x \<equiv> 2 \<Longrightarrow> ?x + (-?x :: int) \<equiv> 0",
      "?x \<equiv> 0 \<Longrightarrow> ?y \<equiv> 0 \<Longrightarrow> (?x :: int) + ?y \<equiv> 0"
    ]
    val tests = map (apply2 (Syntax.read_term ctxt))[
      ("(2 + -2) + (0 + 0) :: int", "0 :: int")
    ]
    val check_hints = check_unit_tests_hints_match tests
  in
    Lecker.test_group ctxt () [
      check_hints false [] "match" closed_match,
      check_hints false [] "match_hints without hints" match_hints,
      check_hints true hints "match_hints with hints" match_hints
    ]
  end
\<close>


subparagraph \<open>Hints with Premises\<close>

ML_command\<open>
  let
    val ctxt = Proof_Context.set_mode Proof_Context.mode_schematic @{context}
      |> fold Variable.declare_term [@{term "f :: nat \<Rightarrow> nat"}, @{term "g :: nat \<Rightarrow> nat"},
        @{term "h :: nat \<Rightarrow> nat \<Rightarrow> nat"}, @{term "a :: nat"}, @{term "c :: nat"},
        @{term "d :: nat"}]
    val read = Syntax.read_term ctxt
    val read_hint = Skip_Proof.make_thm (Proof_Context.theory_of ctxt) o read
    fun check should_succeed hint test = check_unit_tests_hints_match [apply2 read test]
      should_succeed [read_hint hint] "match_hints" match_hints
  in
    Lecker.test_group ctxt () [
      check true "?x \<equiv> ?y \<Longrightarrow> f ?x \<equiv> g ?y" ("f a", "g a"),
      check true "?x \<equiv> c \<Longrightarrow> f ?x \<equiv> d" ("f ?y", "d"),
      check false "?x \<equiv> c \<Longrightarrow> f ?x \<equiv> f c" ("h ?y ?y", "h (f ?z) (f c)"),
      check false "f ?x \<equiv> c" ("h (f ?y) ?y", "h c d"),
      check true "f ?x \<equiv> c" ("h ?y (f ?y)", "h d c")
    ]
  end
\<close>

subsubsection \<open>Unification\<close>

paragraph \<open>Generated Tests\<close>
subparagraph \<open>First-Order\<close>

ML_command\<open>
  structure Test_Params =
  struct
    val unify = closed_unify
    val unify_hints = unify_hints
    val norms = Unif.norms_unify
    val params = {
      nv = 4,
      ni = 2,
      max_h = 5,
      max_args = 4
    }
  end
  structure First_Order_Tests = First_Order_Unification_Tests(Test_Params)
  val _ = First_Order_Tests.tests @{context} (SpecCheck_Random.new ())
\<close>

subparagraph \<open>Higher-Order Pattern\<close>

ML_file\<open>higher_order_pattern_unification_tests.ML\<close>

ML_command\<open>
  val ctxt = @{context}
  val tests = Higher_Order_Pattern_Unification_Tests.unit_tests_unifiable ctxt
  val check_hints = check_unit_tests_hints_unif tests
  val _ = Lecker.test_group ctxt () [
      check_hints true [] "unify" closed_unify,
      check_hints true [] "unify_hints" unify_hints
    ]
\<close>

paragraph \<open>Unit Tests\<close>
subparagraph \<open>Terms Not in \<open>\<beta>\<close>-Normal Form\<close>

ML_command\<open>
  let
    val ctxt = Proof_Context.set_mode Proof_Context.mode_schematic @{context}
    val (nat, x) = (@{typ nat}, Var (("x", 0), @{typ nat}))
    (*constructed manually since reading contracts beta-redexes*)
    val tests = [(x, @{term Suc} $ (Abs ("u", nat, @{term "0 :: nat"}) $ x))]
    val check_hints = check_unit_tests_hints_unif tests
  in
    Lecker.test_group ctxt () [
      check_hints true [] "unify" closed_unify,
      check_hints true [] "unify_hints" unify_hints
    ]
  end
\<close>

subparagraph \<open>Occurrences Removed by \<open>\<beta>\<close>\<close>

ML_command\<open>
  let
    val ctxt = Proof_Context.set_mode Proof_Context.mode_schematic @{context}
    val (x, c) = (Var (("x", 0), @{typ nat}), @{term "0 :: nat"})
    (*constructed manually since reading contracts beta-redexes*)
    val tests = [
      (x, Abs ("y", @{typ nat}, c) $ x),
      (Abs ("u", @{typ nat}, x), Abs ("u", @{typ nat}, Abs ("y", @{typ nat}, c) $ Bound 0))
    ]
    val check = check_unit_tests_hints_unif tests true []
  in
    Lecker.test_group ctxt () [
      check "unify" closed_unify,
      check "unify_hints" unify_hints
    ]
  end
\<close>

ML_command\<open>
  let
    val ctxt = Proof_Context.set_mode Proof_Context.mode_schematic @{context}
    val hop_var = Higher_Order_Pattern_Var_Unification.e_unify UC.fail_unify
    val unify_hop_var = (Unif.e_unify hop_var UC.fail_unify |> unif_types) []
    val (nat, c) = (@{typ nat}, @{term "0 :: nat"})
    val (F, P) = (Var (("F", 0), nat --> nat), Var (("P", 0), [nat, nat] ---> nat))
    val (const, id) = (Abs ("z", nat, c), Abs ("z", nat, Bound 0))
    (*constructed manually since reading contracts beta-redexes*)
    val succeeding = [
      (Abs ("x", nat, Abs ("y", nat, F $ Bound 1)),
        Abs ("x", nat, Abs ("y", nat, P $ Bound 1 $ (const $ Bound 0)))),
      (Abs ("x", nat, F $ Bound 0), Abs ("x", nat, P $ Bound 0 $ (const $ (F $ Bound 0)))),
      apply2 (Syntax.read_term ctxt)
        ("\<lambda>x y :: nat. (?G :: nat \<Rightarrow> nat, (?F :: nat \<Rightarrow> nat) x)",
        "\<lambda>x y :: nat. (\<lambda>z :: nat. 0 :: nat, (?P :: nat \<Rightarrow> nat \<Rightarrow> nat) x (?G y))")
    ]
    val failing = [
      (Abs ("x", nat, Abs ("y", nat, F $ Bound 1)),
        Abs ("x", nat, Abs ("y", nat, P $ Bound 1 $ (@{term Suc} $ (id $ Bound 0))))),
      (Abs ("x", nat, F $ Bound 0), Abs ("x", nat, P $ Bound 0 $ (id $ (F $ Bound 0))))
    ]
  in
    Lecker.test_group ctxt () [
      check_unit_tests_hints_unif succeeding true [] "unify_hop_var" unify_hop_var,
      check_unit_tests_hints_unif failing false [] "unify_hop_var" unify_hop_var
    ]
  end
\<close>

subparagraph \<open>With Unification Hints\<close>

ML_command\<open>
  let
    val ctxt = Proof_Context.set_mode Proof_Context.mode_schematic @{context}
      |> Variable.declare_term @{term "f :: (nat \<Rightarrow> nat) \<times> nat \<Rightarrow> nat"}
      |> Variable.declare_term @{term "g :: nat \<times> nat \<Rightarrow> nat"}
      |> Variable.declare_term @{term "h :: nat"}
    val hints = map (Skip_Proof.make_thm (Proof_Context.theory_of ctxt) o Syntax.read_term ctxt) [
      "?x \<equiv> (0 :: nat) \<Longrightarrow> ?y \<equiv> ?z \<Longrightarrow> ?x + ?y \<equiv> ?z",
      "(?x :: ?'X) \<equiv> (?y :: ?'X) \<Longrightarrow> id ?x \<equiv> ?y",
      "(?x1 :: nat) \<equiv> ?x2 \<Longrightarrow> (?y1 :: nat) \<equiv> ?y2 \<Longrightarrow> ?x1 + ?y1 \<equiv> ?y2 + ?x2"
    ]
    val tests = map (apply2 (Syntax.read_term ctxt)) [
      ("\<lambda> x y. 0 + 1 :: nat", "\<lambda> x y. 1 :: nat"),
      ("\<lambda> x. 0 + 0 + x :: nat", "\<lambda> x. x :: nat"),
      ("\<lambda> x y. 0 + Suc ?x", "\<lambda> x y. Suc 2"),
      ("\<lambda> (x :: nat) (y :: nat). y + (0 + x)", "\<lambda> (x :: nat) (y :: nat). x + (0 + y)"),
      ("f (\<lambda> u. g (?x, h), h)", "id (f (\<lambda> u. ?y, 0 + h))")
   ]
    val check_hints = check_unit_tests_hints_unif tests
  in
    Lecker.test_group ctxt () [
      check_hints false [] "unify" closed_unify,
      check_hints false [] "unify_hints without hints" unify_hints,
      check_hints true hints "unify_hints with hints" unify_hints
    ]
  end
\<close>

end
