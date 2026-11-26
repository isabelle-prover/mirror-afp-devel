(*  Title:      ML_Unification/tests_base.ML
    Author:     Kevin Kappelmann

Basic setup for ML unifier tests.

TODO: generalise for unifiers with open terms; currently, all tests work with closed terms.
*)
signature UNIFICATION_TESTS_BASE =
sig

  structure Hints : TERM_INDEX_UNIFICATION_HINTS
  val add_hint : Unification_Hints_Base.unif_hint -> Context.generic -> Context.generic
  val add_hints : thm list -> Proof.context -> Proof.context

  val term_gen : Proof.context -> int -> int -> int * int * int * int ->
    (int -> int -> int SpecCheck_Generator.gen) -> term SpecCheck_Generator.gen
  val term_pair_gen : Proof.context -> int -> int -> int * int * int * int ->
    (int -> int -> int SpecCheck_Generator.gen) ->
    (term * term) SpecCheck_Generator.gen

  val term_gen' : Proof.context -> int -> int -> int * int * int * int -> int ->
    int -> term SpecCheck_Generator.gen
  val term_pair_gen' : Proof.context -> int -> int -> int * int * int * int ->
    int -> int -> (term * term) SpecCheck_Generator.gen

  (*all results satisfy the specification of the given norms*)
  val thms_correct : Unification_Base.norms -> Proof.context -> Unification_Base.closed_unifier ->
    (term * term) SpecCheck_Property.pred

  val terms_unify : Proof.context -> Unification_Base.closed_unifier ->
    (term * term) SpecCheck_Property.pred

  (*there is a result and all results satisfy the specification of the given norms*)
  val terms_unify_thms_correct : Unification_Base.norms -> Proof.context ->
    Unification_Base.closed_unifier -> (term * term) SpecCheck_Property.pred

  val check : (term * term, 'a) SpecCheck_Generator.gen_state -> string ->
    (term * term) SpecCheck_Property.prop ->
    (Proof.context, 'a) Lecker.test_state

  val check_thm : Unification_Base.norms -> (term * term, 'a) SpecCheck_Generator.gen_state ->
    string -> Unification_Base.closed_unifier -> (Proof.context, 'a) Lecker.test_state

  val check_list : (term * term) list -> string ->
    (term * term) SpecCheck_Property.prop -> Proof.context ->
    (term * term) Seq.seq

  val check_unit_tests_hints : Unification_Base.norms -> (term * term) list -> bool ->
    thm list -> string -> Unification_Base.closed_unifier -> (Proof.context, 'a) Lecker.test_state

end

structure Unification_Tests_Base : UNIFICATION_TESTS_BASE =
struct

structure Hints = Test_Unification_Hints

val add_hint = Test_Unification_Hints.add_hint_prio o rpair Prio.MEDIUM
fun add_hints thms ctxt = fold add_hint thms (Context.Proof ctxt) |> Context.proof_of

structure Gen = SpecCheck_Generator
structure UUtil = Unification_Util
structure CUtil = Conversion_Util

fun term_num_args_gen nv ni weights num_args_gen h i =
  Gen.zip (Gen.aterm' (Gen.nonneg nv) (Gen.nonneg ni) weights) (num_args_gen h i)

fun term_gen ctxt nv ni weights num_args_gen =
  let val ctxt' = Proof_Context.set_mode Proof_Context.mode_schematic ctxt
  in
    Gen.term_tree (term_num_args_gen nv ni weights num_args_gen)
    |> Gen.map (try (singleton (Variable.polymorphic ctxt') o Syntax.check_term ctxt'))
    |> Gen.filter is_some
    |> Gen.map the
  end

fun term_pair_gen ctxt nv ni weights num_args_gen =
  let
    val ctxt' = Proof_Context.set_mode Proof_Context.mode_schematic ctxt
    val term_gen = Gen.term_tree (term_num_args_gen nv ni weights num_args_gen)
  in
    Gen.zip term_gen term_gen
    |> Gen.map (fn (s, t) => try (Variable.polymorphic ctxt' o Syntax.check_terms ctxt') [s, t])
    |> Gen.filter is_some
    |> Gen.map (fn SOME [s, t] => (s, t))
  end

fun num_args_gen max_h max_args h _ = if h > max_h then Gen.return 0 else Gen.nonneg max_args

fun term_gen' ctxt nv ni weights max_h max_args =
  term_gen ctxt nv ni weights (num_args_gen max_h max_args)

fun term_pair_gen' ctxt nv ni weights max_h max_args =
  term_pair_gen ctxt nv ni weights (num_args_gen max_h max_args)

fun show_termpair ctxt =
  let val pretty_term = Syntax.pretty_term ctxt
  in SpecCheck_Show.zip pretty_term pretty_term end

val shrink_termpair = SpecCheck_Shrink.product SpecCheck_Shrink.term SpecCheck_Shrink.none

fun results ctxt unif tp = unif ctxt tp (UUtil.empty_envir tp)

fun results_correct (norms : Unification_Base.norms) ctxt (s, t) =
  let
    val (norm_s, norm_t) = UUtil.inst_norm_terms norms
    fun correct (env, thm) =
      let
        val thm = #inst_norm_unif_thm norms ctxt env thm
        val (lhs, rhs) = Thm.prop_of thm |> Logic.dest_equals
      in
        Thm.no_prems thm andalso lhs aconv Same.commit (norm_s env) s
        andalso rhs aconv Same.commit (norm_t env) t
      end
    fun all_correct resq = (case Seq.pull resq of
        NONE => true
      | SOME (res, resq) => correct res andalso all_correct resq)
  in all_correct end

fun thms_correct norms ctxt unif tp = results ctxt unif tp |> results_correct norms ctxt tp

fun terms_unify ctxt unif tp = is_some (Seq.pull (results ctxt unif tp))

fun terms_unify_thms_correct norms ctxt unif tp = (case Seq.pull (results ctxt unif tp) of
    NONE => false
  | SOME (res, resq) => results_correct norms ctxt tp (Seq.cons res resq))

fun check gen name prop ctxt =
  SpecCheck.check_shrink (show_termpair ctxt) shrink_termpair
    gen name prop ctxt

fun check_thm norms gen name unif ctxt = check gen ("Theorem correctness: " ^ name)
  (SpecCheck_Property.==> (terms_unify ctxt unif, thms_correct norms ctxt unif))
  ctxt

fun check_list tests name prop ctxt =
  SpecCheck.check_list (show_termpair ctxt) tests name prop ctxt

fun check_unit_tests_hints norms tests should_succeed hints name unif ctxt s =
  let val ctxt' = add_hints hints ctxt
  in
    check_list tests name
      (SpecCheck_Property.prop
        (if should_succeed then terms_unify_thms_correct norms ctxt' unif
        else not o terms_unify ctxt' unif))
      ctxt'
    |> K s
  end

end
