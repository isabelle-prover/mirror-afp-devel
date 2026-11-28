(*  Title:      ML_Unification/unification_combinator.ML
    Author:     Kevin Kappelmann

Unification combinators.
*)
signature UNIFICATION_COMBINATOR =
sig
  (* failures *)
  val fail_closed_unify : Unification_Base.closed_unifier
  val fail_unify : Unification_Base.unifier
  val fail_e_unify : Unification_Base.e_unifier

  val fail_closed_match : Unification_Base.closed_matcher
  val fail_match : Unification_Base.matcher
  val fail_e_match : Unification_Base.e_matcher

  (* fallbacks *)
  (*"add_fallback_e_unifier u1 u2 u" creates a unifier that calls u1 with fallback unifier "u2 u"*)
  val add_fallback_e_unifier : Unification_Base.e_unifier -> Unification_Base.e_unifier ->
    Unification_Base.e_unifier
  (*"add_fallback_unifier u1 u2" creates a unifier that calls u1 with fallback unifier u2*)
  val add_fallback_unifier : Unification_Base.e_unifier -> Unification_Base.unifier ->
    Unification_Base.unifier

  val add_fallback_e_matcher : Unification_Base.e_matcher -> Unification_Base.e_matcher ->
    Unification_Base.e_matcher
  val add_fallback_matcher : Unification_Base.e_matcher -> Unification_Base.matcher ->
    Unification_Base.matcher

  (* symmetry *)
  (*try flipped unifier*)
  val flip_closed_unifier : Unification_Base.closed_unifier -> Unification_Base.closed_unifier
  val flip_unifier : Unification_Base.unifier -> Unification_Base.unifier
  val flip_e_unifier : Unification_Base.e_unifier -> Unification_Base.e_unifier

  val flip_closed_matcher : Unification_Base.closed_matcher -> Unification_Base.closed_matcher
  val flip_matcher : Unification_Base.matcher -> Unification_Base.matcher
  val flip_e_matcher : Unification_Base.e_matcher -> Unification_Base.e_matcher

  (* sequential *)
  (*try all unifiers in sequence*)
  val concat_closed_unifiers : Unification_Base.closed_unifier list ->
    Unification_Base.closed_unifier
  val concat_closed_matchers : Unification_Base.closed_matcher list ->
    Unification_Base.closed_matcher
  val concat_unifiers : Unification_Base.unifier list -> Unification_Base.unifier
  val concat_matchers : Unification_Base.matcher list -> Unification_Base.matcher
  val concat_e_unifiers : Unification_Base.e_unifier list -> Unification_Base.e_unifier
  val concat_e_matchers : Unification_Base.e_matcher list -> Unification_Base.e_matcher

  val orelse_closed_unifiers : Unification_Base.closed_unifier list ->
    Unification_Base.closed_unifier
  val orelse_closed_matchers : Unification_Base.closed_matcher list ->
    Unification_Base.closed_matcher
  val orelse_unifiers : Unification_Base.unifier list -> Unification_Base.unifier
  val orelse_matchers : Unification_Base.matcher list -> Unification_Base.matcher
  val orelse_e_unifiers : Unification_Base.e_unifier list -> Unification_Base.e_unifier
  val orelse_e_matchers : Unification_Base.e_matcher list -> Unification_Base.e_matcher

  (* normalisation *)
  (*apply normalisers before calling the matcher/unifier.
  Precondition: for all \<sigma>' \<supseteq> \<sigma>. inst_norm_term_x(\<sigma>', norm_x(\<sigma>, x)) \<equiv>\<^sub>\<alpha> inst_norm_term_x(\<sigma>', x)*)
  val norm_closed_unifier : Envir_Normalisation.term_norm * Envir_Normalisation.term_norm ->
    Unification_Base.closed_unifier -> Unification_Base.closed_unifier
  val norm_unifier : Envir_Normalisation.term_norm * Envir_Normalisation.term_norm ->
    Unification_Base.unifier -> Unification_Base.unifier
  (*precondition: the lhs's image contains no schematic term or type variable;
  use fix_matcher if required*)
  val norm_closed_matcher : Envir_Normalisation.term_norm * Envir_Normalisation.term_norm ->
    Unification_Base.closed_matcher -> Unification_Base.closed_matcher
  val norm_matcher : Envir_Normalisation.term_norm * Envir_Normalisation.term_norm ->
    Unification_Base.matcher -> Unification_Base.matcher

  (* misc *)
  (*fixes the variables of rhs and of the images of lhs's variables*)
  val fix_matcher : Unification_Base.matcher -> Unification_Base.matcher

  (*assigns variables to themselves*)
  val self_assign_matcher : (term Binders.binders -> term * term ->
      (indexname * sort) list * (indexname * typ) list) -> Unification_Base.matcher ->
    Unification_Base.matcher
end

structure Unification_Combinator : UNIFICATION_COMBINATOR =
struct

structure UB = Unification_Base

(* failures *)
val fail_closed_unify = K o K o K Seq.empty
val fail_unify = K fail_closed_unify
val fail_e_unify = K fail_unify

val fail_closed_match = fail_closed_unify
val fail_match = fail_unify
val fail_e_match = fail_e_unify

(* fallbacks *)
fun add_fallback_e_unifier e_unif1 e_unif2 = e_unif1 o e_unif2
fun add_fallback_unifier e_unif1 e_unif2 = add_fallback_e_unifier e_unif1 (K e_unif2) fail_unify

val add_fallback_e_matcher = add_fallback_e_unifier
fun add_fallback_matcher e_match1 e_match2 = add_fallback_e_matcher e_match1 (K e_match2) fail_match

(* symmetry *)
fun flip_closed_unifier unif ctxt tp = unif ctxt (swap tp)
  #> Seq.map (apsnd Unification_Base.symmetric)
fun flip_unifier unif = flip_closed_unifier o unif
fun flip_e_unifier unif = flip_unifier o unif

val flip_closed_matcher = flip_closed_unifier
val flip_matcher = flip_unifier
val flip_e_matcher = flip_e_unifier

(* sequential *)
fun concat_closed_unifiers unifiers ctxt tp =
  fold_rev (fn unify => curry Seq.APPEND (unify ctxt tp)) unifiers Seq.fail
val concat_closed_matchers = concat_closed_unifiers

fun concat_unifiers unifiers binders ctxt tp =
  fold_rev (fn unify => curry Seq.APPEND (unify binders ctxt tp)) unifiers Seq.fail
val concat_matchers = concat_unifiers

fun concat_e_unifiers unifiers unif binders ctxt tp =
  fold_rev (fn unify => curry Seq.APPEND (unify unif binders ctxt tp)) unifiers Seq.fail
val concat_e_matchers = concat_e_unifiers

fun orelse_closed_unifiers unifiers ctxt tp =
  fold_rev (fn unify => curry Tactic_Util.ORELSE (unify ctxt tp)) unifiers Seq.fail
val orelse_closed_matchers = orelse_closed_unifiers

fun orelse_unifiers unifiers binders ctxt tp =
  fold_rev (fn unify => curry Tactic_Util.ORELSE (unify binders ctxt tp)) unifiers Seq.fail
val orelse_matchers = orelse_unifiers

fun orelse_e_unifiers unifiers unif binders ctxt tp =
  fold_rev (fn unify => curry Tactic_Util.ORELSE (unify unif binders ctxt tp)) unifiers Seq.fail
val orelse_e_matchers = orelse_e_unifiers

(* normalisation *)
fun norm_closed_unifier (norm_s, norm_t) unif ctxt (s, t) env =
  unif ctxt (Same.commit (norm_s env) s, Same.commit (norm_t env) t) env

fun norm_unifier (norms as (_, norm)) unif binders ctxt tp env =
  norm_closed_unifier norms (unif (Binders.norm_binders (norm env) binders)) ctxt tp env
fun norm_closed_matcher norms match ctxt (pt as (p, _)) env =
  let
    val unassigned_vars =
      filter_out (Vartab.defined (Envir.term_env env) o fst) (Term.add_vars p [])
    fun restore_types (Envir.Envir {maxidx, tenv, tyenv}) = Envir.Envir {maxidx = maxidx,
      tenv = fold (fn (x, T) => Vartab.map_entry x (apfst (K T))) unassigned_vars tenv,
      tyenv = tyenv}
  in norm_closed_unifier norms match ctxt pt env |> Seq.map (apfst restore_types) end

fun norm_matcher (norms as (_, norm)) match binders ctxt pt env =
  norm_closed_matcher norms (match (Binders.norm_binders (norm env) binders)) ctxt pt env

(* misc *)
local
  fun restrict keys tab = fold (fn (x, _) => fn res =>
    case Vartab.lookup tab x of SOME v => Vartab.update (x, v) res | NONE => res) keys Vartab.empty
  fun add_new old f =
    Vartab.fold (fn (x, v) => not (Vartab.defined old x) ? Vartab.update_new (x, f v))
in
fun fix_matcher match binders ctxt (lhs, rhs) (Envir.Envir {maxidx, tenv, tyenv}) =
  let
    val (tyenv_lhs, tenv_lhs) =
      (restrict (Term.add_tvars lhs []) tyenv, restrict (Term.add_vars lhs []) tenv)
    val ts = Vartab.fold (cons o Logic.mk_type o snd o snd) tyenv_lhs []
      |> Vartab.fold (cons o snd o snd) tenv_lhs
    val (inst as (instT, _), ctxt) = Variable.set_body true ctxt
      |> Variable.import_inst true (rhs :: ts)
      ||> Variable.restore_body ctxt
    val (fixT, fix) = (Term_Subst.instantiateT instT, Term_Subst.instantiate inst)
    val revert_inst as (revert_instT, revert_inst_vars) = Variable.import_inst_revert inst
    val (revertT, revert) =
      (Term_Subst.instantiateT_frees revert_instT, Term_Subst.instantiate_frees revert_inst)
    val env_lhs = Envir.Envir {maxidx = maxidx, tenv = Vartab.map (K (apsnd fix)) tenv_lhs,
      tyenv = Vartab.map (K (apsnd fixT)) tyenv_lhs}
    fun add_new_assignments (Envir.Envir {maxidx, tenv = tenv', tyenv = tyenv'}) = Envir.Envir {
      maxidx = maxidx, tenv = add_new tenv_lhs (fn (T, t) => (revertT T, revert t)) tenv' tenv,
      tyenv = add_new tyenv_lhs (apsnd revertT) tyenv' tyenv}
    val revert_thm = Thm.instantiate_frees (TFrees.map (K (Thm.ctyp_of ctxt)) revert_instT,
      Frees.map (K (Thm.cterm_of ctxt)) revert_inst_vars)
  in
    match (map (fn ((n, T), t) => ((n, fixT T), fix t)) binders) ctxt (lhs, fix rhs) env_lhs
    |> Seq.map (fn (env, thm) => (add_new_assignments env, revert_thm thm))
  end
end

fun self_assign_matcher get_vars match binders ctxt tp =
  let
    val (tvars, vars) = get_vars binders tp
    fun self_assign (Envir.Envir {maxidx, tenv, tyenv}) = Envir.Envir {maxidx = maxidx,
      tenv = fold (fn v as (x, T) => not (Vartab.defined tenv x) ? Vartab.update (x, (T, Var v)))
        vars tenv,
      tyenv = fold (fn v as (x, S) => not (Vartab.defined tyenv x) ? Vartab.update (x, (S, TVar v)))
        tvars tyenv}
  in match binders ctxt tp #> Seq.map (apfst self_assign) end

end
