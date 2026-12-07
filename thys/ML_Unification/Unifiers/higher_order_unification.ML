(*  Title:      ML_Unification/higher_order_unification.ML
    Author:     Kevin Kappelmann TU Muenchen

Higher-order unification from the Pure kernel adjusted to fit the
Unification_Base.unifier type, i.e. moving flex-flex pairs into the theorem
and support of open term unification.
*)

signature HIGHER_ORDER_UNIFICATION =
sig
  include HAS_LOGGER

  val ho_unifiers : term Binders.binders -> Proof.context -> term * term -> Envir.env ->
    (Envir.env * (term * term) list) Seq.seq
  val unify : Unification_Base.unifier
  val norms_unify : Unification_Base.norms
end

structure Higher_Order_Unification : HIGHER_ORDER_UNIFICATION =
struct

val logger = Logger.setup_new_logger Unification_Base.logger "Higher_Order_Unification"

structure Util = Unification_Util
structure Norm = Envir_Normalisation

val norms_unify = Util.beta_eta_short_norms_unif
fun ho_unifiers binders ctxt tp env =
  Unify.hounifiers (map fst binders) (Context.Proof ctxt, env, [tp])
fun unify binders ctxt (tp as (t, p)) env = Seq.make (fn _ =>
  let
    val _ = @{log Logger.DEBUG} ctxt (fn _ => Pretty.block [
        Pretty.str "Higher-order unifying ",
        Util.pretty_unif_problem binders ctxt
          (apply2 (Same.commit (Norm.beta_norm_term_unif env)) tp)
      ] |> Pretty.string_of)
    fun create_env_thmq (env, tpairs) =
      if null tpairs then Seq.single (env, Binders.replace_binders binders t
        |> Util.reflexive Norm.norm_term_types_unif ctxt env)
      else
        let
          val binders = Binders.norm_binders (#inst_norm_term_lhs norms_unify env) binders
          val tp' = (Same.commit (#inst_norm_term_lhs norms_unify env) t,
            Same.commit (#inst_norm_term_rhs norms_unify env) p)
          val cterm_of = Thm.cterm_of ctxt
          val (params, vars) = fold (fn (x, v) => fn (xs, vs) => (x :: xs, cterm_of v :: vs))
            binders ([], [])
        in
          (*create a closed goal such that we can create a theorem including the flex-flex pairs*)
          Term_Util.mk_equals (Binders.binder_types binders) tp'
          |> curry Logic.list_all params
          |> cterm_of |> Goal.init
          (*kind of a hack: resolving against the equality theorem will add the flex-flex pairs to
          the theorem*)
          |> HEADGOAL (match_tac ctxt [@{thm Pure.reflexive}])
          |> Seq.map (Goal.conclude #> Drule.forall_elim_list vars #> pair env)
        end
  in
    (*find the unifiers*)
    ho_unifiers binders ctxt tp env
    |> Seq.maps create_env_thmq
    |> Seq.pull
    |> (fn res => (if is_none res
      then @{log Logger.DEBUG} ctxt (fn _ => Pretty.block [
        Pretty.str "Higher-order unification failed."
      ] |> Pretty.string_of)
      else (); res))
  end)

end

