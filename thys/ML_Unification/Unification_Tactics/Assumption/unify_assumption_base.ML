(*  Title:      ML_Unification/unify_assumption_base.ML
    Author:     Kevin Kappelmann

Assumption tactic with adjustable unifier.
*)
signature UNIFY_ASSUMPTION_BASE =
sig
  include HAS_LOGGER

  val unify_assumption_tac_index : Unification_Base.normalisers -> Unification_Base.unifier ->
    Proof.context -> int -> thm -> (int * thm) Seq.seq
  val unify_assumption_tac : Unification_Base.normalisers -> Unification_Base.unifier ->
    Proof.context -> int -> tactic
end

structure Unify_Assumption_Base : UNIFY_ASSUMPTION_BASE =
struct

val logger = Logger.setup_new_logger Unification_Base.logger "Unify_Assumption_Base"

structure UBase = Unification_Base

local

fun unify_assumption norms unify ctxt i state =
  case try (Term_Util.nth_subgoal i) state of
    NONE => Seq.empty
  | SOME goal =>
    let
      val (rparams, body) = Term_Util.strip_all goal
      val (prems, concl) = Logic.strip_horn body
      val nprems = length prems
      val (binders, unif_ctxt) = Binders.fix_binders rparams ctxt
      val maxidx = Thm.maxidx_of state
      val bounds = map Bound (length rparams - 1 downto 0)
      val params_Ts = Binders.binder_types binders |> rev
      val protected_concl = Logic.protect concl
      fun protect_suffix n = if n = nprems then protected_concl
        else Logic.protect (funpow n (Logic.dest_implies #> snd) body)
      fun close_subgoal state (env, eq_thm) =
        (*rewrite conclusion to match the premise*)
        Tactic_Unification.tac_from_env_tac (Tactic_Unification.rewrite_subgoal_eq_concl_env_tac
          (#inst_term norms) (Unification_Util.inst_norm_subgoal (#inst_thm norms) (#conv norms))
          (Unification_Util.inst_norm_thm (#inst_unif_thm norms) (#conv norms))
          binders eq_thm ctxt i) env state
        |> Seq.maps (eq_assume_tac i)
      fun unify_prem (k, prem) =
        let
          val (yparams, prem_body) = Term_Util.strip_all prem
          val nasms = nprems - Logic.count_prems prem_body
        in
          if nasms < k then Seq.empty
          else
            let
              val (yvars, maxidx') =
                fold_map (fn (y, T) => Term_Util.fresh_var y (params_Ts ---> T)) yparams maxidx
              val prem = Logic.protect
                (Term.subst_bounds (map (fn y => list_comb (y, bounds)) yvars, prem_body))
              val concl = protect_suffix nasms
              val prepared_state = Lazy.lazy (fn _ => if null yparams
                then Conversion_Util.apply_subgoal_conv (Conv.params_conv ~1 (K (Conv.concl_conv (k - 1)
                  (Conv.implies_conv Conversion_Util.protect_conv
                    (Conv.concl_conv (nasms - k) Conversion_Util.protect_conv)))) ctxt) i state
                else Tactic_Util.focus_suffices (Logic.mk_implies (prem, concl))
                  (fn {context, params, concl, schematics, ...} => fn asm =>
                    let
                      val cprems = Drule.strip_imp_prems concl
                      val ps = map snd params
                      val witness = Thm.cterm_of context #> Thm.instantiate_cterm schematics
                        #> (fn cy => Drule.list_comb (cy, ps))
                    in
                      Thm.assume (nth cprems (k - 1))
                      |> Drule.forall_elim_list (map witness (rev yvars))
                      |> Thm_Util.protect
                      |> Thm.implies_elim asm
                      |> Goal.conclude
                      |> Drule.implies_intr_list (take nasms cprems)
                    end)
                  ctxt i state)
            in
              unify binders unif_ctxt (prem, concl) (Envir.empty maxidx')
              |> Seq.maps (fn res => close_subgoal (Lazy.force prepared_state) res)
              |> Seq.map (pair k)
            end
        end
    in tag_list 1 prems |> Seq.of_list |> Seq.maps unify_prem end
in

fun unify_assumption_tac_index norms unify ctxt i state = Seq.make (fn _ =>
  (@{log Logger.DEBUG} ctxt (fn _ => Pretty.breaks [
      Pretty.block [Pretty.str "Trying proof by assumption for subgoal ",
        Pretty.str (string_of_int i), Pretty.str ":"],
      (Term_Util.nth_subgoal i state |> Syntax.pretty_term ctxt)
      handle TERM _ => Pretty.str "<no subgoal for given index>"
    ] |> Pretty.block |> Pretty.string_of);
  unify_assumption norms unify ctxt i state |> Seq.pull))

fun unify_assumption_tac norms = Seq.map snd oooo unify_assumption_tac_index norms

end

end
