(*  Title:      ML_Unification/unify_assumption_base.ML
    Author:     Kevin Kappelmann

Assumption tactic with adjustable unifier.
*)
signature UNIFY_ASSUMPTION_BASE =
sig
  include HAS_LOGGER

  val unify_assumption_tac_index : Unification_Base.joint_norms -> Unification_Base.unifier ->
    Proof.context -> int -> thm -> (int * thm) Seq.seq
  val unify_assumption_tac : Unification_Base.joint_norms -> Unification_Base.unifier ->
    Proof.context -> int -> tactic
end

structure Unify_Assumption_Base : UNIFY_ASSUMPTION_BASE =
struct

val logger = Logger.setup_new_logger Unification_Base.logger "Unify_Assumption_Base"

structure CU = Conversion_Util

local
fun protected_meta_allE ctxt n =
  let
    val suffix = suffix o string_of_int
    val (Pn, Wn) = ("P", "W")
    val ((ysN, ysT), ys) = map_range (fn i => Free (suffix i "y", TFree (suffix i "'a", []))) n
      |> `(map_split dest_Free)
    val P = list_comb (Free (Pn, ysT ---> propT), ys)
    val cterm_of = Thm.cterm_of ctxt
    val (major, minor) = apply2 cterm_of (fold_rev Logic.all ys P,
      Logic.mk_implies (Logic.protect P, Free (Wn, propT)))
  in
    fold (cterm_of #> Thm.forall_elim) ys (Thm.assume major)
    |> CU.apply_thm_conv CU.protect_conv
    |> Thm.implies_elim (Thm.assume minor)
    |> Drule.implies_intr_list [major, minor]
    |> Thm.generalize (apply2 Names.make_set (map (dest_TFree #> fst) ysT, Pn :: Wn :: ysN)) 0
  end

fun unify_assumption norms unify ctxt i state = case try (Term_Util.nth_subgoal i) state of
    NONE => Seq.empty
  | SOME goal =>
    let
      val (rparams, body) = Term_Util.strip_all goal
      val prems = Logic.strip_imp_prems body
      val nprems = length prems
      fun protect_suffix n = Logic.protect (funpow n (Logic.dest_implies #> snd) body)
      fun goal_conv conv = CU.apply_subgoal_conv (CU.params_conv ~1 conv) i
      fun unify_close rparams tp maxidx state =
        let val (binders, env) = Binders.fix_binders rparams (Envir.empty maxidx)
        in
          unify binders ctxt tp env
          |> Seq.maps (fn (env, eq_thm) => Tactic_Unification.tac_from_env_tac
            (Tactic_Unification.rewrite_subgoal_eq_concl_env_tac (#inst_norm_params norms)
              (Unification_Util.inst_norm_subgoal (#inst_thm norms) (#conv norms))
              (#inst_norm_unif_thm norms) binders eq_thm ctxt i) env (Lazy.force state))
          |> Seq.maps (eq_assume_tac i)
        end
      fun unify_prem k prem =
        let
          val (yparams, prem_body) = Term_Util.strip_all prem
          val nasms = nprems - Logic.count_prems prem_body
        in
          if nasms < k then Seq.empty
          else if null yparams then unify_close rparams (Logic.protect prem, protect_suffix nasms)
            (Thm.maxidx_of state) (Lazy.lazy (fn _ => goal_conv
              (Conv.concl_conv (k - 1) (Conv.implies_conv CU.protect_conv
                (Conv.concl_conv (nasms - k) CU.protect_conv))) state))
          else
            let
              val state = goal_conv (Conv.concl_conv nasms CU.protect_conv) state
                |> Thm.rotate_rule (k - 1) i
              val rule = protected_meta_allE ctxt (length yparams)
                |> Thm.lift_rule (Thm.cprem_of state i)
              val ((P, PT), (W, _)) = apply2 (Term.head_of #> dest_Var)
                (Thm.major_prem_of rule, Logic.strip_assums_concl (Thm.concl_of rule))
              val instT = map2 (fn T => fn (_, U) => (dest_TVar T, Thm.ctyp_of ctxt U))
                  (drop (length rparams) (binder_types PT)) (rev yparams)
                |> TVars.make
              val inst = [(P, fold Term.abs (yparams @ rparams) prem_body),
                  (W, fold Term.abs rparams (protect_suffix nasms))]
                |> map (fn (x, t) => Thm.cterm_of ctxt t |> `Thm.typ_of_cterm |>> pair x)
                |> Vars.make
            in
              SINGLE (Thm.bicompose (SOME ctxt) {flatten = true, match = true, incremented = true}
                (true, Thm.instantiate_beta (instT, inst) rule, 2) i) state
              |> the |> (fn state =>
                let val (rparams, (prems, concl)) = Term_Util.strip_nth_subgoal i state
                in
                  unify_close rparams (List.last prems, concl) (Thm.maxidx_of state)
                    (Lazy.value state)
                end)
            end
        end
    in
      tag_list 1 prems |> Seq.of_list
      |> Seq.maps (fn (k, prem) => unify_prem k prem |> Seq.map (pair k))
    end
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
