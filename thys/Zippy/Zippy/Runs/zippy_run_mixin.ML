(*  Title:      Zippy/zippy_run_mixin.ML
    Author:     Kevin Kappelmann
*)
signature ZIPPY_RUN_MIXIN =
sig
  include ZIPPY_LOGGER_MIXIN_BASE
  include ZIPPY_RUN_MIXIN_BASE
  include \<^eval>\<open>sfx_ParaT_nargs "MORPH_BASE"\<close>
  sharing type M.t = Seq_From_Monad.M.t

  type ('s, @{AllT_args encl: "" ""}) finished_data = {
    thm_states : GClusters.GCS.state Seq.seq,
    steps : int,
    step_state : 's,
    monad_state : @{AllT_args} Seq_From_Monad.state}

  val repeat_step : (@{ParaT_args} 's, (Results.results option * 's) option) morph ->
    (int -> (@{ParaT_args} 's,
      (('s, @{AllT_args encl: "" ""}) finished_data, 'u) Zippy_Run_Result.result Seq.seq) morph) ->
    (int -> (@{ParaT_args} 's,
      (('s, @{AllT_args encl: "" ""}) finished_data, 'u) Zippy_Run_Result.result Seq.seq) morph) ->
    int option -> @{AllT_args} Seq_From_Monad.state -> 's ->
    (('s, @{AllT_args encl: "" ""}) finished_data, 'u) Zippy_Run_Result.result Seq.seq

  val filter_unfinished_statesq : GClusters.GCS.state Seq.seq -> GClusters.GCS.state Seq.seq
  val mk_unreturned_statesq :
    (@{ParaT_args} @{AllT_args} GClusters.L.container, GClusters.GCS.state Seq.seq) morph ->
    (@{ParaT_args} @{AllT_args} GClusters.L.container, GClusters.GCS.state Seq.seq) morph
end

functor Zippy_Run_Mixin(
    structure Run : ZIPPY_RUN_MIXIN_BASE
    structure Exn : ZIPPY_EXCEPTION_MIXIN
    sharing type Exn.M.t = Run.Seq_From_Monad.M.t
    val with_state : (@{AllT_args} Run.Seq_From_Monad.state -> (@{ParaT_args} 'a, 'b) Exn.morph) ->
      (@{ParaT_args} 'a, 'b) Exn.morph
    structure Ctxt : ZIPPY_CTXT_STATE_MIXIN
    sharing type Ctxt.M.t = Run.Seq_From_Monad.M.t
    structure Log : ZIPPY_LOGGER_MIXIN_BASE
  ) : ZIPPY_RUN_MIXIN =
struct

open Run Log
structure Show = SpecCheck_Show
structure RR = Zippy_Run_Result
structure MU = Zippy_Monad_Util(Seq_From_Monad.M); open MU MU.MB
structure GClusters = Zippy_Goal_Clusters_Mixin(GClusters)
structure GClusters_Results = Zippy_Goal_Results_Mixin(GClusters_Results)

type ('s, @{AllT_args encl: "" ""}) finished_data = {
  thm_states : GClusters.GCS.state Seq.seq,
  steps : int,
  step_state : 's,
  monad_state : @{AllT_args} Seq_From_Monad.state}

fun pretty_fuel NONE = Pretty.str "Unlimited"
  | pretty_fuel (SOME n) = Show.int n

local open SC Mo A
  fun finished_data steps step_state monad_state thm_states = {steps = steps,
    step_state = step_state, monad_state = monad_state, thm_states = thm_states}
in
fun repeat_step step finish_empty_fuel finish_no_steps =
  let fun run steps opt_fuel ms s = Seq.make (fn _ => Ctxt.get_ctxt () >>= (fn ctxt => s |>
    (if the_default 1 opt_fuel <= 0
    then (@{log Logger.DEBUG} ctxt (fn _ => Pretty.block [
          Pretty.str "Ran out of fuel after ", Show.int steps, Pretty.str " step(s)."
        ] |> Pretty.string_of);
      finish_empty_fuel steps)
    else Exn.AE.catch'
      (fn s => (@{log Logger.TRACE} ctxt (fn _ => Pretty.breaks [
            Pretty.str "Running one step.",
            Pretty.block [Pretty.str "Step count: ", Show.int steps, Pretty.str "."],
            Pretty.block [Pretty.str "Remaining fuel: ", pretty_fuel opt_fuel]
          ] |> Pretty.block |> Pretty.string_of);
        step s)
      >>= (fn x => x |>
        let val steps = steps + 1
        in AC.opt
          (Ctxt.with_ctxt (fn ctxt => fn _ => (@{log Logger.DEBUG} ctxt (fn _ => "No more steps left.");
            finish_no_steps steps s)))
          (with_state (fn ms => fn (opt_results, s) =>
            let val nextsq = run steps (Option.map General_Util.pred opt_fuel) ms
            in case opt_results of
              NONE => Ctxt.get_ctxt () >>= (fn ctxt =>
                (@{log Logger.DEBUG} ctxt (fn _ => "No step result. Continuing with next step.");
                arr nextsq s))
            | SOME results => s |> Ctxt.with_ctxt (fn ctxt => arr (nextsq #>
                (if Results.has_results results
                then (@{log Logger.DEBUG} ctxt (fn _ => "Returning new results.");
                  Seq.cons (RR.Finished (finished_data steps s ms (Results.get_states results))))
                else (@{log Logger.DEBUG} ctxt (fn _ => "No new results. Continuing with next step.");
                  I))))
            end))
        end))
      (fn _ => (@{log Logger.ERR} ctxt (fn _ => "Error while running step. Stopping run.");
        pure Seq.empty))))
    |> Seq_From_Monad.seq_from_monad ms |> Seq.pull)
  in run 0 end

fun filter_unfinished_statesq sq = Seq.filter (Zippy_Thm_State.is_finished #> not) sq
fun mk_unreturned_statesq mk_statesq z =
  if not (GClusters.has_meta_vars z) andalso GClusters_Results.has_results z
  then pure Seq.empty
  else mk_statesq z >>= arr filter_unfinished_statesq
end
end
