(*  Title:      Zippy/zippy_step_mixin.ML
    Author:     Kevin Kappelmann
*)
signature ZIPPY_STEP_MIXIN =
sig
  include ZIPPY_LOGGER_MIXIN_BASE
  include ZIPPY_STEP_MIXIN_BASE
  include \<^eval>\<open>sfx_ParaT_nargs "MORPH_BASE"\<close>
  sharing type M.t = PAction_Queue.PAction.M.t

  val update_goal_results_up_unchanged : (@{ParaT_args} @{AllT_args} PAction_Queue.PAction.zipper,
    @{AllT_args} PAction_Queue.PAction.action_result * Results.results) morph
  val update_goal_results_up_expanded :
    (@{ParaT_args} @{AllT_args} PAction_Queue.PAction.zipper_expanded,
      @{AllT_args} PAction_Queue.PAction.action_result * Results.results) morph
  val update_goal_results_up_changed :
    (@{ParaT_args} @{AllT_args} PAction_Queue.PAction.zipper_changed,
      @{AllT_args} PAction_Queue.PAction.action_result * Results.results) morph

  val update_unchanged : (@{ParaT_args} @{AllT_args} PAction_Queue.entry, PAction_Queue.Queue.prio) morph ->
    @{AllT_args} PAction_Queue.queue -> (@{ParaT_args} @{AllT_args} PAction_Queue.PAction.zipper,
      (@{AllT_args} PAction_Queue.PAction.action_result * Results.results) *
        @{AllT_args} PAction_Queue.queue) morph
  val update_expanded : (@{ParaT_args} @{AllT_args} PAction_Queue.entry, PAction_Queue.Queue.prio) morph ->
    @{AllT_args} PAction_Queue.queue -> (@{ParaT_args} @{AllT_args} PAction_Queue.PAction.zipper_expanded,
      (@{AllT_args} PAction_Queue.PAction.action_result * Results.results) *
        @{AllT_args} PAction_Queue.queue) morph
  val update_changed : (@{ParaT_args} @{AllT_args} PAction_Queue.entry, PAction_Queue.Queue.prio) morph ->
    @{AllT_args} PAction_Queue.queue -> (@{ParaT_args} @{AllT_args} PAction_Queue.PAction.zipper_changed,
      (@{AllT_args} PAction_Queue.PAction.action_result * Results.results) *
        @{AllT_args} PAction_Queue.queue) morph
  val update_action_result : (@{ParaT_args} @{AllT_args} PAction_Queue.entry, PAction_Queue.Queue.prio) morph ->
    @{AllT_args} PAction_Queue.queue -> (@{ParaT_args} @{AllT_args} PAction_Queue.PAction.action_result,
      (@{AllT_args} PAction_Queue.PAction.action_result * Results.results) *
        @{AllT_args} PAction_Queue.queue) morph

  val step_queue : (@{ParaT_args} @{AllT_args} PAction_Queue.entry, PAction_Queue.Queue.prio) morph ->
    @{AllT_args} PAction_Queue.queue -> (@{ParaT_args}
      @{AllT_args} PAction_Queue.PAction.action_result, (Results.results option *
      (@{AllT_args} PAction_Queue.queue * @{AllT_args} PAction_Queue.PAction.action_result)) option)
      morph
end

functor Zippy_Step_Mixin(
    structure Z : ZIPPY_LISTS_POSITIONS_MIXIN_BASE
    structure Step : ZIPPY_STEP_MIXIN_BASE
    sharing type Step.GClusters.L.container = Z.Z1.zipper
    sharing type Step.GCluster.L.container = Z.Z2.zipper
    sharing type Step.PAction_Queue.PAction.zipper_changed = Z.Z1.zipper
    sharing type Step.PAction_Queue.PAction.zipper = Z.Z4.zipper
    sharing type Step.PAction_Queue.PAction.zipper_expanded = Z.Z5.zipper
    sharing type Step.PAction_Queue.PAction.M.t = Z.M.t
    structure Co : ZIPPY_COROUTINE_MIXIN_BASE
    sharing type Co.M.t = Z.M.t
    structure Ctxt : ZIPPY_CTXT_STATE_MIXIN
    sharing type Ctxt.M.t =Z.M.t
    structure Log : ZIPPY_LOGGER_MIXIN_BASE
    structure Log_LGoals : ZIPPY_LOGGER_MIXIN_BASE
    structure Log_PAction_Queue : ZIPPY_LOGGER_MIXIN_BASE
    structure Show_Container1 : ZIPPY_SHOW_MIXIN_BASE
    sharing type Show_Container1.t = Z.Z1.ZM.container
    structure Show1 : ZIPPY_SHOW_MIXIN_BASE
    sharing type Show1.t = Z.Z1.zipper
    structure Show4 : ZIPPY_SHOW_MIXIN_BASE
    sharing type Show4.t = Z.Z4.zipper
    structure Show_Queue_Entry : ZIPPY_SHOW_MIXIN_BASE
    where type @{AllT_args} t = @{AllT_args} Step.PAction_Queue.entry
    structure Show_Prio : ZIPPY_SHOW_MIXIN_BASE
    where type @{AllT_args} t = Step.PAction_Queue.Queue.prio
  ) : ZIPPY_STEP_MIXIN =
struct

open Step Z Log
structure MU = Zippy_Monad_Util(M); open MU
structure ZL = Zippy_Lists(structure Z = Z; structure Co = Co)
structure ZE = Zippy_Enum_Mixin(open Z; structure Co = Co)
structure ZP = Zippy_Positions_Mixin(structure Z = ZP)
structure GClusters_Results = Zippy_Goal_Results_Mixin(GClusters_Results)
structure LGoals_Results = Zippy_Lists_Goals_Results_Mixin(structure Z = ZL
  structure Goals_Results = Step; structure Ctxt = Ctxt; structure Log_LGoals = Log_LGoals)
structure TMV = Zippy_Goal_Results_Top_Meta_Vars_Mixin(Zippy_Goal_Results_Top_Meta_Vars_Mixin_Base(
  structure Results = GCluster_Results; structure Top_Meta_Vars = Top_Meta_Vars))
structure PAction_Queue = Zippy_PAction_Queue_Mixin(structure Z = ZE
  structure PAction_Queue = PAction_Queue
  structure Ctxt = Ctxt; structure Log = Log_PAction_Queue
  structure Show_Container1 = Show_Container1; structure Show4 = Show4
  structure Show_Queue_Entry = Show_Queue_Entry; structure Show_Prio = Show_Prio)

local open SC Mo A
  structure AResult = PAction_Queue.PAction.AResult
  fun queue_entry_path {zipper,...} = ZP.SZGPos.SZ4.Zipper.getter zipper
  fun in_container z entry = apply2 rev (tl (ZP.SZGPos.SZ1.Zipper.getter z), queue_entry_path entry)
    |-> is_prefix (op =)
in
fun update_goal_results_up_unchanged z = pure (AResult.Unchanged z, Results.empty)
fun update_goal_results_up_expanded z = Down5.morph z
  >>= (fn z1 => if GClusters_Results.has_results z1
    then Ctxt.get_ctxt () >>= (fn ctxt => (@{log Logger.DEBUG} ctxt (fn _ => Pretty.breaks [
          Pretty.str "Updating goal results upwards from",
          Show1.pretty ctxt z1
        ] |> Pretty.block |> Pretty.string_of);
      LGoals_Results.update_goal_results_up ctxt z1))
      >>= arr (apfst AResult.Changed)
    else pure (AResult.Expanded z, Results.empty))
(*NB. no results are returned here; actions that change structure and create new results
must be split into actions changing just structure and just expanding nodes*)
fun update_goal_results_up_changed z = pure (AResult.Changed z, Results.empty)

(*FUTURE: allow actions to manipulate queue and results themselves by putting them in a state
monad; this would allow more expressive actions, e.g. ones that change structure and expand at the
same time or ones that expand multiple nodes*)
fun update_unchanged mk_prio queue = update_goal_results_up_unchanged
  &&& (fn z => PAction_Queue.update_unchanged mk_prio z queue)
fun update_expanded mk_prio queue =
  let fun update_queue z = PAction_Queue.update_expanded mk_prio
    (fn z => fn queue => Down5.morph z >>= Z1.ZM.Unzip.morph >>=
      (fn z => PAction_Queue.insert_descendant_pactions_queue mk_prio z queue))
    z queue
  in update_goal_results_up_expanded &&& update_queue end
fun update_changed mk_prio queue = update_goal_results_up_changed
  &&& (fn z => PAction_Queue.update_changed mk_prio in_container z queue)
fun update_action_result mk_prio queue = AResult.merge
  (update_unchanged mk_prio queue) (update_expanded mk_prio queue) (update_changed mk_prio queue)

local
  val may_take_more_results_updates = {\<^imap>\<open>\<open>{i}\<close> => \<open>update{i} = fn z => z |> arr
    (\<^eval>\<open>if {i} = 2 then "Option.filter TMV.may_take_more_results" else "SOME"\<close>)\<close>
    sep: ", "\<close>}
  \<^imap>\<open>\<open>{i}\<close> => \<open>
  fun move_entry_if_may_take_more_results\<^eval>\<open>succ_mod_nzippers {i}\<close> entry z =
    ZP.move_path_from_root_rev\<^eval>\<open>succ_mod_nzippers {i}\<close>_4 may_take_more_results_updates
      (ZP.SZGPos.SZ\<^eval>\<open>succ_mod_nzippers {i} ^ "."\<close>Zipper.getter z) (queue_entry_path entry) z\<close>
  start: 3\<close>
in
fun step_queue mk_prio queue = Ctxt.with_ctxt (fn ctxt => fn s =>
  let val _ = @{log Logger.TRACE} ctxt (fn _ => "Pulling minimal entry from queue.")
  in case PAction_Queue.Queue.min_elem queue of
    NONE => (@{log Logger.DEBUG} ctxt (fn _ => "No more entries in queue."); pure NONE)
  | SOME ((prio, entry), queue) => (@{log Logger.DEBUG} ctxt (fn _ => Pretty.breaks [
          Pretty.str "Pulled and moving to entry",
          Show_Queue_Entry.pretty ctxt entry,
          Pretty.block [Pretty.str "with priority ", Show_Prio.pretty ctxt prio]
        ] |> Pretty.block |> Pretty.string_of);
      (*invariant: nodes above common ancestor have not changed since they were checked*)
      AResult.merge (move_entry_if_may_take_more_results4 entry)
        (move_entry_if_may_take_more_results5 entry)
        (move_entry_if_may_take_more_results1 entry) s
      >>= Ctxt.with_ctxt (fn ctxt => AC.opt
        (fn _ => (@{log Logger.DEBUG} ctxt (fn _ => "Entry takes no further results.");
          pure (SOME (NONE, (queue, s)))))
        (@{log Logger.TRACE} ctxt (fn _ => "Running entry.");
          PAction_Queue.run_entry entry
          >>> update_action_result mk_prio queue
          >>> arr (fn ((s, results), queue) => SOME (SOME results, (queue, s))))))
  end)
end
end

end
