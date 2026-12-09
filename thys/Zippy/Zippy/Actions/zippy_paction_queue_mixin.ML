(*  Title:      Zippy/zippy_paction_queue_mixin.ML
    Author:     Kevin Kappelmann
*)
signature ZIPPY_PACTION_QUEUE_MIXIN =
sig
  include ZIPPY_LOGGER_MIXIN_BASE
  include ZIPPY_PACTION_QUEUE_MIXIN_BASE
  include \<^eval>\<open>sfx_ParaT_nargs "MORPH_BASE"\<close>
  sharing type M.t = PAction.M.t

  val mk_entry : (@{ParaT_args} @{AllT_args} PAction.zipper, @{AllT_args} entry) morph
  val run_entry : @{AllT_args} entry -> (@{ParaT_args} @{AllT_args} PAction.zipper,
    @{AllT_args} PAction.action_result) morph

  val insert : Queue.prio * @{AllT_args} entry -> (@{ParaT_args} @{AllT_args} queue) emorph
  val mk_entry_insert : (@{ParaT_args} @{AllT_args} entry, Queue.prio) morph ->
    @{AllT_args} PAction.zipper -> (@{ParaT_args} @{AllT_args} queue) emorph

  type @{AllT_args} container1
  val insert_descendant_pactions_queue : (@{ParaT_args} @{AllT_args} entry, Queue.prio) morph ->
    @{AllT_args} container1 -> (@{ParaT_args} @{AllT_args} queue) emorph
  val init_pactions_queue : (@{ParaT_args} @{AllT_args} entry, Queue.prio) morph ->
    (@{ParaT_args} @{AllT_args} container1, @{AllT_args} queue) morph

  val update_unchanged : (@{ParaT_args} @{AllT_args} entry, Queue.prio) morph ->
    @{AllT_args} PAction.zipper -> (@{ParaT_args} @{AllT_args} queue) emorph
  val update_expanded : (@{ParaT_args} @{AllT_args} entry, Queue.prio) morph ->
    (@{AllT_args} PAction.zipper_expanded -> (@{ParaT_args} @{AllT_args} queue) emorph) ->
    @{AllT_args} PAction.zipper_expanded -> (@{ParaT_args} @{AllT_args} queue) emorph
  val update_changed : (@{ParaT_args} @{AllT_args} entry, Queue.prio) morph ->
    (@{AllT_args} PAction.zipper_changed -> @{AllT_args} entry -> bool) ->
    @{AllT_args} PAction.zipper_changed -> (@{ParaT_args} @{AllT_args} queue) emorph
end

functor Zippy_PAction_Queue_Mixin(
    structure Z : ZIPPY_ENUM_MIXIN
    structure PAction_Queue : ZIPPY_PACTION_QUEUE_MIXIN_BASE
    sharing type PAction_Queue.PAction.zipper_changed = Z.Z1.zipper
    sharing type PAction_Queue.PAction.zipper = Z.Z4.zipper
    sharing type PAction_Queue.PAction.zipper_expanded = Z.Z5.zipper
    sharing type PAction_Queue.PAction.M.t = Z.M.t
    structure Ctxt : ZIPPY_CTXT_STATE_MIXIN
    sharing type Ctxt.M.t =Z.M.t
    structure Log : ZIPPY_LOGGER_MIXIN_BASE
    structure Show_Container1 : ZIPPY_SHOW_MIXIN_BASE
    sharing type Show_Container1.t = Z.Z1.ZM.container
    structure Show4 : ZIPPY_SHOW_MIXIN_BASE
    sharing type Show4.t = Z.Z4.zipper
    structure Show_Queue_Entry : ZIPPY_SHOW_MIXIN_BASE
    where type @{AllT_args} t = @{AllT_args} PAction_Queue.entry
    structure Show_Prio : ZIPPY_SHOW_MIXIN_BASE
    where type @{AllT_args} t = PAction_Queue.Queue.prio
  ) : ZIPPY_PACTION_QUEUE_MIXIN =
struct

open Z PAction_Queue Log
structure MU = Zippy_Monad_Util(PAction.M); open MU

local open SC Mo A PAction.Exn
in
fun mk_entry zipper = Ctxt.get_ctxt () >>= (fn ctxt =>
  (@{log Logger.DEBUG} ctxt (fn _ => Pretty.breaks [
      Pretty.str "Creating entry for",
      Show4.pretty ctxt zipper
    ] |> Pretty.block |> Pretty.string_of);
  PAction.get_run_paction zipper))
  >>= arr (fn (prio, action) => {prio = prio, action = action, zipper = zipper})
fun run_entry entry = PAction.run_action (#prio entry, #action entry)

fun insert (prio, entry) = Ctxt.with_ctxt (fn ctxt => arr (fn queue =>
  (@{log Logger.TRACE} ctxt (fn _ => Pretty.breaks [
      Pretty.str "Inserting entry",
      Show_Queue_Entry.pretty ctxt entry,
      Pretty.block [Pretty.str "with priority ", Show_Prio.pretty ctxt prio],
      Pretty.str "to queue."
    ] |> Pretty.block |> Pretty.string_of);
  Queue.insert (prio, entry) queue)))

fun mk_entry_insert mk_prio z queue =
  mk_entry z >>= (fn entry => mk_prio entry >>= (fn prio => insert (prio, entry) queue))

type @{AllT_args} container1 = @{AllT_args} Z1.ZM.container
(*FIXME: could be made more efficient: only add pactions of goals that may take more results*)
fun insert_descendant_pactions_queue mk_prio c queue = Ctxt.get_ctxt () >>= (fn ctxt =>
  (@{log Logger.DEBUG} ctxt (fn _ => Pretty.breaks [
      Pretty.str "Inserting descendant pactions of",
      Show_Container1.pretty ctxt c,
      Pretty.str "to queue."
    ] |> Pretty.block |> Pretty.string_of);
  AE.catch' (Z1.ZM.Zip.morph
      >>> (fn z => ADF_Post4.fold_zipper3 (AE.try o mk_entry_insert mk_prio) z queue))
    (A.K queue) c))
fun init_pactions_queue mk_prio c = insert_descendant_pactions_queue mk_prio c Queue.empty

local fun mk_entry_insert_safe mk_prio z = AE.try (mk_entry_insert mk_prio z)
in
fun update_unchanged mk_prio z = Ctxt.with_ctxt (fn ctxt => fn queue =>
  (@{log Logger.DEBUG} ctxt (fn _ => Pretty.breaks [
      Pretty.str "Inserting paction of unchanged action's zipper",
      Show4.pretty ctxt z,
      Pretty.str "to queue."
    ] |> Pretty.block |> Pretty.string_of);
  mk_entry_insert_safe mk_prio z queue))
fun update_expanded mk_prio insert_descendant_pactions_queue z = insert_descendant_pactions_queue z
  >>> (fn queue => Z.Up5.morph z >>= (fn z => mk_entry_insert_safe mk_prio z queue))
end
(*paths of entries in the container of z might have changed*)
fun update_changed mk_prio in_container z queue = Z1.ZM.Unzip.morph z >>= (fn c =>
  insert_descendant_pactions_queue mk_prio c (Queue.filter (in_container z #> not) queue))
end

end
