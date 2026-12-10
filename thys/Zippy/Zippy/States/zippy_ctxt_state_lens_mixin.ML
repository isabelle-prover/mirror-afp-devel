(*  Title:      Zippy/zippy_ctxt_state_lens_mixin.ML
    Author:     Kevin Kappelmann
*)
signature ZIPPY_CTXT_STATE_LENS_MIXIN =
sig
  include ZIPPY_STATE_LENS_MIXIN
  where type @{AllT_args} L.data = Proof.context

  val access_context : (Context.generic -> (@{ParaT_args} 'a, 'b) morph) ->
    (@{ParaT_args} 'a, 'b) morph
  val get_context : unit -> (@{ParaT_args} Context.generic) M.t
  val put_context : Context.generic -> (@{ParaT_args} unit) M.t
  val map_context : (Context.generic -> Context.generic) -> (@{ParaT_args} unit) M.t
end

functor Zippy_Ctxt_State_Lens_Mixin(
    Ctxt : ZIPPY_CTXT_STATE_LENS_MIXIN_BASE
  ) : ZIPPY_CTXT_STATE_LENS_MIXIN =
struct
structure S = Zippy_State_Lens_Mixin(Ctxt); open S

fun access_context f = access (Context.Proof #> f)
fun get_context _ = get () |> M.map Context.Proof
fun put_context context = put (Context.proof_of context)
fun map_context f = map (Context.Proof #> f #> Context.proof_of)
end
