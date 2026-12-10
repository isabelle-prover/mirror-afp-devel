(*  Title:      Zippy/zippy_state_lens_mixin.ML
    Author:     Kevin Kappelmann
*)
signature ZIPPY_STATE_LENS_MIXIN =
sig
  include ZIPPY_STATE_LENS_MIXIN_BASE

  val access : (@{AllT_args} L.data -> (@{ParaT_args} 'a, 'b) morph) -> (@{ParaT_args} 'a, 'b) morph
  val get : unit -> (@{ParaT_args} @{AllT_args} L.data) M.t
  val put : @{AllT_args} L.data -> (@{ParaT_args} unit) M.t
  val map : (@{AllT_args} L.data -> @{AllT_args} L.data) -> (@{ParaT_args} unit) M.t
end

functor Zippy_State_Lens_Mixin(S : ZIPPY_STATE_LENS_MIXIN_BASE) : ZIPPY_STATE_LENS_MIXIN =
struct
open S

local structure AS = \<^eval>\<open>sfx_ParaT_nargs "Kleisli_Arrow_State"\<close>(MS)
in fun access f = AS.access (fn (x, s) => f (L.getter s) x) end
fun get _ = MS.map L.getter (MS.get ())
fun map f = MS.bind (MS.get ()) (fn s => MS.put (L.modifier (f, s)))
fun put x = map (K x)
end
