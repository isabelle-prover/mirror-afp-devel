(*  Title:      Zippy/zippy_state_lens_mixin_base.ML
    Author:     Kevin Kappelmann
*)
signature ZIPPY_STATE_LENS_MIXIN_BASE =
sig
  include \<^eval>\<open>sfx_ParaT_nargs "MORPH_BASE"\<close>
  structure MS : \<^eval>\<open>sfx_ParaT_nargs "MONAD_STATE_BASE"\<close>
  sharing type MS.t = M.t
  structure L : \<^eval>\<open>sfx_T_nargs "SSTRUCTURED_LENS"\<close>
  where type @{AllT_args} container = MS.s
end

functor Zippy_State_Lens_Mixin_Base(
    structure MS : \<^eval>\<open>sfx_ParaT_nargs "MONAD_STATE_BASE"\<close>
    structure L : \<^eval>\<open>sfx_T_nargs "SSTRUCTURED_LENS"\<close>
    where type @{AllT_args} container = MS.s
  ) : ZIPPY_STATE_LENS_MIXIN_BASE
  =
struct
structure MS = MS
structure L = L
structure MB = \<^eval>\<open>sfx_ParaT_nargs "Morph_Base"\<close>(MS)
open MB
end
