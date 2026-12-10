(*  Title:      Zippy/zippy_ctxt_state_lens_mixin_base.ML
    Author:     Kevin Kappelmann
*)
signature ZIPPY_CTXT_STATE_LENS_MIXIN_BASE =
  ZIPPY_STATE_LENS_MIXIN_BASE where type @{AllT_args} L.data = Proof.context

functor Zippy_Ctxt_State_Lens_Mixin_Base(
    structure MS : \<^eval>\<open>sfx_ParaT_nargs "MONAD_STATE_BASE"\<close>
    structure L : \<^eval>\<open>sfx_T_nargs "SSTRUCTURED_LENS"\<close>
    where type @{AllT_args} container = MS.s
    where type @{AllT_args} data = Proof.context
  ) : ZIPPY_CTXT_STATE_LENS_MIXIN_BASE
  = Zippy_State_Lens_Mixin_Base(structure MS = MS; structure L = L)
