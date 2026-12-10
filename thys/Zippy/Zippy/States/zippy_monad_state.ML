(*  Title:      Zippy/zippy_monad_state.ML
    Author:     Kevin Kappelmann
*)
signature ZIPPY_MONAD_STATE =
sig
  type state = {ctxt : Proof.context, data : Universal.universal Inttab.table}
  val init : Proof.context -> state

  structure Ctxt : \<^eval>\<open>sfx_T_nargs "SSTRUCTURED_LENS"\<close>
  where type @{AllT_args} container = state
  where type @{AllT_args} data = Proof.context
  structure Data : \<^eval>\<open>sfx_T_nargs "SSTRUCTURED_LENS"\<close>
  where type @{AllT_args} container = state
  where type @{AllT_args} data = Universal.universal Inttab.table
end

structure Zippy_Monad_State : ZIPPY_MONAD_STATE =
struct

type state = {ctxt : Proof.context, data : Universal.universal Inttab.table}

fun init ctxt = {ctxt = ctxt, data = Inttab.empty}

structure L = \<^eval>\<open>sfx_ParaT_nargs "SLens_Kleisli_Identity"\<close>
structure Base = struct open L; type @{AllT_args} container = state end
structure Ctxt = \<^eval>\<open>sfx_T_nargs "SStructured_Lens"\<close>(
  open Base
  type @{AllT_args} data = Proof.context
  val getter = #ctxt
  fun modifier (f, {ctxt, data}) = {ctxt = f ctxt, data = data}
  fun lens _ = L.mk_lens getter modifier)
structure Data = \<^eval>\<open>sfx_T_nargs "SStructured_Lens"\<close>(
  open Base
  type @{AllT_args} data = Universal.universal Inttab.table
  val getter = #data
  fun modifier (f, {ctxt, data}) = {ctxt = ctxt, data = f data}
  fun lens _ = L.mk_lens getter modifier)
end

functor Zippy_Monad_State_Data_Entry_Lens(type T; val init : T) :
  \<^eval>\<open>sfx_T_nargs "SSTRUCTURED_LENS"\<close>
  where type @{AllT_args} container = Zippy_Monad_State.state
  where type @{AllT_args} data = T
  =
\<^eval>\<open>sfx_T_nargs "Comp_Structured_Lens"\<close>(
  structure L1 = Zippy_Monad_State.Data
  structure L2 = Universal_Table_Entry_Lens(type T = T; val init = init))
