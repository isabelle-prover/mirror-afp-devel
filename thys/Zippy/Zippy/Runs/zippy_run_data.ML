(*  Title:      Zippy/zippy_run_data.ML
    Author:     Kevin Kappelmann
*)
@{parse_entries (sig) PARSE_ZIPPY_RUN_DATA_ARGS [init, exec, post]}

signature ZIPPY_RUN_DATA_ARGS =
sig
  structure PA : PARSE_ZIPPY_RUN_DATA_ARGS
end

structure Zippy_Run_Data_Args : ZIPPY_RUN_DATA_ARGS =
struct
@{parse_entries (struct) PA [init, exec, post]}
end

signature ZIPPY_RUN_DATA =
sig
  include \<^eval>\<open>sfx_ParaT_nargs "MORPH_BASE"\<close>
  type container1
  type exec_config
  type data = ((@{ParaT_args} Zippy_Thm_State.state, container1) morph,
    exec_config -> (@{ParaT_args} container1, Zippy_Thm_State.state Seq.seq) morph,
    Zippy_Thm_State.state -> (@{ParaT_args} Zippy_Thm_State.state Seq.seq) emorph)
    Zippy_Run_Data_Args.PA.entries

  structure Data : GENERIC_DATA
  where type T = data

  val get_data : Context.generic -> Data.T
  val map_data : (Data.T -> Data.T) -> Context.generic -> Context.generic
  val get_init : Context.generic ->
    (@{ParaT_args} Zippy_Thm_State.state, container1) morph
  val map_init : ((@{ParaT_args} Zippy_Thm_State.state, container1) morph ->
      (@{ParaT_args} Zippy_Thm_State.state, container1) morph) ->
    Context.generic -> Context.generic
  val get_exec : Context.generic -> exec_config -> (@{ParaT_args} container1,
      Zippy_Thm_State.state Seq.seq) morph
  val map_exec : ((exec_config -> (@{ParaT_args} container1,
      Zippy_Thm_State.state Seq.seq) morph) -> exec_config ->
      (@{ParaT_args} container1, Zippy_Thm_State.state Seq.seq) morph) ->
    Context.generic -> Context.generic
  val get_post : Context.generic -> Zippy_Thm_State.state ->
    (@{ParaT_args} Zippy_Thm_State.state Seq.seq) emorph
  val map_post : ((Zippy_Thm_State.state -> (@{ParaT_args} Zippy_Thm_State.state Seq.seq) emorph) ->
      Zippy_Thm_State.state -> (@{ParaT_args} Zippy_Thm_State.state Seq.seq) emorph) ->
    Context.generic -> Context.generic

  val exec : exec_config -> (@{ParaT_args} Zippy_Thm_State.state, Zippy_Thm_State.state Seq.seq) morph
  type state
  val tac : exec_config -> state -> tactic

  val binding : Binding.binding
  val init_tag : (@{ParaT_args} Zippy_Thm_State.state, container1) morph ML_Code_Util.value_tag
  val exec_tag : (exec_config -> (@{ParaT_args} container1, Zippy_Thm_State.state Seq.seq) morph)
    ML_Code_Util.value_tag
  val post_tag : (Zippy_Thm_State.state -> (@{ParaT_args} Zippy_Thm_State.state Seq.seq) emorph)
    ML_Code_Util.value_tag
  val parse_arg_entries : data context_parser
  val attribute : data -> attribute
  val parse_attribute : attribute context_parser
  val setup_attribute : string option -> local_theory -> local_theory
  val parse_context_update : unit context_parser
end

functor Zippy_Run_Data(
    structure FI : FUNCTOR_INSTANCE_BASE
    structure Z : ZIPPY_BASE_BASE
    structure Ctxt : ZIPPY_CTXT_STATE_MIXIN
    sharing type Ctxt.M.t = Z.M.t
    structure Seq_From_Monad : ZIPPY_SEQ_FROM_MONAD_MIXIN_BASE
    sharing type Seq_From_Monad.M.t = Z.M.t
    type exec_config
    val init_args : (
      (@{ParaT_args} Zippy_Thm_State.state, @{AllT_args} Z.Z1.ZM.container) Z.morph,
      exec_config -> (@{ParaT_args} @{AllT_args} Z.Z1.ZM.container,
        Zippy_Thm_State.state Seq.seq) Z.morph,
      Zippy_Thm_State.state -> (@{ParaT_args} Zippy_Thm_State.state Seq.seq) Z.emorph)
      Zippy_Run_Data_Args.PA.entries
  ) : ZIPPY_RUN_DATA =
struct
open Z

structure FI = Functor_Instance(FI)
structure ZRDA = Zippy_Run_Data_Args
structure PA = ZRDA.PA
structure MCU = ML_Code_Util
structure PU = Parse_Util

type container1 = @{AllT_args} Z.Z1.ZM.container
type exec_config = exec_config
type data = ((@{ParaT_args} Zippy_Thm_State.state, container1) morph,
  exec_config -> (@{ParaT_args} container1, Zippy_Thm_State.state Seq.seq) morph,
  Zippy_Thm_State.state -> (@{ParaT_args} Zippy_Thm_State.state Seq.seq) emorph)
  Zippy_Run_Data_Args.PA.entries

structure Data = Generic_Data(
  type T = data
  val empty = init_args
  val merge = fst)

val get_data = Data.get
val map_data = Data.map

val get_init = PA.get_init o get_data
val map_init = map_data o PA.map_init

val get_exec = PA.get_exec o get_data
val map_exec = map_data o PA.map_exec

val get_post = PA.get_post o get_data
val map_post = map_data o PA.map_post

local structure M = \<^eval>\<open>sfx_ParaT_nargs "Monad"\<close>(M); open M
in
fun exec exec_config st = Ctxt.with_context get_init st
  >>= Ctxt.with_context (fn context => get_exec context exec_config)
  >>= Ctxt.with_context (fn context => get_post context st)
end
type state = @{AllT_args} Seq_From_Monad.state
fun tac exec_config s = exec exec_config #> Seq_From_Monad.seq_from_monad s

val binding = Binding.make (FI.id, FI.pos)

val init_tag = MCU.value_tag (FI.struct_op "init_tag")
val exec_tag = MCU.value_tag (FI.struct_op "exec_tag")
val post_tag = MCU.value_tag (FI.struct_op "post_tag")

val parse_arg_entries =
  let
    val parse_value = PA.parse_entry
      (PU.ML_value init_tag (K "initialisation function must not be empty"))
      (PU.ML_value exec_tag (K "execution function must not be empty"))
      (PU.ML_value post_tag (K "postprocessing function must not be empty"))
    val parse_entry = Parse_Key_Value.parse_entry_cut' (Scan.lift PA.parse_key)
      (Scan.lift (Parse.$$$ ":")) parse_value
  in PA.parse_entries_required' Scan.repeat1 true [] parse_entry (PA.empty_entries ()) end

fun attribute entries = Thm.declaration_attribute (K (map_data (PA.merge_entries entries)))

val parse_attribute = parse_arg_entries >> attribute

val setup_attribute = Attrib.local_setup binding (Parse.!!!! parse_attribute) o
  the_default ("configure run data " ^ enclose "(" ")" FI.long_name)

val parse_context_update = parse_attribute
  :|-- (fn attr => Scan.depend (fn context =>
    Scan.succeed (ML_Attribute_Util.attribute_map_context attr context, ())))
end
