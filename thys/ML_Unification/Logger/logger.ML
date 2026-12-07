(*  Title:      Logger/logger.ML
    Author:     Kevin Kappelmann, Paul Bachmann

Hierarchical logger, indexed on bindings.
The log levels are based on Apache's Log4J 2
https://logging.apache.org/log4j/2.x/manual/customloglevels.html
*)
signature LOGGER =
sig
  type log_level = int
  val OFF   : log_level
  val FATAL : log_level
  (*error log level*)
  val ERR   : log_level
  val WARN  : log_level
  val INFO  : log_level
  val DEBUG : log_level
  val TRACE : log_level
  val ALL   : log_level

  type logger_name = bstring
  type logger_binding

  val root : logger_binding
  (*takes parent logger and creates a child logger with the given name*)
  val create_child_logger : logger_binding -> logger_name -> logger_binding
  val pretty_binding : logger_binding -> Pretty.T

  type logger_output = log_level -> string -> unit
  val default_output : logger_output

  type msg_filter = string -> bool

  type logger_config = {
    log_level : log_level,
    msg_filter : msg_filter,
    output : logger_output,
    show_logger : bool
  }
  val config : logger_output -> log_level -> msg_filter -> bool -> logger_config
  val default_config : logger_config
  val set_config_output : logger_output -> logger_config -> logger_config
  val set_config_log_level : log_level -> logger_config -> logger_config
  (*set message filter on text to be logged: only log messages with positive results*)
  val set_config_msg_filter : msg_filter -> logger_config -> logger_config
  (*set whether to print the logger's name when logging*)
  val set_config_show_logger : bool -> logger_config -> logger_config

  val lookup_logger : logger_binding -> Context.generic -> logger_config option

  val insert_logger : (logger_binding * logger_config) ->
    Context.generic -> Context.generic
  val insert_logger_safe : (logger_binding * logger_config) ->
    Context.generic -> Context.generic

  val delete_logger : logger_binding -> Context.generic -> Context.generic
  val cut_loggers : logger_binding -> Context.generic -> Context.generic

  val set_logger : logger_binding -> (logger_config -> logger_config) ->
    Context.generic -> Context.generic
  val set_loggers : logger_binding -> (logger_config -> logger_config) ->
    Context.generic -> Context.generic
  val set_output : logger_binding -> logger_output -> Context.generic -> Context.generic
  val set_outputs : logger_binding -> logger_output -> Context.generic -> Context.generic
  val set_log_level : logger_binding -> log_level -> Context.generic -> Context.generic
  val set_log_levels : logger_binding -> log_level -> Context.generic -> Context.generic
  val set_msg_filter : logger_binding -> msg_filter -> Context.generic -> Context.generic
  val set_msg_filters : logger_binding -> msg_filter -> Context.generic -> Context.generic
  val set_show_logger : logger_binding -> bool -> Context.generic -> Context.generic
  val set_show_loggers : logger_binding -> bool -> Context.generic -> Context.generic

  (*creates and inserts child logger with default configuration into context*)
  val new_logger : logger_binding -> logger_name -> Context.generic ->
    (logger_binding * Context.generic)
  (*registers new logger to background context*)
  val setup_new_logger : logger_binding -> logger_name -> logger_binding

  (*prints message created by passed function to the logger's output if the
    logger's log_level is greater or equal than the passed level and the message
    filter answers positively;
    uses lazy computation of the message to avoid computations in case the log
    level blocks the logging.*)
  val log : logger_binding -> log_level -> Proof.context -> (unit -> string) -> unit

  (* logging functions for different log levels *)
  val fatal : logger_binding -> Proof.context -> (unit -> string) -> unit
  val err : logger_binding -> Proof.context -> (unit -> string) -> unit
  val warn : logger_binding -> Proof.context -> (unit -> string) -> unit
  val info : logger_binding -> Proof.context -> (unit -> string) -> unit
  val debug : logger_binding -> Proof.context -> (unit -> string) -> unit
  val trace : logger_binding -> Proof.context -> (unit -> string) -> unit

end

structure Logger : LOGGER =
struct

type log_level = int
(*values for different log levels*)
val OFF = 0
val FATAL = 100
val ERR = 200
val WARN = 300
val INFO = 400
val DEBUG = 500
val TRACE = 600
val ALL = 1000

fun should_log level log_level = level <= log_level andalso level > OFF

type logger_name = bstring
datatype logger_binding = Logger_Binding of serial * binding

fun logger_binding binding = Logger_Binding (serial (), binding)
fun serial_of (Logger_Binding (serial, _)) = serial
fun binding_of (Logger_Binding (_, binding)) = binding

val root_name = "Root"
val root = Binding.name root_name |> logger_binding
fun create_child_logger parent child_name =
  let val child = Binding.qualify_name true (binding_of parent) child_name
  in
    if Symbol_Pos.is_identifier (Binding.name_of child)
    then logger_binding child
    else error ("Bad identifier for child logger " ^ ML_Syntax.print_string child_name)
  end
val pretty_binding = Binding.pretty o binding_of

type logger_output = log_level -> string -> unit

fun default_output log_level =
  if log_level <= WARN then warning
  else if log_level < DEBUG then writeln
  else tracing

type msg_filter = string -> bool

type logger_config = {
    log_level : log_level,
    msg_filter : msg_filter,
    output : logger_output,
    show_logger : bool
  }
fun config output log_level msg_filter show_logger =
  {log_level = log_level, output = output, msg_filter = msg_filter, show_logger = show_logger}
val default_config = config default_output INFO (K true) true
fun set_config_log_level log_level {output, show_logger, msg_filter,...} =
  {log_level = log_level, output = output, msg_filter = msg_filter, show_logger = show_logger}
fun set_config_output output {log_level, show_logger, msg_filter,...} =
  {log_level = log_level, output = output, msg_filter = msg_filter, show_logger = show_logger}
fun set_config_msg_filter msg_filter {output, log_level, show_logger,...} =
  {log_level = log_level, output = output, msg_filter = msg_filter, show_logger = show_logger}
fun set_config_show_logger show_logger {output, log_level, msg_filter,...} =
  {log_level = log_level, output = output, msg_filter = msg_filter, show_logger = show_logger}

fun log_config binding {log_level, output, msg_filter, show_logger} level message_f =
  if not (should_log level log_level) then ()
  else
    let val msg = message_f ()
      |> show_logger ? (fn msg => Pretty.fbreaks [
          Pretty.block [Pretty.str "Logger: ", pretty_binding binding],
          Pretty.str msg
        ] |> Pretty.block |> Pretty.string_of)
    in if msg_filter (Protocol_Message.clean_output msg) then output level msg else () end

structure BT = Binding_Tree

val init_tree = (BT.insert (binding_of root, serial_of root) BT.empty,
  Inttab.make [(serial_of root, default_config)])

(*bindings of the loggers with their serials and configurations indexed by serials*)
structure Logger_Data = Generic_Data(
  type T = serial BT.binding_tree * logger_config Inttab.table
  val empty = init_tree
  fun merge ((bindings1, configs1), (bindings2, configs2)) =
    (BT.merge (bindings1, bindings2), Inttab.merge (K true) (configs1, configs2))
)

fun lookup_logger binding = Logger_Data.get #> snd #> (fn configs =>
  Inttab.lookup configs (serial_of binding))

local fun insert_logger_raw (binding, config) (bindings, configs) =
  (BT.insert (binding_of binding, serial_of binding) bindings,
  Inttab.update_new (serial_of binding, config) configs)
in
fun insert_logger bcp context = Logger_Data.map (insert_logger_raw bcp) context
  handle (exn as BT.INSERT) => (warning (Pretty.block [
      Pretty.str "Logger ",
      pretty_binding (fst bcp),
      Pretty.str " already added."
    ] |> Pretty.string_of);
    Exn.reraise exn)
fun insert_logger_safe bcp = Logger_Data.map (fn data => insert_logger_raw bcp data
  handle BT.INSERT => data)
end

fun delete_logger binding = Logger_Data.map (fn data as (bindings, configs) =>
  case BT.lookup bindings (binding_of binding) of
    SOME serial => (BT.delete_safe (binding_of binding) bindings, Inttab.delete_safe serial configs)
  | NONE => data)
fun cut_loggers binding = Logger_Data.map (fn data as (bindings, configs) =>
  (BT.cut (binding_of binding) bindings,
    BT.fold_below (binding_of binding) Inttab.delete_safe bindings configs)
  handle BT.DELETE => data)

fun set_logger binding f = Logger_Data.map (apsnd (Inttab.map_entry (serial_of binding) f))
fun set_loggers binding f = Logger_Data.map (fn (bindings, configs) =>
  (bindings, BT.fold_below (binding_of binding) (fn serial => Inttab.map_entry serial f) bindings
    configs))

fun set_output binding = set_logger binding o set_config_output
fun set_outputs binding = set_loggers binding o set_config_output
fun set_log_level binding = set_logger binding o set_config_log_level
fun set_log_levels binding = set_loggers binding o set_config_log_level
fun set_msg_filter binding = set_logger binding o set_config_msg_filter
fun set_msg_filters binding = set_loggers binding o set_config_msg_filter
fun set_show_logger binding = set_logger binding o set_config_show_logger
fun set_show_loggers binding = set_loggers binding o set_config_show_logger

fun new_logger parent child_name context =
  let val child = create_child_logger parent child_name
  in (child, insert_logger (child, default_config) context) end
fun setup_new_logger parent child_name =
  Theory.setup_result (Context.Theory #> new_logger parent child_name #> apsnd Context.the_theory)

fun log binding log_level ctxt message_f =
  case lookup_logger binding (Context.Proof ctxt) of
    SOME config => log_config binding config log_level message_f
  | NONE =>
      let fun warn_msg _ = Pretty.fbreaks [
          Pretty.block [Pretty.str "Logger ", pretty_binding binding, Pretty.str " not found."],
          Pretty.block (map Pretty.str ["Passed message: ", message_f ()])
        ] |> Pretty.block |> Pretty.string_of
      in
        if serial_of binding = serial_of root
        then default_output WARN (warn_msg ())
        else log root WARN ctxt warn_msg
      end

fun fatal binding = log binding FATAL
fun err binding = log binding ERR
fun warn binding = log binding WARN
fun info binding = log binding INFO
fun debug binding = log binding DEBUG
fun trace binding = log binding TRACE

end

(*structures that use a logger should implement this signature*)
signature HAS_LOGGER =
sig
  val logger : Logger.logger_binding
end
