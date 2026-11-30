(*  Title:      Zippy/context_parsers.ML
    Author:     Kevin Kappelmann

Customisable context parsers.
*)
@{parse_entries (sig) PARSE_CONTEXT_PARSERS_ARGS [add, del, default]}

signature CONTEXT_PARSERS =
sig
  structure PA : PARSE_CONTEXT_PARSERS_ARGS

  structure Parsers_Data : GENERIC_TABLE_DATA
  where type key = Identifier.id
  where type value = unit context_parser

  val get_parsers_table : Context.generic -> Parsers_Data.table

  structure Default_Data : GENERIC_DATA
  where type T = Parsers_Data.key option

  val pretty_Data : Proof.context -> Pretty.T

  val get_default : Context.generic -> Parsers_Data.key option
  val map_default : (Parsers_Data.key option -> Parsers_Data.key option) ->
    Context.generic -> Context.generic

  val insert : Parsers_Data.key * Parsers_Data.value -> Context.generic -> Context.generic
  val delete : Parsers_Data.key -> Context.generic -> Context.generic

  val binding : Binding.binding
  val add_arg_parser : (Parsers_Data.key * Parsers_Data.value) list context_parser
  val del_arg_parser : Parsers_Data.key list context_parser
  val default_arg_parser : Parsers_Data.key option context_parser
  val add_attribute : (Parsers_Data.key * Parsers_Data.value) list -> attribute
  val del_attribute : Parsers_Data.key list -> attribute
  val default_attribute : Parsers_Data.key option -> attribute
  val parse_attribute : attribute context_parser
  val setup_attribute : string option -> local_theory -> local_theory

  val parsers_separator : string
  (*returns list of parsers that were run*)
  val parse : Parsers_Data.key list context_parser
end

functor Context_Parsers(
    structure FI : FUNCTOR_INSTANCE_BASE
    val parent_logger : Logger.logger_binding
    val parsers_separator : string
  ) : CONTEXT_PARSERS =
struct

val logger = Logger.setup_new_logger parent_logger "Context_Parsers"

structure FI =  Functor_Instance(FI)
structure Id = Identifier
structure PU = Parse_Util
structure PKV = Parse_Key_Value
structure Show = SpecCheck_Show_Base

@{parse_entries (struct) PA [add, del, default]}

\<^functor_instance>\<open>struct_name: Parsers_Data
  functor_name: Generic_Table_Data
  id: \<open>FI.prefix_id "parsers_data"\<close>
  path: \<open>FI.long_name\<close>
  more_args: \<open>
    val parent_logger = logger
    type key = Id.id
    val pretty_key = Id.pretty
    val ord_key = Id.ord
    type value = unit context_parser
    val morph_value = K I
    val pretty_value = K (K (Pretty.str "<context parser>"))\<close>\<close>

val get_parsers_table = Parsers_Data.get_table

structure Default_Data = Generic_Data(
  type T = Parsers_Data.key option
  val empty = NONE
  val merge = fst)

fun pretty_Data ctxt = Show.record [
    ("default parser", Show.option Id.pretty (Default_Data.get (Context.Proof ctxt))),
    ("parsers: ", Parsers_Data.pretty_Data ctxt)
  ]

val get_default = Default_Data.get
fun map_default f context =
  let fun f' default = f default
    |> Option.mapPartial (fn key =>
      if Parsers_Data.Table.defined (get_parsers_table context) key
      then SOME key
      else (@{log Logger.WARN} (Context.proof_of context) (fn _ => Pretty.block [
            Pretty.str "Parser ", Id.pretty key, Pretty.str " not found. Keeping old default."
          ] |> Pretty.string_of);
        default))
  in Default_Data.map f' context end
val delete_default = map_default (K NONE)

val insert = Parsers_Data.insert

fun delete key context = context
  |> Parsers_Data.delete key
  |> (case Default_Data.get context of
      SOME key' => Id.eq (key', key) ? delete_default
    | NONE => I)

val binding = Binding.make (FI.id, FI.pos)

val add_arg_parser = Parsers_Data.add_arg_parser
val del_arg_parser = Parsers_Data.del_arg_parser
val default_arg_parser =
  PU.option' (PU.ML_value Parsers_Data.key_tag (K "default key must not be empty"))

fun add_attribute key_values = Thm.declaration_attribute (K (fold insert key_values))
fun del_attribute keys = Thm.declaration_attribute (K (fold delete keys))
fun default_attribute default = Thm.declaration_attribute (K (map_default (K default)))

val parse_entries =
  let
    val parse_value = PA.parse_entry add_arg_parser del_arg_parser default_arg_parser
    val parse_entry = PKV.parse_entry_cut' (Scan.lift PA.parse_key) (Scan.lift (Parse.$$$ ":"))
      parse_value
    val default_entries = PA.empty_entries ()
  in PA.parse_entries_required' Parse.and_list1' true [] parse_entry default_entries end

fun attribute entries = ML_Attribute_Util.then_attributes (map_filter I [
    Option.map del_attribute (PA.get_del_safe entries),
    Option.map add_attribute (PA.get_add_safe entries),
    Option.map default_attribute (PA.get_default_safe entries)
  ])

val parse_attribute = parse_entries >> attribute
  || add_arg_parser >> add_attribute

val setup_attribute = Attrib.local_setup binding (Parse.!!!! parse_attribute) o
  the_default ("configure context parsers data " ^ enclose "(" ")" FI.long_name)

fun parse_key keys table = PKV.parse_key keys
  (Id.make NONE #> Option.filter (Parsers_Data.Table.defined table))

fun fail_undefined_key key = Scan.fail_with
  (fn _ => fn _ => "no parser registered for " ^ Id.quoted_string key)

fun parse_value table key = Parsers_Data.Table.lookup table key
  |> \<^if_none>\<open>fail_undefined_key key\<close>

fun parse_entry keys table = PKV.parse_entry' (Scan.lift (parse_key keys table))
  (K (Scan.succeed "")) (parse_value table)

val parsers_separator = parsers_separator

fun parse (args as (context, _)) = args |>
  let val table = get_parsers_table context
  in
    (case Default_Data.get context of
      NONE => Scan.succeed NONE
    | SOME key => PU.option' (parse_value table key >> pair key))
    -- (Scan.lift (PU.option (Parse.$$$ parsers_separator))
    :|-- (fn opt_sep =>
      let
        val string_from_key = Id.quoted_string
        val keys = Parsers_Data.Table.keys table |> map string_from_key
        val parse_list = case opt_sep of NONE => Parse.enum' | SOME _ => Parse.enum1'
      in
        PKV.parse_entries_required' Id.eq string_from_key false []
          (parse_list parsers_separator
            (parse_entry keys table |> Parse.!!!! |> Scan.unless (Scan.lift Parse.eof)))
      end))
    >> (fn (NONE, xs) => xs | (SOME x, xs) => x :: xs)
    >> map fst
  end

end