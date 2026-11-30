(*  Title:      ML_Typeclasses/eval_antiquotation.ML
    Author:     Kevin Kappelmann

Antiquotation for evaluation with string result.
*)
@{parse_entries (sig) PARSE_EVAL_ANTIQUOTATION_ARGS [parser]}

signature EVAL_ANTIQUOTATION_ARGS =
sig
  structure PA : PARSE_EVAL_ANTIQUOTATION_ARGS

  type args = (string context_parser) PA.entries
  val eval : args -> string context_parser
  val parser_tag : string context_parser ML_Code_Util.value_tag
  val arg_parsers : (string context_parser context_parser) PA.entries
end

structure Eval_Antiquotation_Args : EVAL_ANTIQUOTATION_ARGS =
struct

@{parse_entries (struct) PA [parser]}

type args = (string context_parser) PA.entries

fun eval entries = PA.get_parser entries

val parser_tag = ML_Code_Util.value_tag \<^unchecked_name>\<open>Eval_Antiquotation_Args.parser_tag\<close>

val arg_parsers = {
  parser = SOME (Parse_Util.ML_value parser_tag (K "parser must not be empty"))
}

end

signature EVAL_ANTIQUOTATION =
sig
  structure FI : FUNCTOR_INSTANCE

  structure Data : GENERIC_DATA
  where type T = Eval_Antiquotation_Args.args

  val get_args : Context.generic -> Eval_Antiquotation_Args.args
  val map_args : (Eval_Antiquotation_Args.args -> Eval_Antiquotation_Args.args) ->
    Context.generic -> Context.generic

  val get_parser : Context.generic -> string context_parser
  val map_parser : (string context_parser -> string context_parser) ->
    Context.generic -> Context.generic

  val eval : Context.generic -> string context_parser

  val binding : binding

  val parse_arg_entries : Eval_Antiquotation_Args.args context_parser
  val attribute : Eval_Antiquotation_Args.args -> attribute
  val parse_attribute : attribute context_parser
  val setup_attribute : string option -> local_theory -> local_theory

  val setup_antiquotation : theory -> theory
end

functor Eval_Antiquotation_Functor(
    structure FI : FUNCTOR_INSTANCE_BASE
    val init_args : Eval_Antiquotation_Args.args
  ) : EVAL_ANTIQUOTATION =
struct

structure EAA = Eval_Antiquotation_Args
structure PA = EAA.PA
structure FI = Functor_Instance(FI)

structure Data = Generic_Data(
  type T = EAA.args
  val empty = init_args
  val merge = fst
)

val get_args = Data.get
val map_args = Data.map

val get_parser = PA.get_parser o get_args
val map_parser = map_args o PA.map_parser

fun eval context = get_args context |> EAA.eval

val binding = Binding.make (FI.id, FI.pos)

val parse_arg_entries =
  let
    val parsers = EAA.arg_parsers
    val parse_value = PA.parse_entry (PA.get_parser parsers)
    val parse_entry = Parse_Key_Value.parse_entry_cut' (Scan.lift PA.parse_key)
      (Scan.lift (Parse.$$$ ":")) parse_value
    val required_keys = []
    val default_entries = PA.empty_entries ()
  in PA.parse_entries_required' Scan.repeat1 true required_keys parse_entry default_entries end

fun attribute entries = Thm.declaration_attribute (K (map_args (PA.merge_entries entries)))

val parse_attribute = parse_arg_entries >> attribute

val setup_attribute = Attrib.local_setup binding (Parse.!!!! parse_attribute) o
  the_default ("configure eval antiquotation data " ^ enclose "(" ")" FI.long_name)

val setup_antiquotation =
  ML_Antiquotation.declaration binding (`(fst #> eval) #> (fn (parser, x) => parser x))
  (K (fn mk_code => pair ((K mk_code) #> pair "")))

end