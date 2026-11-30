(*  Title:      ML_Unification/generic_term_index_data.ML
    Author:     Kevin Kappelmann

Term index stored in the generic context.
*)
@{parse_entries (sig) PARSE_GENERIC_TERM_INDEX_DATA_MODE [add, del]}

signature GENERIC_TERM_INDEX_DATA =
sig
  include HAS_LOGGER
  structure PM : PARSE_GENERIC_TERM_INDEX_DATA_MODE
  structure TI : TERM_INDEX

  type value
  val morph_value : morphism -> value -> value
  val eq_value : value * value -> bool
  val pretty_value : Proof.context -> value -> Pretty.T

  type term_value = term * value
  val morph_term_value : morphism -> term_value -> term_value
  val pretty_term_value : Proof.context -> term_value -> Pretty.T

  type index = term_value TI.term_index

  structure Data : GENERIC_DATA
  where type T = index
  val get_index : Context.generic -> index
  val retrieve : term_value TI.retrieval -> term -> Context.generic -> term_value list
  val map_index : (index -> index) -> Context.generic -> Context.generic
  val pretty_Data : Proof.context -> Pretty.T

  val insert : term_value -> Context.generic -> Context.generic
  val delete : term * (term_value -> bool) -> Context.generic -> Context.generic

  val binding : Binding.binding
  val value_tag : value ML_Code_Util.value_tag
  val term_value_tag : term_value ML_Code_Util.value_tag
  val selector_tag : (term_value -> bool) ML_Code_Util.value_tag
  val term_selector_tag : (term * (term_value -> bool)) ML_Code_Util.value_tag
  val add_arg_parser : term_value list context_parser
  val del_arg_parser : (term * (term_value -> bool)) list context_parser
  val add_attribute : term_value list -> attribute
  val del_attribute : (term * (term_value -> bool)) list -> attribute
  val parse_attribute : attribute context_parser
  val setup_attribute : (string, string) Either.either -> local_theory -> local_theory
end

functor Generic_Term_Index_Data(A :
  sig
    structure FI : FUNCTOR_INSTANCE_BASE
    val parent_logger : Logger.logger_binding
    structure TI : TERM_INDEX
    type value
    val morph_value : morphism -> value -> value
    val eq_value : value * value -> bool
    val pretty_value : Proof.context -> value -> Pretty.T
  end) : GENERIC_TERM_INDEX_DATA =
struct

open A
structure FI = Functor_Instance(A.FI)
structure Show = SpecCheck_Show_Base
structure PU = Parse_Util
structure MCU = ML_Code_Util

val logger = Logger.setup_new_logger parent_logger FI.name

@{parse_entries (struct) PM [add, del]}

type term_value = term * value
fun morph_term_value phi = apfst (Morphism.term phi) #> apsnd (morph_value phi)
fun pretty_term_value ctxt = Show.zip (Syntax.pretty_term ctxt) (pretty_value ctxt)

type index = term_value TI.term_index

val eq_insert = eq_snd eq_value
structure Data = Generic_Data(Term_Index_Generic_Data_Args(
  structure TI = TI
  type data = term_value
  val data_eq = eq_insert))

val get_index = Data.get
val map_index = Data.map

fun pretty_Data ctxt = get_index (Context.Proof ctxt) |> TI.content
  |> map (morph_term_value (Morphism.transfer_morphism' ctxt))
  |> Show.list (pretty_term_value ctxt)
fun retrieve retrieval t context = retrieval (get_index context) t
  |> map (morph_term_value (Morphism.transfer_morphism'' context))

fun insert (t, value) context = map_index (fn ti =>
  let
    val value = morph_value Morphism.trim_context_morphism value
    val ctxt = Context.proof_of context
    val term_value = (t, value)
    val key = Same.commit TI.norm_term t
  in
    (@{log Logger.DEBUG} ctxt (fn _ =>
      Pretty.breaks [
        Pretty.block [Pretty.str "Inserting value ", pretty_value ctxt value],
        Pretty.block [Pretty.str "at key ", Syntax.pretty_term ctxt key, Pretty.str "."]
      ] |> Pretty.block |> Pretty.string_of);
    TI.insert (curry eq_insert term_value) (key, term_value) ti)
    handle Term_Index_Base.INSERT =>
      (@{log Logger.WARN} ctxt (fn _ =>
          Pretty.breaks [
          Pretty.block [Pretty.str "Value ", pretty_value ctxt value],
          Pretty.block [Pretty.str "already added at key ", Syntax.pretty_term ctxt key, Pretty.str "."]
        ] |> Pretty.block |> Pretty.string_of);
      ti)
  end) context

fun delete (t, select) context = map_index (fn ti =>
  let
    val ctxt = Context.proof_of context
    val key = Same.commit TI.norm_term t
  in
    (@{log Logger.DEBUG} ctxt (fn _ => Pretty.block [
        Pretty.str "Deleting from key ", Syntax.pretty_term ctxt key
      ] |> Pretty.string_of);
    TI.delete select key ti)
    handle Term_Index_Base.DELETE =>
      (@{log Logger.WARN} (Context.proof_of context) (fn _ => Pretty.block [
        Pretty.str "No data for key ", Syntax.pretty_term ctxt key,
        Pretty.str " and given selector found."
      ] |> Pretty.string_of);
      ti)
  end) context

val binding = Binding.make (FI.id, FI.pos)

val value_tag = MCU.value_tag (FI.struct_op "value_tag")
val term_value_tag = MCU.value_tag (FI.struct_op "term_value_tag")
val selector_tag = MCU.value_tag (FI.struct_op "selector_tag")
val term_selector_tag = MCU.value_tag (FI.struct_op "term_selector_tag")

fun gen_arg_parser parse_value parse_term_value =
  (PU.parens' (PU.term_pattern --| Scan.lift (Parse.$$$ ",") -- parse_value) || parse_term_value)
  |> Scan.repeat1
val add_arg_parser = gen_arg_parser
  (PU.ML_value value_tag (K "value to add must not be empty"))
  (PU.ML_value term_value_tag (K "data to add must not be empty"))
val del_arg_parser = gen_arg_parser
  (PU.ML_value selector_tag (K "selector for deletion must not be empty"))
  (PU.ML_value term_selector_tag (K "data for deletion must not be empty"))

fun add_attribute term_values = Thm.declaration_attribute (K (fold insert term_values))
fun del_attribute term_selectors = Thm.declaration_attribute (K (fold delete term_selectors))

val parse_entries =
  let
    val parse_value = PM.parse_entry add_arg_parser del_arg_parser
    val parse_entry = Parse_Key_Value.parse_entry_cut' (Scan.lift PM.parse_key)
      (Scan.lift (Parse.$$$ ":")) parse_value
    val default_entries = PM.empty_entries ()
  in PM.parse_entries_required' Parse.and_list1' true [] parse_entry default_entries end

fun attribute entries = ML_Attribute_Util.then_attributes (map_filter I [
    Option.map del_attribute (PM.get_del_safe entries),
    Option.map add_attribute (PM.get_add_safe entries)
  ])

val parse_attribute = parse_entries >> attribute
  || add_arg_parser >> add_attribute

val setup_attribute = Attrib.local_setup binding (Parse.!!!! parse_attribute) o
  (Either.cases I (fn what => "configure " ^ what ^ " data " ^ enclose "(" ")" FI.long_name))
end
