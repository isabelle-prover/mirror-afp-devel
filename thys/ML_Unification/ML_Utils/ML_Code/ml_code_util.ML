(*  Title:      ML_Utils/ml_code_util.ML
    Author:     Kevin Kappelmann

Utilities to create and manipulate parsed ML code.
*)
signature ML_CODE_UTIL =
sig
  (*returns a name variant that ought to avoid name shadowing*)
  val internal_name : string -> string
  val spaces : string list -> string

  (*type of parsed ML code*)
  type code = ML_Lex.token Antiquote.antiquote list

  val parse_code : code parser

  val flat : code list -> code
  val read : string -> code
  val flat_read : string list -> code
  val reads : string list -> code

  val newline : code
  val newlines : code list -> code
  val comma : code
  val commas : code list -> code

  val enclose : code -> code -> code -> code
  val atomic : code -> code
  val tuple : code list -> code
  val option : code option -> code
  val list : code list -> code
  val record : code -> (code * code) list -> code

  val eval_map_context : code * Position.T -> Context.generic -> Context.generic

  type 'a value_tag
  (*the string must be the ML name of the resulting value_tag*)
  val value_tag : string -> 'a value_tag
  val put_value : 'a value_tag -> (morphism -> 'a) -> Context.generic -> Context.generic
  (*evaluates code of the tag's type with "morphism" bound*)
  val eval_value : 'a value_tag -> code * Position.T -> Context.generic -> morphism -> 'a
  (*Evaluates code of the next token and stores the value in the token. Reparsing the token returns
  the stored value with "morphism" bound to the token's morphism.*)
  val parse_value : 'a value_tag -> 'a context_parser
end

structure ML_Code_Util : ML_CODE_UTIL =
struct

val internal_name = prefix "INTERNAL___"
val spaces = implode_space

type code = ML_Lex.token Antiquote.antiquote list

val parse_code = Parse.embedded_ml

val flat = flat
val read = ML_Lex.read
val flat_read = String.concat #> read
val reads = map read #> flat

val newline = (read "\n")
val newlines = separate newline #> flat
val comma = (read ",")
val commas = separate comma #> flat

fun enclose start close code = flat [start, code, close]
val atomic = enclose (read "(") (read ")")
val tuple = commas #> enclose (read "(") (read ")")
fun option NONE = read "NONE"
  | option (SOME c) = read "SOME" @ atomic c
val list = commas #> enclose (read "[") (read "]")
fun record delim = map (fn (v, t) => v @ delim @ t)
  #> commas #> enclose (read "{") (read "}")

fun eval_map_context (code, pos) = ML_Context.expression pos (read "Context.>>" @ atomic code)

datatype 'a value_tag = Value_Tag of string * (morphism -> 'a) Universal.tag
fun value_tag name = Value_Tag (name, Universal.tag ())

structure Value_Data = Generic_Data(
  type T = Universal.universal option
  val empty = NONE
  val merge = K NONE
)

fun put_value (Value_Tag (_, tag)) = Value_Data.put o SOME o Universal.tagInject tag

fun get_value (Value_Tag (_, tag)) = Value_Data.get #> Option.mapPartial (fn x =>
  if Universal.tagIs tag x then SOME (Universal.tagProject tag x) else NONE)

fun eval_value (vtag as Value_Tag (name, _)) (code, pos) context =
  eval_map_context (read ("ML_Code_Util.put_value " ^ name) @
    atomic (read "fn morphism : Morphism.morphism =>" @ atomic code), pos) context
  |> get_value vtag |> the

fun parse_value vtag =
  let
    fun entity f = Morphism.entity (fn phi => put_value vtag (K (f phi)))
    fun value_of context decl = Morphism.form decl context |> get_value vtag
      |> Option.map Morphism.form_entity
  in
    Scan.peek (fn context => Scan.some (fn tok => (case Token.get_value tok of
          SOME (Token.Declaration decl) => value_of context decl
        | _ => NONE))
      || Scan.ahead Parse.not_eof -- parse_code >> (fn (tok, code) => Token.evaluate
        (entity #> Token.Declaration) (K (eval_value vtag (code, Token.pos_of tok) context)) tok
        |> Morphism.form_entity))
  end

end
