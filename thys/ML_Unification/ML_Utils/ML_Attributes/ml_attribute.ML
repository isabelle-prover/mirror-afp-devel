(*  Title:      ML_Utils/ml_attribute.ML
    Author:     Kevin Kappelmann

Attributes from ML code.
*)
signature ML_ATTRIBUTE =
sig
  val put_attribute : attribute -> Context.generic -> Context.generic

  val run_attribute : ML_Code_Util.code * Position.T -> attribute
  val run_mixed_attribute : ML_Code_Util.code * Position.T -> attribute
  val run_declaration_attribute : ML_Code_Util.code * Position.T -> attribute
  val run_map_context : ML_Code_Util.code * Position.T -> attribute
  val run_rule_attribute : ML_Code_Util.code * Position.T -> attribute
  val run_Krule_attribute : ML_Code_Util.code * Position.T -> attribute
end

structure ML_Attribute : ML_ATTRIBUTE =
struct

structure U = ML_Code_Util

structure Attribute_Data = Generic_Data(
  type T = attribute option
  val empty = NONE
  val merge = K NONE
)

val put_attribute = Attribute_Data.put o SOME

fun run_attribute (code, pos) (context, thm) =
  let
    val code = U.read "Context.>> (ML_Attribute.put_attribute" @ U.atomic code @ U.read ")"
    val attr = ML_Context.expression pos code context |> Attribute_Data.get |> the
  in Context.setmp_generic_context (SOME context) attr (context, thm) end

fun run_mixed_attribute (code, pos) =
  let val code = U.read \<^unchecked_name>\<open>Thm.mixed_attribute\<close> @ U.atomic code
  in run_attribute (code, pos) end

fun run_declaration_attribute (code, pos) =
  let val code = U.read \<^unchecked_name>\<open>Thm.declaration_attribute\<close> @ U.atomic code
  in run_attribute (code, pos) end

fun run_map_context (code, pos) =
  let val code = U.read \<^unchecked_name>\<open>Thm.declaration_attribute\<close> @ (U.atomic (U.read "fn _ =>" @ U.atomic code))
  in run_attribute (code, pos) end

fun run_rule_attribute (code, pos) =
  let val code = U.read "Thm.rule_attribute []" @ U.atomic code
  in run_attribute (code, pos) end

fun run_Krule_attribute (code, pos) =
  let val code =
    U.read "Thm.rule_attribute []" @ (U.atomic (U.read "fn _ => " @ U.atomic code))
  in run_attribute (code, pos) end

val parse_code_pos = Scan.lift (Parse.position U.parse_code)

val _ = Theory.setup
  (Attrib.setup \<^binding>\<open>ML_attr\<close>
    (parse_code_pos >> run_attribute)
    "attribute as ML code" #>
  Attrib.setup \<^binding>\<open>ML_mattr\<close>
    (parse_code_pos >> run_mixed_attribute)
    "mixed attribute as ML code" #>
  Attrib.setup \<^binding>\<open>ML_dattr\<close>
    (parse_code_pos >> run_declaration_attribute)
    "declaration attribute as ML code" #>
  Attrib.setup \<^binding>\<open>ML_map_context\<close>
    (parse_code_pos >> run_map_context)
    "context only attribute as ML code" #>
  Attrib.setup \<^binding>\<open>ML_rattr\<close>
    (parse_code_pos >> run_rule_attribute)
    "rule attribute as ML code" #>
  Attrib.setup \<^binding>\<open>ML_Krattr\<close>
    (parse_code_pos >> run_Krule_attribute)
    "theorem only rule attribute as ML code")

end