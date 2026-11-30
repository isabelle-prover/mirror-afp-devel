(*  Title:      ML_Utils/ml_attribute.ML
    Author:     Kevin Kappelmann

Attributes from ML code.
*)
signature ML_ATTRIBUTE =
sig
  val attribute_tag : attribute ML_Code_Util.value_tag
  val map_context_tag : (Context.generic -> Context.generic) ML_Code_Util.value_tag

  val parse_attribute : attribute context_parser
  val parse_map_context : (Context.generic -> Context.generic) context_parser
end

structure ML_Attribute : ML_ATTRIBUTE =
struct

structure U = ML_Code_Util

val attribute_tag = U.value_tag \<^unchecked_name>\<open>ML_Attribute.attribute_tag\<close>
val map_context_tag = U.value_tag \<^unchecked_name>\<open>ML_Attribute.map_context_tag\<close>

fun gen_parse tag get_context = U.parse_value tag
  >> (fn f => fn x => Context.setmp_generic_context (SOME (get_context x)) f x)

val parse_attribute = gen_parse attribute_tag fst
val parse_map_context = gen_parse map_context_tag I

val _ = Theory.setup
  (Attrib.setup \<^binding>\<open>ML_attr\<close> parse_attribute "attribute as ML code" #>
  Attrib.setup \<^binding>\<open>ML_map_context\<close>
    (parse_map_context >> (K #> Thm.declaration_attribute)) "context only attribute as ML code")

end
