(*  Title:      ML_Utils/ml_attribute.ML
    Author:     Kevin Kappelmann

Attributes from ML code.
*)
signature ML_ATTRIBUTE =
sig
  val attribute_tag : attribute ML_Code_Util.value_tag
  val map_context_tag : (Context.generic -> Context.generic) ML_Code_Util.value_tag

  val parse_attribute : attribute context_parser
  val parse_map_context : attribute context_parser
end

structure ML_Attribute : ML_ATTRIBUTE =
struct

structure U = ML_Code_Util

val attribute_tag = U.value_tag \<^unchecked_name>\<open>ML_Attribute.attribute_tag\<close>
val map_context_tag = U.value_tag \<^unchecked_name>\<open>ML_Attribute.map_context_tag\<close>

fun gen_parse_attribute tag mk_attr = U.parse_value tag
  >> (fn x => fn y as (context, _) => Context.setmp_generic_context (SOME context) (mk_attr x) y)

val parse_attribute = gen_parse_attribute attribute_tag I
val parse_map_context = gen_parse_attribute map_context_tag (Thm.declaration_attribute o K)

val _ = Theory.setup
  (Attrib.setup \<^binding>\<open>ML_attr\<close> parse_attribute "attribute as ML code" #>
  Attrib.setup \<^binding>\<open>ML_map_context\<close> parse_map_context "context only attribute as ML code")

end
