(*  Title:      ML_Unification/unification_parser.ML
    Author:     Kevin Kappelmann

Common parsers needed for unification attributes, tactics, methods.
*)
signature UNIFICATION_PARSER =
sig
  val norms_tag : Unification_Base.norms ML_Code_Util.value_tag
  val unifier_tag : Unification_Base.unifier ML_Code_Util.value_tag

  val parse_norms : Unification_Base.norms context_parser
  val parse_unifier : Unification_Base.unifier context_parser
  val parse_matcher : Unification_Base.matcher context_parser
end

structure Unification_Parser : UNIFICATION_PARSER =
struct

val norms_tag = ML_Code_Util.value_tag \<^unchecked_name>\<open>Unification_Parser.norms_tag\<close>
val unifier_tag = ML_Code_Util.value_tag \<^unchecked_name>\<open>Unification_Parser.unifier_tag\<close>

val parse_norms = Parse_Util.ML_value norms_tag (K "norms must not be empty")
val parse_unifier = Parse_Util.ML_value unifier_tag (K "unifier must not be empty")
val parse_matcher = Parse_Util.ML_value unifier_tag (K "matcher must not be empty")

end
