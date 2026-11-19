(*  Title:      ML_Utils/attribute_util.ML
    Author:     Kevin Kappelmann

Utilities for attributes.
*)
signature ML_ATTRIBUTE_UTIL =
sig
  val apply_attribute : attribute -> Context.generic * thm -> Context.generic * thm
  (*sequential composition; NONE results mean "unchanged"*)
  val then_attribute : attribute -> attribute -> attribute
  val then_attributes : attribute list -> attribute

  val attribute_map_context : attribute -> Context.generic -> Context.generic
  val attribute_map_ctxt : attribute -> Proof.context -> Proof.context
end

structure ML_Attribute_Util : ML_ATTRIBUTE_UTIL =
struct

fun apply_attribute attr (context, thm) = swap (Thm.apply_attribute attr thm context)

fun then_attribute attr1 attr2 (context, thm) =
  let
    val (context1, thm1) = attr1 (context, thm)
    val (context2, thm2) = attr2 (the_default context context1, the_default thm thm1)
  in (if is_some context2 then context2 else context1, if is_some thm2 then thm2 else thm1) end

fun then_attributes attrs = fold_rev then_attribute attrs (K (NONE, NONE))

fun attribute_map_context attr = Thm.attribute_declaration attr Drule.dummy_thm
val attribute_map_ctxt = Context.proof_map o attribute_map_context

end
