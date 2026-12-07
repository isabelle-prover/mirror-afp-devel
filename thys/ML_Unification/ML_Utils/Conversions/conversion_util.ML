(*  Title:      ML_Utils/conversion_util.ML
    Author:     Kevin Kappelmann

Conversion utilities.
*)
signature CONVERSION_UTIL =
sig
  val apply_thm_conv : conv -> thm -> thm
  val apply_subgoal_conv : conv -> int -> thm -> thm

  val swap_prems_conv : conv
  val move_prem_to_front_conv : int -> conv
  val move_prems_to_front_conv : int list -> conv

  val binop_conv : conv -> conv -> conv
  val lhs_conv : conv -> conv
  val rhs_conv : conv -> conv
  val repeat_forall_conv : (cterm list -> Proof.context -> conv) -> Proof.context -> conv
  (*uses fresh variables above the term's maxidx instead of fixing free variables like
  Conv.abs_conv and Conv.params_conv*)
  val abs_conv : conv -> conv
  val params_conv : int -> conv -> conv
  val imp_conv : conv -> conv -> conv
  val protect_conv : conv
  val unprotect_conv : conv
  val protect_prems_conv : conv
  val unprotect_prems_conv : conv
  val symmetric_conv : conv
  val beta_conv : conv
  val eta_short_conv : conv
  val beta_eta_short_conv : conv
end

structure Conversion_Util : CONVERSION_UTIL =
struct

val apply_thm_conv = Conv.fconv_rule
val apply_subgoal_conv = Conv.gconv_rule

fun swap_prems_conv ct =
  let
    val (A, BC) = Thm.dest_implies ct
    val (B, C) = Thm.dest_implies BC
  in Thm.instantiate' [] [SOME A, SOME B, SOME C] Drule.swap_prems_eq end

fun move_prem_to_front_conv 1 = Conv.all_conv
  | move_prem_to_front_conv i =
      Conv.implies_concl_conv (fn ct => move_prem_to_front_conv (i - 1) ct)
      then_conv swap_prems_conv

val move_prems_to_front_conv = sort (rev_order o int_ord)
  #> map_index (fn (j, i) => if i < 1
    then error ("move_prems_to_front_conv: invalid index " ^ string_of_int i)
    else i + j)
  #> map move_prem_to_front_conv
  #> Conv.every_conv

fun binop_conv conv_lhs conv_rhs = Conv.combination_conv (Conv.arg_conv conv_lhs) conv_rhs

val lhs_conv = Conv.arg1_conv
val rhs_conv = Conv.arg_conv

fun repeat_forall_conv cv =
  let
    fun conv fs ctxt ct = if Logic.is_all (Thm.term_of ct)
      then Conv.forall_conv (fn (f, ctxt) => conv (f :: fs) ctxt) ctxt ct
      else cv fs ctxt ct
  in conv [] end

fun abs_conv cv ct = case Thm.term_of ct of
    Abs (x, _, _) =>
      let
        val v = Thm.var ((x, Thm.maxidx_of_cterm ct + 1), Thm.dest_ctyp0 (Thm.ctyp_of_cterm ct))
        val eq = Thm.apply ct v |> Thm.beta_conversion false |> Thm.rhs_of |> cv
      in if Thm.is_reflexive eq then Conv.all_conv ct else Thm.abstract_rule x v eq end
  | _ => raise CTERM ("abs_conv", [ct])

fun params_conv n cv ct = if n <> 0 andalso Logic.is_all (Thm.term_of ct)
  then Conv.arg_conv (abs_conv (params_conv (n - 1) cv)) ct
  else cv ct

fun imp_conv cvprem cvconcl ct = (case try Thm.dest_implies ct of
    NONE => cvconcl ct
  | SOME (A, C) => Drule.imp_cong_rule (cvprem A) (imp_conv cvprem cvconcl C))

fun protect_conv ct = Thm.symmetric (Thm.instantiate' [] [SOME ct] @{thm Pure.prop_def})
fun unprotect_conv ct = case Thm.term_of ct of
    Const (\<^const_name>\<open>Pure.prop\<close>, _) $ _ =>
      Thm.instantiate' [] [SOME (Thm.dest_arg ct)] @{thm Pure.prop_def}
  | _ => raise CTERM ("unprotect_conv", [ct])
val protect_prems_conv = Conv.prems_conv ~1 protect_conv
val unprotect_prems_conv = Conv.prems_conv ~1 unprotect_conv

fun symmetric_conv ceq = let val (cl, cr) = Thm.dest_equals ceq
  in Thm.instantiate' [SOME (Thm.ctyp_of_cterm cl)] [SOME cl, SOME cr] @{thm meta_eq_symmetric} end

val beta_conv = Thm.beta_conversion true
val eta_short_conv = Thm.eta_conversion
val beta_eta_short_conv = Drule.beta_eta_conversion

end
