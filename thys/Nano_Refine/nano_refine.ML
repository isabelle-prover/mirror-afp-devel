(*
 * Copyright (c) 2026 Apple Inc. All rights reserved.
 *
 * SPDX-License-Identifier: BSD-2-Clause
 *)

(* Theorem transformations and tactics underlying the refinement proof methods. *)

signature NANO_REFINE =
sig
  (* Theorem transformations *)
  val add_rel_tag: thm -> thm
  val rel_funD: bool -> Proof.context -> thm -> thm
  val rrel_funD: bool -> Proof.context -> thm -> thm

  (* Tactics *)
  val refine_init_tac: Proof.context -> int -> tactic
  val rrel_funI_tac: Proof.context -> int -> tactic
  val tag_asm_tac: Proof.context -> int -> tactic
  val strip_tag_asm_tac: Proof.context -> int -> tactic
  val refine_mono_tac: thm list -> Proof.context -> tactic
  val defer_schematic_rel_fun_tac: tactic
  val assm_tag_str_tac: Proof.context -> term -> int -> tactic
  val match_let_tac: term -> int -> tactic
end;

structure Nano_Refine: NANO_REFINE =
struct

fun goal_concl t =
  SOME (HOLogic.dest_Trueprop (Logic.strip_assums_concl t))
  handle TERM _ => NONE


(** Theorem transformations **)

(* Number of function relators at the head of a relation. *)
fun count_rel_fun' \<^Const_>\<open>rel_fun _ _ _ _ for _ B\<close> = 1 + count_rel_fun' B
  | count_rel_fun' _ = 0

fun count_rel_fun (A $ _ $ _) = count_rel_fun' A
  | count_rel_fun _ = 0

fun concl_rel_fun_count thm =
  Thm.concl_of thm |> HOLogic.dest_Trueprop |> count_rel_fun

(* Add the Transfer.Rel tag to the conclusion. *)
val add_rel_tag = Conv.fconv_rule (concl_conv Transfer.prep_conv)

(* Apply prep, then dest_rule as often as there are function relators,
   optionally moving the new premises to the front. *)
fun iter_funD prep dest_rule prefer thm =
  let
    val n = concl_rel_fun_count thm
    val thm = funpow n (fn thm => thm RS dest_rule) (prep thm)
  in
    if prefer then rotate_prems (~ n) thm else thm
  end

(* Add head tag tag as in A \<Longrightarrow> tag \<bar> P *)
fun add_tag ctxt tag =
  Thm.cterm_of ctxt (HOLogic.mk_string tag)
  |> mk_add_tag_thms
  |> Conv.rewrs_conv
  |> concl_conv
  |> Conv.fconv_rule

(* Perform transformation f, but keep the head tag of the conclusion in place. *)
fun preserving_head_tag f ctxt thm =
  let
    val tag_opt = extract_tag_trm (Thm.concl_of thm)
    val thm = thm |> Conv.fconv_rule (rm_head_tag_conv ctxt) |> f
  in
    case tag_opt of
      NONE => thm
    | SOME t => add_tag ctxt (HOLogic.dest_string t) thm
  end

fun rel_funD prefer =
  preserving_head_tag (iter_funD I @{thm BNF_Def.rel_funD} prefer)

fun rrel_funD prefer =
  preserving_head_tag (iter_funD add_rel_tag @{thm Transfer.Rel_app} prefer)


(** Tactics **)

fun has_rel_tag goal =
  case goal_concl goal of
    SOME \<^Const_>\<open>Transfer.Rel _ _ for _ _ _\<close> => true
  | _ => false

fun refine_init_tac ctxt = SUBGOAL (fn (goal, i) =>
  if has_rel_tag goal then all_tac
  else CONVERSION (params_conv (K (concl_conv Transfer.prep_conv)) ctxt) i)

fun lambda_name (Abs (x, _, _)) = if x = "" then NONE else SOME x
  | lambda_name _ = NONE

fun is_schematic t = is_Var (Term.head_of t)

(* Apply rrel_funI, trying to preserve the bound names of lambdas.
   If the argument relation is schematic, protect the new assumption. *)
fun rrel_funI_tac ctxt = SUBGOAL (fn (goal, i) =>
  let
    val intro_tac = resolve_tac ctxt @{thms rrel_funI} i
    val protect_tac =
      CONVERSION (params_conv
        (K (prems_conv (Conv.rewr_conv @{thm PROTECTED_def[symmetric]}))) ctxt) i
  in
    case goal_concl goal of
      SOME \<^Const_>\<open>Transfer.Rel _ _ for \<^Const_>\<open>rel_fun _ _ _ _ for A _\<close> f g\<close> =>
        let
          val a = the_default "x" (lambda_name f)
          val b = the_default "y" (lambda_name g)
          val (a, b) = if a = b then (a ^ "\<^sub>L", b ^ "\<^sub>R") else (a, b)
        in
          intro_tac THEN rename_tac [a, b] i
          THEN (if is_schematic A then protect_tac else all_tac)
        end
    | _ => intro_tac
  end)

fun tag_asm_tac ctxt =
  CONVERSION (params_conv (K (prems_conv Transfer.prep_conv)) ctxt)

(* Pattern from transfer.ML *)
fun safe_Rel_conv ct =
  Conv.try_conv (HOLogic.Trueprop_conv (Conv.fun_conv (Conv.fun_conv
    (Conv.rewr_conv @{thm Transfer.Rel_def})))) ct

fun strip_tag_asm_tac ctxt =
  CONVERSION (params_conv (K (prems_conv safe_Rel_conv)) ctxt)

fun is_mono_goal goal =
  case goal_concl goal of
    SOME \<^Const_>\<open>less_eq _ for _ _\<close> => true
  | _ => false

fun refine_mono_tac add_thms ctxt =
  let
    val thms = add_thms @ Named_Theorems.get ctxt @{named_theorems mono_rules}
  in
    REPEAT_FIRST (SUBGOAL (fn (goal, i) =>
      if is_mono_goal goal then resolve_tac ctxt thms i else no_tac))
  end

fun has_schematic_rel_fun goal =
  case goal_concl goal of
    SOME (t as \<^Const_>\<open>Transfer.Rel _ _ for \<^Const_>\<open>rel_fun _ _ _ _ for _ _\<close> _ _\<close>) =>
      Term.exists_subterm is_Var t
  | _ => false

(* If the first goal has a schematic rel_fun relation, move the first goal
   without one to the front. *)
fun defer_schematic_rel_fun_tac st =
  case Thm.prems_of st of
    g :: _ =>
      if has_schematic_rel_fun g then
        case find_index (not o has_schematic_rel_fun) (Thm.prems_of st) of
          ~1 => all_tac st
        | k => Tactic.prefer_tac (k + 1) st
      else all_tac st
  | [] => all_tac st

fun stringify_term ctxt t =
  HOLogic.mk_string
    (case t of
      Const (c, _) => Long_Name.base_name c
    | Free (x, _) => x
    | _ => Syntax.string_of_term ctxt t)

fun assm_tag_str_tac ctxt t =
  let
    val ct = Thm.cterm_of ctxt (stringify_term ctxt t)
    val thm = Thm.instantiate' [SOME \<^ctyp>\<open>string\<close>] [SOME ct] @{thm assm_tagI}
  in
    resolve_tac ctxt [thm]
  end

(* Head of the bound term of a Let on the concrete side of a refinement goal. *)
fun extract_let_function t =
  case t of
    \<^Const_>\<open>Transfer.Rel _ _ for _ \<^Const_>\<open>Let _ _ for rhs _\<close> _\<close> => SOME (Term.head_of rhs)
  | _ => NONE

fun same_head (Const (c, _)) (Const (d, _)) = c = d
  | same_head s t = s = t

fun match_let head goal =
  case Option.mapPartial extract_let_function (goal_concl goal) of
    SOME t => same_head head t
  | NONE => false

fun match_let_tac head =
  SUBGOAL (fn (goal, _) => if match_let head goal then all_tac else no_tac)

end;
