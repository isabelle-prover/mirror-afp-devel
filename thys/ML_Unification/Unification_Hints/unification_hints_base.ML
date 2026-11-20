(*  Title:      ML_Unification/unification_hints_base.ML
    Author:     Kevin Kappelmann, Paul Bachmann

A generalisation of unification hints (introduced in "Hints in unification" by Asperti et al, 2009).
We support a generalisation that
1. creates provably equal terms (rather than definitionally equal),
2. allows arbitrary, proof-producing functions to perform the matching/unification,
3. allows additional universal variables in premises, and
4. allows non-atomic left-hand sides for premises.

General shape of a hint:
\<open>\<And>y1...yn. (\<And>x1...xn1. lhs1 \<equiv> rhs1) \<Longrightarrow> ... \<Longrightarrow> (\<And>x1...xnk. lhsk \<equiv> rhsk) \<Longrightarrow> lhs \<equiv> rhs\<close>
*)
signature UNIFICATION_HINTS_BASE =
sig
  include HAS_LOGGER

  type unif_hint = thm
  val cdest_hint_concl : unif_hint -> cterm * cterm
  val symmetric_hint : unif_hint -> unif_hint
  val pretty_hint : Proof.context -> unif_hint -> Pretty.T

  type hint_preprocessor = Proof.context -> thm -> unif_hint
  val obj_logic_hint_preprocessor : thm -> conv -> hint_preprocessor

  val try_hint : Unification_Base.matcher -> Unification_Base.normalisers -> unif_hint ->
    Unification_Base.e_unifier

  type hint_retrieval = term Binders.binders -> Proof.context -> term * term -> Envir.env ->
    unif_hint Seq.seq

  val try_hints : hint_retrieval -> Unification_Base.matcher -> Unification_Base.normalisers ->
    Unification_Base.e_unifier
end

structure Unification_Hints_Base : UNIFICATION_HINTS_BASE =
struct

val logger = Logger.setup_new_logger Unification_Base.logger "Unification_Hints_Base"

structure GUtil = General_Util
structure TUtil = Term_Util
structure CUtil = Conversion_Util
structure UUtil = Unification_Util

type unif_hint = thm

val cdest_hint_concl = Thm.cconcl_of #> Thm.dest_equals

(*only flips the conclusion since unification calls for the premises should be symmetric*)
val symmetric_hint = Conv.concl_conv ~1 CUtil.symmetric_conv |> CUtil.apply_thm_conv
val pretty_hint = Thm.pretty_thm

type hint_preprocessor = Proof.context -> thm -> unif_hint
fun obj_logic_hint_preprocessor eq_eq_meta_eq default_conv ctxt =
  let
    fun eq_eq_meta_eq_conv ct =
      let val rule = Thm.incr_indexes (Thm.maxidx_of_cterm ct + 1) eq_eq_meta_eq
      in Thm.instantiate (Thm.match (Thm.lhs_of rule, ct)) rule end
      handle Pattern.MATCH => raise CTERM ("eq_eq_meta_eq_conv", [ct])
    fun eq_conv ct = (if can Thm.dest_equals ct then Conv.all_conv
      else eq_eq_meta_eq_conv else_conv default_conv) ct
    val forall_eq_conv = Conv.params_conv ~1 (K eq_conv)
  in Conversion_Util.imp_conv (forall_eq_conv ctxt) eq_conv |> Conversion_Util.apply_thm_conv end

(*Tries to apply a hint to solve E-unification of (t1 \<equiv>? t2).
Vars in hint are lifted wrt. the passed binders.
Unifies the hint's conclusion with (t1, t2) using match.
Unifies resulting unification problems using unify.
Normalises the terms and theorems after unify with norms.
Returns a sequence of (env, thm) pairs.*)
fun try_hint match norms hint unify binders ctxt (t1, t2) env = Seq.make (fn _ =>
  let
    val dest_all_equals = TUtil.strip_all ##> Logic.dest_equals
    val rev_binders = rev binders
    val _ = @{log Logger.TRACE} ctxt (fn _ => Pretty.block [
        Pretty.str "Trying hint: ", pretty_hint ctxt hint
      ] |> Pretty.string_of)
    (*lift hint to include bound variables and increase indexes*)
    val lifted_hint =
      (*"P" is just some dummy proposition variable with appropriate index*)
      Logic.list_all (map fst rev_binders, Var (("P", Envir.maxidx_of env + 1), propT))
      |> Thm.cterm_of ctxt
      (*lift bound variables to the hint*)
      |> GUtil.flip Thm.lift_rule hint
    val (hint_prems, hint_concl) = Thm.prop_of lifted_hint |> TUtil.strip_subgoal |> snd

    (*match hint with unification pair*)
    val (P, Q) = dest_all_equals hint_concl |> snd
    val match = match binders ctxt
    val (no_hint_match, match_env_concl_thmpq) =
      UUtil.update_maxidx_envir (Thm.maxidx_of lifted_hint) env
      |> match (P, t1)
      |> Seq.maps (fn (env, thm1) => match (Q, t2) env |> Seq.map (apsnd (pair thm1)))
      |> GUtil.seq_is_empty
  in
    if no_hint_match then (@{log Logger.TRACE} ctxt (K "Hint does not match."); NONE)
    else
      let
        val _ = @{log Logger.DEBUG} ctxt (fn _ => Pretty.block [
            Pretty.str "Hint ",
            pretty_hint ctxt hint,
            Pretty.str ((length hint_prems > 0 ? suffix " Unifying premises...") " matched.")
          ] |> Pretty.string_of)
        (*unify each hint premise and collect the theorems while iteratively extending the environment*)
        fun unif_prem prem =
          let
            val (params, PQ_prem) = dest_all_equals prem
            val (binders, ctxt) = Binders.fix_binders params ctxt
            fun unif_add_result (env, thms) = unify binders ctxt PQ_prem env
              |> Seq.map (apsnd (fn thm => (binders, thm) :: thms))
          in Seq.maps unif_add_result end
        fun unify_prems (match_env, concl_thmp) =
          fold unif_prem hint_prems (Seq.single (match_env, []))
          |> Seq.map (rpair concl_thmp)
        fun inst_discharge ((env_res, prem_thms), concl_thmp) =
          let
            (*instantiate the theorems*)
            val conv = #conv norms
            val lifted_hint_inst = UUtil.inst_norm_thm (#inst_thm norms) conv ctxt env_res lifted_hint
            val inst_term = Same.commit (#inst_term norms env_res)
            val mk_inst_cbinders = map (snd #> inst_term #> Thm.cterm_of ctxt)
            val norm_unif_thm = UUtil.inst_norm_thm (#inst_unif_thm norms) conv ctxt env_res
            fun forall_intr binders = fold Thm.forall_intr (mk_inst_cbinders binders) o norm_unif_thm
            val prem_thms_inst = map (uncurry forall_intr) prem_thms |> rev
            val (concl_thmL, concl_thmR) = apply2 norm_unif_thm concl_thmp
            (*discharge the hint premises*)
            val thm_res = Drule.implies_elim_list lifted_hint_inst prem_thms_inst
              |> Drule.forall_elim_list (mk_inst_cbinders rev_binders)
              |> GUtil.flip Thm.transitive concl_thmR
              |> Thm.transitive (Unification_Base.symmetric concl_thmL)
          in (env_res, thm_res) end
      in Seq.maps unify_prems match_env_concl_thmpq |> Seq.map inst_discharge |> Seq.pull end
  end)

type hint_retrieval = term Binders.binders -> Proof.context -> term * term -> Envir.env ->
  unif_hint Seq.seq

fun try_hints get_hints match norms unif binders ctxt tp env = Seq.make (fn _ =>
  (@{log Logger.TRACE} ctxt (fn _ => Pretty.block [
      Pretty.str "Trying unification hints for ",
      UUtil.pretty_unif_problem binders ctxt tp
    ] |> Pretty.string_of);
  get_hints binders ctxt tp env
  |> Seq.maps (fn hint => try_hint match norms hint unif binders ctxt tp env))
  |> Seq.pull)

end
