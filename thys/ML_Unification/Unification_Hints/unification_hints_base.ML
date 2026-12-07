(*  Title:      ML_Unification/unification_hints_base.ML
    Author:     Kevin Kappelmann, Paul Bachmann

A generalisation of unification hints (introduced in "Hints in unification" by Asperti et al, 2009).
We support a generalisation that
1. creates provably equal terms (rather than definitionally equal),
2. allows arbitrary, proof-producing functions to perform the matching/unification,
3. allows additional universal variables in premises, and
4. allows non-atomic left-hand sides in premises.

General shape of a hint:
\<open>\<And>y1...yn. (\<And>x1...xn1. lhs1 \<equiv> rhs1) \<Longrightarrow> ... \<Longrightarrow> (\<And>x1...xnk. lhsk \<equiv> rhsk) \<Longrightarrow> C1 \<equiv> C2\<close>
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

  (*applies a hint (\<And>x1...xn1. lhs1 \<equiv> rhs1) \<Longrightarrow> ... \<Longrightarrow> (\<And>x1...xnk. lhsk \<equiv> rhsk) \<Longrightarrow> C1 \<equiv> C2,
  to t1 \<equiv>\<^sup>? t2: solves Ci \<equiv>\<^sup>? ti with match, giving theorems thmi and environment \<sigma>c, 
  solves the premises lhs'i \<equiv>\<^sup>? rhs'i of inst_norm_thm_lhs(\<sigma>c, hint) with unify, and combines the theorems.
  Preconditions:
  1. norms fits the passed matcher and unifier
  2. for each resulting \<sigma> and x \<in> {rhs'1, ..., rhs'k, t2}.
     inst_norm_term_lhs(\<sigma>, x) \<equiv>\<^sub>\<alpha> inst_norm_term_rhs(\<sigma>, x)
  3. for all \<sigma>' \<supseteq> \<sigma>c.
     prop(inst_norm_thm_lhs(\<sigma>', thmi)) \<equiv>\<^sub>\<alpha> inst_norm_term_lhs(\<sigma>', inst_norm_term_lhs(\<sigma>c, Ci) \<equiv> ti)
  Results (\<sigma>, thm) satisfy prop(thm) \<equiv>\<^sub>\<alpha> inst_norm_term_lhs(\<sigma>, t1) \<equiv> inst_norm_term_rhs(\<sigma>, t2).*)
  val try_hint : Unification_Base.matcher -> Unification_Base.norms -> unif_hint ->
    Unification_Base.e_unifier

  type hint_retrieval = term Binders.binders -> Proof.context -> term * term -> Envir.env ->
    unif_hint Seq.seq

  val try_hints : hint_retrieval -> Unification_Base.matcher -> Unification_Base.norms ->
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
    val forall_eq_conv = CUtil.params_conv ~1 eq_conv
  in Conversion_Util.imp_conv forall_eq_conv eq_conv |> Conversion_Util.apply_thm_conv end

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
    val (C1, C2) = dest_all_equals hint_concl |> snd
    val match = match binders ctxt
    val (no_hint_match, match_env_concl_thmpq) =
      UUtil.update_maxidx_envir (Thm.maxidx_of lifted_hint) env
      |> match (C1, t1)
      |> Seq.maps (fn (env, thm1) => match (C2, t2) env |> Seq.map (apsnd (pair thm1)))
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
            fun unif_add_result (env, thms) =
              let val (binders, env) = Binders.fix_binders params env
              in
                unify binders ctxt PQ_prem env
                |> Seq.map (apsnd (fn thm => (binders, thm) :: thms))
              end
          in Seq.maps unif_add_result end
        (*instantiate the hint with the conclusion's environment before unifying its premises*)
        fun unify_prems (concl_env, concl_thmp) =
          let
            val hint_inst = #inst_norm_thm_lhs norms ctxt concl_env lifted_hint
            val hint_inst_prems = Thm.prop_of hint_inst |> TUtil.strip_subgoal |> snd |> fst
          in
            fold unif_prem hint_inst_prems (Seq.single (concl_env, []))
            |> Seq.map (rpair (hint_inst, concl_thmp))
          end
        fun inst_discharge ((env_res, prem_thms), (hint_inst, concl_thmp)) =
          let
            (*instantiate the theorems*)
            val inst_norm_thm_lhs = #inst_norm_thm_lhs norms ctxt env_res
            val hint_inst = inst_norm_thm_lhs hint_inst
            val inst_term = Same.commit (#inst_norm_term_lhs norms env_res)
            val mk_inst_cbinders = map (snd #> inst_term #> Thm.cterm_of ctxt)
            val norm_unif_thm = #inst_norm_unif_thm norms ctxt env_res
            fun forall_intr binders = fold Thm.forall_intr (mk_inst_cbinders binders) o norm_unif_thm
            val prem_thms_inst = map (uncurry forall_intr) prem_thms |> rev
            val (concl_thmL, concl_thmR) = apply2 inst_norm_thm_lhs concl_thmp
            (*discharge the hint premises*)
            val thm_res = Drule.implies_elim_list hint_inst prem_thms_inst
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
