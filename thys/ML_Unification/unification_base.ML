(*  Title:      ML_Unification/unification_base.ML
    Author:     Kevin Kappelmann

Basic definitions for unifiers.
*)
signature UNIFICATION_BASE =
sig
  include HAS_LOGGER

  val reflexive : cterm -> thm
  val combination : thm -> thm -> thm
  val symmetric : thm -> thm
  val abstract_rule : Proof.context -> string -> cterm -> thm -> thm option
  val reflexive_term : Proof.context -> term -> thm

  (*raised on unsupported input*)
  exception PATTERN

  (*raised on unification failure for non-sequence outputs (e.g. type unification)*)
  exception UNIF

  type type_unifier = Proof.context -> typ * typ -> Envir.env -> Envir.env
  type type_matcher = type_unifier
  type closed_term_type_unifier = Proof.context -> term * term -> Envir.env -> Envir.env
  type term_type_unifier = typ list -> closed_term_type_unifier
  type closed_term_type_matcher = closed_term_type_unifier
  type term_type_matcher = term_type_unifier

  (*norms for unifier results (\<sigma>, thm) of lhs \<equiv>\<^sup>? rhs*)
  type norms = {
    inst_norm_term_lhs : Envir_Normalisation.term_norm,
    inst_norm_term_rhs : Envir_Normalisation.term_norm,
    (*for all \<sigma>' \<supseteq> \<sigma>.
      prop(inst_norm_unif_thm(\<sigma>', thm)) \<equiv>\<^sub>\<alpha> inst_norm_term_lhs(\<sigma>', lhs) \<equiv> inst_norm_term_rhs(\<sigma>', rhs)*)
    inst_norm_unif_thm : Envir_Normalisation.thm_norm,
    (*for all thm. prop(conv(inst_thm_x(\<sigma>, thm))) \<equiv>\<^sub>\<alpha> inst_norm_term_x(\<sigma>, prop(thm))*)
    inst_thm_lhs : Envir_Normalisation.thm_norm,
    inst_thm_rhs : Envir_Normalisation.thm_norm,
    conv : conv,
    (*for all thm. prop(inst_norm_thm_x(\<sigma>, thm)) \<equiv>\<^sub>\<alpha> inst_norm_term_x(\<sigma>, prop(thm))*)
    inst_norm_thm_lhs : Envir_Normalisation.thm_norm,
    inst_norm_thm_rhs : Envir_Normalisation.thm_norm
  }

  (*norms for results (\<sigma>, thm) of lhs \<equiv>\<^sup>? rhs occurring in goal \<And>x1 ... xn. G*)
  type joint_norms = {
    (*inst_norm_params(\<sigma>, xk) has the type of xk in inst_thm(\<sigma>, \<And>x1 ... xn. G)*)
    inst_norm_params : Envir_Normalisation.term_type_norm,
    (*prop(inst_norm_unif_thm(\<sigma>, thm)) \<equiv>\<^sub>\<alpha> lhs' \<equiv> rhs', where lhs', rhs' are lhs, rhs in
      conv(inst_thm(\<sigma>, \<And>x1 ... xn. G))*)
    inst_norm_unif_thm : Envir_Normalisation.thm_norm,
    inst_thm : Envir_Normalisation.thm_norm,
    conv : conv
  }

  (*proof-producing unifiers and matchers for lhs \<equiv>\<^sup>? rhs with results (\<sigma>, thm), where thm's
  lhs, rhs types are the ones of inst_norm_term_lhs(\<sigma>, lhs), inst_norm_term_rhs(\<sigma>, rhs)*)
  type closed_unifier = Proof.context -> term * term -> Envir.env -> (Envir.env * thm) Seq.seq
  type unifier = term Binders.binders -> closed_unifier
  type e_unifier = unifier -> unifier

  type closed_matcher = closed_unifier
  (*precondition: binders are stored with the normalised, matched type*)
  type matcher = unifier
  type e_matcher = matcher -> matcher

end

structure Unification_Base : UNIFICATION_BASE =
struct

val logger = Logger.setup_new_logger Logger.root "Unification_Base"

val reflexive = Thm.reflexive
val combination = Thm.combination
val symmetric = Thm.symmetric
val abstract_rule = Thm_Util.abstract_rule

val reflexive_term = reflexive oo Thm.cterm_of

exception PATTERN = Pattern.Pattern

exception UNIF = Pattern.Unif
type type_unifier = Proof.context -> typ * typ -> Envir.env -> Envir.env
type type_matcher = type_unifier
type closed_term_type_unifier = Proof.context -> term * term -> Envir.env -> Envir.env
type term_type_unifier = typ list -> closed_term_type_unifier
type closed_term_type_matcher = closed_term_type_unifier
type term_type_matcher = term_type_unifier

type norms = {
  inst_norm_term_lhs : Envir_Normalisation.term_norm,
  inst_norm_term_rhs : Envir_Normalisation.term_norm,
  inst_norm_unif_thm : Envir_Normalisation.thm_norm,
  inst_thm_lhs : Envir_Normalisation.thm_norm,
  inst_thm_rhs : Envir_Normalisation.thm_norm,
  conv : conv,
  inst_norm_thm_lhs : Envir_Normalisation.thm_norm,
  inst_norm_thm_rhs : Envir_Normalisation.thm_norm
}

type joint_norms = {
  inst_norm_params : Envir_Normalisation.term_type_norm,
  inst_norm_unif_thm : Envir_Normalisation.thm_norm,
  inst_thm : Envir_Normalisation.thm_norm,
  conv : conv
}

type closed_unifier = Proof.context -> term * term -> Envir.env ->
  (Envir.env * thm) Seq.seq
type unifier = term Binders.binders -> closed_unifier
type e_unifier = unifier -> unifier
type closed_matcher = closed_unifier
type matcher = unifier
type e_matcher = matcher -> matcher

end
