(*  Title:      ML_Unification/higher_order_pattern_var_unification.ML
    Author:     Kevin Kappelmann

Unifies terms of the form ?H b1 ... bn \<equiv>\<^sup>? t where
(1) b1,...,bn are distinct, bound variables,
(2) ?H does not occur in t, and
(3) bvars(t) \<subseteq> {b1,...,bn}
with the higher-order pattern matcher. This pattern occurs frequently when unifying theorems with a
goal containing bound variables.

Example: If we want to solve the goal "\<And>x. ?P x 0" with a lemma ?Q by resolution,
the bound variables of the goal are first lifted to the lemma, resulting in "?Q x".
Next, the terms "?Q x \<equiv>\<^sup>? ?P x 0" are unified. Unfortunately, this problem falls outside the
higher-order pattern fragment (since 0 is a constant) and outside the first-order fragment.
However, the problem is first-order before lifting the bound variables:
we should be able to use ?Q to solve any goal G by setting ?Q to G.
The unifier of this file returns the expected substitution "?Q := \<lambda>x. ?P x 0" in this case.
*)
signature HIGHER_ORDER_PATTERN_VAR_UNIFICATION =
sig
  include HAS_LOGGER

  (*precondition: types of terms are unified*)
  val e_unify : Unification_Base.e_unifier
end

structure Higher_Order_Pattern_Var_Unification : HIGHER_ORDER_PATTERN_VAR_UNIFICATION =
struct

val logger = Logger.setup_new_logger Unification_Base.logger "Higher_Order_Pattern_Var_Unification"

structure Util = Unification_Util
structure Comb = Unification_Combinator
structure Norm = Envir_Normalisation
structure HOP = Higher_Order_Pattern_Unification

local
  exception FALLBACK of Pretty.T
  val form_msg = "?H b1 ... bn \<equiv>\<^sup>? t where ?H does not occur in t and bvars(t) \<subseteq> {b1,...,bn}."
  fun seq_try msg = General_Util.seq_try (FALLBACK (Pretty.str msg))
in

fun e_unify unif_theory binders ctxt (st as (s, t)) env = Seq.make (fn _ =>
  let
    val binders' = Lazy.lazy (fn _ =>
      Binders.norm_binders (Norm.norm_term_types_unif (Envir.type_env env)) binders)
    fun match st = HOP.match_type_unify (Lazy.force binders') ctxt st
    fun flip_match st = Comb.flip_unifier HOP.match_type_unify (Lazy.force binders') ctxt st
    val seq_try = seq_try "Higher-order pattern matching failed."
    val nargs = length o snd o strip_comb
    fun hop_var_match (p, t) = case strip_comb p of
        (head as Var (x, _), args) =>
          (let
            val bs = HOP.distinct_bounds_unif env args
            val t = if not (Util.occurs x env t) andalso subset (op =) (loose_bnos t, bs) then t
              else Same.commit
                (Util.norm_check {beta = true, occurs = SOME x, bounds = SOME bs} env) t
          in
            if (case t of Var (y, _) => x = y | _ => false) then NONE
            else SOME (list_comb (head, map Bound bs), t)
          end
          handle Unification_Base.PATTERN => NONE | Util.OCCURS => NONE | Util.OPEN => NONE)
      | _ => NONE
  in
    ((@{log Logger.DEBUG} ctxt (fn _ => Pretty.breaks [
        Pretty.str "Higher-order pattern variable E-unifying",
        Util.pretty_unif_problem binders ctxt st
      ] |> Pretty.block |> Pretty.string_of);
    case (hop_var_match st, hop_var_match (t, s)) of
      (SOME st, SOME (t', s')) => env
        |> (if nargs (fst st) >= nargs t' then match st else flip_match (s', t'))
        |> seq_try
    | (SOME st, _) => match st env |> seq_try
    | (_, SOME (t', s')) => flip_match (s', t') env |> seq_try
    | _ => raise FALLBACK (Pretty.str ("Terms not of the form " ^ form_msg)))
    handle FALLBACK msg => (@{log Logger.DEBUG} ctxt (fn _ => Pretty.breaks [
          msg,
          Util.pretty_call_theory_unif binders ctxt st
        ] |> Pretty.block |> Pretty.string_of);
      unif_theory binders ctxt st env))
    |> Seq.pull
  end)
end

end
