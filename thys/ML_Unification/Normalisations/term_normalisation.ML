(*  Title: ML_Unification/term_normalisation.ML
    Author: Kevin Kappelmann

Term normalisations.
*)
signature TERM_NORMALISATION =
sig
  type term_norm = term Same.operation
  val beta : term_norm
  val beta_head : term_norm
  val beta_weak_head : term_norm
  val eta_short : term_norm
  val beta_eta_short : term_norm
  val dummy_var : term
  val dummy_vars : term_norm
end

structure Term_Normalisation : TERM_NORMALISATION =
struct

type term_norm = term Same.operation

val beta = Envir.norm_term_same Envir.init
val beta_head =
  let fun norm (Abs (a, T, body)) = Abs (a, T, norm body)
    | norm (Abs (_, _, body) $ t) = Same.commit norm (subst_bound (t, body))
    | norm (f $ t) = (case norm f of
        Abs (_, _, body) => Same.commit norm (subst_bound (t, body))
      | nf => nf $ t)
    | norm _ = raise Same.SAME
  in norm end
val beta_weak_head =
  let fun norm (Abs (_, _, body) $ t) = Same.commit norm (subst_bound (t, body))
    | norm (f $ t) = (case norm f of
        Abs (_, _, body) => Same.commit norm (subst_bound (t, body))
      | nf => nf $ t)
    | norm _ = raise Same.SAME
  in norm end

local (*copied from envir.ML*)
fun decr_same lev (Bound i) = if i >= lev then Bound (i - 1) else raise Same.SAME
  | decr_same lev (Abs (a, T, body)) = Abs (a, T, decr_same (lev + 1) body)
  | decr_same lev (t $ u) =
      (decr_same lev t $ Same.commit (decr_same lev) u
        handle Same.SAME => t $ decr_same lev u)
  | decr_same _ _ = raise Same.SAME
fun eta_same (Abs (a, T, body)) =
    ((case eta_same body of
        body' as (f $ Bound 0) =>
          if Term.is_dependent f then Abs (a, T, body')
          else Same.commit (decr_same 0) f
     | body' => Abs (a, T, body')) handle Same.SAME =>
        (case body of
          f $ Bound 0 =>
            if Term.is_dependent f then raise Same.SAME
            else Same.commit (decr_same 0) f
        | _ => raise Same.SAME))
  | eta_same (t $ u) =
      (eta_same t $ Same.commit eta_same u
        handle Same.SAME => t $ eta_same u)
  | eta_same _ = raise Same.SAME
in
fun eta_short t = (if Term.could_eta_contract t then eta_same else Same.same) t
end

val beta_eta_short =
  let
    fun contract (f $ Bound 0) = if Term.is_dependent f then raise Same.SAME
          else incr_boundvars ~1 f
      | contract _ = raise Same.SAME
    fun norm (Abs (a, T, body)) = (case Same.catch norm body of
          SOME body => (contract body handle Same.SAME => Abs (a, T, body))
        | NONE => contract body)
      | norm (Abs (_, _, body) $ t) = Same.commit norm (subst_bound (t, body))
      | norm (f $ t) = (case Same.catch norm f of
          SOME (Abs (_, _, body)) => Same.commit norm (subst_bound (t, body))
        | SOME f => f $ Same.commit norm t
        | NONE => f $ norm t)
      | norm _ = raise Same.SAME
  in norm end

val dummy_var = Var (("____dummy", 0), dummyT)
val dummy_vars = Term.map_aterms_same (fn v as Var _ =>
    if v = dummy_var then raise Same.SAME else dummy_var
  | _ => raise Same.SAME)

end

