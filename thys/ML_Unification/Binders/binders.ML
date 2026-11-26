(*  Title:      ML_Unification/binders.ML
    Author:     Kevin Kappelmann

Binders with De Bruijn indexing.

When we traverse abstractions, e.g. in unification algorithms, we store a binder as
((name, typ), fresh Free variable). The fresh free variable can be used as a replacement for
the corresponding bound variable, e.g. when one has to create a reflexivity theorem for the
binder.
*)
signature BINDERS =
sig
  type 'a binder = (string * typ) * 'a
  type 'a binders = ('a binder) list
  (*add_binders bs1 bs2 adds binders bs1 to binders bs2*)
  val add_binders : 'a binders -> 'a binders -> 'a binders
  (*creates free variables fresh wrt. the free variables declared in the context*)
  val fix_binders : (string * typ) list -> Proof.context -> term binders * Proof.context
  val fix_binder : (string * typ) -> Proof.context -> term binder * Proof.context
  (*returns types of binders*)
  val binder_types : 'a binders -> typ list
  (*returns free variable corresponding to the given binder*)
  val nth_binder_data : 'a binders -> int -> 'a
  (*replaces all binders by their corresponding free variable in the given term*)
  val replace_binders_same : term binders -> term Same.operation
  val replace_binders : term binders -> term -> term
  (*replaces all free variables that correspond to a binder by their binder*)
  val replace_frees_same : term binders -> term Same.operation
  val replace_frees : term binders -> term -> term
  (*normalises types and associated free variables*)
  val norm_binders_same : Term_Normalisation.term_norm -> term binders Same.operation
  val norm_binders : Term_Normalisation.term_norm -> term binders -> term binders
end

structure Binders : BINDERS =
struct

type 'a binder = (string * typ) * 'a
type 'a binders = ('a binder) list

fun add_binders binders1 binders2 = binders1 @ binders2

fun fix_binders nTs ctxt =
  Variable.set_body true ctxt
  |> Variable.variant_fixes (map fst nTs)
  |>> map2 (fn (n, T) => fn n' => ((n, T), Free (n', T))) nTs
  ||> Variable.restore_body ctxt

val fix_binder = yield_singleton fix_binders

fun binder_types binders = map (snd o fst) binders

fun nth_binder_data binders = snd o nth binders

fun replace_binders_same binders = Term.subst_bounds_same (map snd binders) 0
fun replace_binders binders = Same.commit (replace_binders_same binders)

fun replace_frees_same [] = Same.same
  | replace_frees_same binders =
  let
    fun term lev (Abs (a, T, t)) = Abs (a, T, term (lev + 1) t)
      | term lev (t $ u) = (term lev t $ Same.commit (term lev) u
          handle Same.SAME => t $ term lev u)
      | term lev (v as Free _) = (case find_index (fn (_, u) => v aconv u) binders of
          ~1 => raise Same.SAME
        | i => Bound (i + lev))
      | term _ _ = raise Same.SAME
  in term 0 end
fun replace_frees binders = Same.commit (replace_frees_same binders)

fun norm_binders_same norm = Same.map (fn ((n, _), t) =>
  let val t' = norm t in ((n, snd (dest_Free t')), t') end)
fun norm_binders norm = Same.commit (norm_binders_same norm)

end
