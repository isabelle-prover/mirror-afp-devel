(*  Title:      ML_Unification/higher_order_pattern_unification.ML
    Author:     Tobias Nipkow, Christine Heinzelmann, Stefan Berghofer, and
                Kevin Kappelmann TU Muenchen

Higher-Order Patterns due to Tobias Nipkow.
Proof-producing E-Unification due to Kevin Kappelmann.
Further changes by Kevin Kappelmann:
  - use weak head normal form
  - beta-reduce terms in match

See also:
Tobias Nipkow. Functional Unification of Higher-Order Patterns.
In Proceedings of the 8th IEEE Symposium Logic in Computer Science, 1993.

TODO: optimize red by special-casing it
*)
signature HIGHER_ORDER_PATTERN_UNIFICATION =
sig
  include HAS_LOGGER

  (*check for distinct bound variables with weak-head normalisation; raises PATTERN otherwise*)
  val bound_args_of : Envir.env -> term list -> int list

  (* E-matching *)
  (*precondition: types of terms are matched*)
  val gen_e_match : Unification_Base.term_type_matcher *
    Envir_Normalisation.term_type_norm * Envir_Normalisation.thm_type_norm ->
    Unification_Base.matcher -> Unification_Base.e_matcher
  val gen_match_args_match : Unification_Base.term_type_matcher *
    Envir_Normalisation.term_type_norm * Envir_Normalisation.thm_type_norm
  val gen_match_args_unify : Unification_Base.term_type_matcher *
    Envir_Normalisation.term_type_norm * Envir_Normalisation.thm_type_norm
  val e_match : Unification_Base.matcher -> Unification_Base.e_matcher
  val match : Unification_Base.matcher
  val norms_match : Unification_Base.norms
  val e_match_type_unify : Unification_Base.matcher -> Unification_Base.e_matcher
  val match_type_unify : Unification_Base.matcher
  val norms_match_type_unify : Unification_Base.norms

  (* E-unification *)
  (*precondition: types of terms are unified*)
  val e_unify : Unification_Base.unifier -> Unification_Base.e_unifier
  val unify : Unification_Base.unifier
  val norms_unify : Unification_Base.norms
end

structure Higher_Order_Pattern_Unification : HIGHER_ORDER_PATTERN_UNIFICATION =
struct

structure UBase = Unification_Base
val logger = Logger.setup_new_logger UBase.logger "Higher_Order_Pattern_Unification"

(* shared utils *)
structure Util = Unification_Util
structure Norm = Envir_Normalisation
structure TNorm = Term_Normalisation
structure Comb = Unification_Combinator

exception FALLBACK

(*check if sequence is empty or raise FALLBACK exception*)
fun seq_try sq = General_Util.seq_try FALLBACK sq

(*predicate: downto0 (is, n) <=> is = [n, n - 1, ..., 0]*)
fun downto0 ([], n) = n = ~1
  | downto0 (i :: is, n) = i = n andalso downto0 (is, n - 1)

fun mkabs (binders, is, t) =
  let fun abstract i acc =
    let val ((x, T), _) = nth binders i
    in Abs (x, T, acc) end
  in fold_rev abstract is t end

exception IDX

fun idx [] _ = raise IDX
  | idx (i :: is) j = if i = j then length is else idx is j

fun ints_of bs =
  (*collects arguments and checks if they are all distinct, bound variables*)
  let fun dest_check (Bound i) acc =
          if member (op =) acc i then raise UBase.PATTERN else i :: acc
        | dest_check _ _ = raise UBase.PATTERN
  in fold_rev dest_check bs [] end

fun bound_args_of env ts = ints_of (map (Same.commit (Norm.beta_weak_head_unif env)) ts)

fun app (s, []) = s
  | app (s, (i :: is)) = app (s $ Bound i, is)

(* matching *)

fun mapbnd f =
  let fun mpb d (Bound i) = if i < d then Bound i else Bound (f (i - d) + d)
        | mpb d (Abs (s, T, t)) = Abs (s, T, mpb (d + 1) t)
        | mpb d (u1 $ u2) = (mpb d u1) $ (mpb d u2)
        | mpb _ atom = atom
  in mpb 0 end

fun red (Abs (_, _, s)) (i :: is) js = red s is (i :: js)
  | red t [] [] = t
  | red t is jn = app (mapbnd (nth jn) t, is)

exception OPEN_TERM

fun match_bind (tenv, binders, ixn, T, is, t) =
  if null is then
    if Term.is_open t then raise OPEN_TERM else Vartab.update_new (ixn, (T, t)) tenv
  else if subset (op =) (loose_bnos t, is) then
    let val t' = if downto0 (is, length binders - 1) then t else mapbnd (idx is) t
    in Vartab.update_new (ixn, (T, mkabs (binders, is, t'))) tenv end
  else raise OPEN_TERM


(** higher-order pattern E-unification **)
fun gen_e_match (match_term_types, norm_term_types, norm_thm_types) match_theory_pattern
  match_theory_fail binders ctxt pt env =
  Seq.make (fn _ =>
  let
    val reflexive = Util.reflexive norm_term_types
    fun normp (env as Envir.Envir {tyenv, ...}) =
      Same.compose (norm_term_types tyenv) (Norm.norm_term_match env)
    val norm_pt = apfst o Same.commit o normp
    fun rigid_rigid ctxt p t env =
      Util.rigid_rigid norm_term_types (K o K I) ctxt p t env |> seq_try
    fun match binders ctxt pt (env as Envir.Envir {maxidx, tenv, tyenv}) =
      case Util.pointer_eq_match norm_term_types binders ctxt pt env of
        SOME res => res
      | NONE =>
        let
          val pt' as (p', t') = apply2 (Same.commit Term_Normalisation.beta_weak_head) pt
          (*call match_theory on failure*)
          fun handle_failure match_theory failure_msg =
            (@{log Logger.DEBUG} ctxt (fn _ => Pretty.breaks [
                Pretty.str failure_msg,
                Util.pretty_call_theory_match binders ctxt (norm_pt env pt')
              ] |> Pretty.block |> Pretty.string_of);
            match_theory binders ctxt pt' env)
        in (case pt' of
            (Abs absp, Abs abst) =>
              Util.abstract_abstract norm_term_types match binders ctxt absp abst env |> seq_try
          (*eta-expand on the fly*)
          | (Abs absp, _) =>
              Util.abstract_left norm_term_types match binders ctxt absp t' env |> seq_try
          | (_, Abs abst) =>
              Util.abstract_right norm_term_types match binders ctxt p' abst env |> seq_try
          | (Bound i, Bound j) =>
              Util.bound_bound norm_term_types binders ctxt (i, j) env |> Seq.map (pair env)
              |> seq_try
          | (Free f, Free _) => rigid_rigid ctxt f t' env
          | (Const c, Const _) => rigid_rigid ctxt c t' env
          | _ => case strip_comb p' of
              (Var (x, T), ps) =>
                let
                  val is = ints_of ps
                    handle UBase.PATTERN => ints_of (map (Same.commit TNorm.beta_weak_head) ps)
                  val env = case Envir.lookup1 tenv (x, T) of
                      NONE =>
                        ((let
                          fun bind t = match_bind (tenv, binders, x, T, is, t)
                          val tenv' = bind t' handle OPEN_TERM => (case Same.catch TNorm.beta t' of
                              SOME t'' => bind t''
                            | NONE => raise OPEN_TERM)
                          val env' = Envir.Envir {maxidx=maxidx, tenv=tenv', tyenv=tyenv}
                        in env' end)
                        handle OPEN_TERM => (@{log Logger.DEBUG} ctxt (fn _ => Pretty.block [
                              Pretty.str "Failed to match (open term) ",
                              Util.pretty_unif_problem binders ctxt (norm_pt env pt')
                            ] |> Pretty.string_of);
                          raise FALLBACK))
                    | SOME ph' =>
                        let
                          fun norm_eq norm eq eq' (p, t) = case Same.catch (Same.map norm) [p, t] of
                              SOME [p', t'] => eq (p', t')
                            | _ => eq' (p, t)
                          val eq_beta = norm_eq TNorm.beta Envir.aeconv (K false)
                          val pt = (red ph' is [], t')
                        in
                          if Envir.aeconv pt orelse norm_eq (norm_term_types tyenv)
                            (fn pt => Envir.aeconv pt orelse eq_beta pt) eq_beta pt
                          then env else raise FALLBACK
                        end
                  val thm = Binders.replace_binders binders t' |> reflexive ctxt env
                in Seq.single (env, thm) end
            | (ph, ps) =>
                let val (th, ts) = strip_comb t'
                in
                  if null ps orelse null ts then raise FALLBACK
                  else
                    (match_term_types (Binders.binder_types binders) ctxt (ph, th) env
                    |> Util.strip_comb_strip_comb norm_thm_types match binders ctxt (ph, th) (ps, ts)
                    |> seq_try)
                    handle UBase.UNIF => raise FALLBACK (*types do not match*)
                end)
          handle FALLBACK => handle_failure match_theory_fail "Higher-order pattern matching failed."
          | UBase.PATTERN => handle_failure match_theory_pattern "Terms not in pattern fragment."
        end
  in
    (@{log Logger.DEBUG} ctxt (fn _ => Pretty.block [
        Pretty.str "Higher-order pattern E-matching ",
        Util.pretty_unif_problem binders ctxt (norm_pt env pt)
      ] |> Pretty.string_of);
    match binders ctxt pt env) |> Seq.pull
  end)

(*standard higher-order pattern matching*)
val gen_match_args_match = (Util.match_term_types, K Same.same, K (K I))
val gen_match_args_unify =
  (Util.unify_term_types, Norm.norm_term_types_unif, Norm.norm_thm_types_unif)
val e_match = gen_e_match gen_match_args_match
val match = e_match Comb.fail_match Comb.fail_match
val norms_match = Util.beta_eta_short_norms_match
val e_match_type_unify = gen_e_match gen_match_args_unify
val match_type_unify = e_match_type_unify Comb.fail_match Comb.fail_match
val norms_match_type_unify = Util.beta_eta_short_norms_match_type_unify

(*unification*)
fun string_of_term ctxt env binders t =
  (map (Free o fst) binders, t)
  |> subst_bounds
  |> Same.commit (Norm.norm_term_unif env)
  |> Syntax.string_of_term ctxt

fun bname binders = fst o fst o nth binders
fun bnames binders is = map (bname binders) is |> implode_space

fun proj_fail ctxt (env, binders, F, _, is, t) reason =
  @{log Logger.DEBUG} ctxt (fn _ =>
    let
      val f = Term.string_of_vname F
      val xs = bnames binders is
      val u = string_of_term ctxt env binders t
    in
      cat_lines [
        "Cannot unify variable " ^ f ^ " (depending on bound variables [" ^ xs ^ "])",
        "with term " ^ u,
        reason ()
      ]
    end)

fun proj_fail_unif ctxt (params as (_, binders, _, _, is, t)) =
  let
    fun reason () =
      let val ys = bnames binders (subtract (op =) is (loose_bnos t))
      in "Term contains additional bound variable(s) " ^ ys end
  in proj_fail ctxt params reason end

fun ocheck_fail ctxt (F, t, binders, env) =
  @{log Logger.DEBUG} ctxt (fn _ => cat_lines [
      "Variable " ^ Term.string_of_vname F ^ " occurs in term",
      string_of_term ctxt env binders t,
      "Cannot unify!"
    ])

(*split_type ([T1,....,Tn]---> T) n = ([Tn,...,T1], T)*)
fun split_type t n =
  let fun split (T, 0, Ts) = (Ts, T)
        | split (Type ("fun", [T1, T2]), n, Ts) = split (T2, n - 1, T1 :: Ts)
        | split _ = raise Fail "split_type"
  in split (t, n, []) end

fun type_of_G (Envir.Envir {tyenv,...}) (T, n, is) =
  let val (Ts, U) = split_type (Same.commit (Norm.norm_type_unif tyenv) T) n
  in map (nth Ts) is ---> U end

fun mk_hnf (binders, is, G, js) = mkabs (binders, is, app (G, js))

fun mk_new_hnf (env, binders, is, F as (a, _), T, js) =
  let val (env', G) = Envir.genvar a (env, type_of_G env (T, length is, js))
  in Envir.update ((F, T), mk_hnf (binders, is, G, js)) env' end

(*mk_proj_list is = [ |is| - k - 1 | 0 <= k < |is| and is[k] >= 0 ]*)
fun mk_proj_list is =
  let fun mk (SOME _) (acc, j) = (j :: acc, j + 1)
        | mk NONE (acc, j) = (acc, j + 1)
  in fold_rev mk is ([], 0) |> fst end

fun proj ctxt (s, env, binders, is) =
  let
    fun trans d i = if i < d then i else idx is (i - d) + d
    fun pr (s, env, d, binders, ctxt) = (case Same.commit (Norm.beta_weak_head_unif env) s of
        Abs (a, T, t) =>
          let
            val (binder, ctxt) = Binders.fix_binder (a, T) ctxt
            val (t', env') = pr (t, env, d + 1, binder :: binders, ctxt)
          in (Abs (a, T, t'), env') end
      | t => (case strip_comb t of
          (c as Const _, ts) =>
            let val (ts', env') = prs (ts, env, d, binders, ctxt)
            in (list_comb (c, ts'), env') end
        | (f as Free _, ts) =>
            let val (ts', env') = prs (ts, env, d, binders, ctxt)
            in (list_comb (f, ts'), env') end
        | (Bound i, ts) =>
            let
              val j = trans d i
              val (ts', env') = prs (ts, env, d, binders, ctxt)
            in (list_comb (Bound j, ts'), env') end
        | (Var (F as (a, _), Fty), ts) =>
            let
              val js = bound_args_of env ts
              val js' = map (try (trans d)) js
              val ls = map_filter I js'
            in
              (*F keeps all its arguments: no projection needed*)
              if length ls = length js then (app (Var (F, Fty), ls), env)
              else
                let
                  val ks = mk_proj_list js'
                  val Hty = type_of_G env (Fty, length js, ks)
                  val (env', H) = Envir.genvar a (env, Hty)
                  val env'' = Envir.update ((F, Fty), mk_hnf (binders, js, H, ks)) env'
                in (app (H, ls), env'') end
            end
        | _  => raise UBase.PATTERN))
    and prs (s :: ss, env, d, binders, ctxt) =
          let
            val (s', env1) = pr (s, env, d, binders, ctxt)
            val (ss', env2) = prs (ss, env1, d, binders, ctxt)
          in (s' :: ss', env2) end
      | prs ([], env, _, _, _) = ([], env)
  in
    if downto0 (is, length binders - 1) then (s, env)
    else pr (s, env, 0, binders, ctxt)
  end

(*mk_ff_list (is, js) = [ |is| - k - 1 | 0 <= k < |is| and is[k] = js[k] ]*)
fun mk_ff_list (is,js) =
    let fun mk ([], [], _) = []
          | mk (i :: is, j :: js, k) =
              if i = j then k :: mk (is, js, k - 1)
              else mk (is, js, k - 1)
          | mk _ = raise Fail "mk_ff_list"
    in mk (is, js, length is - 1) end;

fun app_free_normedT (Envir.Envir {tyenv,...}) binders n T is =
  list_comb (Var (n, T), map (Binders.nth_binder_data binders) is)
  |> Same.commit (Norm.norm_term_types_unif tyenv)

fun flexflex1 unify_types ctxt (env, binders, F, Fty, Fty', is, js) =
  let val env = if is = js then env else
    let
      val env' = unify_types ctxt (Fty, Fty') env
      val ks = mk_ff_list (is, js)
    in mk_new_hnf (env', binders, is, F, Fty, ks) end
  in (env, app_free_normedT env binders F Fty' js |> UBase.reflexive_term ctxt) end

fun flexflex2 ctxt (env, binders, F, Fty, is, G, Gty, js) =
  let
    val thm = app_free_normedT env binders G Gty js |> UBase.reflexive_term ctxt
    fun ff (F, Fty, is, G as (a, _), Gty, js) =
      if subset (op =) (js, is) then
        let
          val t = mkabs (binders, is, app (Var (G, Gty), map (idx is) js))
          val env' = Envir.update ((F, Fty), t) env
        in (env', thm) end
      else
        let
          val ks = inter (op =) js is
          val Hty = type_of_G env (Fty, length is, map (idx is) ks)
          val (env', H) = Envir.genvar a (env, Hty)
          fun lam is = mkabs (binders, is, app (H, map (idx is) ks))
          val env'' = Envir.update ((F, Fty), lam is) env'
            |> Envir.update ((G, Gty), lam js)
        in (env'', thm) end
  in
    if is_less (Term_Ord.indexname_ord (G, F)) then ff (F, Fty, is, G, Gty, js)
    else ff (G, Gty, js, F, Fty, is)
  end

fun flexrigid norm_term_types ctxt (params as (env, binders, F, Fty, is, t)) =
  let val t = Same.commit (Util.norm_check {beta = true, occurs = SOME F, bounds = NONE} env) t
    handle Util.OCCURS => (ocheck_fail ctxt (F, t, binders, env); raise FALLBACK)
  in
    let
      val (u, env') = proj ctxt (t, env, binders, is)
      val env'' = Envir.update ((F, Fty), mkabs (binders, is, u)) env'
      val thm = Binders.replace_binders binders t
        |> Same.commit (norm_term_types (Envir.type_env env''))
        |> UBase.reflexive_term ctxt
    in (env'', thm) end
    handle IDX => (proj_fail_unif ctxt params; raise OPEN_TERM)
  end

(** higher-order pattern E-unification **)
fun gen_e_unify unify_types unify_theory_pattern unify_theory_fail binders ctxt st env =
  Seq.make (fn _ =>
  let
    val norm_type = Norm.norm_type_unif
    val norm_term_types = Norm.norm_term_types norm_type
    val norm_thm_types = Norm.norm_thm_types norm_type
    val norm_st = apply2 o Same.commit o Norm.norm_term_unif
    fun unif binders ctxt st env =
      case Util.pointer_eq_unif norm_term_types binders ctxt st env of
        SOME res => res
      | NONE =>
      let
        val st' as (s', t') = apply2 (Same.commit (Norm.beta_weak_head_unif env)) st
        fun rigid_rigid ctxt t n env =
          Util.rigid_rigid norm_term_types (K o K I) ctxt t n env |> seq_try
        (*call unify_theory on failure*)
        fun handle_failure unify_theory failure_msg = (@{log Logger.DEBUG} ctxt (fn _ =>
            Pretty.breaks [
              Pretty.str failure_msg,
              Util.pretty_call_theory_unif binders ctxt st'
            ] |> Pretty.block |> Pretty.string_of);
          (*Note: st' is already normalised*)
          unify_theory binders ctxt st' env)
      in (case st' of
          (Abs abss, Abs abst) =>
            Util.abstract_abstract norm_term_types unif binders ctxt abss abst env |> seq_try
        (*eta-expand on the fly*)
        | (Abs abss, _) =>
            Util.abstract_left norm_term_types unif binders ctxt abss t' env |> seq_try
        | (_, Abs abst) =>
            Util.abstract_right norm_term_types unif binders ctxt s' abst env |> seq_try
        | (Bound i, Bound j) =>
            Util.bound_bound norm_term_types binders ctxt (i, j) env |> Seq.map (pair env)
            |> seq_try
        | (Free f, Free _) => rigid_rigid ctxt f t' env
        | (Const c, Const _) => rigid_rigid ctxt c t' env
        (*case distinctions on head term*)
        | _ => case apply2 strip_comb st' of
            ((Var (F, Fty), ss), (Var (G, Gty), ts)) => Seq.single
              (if F = G then
                flexflex1 unify_types ctxt
                  (env, binders, F, Fty, Gty, bound_args_of env ss, bound_args_of env ts)
                handle UBase.UNIF => raise FALLBACK (*types do not unify*)
              else flexflex2 ctxt
                (env, binders, F, Fty, bound_args_of env ss, G, Gty, bound_args_of env ts))
          | ((Var (F, Fty), ss), _) =>
              (flexrigid norm_term_types ctxt (env, binders, F, Fty, bound_args_of env ss, t')
                |> Seq.single
              handle OPEN_TERM => raise FALLBACK)
          | (_, (Var (F, Fty), ts)) =>
              (flexrigid norm_term_types ctxt (env, binders, F, Fty, bound_args_of env ts, s')
                |> Seq.single
              handle OPEN_TERM => raise FALLBACK)
          | ((sh, ss), (th, ts)) => if null ss orelse null ts then raise FALLBACK
              else (Util.unify_term_types (Binders.binder_types binders) ctxt (sh, th) env
                |> Util.strip_comb_strip_comb norm_thm_types unif binders ctxt (sh, th) (ss, ts)
                |> seq_try)
                handle UBase.UNIF => raise FALLBACK (*types do not unify*))
        handle FALLBACK =>
          handle_failure unify_theory_fail "Higher-order pattern unification failed."
        | UBase.PATTERN => handle_failure unify_theory_pattern "Terms not in pattern fragment."
      end
  in
    (@{log Logger.DEBUG} ctxt (fn _ => Pretty.block [
        Pretty.str "Higher-order pattern E-unifying ",
        Util.pretty_unif_problem binders ctxt (norm_st env st)
      ] |> Pretty.string_of);
    unif binders ctxt st env) |> Seq.pull
  end)

(*standard higher-order pattern unification*)
val e_unify = gen_e_unify Util.unify_types
val unify = e_unify Comb.fail_unify Comb.fail_unify
val norms_unify = Util.beta_eta_short_norms_unif

end
