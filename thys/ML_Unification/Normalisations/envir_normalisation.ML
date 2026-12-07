(*  Title:      ML_Unification/envir_normalisation.ML
    Author:     Kevin Kappelmann

Normalisations with respect to an environment.
*)
signature ENVIR_NORMALISATION =
sig
  (* types *)
  type type_norm = Type.tyenv -> typ Same.operation
  val norm_type_match : type_norm
  val norm_type_unif : type_norm

  (* terms *)
  type term_type_norm = Type.tyenv -> Term_Normalisation.term_norm
  val norm_term_types : type_norm -> term_type_norm
  val norm_term_types_match : term_type_norm
  val norm_term_types_unif : term_type_norm

  type term_norm = Envir.env -> Term_Normalisation.term_norm
  val term_type_norm_of_term_norm : term_norm -> term_type_norm
  val term_norm_of_term_type_norm : term_type_norm -> term_norm

  datatype inst_mode = No_Inst | Match_Inst of type_norm option | Unif_Inst
  datatype pending = Leave | Instantiate
  datatype reduction = No_Reduction | Deref_Head | Weak_Head_Beta of pending | Head_Beta of pending
    | Beta | Eta_Short | Beta_Eta_Short
  (*only use if also doing reductions*)
  val gen_norm_term_types : type_norm -> reduction -> term_type_norm
  val gen_norm_term : type_norm -> inst_mode -> reduction -> term_norm

  val gen_norm_term_match : type_norm -> type_norm option -> reduction -> term_norm
  val norm_term_match : term_norm
  val beta_norm_term_match : term_norm

  val gen_norm_term_unif : reduction -> term_norm
  val norm_term_unif : term_norm
  val beta_norm_term_unif : term_norm
  val beta_weak_head_unif : term_norm

  (* theorems *)
  type thm_norm = Proof.context -> Envir.env -> thm -> thm
  type thm_type_norm = Proof.context -> Type.tyenv -> thm -> thm
  val thm_norm_of_thm_type_norm : thm_type_norm -> thm_norm

  val norm_thm_types : type_norm -> thm_type_norm
  val norm_thm_types_match : thm_type_norm
  val norm_thm_types_unif : thm_type_norm
  val norm_thm : type_norm -> term_norm -> thm_norm
  val norm_thm_match : thm_norm
  val norm_thm_unif : thm_norm
  (*beta-reduces at instantiated positions*)
  val beta_norm_thm : type_norm -> term_norm -> thm_norm
  val beta_norm_thm_match : thm_norm
  val beta_norm_thm_unif : thm_norm

end

structure Envir_Normalisation : ENVIR_NORMALISATION =
struct

(* types *)
type type_norm = Type.tyenv -> typ Same.operation

val norm_type_match = Envir.subst_type_same
val norm_type_unif = Envir.norm_type_same

(* terms *)
type term_type_norm = Type.tyenv -> Term_Normalisation.term_norm
fun norm_term_types norm_type tyenv =
  if Vartab.is_empty tyenv then Same.same else Term.map_types_same (norm_type tyenv)

val norm_term_types_match = norm_term_types norm_type_match
val norm_term_types_unif = norm_term_types norm_type_unif

type term_norm = Envir.env -> Term_Normalisation.term_norm
fun term_type_norm_of_term_norm norm tyenv =
  norm (Envir.Envir {maxidx = ~1, tenv = Vartab.empty, tyenv = tyenv})
fun term_norm_of_term_type_norm norm = norm o Envir.type_env

datatype inst_mode = No_Inst | Match_Inst of type_norm option | Unif_Inst
datatype pending = Leave | Instantiate
datatype reduction = No_Reduction | Deref_Head | Weak_Head_Beta of pending | Head_Beta of pending
  | Beta | Eta_Short | Beta_Eta_Short

local
  type policy = {normT: typ Same.operation, lookup: indexname * typ -> term option, idle: bool}

  fun rebuild_comb original f x =
    let val (g, y) = Term.dest_comb original
    in if pointer_eq (f, g) andalso pointer_eq (x, y) then original else f $ x end

  fun rebuild_abs eta original (a, T, t) U u =
    let fun rebuild () = if pointer_eq (T, U) andalso pointer_eq (t, u) then original
      else Abs (a, U, u)
    in case u of
        f $ Bound 0 => if eta andalso not (Term.is_dependent f) then incr_boundvars ~1 f
          else rebuild ()
      | _ => rebuild ()
    end

  fun map_aterm_typ_same normT (Const (a, T)) = Const (a, normT T)
    | map_aterm_typ_same normT (Free (a, T)) = Free (a, normT T)
    | map_aterm_typ_same normT (Var (a, T)) = Var (a, normT T)
    | map_aterm_typ_same _ _ = raise Same.SAME

  fun changed t u = if pointer_eq (t, u) then raise Same.SAME else u

  fun map_comb_same left right f x =
    left f $ Same.commit right x handle Same.SAME => f $ right x

  fun map_abs_same normT norm_body (a, T, body) =
    Abs (a, normT T, Same.commit norm_body body)
    handle Same.SAME => Abs (a, T, norm_body body)

  fun whole input_policy match_replacement_policy no_types eta beta_redex_norm_opt =
    let
      fun rigid_head (f $ _) = rigid_head f
        | rigid_head (Var _) = false
        | rigid_head (Abs _) = false
        | rigid_head _ = true
      val eta_short_same = if eta then Term_Normalisation.eta_short else Same.same
      fun mk_norm (p as {normT, lookup, idle}) match_replacement_norm =
        let
          val norm_aterm_typ_same = if no_types then Same.same else map_aterm_typ_same normT
          val beta_redex_norm_opt = Option.map (fn norm => norm p) beta_redex_norm_opt
          fun norm t = case t of
              Var v => (case lookup v of
                SOME u => (case match_replacement_norm of
                    NONE => Same.commit norm u
                  | SOME norm_replacement => changed t (Same.commit norm_replacement u))
              | NONE => norm_aterm_typ_same t)
            | (f as Abs (_, _, b)) $ x => (case beta_redex_norm_opt of
                  NONE => map_comb_same norm norm f x
                | SOME beta_redex_norm => (case b of
                    Bound 0 => Same.commit norm x
                  | Bound i => Bound (i - 1)
                  | _ $ _ => beta_redex_norm t
                  | Abs _ => beta_redex_norm t
                  | _ => Same.commit norm b))
            | f $ x => (case beta_redex_norm_opt of
                  NONE => map_comb_same norm norm f x
                | SOME beta_redex_norm => (if rigid_head f then rigid
                    else Same.function_eq pointer_eq beta_redex_norm) t)
            | Abs (b as (a, T, body)) => if eta
                then changed t (rebuild_abs true t b (Same.commit normT T) (Same.commit norm body))
                else if no_types then Abs (a, T, norm body)
                else map_abs_same normT norm b
            | _ => norm_aterm_typ_same t
          and rigid (f $ x) = map_comb_same rigid norm f x
            | rigid t = norm_aterm_typ_same t
        in case (idle, beta_redex_norm_opt) of
            (true, NONE) => eta_short_same
          | (true, SOME beta_redex_norm) => (fn t => (if Term.could_beta_contract t
              then Same.function_eq pointer_eq beta_redex_norm else eta_short_same) t)
          | _ => norm
        end
    in mk_norm input_policy (Option.map (fn p => mk_norm p NONE) match_replacement_policy) end

  fun instantiate_unif normT lookup t =
    let
      (* An alias chain cannot revisit a variable before the first branch. *)
      val branching = Unsynchronized.ref false
      val cache = Unsynchronized.ref Vartab.empty
      fun assigned xi u = if not (!branching) then Same.commit inst u
        else case Vartab.lookup (!cache) xi of
            SOME result => result
          | NONE => let val result = Same.commit inst u
              in Unsynchronized.change cache (Vartab.update (xi, result)); result end
      and inst (Var (v as (xi, T))) = (case lookup v of
            NONE => Var (xi, normT T) | SOME u => assigned xi u)
        | inst (Abs b) = map_abs_same normT inst b
        | inst (f $ x) = (branching := true; map_comb_same inst inst f x)
        | inst t = map_aterm_typ_same normT t
    in inst t end

  fun match_only no_types normT lookup {normT = norm_targetT, idle,...} =
    let
      val norm_replaced = if idle then changed
        else let val norm_replacement_types = Same.commit (Term.map_types_same norm_targetT)
        in fn t => fn u => changed t (norm_replacement_types u) end
      fun subst (Const (a, T)) = Const (a, normT T)
        | subst (Free (a, T)) = Free (a, normT T)
        | subst (t as Var (v as (xi, T))) = (case lookup v of
            SOME u => norm_replaced t u | NONE => Var (xi, normT T))
        | subst (Bound _) = raise Same.SAME
        | subst (Abs b) = map_abs_same normT subst b
        | subst (f $ x) = map_comb_same subst subst f x
    in
      if no_types then Term.map_aterms_same (fn t as Var v => (case lookup v of
          SOME u => changed t u | NONE => raise Same.SAME)
        | _ => raise Same.SAME)
      else subst
    end

  fun deref_head replacement_policy =
    let fun deref policy (f $ x) = deref policy f $ x
          | deref p (t as Var v) = (case #lookup p v of
              SOME u => changed t (Same.commit (deref replacement_policy) u)
            | NONE => map_aterm_typ_same (#normT p) t)
          | deref p t = map_aterm_typ_same (#normT p) t
    in deref end

  (*level stores an output binder depth, base is the output depth before entries were pushed*)
  type 'a suspension = policy * 'a * term
  type 'a head = 'a suspension * (term * 'a suspension) list
  datatype entry =
      Arg of context suspension *
        ((int * term) option * (int * context head) option) Unsynchronized.ref
    | Level of int
    | Parameter of int
    | Delayed of int * entry Lazy.lazy
  withtype context = {base: int, count: int, rank: int, entries: entry list}

  fun rank (Arg ((_, c, _), _)) = #rank c
    | rank (Level _) = 0
    | rank (Parameter k) = k
    | rank (Delayed (k, _)) = k
  fun entry_at entries i =
    let fun get (Delayed (_, a)) = get (Lazy.force a) | get a = a
    in get (nth entries i) end
  fun raw d = {base = d, count = 0, rank = 0, entries = []}
  fun push e {base, count, rank = k, entries} =
    {base = base, count = count + 1, rank = Int.max (rank e, k), entries = e :: entries}
  fun context_under_abs d (c as {base, count,...}) =
    if count = 0 andalso base = d then raw (d + 1) else push (Level d) c

  fun mk_norm_with_policy reduction replacement_policy =
    let
      val full = reduction = Beta orelse reduction = Beta_Eta_Short
      val skip_pending_inst = reduction = Weak_Head_Beta Leave orelse reduction = Head_Beta Leave
      fun argument s = Arg (s, Unsynchronized.ref (NONE, NONE))
      fun cached d previous save compute =
        let fun fresh () = let val u = compute () in save (SOME (d, u)); u end
        in case previous of SOME (k, u) => if k = d then u else fresh () | NONE => fresh () end
      fun force read d (arg, cache) = cached d (fst (!cache))
        (fn v => cache := (v, snd (!cache))) (fn () => read d arg)
      fun resolve_bound d {base, count, entries,...} t i on_arg on_index =
        let fun index j = on_index (if i = j then t else Bound j)
        in
          if i >= count then index (i - count + d - base)
          else case entry_at entries i of
              Level l => index (d - 1 - l)
            | Arg sm => on_arg sm
            | _ => raise Fail "unbound head parameter"
        end
      fun subst_head_parameter k actual =
        let
          val arg = argument actual
          val new_rank = Int.max (k - 1, rank arg)
          fun delay f = Delayed (new_rank, Lazy.lazy f)
          fun subst (s as (_, {entries = Parameter j :: _,...}, Bound 0)) = if j = k then actual else s
            | subst (s as (p, {base, count, rank = n, entries}, t)) = if n < k then s
                else (p, {base = base, count = count, rank = new_rank, entries = map replace entries}, t)
          and replace e = if rank e < k then e
            else case e of
              Parameter _ => arg
            | Arg (s, _) => delay (fn () => argument (subst s))
            | Delayed (_, a) => delay (fn () => replace (Lazy.force a))
            | Level _ => e
        in subst end
      fun weak_head_spine d (s as (p, c as {count, entries,...}, t)) stack = case t of
          f $ x => weak_head_spine d (p, c, f) ((t, (p, c, x)) :: stack)
        | Abs (_, _, body) => (case stack of
              [] => (s, [])
            | (_, x) :: more => (case body of
                Bound 0 => weak_head_spine d x more
              | (f as Var _) $ Bound 0 => weak_head_spine d (p, c, f) stack
              | (f as Free _) $ Bound 0 => weak_head_spine d (p, c, f) stack
              | (f as Const _) $ Bound 0 => weak_head_spine d (p, c, f) stack
              | _ => weak_head_spine d (p, push (argument x) c, body) more))
        | Var v => (case #lookup p v of
            NONE => (s, stack)
          | SOME u => weak_head_spine d (replacement_policy, raw d, u) stack)
        | Bound i => if i >= count then (s, stack)
            else (case entry_at entries i of Arg a => apply_bound d a stack | _ => (s, stack))
        | _ => (s, stack)
      and apply_bound _ (s as (_, _, Free _), _) stack = (s, stack)
        | apply_bound _ (s as (_, _, Const _), _) stack = (s, stack)
        | apply_bound d (s as (_, _, Bound _), _) stack = weak_head_spine d s stack
        | apply_bound d (s as (_, _, Abs (_, _, Bound 0)), _) stack = weak_head_spine d s stack
        | apply_bound d (s, _) [] = weak_head_spine d s []
        | apply_bound d (s as (p, c, _), cache) ((original, x) :: more) =
            let
              val k = #rank c + 1
              val (h, args) = cached d (snd (!cache)) (fn v => cache := (fst (!cache), v)) (fn () =>
                let val param = (p, push (Parameter k) (raw d), Bound 0)
                in weak_head_spine d s [(original, param)] end)
              val subst = subst_head_parameter k x
            in weak_head_spine d (subst h) (fold_rev (fn (t, u) => cons (t, subst u)) args more) end
      fun term_of_suspension d (p, c as {base, count,...}, t) =
        if count = 0 andalso (skip_pending_inst orelse #idle p)
        then if base = d then t else incr_boundvars (d - base) t
        else case t of
            Bound i => resolve_bound d c t i (force term_of_suspension d) I
          | f $ x => rebuild_comb t (term_of_suspension d (p, c, f)) (term_of_suspension d (p, c, x))
          | Abs (b as (_, T, body)) => rebuild_abs false t b
              (if skip_pending_inst then T else Same.commit (#normT p) T)
              (term_of_suspension (d + 1) (p, context_under_abs d c, body))
          | Var v => if skip_pending_inst then t else (case #lookup p v of
              NONE => Same.commit (map_aterm_typ_same (#normT p)) t
            | SOME u => term_of_suspension d (replacement_policy, raw d, u))
          | _ => if skip_pending_inst then t else Same.commit (map_aterm_typ_same (#normT p)) t
      fun norm d s = let val (h as (p, c, t), args) = weak_head_spine d s []
        in case t of
            Abs (b as (_, T, body)) => (case reduction of
                Weak_Head_Beta _ => term_of_suspension d h
              | _ => rebuild_abs (reduction = Beta_Eta_Short) t b (Same.commit (#normT p) T)
                  (norm_subterm (d + 1) (p, context_under_abs d c, body)))
          | Bound i =>
              resolve_bound d c t i (fn _ => raise Fail "unresolved head argument") (spine d args)
          | _ => spine d args (Same.commit (map_aterm_typ_same (#normT p)) t)
        end
      and norm_subterm d (s as (_, c, t)) = (case t of
          Bound i => if full then resolve_bound d c t i (force norm_subterm d) I else norm d s
        | _ => norm d s)
      and spine d stack h =
        let val term_of_arg = if full then norm_subterm d else term_of_suspension d
        in fold (fn (original, s) => fn f => rebuild_comb original f (term_of_arg s)) stack h end
    in fn p => fn t => norm 0 (p, raw 0, t) end

  exception Head_Redex

  fun general_norm_term norm_input_types inst reduction (env as Envir.Envir {tyenv, tenv,...}) =
    let
      val no_types = Vartab.is_empty tyenv
      val no_terms = Vartab.is_empty tenv orelse (case inst of No_Inst => true | _ => false)
      fun mk_normT f = if no_types then Same.same else f tyenv
      val normT = mk_normT norm_input_types
      val lookup = if no_terms then K NONE else (case inst of
          Unif_Inst => if no_types then Envir.lookup1 tenv else Envir.lookup env
        | _ => Envir.lookup1 tenv)
      val empty = no_terms andalso no_types
      val input_policy = {normT = normT, lookup = lookup, idle = empty}
      val match_replacement_policy = if no_terms then NONE else (case inst of
          Match_Inst norm_replacement_types => SOME
            {normT = (case norm_replacement_types of NONE => Same.same | SOME f => mk_normT f),
            lookup = K NONE, idle = no_types orelse is_none norm_replacement_types}
        | _ => NONE)
      val replacement_policy = the_default input_policy match_replacement_policy
      val norm_with_policy = mk_norm_with_policy reduction replacement_policy
      val norm_head = Same.function_eq pointer_eq (norm_with_policy input_policy)
      val norm_whole = whole input_policy match_replacement_policy no_types
      val norm_head_no_pending_inst = if no_types then K norm_head
        else fn under =>
          let fun head _ (Abs _ $ _) = raise Head_Redex
                | head p (f $ x) = (case head p f of Abs _ => raise Head_Redex | g => g $ x)
                | head p (t as Var v) = (case #lookup p v of
                    NONE => map_aterm_typ_same (#normT p) t
                  | SOME u => changed t (Same.commit (head replacement_policy) u))
                | head _ (Abs _) = if under then raise Head_Redex else raise Same.SAME
                | head p t = map_aterm_typ_same (#normT p) t
          in fn t => head input_policy t handle Head_Redex => norm_head t end
    in case reduction of
        No_Reduction => if empty then Same.same
          else if no_terms then Term.map_types_same normT
          else (case match_replacement_policy of
              SOME p => match_only no_types normT lookup p
            | NONE => instantiate_unif normT lookup)
      | Deref_Head => if empty then Same.same else deref_head replacement_policy input_policy
      | Eta_Short => if empty then Term_Normalisation.eta_short else norm_whole true NONE
      | Weak_Head_Beta Leave => norm_head_no_pending_inst false
      | Head_Beta Leave => norm_head_no_pending_inst true
      | Weak_Head_Beta Instantiate => norm_head
      | Head_Beta Instantiate => norm_head
      | Beta => norm_whole false (SOME norm_with_policy)
      | Beta_Eta_Short => norm_whole true (SOME norm_with_policy)
    end

  fun head_only norm_input_types inst below pending general_norm
    (env as Envir.Envir {tenv, tyenv,...}) =
    let
      val no_types = Vartab.is_empty tyenv
      val no_terms = Vartab.is_empty tenv orelse (case inst of No_Inst => true | _ => false)
    in
      if (below andalso not no_types)
        orelse (pending = Instantiate andalso not (no_types andalso no_terms))
      then general_norm env
      else
        let
          val normT = if no_types then Same.same else norm_input_types tyenv
          val (lookup, replacement_normT, reduce) = case inst of
              No_Inst => (K NONE, normT, true)
            | Unif_Inst => (if no_types then Envir.lookup1 tenv else Envir.lookup env, normT, true)
            | Match_Inst norm_replacement_types => (Envir.lookup1 tenv,
                (case norm_replacement_types of
                  SOME f => if no_types then Same.same else f tyenv
                | NONE => Same.same),
                false)
          fun beta lookup normT under x body =
            if reduce then Same.commit (norm lookup normT under) (subst_bound (x, body))
            else raise Head_Redex
          and norm lookup normT under (t as Var v) = (case lookup v of
                NONE => map_aterm_typ_same normT t
              | SOME u => case inst of
                  Match_Inst _ => changed t (Same.commit (norm (K NONE) replacement_normT under) u)
                | _ => Same.commit (norm lookup normT under) u)
            | norm lookup normT true (Abs (a, T, b)) = Abs (a, T, norm lookup normT true b)
            | norm lookup normT under (Abs (_, _, body) $ x) = beta lookup normT under x body
            | norm lookup normT under (f $ x) = (case norm lookup normT false f of
                Abs (_, _, body) => beta lookup normT under x body
              | f' => f' $ x)
            | norm _ normT _ t = map_aterm_typ_same normT t
        in fn t => norm lookup normT below t handle Head_Redex => general_norm env t end
    end
in
fun gen_norm_term norm_input_types inst reduction =
  let val general_norm = general_norm_term norm_input_types inst reduction
  in case reduction of
      Weak_Head_Beta p => head_only norm_input_types inst false p general_norm
    | Head_Beta p => head_only norm_input_types inst true p general_norm
    | _ => general_norm
  end
end

fun gen_norm_term_match norm_input_types = gen_norm_term norm_input_types o Match_Inst
val norm_term_match = gen_norm_term_match norm_type_match NONE No_Reduction
val beta_norm_term_match = gen_norm_term_match norm_type_match NONE Beta

val gen_norm_term_unif = gen_norm_term norm_type_unif Unif_Inst
val norm_term_unif = gen_norm_term_unif No_Reduction
val beta_norm_term_unif = gen_norm_term_unif Beta
val beta_weak_head_unif = gen_norm_term (K Same.same) Unif_Inst (Weak_Head_Beta Leave)

fun gen_norm_term_types norm_type = term_type_norm_of_term_norm o gen_norm_term norm_type No_Inst

type thm_norm = Proof.context -> Envir.env -> thm -> thm
type thm_type_norm = Proof.context -> Type.tyenv -> thm -> thm
fun thm_norm_of_thm_type_norm norm ctxt = norm ctxt o Envir.type_env

(** theorems **)

(*collect and normalise TVars of a term; omits unchanged TVars*)
fun collect_norm_types norm_type ctxt tyenv t =
  let
    val norm_type = norm_type tyenv
    fun prep_type_entry x = SOME (x, Thm.ctyp_of ctxt (norm_type (TVar x)))
      handle Same.SAME => NONE
  in Term.add_tvars t [] |> map_filter prep_type_entry |> TVars.make end

(*collect and normalise Vars of a term; omits Vars that are unchanged up to their type*)
fun collect_norm_terms norm_type norm_term ctxt (env as Envir.Envir {tyenv,...}) t =
  let
    val norm_type = Same.commit (norm_type tyenv)
    val norm_term = norm_term env
    fun prep_term_entry (x as (n, T)) =
      let
        val x' = (n, norm_type T)
        val t' = norm_term (Var x)
      in if t' = Var x' then NONE else SOME (x', Thm.cterm_of ctxt t') end
      handle Same.SAME => NONE
  in Term.add_vars t [] |> map_filter prep_term_entry |> Vars.make end

(*normalise types of a theorem*)
fun norm_thm_types norm_type ctxt tyenv thm =
  if Vartab.is_empty tyenv then thm
  else let
    val prop = Thm.full_prop_of thm
    val type_inst = collect_norm_types norm_type ctxt tyenv prop
    val inst = (type_inst, Vars.empty)
  in Thm.instantiate inst thm end

val norm_thm_types_match = norm_thm_types norm_type_match
val norm_thm_types_unif = norm_thm_types norm_type_unif

(*normalise a theorem*)
fun gen_norm_thm instantiate norm_types norm_terms ctxt (env as Envir.Envir {tenv, tyenv,...}) thm =
  if Envir.is_empty env then thm
  else
    let
      val prop = Thm.full_prop_of thm
      val type_inst = if Vartab.is_empty tyenv then TVars.empty
        else collect_norm_types norm_types ctxt tyenv prop
      val term_inst = if Vartab.is_empty tenv then Vars.empty
        else collect_norm_terms norm_types norm_terms ctxt env prop
    in instantiate (type_inst, term_inst) thm end

val norm_thm = gen_norm_thm Thm.instantiate
val norm_thm_match = norm_thm norm_type_match norm_term_match
val norm_thm_unif = norm_thm norm_type_unif norm_term_unif
val beta_norm_thm = gen_norm_thm Thm.instantiate_beta
val beta_norm_thm_match = beta_norm_thm norm_type_match beta_norm_term_match
val beta_norm_thm_unif = beta_norm_thm norm_type_unif beta_norm_term_unif

end
