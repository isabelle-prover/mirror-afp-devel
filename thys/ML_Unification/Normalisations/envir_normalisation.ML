(*  Title:      ML_Unification/envir_normalisation.ML
    Author:     Kevin Kappelmann

Normalisations with respect to an environment. Adapted and generalised from envir.ML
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
  type term_norm = Envir.env -> Term_Normalisation.term_norm
  val term_type_norm_of_term_norm : term_norm -> term_type_norm

  val norm_term_types_match : term_type_norm
  val norm_term_types_unif : term_type_norm

  (*Match_Inst argument normalises types of instantiated terms*)
  datatype inst_mode = No_Inst | Match_Inst of term_type_norm | Unif_Inst
  (*scope of normalisation: everywhere, head and abstraction bodies, head*)
  datatype scope = Full | Head | Weak_Head
  (*eta-contraction is only complete for scope Full*)
  type norm_config = {norm_type : type_norm, inst : inst_mode, beta : bool, eta : bool,
    scope : scope}
  val gen_norm_term : norm_config -> term_norm

  val gen_norm_term_match : bool * bool -> term_norm
  val norm_term_match : term_norm
  val beta_norm_term_match : term_norm
  val eta_short_norm_term_match : term_norm
  val beta_eta_short_norm_term_match : term_norm

  val gen_norm_term_match_type_unify : bool * bool -> term_norm

  val gen_norm_term_unif : bool * bool -> term_norm
  val norm_term_unif : term_norm
  val beta_norm_term_unif : term_norm
  val eta_short_norm_term_unif : term_norm
  val beta_eta_short_norm_term_unif : term_norm
  val beta_head_unif : term_norm
  val beta_weak_head_unif : term_norm

  (*normalises types and terms without instantiating term variables*)
  val gen_norm_term_types : type_norm -> bool * bool -> term_norm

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

type term_norm = Envir.env -> Term_Normalisation.term_norm
fun term_type_norm_of_term_norm norm tyenv =
  norm (Envir.Envir {maxidx = ~1, tenv = Vartab.empty, tyenv = tyenv})

val norm_term_types_match = norm_term_types norm_type_match
val norm_term_types_unif = norm_term_types norm_type_unif

datatype inst_mode = No_Inst | Match_Inst of term_type_norm | Unif_Inst
datatype scope = Full | Head | Weak_Head

type norm_config = {norm_type : type_norm, inst : inst_mode, beta : bool, eta : bool,
  scope : scope}

fun gen_norm_term {norm_type, inst, beta, eta, scope} (envir as Envir.Envir {tenv, tyenv, ...})
  : term Same.operation =
  if not beta andalso not eta andalso Vartab.is_empty tyenv
    andalso (case inst of No_Inst => true | _ => Vartab.is_empty tenv)
  then Same.same
  else let
    val types = not (Vartab.is_empty tyenv)
    val normT = if types then norm_type tyenv else Same.same
    val full = scope = Full
    val norm_no_inst = (case scope of
        Full => (case (beta, eta) of
            (false, false) => Same.same
          | (true, false) => Term_Normalisation.beta
          | (false, true) => Term_Normalisation.eta_short
          | (true, true) => Term_Normalisation.beta_eta_short)
      | Head => if beta then Term_Normalisation.beta_head else Same.same
      | Weak_Head => if beta then Term_Normalisation.beta_weak_head else Same.same)
    (*matching in head scopes instantiates arguments eagerly such that beta-reducts consist of
      instantiated terms only and need no further instantiation*)
    val match_head = not full andalso (case inst of Match_Inst _ => true | _ => false)
    val inst_only = if match_head then gen_norm_term
        {norm_type = norm_type, inst = inst, beta = false, eta = false, scope = Full} envir
      else Same.same
    val norm_reduct_inst = full orelse match_head
    val lookup = if types then Envir.lookup envir else Envir.lookup1 tenv
    fun value norm v = (case inst of
        No_Inst => NONE
      | Match_Inst norm_value_types => Envir.lookup1 tenv v
          |> Option.map (Same.commit (norm_value_types tyenv) #> Same.commit norm_no_inst)
      | Unif_Inst => lookup v |> Option.map (Same.commit norm))
    fun norm (Const (a, T)) = Const (a, normT T)
      | norm (Free (a, T)) = Free (a, normT T)
      | norm (Var (v as (xi, T))) = (case value norm v of
          SOME u => u
        | NONE => Var (xi, normT T))
      | norm (t as Abs (a, T, body)) = if scope = Weak_Head then inst_only t else
          let
            val (T', same_T) = Same.commit_id normT T
            val (body', same_body) = Same.commit_id norm body
          in
            (case body' of
              f $ Bound 0 => if eta andalso not (Term.is_dependent f) then incr_boundvars ~1 f
                else if same_T andalso same_body then raise Same.SAME else Abs (a, T', body')
            | _ => if same_T andalso same_body then raise Same.SAME else Abs (a, T', body'))
          end
      | norm ((f as Abs (_, _, body)) $ t) = if beta then Same.commit norm (subst_bound (t, body))
          else norm_app f t
      | norm (f $ t) = norm_app f t
      | norm _ = raise Same.SAME
    and norm_arg t = if full then norm t else inst_only t
    and norm_app f t =
      (case Same.catch norm f of
        SOME (nf as Abs (_, _, body)) => if beta
          then Same.commit (if norm_reduct_inst then norm_no_inst else norm)
            (subst_bound (Same.commit norm_arg t, body))
          else nf $ Same.commit norm_arg t
      | SOME nf => nf $ Same.commit norm_arg t
      | NONE => f $ norm_arg t)
  in norm end

fun gen_norm_term_match (beta, eta) = gen_norm_term {norm_type = norm_type_match,
  inst = Match_Inst (K Same.same), beta = beta, eta = eta, scope = Full}
val norm_term_match = gen_norm_term_match (false, false)
val beta_norm_term_match = gen_norm_term_match (true, false)
val eta_short_norm_term_match = gen_norm_term_match (false, true)
val beta_eta_short_norm_term_match = gen_norm_term_match (true, true)

fun gen_norm_term_match_type_unify (beta, eta) = gen_norm_term {norm_type = norm_type_unif,
  inst = Match_Inst norm_term_types_unif, beta = beta, eta = eta, scope = Full}

fun gen_norm_term_unif (beta, eta) = gen_norm_term
  {norm_type = norm_type_unif, inst = Unif_Inst, beta = beta, eta = eta, scope = Full}
val norm_term_unif = gen_norm_term_unif (false, false)
val beta_norm_term_unif = gen_norm_term_unif (true, false)
val eta_short_norm_term_unif = gen_norm_term_unif (false, true)
val beta_eta_short_norm_term_unif = gen_norm_term_unif (true, true)
val beta_head_unif = gen_norm_term
  {norm_type = K Same.same, inst = Unif_Inst, beta = true, eta = false, scope = Head}
val beta_weak_head_unif = gen_norm_term
  {norm_type = K Same.same, inst = Unif_Inst, beta = true, eta = false, scope = Weak_Head}

fun gen_norm_term_types norm_type (beta, eta) = gen_norm_term
  {norm_type = norm_type, inst = No_Inst, beta = beta, eta = eta, scope = Full}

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
