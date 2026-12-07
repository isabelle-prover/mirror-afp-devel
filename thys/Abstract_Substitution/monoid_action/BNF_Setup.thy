theory BNF_Setup
  imports
    Element_Lifting
    Sorted_Monoid_Action
  keywords "natural_functor_interpretations" :: thy_decl
begin

text \<open>Automatic locale interpretations of the BNFs: each live type argument of a BNF is
  interpreted as @{locale endomap_natural_functor}, @{locale endomap_natural_functor_conversion},
  @{locale nonempty_to_set}, @{locale singleton_to_set} and @{locale finite_to_set} under the
  qualifier @{text \<open><type>_functor\<close>} (with a numeric suffix from the second live argument
  on). This theory interprets the BNFs of @{theory Main}. Later BNFs are interpreted in the theory
  defining them if its session is registered with @{text \<open>setup natural_functor_session\<close>},
  and other BNFs on request with @{command natural_functor_interpretations}. So a BNF is
  interpreted in one theory only, and merging theories gives no duplicate interpretations.

  Nonemptiness is shown by one membership rule, taken from the datatype, from the basic
  membership rules, or from the membership rules and set equations in the theorem database, whose
  premises close by assumption, by the basic membership rules, or by the membership rules of
  nested datatypes. Every proof search is finite and uses only the first unfolding of the locale,
  so whether an interpretation succeeds does not depend on time limits. Failed interpretations are
  skipped, with a warning if @{text \<open>natural_functor_warnings\<close>} is set.\<close>

ML \<open>
local

open BNF_Util;
open BNF_Def;
open BNF_Tactics;
open BNF_FP_Def_Sugar;

in

val natural_functor_warnings =
  Attrib.setup_config_bool @{binding natural_functor_warnings} (K false)

fun bnf_name_qualified bnf =
  (case T_of_bnf bnf of
     Type (name, _) => SOME name
   | _ => NONE)

(* The sessions whose theories get automatic interpretations of their own BNFs. *)
structure Natural_Functor_Sessions = Theory_Data
(
  type T = Symtab.set
  val empty = Symtab.empty
  val merge = Symtab.merge (K true)
)

(* Set while the setup interprets the BNFs present when it runs. *)
structure Setup_Running = Theory_Data
(
  type T = bool
  val empty = false
  fun merge (b, b') = b orelse b'
)

fun theory_session thy = Long_Name.qualifier (Context.theory_long_name thy)

fun natural_functor_session thy =
  Natural_Functor_Sessions.map (Symtab.insert_set (theory_session thy)) thy

(* A BNF is interpreted automatically by the setup, or in the theory defining it if that
   theory's session is registered; BNFs merged in from imports are left to requests. *)
fun automatic bnf lthy =
  let
    val thy = Proof_Context.theory_of lthy
    val defined_here =
      (case bnf_name_qualified bnf of
         SOME name => hd (Long_Name.explode name) = Context.theory_base_name thy
       | NONE => false)
  in
    Setup_Running.get thy orelse
      defined_here andalso Symtab.defined (Natural_Functor_Sessions.get thy) (theory_session thy)
  end

fun when_automatic interpretation bnf lthy =
  if automatic bnf lthy then interpretation bnf lthy else lthy

(* Every successful (locale, type, BNF, argument) interpretation, so that a request repeats
   none. *)
structure Interpreted = Generic_Data
(
  type T = Symtab.set
  val empty = Symtab.empty
  val merge = Symtab.merge (K true)
)

fun interpretation_key locale bnf i =
  space_implode "/"
    [locale, the_default "?" (bnf_name_qualified bnf),
     Binding.long_name_of (name_of_bnf bnf), string_of_int i]

fun is_interpreted key lthy =
  Symtab.defined (Interpreted.get (Context.Proof lthy)) key

fun mark_interpreted key =
  Local_Theory.background_theory
    (Context.theory_map (Interpreted.map (Symtab.insert_set key)))

(* Unfold the locale and close every remaining goal with `tac`. Only the first unfolding is used:
   after a failure, backtracking through the alternatives of `intro_locales` takes exponential
   time. *)
fun intro_locales_then tac ctxt facts =
  DETERM (Locale.intro_locales_tac {strict = false, eager = true} ctxt facts)
  THEN ALLGOALS tac;

fun map_comp_tac bnf ctxt =
  rtac ctxt (map_comp_of_bnf bnf RS trans)
  THEN' SELECT_GOAL (unfold_thms_tac ctxt @{thms comp_def id_o o_id})
  THEN' rtac ctxt refl;

fun map_cong_tac bnf ctxt =
  rtac ctxt (map_cong0_of_bnf bnf)
  THEN_ALL_NEW (Goal.assume_rule_tac ctxt ORELSE' rtac ctxt refl);

(* The goals of a natural functor over functions: composition (with the nested map on the right),
   identity, the set of a map, and congruence. *)
fun method_base bnf = Method.Basic (fn ctxt => METHOD (
  intro_locales_then (FIRST' [
    resolve_tac ctxt (set_map_of_bnf bnf),
    SOLVED' (rtac ctxt @{thm sym} THEN' map_comp_tac bnf ctxt),
    SOLVED' (SELECT_GOAL (unfold_thms_tac ctxt @{thms id_def})
      THEN' rtac ctxt (map_ident_of_bnf bnf)),
    SOLVED' (map_cong_tac bnf ctxt)]) ctxt));

fun method_conversion bnf = Method.Basic (fn ctxt => METHOD (
  intro_locales_then (FIRST' [
    resolve_tac ctxt (set_map_of_bnf bnf),
    SOLVED' (map_comp_tac bnf ctxt),
    SOLVED' (map_cong_tac bnf ctxt),
    rtac ctxt @{thm TrueI}]) ctxt));

type functor_instance =
  {map: term, to_set: term, map': term, to_set': term, map_to: term, map_from: term};

(* The basic membership rules; they also close the premises left by other membership rules, e.g.
   the range-membership premise of function-space rules. *)
val membership_closers = @{thms rangeI UNIV_I insertI1};

fun datatype_set_intros ctxt name =
  (case fp_sugar_of ctxt name of
     NONE => []
   | SOME sugar => flat (flat (flat (#set_introssss (#fp_bnf_sugar sugar)))));

(* The datatype whose set function occurs in a goal `a \<in> to_set t`. *)
fun set_datatype goal =
  (case HOLogic.dest_Trueprop (Logic.strip_assums_concl goal) of
     Const (\<^const_name>\<open>Set.member\<close>, _) $ _ $
       (Const (_, Type (\<^type_name>\<open>fun\<close>, [Type (name, _), _])) $ _) => SOME name
   | _ => NONE)
  handle TERM _ => NONE;

(* Resolution with one of `rules`, whose premises close by assumption, by the basic membership
   rules, or by the membership rules of a nested datatype. A path enters each datatype at most
   once (`visited`), so the search is finite. *)
fun membership_rules_tac ctxt visited rules =
  resolve_tac ctxt rules THEN_ALL_NEW membership_premise_tac ctxt visited
and membership_premise_tac ctxt visited i =
  FIRST' [assume_tac ctxt, resolve_tac ctxt membership_closers,
    SUBGOAL (fn (goal, i) =>
      (case set_datatype goal of
         SOME name =>
           if member (op =) visited name then no_tac
           else membership_rules_tac ctxt (name :: visited) (datatype_set_intros ctxt name) i
       | NONE => no_tac))] i;

(* The goal `\<And>a. \<exists>b. a \<in> to_set b` by one of `rules`. *)
fun membership_tac ctxt visited rules =
  SOLVED' (rtac ctxt @{thm exI} THEN' membership_rules_tac ctxt visited rules);

(* Membership rules for BNFs without datatype membership rules, e.g. multisets. The set function
   of the goal `\<And>a. \<exists>b. a \<in> to_set b` is looked up in the theorem database: theorems
   concluding `a \<in> to_set b` serve as membership rules directly, and set equations
   `to_set t = S` as `a \<in> S \<Longrightarrow> a \<in> to_set t`. *)
val varify_types =
  Term.map_types (Term.map_atyps (fn TFree (a, S) => TVar ((a, 0), S) | T => T));

fun set_of_nonempty_goal goal =
  (case HOLogic.dest_Trueprop (Logic.strip_assums_concl goal) of
     Const (\<^const_name>\<open>Ex\<close>, _) $
       Abs (_, _, Const (\<^const_name>\<open>Set.member\<close>, _) $ _ $ set) =>
       (case strip_comb set of
          (head as Const _, args) => SOME (head, length args)
        | _ => NONE)
   | _ => NONE)
  handle TERM _ => NONE;

fun membership_rules ctxt (head as Const (name, T), arity) =
      let
        val thy = Proof_Context.theory_of ctxt;
        val args = map_index (fn (i, U) => Var (("x", i), U)) (take arity (binder_types T));
        val set = list_comb (head, args);
        val set_T = fastype_of set;
        val member =
          HOLogic.mk_Trueprop (HOLogic.mk_mem (Var (("a", 0), HOLogic.dest_setT set_T), set));
        val equation = HOLogic.mk_Trueprop (HOLogic.mk_eq (set, Var (("S", 0), set_T)));
        fun matches pattern thm = Pattern.matches thy (varify_types pattern, Thm.concl_of thm);
        (* Transferred to the current theory: database theorems may stem from theories
           unrelated to this one, whose certificates cannot be joined directly. *)
        val member_of_equation = Thm.transfer' ctxt (@{thm eqset_imp_iff} RS @{thm iffD2});
        fun rules_of thm =
          if not (exists_Const (fn (c, _) => c = name) (Thm.concl_of thm)) then []
          else if matches member thm then [thm]
          else if matches equation thm then ([thm RS member_of_equation] handle THM _ => [])
          else [];
      in
        Find_Theorems.all_facts_of ctxt
        |> maps (rules_of o #2)
        |> sort (int_ord o apply2 Thm.nprems_of)
      end
  | membership_rules _ _ = [];

(* The database is searched only when the datatype and the basic membership rules fail. *)
fun database_membership_tac ctxt visited = SUBGOAL (fn (goal, i) =>
  (case (Option.map (membership_rules ctxt) (set_of_nonempty_goal goal) handle TYPE _ => NONE) of
     SOME rules => membership_tac ctxt visited rules i
   | NONE => no_tac));

fun method_nonempty bnf = Method.Basic (fn ctxt => METHOD (
  let
    val visited = the_list (bnf_name_qualified bnf);
  in
    intro_locales_then (FIRST' [
      membership_tac ctxt visited (maps (datatype_set_intros ctxt) visited),
      membership_tac ctxt visited membership_closers,
      database_membership_tac ctxt visited]) ctxt
  end));

(* Succeeds only if the first unfolding closes every goal with the registered witnesses. *)
val method_singleton = Method.Basic (fn ctxt => METHOD (fn facts =>
  resolve_tac ctxt @{thms singleton_to_set_from_nonempty_endomap} 1
  THEN intro_locales_then (K no_tac) ctxt facts));

fun method_finite bnf =
  Option.map
    (fn set_finite => Method.Basic (fn ctxt => METHOD (
      intro_locales_then (resolve_tac ctxt set_finite) ctxt)))
    (set_finite_of_bnf bnf);

(* Interpret `locale` once per live type argument of `bnf`, with the map acting on that
   argument only. NONE method => nothing to do (e.g. no finiteness theorem). *)
fun interpret _ _ NONE _ lthy = lthy
  | interpret locale parameters (SOME method) bnf lthy =
      let
        val live = live_of_bnf bnf
        and deads = deads_of_bnf bnf;

        (* The type variables are invented in the context of each interpretation: those of an
           earlier interpretation are declared there and would stay fixed in its facts and
           witnesses. *)
        fun mk_instance i lthy : functor_instance =
          let
            val (((As, Bs), unsorted_Ds), _) = lthy
              |> mk_TFrees live
              ||>> mk_TFrees live
              ||>> mk_TFrees (length deads);
            val Ds = map2 (resort_tfree_or_tvar o Type.sort_of_atyp) deads unsorted_Ds;

            fun mk_map As Bs =
              let
                val map_all = mk_map_of_bnf Ds As Bs bnf;
                fun id A = Abs ("x", A, Bound 0);
                val args = map_index (fn (j, A) => if i = j then Bound 0 else id A) As;
              in
                Abs ("f", nth As i --> nth Bs i, list_comb (map_all, args))
              end;

            fun mk_set Ts = nth (mk_sets_of_bnf (replicate live Ds) (replicate live Ts) bnf) i;

            (* Only the selected live argument changes type; all others stay fixed. *)
            val Ts = map_index (fn (j, A) => if i = j then nth Bs j else A) As;
          in
            {map = mk_map As As, to_set = mk_set As,
             map' = mk_map Ts Ts, to_set' = mk_set Ts,
             map_to = mk_map As Ts, map_from = mk_map Ts As}
          end;

        fun interpret_one i lthy =
          let
            val key = interpretation_key locale bnf i
            val index = if i <= 1 then "" else string_of_int i
            val name = Binding.name_of (name_of_bnf bnf) ^ "_functor" ^ index
            val expression = (parameters (mk_instance (i - 1) lthy), [])
          in
            if is_interpreted key lthy then lthy
            else
              (Interpretation.isar_interpretation
                 ([(locale, ((name, true), expression))], []) lthy
               |> Proof.global_terminal_proof ((method, Position.no_range), NONE)
               |> mark_interpreted key)
              handle ERROR msg =>
                (if Config.get lthy natural_functor_warnings then
                   warning ("Skipped natural functor interpretation " ^ name ^ ":\n" ^ msg)
                 else ();
                 lthy)
          end;
      in
        fold interpret_one (1 upto live) lthy
      end;

fun interpret_functor locale =
  interpret locale (fn {map, to_set, ...} : functor_instance =>
    Expression.Named [("map", map), ("to_set", to_set)]);

fun interpret_to_set locale =
  interpret locale (fn {to_set, ...} : functor_instance =>
    Expression.Named [("to_set", to_set)]);

fun base_interpretation bnf =
  interpret_functor @{locale endomap_natural_functor} (SOME (method_base bnf)) bnf

fun conversion_interpretation bnf =
  interpret @{locale endomap_natural_functor_conversion}
    (fn {map, to_set, map', to_set', map_to, map_from} : functor_instance =>
      Expression.Named [("map", map), ("to_set", to_set),
        ("map'", map'), ("to_set'", to_set'), ("map_to", map_to), ("map_from", map_from)])
    (SOME (method_conversion bnf)) bnf

fun nonempty_interpretation bnf =
  interpret_to_set @{locale nonempty_to_set} (SOME (method_nonempty bnf)) bnf

fun singleton_interpretation bnf =
  interpret_to_set @{locale singleton_to_set} (SOME method_singleton) bnf

fun finite_interpretation bnf =
  interpret_to_set @{locale finite_to_set} (method_finite bnf) bnf

val natural_functor_setups =
  Setup_Running.put true
  #> bnf_interpretation "interpret endomap_natural_functor for BNFs"
    (when_automatic base_interpretation)
  #> bnf_interpretation "interpret endomap_natural_functor_conversion for BNFs"
    (when_automatic conversion_interpretation)
  #> fp_sugars_interpretation "interpret nonempty_to_set for datatypes"
    (fold (when_automatic nonempty_interpretation o #fp_bnf))
  #> bnf_interpretation "try nonempty_to_set for BNFs" (when_automatic nonempty_interpretation)
  #> fp_sugars_interpretation "interpret singleton_to_set for datatypes"
    (fold (when_automatic singleton_interpretation o #fp_bnf))
  #> bnf_interpretation "try singleton_to_set for BNFs" (when_automatic singleton_interpretation)
  #> bnf_interpretation "interpret finite_to_set for BNFs" (when_automatic finite_interpretation)
  #> Setup_Running.put false

fun natural_functor_interpretations names lthy =
  let
    fun interpret_type name lthy =
      (case Proof_Context.read_type_name {proper = true, strict = true} lthy name of
         Type (type_name, _) =>
           (case bnf_of lthy type_name of
              SOME bnf =>
                fold (fn interpretation => interpretation bnf)
                  [base_interpretation, conversion_interpretation, nonempty_interpretation,
                   singleton_interpretation, finite_interpretation] lthy
            | NONE => error ("No BNF for type " ^ quote type_name))
       | _ => error ("Not a type constructor: " ^ quote name))
  in fold interpret_type names lthy end

val _ =
  Outer_Syntax.local_theory \<^command_keyword>\<open>natural_functor_interpretations\<close>
    "interpret the natural functor locales for the BNFs of type constructors"
    (Scan.repeat1 Parse.type_const >> natural_functor_interpretations)

end\<close>

setup natural_functor_setups

end
