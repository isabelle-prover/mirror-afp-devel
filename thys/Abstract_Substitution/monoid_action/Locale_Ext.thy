theory Locale_Ext
  imports Pure
  keywords
    "locale_ext" :: thy_decl_block and
    "sublocale_ext" "interpretation_ext" :: thy_goal and
    "via"
begin

text \<open>\<open>locale_ext\<close>, \<open>sublocale_ext\<close> and \<open>interpretation_ext\<close> extend \<open>locale\<close>, \<open>sublocale\<close> and
  \<open>interpretation\<close> with an optional \<open>via [registered] A\<^sub>1, \<dots>, A\<^sub>n\<close> clause that fills in omitted
  parameters (positional or \<open>where\<close>) from shared locale instances (the \<^emph>\<open>anchors\<close>). Without \<open>via\<close>,
  they behave like the standard commands; with \<open>via\<close>, positional arguments, \<open>rewrites\<close>, and
  \<open>defines\<close> (for \<open>sublocale_ext\<close>) are supported as in the standard commands.

  Each anchor \<open>q: L\<close> names a unique instance of \<open>L\<close> in a source context and matches it against an
  instance of \<open>L\<close> in each target locale (under \<open>q'\<close> if written \<open>q: L \<mapsto> q': L\<close>, otherwise under
  \<open>q\<close>, or the unique instance of \<open>L\<close>). Each target parameter at a position of the matched instance
  inherits the term at that position in the source instance.

  Source context of the anchors:
  \<^item> \<open>sublocale_ext\<close>, and \<open>interpretation_ext\<close> inside a locale: the enclosing locale by default,
    or the registrations with \<open>via registered\<close>.
  \<^item> \<open>locale_ext\<close>: the first import, for all later imports (or the registrations with
    \<open>via registered\<close>).
  \<^item> \<open>interpretation_ext\<close> outside a locale (at theory level or in an unnamed context), and
    \<open>via registered\<close> anywhere: the registered instances under each target's qualifier, matching
    schematic variables to same-named \<open>for\<close> variables.

  A target parameter is resolved in order by its own instantiation (positional or \<open>where\<close>), the
  anchors, and a same-named fixed variable of the source context (enclosing locale parameters or
  \<open>context fixes\<close>; \<open>for\<close> variables require an explicit instantiation, as in \<open>locale\<close>). Imports
  under the same qualifier share anchored bindings by parameter name, while explicit instantiations
  stay local to their own import.

  An instance of the enclosing locale that holds for every type, because no parameter of the locale
  fixes its type, gives its terms at the type variable of the name the instance was declared with.
  If the locale fixes a type variable of that name with a smaller sort, in a parameter or in
  another instance, the instance is taken at that type variable.\<close>

ML \<open>
signature LOCALE_EXT =
sig
  type anchor =
    (string list * (xstring * Position.T)) * (string list * (xstring * Position.T)) option
  type via = Position.T option * anchor list
  val report: bool Config.T
  val dependency_table: theory -> (string * morphism) list Symtab.table
  val instances: theory -> (string * morphism) list Symtab.table -> string * morphism ->
    (string list * string * term list) list
  val locale_ext_cmd: binding -> Bundle.xname list -> Expression.expression -> via ->
    Element.context list -> theory -> string * local_theory
  val sublocale_ext_cmd: via -> Expression.expression -> string Interpretation.defines ->
    local_theory -> Proof.state
  val interpretation_ext_cmd: via -> Expression.expression -> local_theory -> Proof.state
end;

structure Locale_Ext: LOCALE_EXT =
struct

(*a line per import: how many of its parameters are inherited, taken by name and given*)
val report = Attrib.setup_config_bool \<^binding>\<open>locale_ext_report\<close> (K true);


(* instances *)

(*importing locale ~> (imported locale, morphism), in the order in which the roundup in locale.ML
  visits them: the imports of a locale header from first to last, then later sublocales in their
  order. A header records its imports from last to first and before the name of its locale, whose
  serial thus separates them from later sublocales*)
fun dependency_table thy =
  let
    val space = Locale.locale_space thy;
    fun roundup_order target (deps : Locale.locale_dependency list) =
      let
        val declared = #serial (Name_Space.the_entry space target);
        val (header, later) = List.partition (fn {serial, ...} => serial < declared) deps;
      in map (fn {source, morphism, ...} => (source, morphism)) (rev header @ later) end;
  in
    fold_rev (fn dep as {target, ...} => Symtab.cons_list (target, dep))
      (Locale.dest_dependencies [] thy) Symtab.empty
    |> Symtab.map roundup_order
  end;

(*the qualifiers of a morphism as one path of names: a qualifier that is a long name, as in
  sublocale a.b: L, counts as its parts*)
fun qualifiers morph = maps (Long_Name.explode o #1) (Morphism.binding_prefix morph);

(*the instances reachable from (loc, morph) as (qualifiers, locale, terms): the walk of the
  roundup in locale.ML without activation and without mixins, which skips an instance that a
  visited one subsumes. The walk enters only the locales that keep holds for*)
fun instances' thy deps keep (loc, morph) =
  let
    fun add (name, m) (seen, acc) =
      let val ts = Locale.instance_of thy name m in
        if exists (fn us => Pattern.matchess thy (us, ts)) (Symtab.lookup_list seen name)
        then (seen, acc)
        else
          fold (fn (dep, m') => keep dep ? add (dep, m' $> m)) (Symtab.lookup_list deps name)
            (Symtab.cons_list (name, ts) seen,
              (qualifiers m, name, ts) :: acc)
      end;
  in rev (#2 (add (loc, morph) (Symtab.empty, []))) end;

fun instances thy deps = instances' thy deps (K true);

(*the locales from which one of names is reachable. A walk that enters only these finds the
  instances of the named locales that the full walk finds, in the same order: a locale it leaves
  out reaches none of them, and an instance is only compared with those of its own locale*)
fun reaching deps names =
  let
    val importing =
      Symtab.fold (fn (name, ds) => fold (fn (dep, _) => Symtab.cons_list (dep, name)) ds) deps
        Symtab.empty;
    fun up name set =
      if Symtab.defined set name then set
      else fold up (Symtab.lookup_list importing name) (Symtab.insert_set name set);
  in fold up names Symtab.empty end;


(* anchors *)

type anchor =
  (string list * (xstring * Position.T)) * (string list * (xstring * Position.T)) option;

(*the via clause: the position of registered, if given, and the anchors*)
type via = Position.T option * anchor list;

val strip = Term.map_types (K dummyT);

(*equal as instance terms: up to the types, which inference settles, and up to eta, as the
  locale package compares instances*)
fun same_instance t u = Envir.beta_eta_contract (strip t) aconv Envir.beta_eta_contract (strip u);
val schematic = exists (Term.exists_subterm is_Var);
(*a type constraint written in the term; parsing also adds constraints that only record positions*)
fun constrained t =
  Term.exists_subterm
    (fn Const ("_type_constraint_", Type ("fun", [T, _])) => not (Term_Position.detect_positionT T)
      | _ => false) t;

(*without eta contraction, which would print terms that differ by eta alike*)
fun print_term ctxt t =
  Syntax.string_of_term (Config.put Syntax_Trans.eta_contract false ctxt) t
    handle ERROR _ => ML_Syntax.print_term t;

fun print_anchor ctxt (qs, name) =
  (if null qs then "" else space_implode "." qs ^ ": ") ^ Locale.extern ctxt name;

fun print_mapped_anchor ctxt ((qs, name), target) =
  print_anchor ctxt (qs, name) ^
    (case target of NONE => "" | SOME qs' => " \<mapsto> " ^ print_anchor ctxt (qs', name));

(*the qualifiers and locale of the anchor, and the qualifiers of its instance in the inheriting
  locales if given*)
fun check_anchor ctxt ((qs, raw_name), raw_target) =
  let
    val name = Locale.check ctxt raw_name;
    val target =
      raw_target |> Option.map (fn (qs', raw_name') =>
        if Locale.check ctxt raw_name' = name then qs'
        else error ("Anchor " ^ print_anchor ctxt (qs, name) ^ " mapped to another locale"));
  in ((qs, name), target) end;

(*the instances of a locale that can be anchors: those without schematic variables*)
fun anchor_instances name = filter (fn (_, name', ts) => name' = name andalso not (schematic ts));

fun located ctxt name qss =
  if null qss then ""
  else
    " (" ^ Locale.extern ctxt name ^ " is under: " ^
      commas (map (fn qs => if null qs then "no qualifier" else space_implode "." qs) qss) ^ ")";

fun find_instance ctxt place insts (qs, name) =
  (case filter (fn (qs', _, _) => qs' = qs) (anchor_instances name insts) of
    [] => NONE
  | [(_, _, ts)] => SOME ts
  | _ => error ("Several instances " ^ print_anchor ctxt (qs, name) ^ " in " ^ place));

fun the_instance ctxt place insts (anchor as (_, name)) =
  (case find_instance ctxt place insts anchor of
    SOME ts => ts
  | NONE =>
      error ("No instance " ^ print_anchor ctxt anchor ^ " in " ^ place ^
        located ctxt name (map #1 (anchor_instances name insts))));

(*the instance an anchor stands for in an inheriting locale: the one under the given qualifiers,
  else the one under the anchor's qualifiers, else the only one of the locale*)
fun target_instance ctxt place insts ((qs, name), target) =
  (case target of
    SOME qs' => find_instance ctxt place insts (qs', name)
  | NONE =>
      (case find_instance ctxt place insts (qs, name) of
        SOME ts => SOME ts
      | NONE =>
          (case anchor_instances name insts of
            [] => NONE
          | [(_, _, ts)] => SOME ts
          | several =>
              error ("Several instances of " ^ Locale.extern ctxt name ^ " in " ^ place ^
                located ctxt name (map #1 several) ^ ", none under the qualifiers of " ^
                print_anchor ctxt (qs, name) ^ "; name one with " ^
                print_anchor ctxt (qs, name) ^ " \<mapsto> q: " ^ Locale.extern ctxt name))));

(*the registered instances without schematic variables of the anchors' locales, by locale; a
  schematic variable named like a for variable is that variable*)
fun registered_instances ctxt fors anchors =
  let
    val thy = Proof_Context.theory_of ctxt;
    val read_for =
      Term.map_aterms (fn t as Var ((x, _), T) => if member (op =) fors x then Free (x, T) else t
        | t => t);
    fun registered name =
      Locale.registrations_of (Context.Proof ctxt) name
      |> map (fn (_, morph) =>
        (qualifiers morph, map read_for (Locale.instance_of thy name morph)))
      |> filter_out (schematic o #2);
  in map (fn name => (name, registered name)) (distinct (op =) (map (#2 o #1) anchors)) end;

(*the instance of the anchor registered under the qualifier*)
fun the_registration ctxt registered qual (qs, name) =
  let
    val path = (if qual = "" then [] else Long_Name.explode qual) @ qs;
    val insts = the_default [] (AList.lookup (op =) registered name);
    val place = "the registrations under " ^ quote qual;
  in
    (case
      insts |> filter (fn (qs', _) => qs' = path) |> map #2
      |> distinct (eq_list (op aconv)) of
      [ts] => ts
    | [] =>
        error ("No instance " ^ print_anchor ctxt (qs, name) ^ " in " ^ place ^
          located ctxt name (distinct (op =) (map #1 insts)))
    | _ => error ("Several instances " ^ print_anchor ctxt (qs, name) ^ " in " ^ place))
  end;

(*the terms the anchors give the parameters of target, each with the index of its anchor in the
  via clause and the anchor it comes from: a parameter standing at a position of the instance an
  anchor stands for among the instances of target gets the term at that position of the context's
  instance, which lookup gives; also the anchors used*)
fun anchor_bindings ctxt target_insts lookup target anchors =
  let
    val params = map (#1 o #1) (Locale.params_of (Proof_Context.theory_of ctxt) target);
    val place = Locale.extern ctxt target;
    fun bind (i, anchor as (context_anchor, _)) (env, used) =
      (case target_instance ctxt place target_insts anchor of
        NONE => (env, used)
      | SOME ts =>
          let
            val source = "the anchor " ^ print_mapped_anchor ctxt anchor;
            fun add (Free (x, _), u) env =
                  if member (op =) params x then (x, ((u, i), source)) :: env else env
              | add _ env = env;
          in (fold add (ts ~~ lookup context_anchor) env, anchor :: used) end);
  in fold bind (map_index I anchors) ([], []) end;

(*one binding by parameter name; a name that gets two different terms is an error*)
fun merge_bindings ctxt bindings =
  fold (fn (x, ((u, i), source)) => fn env =>
    (case AList.lookup (op =) env x of
      NONE => (x, ((u, i), source)) :: env
    | SOME ((u', _), source') =>
        if same_instance u u' then env
        else
          error (cat_lines ["Different terms for parameter " ^ quote x ^ ":",
            "  " ^ print_term ctxt u' ^ "  from " ^ source',
            "  " ^ print_term ctxt u ^ "  from " ^ source])))
    bindings [] |> rev;


(* types of inherited terms *)

(*the terms of the locale a sublocale is declared in keep their types, which the locale fixes; the
  schematic type variables of an instance for every type become the type variables of the same
  names that the instance was declared with, of the sort that the locale gives the name, in the
  terms of its instances or else in the context, if that sort is smaller: then the instance is
  taken at the type variable of the locale*)
fun locale_types ctxt insts =
  let
    val thy = Proof_Context.theory_of ctxt;
    val fixed =
      Symtab.build (insts |> fold (fn (_, _, ts) =>
        (fold o Term.fold_types o Term.fold_atyps) (fn TFree v => Symtab.update v | _ => I) ts));
    fun fixed_sort a =
      (case Symtab.lookup fixed a of
        NONE => Variable.def_sort ctxt (a, ~1)
      | some => some);
    fun sort_of a S =
      (case fixed_sort a of
        SOME S' => if Sign.subsort thy (S', S) then S' else S
      | NONE => S);
    fun free ((a, i), S) =
      let val a' = if i = 0 then a else a ^ string_of_int i
      in TFree (a', sort_of a' S) end;
  in K (Term.map_types (Term.map_atyps (fn TVar v => free v | T => T))) end;

(*the terms of registrations keep their types, with the schematic type variables as type
  inference parameters from offset on*)
fun flexible offset = Term.map_types (Type_Infer.paramify_vars o Logic.incr_tvar offset);

(*the terms of the first import of locale_ext keep their types: the type variables of its locale,
  which import_morphism renames apart, become the type inference parameters the expression gives
  its first import, schematic ones new parameters from offset on, and those of the pairs and the
  for variables stay*)
fun import_types offset =
  Term.map_types (Term.map_atyps
    (fn T as TFree (a, S) =>
          if Name.is_internal a then Type_Infer.param 0 (Name.dest_internal a, S) else T
      | T => T)) o
  flexible offset;


(* sources of the anchors *)

(*where the anchors of an import are found and how their terms enter the expression: lookup gives
  the terms of an anchor for the qualifier of the import, and export prepares a term for the
  expression with the type inference parameters from offset on*)
type source = {lookup: string -> string list * string -> term list, export: int -> term -> term};

(*the instances reachable from an instance of the context, the same for every import; export may
  depend on them*)
fun context_source ctxt deps inst export : source =
  let val insts = instances (Proof_Context.theory_of ctxt) deps inst
  in {lookup = K (the_instance ctxt "the context" insts), export = export insts} end;

(*the registrations under the qualifier of each import*)
fun registered_source ctxt fors anchors : source =
  {lookup = the_registration ctxt (registered_instances ctxt fors anchors), export = flexible};


(* imports *)

(*the for variables read as the expression reads them*)
fun read_fixes ctxt raw_fixes = #1 (fold_map Proof_Context.read_var raw_fixes ctxt);

(*the pair as parsed for the expression and as checked for comparisons*)
fun read_pair ctxt (x, s) =
  let val t = Syntax.parse_term ctxt s
  in (x, (t, Syntax.check_term ctxt t)) end;

fun inst_pairs _ _ (Expression.Named pairs) = pairs
  | inst_pairs ctxt target (Expression.Positional args) =
      let
        val thy = Proof_Context.theory_of ctxt;
        val params = map (#1 o #1) (Locale.params_of thy target);
        val d = length params - length args;
      in
        if d < 0 then
          error ("More arguments than parameters in instantiation of locale " ^
            quote (Locale.markup_name ctxt target))
        else
          (params ~~ (args @ replicate d NONE))
          |> map_filter (fn (p, SOME t) => SOME (p, t) | (_, NONE) => NONE)
      end;

(*an import as written: its locale, prefix, instantiation as pairs and rewrites*)
type stated =
  {target: string, prefix: string * bool, pairs: (string * string) list,
    rewrites: (Attrib.binding * string) list};

fun check_import ctxt ((xname, pos), (prefix, (inst, rewrites))) : stated =
  let val target = Locale.check ctxt (xname, pos) in
    {target = target, prefix = prefix, pairs = inst_pairs ctxt target inst, rewrites = rewrites}
  end;

(*an instance of the expression: its locale, prefix and pairs*)
type instance = string * ((string * bool) * (string * term) list);

(*an anchor checked: its qualifiers and locale, and the qualifiers in the inheriting locales*)
type checked_anchor = (string list * string) * string list option;

(*an inheriting import: the import as written, the terms the anchors give its parameters, each
  with the index of its anchor and the anchor it comes from, and the anchors it has*)
type import =
  {stated: stated, anchored: (string * ((term * int) * string)) list, used: checked_anchor list};

fun prepare_import ctxt walk lookup anchors (stated as {target, prefix, ...} : stated) : import =
  let
    val (anchored, used) = anchor_bindings ctxt (walk target) (lookup (#1 prefix)) target anchors;
  in {stated = stated, anchored = anchored, used = used} end;

fun qualifier ({stated = {prefix = (qual, _), ...}, ...} : import) = qual;

fun check_anchors_used kind ctxt anchors (imports : import list) =
  anchors |> List.app (fn anchor =>
    if exists (fn {used, ...} => member (op =) used anchor) imports then ()
    else
      error (kind ^ ": no inheriting locale has an instance " ^ print_mapped_anchor ctxt anchor));

(*the terms that the anchors give the imports under one qualifier, shared by parameter name; export
  prepares each with the type inference parameters from the offset of its anchor on. Also the
  anchored terms as they are, for the redundancy warning. The where pairs of an import stay its
  own*)
fun binding_of ctxt export offset (members : import list) =
  let val anchored = merge_bindings ctxt (maps #anchored members) in
    (map (fn (x, ((u, i), _)) => (x, export (offset i) u)) anchored,
      map (fn (x, ((u, _), _)) => (x, u)) anchored)
  end;

(*the bindings by qualifier. Each anchor has its own type inference parameters under each
  qualifier, after those of the expression, the base, and of the anchors before: the terms of one
  anchor keep the types they share, and those of different anchors are linked only through the
  parameters of the imports, as the expression links its pairs*)
fun group_bindings ctxt export base n_anchors (imports : import list) =
  let
    val quals = distinct (op =) (map qualifier imports);
    val stride =
      1 + fold (fn {anchored, ...} =>
        fold (fn (_, ((u, _), _)) => fn i => Int.max (i, Term.maxidx_of_term u)) anchored)
        imports ~1;
    fun offset k i = base + stride * (k * n_anchors + i);
    fun members qual = filter (fn import => qualifier import = qual) imports;
  in
    quals |> map_index (fn (k, qual) => (qual, binding_of ctxt export (offset k) (members qual)))
  end;

(*the parameters of target without a pair of its own (own): those the anchors give, those
  same-named fixed names give, and those nothing gives. An anchor that gives a parameter the
  same-named fixed name leaves it to that name: the expression has it as a parameter, as in
  locale*)
fun parameter_sources thy is_fixed target own shared =
  let
    val params = map (#1 o #1) (Locale.params_of thy target);
    fun by_name_term x (Free (y, _)) = x = y andalso is_fixed x
      | by_name_term _ _ = false;
    val inherited =
      filter (fn (x, u) =>
        member (op =) params x andalso not (member (op =) own x) andalso not (by_name_term x u))
        shared;
    val (by_name, unbound) =
      params
      |> filter_out (member (op =) own)
      |> filter_out (AList.defined (op =) inherited)
      |> List.partition is_fixed;
  in (inherited, by_name, unbound) end;

fun unbound_check kind ctxt strict target unbound =
  if strict andalso not (null unbound) then
    error (kind ^ " " ^ Locale.extern ctxt target ^
      ": neither the anchors nor the context give " ^ commas_quote unbound)
  else ();

(*a pair given explicitly that the anchors or a same-named fixed name give anyway; a type
  constraint or a term that differs by eta makes a pair informative*)
fun redundancy_warning ctxt is_fixed target explicit anchored =
  let
    val redundant =
      explicit |> filter (fn (x, (t0, t)) =>
        not (constrained t0) andalso
          (case AList.lookup (op =) anchored x of
            SOME u => same_instance t u
          | NONE => is_fixed x andalso same_instance t (Free (x, dummyT))))
      |> map #1;
  in
    if null redundant then ()
    else
      warning (Locale.extern ctxt target ^
        ": the anchors or the context give these as given: " ^ commas redundant)
  end;

fun report_line ctxt target pairs inherited by_name unbound =
  Locale.extern ctxt target ^ ": " ^
    string_of_int (length inherited) ^ " inherited, " ^
    string_of_int (length by_name) ^ " by name, " ^
    string_of_int (length pairs) ^ " given" ^
    (if null unbound then "" else "; new: " ^ commas unbound);

(*an instance to read: its locale and prefix, its pairs as written, the terms it is given
  otherwise, and the anchored terms of its qualifier, which the redundancy warning compares with
  its pairs*)
type entry =
  {target: string, prefix: string * bool, written: (string * string) list,
    given: (string * term) list, anchored: (string * term) list};

(*an instance as an entry with nothing to read*)
fun made_entry ((target, (prefix, pairs)) : instance) : entry =
  {target = target, prefix = prefix, written = [], given = pairs, anchored = []};

(*the report line and the instance to read*)
fun finish kind ctxt is_fixed strict (shared, anchored)
    ({stated = {target, prefix, pairs, ...}, ...} : import) =
  let
    val (inherited, by_name, unbound) =
      parameter_sources (Proof_Context.theory_of ctxt) is_fixed target (map #1 pairs) shared;
    val _ = unbound_check kind ctxt strict target unbound;
  in
    (report_line ctxt target pairs inherited by_name unbound,
      {target = target, prefix = prefix, written = pairs, given = inherited, anchored = anchored})
  end;

(*the inheriting instances to read: the source gives the anchors' terms for each import; base: the
  number of instances of the expression; is_fixed: the names that same-named parameters match, the
  fixed variables of the context but not the for variables, which a parameter only takes from a
  pair (left open, it clashes with a same-named for variable); strict: a parameter left over is an
  error, else it becomes a parameter of the new locale. Imports under the same qualifier share the
  anchored terms by parameter name*)
fun prepare_instances kind ctxt deps (source : source) base is_fixed strict anchors
    (stated : stated list) =
  let
    val thy = Proof_Context.theory_of ctxt;
    (*only the instances of the anchors' locales are looked up*)
    val keep = Symtab.defined (reaching deps (map (#2 o #1) anchors));
    val walks =
      distinct (op =) (map #target stated)
      |> map (fn target => (target, instances' thy deps keep (target, Morphism.identity)));
    fun walk target = the (AList.lookup (op =) walks target);
    val imports = map (prepare_import ctxt walk (#lookup source) anchors) stated;
    val _ = check_anchors_used kind ctxt anchors imports;
    val bindings = group_bindings ctxt (#export source) base (length anchors) imports;
    fun binding import = the (AList.lookup (op =) bindings (qualifier import));
  in map (fn import => finish kind ctxt is_fixed strict (binding import) import) imports end;

fun expression_instance ((target, (prefix, pairs)) : instance) eqns =
  (target, (prefix, (Expression.Named pairs, eqns)));


(* reading in the context of the instances *)

(*the morphism of the i-th instance of an expression given by parsed terms, as
  Expression.inst_morphism (not exported) makes it: the terms checked against the types of the
  parameters, whose type variables are the type inference parameters of index i, as
  Expression.prep_full_context_statement (not exported) gives them the i-th instance; also the
  context that declares the terms*)
fun instance_morphism ctxt i (loc, (qual, mandatory)) given =
  let
    val thy = Proof_Context.theory_of ctxt;
    val params = map #1 (Locale.params_of thy loc);
    val parm_types = map #2 params;
    val type_parms = fold Term.add_tfreesT parm_types [];
    val parm_types' =
      parm_types |> map (Logic.varifyT_global #>
        Term.map_type_tvar (fn ((x, _), S) => TVar ((x, i), S)) #> Type_Infer.paramify_vars);
    val type_parms' = fold Term.add_tvarsT parm_types' [];
    val insts =
      map (fn (x, _) => the_default (Free (x, dummyT)) (AList.lookup (op =) given x)) params;
    val checked =
      (map (Logic.mk_type o TVar) type_parms' @ map2 Type.constraint parm_types' insts)
      |> Syntax.check_terms (Config.put Type_Infer.object_logic false ctxt);
    val (type_parms'', insts') = chop (length type_parms') checked;
    val ctxt' = fold Proof_Context.augment checked ctxt;
    val certT = Thm.trim_context_ctyp o Thm.ctyp_of ctxt';
    val cert = Thm.trim_context_cterm o Thm.cterm_of ctxt';
    val instT =
      TFrees.build
        (fold2 (fn v => fn T => not (TFree v = T) ? TFrees.add (v, T))
          type_parms (map Logic.dest_type type_parms''));
    val inst =
      Frees.build
        (fold2 (fn v => fn t => not (Free v = t) ? Frees.add (v, cert t))
          (map #1 params ~~ map (Term_Subst.instantiateT_frees instT) parm_types) insts');
  in
    (Element.instantiate_normalize_morphism (TFrees.map (K certT) instT, inst) $>
      Morphism.binding_morphism "Locale_Ext" (Binding.prefix mandatory qual), ctxt')
  end;

(*the instances read in turn, as Expression.prep_full_context_statement (not exported) reads
  them: the i-th entry, counted from first, as the i-th instance of the expression, its pairs
  parsed with the earlier instances activated with their rewrites, whose notation and declarations
  they may use, and its rewrites parsed with it activated too. Each instance comes with its pairs
  as parsed and checked, and its rewrites. Also the context with all instances activated if
  result, else activation stops before the last pairs or rewrites are read. Activation is
  invisible, as the expression activates again*)
fun read_instances ctxt first result (entries : entry list) raw_rewritess =
  let
    fun abs_def ctxt' =
      Thm.cterm_of ctxt' #> Assumption.assume ctxt' #> Local_Defs.abs_def_rule ctxt' #> Thm.prop_of;
    fun reads ({written, ...} : entry, raw_rewrites) =
      not (null written) orelse not (null raw_rewrites);
    fun read _ ctxt' [] = ([], ctxt')
      | read i ctxt' (({target, prefix, written, given, ...} : entry, raw_rewrites) :: rest) =
          let
            val explicit = map (read_pair (Context_Position.restore_visible ctxt ctxt')) written;
            val pairs = map (apsnd #1) explicit @ given;
            val next = result orelse exists reads rest;
            val (eqns, ctxt'') =
              if null raw_rewrites andalso not next then ([], ctxt')
              else
                let
                  val (inst_morph, ctxt2) = instance_morphism ctxt' i (target, prefix) pairs;
                  val (eqns, morph) =
                    if null raw_rewrites then ([], inst_morph)
                    else
                      let
                        val eqns_ctxt =
                          Locale.activate_declarations (target, inst_morph) ctxt2
                            handle ERROR msg =>
                              (Locale.tracing ctxt (msg ^
                                "\nFalling back to reading rewrites clause before activation.");
                                ctxt2);
                        val read_ctxt = Context_Position.restore_visible ctxt eqns_ctxt;
                        val attrss =
                          map (apsnd (map (Attrib.check_src (Context_Position.restore_visible ctxt
                            ctxt'))) o fst) raw_rewrites;
                        val eqns = map (Syntax.parse_prop read_ctxt o snd) raw_rewrites;
                        val rewrite_morph =
                          Syntax.check_props eqns_ctxt eqns
                          |> map (abs_def eqns_ctxt)
                          |> Variable.export_terms eqns_ctxt ctxt'
                          |> Element.eq_term_morphism ctxt'
                          |> Morphism.default;
                      in (attrss ~~ eqns, inst_morph $> rewrite_morph) end;
                in
                  (eqns, if next then Locale.activate_declarations (target, morph) ctxt' else ctxt')
                end;
            val (results, ctxt''') = read (i + 1) ctxt'' rest;
          in ((((target, (prefix, pairs)), explicit), eqns) :: results, ctxt''') end;
  in
    read first (Context_Position.set_visible false ctxt) (entries ~~ raw_rewritess)
    ||> Context_Position.restore_visible ctxt
  end;

(*the instances read, with the redundancy warning for each, and their rewrites*)
fun read_imports ctxt is_fixed first result (entries : entry list) raw_rewritess =
  let
    val (read, ctxt') = read_instances ctxt first result entries raw_rewritess;
    val _ =
      map2 (fn {target, anchored, ...} => fn ((_, explicit), _) =>
        redundancy_warning ctxt is_fixed target explicit anchored) entries read;
  in ((map (#1 o #1) read, map #2 read), ctxt') end;

(*the defines parsed in the context of the instances, each after the earlier ones are defined, as
  Interpretation.augment_with_defs (not exported) defines them*)
fun parse_defs ctxt raw_defs =
  let
    fun parse def_ctxt ((name, atts), ((b, mx), raw_rhs)) =
      ((name, atts),
        ((b, mx), Syntax.parse_term (Context_Position.restore_visible ctxt def_ctxt) raw_rhs));
    fun define (_, ((b, mx), rhs0)) def_ctxt =
      let val rhs = Syntax.check_term def_ctxt rhs0 in
        def_ctxt
        |> Variable.declare_term rhs
        |> Local_Theory.define ((b, mx), (Binding.empty_atts, rhs)) |> #2
      end;
    fun go _ [] = []
      | go def_ctxt [raw_def] = [parse def_ctxt raw_def]
      | go def_ctxt (raw_def :: rest) =
          let val def = parse def_ctxt raw_def
          in def :: go (define def def_ctxt) rest end;
  in
    if null raw_defs then []
    else go (ctxt |> Context_Position.set_visible false |> Local_Theory.begin_nested |> #2) raw_defs
  end;

(*the context in which the expression of a locale parses its elements: the parameters that its
  instances leave open and the for variables fixed, and the instances activated*)
fun element_context ctxt raw_fixes (insts : instance list) =
  let
    val thy = Proof_Context.theory_of ctxt;
    val fors = map (Binding.name_of o #1) raw_fixes;
    fun open_params (target, (_, pairs)) =
      Locale.params_of thy target
      |> filter_out (AList.defined (op =) pairs o #1 o #1)
      |> map (fn ((x, _), mx) => (x, mx));
    val implicit =
      distinct (eq_fst (op =)) (maps open_params insts)
      |> filter_out (member (op =) fors o #1)
      |> map (fn (x, mx) => (Binding.name x, NONE, mx));
    val ctxt' = #2 (Proof_Context.add_fixes_cmd (implicit @ raw_fixes) ctxt);
  in #2 (read_instances ctxt' 0 true (map made_entry insts) (map (K []) insts)) end;

(*the elements parsed in turn, as Expression.prep_full_context_statement (not exported) parses
  them: the variables of an element declared before it is parsed. The attributes are checked, as
  activation expects of elements given to Expression.add_locale; elements without notes*)
fun parse_elems ctxt raw_elems =
  let
    fun declare (Element.Fixes fixes) = #2 o Proof_Context.add_fixes_cmd fixes
      | declare (Element.Constrains csts) =
          #2 o fold_map (fn (x, T) => Proof_Context.read_var (Binding.name x, SOME T, NoSyn)) csts
      | declare _ = I;
    fun parse raw_elem ctxt =
      let
        val ctxt' =
          ctxt
          |> Context_Position.set_visible false
          |> declare raw_elem
          |> Context_Position.restore_visible ctxt;
        val elem =
          raw_elem |> Element.map_ctxt
            {binding = I,
              typ = Syntax.read_typ ctxt',
              term = Syntax.parse_prop (Proof_Context.set_mode Proof_Context.mode_schematic ctxt'),
              pattern = Syntax.parse_prop (Proof_Context.set_mode Proof_Context.mode_pattern ctxt'),
              fact = K [],
              attrib = Attrib.check_src ctxt'};
      in (elem, ctxt') end;
  in #1 (fold_map parse raw_elems ctxt) end;


(* commands *)

fun report_registered ((registered, _) : via) =
  (case registered of
    NONE => ()
  | SOME pos => Position.report pos (Markup.keyword2 |> Markup.keyword_properties));

fun write_report ctxt messages = if Config.get ctxt report then List.app writeln messages else ();

(*the expression of sublocale_ext or interpretation_ext with the anchors' terms filled in and the
  rewrites parsed; also the context with its instances activated for reading defines, if wanted.
  The anchors come from the enclosing locale, else from the registrations*)
fun prepare_expression kind (via as (registered, raw_anchors)) (raw_insts, raw_fixes) defines
    lthy =
  let
    val _ = report_registered via;
    val thy = Proof_Context.theory_of lthy;
    val ctxt = #2 (Proof_Context.add_fixes_cmd raw_fixes lthy);
    val deps = dependency_table thy;
    val fors = map (Binding.name_of o #1) raw_fixes;
    fun is_fixed x = Variable.is_fixed lthy x andalso not (member (op =) fors x);
    val anchors = map (check_anchor ctxt) raw_anchors;
    val stated = map (check_import ctxt) raw_insts;
    val source =
      (case (Named_Target.locale_of lthy, registered) of
        (SOME loc, NONE) => context_source ctxt deps (loc, Morphism.identity) (locale_types ctxt)
      | _ => registered_source ctxt fors anchors);
    val (messages, entries) =
      split_list
        (prepare_instances kind ctxt deps source (length stated) is_fixed true anchors stated);
    val _ = write_report lthy messages;
    val ((insts, eqnss), defs_ctxt) =
      read_imports ctxt is_fixed 0 defines entries (map #rewrites stated);
  in ((map2 expression_instance insts eqnss, read_fixes lthy raw_fixes), defs_ctxt) end;

fun sublocale_ext_cmd via raw_expr raw_defs lthy =
  let
    val _ = is_some (Named_Target.locale_of lthy) orelse error "sublocale_ext: not in a locale";
    val (expr, defs_ctxt) =
      prepare_expression "sublocale_ext" via raw_expr (not (null raw_defs)) lthy;
  in Interpretation.sublocale expr (parse_defs defs_ctxt raw_defs) lthy end;

fun interpretation_ext_cmd via raw_expr lthy =
  Interpretation.isar_interpretation
    (#1 (prepare_expression "interpretation_ext" via raw_expr false lthy)) lthy;


(* locale_ext *)

(*the first import instantiated by the checked terms of its pairs; the type variables of its
  locale, also those in no parameter, are renamed apart (as internal names) from those of the
  pairs and the for variables, which the expression keeps apart too*)
fun import_morphism thy (loc, (qual, mandatory)) given =
  let
    val rename = Term.map_atyps (fn TFree (a, S) => TFree (Name.internal a, S) | T => T);
    val subst =
      Frees.build (Locale.params_of thy loc |> fold (fn ((x, T), _) =>
        (case AList.lookup (op =) given x of
          SOME t => Frees.add ((x, rename T), t)
        | NONE => I)))
    val morph =
      Morphism.term_morphism "Locale_Ext"
        (Term_Subst.instantiate_frees (TFrees.empty, subst) o Term.map_types rename);
  in
    if qual = "" then morph
    else morph $> Morphism.binding_morphism "Locale_Ext" (Binding.prefix mandatory qual)
  end;

(*the context in which locale reads the pairs of its imports: the parameters that the pairs of
  the imports leave open fixed with their syntax, as the expression fixes its parameters; the for
  variables are fixed already*)
fun pairs_context ctxt fors (stated : stated list) =
  let
    val thy = Proof_Context.theory_of ctxt;
    fun left_open ({target, pairs, ...} : stated) =
      Locale.params_of thy target |> filter_out (AList.defined (op =) pairs o #1 o #1);
    val fixes =
      distinct (fn (((x, _), _), ((y, _), _)) => x = y) (maps left_open stated)
      |> filter_out (member (op =) fors o #1 o #1)
      |> map (fn ((x, _), mx) => (Binding.name x, NONE, mx));
  in #2 (Proof_Context.add_fixes fixes ctxt) end;

(*the first import as the context of the anchors, read in the context of the pairs: the import,
  the instance of the first import, the names that same-named parameters match and the later
  imports. Its pairs are checked together against the types of its parameters as the expression
  checks its first import; type variables left open become schematic, so that they stay apart
  from those of the first import where the terms are inherited*)
fun first_import_context read_ctxt fors (stated : stated list) =
  let
    val thy = Proof_Context.theory_of read_ctxt;
    val ({target = loc, prefix = (qual, mandatory), pairs, ...}, rest) =
      (case stated of
        first :: (rest as _ :: _) => (first, rest)
      | _ => error "locale_ext: needs an import to inherit from and one that inherits");
    val parsed = map (apsnd (Syntax.parse_term read_ctxt)) pairs;
    val param_types = map #1 (Locale.params_of thy loc);
    fun constrain (x, t) =
      (case AList.lookup (op =) param_types x of
        SOME T => Type.constraint (Type_Infer.paramify_vars (Logic.varifyT_global T)) t
      | NONE =>
          error ("locale_ext: " ^ quote x ^ " is no parameter of " ^ Locale.extern read_ctxt loc));
    val checked =
      Syntax.check_terms read_ctxt (map constrain parsed) |> Variable.polymorphic read_ctxt;
    val morph = import_morphism thy (loc, (qual, mandatory)) (map #1 parsed ~~ checked);
    val fixed =
      subtract (op =) fors (fold Term.add_free_names (Locale.instance_of thy loc morph) []);
  in ((loc, ((qual, mandatory), parsed)), (loc, morph), fixed, rest) end;

(*without registered, the first import is the context of the anchors and all later imports
  inherit; with registered, all imports inherit from the registrations. As in locale, the bundles
  are included first, and the pairs of an import are read with the open parameters and the
  earlier imports. The elements are parsed once, in the context of the instances, and checked by
  the expression; notes, which refer to facts of the imports and earlier elements, are read by the
  expression before*)
fun locale_ext_cmd binding raw_includes (raw_insts, raw_fixes) (via as (registered, raw_anchors))
    raw_elems thy =
  let
    val _ =
      forall (null o #2 o #2 o #2) raw_insts orelse
        error "Illegal rewrites clause(s) in declaration of locale";
    val _ = report_registered via;
    val ctxt0 = Proof_Context.init_global thy;
    val includes = map (Bundle.check_name ctxt0) raw_includes;
    val ctxt1 = Bundle.includes includes ctxt0;
    val ctxt = #2 (Proof_Context.add_fixes_cmd raw_fixes ctxt1);
    val deps = dependency_table thy;
    val fors = map (Binding.name_of o #1) raw_fixes;
    val anchors = map (check_anchor ctxt) raw_anchors;
    val stated = map (check_import ctxt) raw_insts;
    val read_ctxt = pairs_context ctxt fors stated;
    val (first, source, fixed, inheriting) =
      if is_some registered then ([], registered_source ctxt fors anchors, [], stated)
      else
        let val (import, inst, fixed, rest) = first_import_context read_ctxt fors stated
        in ([made_entry import], context_source ctxt deps inst (K import_types), fixed, rest) end;
    val is_fixed = member (op =) fixed;
    val (messages, entries) =
      split_list (prepare_instances "locale_ext" read_ctxt deps source
        (length first + length inheriting) is_fixed false anchors inheriting);
    val _ = write_report ctxt0 messages;
    val all_entries = first @ entries;
    val ((instances, _), _) =
      read_imports read_ctxt is_fixed 0 false all_entries (map (K []) all_entries);
    val expression = (map (fn inst => expression_instance inst []) instances,
      read_fixes ctxt1 raw_fixes);
    val elems =
      if null raw_elems then []
      else if exists (fn Element.Notes _ => true | _ => false) raw_elems then
        #3 (#1 (Expression.cert_read_declaration expression I raw_elems ctxt1))
      else parse_elems (element_context ctxt1 raw_fixes instances) raw_elems;
  in Expression.add_locale binding Binding.empty includes expression elems thy end;

end;
\<close>

ML \<open>
local

val located =
  Scan.optional (Parse.name --| \<^keyword>\<open>:\<close> >> Long_Name.explode) [] -- Parse.name_position;

val maps_to =
  \<^keyword>\<open>=>\<close> >> K () ||
  Parse.sym_ident :-- (fn "\<mapsto>" => Scan.succeed () | _ => Scan.fail) >> K ();

val anchor = located -- Scan.option (maps_to |-- Parse.!!! located);

(*registered is a reserved identifier, not a keyword, so that it stays a name in importing
  theories; the commands mark it like a keyword*)
val via =
  \<^keyword>\<open>via\<close> |--
    Parse.!!! (Scan.option (Parse.position (Parse.reserved "registered") >> #2) --
      Parse.enum1 "," anchor);

(*as for locale, sublocale and interpretation in Pure.thy, with an optional via clause after the
  locale expression; without it, the commands are those of Pure.thy*)

val locale_context_elements = Scan.repeat1 Parse_Spec.context_element;

val locale_val =
  ((Parse_Spec.locale_expression -- Scan.option via -- Scan.optional Parse_Spec.opening [])
    || Parse_Spec.opening >> (fn includes => ((([], []), NONE), includes)))
  -- Scan.optional (\<^keyword>\<open>+\<close> |-- Parse.!!! locale_context_elements) []
  || locale_context_elements >> pair ((([], []), NONE), []);

val interpretation_args_with_defs =
  Parse.!!! Parse_Spec.locale_expression -- Scan.option via --
    (Scan.optional (\<^keyword>\<open>defines\<close> |-- Parse.and_list1 (Parse_Spec.opt_thm_name ":"
      -- ((Parse.binding -- Parse.opt_mixfix') --| \<^keyword>\<open>=\<close> -- Parse.term))) ([]));

in

val _ =
  Outer_Syntax.command \<^command_keyword>\<open>locale_ext\<close>
    "locale whose imports may take parameters from anchors in the first import or the registrations"
    (Parse.binding --
      Scan.optional (\<^keyword>\<open>=\<close> |-- Parse.!!! locale_val) (((([], []), NONE), []), []) --
      Parse.opt_begin
      >> (fn ((name, (((expr, via), includes), elems)), begin) =>
          Toplevel.begin_main_target begin
            ((case via of
              NONE => Expression.add_locale_cmd name Binding.empty includes expr elems
            | SOME via => Locale_Ext.locale_ext_cmd name includes expr via elems) #> snd)));

val _ =
  Outer_Syntax.command \<^command_keyword>\<open>sublocale_ext\<close>
    "sublocale whose expression may take parameters from anchors in the locale or the registrations"
    (Scan.option (Parse.name_position --| (\<^keyword>\<open>\<subseteq>\<close> || \<^keyword>\<open><\<close>)) --
      interpretation_args_with_defs
      >> (fn (NONE, ((expr, NONE), defs)) =>
            Toplevel.local_theory_to_proof NONE NONE (Interpretation.sublocale_cmd expr defs)
          | (SOME loc, ((expr, NONE), defs)) =>
            Toplevel.theory_to_proof (Interpretation.global_sublocale_cmd loc expr defs)
          | (target, ((expr, SOME via), defs)) =>
            Toplevel.local_theory_to_proof NONE target
              (Locale_Ext.sublocale_ext_cmd via expr defs)));

val _ =
  Outer_Syntax.command \<^command_keyword>\<open>interpretation_ext\<close>
    "interpretation whose expression may take parameters from anchors in the locale or the registrations"
    (Parse.!!! Parse_Spec.locale_expression -- Scan.option via
      >> (fn (expr, NONE) =>
            Toplevel.local_theory_to_proof NONE NONE (Interpretation.isar_interpretation_cmd expr)
          | (expr, SOME via) =>
            Toplevel.local_theory_to_proof NONE NONE (Locale_Ext.interpretation_ext_cmd via expr)));

end;
\<close>

end
