(*  Title:      ML_Unification/term_index_unification_hints.ML
    Author:     Kevin Kappelmann

Unification hints stored in term indexes.
*)
@{parse_entries (sig) PARSE_TERM_INDEX_UNIFICATION_HINTS_MODE [add, del, config]}
@{parse_entries (sig) PARSE_TERM_INDEX_UNIFICATION_HINTS_ADD_ARGS [prio]}
@{parse_entries (sig) PARSE_TERM_INDEX_UNIFICATION_HINTS_CONFIG_ARGS
  [concl_unifier, norms, prems_unifier, retrieval, hint_preprocessor]}

signature TERM_INDEX_UNIFICATION_HINTS_ARGS =
sig
  structure PM : PARSE_TERM_INDEX_UNIFICATION_HINTS_MODE
  structure PAA : PARSE_TERM_INDEX_UNIFICATION_HINTS_ADD_ARGS
  structure PCA : PARSE_TERM_INDEX_UNIFICATION_HINTS_CONFIG_ARGS

  val UHA_PA_entries_from_PCA_entries : ('a, 'b, 'c, 'd, 'e) PCA.entries ->
    ('a, 'b, 'c) Unification_Hints_Args.PA.entries

  type hint_prio = Unification_Hints_Base.unif_hint * Prio.prio
  val pretty_hint_prio : Proof.context -> hint_prio -> Pretty.T
  val morph_hint_prio : morphism -> hint_prio -> hint_prio

  val retrieve_left : (Proof.context -> 'ti -> term -> hint_prio list) -> Proof.context ->
    'ti * 'ti -> term * term -> hint_prio list
  val retrieve_right : (Proof.context -> 'ti -> term -> hint_prio list) -> Proof.context ->
    'ti * 'ti -> term * term -> hint_prio list
  val retrieve_pair : (Proof.context -> 'ti -> term -> hint_prio list) -> Proof.context ->
    'ti * 'ti -> term * term -> hint_prio list
  val retrieve_sym : (Proof.context -> 'ti -> term * term -> hint_prio list) -> Proof.context ->
    'ti -> term * term -> hint_prio list

  val sort_hint_prios : hint_prio list -> hint_prio list
  val sorted_hint_seq_of_hint_prios : hint_prio list -> thm Seq.seq

  val mk_retrieval : (Proof.context -> 'ti -> term * term -> hint_prio list) ->
    (term * term -> term * term) -> 'ti -> Unification_Hints_Base.hint_retrieval
  val mk_retrieval_left : (Proof.context -> 'ti -> term -> hint_prio list) ->
    Term_Normalisation.term_norm -> 'ti * 'ti -> Unification_Hints_Base.hint_retrieval
  val mk_retrieval_right : (Proof.context -> 'ti -> term -> hint_prio list) ->
    Term_Normalisation.term_norm -> 'ti * 'ti -> Unification_Hints_Base.hint_retrieval
  val mk_retrieval_pair : (Proof.context -> 'ti -> term -> hint_prio list) ->
    Term_Normalisation.term_norm -> 'ti * 'ti -> Unification_Hints_Base.hint_retrieval
  val mk_retrieval_sym : (Proof.context -> 'ti -> term * term -> hint_prio list) ->
    Term_Normalisation.term_norm -> 'ti -> Unification_Hints_Base.hint_retrieval
  val mk_retrieval_sym_pair : (Proof.context -> 'ti -> term -> hint_prio list) ->
    Term_Normalisation.term_norm -> 'ti * 'ti -> Unification_Hints_Base.hint_retrieval

  type 'ti config_args = (Unification_Base.unifier, Unification_Base.norms,
    Unification_Base.unifier, 'ti * 'ti -> Unification_Hints_Base.hint_retrieval,
    Unification_Hints_Base.hint_preprocessor) PCA.entries

  val hint_preprocessor_tag : Unification_Hints_Base.hint_preprocessor ML_Code_Util.value_tag

  val add_arg_parsers : (Prio.prio context_parser) PAA.entries
end

structure Term_Index_Unification_Hints_Args : TERM_INDEX_UNIFICATION_HINTS_ARGS =
struct

structure UB = Unification_Base
structure EN = Envir_Normalisation
structure UHB = Unification_Hints_Base
structure UHA = Unification_Hints_Args
structure TUHP = Prio

@{parse_entries (struct) PM [add, del, config]}
@{parse_entries (struct) PAA [prio]}
@{parse_entries (struct) PCA
  [concl_unifier, norms, prems_unifier, retrieval, hint_preprocessor]}

fun UHA_PA_entries_from_PCA_entries {concl_unifier = concl_unifier, norms = norms,
  prems_unifier = prems_unifier,...} =
  {concl_unifier = concl_unifier, norms = norms, prems_unifier = prems_unifier}

type hint_prio = UHB.unif_hint * TUHP.prio

fun pretty_hint_prio ctxt (hint, prio) = Pretty.block [
    UHB.pretty_hint ctxt hint,
    Pretty.enclose " (" ")" [Pretty.str "priority: ", Prio.pretty prio]
  ]
fun morph_hint_prio phi = apfst (Morphism.thm phi)

fun retrieve_left retrieve ctxt (ti,_) (t, _) = retrieve ctxt ti t
fun retrieve_right retrieve ctxt (_, ti) (_, t) = retrieve ctxt ti t

fun retrieve_pair retrieve ctxt (ti_lhs, ti_rhs) (tlhs, trhs) =
  retrieve ctxt ti_lhs tlhs @ retrieve ctxt ti_rhs trhs |> distinct (pointer_eq o apply2 fst)

fun interleave [] ys = ys
  | interleave xs [] = xs
  | interleave (x :: xs) (y :: ys) = x :: y :: interleave xs ys

fun retrieve_sym retrieve ctxt ti tp = interleave (retrieve ctxt ti tp)
  (retrieve ctxt ti (swap tp) |> map (morph_hint_prio (Morphism.transfer_morphism' ctxt)
    #> apfst Unification_Hints_Base.symmetric_hint))

(*FIXME: use priority queue instead of sorted lists?*)
val sort_hint_prios = sort (rev_order o Prio.ord o apply2 snd)

val sorted_hint_seq_of_hint_prios = sort_hint_prios #> Seq.of_list #> Seq.map fst

fun mk_retrieval retrieve norm_terms ti _ ctxt tp _ = retrieve ctxt ti (norm_terms tp)
  |> map (morph_hint_prio (Morphism.transfer_morphism' ctxt))
  |> sorted_hint_seq_of_hint_prios

fun mk_retrieval_left retrieve = mk_retrieval (retrieve_left retrieve) o apfst o Same.commit
fun mk_retrieval_right retrieve = mk_retrieval (retrieve_right retrieve) o apsnd o Same.commit
fun mk_retrieval_pair retrieve = mk_retrieval (retrieve_pair retrieve) o apply2 o Same.commit
fun mk_retrieval_sym retrieve = mk_retrieval (retrieve_sym retrieve) o apply2 o Same.commit
fun mk_retrieval_sym_pair retrieve = mk_retrieval (retrieve_sym (retrieve_pair retrieve)) o apply2 o Same.commit

type 'ti config_args = (UB.unifier, UB.norms, UB.unifier, 'ti * 'ti -> UHB.hint_retrieval,
  UHB.hint_preprocessor) PCA.entries

val hint_preprocessor_tag = ML_Code_Util.value_tag
  \<^unchecked_name>\<open>Term_Index_Unification_Hints_Args.hint_preprocessor_tag\<close>

val add_arg_parsers = {prio = SOME Prio.parse}

end

signature TERM_INDEX_UNIFICATION_HINTS =
sig
  include HAS_LOGGER
  structure FI : FUNCTOR_INSTANCE

  structure UH : UNIFICATION_HINTS

  (*underlying term index*)
  structure TI : TERM_INDEX
  structure Data : GENERIC_DATA

  type term_index = Term_Index_Unification_Hints_Args.hint_prio TI.term_index

  val get_retrieval : Context.generic -> term_index * term_index ->
    Unification_Hints_Base.hint_retrieval
  val map_retrieval : ((term_index * term_index -> Unification_Hints_Base.hint_retrieval) ->
    term_index * term_index -> Unification_Hints_Base.hint_retrieval) ->
    Context.generic -> Context.generic

  val get_hint_preprocessor : Context.generic -> Unification_Hints_Base.hint_preprocessor
  val map_hint_preprocessor : (Unification_Hints_Base.hint_preprocessor ->
    Unification_Hints_Base.hint_preprocessor) -> Context.generic -> Context.generic

  val get_indexes : Context.generic -> term_index * term_index
  val get_lhs_index : Context.generic -> term_index
  val get_rhs_index : Context.generic -> term_index

  val map_indexes : (term_index * term_index -> term_index * term_index) ->
    Context.generic -> Context.generic
  val map_lhs_index : (term_index -> term_index) -> Context.generic -> Context.generic
  val map_rhs_index : (term_index -> term_index) -> Context.generic -> Context.generic

  val pretty_indexes : Proof.context -> Pretty.T
  val pretty_lhs_index : Proof.context -> Pretty.T
  val pretty_rhs_index : Proof.context -> Pretty.T

  val add_hint_prio : Term_Index_Unification_Hints_Args.hint_prio -> Context.generic ->
    Context.generic

  val del_hint : Unification_Hints_Base.unif_hint -> Context.generic -> Context.generic

  val try_hints : Unification_Base.unifier

  val binding : binding

  val parse_add_arg_entries : Prio.prio Term_Index_Unification_Hints_Args.PAA.entries context_parser

  val retrieval_tag : (term_index * term_index -> Unification_Hints_Base.hint_retrieval)
    ML_Code_Util.value_tag
  val config_arg_parsers : (Unification_Base.unifier context_parser,
    Unification_Base.norms context_parser, Unification_Base.unifier context_parser,
    (term_index * term_index -> Unification_Hints_Base.hint_retrieval) context_parser,
    Unification_Hints_Base.hint_preprocessor context_parser)
    Term_Index_Unification_Hints_Args.PCA.entries
  val parse_config_arg_entries :
    term_index Term_Index_Unification_Hints_Args.config_args context_parser

  val entries_declaration : (Prio.prio Term_Index_Unification_Hints_Args.PAA.entries, unit,
    term_index Term_Index_Unification_Hints_Args.config_args)
    Term_Index_Unification_Hints_Args.PM.entries -> thm -> Context.generic -> Context.generic
  val parse_declaration : (thm -> Context.generic -> Context.generic) context_parser
  val parse_attribute : attribute context_parser
  val setup_attribute : string option -> local_theory -> local_theory
end

functor Term_Index_Unification_Hints(A :
  sig
    structure FI : FUNCTOR_INSTANCE_BASE
    structure TI : TERM_INDEX
    val init_args : (Term_Index_Unification_Hints_Args.hint_prio TI.term_index)
      Term_Index_Unification_Hints_Args.config_args
  end) : TERM_INDEX_UNIFICATION_HINTS =
struct

structure UHB = Unification_Hints_Base
structure UHA = Unification_Hints_Args
structure TUHA = Term_Index_Unification_Hints_Args
structure TUHP = Prio
structure PAA = TUHA.PAA
structure PCA = TUHA.PCA
structure PM = TUHA.PM

structure FI = Functor_Instance(A.FI)
structure TI = A.TI


val logger = Logger.setup_new_logger Unification_Hints_Base.logger FI.name

\<^functor_instance>\<open>struct_name: UH
  functor_name: Unification_Hints_Functor
  path: FI.long_name
  id: FI.id
  more_args: \<open>val init_args = TUHA.UHA_PA_entries_from_PCA_entries A.init_args\<close>\<close>

fun are_hint_variants hints = pointer_eq hints orelse
  (Thm_Util.eq_shyps_hyps hints andalso is_equal (length_ord (apply2 Thm.tpairs_of hints))
  andalso Term_Util.are_variants (apply2 Thm.full_prop_of hints))

val term_index_data_eq = are_hint_variants o apply2 fst

type term_index = TUHA.hint_prio TI.term_index

structure Data = Generic_Data(Pair_Generic_Data_Args(
  structure Data1 = Pair_Generic_Data_Args(
    structure Data1 =
    struct
      type T = term_index * term_index -> Unification_Hints_Base.hint_retrieval
      val empty = PCA.get_retrieval A.init_args
      val merge = fst
    end
    structure Data2 =
    struct
      type T = UHB.hint_preprocessor
      val empty = PCA.get_hint_preprocessor A.init_args
      val merge = fst
    end)
  structure Data2 = Pair_Generic_Data_Args(
    structure Data1 = Term_Index_Generic_Data_Args(
      type data = TUHA.hint_prio
      structure TI = TI
      val data_eq = term_index_data_eq)
    structure Data2 = Term_Index_Generic_Data_Args(
      type data = TUHA.hint_prio
      structure TI = TI
      val data_eq = term_index_data_eq))))

val get_retrieval = fst o fst o Data.get
val map_retrieval = Data.map o apfst o apfst

val get_hint_preprocessor = snd o fst o Data.get
val map_hint_preprocessor = Data.map o apfst o apsnd

val get_indexes = snd o Data.get
val get_lhs_index = fst o get_indexes
val get_rhs_index = snd o get_indexes

val map_indexes = Data.map o apsnd
val map_lhs_index = map_indexes o apfst
val map_rhs_index = map_indexes o apsnd

fun pretty_index ctxt = TI.content
  #> map (TUHA.morph_hint_prio (Morphism.transfer_morphism' ctxt))
  #> TUHA.sort_hint_prios
  #> map (TUHA.pretty_hint_prio ctxt)
  #> Pretty.fbreaks
  #> Pretty.block

fun pretty_index' index_description get_index ctxt = Pretty.fbreaks [
    index_description,
    get_index (Context.Proof ctxt) |> pretty_index ctxt
  ] |> Pretty.block

val pretty_lhs_index_description = Pretty.str "left-hand side index"
val pretty_rhs_index_description = Pretty.str "right-hand side index"

val pretty_lhs_index = pretty_index' pretty_lhs_index_description get_lhs_index
val pretty_rhs_index = pretty_index' pretty_rhs_index_description get_rhs_index

fun pretty_indexes ctxt = Pretty.fbreaks [
    pretty_lhs_index ctxt,
    pretty_rhs_index ctxt
  ] |> Pretty.block

val term_index_keys_from_hint =
  UHB.cdest_hint_concl #> apply2 (Thm.term_of #> Same.commit TI.norm_term)

val pretty_spaced_block = Pretty.breaks #> Pretty.block #> Pretty.string_of

fun msg_illegal_hint_format ctxt hint = pretty_spaced_block [
    Pretty.str "Illegal hint format for",
    UHB.pretty_hint ctxt hint
  ]

fun is_hint_format hint =
  let
    val (prems, concl) = Logic.strip_horn (Thm.prop_of hint)
    val is_eq = can Logic.dest_equals
  in is_eq concl andalso forall (is_eq o snd o Term_Util.strip_all) prems end

fun prepare_hint context hint =
  let
    val ctxt = Context.proof_of context
    val prepared_hint = Thm.forall_elim_vars (Thm.maxidx_of hint + 1) hint
      |> get_hint_preprocessor context ctxt
  in
    if is_hint_format prepared_hint then prepared_hint
    else error (msg_illegal_hint_format ctxt hint)
  end

local fun add_hint_prio index_description get_index map_index key (hint_prio as (hint, _)) context =
  let
    val ctxt = Context.proof_of context
    val is_hint_variant = curry are_hint_variants hint o fst
  in
    (@{log Logger.DEBUG} ctxt (fn _ => pretty_spaced_block [
        Pretty.str "Adding hint",
        UHB.pretty_hint ctxt hint,
        Pretty.str "to",
        index_description
      ]);
    TI.insert is_hint_variant (key, hint_prio) (get_index context)
    |> (fn ti => map_index (K ti) context))
    handle Term_Index_Base.INSERT =>
      (@{log Logger.WARN} ctxt
        (fn _ => pretty_spaced_block [
          Pretty.str "Hint",
          UHB.pretty_hint ctxt hint,
          Pretty.str "already added to",
          index_description
        ]);
      context)
  end
in
val add_hint_prio_lhs = add_hint_prio pretty_lhs_index_description get_lhs_index map_lhs_index
val add_hint_prio_rhs = add_hint_prio pretty_rhs_index_description get_rhs_index map_rhs_index
end

fun add_hint_prio (hint, prio) context =
  let
    val hint = prepare_hint context hint
    val (lhs_key, rhs_key) = term_index_keys_from_hint hint
    val hint_prio = TUHA.morph_hint_prio Morphism.trim_context_morphism (hint, prio)
  in
    add_hint_prio_lhs lhs_key hint_prio context
    |> add_hint_prio_rhs rhs_key hint_prio
  end

local fun del_hint index_description get_index map_index key hint context =
  let
    val ctxt = Context.proof_of context
    val is_hint_variant = curry are_hint_variants hint o fst
  in
    (@{log Logger.DEBUG} ctxt (fn _ => pretty_spaced_block [
        Pretty.str "Deleting hint",
        UHB.pretty_hint ctxt hint,
        Pretty.str "from",
        index_description
      ]);
    TI.delete is_hint_variant key (get_index context)
    |> (fn ti => map_index (K ti) context))
    handle Term_Index_Base.DELETE =>
      (@{log Logger.WARN} ctxt
        (fn _ => pretty_spaced_block [
          Pretty.str "Hint",
          UHB.pretty_hint ctxt hint,
          Pretty.str "not found in",
          index_description
        ]);
      context)
  end
in
val del_hint_lhs = del_hint pretty_lhs_index_description get_lhs_index map_lhs_index
val del_hint_rhs = del_hint pretty_rhs_index_description get_rhs_index map_rhs_index
end

fun del_hint hint context =
  let
    val hint = prepare_hint context hint
    val (lhs_key, rhs_key) = term_index_keys_from_hint hint
  in del_hint_lhs lhs_key hint context |> del_hint_rhs rhs_key hint end

val binding = Binding.make (FI.id, FI.pos)

fun try_hints binders ctxt tp env = Seq.make (fn _ =>
  let
    val context = Context.Proof ctxt
    val _ = @{log Logger.DEBUG} ctxt (fn _ => pretty_spaced_block [
        Pretty.str "Trying unification hints",
        Binding.pretty binding,
        Pretty.str "for",
        Unification_Util.pretty_unif_problem binders ctxt tp
      ])
  in UH.try_hints (get_retrieval context (get_indexes context)) binders ctxt tp env |> Seq.pull end)

val default_add_arg_entries = PAA.entries_from_entry_list [PAA.prio TUHP.MEDIUM]

val parse_add_arg_entries =
  let
    val parsers = TUHA.add_arg_parsers
    val parse_value = PAA.parse_entry (PAA.get_prio parsers)
    val parse_entry = Parse_Key_Value.parse_entry_cut' (Scan.lift PAA.parse_key)
      (Scan.lift (Parse.$$$ ":")) parse_value
  in PAA.parse_entries_required' Scan.repeat true [] parse_entry default_add_arg_entries end

fun add_declaration entries thm = add_hint_prio (thm, PAA.get_prio entries)

val retrieval_tag = ML_Code_Util.value_tag (FI.struct_op "retrieval_tag")

val config_arg_parsers = {
    concl_unifier = UHA.PA.get_concl_unifier_safe UHA.arg_parsers,
    norms = UHA.PA.get_norms_safe UHA.arg_parsers,
    prems_unifier = UHA.PA.get_prems_unifier_safe UHA.arg_parsers,
    retrieval = SOME (Parse_Util.ML_value retrieval_tag
      (K "retrieval function must not be empty")),
    hint_preprocessor = SOME (Parse_Util.ML_value TUHA.hint_preprocessor_tag
      (K "hint preprocessor must not be empty"))
  }

val parse_config_arg_entries =
  let
    val parsers = config_arg_parsers
    val parse_value = PCA.parse_entry (PCA.get_concl_unifier parsers) (PCA.get_norms parsers)
      (PCA.get_prems_unifier parsers) (PCA.get_retrieval parsers) (PCA.get_hint_preprocessor parsers)
    val parse_entry = Parse_Key_Value.parse_entry_cut' (Scan.lift PCA.parse_key)
      (Scan.lift (Parse.$$$ ":")) parse_value
    val default_entries = PCA.empty_entries ()
  in PCA.parse_entries_required' Scan.repeat1 true [] parse_entry default_entries end

fun config_map_context entries =
  UH.map_args (UHA.PA.merge_entries (TUHA.UHA_PA_entries_from_PCA_entries entries))
  #> General_Util.fold_opt (K #> map_retrieval) (PCA.get_retrieval_safe entries)
  #> General_Util.fold_opt (K #> map_hint_preprocessor) (PCA.get_hint_preprocessor_safe entries)

val parse_entries =
  let
    val parse_value = PM.parse_entry parse_add_arg_entries (Scan.succeed ())
      parse_config_arg_entries
    val parse_entry = Parse_Key_Value.parse_entry' (Scan.lift PM.parse_key)
      (K (Scan.lift (Scan.succeed ""))) parse_value
    val default_entries = PM.empty_entries ()
  in
    PM.parse_entries_required' Parse.and_list1' true [] parse_entry default_entries
    || parse_add_arg_entries >> (PM.add #> single #> PM.entries_from_entry_list)
  end

fun dummy_map_context entries context =
  let fun err what = error (what ^ " " ^ FI.long_name ^ " data requires a non-dummy theorem.")
  in
    if is_some (PM.get_del_safe entries) then err "Deleting"
    else if is_some (PM.get_add_safe entries) then err "Adding"
    else General_Util.fold_opt config_map_context (PM.get_config_safe entries) context
  end

fun entries_declaration entries thm =
  General_Util.fold_opt config_map_context (PM.get_config_safe entries)
  #> General_Util.fold_opt (K (del_hint thm)) (PM.get_del_safe entries)
  #> General_Util.fold_opt (fn entries => add_declaration entries thm) (PM.get_add_safe entries)

val parse_declaration = parse_entries >> entries_declaration
val parse_attribute = parse_entries >> (fn entries =>
  Thm_Util.declaration_attribute_dummy (dummy_map_context entries) (entries_declaration entries))

val setup_attribute = Attrib.local_setup binding (Parse.!!!! parse_attribute) o
  the_default ("configure unification hints data " ^ enclose "(" ")" FI.long_name)

end
