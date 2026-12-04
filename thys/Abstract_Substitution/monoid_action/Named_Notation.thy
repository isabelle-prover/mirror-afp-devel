theory Named_Notation
  imports Main
  keywords
    "notation_entry" :: thy_decl and
    "named_notation" "no_named_notation" :: thy_decl
begin


section \<open>Named notations\<close>

text \<open>A notation entry gives a mixfix annotation a name, so that the annotation of a symbol is
  written down once: @{command named_notation} and @{command no_named_notation} work like
  @{command notation} and @{command no_notation}, with the annotation of an entry. The entries of a
  session are qualified by its name and can be referred to by their base name where it is unique.

  The parameters of a locale get their notation in its header, where only a literal annotation is
  possible. The end of every theory compares the annotations of the parameters of the locales
  defined in it with the visible entries of the same template, and fails for those that differ
  from all of them.\<close>

ML \<open>
structure Named_Notation:
sig
  val add_entry: binding * mixfix -> theory -> theory
  val the_entry: theory -> xstring * Position.T -> mixfix
  val check_theory: theory -> (string * string * mixfix * mixfix list) list
end =
struct

structure Data = Theory_Data
(
  type T = mixfix Name_Space.table;
  val empty = Name_Space.empty_table "notation entry";
  val merge = Name_Space.merge_tables;
);

fun session_of thy = Long_Name.qualifier (Context.theory_long_name thy);

fun add_entry (binding, mx) thy =
  let
    val binding' = Binding.qualify false (session_of thy) binding;
    val define = Name_Space.define (Context.Theory (Sign.root_path thy)) true;
  in Data.map (#2 o define (binding', Mixfix.reset_pos mx)) thy end;

fun the_entry thy (xname, pos) =
  #2 (Name_Space.check (Context.Theory thy) (Data.get thy) (xname, pos));

fun template (Infix (sy, _, _)) = SOME (Input.string_of sy)
  | template (Infixl (sy, _, _)) = SOME (Input.string_of sy)
  | template (Infixr (sy, _, _)) = SOME (Input.string_of sy)
  | template (Mixfix (sy, _, _, _)) = SOME (Input.string_of sy)
  | template (Binder (sy, _, _, _)) = SOME (Input.string_of sy)
  | template _ = NONE;

fun check_theory thy =
  let
    val entries = Name_Space.fold_table (cons o #2) (Data.get thy) [];
    val space = Locale.locale_space thy;
    val name = Context.theory_long_name thy;
    fun defined_here locale =
      #theory_long_name (Name_Space.the_entry space locale) = name;

    fun check locale ((x, _), mx) =
      (case template mx of
        NONE => []
      | SOME t =>
          let val mxs = filter (fn mx' => template mx' = SOME t) entries in
            if null mxs orelse exists (fn mx' => Mixfix.equal (mx, mx')) mxs then []
            else [(locale, x, mx, mxs)]
          end);
  in
    if null entries then []
    else
      maps (fn locale => maps (check locale) (Locale.params_of thy locale))
        (filter defined_here (Locale.get_locales thy))
  end;

end;

local

val _ =
  Outer_Syntax.command \<^command_keyword>\<open>notation_entry\<close> "name a mixfix annotation"
    (Parse.binding -- Parse.mixfix >> (Toplevel.theory o Named_Notation.add_entry));

fun named_notation add =
  Parse.and_list1 (Parse.name_position --| \<^keyword>\<open>:\<close> -- Parse.const) >>
    (fn args => fn lthy =>
      let val thy = Proof_Context.theory_of lthy in
        Local_Theory.notation_cmd add Syntax.mode_default
          (map (fn (name, c) => (c, Named_Notation.the_entry thy name)) args) lthy
      end);

val _ =
  Outer_Syntax.local_theory \<^command_keyword>\<open>named_notation\<close>
    "add concrete syntax for constants / fixed variables by a notation entry"
    (named_notation true);

val _ =
  Outer_Syntax.local_theory \<^command_keyword>\<open>no_named_notation\<close>
    "delete concrete syntax for constants / fixed variables by a notation entry"
    (named_notation false);

fun pretty_report (locale, x, mx, mxs) =
  Pretty.block (Pretty.breaks
    [Pretty.str ("Locale " ^ quote locale ^ ", parameter " ^ quote x ^ ":"),
      Mixfix.pretty_mixfix mx, Pretty.str "but the entries have",
      Pretty.enum "," "" "" (map Mixfix.pretty_mixfix mxs)]);

val _ =
  Theory.setup (Theory.at_end (fn thy =>
    (case Named_Notation.check_theory thy of
      [] => NONE
    | reports => error (Pretty.string_of (Pretty.chunks (map pretty_report reports))))));

in end
\<close>

end
