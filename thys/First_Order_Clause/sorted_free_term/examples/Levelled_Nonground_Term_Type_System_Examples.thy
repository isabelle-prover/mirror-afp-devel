theory Levelled_Nonground_Term_Type_System_Examples
  imports
    Sorted_Free_Term_Instances.Levelled_Nonground_Term_Type_System
    Fresh_Identifiers.Fresh_Nat
    Abstract_Reduction_Order.Lexicographic_Extensions
begin


section \<open>Examples of levelled typings\<close>

text \<open>Polymorphic lists in a hierarchy of universes. On every level, @{text \<U>} is the type of
  the types one level down, and its own type is @{text \<U>} one level up. The type constructors
  @{text Nat} and @{text List} build types, @{text List} from the type of the elements, the natural
  numbers are built from @{text zero} and @{text "suc : Nat \<rightarrow> Nat"}, and the
  symbols @{text "nil : \<forall>\<alpha> : \<U>. List \<alpha>"} and @{text "cons : \<forall>\<alpha> : \<U>. \<alpha> \<times> List \<alpha> \<rightarrow> List \<alpha>"} are
  polymorphic in it. Every level declares the symbols alike, so one level up the same symbols build
  lists of types, polymorphic in the kind of the elements. Heterogeneous lists are indexed by such
  lists of types: @{text "hcons : \<forall>\<alpha> : \<U>. \<forall>\<alpha>s : List \<U>. \<alpha> \<times> HList \<alpha>s \<rightarrow> HList (cons\<langle>\<U>\<rangle>(\<alpha>, \<alpha>s))"}
  records the type of each element in the index. The length of a list of types of any kind
  @{text \<kappa>} has the type @{text "Len\<langle>\<kappa>\<rangle>(\<alpha>s)"}, which records the list (see below), and
  @{text len_nat} forgets the list. Variables are natural numbers.\<close>

datatype example_symbol =
  Univ | Nat_type | Nat_zero | Nat_suc | List_type | List_nil | List_cons |
  HList_type | HList_nil | HList_cons | Len_type | Len_nil | Len_cons | HList_length | Len_nat

text \<open>The terms are written as in TF1, with the type arguments in angle brackets and the term
  arguments in parentheses. A list of types of kind @{text \<U>} is written
  @{text "\<llangle>\<tau>\<^sub>1, \<dots>, \<tau>\<^sub>n\<rrangle>"}.\<close>

abbreviation univ :: "(example_symbol, nat) lterm" (\<open>\<U>\<close>) where
  "\<U> \<equiv> LFun Univ []"

abbreviation nat_type :: "(example_symbol, nat) lterm" (\<open>Nat\<close>) where
  "Nat \<equiv> LFun Nat_type []"

abbreviation list_type :: "(example_symbol, nat) lterm \<Rightarrow> (example_symbol, nat) lterm"
  (\<open>List _\<close> [1000] 1000)
where
  "List \<tau> \<equiv> LFun List_type [(0, \<tau>)]"

abbreviation nat_zero :: "(example_symbol, nat) lterm" (\<open>zero\<close>) where
  "zero \<equiv> LFun Nat_zero []"

abbreviation nat_suc :: "(example_symbol, nat) lterm \<Rightarrow> (example_symbol, nat) lterm"
  (\<open>suc'(_')\<close>)
where
  "suc(n) \<equiv> LFun Nat_suc [(0, n)]"

abbreviation list_nil :: "(example_symbol, nat) lterm \<Rightarrow> (example_symbol, nat) lterm"
  (\<open>nil\<langle>_\<rangle>\<close>)
where
  "nil\<langle>\<tau>\<rangle> \<equiv> LFun List_nil [(1, \<tau>)]"

abbreviation list_cons ::
  "(example_symbol, nat) lterm \<Rightarrow> (example_symbol, nat) lterm \<Rightarrow> (example_symbol, nat) lterm \<Rightarrow>
    (example_symbol, nat) lterm"
  (\<open>cons\<langle>_\<rangle>'(_,/ _')\<close>)
where
  "cons\<langle>\<tau>\<rangle>(t, ts) \<equiv> LFun List_cons [(1, \<tau>), (0, t), (0, ts)]"

abbreviation hlist_type :: "(example_symbol, nat) lterm \<Rightarrow> (example_symbol, nat) lterm"
  (\<open>HList _\<close> [1000] 1000)
where
  "HList \<tau>s \<equiv> LFun HList_type [(0, \<tau>s)]"

abbreviation hlist_nil :: "(example_symbol, nat) lterm" (\<open>hnil\<close>) where
  "hnil \<equiv> LFun HList_nil []"

abbreviation hlist_cons ::
  "(example_symbol, nat) lterm \<Rightarrow> (example_symbol, nat) lterm \<Rightarrow> (example_symbol, nat) lterm \<Rightarrow>
    (example_symbol, nat) lterm \<Rightarrow> (example_symbol, nat) lterm"
  (\<open>hcons\<langle>_,/ _\<rangle>'(_,/ _')\<close>)
where
  "hcons\<langle>\<tau>, \<tau>s\<rangle>(t, ts) \<equiv> LFun HList_cons [(1, \<tau>), (1, \<tau>s), (0, t), (0, ts)]"

abbreviation len_type ::
  "(example_symbol, nat) lterm \<Rightarrow> (example_symbol, nat) lterm \<Rightarrow> (example_symbol, nat) lterm"
  (\<open>Len\<langle>_\<rangle>'(_')\<close>)
where
  "Len\<langle>\<kappa>\<rangle>(\<alpha>s) \<equiv> LFun Len_type [(1, \<kappa>), (0, \<alpha>s)]"

abbreviation len_nil :: "(example_symbol, nat) lterm \<Rightarrow> (example_symbol, nat) lterm"
  (\<open>nil'_len\<langle>_\<rangle>\<close>)
where
  "nil_len\<langle>\<kappa>\<rangle> \<equiv> LFun Len_nil [(2, \<kappa>)]"

abbreviation len_cons ::
  "(example_symbol, nat) lterm \<Rightarrow> (example_symbol, nat) lterm \<Rightarrow> (example_symbol, nat) lterm \<Rightarrow>
    (example_symbol, nat) lterm \<Rightarrow> (example_symbol, nat) lterm"
  (\<open>cons'_len\<langle>_,/ _,/ _\<rangle>'(_')\<close>)
where
  "cons_len\<langle>\<kappa>, \<alpha>, \<alpha>s\<rangle>(n) \<equiv> LFun Len_cons [(2, \<kappa>), (1, \<alpha>), (1, \<alpha>s), (0, n)]"

abbreviation hlist_length ::
  "(example_symbol, nat) lterm \<Rightarrow> (example_symbol, nat) lterm \<Rightarrow> (example_symbol, nat) lterm"
  (\<open>hlength\<langle>_\<rangle>'(_')\<close>)
where
  "hlength\<langle>\<alpha>s\<rangle>(ts) \<equiv> LFun HList_length [(1, \<alpha>s), (0, ts)]"

abbreviation len_nat ::
  "(example_symbol, nat) lterm \<Rightarrow> (example_symbol, nat) lterm \<Rightarrow> (example_symbol, nat) lterm \<Rightarrow>
    (example_symbol, nat) lterm"
  (\<open>len'_nat\<langle>_,/ _\<rangle>'(_')\<close>)
where
  "len_nat\<langle>\<kappa>, \<alpha>s\<rangle>(n) \<equiv> LFun Len_nat [(2, \<kappa>), (1, \<alpha>s), (0, n)]"

syntax
  "_type_list" :: "args \<Rightarrow> (example_symbol, nat) lterm" (\<open>\<llangle>(_)\<rrangle>\<close>)
  "_type_nil" :: "(example_symbol, nat) lterm" (\<open>\<llangle>\<rrangle>\<close>)
syntax_consts
  "_type_list" \<rightleftharpoons> list_cons and
  "_type_nil" \<rightleftharpoons> list_nil
translations
  "\<llangle>\<tau>, \<tau>s\<rrangle>" \<rightleftharpoons> "CONST list_cons CONST univ \<tau> \<llangle>\<tau>s\<rrangle>"
  "\<llangle>\<tau>\<rrangle>" \<rightleftharpoons> "CONST list_cons CONST univ \<tau> \<llangle>\<rrangle>"
  "\<llangle>\<rrangle>" \<rightleftharpoons> "CONST list_nil CONST univ"

text \<open>A declaration lists the arguments with their offsets, binders and types. The lengths are
  kind-polymorphic: @{text "Len\<langle>\<kappa>\<rangle>(\<alpha>s)"} is the type of the length of the list @{text \<alpha>s} of types
  of kind @{text \<kappa>}, with the values @{text "nil_len\<langle>\<kappa>\<rangle> : Len\<langle>\<kappa>\<rangle>(nil\<langle>\<kappa>\<rangle>)"} and
  @{text "cons_len : \<forall>\<kappa> : \<U>. \<forall>\<alpha> : \<kappa>. \<forall>\<alpha>s : List \<kappa>. Len\<langle>\<kappa>\<rangle>(\<alpha>s) \<rightarrow> Len\<langle>\<kappa>\<rangle>(cons\<langle>\<kappa>\<rangle>(\<alpha>, \<alpha>s))"}. The
  kind of the type parameter @{text \<alpha>} of @{text cons_len} is its kind parameter @{text \<kappa>}, so one
  symbol counts the elements of the lists of types of every kind. The length of a heterogeneous
  list, @{text "hlength : \<forall>\<alpha>s : List \<U>. HList \<alpha>s \<rightarrow> Len\<langle>\<U>\<rangle>(\<alpha>s)"}, has the type of the length of
  its index. The map @{text "len_nat : \<forall>\<kappa> : \<U>. \<forall>\<alpha>s : List \<kappa>. Len\<langle>\<kappa>\<rangle>(\<alpha>s) \<rightarrow> Nat"}
  forgets the list that a length records.\<close>

fun example_ldecl ::
  "nat \<Rightarrow> example_symbol \<Rightarrow>
    ((nat \<times> nat option \<times> (example_symbol, nat) lterm) list \<times> (example_symbol, nat) lterm) option"
where
  "example_ldecl l Univ = Some ([], \<U>)"
| "example_ldecl l Nat_type = Some ([], \<U>)"
| "example_ldecl l Nat_zero = Some ([], Nat)"
| "example_ldecl l Nat_suc = Some ([(0, None, Nat)], Nat)"
| "example_ldecl l List_type = Some ([(0, None, \<U>)], \<U>)"
| "example_ldecl l List_nil = Some ([(1, Some 0, \<U>)], List (LVar 0))"
| "example_ldecl l List_cons =
    Some ([(1, Some 0, \<U>), (0, None, LVar 0), (0, None, List (LVar 0))], List (LVar 0))"
| "example_ldecl l HList_type = Some ([(0, None, List \<U>)], \<U>)"
| "example_ldecl l HList_nil = Some ([], HList \<llangle>\<rrangle>)"
| "example_ldecl l HList_cons =
    Some ([(1, Some 0, \<U>), (1, Some 1, List \<U>), (0, None, LVar 0), (0, None, HList (LVar 1))],
      HList (cons\<langle>\<U>\<rangle>(LVar 0, LVar 1)))"
| "example_ldecl l Len_type = Some ([(1, Some 0, \<U>), (0, None, List (LVar 0))], \<U>)"
| "example_ldecl l Len_nil = Some ([(2, Some 0, \<U>)], Len\<langle>LVar 0\<rangle>(nil\<langle>LVar 0\<rangle>))"
| "example_ldecl l Len_cons =
    Some ([(2, Some 0, \<U>), (1, Some 1, LVar 0), (1, Some 2, List (LVar 0)),
        (0, None, Len\<langle>LVar 0\<rangle>(LVar 2))],
      Len\<langle>LVar 0\<rangle>(cons\<langle>LVar 0\<rangle>(LVar 1, LVar 2)))"
| "example_ldecl l HList_length =
    Some ([(1, Some 0, List \<U>), (0, None, HList (LVar 0))], Len\<langle>\<U>\<rangle>(LVar 0))"
| "example_ldecl l Len_nat =
    Some ([(2, Some 0, \<U>), (1, Some 1, List (LVar 0)), (0, None, Len\<langle>LVar 0\<rangle>(LVar 1))], Nat)"

text \<open>The typing is set up as in \<open>Monomorphic_Nonground_Term_Examples\<close>, by interpreting
  @{locale lterm_tf1_type_system} with the declarations of all levels. Its assumptions on the
  binders and the parameters hold by cases on the declarations.\<close>

interpretation example: lterm_tf1_type_system example_ldecl
  by unfold_locales (auto simp: lbinders_def less_Suc_eq nth_Cons' elim!: example_ldecl.elims)

text \<open>@{text \<U>} is a kind on every level with two levels below it, since
  @{text "zero : Nat : \<U>"}.\<close>

lemma is_kind_univ [simp]: "example.lterm.is_kind (Inr (Suc (Suc l), \<U>))"
  unfolding example.is_kind_Inr_iff
  by (rule exI[of _ Nat], rule exI[of _ zero]) (simp add: example.welltyped_LFun_iff)

text \<open>Unlike in the monomorphic and polymorphic examples, the welltypedness of the declared result
  types is a separate interpretation, @{locale lterm_tf1_welltyped_signature}, which gives the
  typed IMGUs.\<close>

interpretation example: lterm_tf1_welltyped_signature example_ldecl
  by
    unfold_locales
    (elim example_ldecl.elims;
      simp add: example.lparams_def example.is_welltyped_LFun_iff example.welltyped_LVar_iff
        example.welltyped_LFun_inst_iff)

text \<open>The typing judgement: on level @{text l}, the term @{text t} has the type @{text \<tau>} one
  level up. A variable has the type that the environment gives it, so assumptions about the
  environment are judgements about variables.\<close>

named_notation welltyped_on: example.welltyped_on

text \<open>@{text \<U>} has the type @{text \<U>} one level up, on every level.\<close>

lemma "\<V> \<turnstile>\<^bsub>l\<^esub> \<U> : \<U>"
  by (simp add: example.welltyped_LFun_iff)

text \<open>A list of natural numbers is welltyped in every environment, since it has no variables.\<close>

lemma "\<V> \<turnstile>\<^bsub>0\<^esub> cons\<langle>Nat\<rangle>(zero, nil\<langle>Nat\<rangle>) : List Nat"
  by (simp add: example.welltyped_LFun_inst_iff)

text \<open>A list with a variable element type: if @{text \<alpha>} is a type, @{text x} an element of type
  @{text \<alpha>} and @{text xs} a list of type @{text "List \<alpha>"}, then @{text "cons\<langle>\<alpha>\<rangle>(x, xs)"} is a list
  of type @{text "List \<alpha>"}.\<close>

lemma
  assumes
    "\<V> \<turnstile>\<^bsub>1\<^esub> LVar \<alpha> : \<U>" "\<V> \<turnstile>\<^bsub>0\<^esub> LVar x : LVar \<alpha>"
    "\<V> \<turnstile>\<^bsub>0\<^esub> LVar xs : List (LVar \<alpha>)"
  shows "\<V> \<turnstile>\<^bsub>0\<^esub> cons\<langle>LVar \<alpha>\<rangle>(LVar x, LVar xs) : List (LVar \<alpha>)"
  using assms
  by (auto simp: example.welltyped_LFun_iff example.welltyped_LVar_iff
      example.is_welltyped_LFun_iff example.is_welltyped_LVar_iff)

lemma
  assumes "\<V> \<turnstile>\<^bsub>1\<^esub> LVar \<alpha> : \<U>"
  shows "\<V> \<turnstile>\<^bsub>1\<^esub> List (LVar \<alpha>) : \<U>"
  using assms
  by (auto simp: example.welltyped_LFun_iff example.welltyped_LVar_iff)

text \<open>The type argument fixes the types of the arguments: @{text "cons\<langle>Nat\<rangle>"} does not take a list
  as its first argument.\<close>

lemma "\<not> \<V> \<turnstile>\<^bsub>0\<^esub> cons\<langle>Nat\<rangle>(nil\<langle>Nat\<rangle>, nil\<langle>Nat\<rangle>) : \<tau>"
  by (auto simp: example.welltyped_LFun_iff)

text \<open>A list of types of an arbitrary kind: if @{text \<kappa>} is a kind and @{text \<alpha>} a type of kind
  @{text \<kappa>}, then @{text "cons\<langle>\<kappa>\<rangle>(\<alpha>, nil\<langle>\<kappa>\<rangle>)"} is a list of types of kind @{text "List \<kappa>"}. The kind
  variable @{text \<kappa>} is the type argument of @{text cons} one level up, and it links the kind of
  the element, the kind of the tail and the kind of the list.\<close>

lemma
  assumes "\<V> \<turnstile>\<^bsub>2\<^esub> LVar \<kappa> : \<U>" "\<V> \<turnstile>\<^bsub>1\<^esub> LVar \<alpha> : LVar \<kappa>"
  shows "\<V> \<turnstile>\<^bsub>1\<^esub> cons\<langle>LVar \<kappa>\<rangle>(LVar \<alpha>, nil\<langle>LVar \<kappa>\<rangle>) : List (LVar \<kappa>)"
  using assms
  by (simp add: example.welltyped_LFun_inst_iff example.welltyped_LVar_iff
      example.is_welltyped_LVar_iff example.is_welltyped_LFun_inst_iff
      numeral_2_eq_2 numeral_3_eq_3)

text \<open>The elements of a list of types have one kind: a list of types of kind @{text \<kappa>} does not
  take a list of types of kind @{text \<U>} as its tail, in any environment.\<close>

lemma "\<not> \<V> \<turnstile>\<^bsub>1\<^esub> cons\<langle>LVar \<kappa>\<rangle>(LVar \<alpha>, \<llangle>\<rrangle>) : \<tau>"
  by (auto simp: example.welltyped_LFun_iff)

text \<open>Lists of types also work on concrete types: @{text "\<llangle>Nat, List Nat\<rrangle>"} is a list of types of
  kind @{text "List \<U>"}.\<close>

lemma "\<V> \<turnstile>\<^bsub>1\<^esub> \<llangle>Nat, List Nat\<rrangle> : List \<U>"
  by (simp add: example.welltyped_LFun_inst_iff)

text \<open>They index heterogeneous lists: the heterogeneous list of @{text zero} and of the empty list
  @{text "nil\<langle>Nat\<rangle>"} has the type @{text "HList \<llangle>Nat, List Nat\<rrangle>"}, which records that its first
  element is a natural number and its second a list of natural numbers.\<close>

lemma
  "\<V> \<turnstile>\<^bsub>0\<^esub> hcons\<langle>Nat, \<llangle>List Nat\<rrangle>\<rangle>(zero, hcons\<langle>List Nat, \<llangle>\<rrangle>\<rangle>(cons\<langle>Nat\<rangle>(zero, nil\<langle>Nat\<rangle>), hnil)) :
    HList \<llangle>Nat, List Nat\<rrangle>"
  by (simp add: example.welltyped_LFun_inst_iff)

text \<open>The index fixes the types of the elements: @{text "hcons\<langle>Nat, \<llangle>\<rrangle>\<rangle>"} does not take a list of
  natural numbers as its element, in any environment.\<close>

lemma "\<not> \<V> \<turnstile>\<^bsub>0\<^esub> hcons\<langle>Nat, \<llangle>\<rrangle>\<rangle>(nil\<langle>Nat\<rangle>, hnil) : \<tau>"
  by (simp add: example.welltyped_LFun_inst_iff)

text \<open>The length of the index of the heterogeneous list above is two, and computing the length of
  the heterogeneous list gives a value of the same type.\<close>

lemma "\<V> \<turnstile>\<^bsub>0\<^esub> cons_len\<langle>\<U>, Nat, \<llangle>List Nat\<rrangle>\<rangle>(cons_len\<langle>\<U>, List Nat, \<llangle>\<rrangle>\<rangle>(nil_len\<langle>\<U>\<rangle>)) :
  Len\<langle>\<U>\<rangle>(\<llangle>Nat, List Nat\<rrangle>)"
  by (simp add: example.welltyped_LFun_inst_iff)

lemma
  "\<V> \<turnstile>\<^bsub>0\<^esub> hlength\<langle>\<llangle>Nat, List Nat\<rrangle>\<rangle>(hcons\<langle>Nat, \<llangle>List Nat\<rrangle>\<rangle>(zero,
    hcons\<langle>List Nat, \<llangle>\<rrangle>\<rangle>(cons\<langle>Nat\<rangle>(zero, nil\<langle>Nat\<rangle>), hnil))) : Len\<langle>\<U>\<rangle>(\<llangle>Nat, List Nat\<rrangle>)"
  by (simp add: example.welltyped_LFun_inst_iff)

text \<open>The same symbols count a list of indices of heterogeneous lists, of kind
  @{text "List (List \<U>)"}: here the type parameter of @{text cons_len} is the index
  @{text "\<llangle>Nat\<rrangle>"} of kind @{text "List \<U>"}.\<close>

lemma "\<V> \<turnstile>\<^bsub>0\<^esub> cons_len\<langle>List \<U>, \<llangle>Nat\<rrangle>, nil\<langle>List \<U>\<rangle>\<rangle>(nil_len\<langle>List \<U>\<rangle>) :
  Len\<langle>List \<U>\<rangle>(cons\<langle>List \<U>\<rangle>(\<llangle>Nat\<rrangle>, nil\<langle>List \<U>\<rangle>))"
  by (simp add: example.welltyped_LFun_inst_iff)

text \<open>The kind parameter fixes the kind of the element: an index of kind @{text "List \<U>"} is no
  element of a list of types of kind @{text \<U>}. The length fixes the tail: the length of the empty
  list is no length of @{text "\<llangle>Nat\<rrangle>"}. Both hold in any environment.\<close>

lemma "\<not> \<V> \<turnstile>\<^bsub>0\<^esub> cons_len\<langle>\<U>, \<llangle>Nat\<rrangle>, \<llangle>\<rrangle>\<rangle>(nil_len\<langle>\<U>\<rangle>) : \<tau>"
  by (simp add: example.welltyped_LFun_inst_iff)

lemma "\<not> \<V> \<turnstile>\<^bsub>0\<^esub> cons_len\<langle>\<U>, Nat, \<llangle>Nat\<rrangle>\<rangle>(nil_len\<langle>\<U>\<rangle>) : \<tau>"
  by (simp add: example.welltyped_LFun_inst_iff)

text \<open>Two is a natural number, and so is the length of a list of types once @{text len_nat} has
  forgotten the list: the length of @{text "\<llangle>Nat, Nat\<rrangle>"} has the type
  @{text "Len\<langle>\<U>\<rangle>(\<llangle>Nat, Nat\<rrangle>)"}, and forgetting the list gives a value of type @{text Nat}, as for
  the length of a heterogeneous list.\<close>

lemma "\<V> \<turnstile>\<^bsub>0\<^esub> suc(suc(zero)) : Nat"
  by (simp add: example.welltyped_LFun_inst_iff)

lemma "\<V> \<turnstile>\<^bsub>0\<^esub> cons_len\<langle>\<U>, Nat, \<llangle>Nat\<rrangle>\<rangle>(cons_len\<langle>\<U>, Nat, \<llangle>\<rrangle>\<rangle>(nil_len\<langle>\<U>\<rangle>)) :
  Len\<langle>\<U>\<rangle>(\<llangle>Nat, Nat\<rrangle>)"
  by (simp add: example.welltyped_LFun_inst_iff)

lemma
  "\<V> \<turnstile>\<^bsub>0\<^esub> len_nat\<langle>\<U>, \<llangle>Nat, Nat\<rrangle>\<rangle>(cons_len\<langle>\<U>, Nat, \<llangle>Nat\<rrangle>\<rangle>(cons_len\<langle>\<U>, Nat, \<llangle>\<rrangle>\<rangle>(nil_len\<langle>\<U>\<rangle>))) :
    Nat"
  by (simp add: example.welltyped_LFun_inst_iff)

lemma
  "\<V> \<turnstile>\<^bsub>0\<^esub> len_nat\<langle>\<U>, \<llangle>Nat, List Nat\<rrangle>\<rangle>(hlength\<langle>\<llangle>Nat, List Nat\<rrangle>\<rangle>(hcons\<langle>Nat, \<llangle>List Nat\<rrangle>\<rangle>(zero,
    hcons\<langle>List Nat, \<llangle>\<rrangle>\<rangle>(cons\<langle>Nat\<rangle>(zero, nil\<langle>Nat\<rangle>), hnil)))) : Nat"
  by (simp add: example.welltyped_LFun_inst_iff)


section \<open>A Knuth--Bendix order for the example\<close>

text \<open>The precedence compares the shapes by their levels, their symbols and the offsets of their
  arguments: it is the lexicographic extension of @{term "(<) :: nat \<Rightarrow> nat \<Rightarrow> bool"} along keys of
  the shapes, which distinct shapes do not share, with the length-lexicographic extension on the
  offsets.\<close>

fun symbol_rank :: "example_symbol \<Rightarrow> nat" where
  "symbol_rank Univ = 0"
| "symbol_rank Nat_type = 1"
| "symbol_rank Nat_zero = 2"
| "symbol_rank List_type = 3"
| "symbol_rank List_nil = 4"
| "symbol_rank List_cons = 5"
| "symbol_rank HList_type = 6"
| "symbol_rank HList_nil = 7"
| "symbol_rank HList_cons = 8"
| "symbol_rank Len_type = 9"
| "symbol_rank Len_nil = 10"
| "symbol_rank Len_cons = 11"
| "symbol_rank HList_length = 12"
| "symbol_rank Nat_suc = 13"
| "symbol_rank Len_nat = 14"

fun shape_key :: "nat \<times> example_symbol \<times> nat list \<Rightarrow> nat \<times> nat \<times> nat list" where
  "shape_key (l, f, ds) = (l, symbol_rank f, ds)"

interpretation offset_order: total_wellfounded_length_lexicographic_extension where
  less = "(<) :: nat \<Rightarrow> nat \<Rightarrow> bool" and to_list = "\<lambda>x. x"
  by unfold_locales

interpretation symbol_order: total_wellfounded_lexicographic_extension where
  less\<^sub>1 = "(<) :: nat \<Rightarrow> nat \<Rightarrow> bool" and
  less\<^sub>2 = offset_order.length_lexicographic_extension and
  to_pair = "\<lambda>x. x"
  by unfold_locales

interpretation example_prec: total_wellfounded_lexicographic_extension where
  less\<^sub>1 = "(<) :: nat \<Rightarrow> nat \<Rightarrow> bool" and less\<^sub>2 = symbol_order.lexicographic_extension and
  to_pair = shape_key
proof unfold_locales

  have "symbol_rank f = symbol_rank f' \<Longrightarrow> f = f'" for f f'
    by (cases f; cases f') simp_all

  then show "inj shape_key"
    unfolding inj_def
    by auto
qed

text \<open>The order is set up as in \<open>Monomorphic_Nonground_Term_Examples\<close>, on the terms of every
  level.\<close>

interpretation example: lterm_ground_total_kbo where
  less_prec = example_prec.lexicographic_extension and shape_weight = "const 1" and
  var_weight = 1
  by unfold_locales simp_all

text \<open>With infinitely many variables, the terms of level @{text 0} are renamed apart. This comes
  after the order, whose instances are more general in the type of the variables.\<close>

interpretation example: lterm_tf1_infinite_type_system example_ldecl
  by unfold_locales


section \<open>Inhabited types\<close>

text \<open>@{text \<U>} is the only kind: the type of the type of a ground term is @{text \<U>}.\<close>

lemma example_kind:
  assumes "example.lterm.is_kind (Inr (Suc (Suc l), K))"
  shows "K = \<U>"
proof -

  obtain \<tau> t where
    "lterm.all_vars (l, t) = {}" and t: "Map.empty \<turnstile>\<^bsub>l\<^esub> t : \<tau>" and \<tau>: "Map.empty \<turnstile>\<^bsub>Suc l\<^esub> \<tau> : K"
    using assms
    unfolding example.is_kind_Inr_iff
    by blast

  then obtain f ts where "t = LFun f ts"
    by (cases t) auto

  with t \<tau> show ?thesis
    by (cases f) (auto simp: example.welltyped_LFun_iff)
qed

text \<open>The length of every ground list of types of a kind has a ground value, by induction on the
  list.\<close>

lemma example_len_inhabited:
  assumes
    "lterm.all_vars (Suc l, \<alpha>s) = {}" "\<V> \<turnstile>\<^bsub>Suc l\<^esub> \<alpha>s : List \<kappa>"
    "\<V> \<turnstile>\<^bsub>Suc (Suc l)\<^esub> \<kappa> : \<U>"
  shows "\<exists>n. lterm.all_vars (l, n) = {} \<and> \<V> \<turnstile>\<^bsub>l\<^esub> n : Len\<langle>\<kappa>\<rangle>(\<alpha>s)"
  using assms
proof (induction \<alpha>s)
  case (LFun f as)

  then have ground: "\<forall>(d, t) \<in> set as. lterm.all_vars (Suc (l + d), t) = {}"
    by auto

  show ?case
  proof (cases f)
    case List_nil

    then have "as = [(1, \<kappa>)]"
      using LFun.prems(2)
      by (auto simp: example.welltyped_LFun_inst_iff list_all2_Cons1)

    then show ?thesis
      unfolding List_nil
      using LFun.prems(3) ground
      by (intro exI[of _ "nil_len\<langle>\<kappa>\<rangle>"]) (auto simp: example.welltyped_LFun_inst_iff numeral_2_eq_2)
  next
    case List_cons

    then obtain \<alpha> \<alpha>s' where
      as: "as = [(1, \<kappa>), (0, \<alpha>), (0, \<alpha>s')]" and
      \<alpha>: "\<V> \<turnstile>\<^bsub>Suc l\<^esub> \<alpha> : \<kappa>" and \<alpha>s': "\<V> \<turnstile>\<^bsub>Suc l\<^esub> \<alpha>s' : List \<kappa>"
      using LFun.prems(2)
      by (auto simp: example.welltyped_LFun_inst_iff list_all2_Cons1)

    obtain n' where n': "lterm.all_vars (l, n') = {}" "\<V> \<turnstile>\<^bsub>l\<^esub> n' : Len\<langle>\<kappa>\<rangle>(\<alpha>s')"
      using LFun.IH[of "(0, \<alpha>s')" \<alpha>s'] ground \<alpha>s' LFun.prems(3)
      unfolding as
      by auto

    show ?thesis
      unfolding List_cons as
      using n' \<alpha> \<alpha>s' LFun.prems(3) ground[unfolded as]
      by (intro exI[of _ "cons_len\<langle>\<kappa>, \<alpha>, \<alpha>s'\<rangle>(n')"])
        (auto simp: example.welltyped_LFun_inst_iff numeral_2_eq_2)
  qed (use LFun.prems(2) in \<open>auto simp: example.welltyped_LFun_iff\<close>)
qed simp

text \<open>Every ground type of kind @{text \<U>} has a ground term: @{text \<U>} has @{text Nat},
  @{text Nat} has @{text zero}, @{text "List \<tau>"} has @{text "nil\<langle>\<tau>\<rangle>"} and
  @{text "Len\<langle>\<kappa>\<rangle>(\<tau>s)"} the length of @{text \<tau>s}. A heterogeneous list type @{text "HList \<tau>s"} has
  one if every element type of @{text \<tau>s} has one, so the induction also covers the lists of types
  of kind @{text \<U>}.\<close>

lemma example_inhabited:
  assumes "lterm.all_vars (Suc l, \<tau>) = {}"
  shows
    "(\<V> \<turnstile>\<^bsub>Suc l\<^esub> \<tau> : \<U> \<longrightarrow> (\<exists>t. lterm.all_vars (l, t) = {} \<and> \<V> \<turnstile>\<^bsub>l\<^esub> t : \<tau>)) \<and>
      (\<V> \<turnstile>\<^bsub>Suc l\<^esub> \<tau> : List \<U> \<longrightarrow> (\<exists>t. lterm.all_vars (l, t) = {} \<and> \<V> \<turnstile>\<^bsub>l\<^esub> t : HList \<tau>))"
  using assms
proof (induction \<tau>)
  case (LFun f as)

  then have ground: "\<forall>(d, t) \<in> set as. lterm.all_vars (Suc (l + d), t) = {}"
    by auto

  show ?case
  proof (cases f)
    case Univ

    show ?thesis
      unfolding Univ
      by (auto simp: example.welltyped_LFun_iff intro!: exI[of _ Nat])
  next
    case Nat_type

    show ?thesis
      unfolding Nat_type
      by (auto simp: example.welltyped_LFun_iff intro!: exI[of _ zero])
  next
    case List_type

    show ?thesis
      unfolding List_type
      using ground
      by (auto simp: example.welltyped_LFun_inst_iff list_all2_Cons1
          intro!: exI[of _ "LFun List_nil (map (apfst Suc) as)"])
  next
    case List_nil

    show ?thesis
      unfolding List_nil
      by (auto simp: example.welltyped_LFun_inst_iff list_all2_Cons1 intro!: exI[of _ hnil])
  next
    case List_cons

    show ?thesis
    proof (intro conjI impI)
      assume "\<V> \<turnstile>\<^bsub>Suc l\<^esub> LFun f as : \<U>"

      then show "\<exists>t. lterm.all_vars (l, t) = {} \<and> \<V> \<turnstile>\<^bsub>l\<^esub> t : LFun f as"
        unfolding List_cons
        by (auto simp: example.welltyped_LFun_inst_iff)
    next
      assume "\<V> \<turnstile>\<^bsub>Suc l\<^esub> LFun f as : List \<U>"

      then obtain \<tau>\<^sub>1 \<tau>s where
        as: "as = [(1, \<U>), (0, \<tau>\<^sub>1), (0, \<tau>s)]" and
        \<tau>\<^sub>1: "\<V> \<turnstile>\<^bsub>Suc l\<^esub> \<tau>\<^sub>1 : \<U>" and \<tau>s: "\<V> \<turnstile>\<^bsub>Suc l\<^esub> \<tau>s : List \<U>"
        unfolding List_cons
        by (auto simp: example.welltyped_LFun_inst_iff list_all2_Cons1)

      obtain t\<^sub>1 where t\<^sub>1: "lterm.all_vars (l, t\<^sub>1) = {}" "\<V> \<turnstile>\<^bsub>l\<^esub> t\<^sub>1 : \<tau>\<^sub>1"
        using LFun.IH[of "(0, \<tau>\<^sub>1)" \<tau>\<^sub>1] ground \<tau>\<^sub>1
        unfolding as
        by auto

      obtain ts' where ts': "lterm.all_vars (l, ts') = {}" "\<V> \<turnstile>\<^bsub>l\<^esub> ts' : HList \<tau>s"
        using LFun.IH[of "(0, \<tau>s)" \<tau>s] ground \<tau>s
        unfolding as
        by auto

      show "\<exists>t. lterm.all_vars (l, t) = {} \<and> \<V> \<turnstile>\<^bsub>l\<^esub> t : HList (LFun f as)"
        unfolding List_cons as
        using t\<^sub>1 ts' \<tau>\<^sub>1 \<tau>s ground[unfolded as]
        by (intro exI[of _ "hcons\<langle>\<tau>\<^sub>1, \<tau>s\<rangle>(t\<^sub>1, ts')"])
          (auto simp: example.welltyped_LFun_inst_iff)
    qed
  next
    case HList_type

    show ?thesis
    proof (intro conjI impI)
      assume "\<V> \<turnstile>\<^bsub>Suc l\<^esub> LFun f as : \<U>"

      then obtain \<tau>s where as: "as = [(0, \<tau>s)]" and \<tau>s: "\<V> \<turnstile>\<^bsub>Suc l\<^esub> \<tau>s : List \<U>"
        unfolding HList_type
        by (auto simp: example.welltyped_LFun_inst_iff list_all2_Cons1)

      then show "\<exists>t. lterm.all_vars (l, t) = {} \<and> \<V> \<turnstile>\<^bsub>l\<^esub> t : LFun f as"
        using LFun.IH[of "(0, \<tau>s)" \<tau>s] ground
        unfolding HList_type
        by auto
    next
      assume "\<V> \<turnstile>\<^bsub>Suc l\<^esub> LFun f as : List \<U>"

      then show "\<exists>t. lterm.all_vars (l, t) = {} \<and> \<V> \<turnstile>\<^bsub>l\<^esub> t : HList (LFun f as)"
        unfolding HList_type
        by (auto simp: example.welltyped_LFun_inst_iff)
    qed
  next
    case Len_type

    show ?thesis
    proof (intro conjI impI)
      assume "\<V> \<turnstile>\<^bsub>Suc l\<^esub> LFun f as : \<U>"

      then obtain \<kappa> \<alpha>s where
        as: "as = [(1, \<kappa>), (0, \<alpha>s)]" and
        \<kappa>: "\<V> \<turnstile>\<^bsub>Suc (Suc l)\<^esub> \<kappa> : \<U>" and \<alpha>s: "\<V> \<turnstile>\<^bsub>Suc l\<^esub> \<alpha>s : List \<kappa>"
        unfolding Len_type
        by (auto simp: example.welltyped_LFun_inst_iff list_all2_Cons1)

      then show "\<exists>t. lterm.all_vars (l, t) = {} \<and> \<V> \<turnstile>\<^bsub>l\<^esub> t : LFun f as"
        using example_len_inhabited[of l \<alpha>s \<V> \<kappa>] ground
        unfolding Len_type as
        by simp
    next
      assume "\<V> \<turnstile>\<^bsub>Suc l\<^esub> LFun f as : List \<U>"

      then show "\<exists>t. lterm.all_vars (l, t) = {} \<and> \<V> \<turnstile>\<^bsub>l\<^esub> t : HList (LFun f as)"
        unfolding Len_type
        by (auto simp: example.welltyped_LFun_inst_iff)
    qed
  qed (auto simp: example.welltyped_LFun_inst_iff)
qed simp

text \<open>So every variable of a ground type has a ground instance of its type.\<close>

interpretation example: lterm_tf1_inhabited_type_system example_ldecl
proof unfold_locales
  fix \<V> l \<tau> K
  assume
    ground: "lterm.is_ground (Suc l, \<tau>)" and
    \<tau>: "\<V> \<turnstile>\<^bsub>Suc l\<^esub> \<tau> : K" and
    K: "example.lterm.is_kind (Inr (Suc (Suc l), K))"

  have "K = \<U>"
    using K
    by (rule example_kind)

  then show "\<exists>t. lterm.is_ground (l, t) \<and> \<V> \<turnstile>\<^bsub>l\<^esub> t : \<tau>"
    using example_inhabited[where l = l and \<tau> = \<tau> and \<V> = \<V>] ground \<tau>
    by simp
qed

end
