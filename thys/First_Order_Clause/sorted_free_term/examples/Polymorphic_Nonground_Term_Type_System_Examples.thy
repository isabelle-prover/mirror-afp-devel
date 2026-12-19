theory Polymorphic_Nonground_Term_Type_System_Examples
  imports
    Sorted_Free_Term_Instances.Polymorphic_Nonground_Term_Type_System
    Abstract_Reduction_Order.Lexicographic_Extensions
begin


section \<open>Examples of TF1 typings\<close>

text \<open>Polymorphic lists of integers: the type constructor @{text List} takes the type of the
  elements as its argument, and the symbols @{text "nil : \<forall>\<alpha>. List \<alpha>"} and
  @{text "cons : \<forall>\<alpha>. \<alpha> \<times> List \<alpha> \<rightarrow> List \<alpha>"} are polymorphic in it. The terms are written as in TF1,
  with the type arguments in angle brackets and the term arguments in parentheses. Type variables
  are natural numbers.\<close>

datatype example_tycon = Int_tycon | List_tycon

datatype example_symbol = Int_zero | List_nil | List_cons

abbreviation int_type :: "(example_tycon, nat) term" (\<open>Int\<close>) where
  "Int \<equiv> Fun Int_tycon []"

abbreviation list_type :: "(example_tycon, nat) term \<Rightarrow> (example_tycon, nat) term"
  (\<open>List _\<close> [1000] 1000) where
  "List \<tau> \<equiv> Fun List_tycon [\<tau>]"

abbreviation int_zero :: "(example_tycon, nat, example_symbol, 'v) pterm" (\<open>zero\<close>) where
  "zero \<equiv> PFun Int_zero [] []"

abbreviation list_nil ::
  "(example_tycon, nat) term \<Rightarrow> (example_tycon, nat, example_symbol, 'v) pterm" (\<open>nil\<langle>_\<rangle>\<close>) where
  "nil\<langle>\<tau>\<rangle> \<equiv> PFun List_nil [\<tau>] []"

abbreviation list_cons ::
  "(example_tycon, nat) term \<Rightarrow> (example_tycon, nat, example_symbol, 'v) pterm \<Rightarrow>
    (example_tycon, nat, example_symbol, 'v) pterm \<Rightarrow> (example_tycon, nat, example_symbol, 'v) pterm"
  (\<open>cons\<langle>_\<rangle>'(_,/ _')\<close>) where
  "cons\<langle>\<tau>\<rangle>(t, ts) \<equiv> PFun List_cons [\<tau>] [t, ts]"

fun example_arity :: "example_tycon \<Rightarrow> nat" where
  "example_arity Int_tycon = 0"
| "example_arity List_tycon = 1"

fun example_decl ::
  "example_symbol \<Rightarrow> (nat list \<times> (example_tycon, nat) term list \<times> (example_tycon, nat) term) option"
  where
  "example_decl Int_zero = Some ([], [], Int)"
| "example_decl List_nil = Some ([0], [], List (Var 0))"
| "example_decl List_cons = Some ([0], [Var 0, List (Var 0)], List (Var 0))"

text \<open>The typing is set up as in \<open>Monomorphic_Nonground_Term_Examples\<close>, by interpreting
  @{locale pterm_tf1_type_system} with the arities and declarations. Its assumptions, that the
  declarations use only their type parameters and have well-kinded result types, hold by cases.\<close>

interpretation example: pterm_tf1_type_system example_arity example_decl
  by unfold_locales (auto elim!: example_decl.elims)

text \<open>The typing judgements: a term has a type, and a type is a type, of kind @{text \<star>}. A variable
  has the type that the environment gives it, so assumptions about the environment are judgements
  about variables.\<close>

named_notation welltyped: example.welltyped_term
named_notation welltyped_type: example.welltyped_type

text \<open>A list of integers is welltyped in every environment, since it has no variables.\<close>

lemma "\<V> \<turnstile> cons\<langle>Int\<rangle>(zero, nil\<langle>Int\<rangle>) : List Int"
  by (auto simp: example.welltyped_PFun_iff example.welltyped_type_iff)

text \<open>A list with a variable element type: if @{text \<alpha>} is a type, @{text x} an element of type
  @{text \<alpha>} and @{text xs} a list of type @{text "List \<alpha>"}, then @{text "cons\<langle>\<alpha>\<rangle>(x, xs)"} is a list
  of type @{text "List \<alpha>"}.\<close>

lemma
  assumes
    "\<V> \<turnstile> Var \<alpha> : \<star>" "\<V> \<turnstile> PVar x : Var \<alpha>" "\<V> \<turnstile> PVar xs : List (Var \<alpha>)"
  shows "\<V> \<turnstile> cons\<langle>Var \<alpha>\<rangle>(PVar x, PVar xs) : List (Var \<alpha>)"
  using assms
  by (auto simp: example.welltyped_PFun_iff example.welltyped_PVar_iff example.welltyped_type_iff)

text \<open>The type argument fixes the types of the arguments: @{text "cons\<langle>Int\<rangle>"} does not take a list
  as its first argument.\<close>

lemma "\<not> \<V> \<turnstile> cons\<langle>Int\<rangle>(nil\<langle>Int\<rangle>, nil\<langle>Int\<rangle>) : \<tau>"
  by (auto simp: example.welltyped_PFun_iff)


section \<open>A Knuth--Bendix order for the example\<close>

text \<open>The precedence compares the shapes by their ranks and then by their numbers of arguments,
  along keys of the shapes as in \<open>Monomorphic_Nonground_Term_Examples\<close>.\<close>

fun shape_key :: "example_tycon \<times> nat + example_symbol \<times> nat \<times> nat \<Rightarrow> nat \<times> nat \<times> nat" where
  "shape_key (Inl (Int_tycon, m)) = (0, m, 0)"
| "shape_key (Inl (List_tycon, m)) = (1, m, 0)"
| "shape_key (Inr (Int_zero, m, n)) = (2, m, n)"
| "shape_key (Inr (List_nil, m, n)) = (3, m, n)"
| "shape_key (Inr (List_cons, m, n)) = (4, m, n)"

interpretation arity_order: total_wellfounded_lexicographic_extension where
  less\<^sub>1 = "(<) :: nat \<Rightarrow> nat \<Rightarrow> bool" and less\<^sub>2 = "(<) :: nat \<Rightarrow> nat \<Rightarrow> bool" and
  to_pair = "\<lambda>x. x"
  by unfold_locales

interpretation example_prec: total_wellfounded_lexicographic_extension where
  less\<^sub>1 = "(<) :: nat \<Rightarrow> nat \<Rightarrow> bool" and less\<^sub>2 = arity_order.lexicographic_extension and
  to_pair = shape_key
proof unfold_locales

  show "inj shape_key"
  proof (rule injI)
    fix s s' :: "example_tycon \<times> nat + example_symbol \<times> nat \<times> nat"
    assume "shape_key s = shape_key s'"

    then show "s = s'"
      by (cases s rule: shape_key.cases; cases s' rule: shape_key.cases) simp_all
  qed
qed

text \<open>The order is set up as in \<open>Monomorphic_Nonground_Term_Examples\<close>, with the shapes of the
  types and of the terms.\<close>

interpretation example: pterm_ground_total_kbo where
  less_prec = example_prec.lexicographic_extension and shape_weight = "const 1" and
  var_weight = 1
  by unfold_locales simp_all

text \<open>A list is above its tail.\<close>

lemma tail_less_cons: "example.pterm.view_less ts cons\<langle>\<tau>\<rangle>(t, ts)"
  using
    example.pterm.less_kbo_Node_if_less_eq_arg[where
      n = "Inr (Term_Node List_cons [\<tau>] [t, ts])" and i = 2, OF example.pterm.kbo.refl]
  unfolding example.pterm.view_less_def
  by simp

text \<open>With infinitely many variables, the terms of the example are renamed apart. This comes after
  the order, whose instances are more general in the type of the variables.\<close>

interpretation example: pterm_tf1_infinite_type_system example_arity example_decl
  by unfold_locales

text \<open>Every kind has a ground type and every ground type has a ground term, so every variable of a
  ground type has a ground instance of its type.\<close>

interpretation example: pterm_tf1_inhabited_type_system example_arity example_decl
proof unfold_locales

  show "\<exists>\<tau> :: (example_tycon, nat) term. vars_term \<tau> = {} \<and> kinded example_arity \<tau>"
    by (intro exI[of _ Int]) simp
next
  fix \<tau> :: "(example_tycon, nat) term"
  assume ground: "vars_term \<tau> = {}" and kinded: "kinded example_arity \<tau>"

  show
    "\<exists>t :: (example_tycon, nat, example_symbol, nat) pterm.
      pterm.is_ground (Inr t) \<and> Map.empty \<turnstile> t : \<tau>"
  proof (cases \<tau>)
    case (Fun g \<tau>s)

    show ?thesis
    proof (cases g)
      case Int_tycon

      with Fun kinded have "\<tau> = Int"
        by simp

      then show ?thesis
        using pterm.is_ground_Node[of "Inr (Term_Node Int_zero [] [])"]
        by (auto simp: example.welltyped_PFun_iff intro!: exI[of _ zero])
    next
      case List_tycon

      with Fun ground kinded obtain \<tau>' where
        "\<tau> = List \<tau>'" "vars_term \<tau>' = {}" "kinded example_arity \<tau>'"
        by (auto simp: length_Suc_conv)

      then show ?thesis
        using pterm.is_ground_Node[of "Inr (Term_Node List_nil [\<tau>'] [])"]
        by (auto simp: example.welltyped_PFun_iff example.welltyped_type_iff
            intro!: exI[of _ "nil\<langle>\<tau>'\<rangle>"] exI[of _ "\<lambda>_. \<tau>'"])
    qed
  qed (use ground in simp)
qed

end
