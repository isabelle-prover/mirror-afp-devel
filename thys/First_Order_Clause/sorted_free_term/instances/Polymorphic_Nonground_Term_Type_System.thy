theory Polymorphic_Nonground_Term_Type_System
  imports
    Polymorphic_Nonground_Term
    Fresh_Identifiers.Fresh_Nat
begin


section \<open>TF1 typing of polymorphic terms\<close>

text \<open>The polymorphic terms carry their type arguments explicitly, as in TF1. Types are expressions
  of @{const Type_Sort}, whose own type is the constant @{text Star}, and the type of a term is a
  type expression. The kind of types is a datatype of its own: with @{typ unit}, the simplifier
  rewrites the hidden @{term "map_sum (\<lambda>x :: unit. x)"} of the type substitution, and its laws no
  longer apply.\<close>

datatype kind = Star

lemma pterm_all_vars_Inl [simp]:
  "pterm.all_vars (Inl \<tau> :: ('tyf, 'tyv, 'f, 'v) pexpr) = Inl ` vars_term \<tau>"
proof (induction \<tau>)
  case (Var a)

  show ?case
    using pterm.all_vars_return[of "Inl a"]
    by simp
next
  case (Fun g \<tau>s)

  have
    "pterm.all_vars (Inl (Fun g \<tau>s) :: ('tyf, 'tyv, 'f, 'v) pexpr) =
      (\<Union>\<tau> \<in> set \<tau>s. pterm.all_vars (Inl \<tau> :: ('tyf, 'tyv, 'f, 'v) pexpr))"
    using pterm.all_vars_Node[of "Inl (Node g \<tau>s) :: ('tyf, 'tyv, 'f, 'v) pexpr_node"]
      pterm_node.to_set_node_args[of "Inl (Node g \<tau>s) :: ('tyf, 'tyv, 'f, 'v) pexpr_node"]
    by simp

  also have "\<dots> = Inl ` vars_term (Fun g \<tau>s)"
    using Fun.IH
    by auto

  finally show ?case .
qed

text \<open>A type is well-kinded if every type constructor is applied to as many types as its arity.\<close>

fun kinded :: "('tyf \<Rightarrow> nat) \<Rightarrow> ('tyf, 'tyv) term \<Rightarrow> bool" where
  "kinded arity (Var \<alpha>) \<longleftrightarrow> True"
| "kinded arity (Fun g \<tau>s) \<longleftrightarrow> length \<tau>s = arity g \<and> (\<forall>\<tau> \<in> set \<tau>s. kinded arity \<tau>)"

text \<open>A TF1 signature gives every type constructor an arity and declares a symbol
  @{text "f : \<forall>\<alpha>s. \<tau>s \<rightarrow> \<tau>"} by its type parameters, the types of its arguments and its result type.
  The types use only the type parameters, and the result type is well-kinded.\<close>

locale pterm_tf1_type_system =
  fixes
    type_arity :: "'tyf \<Rightarrow> nat" and
    decl :: "'f \<Rightarrow> ('tyv list \<times> ('tyf, 'tyv) term list \<times> ('tyf, 'tyv) term) option"
  assumes
    decl_vars:
      "\<And>f \<alpha>s \<tau>s \<tau>. decl f = Some (\<alpha>s, \<tau>s, \<tau>) \<Longrightarrow> \<Union> (vars_term ` set \<tau>s) \<union> vars_term \<tau> \<subseteq> set \<alpha>s" and
    decl_kinded: "\<And>f \<alpha>s \<tau>s \<tau>. decl f = Some (\<alpha>s, \<tau>s, \<tau>) \<Longrightarrow> kinded type_arity \<tau>"
begin

text \<open>As a TF1 signature of the free term stack, the type constructors are kinded by the
  monomorphic signature @{text pterm_kinds}, and @{text pterm_decl} declares the symbols. The type
  system restricts both to the shapes with the right numbers of arguments. All type parameters
  have the constant kind @{const Star}. The term variables are infinitely many: their type is no
  parameter type of the locale, so all instances must agree on it.\<close>

fun pterm_kinds :: "'tyf \<times> nat + 'f \<times> nat \<times> nat \<Rightarrow> kind list \<Rightarrow> kind option" where
  "pterm_kinds (Inl (g, m)) \<kappa>s = (if m = type_arity g then Some Star else None)"
| "pterm_kinds (Inr (f, m, n)) \<kappa>s = None"

fun pterm_decl ::
  "'tyf \<times> nat + 'f \<times> nat \<times> nat \<Rightarrow>
    ((('tyv + 'v :: infinite) \<times> (kind + ('tyf, 'tyv, 'f, 'v) pexpr)) list \<times>
      ('tyf, 'tyv, 'f, 'v) pexpr list \<times> ('tyf, 'tyv, 'f, 'v) pexpr) option" where
  "pterm_decl (Inl (g, m)) = None"
| "pterm_decl (Inr (f, m, n)) =
    (case decl f of
      None \<Rightarrow> None
    | Some (\<alpha>s, \<tau>s, \<tau>) \<Rightarrow> Some (map (\<lambda>\<alpha>. (Inl \<alpha>, Inl Star)) \<alpha>s, map Inl \<tau>s, Inl \<tau>))"

lemma pterm_decl_vars:
  assumes "pterm_decl sh = Some (ps, As, B)"
  shows "\<Union> (pterm.all_vars ` set As) \<union> pterm.all_vars B \<subseteq> fst ` set ps"
proof (cases sh rule: pterm_decl.cases)
  case (1 g m)

  then show ?thesis
    using assms
    by simp
next
  case (2 f m n)

  then obtain \<alpha>s \<tau>s \<tau> where
    decl_f: "decl f = Some (\<alpha>s, \<tau>s, \<tau>)" and
    "ps = map (\<lambda>\<alpha>. (Inl \<alpha>, Inl Star)) \<alpha>s" "As = map Inl \<tau>s" "B = Inl \<tau>"
    using assms
    by (auto split: option.splits if_splits)

  then show ?thesis
    using decl_vars[OF decl_f]
    by (auto simp: image_image)
qed

sublocale pterm: pterm_typed where
  return = "pexpr_return :: 'tyv + 'v :: infinite \<Rightarrow> ('tyf, 'tyv, 'f, 'v) pexpr" and
  TFun = Fun and
  PFun = PFun and
  out = pexpr_out and
  apply_subst = pterm.apply_subst and
  subst_arrow = pterm.arrow and
  comp_subst = pterm.comp and
  id_subst = pterm.id and
  subst_of = "pterm.subst_update pterm.id" and
  subst_update = pterm.subst_update and
  TGFun = GFun and
  PGFun = PGFun and
  type_to_ground = gterm_of_term and
  term_to_ground = pgterm_of_pterm and
  type_from_ground = term_of_gterm and
  term_from_ground = pterm_of_pgterm and
  type_sort = pterm_type_sort and
  \<F> = pterm_kinds and
  decl = pterm_decl
proof unfold_locales
  fix sh and ps :: "(('tyv + 'v :: infinite) \<times> (kind + ('tyf, 'tyv, 'f, 'v) pexpr)) list" and As B
  assume "pterm_decl sh = Some (ps, As, B)"

  then show "\<Union> (pterm.all_vars ` set As) \<union> pterm.all_vars B \<subseteq> fst ` set ps"
    by (rule pterm_decl_vars)
next
  fix sh and ps :: "(('tyv + 'v :: infinite) \<times> (kind + ('tyf, 'tyv, 'f, 'v) pexpr)) list" and
    As B \<alpha> k
  assume "pterm_decl sh = Some (ps, As, B)" "(\<alpha>, Inr k) \<in> set ps"

  then show "pterm.all_vars k = {}"
    by (cases sh rule: pterm_decl.cases) (auto split: option.splits if_splits)
next
  fix n :: "('tyf, 'tyv, 'f, 'v :: infinite) pexpr_node" and \<kappa>s \<kappa>
  assume "pterm_kinds (pterm_node.node_shape n) \<kappa>s = Some \<kappa>"

  then show "pterm_type_sort (pterm_sort.sort n) = None"
    by (cases n rule: pterm_node_exhaust) simp_all
next
  fix n :: "('tyf, 'tyv, 'f, 'v :: infinite) pexpr_node" and
    ps :: "(('tyv + 'v :: infinite) \<times> (kind + ('tyf, 'tyv, 'f, 'v) pexpr)) list" and As B
  assume "pterm_decl (pterm_node.node_shape n) = Some (ps, As, B)"

  then show "pterm_type_sort (pterm_sort.sort n) = Some (pterm_sort.sort B)"
    by (cases n rule: pterm_node_exhaust) (auto split: option.splits if_splits)
next
  fix sh \<kappa>s \<kappa>
  assume "pterm_kinds sh \<kappa>s = Some \<kappa>"

  then show "pterm_decl sh = None"
    by (cases sh rule: pterm_decl.cases) simp_all
next
  fix sh and ps :: "(('tyv + 'v :: infinite) \<times> (kind + ('tyf, 'tyv, 'f, 'v) pexpr)) list" and
    As B y A
  assume decl: "pterm_decl sh = Some (ps, As, B)" and y: "(y, A) \<in> set ps"

  show "pterm_sort.sort y = Type_Sort"
  proof (cases sh rule: pterm_decl.cases)
    case (1 g m)

    then show ?thesis
      using decl
      by simp
  next
    case (2 f m n)

    then show ?thesis
      using decl y
      by (auto split: option.splits)
  qed
qed

text \<open>The typing judgements: a term has a type, and a type is a type, of kind @{text \<star>}.\<close>

abbreviation welltyped_term (\<open>_ \<turnstile> _ : _\<close> [50, 0, 50] 50) where
  "\<V> \<turnstile> t : \<tau> \<equiv> pterm.welltyped \<V> (Inr t) (Inr (Inl \<tau>))"

abbreviation welltyped_type (\<open>_ \<turnstile> _ : \<star>\<close> [50, 0] 50) where
  "\<V> \<turnstile> \<tau> : \<star> \<equiv> pterm.welltyped \<V> (Inl \<tau>) (Inl Star)"

lemma kinded_welltyped:
  assumes "kinded type_arity \<tau>" "\<forall>\<alpha> \<in> vars_term \<tau>. \<V> (Inl \<alpha>) = Some (Inl Star)"
  shows "pterm.welltyped \<V> (Inl \<tau>) (Inl Star)"
  using assms
proof (induction \<tau>)
  case (Var \<alpha>)

  have "pterm.welltyped \<V> (pexpr_return (Inl \<alpha>)) (Inl Star)"
    unfolding pterm.welltyped_return_iff[OF has_vars_pexpr_out]
    using Var.prems(2)
    by (simp add: pterm.fits_def)

  then show ?case
    by (simp only: map_sum.simps)
next
  case (Fun g \<tau>s)

  have
    "list_all2 (\<lambda>t \<kappa>. pterm.welltyped \<V> t (Inl \<kappa>)) (pterm_node.node_args (Inl (Node g \<tau>s)))
      (replicate (length \<tau>s) Star)"
  proof (rule list_all2_all_nthI)

    show "length (pterm_node.node_args (Inl (Node g \<tau>s))) = length (replicate (length \<tau>s) Star)"
      by simp
  next
    fix i
    assume "i < length (pterm_node.node_args (Inl (Node g \<tau>s)))"

    then have i: "i < length \<tau>s"
      by simp

    have "kinded type_arity (\<tau>s ! i)" and "\<forall>\<alpha> \<in> vars_term (\<tau>s ! i). \<V> (Inl \<alpha>) = Some (Inl Star)"
      using Fun.prems nth_mem[OF i]
      by auto

    then have "pterm.welltyped \<V> (Inl (\<tau>s ! i)) (Inl Star)"
      by (rule Fun.IH[OF nth_mem[OF i]])

    then show
      "pterm.welltyped \<V> (pterm_node.node_args (Inl (Node g \<tau>s)) ! i)
        (Inl (replicate (length \<tau>s) Star ! i))"
      using i
      by (simp only: pterm_node.node_args.simps term_node.sel nth_map nth_replicate)
  qed

  moreover have
    "pterm_kinds (pterm_node.node_shape (Inl (Node g \<tau>s))) (replicate (length \<tau>s) Star) =
      Some Star"
    using Fun.prems(1)
    by simp

  ultimately have "pterm.welltyped \<V> (pexpr_Node (Inl (Node g \<tau>s))) (Inl Star)"
    unfolding pterm.welltyped_Node_Inl_iff
    by blast

  then show ?case
    by (simp only: map_sum.simps term_node.case pterm_term_node.case)
qed

sublocale_ext pterm: sorted_free_term_tf1_welltyped_signature
  via pterm: sorted_free_term_tf1_type_system
proof unfold_locales
  fix sh and ps :: "(('tyv + 'v :: infinite) \<times> (kind + ('tyf, 'tyv, 'f, 'v) pexpr)) list" and As B
  assume "pterm_decl sh = Some (ps, As, B)"

  then obtain f \<alpha>s \<tau>s \<tau> where
    decl_f: "decl f = Some (\<alpha>s, \<tau>s, \<tau>)" and
    ps: "ps = map (\<lambda>\<alpha>. (Inl \<alpha>, Inl Star)) \<alpha>s" and B: "B = Inl \<tau>"
    by (cases sh rule: pterm_decl.cases) (auto split: option.splits if_splits)

  have "map_of ps (Inl \<alpha>) = Some (Inl Star)" if "\<alpha> \<in> vars_term \<tau>" for \<alpha>
  proof -

    have "\<alpha> \<in> set \<alpha>s"
      using that decl_vars[OF decl_f]
      by blast

    then show ?thesis
      unfolding ps
      by (induction \<alpha>s) auto
  qed

  then have "pterm.welltyped (map_of ps) (Inl \<tau>) (Inl Star)"
    using decl_kinded[OF decl_f]
    by (auto intro: kinded_welltyped)

  then show "pterm.is_welltyped (map_of ps) B"
    unfolding B
    by blast
qed

sublocale_ext pterm: sorted_free_term_welltyped_signature
  via pterm: sorted_free_term_welltyped_declarations, pterm: sorted_free_term_unification
  by unfold_locales (fact wfp_pterm_type_sort)

lemma welltyped_type_iff:
  "pterm.welltyped \<V> (Inl \<tau>) \<kappa> \<longleftrightarrow>
    \<kappa> = Inl Star \<and> kinded type_arity \<tau> \<and> (\<forall>\<alpha> \<in> vars_term \<tau>. \<V> (Inl \<alpha>) = Some (Inl Star))"
proof (rule iffI)
  assume "pterm.welltyped \<V> (Inl \<tau>) \<kappa>"

  then show "\<kappa> = Inl Star \<and> kinded type_arity \<tau> \<and> (\<forall>\<alpha> \<in> vars_term \<tau>. \<V> (Inl \<alpha>) = Some (Inl Star))"
  proof (induction \<tau> arbitrary: \<kappa>)
    case (Var \<alpha>)

    then have "\<V> (Inl \<alpha>) = Some \<kappa>" and "pterm.fits Type_Sort \<kappa>"
      unfolding
        map_sum.simps(1)[of Var PVar, symmetric]
        pterm.welltyped_return_iff[OF has_vars_pexpr_out]
      by simp_all

    then show ?case
      unfolding pterm.fits_def
      by (cases \<kappa>) (auto intro: kind.exhaust)
  next
    case (Fun g \<tau>s)

    obtain c where \<kappa>: "\<kappa> = Inl c"
      using pterm.welltyped_fits[OF Fun.prems]
      by (cases \<kappa>) (auto simp: pterm.fits_def)

    have "pterm.welltyped \<V> (pexpr_Node (Inl (Node g \<tau>s))) (Inl c)"
      using Fun.prems
      unfolding \<kappa>
      by (simp only: map_sum.simps term_node.case pterm_term_node.case)

    then obtain \<kappa>s where
      kinds: "pterm_kinds (Inl (g, length \<tau>s)) \<kappa>s = Some c" and
      args: "list_all2 (\<lambda>t \<kappa>'. pterm.welltyped \<V> t (Inl \<kappa>')) (map Inl \<tau>s) \<kappa>s"
      unfolding pterm.welltyped_Node_Inl_iff pterm_node.node_shape.simps pterm_node.node_args.simps
        Term_Node.node_shape.simps term_node.sel
      by blast

    have "length \<tau>s = type_arity g" and "c = Star"
      using kinds list_all2_lengthD[OF args]
      by (auto split: if_splits)

    have "\<forall>\<tau>' \<in> set \<tau>s. kinded type_arity \<tau>' \<and> (\<forall>\<alpha> \<in> vars_term \<tau>'. \<V> (Inl \<alpha>) = Some (Inl Star))"
    proof
      fix \<tau>'
      assume \<tau>': "\<tau>' \<in> set \<tau>s"

      then obtain i where i: "i < length \<tau>s" and \<tau>s_i: "\<tau>s ! i = \<tau>'"
        by (auto simp: in_set_conv_nth)

      then have "pterm.welltyped \<V> (Inl \<tau>') (Inl (\<kappa>s ! i))"
        using args
        by (auto simp: list_all2_conv_all_nth)

      then show "kinded type_arity \<tau>' \<and> (\<forall>\<alpha> \<in> vars_term \<tau>'. \<V> (Inl \<alpha>) = Some (Inl Star))"
        using Fun.IH[OF \<tau>']
        by blast
    qed

    then show ?case
      using \<open>length \<tau>s = type_arity g\<close> \<open>c = Star\<close>
      unfolding \<kappa>
      by auto
  qed
next
  assume "\<kappa> = Inl Star \<and> kinded type_arity \<tau> \<and> (\<forall>\<alpha> \<in> vars_term \<tau>. \<V> (Inl \<alpha>) = Some (Inl Star))"

  then show "pterm.welltyped \<V> (Inl \<tau>) \<kappa>"
    using kinded_welltyped
    by blast
qed

lemma welltyped_PVar_iff:
  "pterm.welltyped \<V> (Inr (PVar x)) \<tau>' \<longleftrightarrow>
    (\<exists>\<tau>. \<V> (Inr x) = Some (Inr (Inl \<tau>)) \<and> \<tau>' = Inr (Inl \<tau>) \<and> pterm.welltyped \<V> (Inl \<tau>) (Inl Star))"
proof -

  have
    "pterm.welltyped \<V> (Inr (PVar x)) \<tau>' \<longleftrightarrow>
      \<V> (Inr x) = Some \<tau>' \<and> pterm.fits Term_Sort \<tau>' \<and>
        (\<forall>\<tau>\<^sub>1. \<tau>' = Inr \<tau>\<^sub>1 \<longrightarrow> (\<exists>\<kappa>. pterm.welltyped \<V> \<tau>\<^sub>1 \<kappa> \<and> pterm.is_kind \<kappa>))"
    unfolding
      map_sum.simps(2)[of Var PVar, symmetric]
      pterm.welltyped_return_iff[OF has_vars_pexpr_out]
    by simp

  also have
    "\<dots> \<longleftrightarrow>
      (\<exists>\<tau>. \<V> (Inr x) = Some (Inr (Inl \<tau>)) \<and> \<tau>' = Inr (Inl \<tau>) \<and>
        (\<exists>\<kappa>. pterm.welltyped \<V> (Inl \<tau>) \<kappa> \<and> pterm.is_kind \<kappa>))"
  proof (cases \<tau>')
    case (Inl \<kappa>)

    then show ?thesis
      unfolding pterm.fits_def
      by simp
  next
    case (Inr \<tau>\<^sub>1)

    then show ?thesis
      unfolding pterm.fits_def
      by (cases \<tau>\<^sub>1) auto
  qed

  finally show ?thesis
    unfolding welltyped_type_iff
    by auto
qed

text \<open>The kinds of the type parameters and the types of the arguments of a declaration fit the
  sorts of a shape if the shape has as many type and term arguments.\<close>

lemma pterm_fits_shape_iff:
  "list_all2 pterm.fits (replicate m Type_Sort @ replicate n Term_Sort)
    (map (\<lambda>_. Inl Star) \<alpha>s @ map (\<lambda>\<tau>. Inr (Inl \<tau>)) \<tau>s) \<longleftrightarrow>
    m = length \<alpha>s \<and> n = length \<tau>s"
  (is "list_all2 _ ?ss ?As \<longleftrightarrow> _")
proof -

  have kind: "pterm.fits s (Inl \<kappa>) \<longleftrightarrow> s = Type_Sort" for s \<kappa>
  proof (cases s)
    case Type_Sort

    then show ?thesis
      unfolding pterm.fits_def
      by simp
  next
    case Term_Sort

    then show ?thesis
      unfolding pterm.fits_def
      by simp
  qed

  have type: "pterm.fits s (Inr (Inl \<tau>)) \<longleftrightarrow> s = Term_Sort" for s \<tau>
  proof (cases s)
    case Type_Sort

    then show ?thesis
      unfolding pterm.fits_def
      by simp
  next
    case Term_Sort

    then show ?thesis
      unfolding pterm.fits_def
      by simp
  qed

  show ?thesis
  proof
    assume fits: "list_all2 pterm.fits ?ss ?As"

    have sorts: "?ss = replicate (length \<alpha>s) Type_Sort @ replicate (length \<tau>s) Term_Sort"
    proof (rule nth_equalityI)

      show
        "length ?ss = length (replicate (length \<alpha>s) Type_Sort @ replicate (length \<tau>s) Term_Sort)"
        using list_all2_lengthD[OF fits]
        by simp
    next
      fix i
      assume "i < length ?ss"

      then show
        "?ss ! i = (replicate (length \<alpha>s) Type_Sort @ replicate (length \<tau>s) Term_Sort) ! i"
        using list_all2_nthD[OF fits, of i] list_all2_lengthD[OF fits]
        by (simp add: nth_append kind type split: if_splits)
    qed

    have "m = length \<alpha>s"
      using arg_cong[OF sorts, of "filter (\<lambda>s. s = Type_Sort)"]
      by simp

    moreover have "n = length \<tau>s"
      using arg_cong[OF sorts, of length] \<open>m = length \<alpha>s\<close>
      by simp

    ultimately show "m = length \<alpha>s \<and> n = length \<tau>s" ..
  next
    assume lengths: "m = length \<alpha>s \<and> n = length \<tau>s"

    have "list_all2 pterm.fits (replicate m Type_Sort) (map (\<lambda>_. Inl Star) \<alpha>s)"
      using lengths
      by (simp add: list_all2_conv_all_nth kind)

    moreover have "list_all2 pterm.fits (replicate n Term_Sort) (map (\<lambda>\<tau>. Inr (Inl \<tau>)) \<tau>s)"
      using lengths
      by (simp add: list_all2_conv_all_nth type)

    ultimately show "list_all2 pterm.fits ?ss ?As"
      by (rule list_all2_appendI)
  qed
qed

lemma welltyped_PFun_iff:
  fixes ts :: "('tyf, 'tyv, 'f, 'v :: infinite) pterm list"
  shows
    "pterm.welltyped \<V> (Inr (PFun f \<tau>s ts)) \<tau>' \<longleftrightarrow>
      (\<exists>\<alpha>s \<tau>s' \<tau> \<sigma>. decl f = Some (\<alpha>s, \<tau>s', \<tau>) \<and> map \<sigma> \<alpha>s = \<tau>s \<and>
        list_all (\<lambda>\<tau>\<^sub>1. pterm.welltyped \<V> (Inl \<tau>\<^sub>1) (Inl Star)) \<tau>s \<and>
        list_all2 (\<lambda>t \<tau>\<^sub>1. pterm.welltyped \<V> (Inr t) (Inr (Inl (\<tau>\<^sub>1 \<cdot> \<sigma>)))) ts \<tau>s' \<and>
        \<tau>' = Inr (Inl (\<tau> \<cdot> \<sigma>)))"
    (is "_ \<longleftrightarrow> ?tf1")
proof (cases \<tau>')
  case (Inl c)

  have "\<not> pterm.welltyped \<V> (Inr (PFun f \<tau>s ts)) (Inl c)"
    using pterm.welltyped_Node_Inl_iff[of \<V> "Inr (Term_Node f \<tau>s ts)" c]
    by simp

  then show ?thesis
    unfolding Inl
    by simp
next
  case (Inr b)

  show ?thesis
  proof
    assume "pterm.welltyped \<V> (Inr (PFun f \<tau>s ts)) \<tau>'"

    then have node: "pterm.welltyped \<V> (pexpr_Node (Inr (Term_Node f \<tau>s ts))) (Inr b)"
      unfolding Inr
      by (simp only: map_sum.simps term_node.case pterm_term_node.case)

    then obtain ps As B \<sigma> ts' where
      decl: "pterm_decl (Inr (f, length \<tau>s, length ts)) = Some (ps, As, B)" and
      args: "map Inl \<tau>s @ map Inr ts = map (\<lambda>p. pterm.apply_subst (fst p) \<sigma>) ps @ ts'" and
      types: "list_all (\<lambda>p. pterm.welltyped \<V> (pterm.apply_subst (fst p) \<sigma>) (snd p)) ps" and
      args': "list_all2 (\<lambda>t A. pterm.welltyped \<V> t (Inr (pterm.subst A \<sigma>))) ts' As" and
      b: "b = pterm.subst B \<sigma>"
      unfolding
        pterm.welltyped_Node_Inr_tf1_iff[OF has_vars_pexpr_out] pterm_node.node_shape.simps
        pterm_node.node_args.simps pterm_term_node_shape.simps pterm_term_node_args.simps
      by blast

    obtain \<alpha>s \<tau>s' \<tau> where
      decl_f: "decl f = Some (\<alpha>s, \<tau>s', \<tau>)" and
      ps: "ps = map (\<lambda>\<alpha>. (Inl \<alpha>, Inl Star)) \<alpha>s" and As: "As = map Inl \<tau>s'" and B: "B = Inl \<tau>"
      using decl
      by (auto split: option.splits)

    text \<open>The node has as many type arguments as the declaration has type parameters.\<close>

    obtain xs :: "('tyv + 'v) option list" and As' B' where
      sig:
        "(xs, As', B') \<in> pterm.shaped_sig (pi_sig pterm_kinds (tf1_decl pterm_decl))
          (Inr (f, length \<tau>s, length ts))"
      using node
      unfolding
        pterm.welltyped_Node_iff pterm.declares_def pterm_node.node_shape.simps
        pterm_term_node_shape.simps
      by blast

    have \<alpha>s: "length \<alpha>s = length \<tau>s"
      using sig decl_f
      unfolding pterm.mem_shaped_sig_iff mem_pi_sig_tf1_iff
      by (force simp: pterm_fits_shape_iff comp_def)

    have
      "map Inl \<tau>s = (map Inl (map (fst \<sigma>) \<alpha>s) :: ('tyf, 'tyv, 'f, 'v :: infinite) pexpr list)" and
      ts': "ts' = map Inr ts"
      using args \<alpha>s
      unfolding ps
      by (auto simp: comp_def)

    then have \<tau>s: "\<tau>s = map (fst \<sigma>) \<alpha>s"
      by (simp only: inj_map_eq_map[OF inj_Inl])

    show ?tf1
    proof (intro exI conjI)

      show "decl f = Some (\<alpha>s, \<tau>s', \<tau>)"
        by (fact decl_f)

      show "map (fst \<sigma>) \<alpha>s = \<tau>s"
        unfolding \<tau>s ..

      show "list_all (\<lambda>\<tau>\<^sub>1. pterm.welltyped \<V> (Inl \<tau>\<^sub>1) (Inl Star)) \<tau>s"
        using types
        unfolding \<tau>s ps
        by (simp add: list_all_iff)

      show "list_all2 (\<lambda>t \<tau>\<^sub>1. pterm.welltyped \<V> (Inr t) (Inr (Inl (\<tau>\<^sub>1 \<cdot> fst \<sigma>)))) ts \<tau>s'"
        using args'
        unfolding ts' As
        by (simp add: list_all2_map1 list_all2_map2 pterm.arrow_def)

      show "\<tau>' = Inr (Inl (\<tau> \<cdot> fst \<sigma>))"
        unfolding Inr b B
        by (simp add: pterm.arrow_def)
    qed
  next
    assume ?tf1

    then obtain \<alpha>s \<tau>s' \<tau> \<sigma> where
      decl_f: "decl f = Some (\<alpha>s, \<tau>s', \<tau>)" and \<sigma>: "map \<sigma> \<alpha>s = \<tau>s" and
      types: "list_all (\<lambda>\<tau>\<^sub>1. pterm.welltyped \<V> (Inl \<tau>\<^sub>1) (Inl Star)) \<tau>s" and
      args: "list_all2 (\<lambda>t \<tau>\<^sub>1. pterm.welltyped \<V> (Inr t) (Inr (Inl (\<tau>\<^sub>1 \<cdot> \<sigma>)))) ts \<tau>s'" and
      \<tau>': "\<tau>' = Inr (Inl (\<tau> \<cdot> \<sigma>))"
      by blast

    have "pterm.welltyped \<V> (pexpr_Node (Inr (Term_Node f \<tau>s ts))) (Inr (Inl (\<tau> \<cdot> \<sigma>)))"
      unfolding pterm.welltyped_Node_Inr_tf1_iff[OF has_vars_pexpr_out]
    proof (intro exI conjI)

      show
        "pterm_decl (pterm_node.node_shape (Inr (Term_Node f \<tau>s ts))) =
          Some (map (\<lambda>\<alpha>. (Inl \<alpha>, Inl Star)) \<alpha>s, map Inl \<tau>s', Inl \<tau>)"
        using decl_f
        by simp

      show
        "list_all (\<lambda>p. \<exists>s. pterm_type_sort s = Some (pterm_sort.sort (fst p)))
          (map (\<lambda>\<alpha>. (Inl \<alpha>, Inl Star)) \<alpha>s)"
        by (auto simp: list_all_iff intro: exI[of _ Term_Sort])

      show
        "pterm_node.node_args (Inr (Term_Node f \<tau>s ts)) =
          map (\<lambda>p. pterm.apply_subst (fst p) (\<sigma>, PVar)) (map (\<lambda>\<alpha>. (Inl \<alpha>, Inl Star)) \<alpha>s) @
            map Inr ts"
        unfolding \<sigma>[symmetric]
        by simp

      show
        "list_all (\<lambda>p. pterm.welltyped \<V> (pterm.apply_subst (fst p) (\<sigma>, PVar)) (snd p))
          (map (\<lambda>\<alpha>. (Inl \<alpha>, Inl Star)) \<alpha>s)"
        using types
        unfolding \<sigma>[symmetric]
        by (simp add: list_all_iff)

      show
        "list_all2 (\<lambda>t A. pterm.welltyped \<V> t (Inr (pterm.subst A (\<sigma>, PVar))))
          (map Inr ts) (map Inl \<tau>s')"
        using args
        by (simp add: list_all2_map1 list_all2_map2 pterm.arrow_def)

      show "Inl (\<tau> \<cdot> \<sigma>) = pterm.subst (Inl \<tau>) (\<sigma>, PVar)"
        by (simp add: pterm.arrow_def)
    qed

    then show "pterm.welltyped \<V> (Inr (PFun f \<tau>s ts)) \<tau>'"
      unfolding \<tau>'
      by (simp only: map_sum.simps term_node.case pterm_term_node.case)
  qed
qed

text \<open>An entry of the signature belongs to a type constructor applied to types, or to a declared
  symbol applied to types and terms.\<close>

lemma pterm_sig_cases:
  assumes "(xs, As, B) \<in> pterm.shaped_sig (pi_sig pterm_kinds (tf1_decl pterm_decl)) sh"
  obtains
    (type) g \<kappa>s where
      "sh = Inl (g, length \<kappa>s)" "xs = replicate (length \<kappa>s) None" "As = map Inl \<kappa>s" "B = Inl Star"
  | (symbol) f \<alpha>s \<tau>s \<tau> where
      "sh = Inr (f, length \<alpha>s, length \<tau>s)" "decl f = Some (\<alpha>s, \<tau>s, \<tau>)"
      "xs = map (Some \<circ> Inl) \<alpha>s @ replicate (length \<tau>s) None"
      "As = map (\<lambda>_. Inl Star) \<alpha>s @ map (Inr \<circ> Inl) \<tau>s" "B = Inr (Inl \<tau>)"
proof -

  consider
    (mono) "(xs, As, B) \<in> mono_entries pterm_kinds sh" |
    (decl) ps As' B' where
      "pterm_decl sh = Some (ps, As', B')" "xs = map (Some \<circ> fst) ps @ replicate (length As') None"
      "As = map snd ps @ map Inr As'" "B = Inr B'"
    using assms
    unfolding pterm.mem_shaped_sig_iff mem_pi_sig_tf1_iff
    by blast

  then show ?thesis
  proof cases
    case mono

    then obtain \<kappa>s \<kappa> where
      xs: "xs = replicate (length \<kappa>s) None" and As: "As = map Inl \<kappa>s" and B: "B = Inl \<kappa>" and
      \<kappa>: "pterm_kinds sh \<kappa>s = Some \<kappa>"
      by blast

    have "\<exists>g. sh = Inl (g, length \<kappa>s) \<and> \<kappa> = Star"
    proof (cases "(sh, \<kappa>s)" rule: pterm_kinds.cases)
      case (1 g m \<kappa>s')

      then have sh: "sh = Inl (g, m)"
        by simp

      have "length \<kappa>s = m"
        using assms
        unfolding pterm.mem_shaped_sig_iff sh As
        by (auto dest: list_all2_lengthD)

      moreover have "\<kappa> = Star"
        by (blast intro: kind.exhaust)

      ultimately have "length \<kappa>s = m \<and> \<kappa> = Star"
        by blast

      then show ?thesis
        using sh
        by blast
    next
      case (2 f m n \<kappa>s')

      then show ?thesis
        using \<kappa>
        by force
    qed

    then obtain g where sh: "sh = Inl (g, length \<kappa>s)" and \<kappa>_eq: "\<kappa> = Star"
      by blast

    show ?thesis
      using sh xs As B
      unfolding \<kappa>_eq
      by (rule type)
  next
    case decl

    have
      "\<exists>f \<alpha>s \<tau>s \<tau>. sh = Inr (f, length \<alpha>s, length \<tau>s) \<and> decl f = Some (\<alpha>s, \<tau>s, \<tau>) \<and>
        ps = map (\<lambda>\<alpha>. (Inl \<alpha>, Inl Star)) \<alpha>s \<and> As' = map Inl \<tau>s \<and> B' = Inl \<tau>"
    proof (cases sh rule: pterm_decl.cases)
      case (1 g m)

      then show ?thesis
        using decl(1)
        by simp
    next
      case (2 f m n)

      then obtain \<alpha>s \<tau>s \<tau> where
        decl_f: "decl f = Some (\<alpha>s, \<tau>s, \<tau>)" and
        ps: "ps = map (\<lambda>\<alpha>. (Inl \<alpha>, Inl Star)) \<alpha>s" and As': "As' = map Inl \<tau>s" and B': "B' = Inl \<tau>"
        using decl(1)
        by (auto split: option.splits)

      have "m = length \<alpha>s \<and> n = length \<tau>s"
        using assms decl(3)
        unfolding 2 pterm.mem_shaped_sig_iff ps As'
        by (simp add: pterm_fits_shape_iff comp_def)

      then show ?thesis
        using 2 decl_f ps As' B'
        by blast
    qed

    then obtain f \<alpha>s \<tau>s \<tau> where
      sh: "sh = Inr (f, length \<alpha>s, length \<tau>s)" and decl_f: "decl f = Some (\<alpha>s, \<tau>s, \<tau>)" and
      ps: "ps = map (\<lambda>\<alpha>. (Inl \<alpha>, Inl Star)) \<alpha>s" and As': "As' = map Inl \<tau>s" and B': "B' = Inl \<tau>"
      by blast

    have "xs = map (Some \<circ> Inl) \<alpha>s @ replicate (length \<tau>s) None"
      using decl(2)
      unfolding ps As'
      by simp

    moreover have "As = map (\<lambda>_. Inl Star) \<alpha>s @ map (Inr \<circ> Inl) \<tau>s"
      using decl(3)
      unfolding ps As'
      by auto

    moreover have "B = Inr (Inl \<tau>)"
      using decl(4)
      unfolding B'
      by simp

    ultimately show ?thesis
      using sh decl_f
      by (intro symbol)
  qed
qed

text \<open>An argument fits a kind if it is a type, and it fits a type if it is a term.\<close>

lemma pterm_fits_kind_iff: "pterm.fits (pterm_sort.sort t) (Inl \<kappa>) \<longleftrightarrow> (\<exists>\<tau>. t = Inl \<tau>)"
proof (cases t)
  case (Inl \<tau>)

  then show ?thesis
    unfolding pterm.fits_def
    by simp
next
  case (Inr u)

  then show ?thesis
    unfolding pterm.fits_def
    by simp
qed

lemma pterm_fits_type_iff: "pterm.fits (pterm_sort.sort t) (Inr (Inl \<tau>)) \<longleftrightarrow> (\<exists>u. t = Inr u)"
proof (cases t)
  case (Inl \<tau>')

  then show ?thesis
    unfolding pterm.fits_def
    by simp
next
  case (Inr u)

  then show ?thesis
    unfolding pterm.fits_def
    by simp
qed

text \<open>Only the terms have types of a sort, so a type decides the sort, and the nodes realize the
  signature.\<close>

sublocale_ext pterm: sorted_free_term_pi_sort_deciding_type_system
  via pterm: sorted_free_term_pi_type_system
proof unfold_locales
  fix s s'

  show "s = s'" if "pterm_type_sort s = pterm_type_sort s'"
    using that
    by (cases s; cases s') simp_all
qed

end

text \<open>With infinitely many type variables, the terms are renamed apart. Only this extension asks for
  them, so the typing itself holds for every type of type variables.\<close>

locale pterm_tf1_infinite_type_system =
  pterm_tf1_type_system where decl = decl
  for decl :: "'f \<Rightarrow> (('tyv :: infinite) list \<times> ('tyf, 'tyv) term list \<times> ('tyf, 'tyv) term) option"
begin

sublocale pterm: pterm_typed_substitution where
  return = "pexpr_return :: 'tyv + 'v :: infinite \<Rightarrow> ('tyf, 'tyv, 'f, 'v) pexpr" and
  TFun = Fun and
  PFun = PFun and
  out = pexpr_out and
  apply_subst = pterm.apply_subst and
  subst_arrow = pterm.arrow and
  comp_subst = pterm.comp and
  id_subst = pterm.id and
  subst_of = "pterm.subst_update pterm.id" and
  subst_update = pterm.subst_update and
  TGFun = GFun and
  PGFun = PGFun and
  type_to_ground = gterm_of_term and
  term_to_ground = pgterm_of_pterm and
  type_from_ground = term_of_gterm and
  term_from_ground = pterm_of_pgterm and
  \<F> = pterm_kinds and
  decl = pterm_decl
  by unfold_locales

end

text \<open>If there is a ground well-kinded type and every ground well-kinded type has a ground
  welltyped term, every variable of a ground type has a ground instance of its type.\<close>

lemma (in pterm_tf1_type_system) welltyped_pterm_of_pgterm_iff:
  "(\<V> :: ('tyv + 'v1 :: infinite) \<Rightarrow> _) \<turnstile> pterm_of_pgterm t : \<tau> \<longleftrightarrow>
    (\<V>' :: ('tyv + 'v2 :: infinite) \<Rightarrow> _) \<turnstile> pterm_of_pgterm t : \<tau>"
proof (induction t arbitrary: \<tau>)
  case (PGFun f \<tau>s ts)

  have types_iff:
    "list_all (\<lambda>\<tau>\<^sub>1. pterm.welltyped \<V> (Inl \<tau>\<^sub>1) (Inl Star)) (map term_of_gterm \<tau>s) \<longleftrightarrow>
      list_all (\<lambda>\<tau>\<^sub>1. pterm.welltyped \<V>' (Inl \<tau>\<^sub>1) (Inl Star)) (map term_of_gterm \<tau>s)"
    by (simp add: list_all_iff welltyped_type_iff)

  have args_iff:
    "list_all2 (\<lambda>t \<tau>\<^sub>1. \<V> \<turnstile> t : \<tau>\<^sub>1 \<cdot> \<sigma>) (map pterm_of_pgterm ts) \<tau>s' \<longleftrightarrow>
      list_all2 (\<lambda>t \<tau>\<^sub>1. \<V>' \<turnstile> t : \<tau>\<^sub>1 \<cdot> \<sigma>) (map pterm_of_pgterm ts) \<tau>s'"
    for \<sigma> and \<tau>s' :: "('tyf, 'tyv) term list"
    unfolding list_all2_map1
    by (rule list.rel_cong[OF refl refl]) (rule PGFun.IH)

  show ?case
    unfolding pterm_of_pgterm.simps welltyped_PFun_iff
    by (simp only: types_iff args_iff sum.inject refl)
qed

locale pterm_tf1_inhabited_type_system =
  pterm_tf1_type_system where type_arity = type_arity and decl = decl
  for
    type_arity :: "'tyf \<Rightarrow> nat" and
    decl :: "'f \<Rightarrow> ('tyv list \<times> ('tyf, 'tyv) term list \<times> ('tyf, 'tyv) term) option" +
  assumes
    kinds_have_ground_types:
      "\<exists>\<tau> :: ('tyf, 'tyv) term. vars_term \<tau> = {} \<and> kinded type_arity \<tau>" and
    types_have_ground_terms:
      "\<And>\<tau>. vars_term \<tau> = {} \<Longrightarrow> kinded type_arity \<tau> \<Longrightarrow>
        \<exists>t :: ('tyf, 'tyv, 'f, nat) pterm. pterm.is_ground (Inr t) \<and> Map.empty \<turnstile> t : \<tau>"
begin

sublocale_ext pterm: sorted_free_term_pi_inhabited_type_system where
  type_sort = pterm_type_sort and \<F> = pterm_kinds and decl = "tf1_decl pterm_decl"
  via registered rigid_sorted_free_term, sorted_free_term_update, shaped_node_functor
proof unfold_locales
  fix \<V> :: "('tyv + 'v :: infinite) \<Rightarrow> _" and x :: "'tyv + 'v :: infinite" and \<kappa>
  assume "pterm_type_sort (pterm_sort.sort x) = None"

  then have x: "pterm_sort.sort x = Type_Sort"
    by (cases x) simp_all

  obtain \<tau> :: "('tyf, 'tyv) term" where "vars_term \<tau> = {}" "kinded type_arity \<tau>"
    using kinds_have_ground_types
    by blast

  then show
    "\<exists>\<tau>. pterm.is_ground \<tau> \<and> pterm_sort.sort \<tau> = pterm_sort.sort x \<and>
      pterm.welltyped \<V> \<tau> (Inl \<kappa>)"
    unfolding x
    by (cases \<kappa>) (intro exI[of _ "Inl \<tau>"], simp add: welltyped_type_iff)
next
  fix \<V> :: "('tyv + 'v :: infinite) \<Rightarrow> _" and x :: "'tyv + 'v :: infinite" and \<tau> \<kappa>
  assume
    sort: "pterm_type_sort (pterm_sort.sort x) = Some (pterm_sort.sort \<tau>)" and
    ground: "pterm.is_ground \<tau>" and
    \<tau>: "pterm.welltyped \<V> \<tau> \<kappa>"

  have x: "pterm_sort.sort x = Term_Sort" and \<tau>_sort: "pterm_sort.sort \<tau> = Type_Sort"
    using sort
    by (cases x; cases \<tau>; simp)+

  then obtain \<tau>' where \<tau>_eq: "\<tau> = Inl \<tau>'"
    by (cases \<tau>) simp_all

  have "vars_term \<tau>' = {}" and "kinded type_arity \<tau>'"
    using ground \<tau>
    unfolding \<tau>_eq
    by (simp_all add: welltyped_type_iff)

  then obtain t :: "('tyf, 'tyv, 'f, nat) pterm" where
    t_ground: "pterm.is_ground (Inr t)" and
    t_wt: "Map.empty \<turnstile> t : \<tau>'"
    using types_have_ground_terms
    by blast

  have t_eq: "pterm_of_pgterm (pgterm_of_pterm t) = t"
    by (rule pterm.term_view.ground.from_to[OF t_ground])

  have "((Map.empty :: ('tyv + nat) \<Rightarrow> _) \<turnstile> pterm_of_pgterm (pgterm_of_pterm t) : \<tau>')"
    using t_wt
    by (simp only: t_eq)

  then have "\<V> \<turnstile> pterm_of_pgterm (pgterm_of_pterm t) : \<tau>'"
    by
      (simp only:
        welltyped_pterm_of_pgterm_iff[where \<V> = \<V> and \<V>' = "Map.empty :: ('tyv + nat) \<Rightarrow> _"])

  moreover have
    "pterm.is_ground (Inr (pterm_of_pgterm (pgterm_of_pterm t) :: ('tyf, 'tyv, 'f, 'v) pterm))"
    by (rule pterm.term_view.ground.from_is_viewable)

  ultimately show
    "\<exists>t. pterm.is_ground t \<and> pterm_sort.sort t = pterm_sort.sort x \<and>
      pterm.welltyped \<V> t (Inr \<tau>)"
    unfolding x \<tau>_eq
    by (intro exI[of _ "Inr (pterm_of_pgterm (pgterm_of_pterm t))"]) simp
qed

end

end
