theory Sorted_Free_Term_Pi_Type_System
  imports
    Sorted_Free_Term_Typed_Unification
    Sorted_Free_Term_Typed_Context
begin


section \<open>Dependent typing\<close>

text \<open>A \<open>\<Pi>\<close>-signature kinds the type constructors by a monomorphic signature and declares every
  other symbol by its arguments and its result type, as
  \<open>f : \<Pi>x\<^sub>1 : A\<^sub>1. \<dots> \<Pi>x\<^sub>n : A\<^sub>n. B\<close> in first-order dependent typing. Every argument has a
  type and possibly a binder, which makes it a parameter. As a signature of the free term stack,
  the types of the arguments and the result type are expressions, and the type of an argument only
  uses the parameters before it. So the kind of a type parameter may depend on earlier parameters,
  and the parameters and the other arguments come in any order.\<close>

abbreviation mono_entries ::
  "('shape \<Rightarrow> 'const list \<Rightarrow> 'const option) \<Rightarrow> 'shape \<Rightarrow>
    ('v option list \<times> ('const + 't) list \<times> ('const + 't)) set" where
  "mono_entries \<F> sh \<equiv>
    {(replicate (length \<tau>s) None, map Inl \<tau>s, Inl \<tau>) | \<tau>s \<tau>. \<F> sh \<tau>s = Some \<tau>}"

definition pi_sig ::
  "('shape \<Rightarrow> 'const list \<Rightarrow> 'const option) \<Rightarrow>
    ('shape \<Rightarrow> (('v option \<times> ('const + 't)) list \<times> 't) option) \<Rightarrow>
    'shape \<Rightarrow> ('v option list \<times> ('const + 't) list \<times> ('const + 't)) set" where
  "pi_sig \<F> decl sh =
    mono_entries \<F> sh \<union> {(map fst as, map snd as, Inr B) | as B. decl sh = Some (as, B)}"

lemma mem_pi_sig_iff:
  "(xs, As', B') \<in> pi_sig \<F> decl sh \<longleftrightarrow>
    (xs, As', B') \<in> mono_entries \<F> sh \<or>
    (\<exists>as B. decl sh = Some (as, B) \<and> xs = map fst as \<and> As' = map snd as \<and> B' = Inr B)"
  by (auto simp: pi_sig_def)

text \<open>The signature \<open>\<F>\<close> declares the type constructors with their kinds. The type constructors have
  constant types, their kinds. The shapes fix the sorts of the arguments, so that the signatures
  that the declarations give can be restricted to the entries that fit the sorts of the arguments
  of a shape (\<open>shaped_sig\<close> below).\<close>

locale sorted_free_term_mono_signature =
  rigid_sorted_free_term where
    term_sort = term_sort and var_sort = var_sort and node_shape = node_shape +
  shaped_node_functor where term_sort = term_sort and node_shape = node_shape
  for
    term_sort :: "'t \<Rightarrow> 'sort" and
    var_sort :: "'v \<Rightarrow> 'sort" and
    node_shape :: "'node \<Rightarrow> 'shape" +
  fixes
    type_sort :: "'sort \<Rightarrow> 'sort option" and
    \<F> :: "'shape \<Rightarrow> 'const list \<Rightarrow> 'const option"
  assumes mono_sort: "\<And>n \<kappa>s \<kappa>. \<F> (node_shape n) \<kappa>s = Some \<kappa> \<Longrightarrow> type_sort (node_sort n) = None"

text \<open>In addition, \<open>decl\<close> declares the other symbols with their arguments and result types. They
  have expressions as types. No shape is declared by both signatures, and the types of a declaration
  only use its type parameters, the type of an argument only those before it.\<close>

locale sorted_free_term_pi_type_system =
  sorted_free_term_mono_signature where
    term_sort = term_sort and var_sort = var_sort and node_shape = node_shape and \<F> = \<F>
  for
    term_sort :: "'t \<Rightarrow> 'sort" and
    var_sort :: "'v \<Rightarrow> 'sort" and
    node_shape :: "'node \<Rightarrow> 'shape" and
    \<F> :: "'shape \<Rightarrow> 'const list \<Rightarrow> 'const option" +
  fixes decl :: "'shape \<Rightarrow> (('v option \<times> ('const + 't)) list \<times> 't) option"
  assumes
    decl_arg_vars:
      "\<And>sh as B i A. decl sh = Some (as, B) \<Longrightarrow> i < length as \<Longrightarrow> snd (as ! i) = Inr A \<Longrightarrow>
        all_vars A \<subseteq> \<Union> (set_option ` set (take i (map fst as)))" and
    decl_result_vars:
      "\<And>sh as B. decl sh = Some (as, B) \<Longrightarrow> all_vars B \<subseteq> \<Union> (set_option ` set (map fst as))" and
    decl_sort:
      "\<And>n as B. decl (node_shape n) = Some (as, B) \<Longrightarrow>
        type_sort (node_sort n) = Some (term_sort B)" and
    mono_decl_disjoint: "\<And>sh \<kappa>s \<kappa>. \<F> sh \<kappa>s = Some \<kappa> \<Longrightarrow> decl sh = None"
begin

sublocale sorted_free_term_type_sorts
  by unfold_locales

text \<open>The entries of a signature that fit a shape: the argument types fit the sorts of the
  arguments, a binder has the sort of its argument, and a binder has the sort of the types of some
  sort, since its values are types.\<close>

definition shaped_sig ::
  "('shape \<Rightarrow> ('v option list \<times> ('const + 't) list \<times> ('const + 't)) set) \<Rightarrow>
    'shape \<Rightarrow> ('v option list \<times> ('const + 't) list \<times> ('const + 't)) set" where
  "shaped_sig sig sh =
    {(xs, As, B). (xs, As, B) \<in> sig sh \<and> list_all2 fits (shape_sorts sh) As \<and>
      list_all2 (\<lambda>s x. pred_option (\<lambda>y. var_sort y = s) x) (shape_sorts sh) xs \<and>
      (\<forall>y. Some y \<in> set xs \<longrightarrow> (\<exists>s. type_sort s = Some (var_sort y)))}"

lemma mem_shaped_sig_iff:
  "(xs, As, B) \<in> shaped_sig sig sh \<longleftrightarrow>
    (xs, As, B) \<in> sig sh \<and> list_all2 fits (shape_sorts sh) As \<and>
    list_all2 (\<lambda>s x. pred_option (\<lambda>y. var_sort y = s) x) (shape_sorts sh) xs \<and>
    (\<forall>y. Some y \<in> set xs \<longrightarrow> (\<exists>s. type_sort s = Some (var_sort y)))"
  by (simp add: shaped_sig_def)

text \<open>A binder of an entry for the shape of a node has the sort of the argument at its position.\<close>

lemma shaped_sig_binder_sorts:
  assumes "(xs, As, B) \<in> shaped_sig sig (node_shape n)"
  shows "list_all2 (\<lambda>t x. pred_option (\<lambda>y. var_sort y = term_sort t) x) (node_args n) xs"
  using assms
  unfolding mem_shaped_sig_iff node_args_sorts[symmetric] list_all2_map1
  by blast

lemma pi_sig_cases:
  assumes "(xs, As', B') \<in> pi_sig \<F> decl sh"
  obtains
    (mono) "(xs, As', B') \<in> mono_entries \<F> sh"
  | (decl) as B where
      "decl sh = Some (as, B)" "xs = map fst as" "As' = map snd as" "B' = Inr B"
  using assms
  unfolding mem_pi_sig_iff
  by blast

sublocale sorted_free_term_type_system where sig = "shaped_sig (pi_sig \<F> decl)"
proof unfold_locales
  fix sh xs As' B' i
  assume "(xs, As', B') \<in> shaped_sig (pi_sig \<F> decl) sh" and i: "i < length As'"

  then have decl: "(xs, As', B') \<in> pi_sig \<F> decl sh"
    by (simp add: mem_shaped_sig_iff)

  from decl show "type.vars (As' ! i) \<subseteq> \<Union> (set_option ` set (take i xs))"
  proof (cases rule: pi_sig_cases)
    case mono

    then show ?thesis
      using i
      by auto
  next
    case (decl as B)

    show ?thesis
    proof (cases "As' ! i")
      case (Inl c)

      then show ?thesis
        by simp
    next
      case (Inr A)

      then show ?thesis
        using decl_arg_vars[OF decl(1), of i A] i
        unfolding decl(2, 3)
        by simp
    qed
  qed
next
  fix sh xs As' B'
  assume "(xs, As', B') \<in> shaped_sig (pi_sig \<F> decl) sh"

  then have "(xs, As', B') \<in> pi_sig \<F> decl sh"
    by (simp add: mem_shaped_sig_iff)

  then show "type.vars B' \<subseteq> \<Union> (set_option ` set xs)"
    using decl_result_vars
    by (cases rule: pi_sig_cases) auto
next
  fix n xs As' B'
  assume "(xs, As', B') \<in> shaped_sig (pi_sig \<F> decl) (node_shape n)"

  then have "(xs, As', B') \<in> pi_sig \<F> decl (node_shape n)"
    by (simp add: mem_shaped_sig_iff)

  then show
    "case B' of Inl _ \<Rightarrow> type_sort (node_sort n) = None
      | Inr \<tau> \<Rightarrow> type_sort (node_sort n) = Some (term_sort \<tau>)"
    using mono_sort decl_sort
    by (cases rule: pi_sig_cases) auto
next
  fix sh xs As B xs' As' B' \<sigma> \<sigma>'
  assume
    sig:
      "(xs, As, B) \<in> shaped_sig (pi_sig \<F> decl) sh"
      "(xs', As', B') \<in> shaped_sig (pi_sig \<F> decl) sh" and
    distinct: "(xs, As, B) \<noteq> (xs', As', B')" and
    instances: "map (\<lambda>A. A \<cdot>\<tau> \<sigma>) As = map (\<lambda>A. A \<cdot>\<tau> \<sigma>') As'"

  moreover have "(xs, As, B) \<in> pi_sig \<F> decl sh" "(xs', As', B') \<in> pi_sig \<F> decl sh"
    using sig
    by (simp_all add: mem_shaped_sig_iff)

  ultimately show "list_all type.is_ground As \<and> type.is_ground B \<and> B = B'"
    by (auto simp: mem_pi_sig_iff comp_def dest: mono_decl_disjoint)
qed

named_notation welltyped: welltyped

text \<open>An entry that types a node fits its shape: the arguments have the sorts of the shape, the
  types of the arguments fit their sorts, and with variables a binder has the sort of the argument
  that it binds.\<close>

lemma list_all2_fits_shape_sorts:
  assumes "list_all2 (welltyped \<V>) (node_args n) (map (\<lambda>A. A \<cdot>\<tau> \<sigma>) As)"
  shows "list_all2 fits (shape_sorts (node_shape n)) As"
  using assms
  unfolding node_args_sorts[symmetric] list_all2_map1 list_all2_map2
  by (rule list_all2_mono) (auto dest: welltyped_fits)

lemma list_all2_binder_shape_sorts:
  assumes vars_exist "list_all2 (\<lambda>x t. pred_option (\<lambda>y. y \<cdot>v \<sigma> = t) x) xs (node_args n)"
  shows "list_all2 (\<lambda>s x. pred_option (\<lambda>y. var_sort y = s) x) (shape_sorts (node_shape n)) xs"
proof -

  have "list_all2 (\<lambda>x t. pred_option (\<lambda>y. var_sort y = term_sort t) x) xs (node_args n)"
    using assms(2)
  proof (rule list_all2_mono)
    fix x t
    assume "pred_option (\<lambda>y. y \<cdot>v \<sigma> = t) x"

    then show "pred_option (\<lambda>y. var_sort y = term_sort t) x"
      using apply_subst.sort_apply_subst[OF assms(1)]
      by (cases x) auto
  qed

  then show ?thesis
    unfolding node_args_sorts[symmetric] list_all2_map1
    by (simp add: list_all2_conv_all_nth)
qed

lemma welltyped_Node_Inl_iff:
  "welltyped \<V> (Node n) (Inl c) \<longleftrightarrow>
    (\<exists>\<tau>s. \<F> (node_shape n) \<tau>s = Some c \<and>
      list_all2 (\<lambda>t\<^sub>1 \<tau>. welltyped \<V> t\<^sub>1 (Inl \<tau>)) (node_args n) \<tau>s)"
proof
  assume "welltyped \<V> (Node n) (Inl c)"

  then obtain \<tau>s' where
    args: "list_all2 (welltyped \<V>) (node_args n) \<tau>s'" and declares: "declares n \<tau>s' (Inl c)"
    unfolding welltyped_Node_iff
    by blast

  then obtain \<tau>s where "\<tau>s' = map Inl \<tau>s" and "\<F> (node_shape n) \<tau>s = Some c"
    unfolding declares_def
    by (auto simp: mem_shaped_sig_iff mem_pi_sig_iff comp_def)

  then show
    "\<exists>\<tau>s. \<F> (node_shape n) \<tau>s = Some c \<and>
      list_all2 (\<lambda>t\<^sub>1 \<tau>. welltyped \<V> t\<^sub>1 (Inl \<tau>)) (node_args n) \<tau>s"
    using args
    by (auto simp: list_all2_map2)
next
  assume
    "\<exists>\<tau>s. \<F> (node_shape n) \<tau>s = Some c \<and>
      list_all2 (\<lambda>t\<^sub>1 \<tau>. welltyped \<V> t\<^sub>1 (Inl \<tau>)) (node_args n) \<tau>s"

  then obtain \<tau>s where
    \<tau>s: "\<F> (node_shape n) \<tau>s = Some c" and
    args: "list_all2 (\<lambda>t\<^sub>1 \<tau>. welltyped \<V> t\<^sub>1 (Inl \<tau>)) (node_args n) \<tau>s"
    by blast

  have "declares n (map Inl \<tau>s) (Inl c)"
    unfolding declares_def
  proof (intro exI conjI)

    have "list_all2 fits (shape_sorts (node_shape n)) (map Inl \<tau>s)"
      using args
      by (intro list_all2_fits_shape_sorts[where \<sigma> = id_subst]) (simp add: list_all2_map2)

    then show
      "(replicate (length \<tau>s) None, map Inl \<tau>s, Inl c) \<in> shaped_sig (pi_sig \<F> decl) (node_shape n)"
      using \<tau>s list_all2_lengthD[OF args]
      by
        (simp add:
          mem_shaped_sig_iff mem_pi_sig_iff node_args_sorts[symmetric] list_all2_conv_all_nth)

    show
      "list_all2 (\<lambda>x t. pred_option (\<lambda>y. y \<cdot>v id_subst = t) x) (replicate (length \<tau>s) None)
        (node_args n)"
      using list_all2_lengthD[OF args]
      by (simp add: list_all2_conv_all_nth)

    show "map Inl \<tau>s = map (\<lambda>A. A \<cdot>\<tau> id_subst) (map Inl \<tau>s)"
      by simp

    show "Inl c = Inl c \<cdot>\<tau> id_subst"
      by simp
  qed

  moreover have "list_all2 (welltyped \<V>) (node_args n) (map Inl \<tau>s)"
    using args
    by (simp add: list_all2_map2)

  ultimately show "welltyped \<V> (Node n) (Inl c)"
    unfolding welltyped_Node_iff
    by blast
qed

text \<open>A node of a declared shape instantiates the type parameters by its arguments at the binders,
  and every argument has its declared type under this instantiation.\<close>

lemma welltyped_Node_Inr_iff:
  assumes vars_exist
  shows
    "welltyped \<V> (Node n) (Inr b) \<longleftrightarrow>
      (\<exists>as B \<sigma>. decl (node_shape n) = Some (as, B) \<and>
        (\<forall>y. Some y \<in> fst ` set as \<longrightarrow> (\<exists>s. type_sort s = Some (var_sort y))) \<and>
        list_all2 (\<lambda>a t. pred_option (\<lambda>\<alpha>. \<alpha> \<cdot>v \<sigma> = t) (fst a)) as (node_args n) \<and>
        list_all2 (\<lambda>t a. welltyped \<V> t (snd a \<cdot>\<tau> \<sigma>)) (node_args n) as \<and> b = B \<cdot>t \<sigma>)"
  (is "_ \<longleftrightarrow> ?decl")
proof
  assume "welltyped \<V> (Node n) (Inr b)"

  then obtain \<tau>s where
    args: "list_all2 (welltyped \<V>) (node_args n) \<tau>s" and declares: "declares n \<tau>s (Inr b)"
    unfolding welltyped_Node_iff
    by blast

  then obtain as B \<sigma> where
    decl: "decl (node_shape n) = Some (as, B)" and
    binders: "\<forall>y. Some y \<in> fst ` set as \<longrightarrow> (\<exists>s. type_sort s = Some (var_sort y))" and
    \<sigma>: "list_all2 (\<lambda>x t. pred_option (\<lambda>y. y \<cdot>v \<sigma> = t) x) (map fst as) (node_args n)" and
    \<tau>s: "\<tau>s = map (\<lambda>A. A \<cdot>\<tau> \<sigma>) (map snd as)" and
    b: "b = B \<cdot>t \<sigma>"
    unfolding declares_def
    by (auto simp: mem_shaped_sig_iff mem_pi_sig_iff)

  show ?decl
  proof (intro exI conjI)

    show "decl (node_shape n) = Some (as, B)"
      by (fact decl)

    show "\<forall>y. Some y \<in> fst ` set as \<longrightarrow> (\<exists>s. type_sort s = Some (var_sort y))"
      by (fact binders)

    show "list_all2 (\<lambda>a t. pred_option (\<lambda>\<alpha>. \<alpha> \<cdot>v \<sigma> = t) (fst a)) as (node_args n)"
      using \<sigma>
      by (simp add: list_all2_map1)

    show "list_all2 (\<lambda>t a. welltyped \<V> t (snd a \<cdot>\<tau> \<sigma>)) (node_args n) as"
      using args
      unfolding \<tau>s
      by (simp add: list_all2_map2)

    show "b = B \<cdot>t \<sigma>"
      by (fact b)
  qed
next
  assume ?decl

  then obtain as B \<sigma> where
    decl: "decl (node_shape n) = Some (as, B)" and
    binders: "\<forall>y. Some y \<in> fst ` set as \<longrightarrow> (\<exists>s. type_sort s = Some (var_sort y))" and
    \<sigma>: "list_all2 (\<lambda>a t. pred_option (\<lambda>\<alpha>. \<alpha> \<cdot>v \<sigma> = t) (fst a)) as (node_args n)" and
    args: "list_all2 (\<lambda>t a. welltyped \<V> t (snd a \<cdot>\<tau> \<sigma>)) (node_args n) as" and
    b: "b = B \<cdot>t \<sigma>"
    by blast

  have "declares n (map (\<lambda>a. snd a \<cdot>\<tau> \<sigma>) as) (Inr b)"
    unfolding declares_def
  proof (intro exI conjI)

    have "list_all2 fits (shape_sorts (node_shape n)) (map snd as)"
      using args
      by (intro list_all2_fits_shape_sorts[where \<sigma> = \<sigma>]) (simp add: list_all2_map2)

    moreover have
      "list_all2 (\<lambda>s x. pred_option (\<lambda>y. var_sort y = s) x) (shape_sorts (node_shape n))
        (map fst as)"
      using \<sigma>
      by (intro list_all2_binder_shape_sorts[OF assms]) (simp add: list_all2_map1)

    ultimately show "(map fst as, map snd as, Inr B) \<in> shaped_sig (pi_sig \<F> decl) (node_shape n)"
      using decl binders
      by (simp add: mem_shaped_sig_iff mem_pi_sig_iff)

    show "list_all2 (\<lambda>x t. pred_option (\<lambda>y. y \<cdot>v \<sigma> = t) x) (map fst as) (node_args n)"
      using \<sigma>
      by (simp add: list_all2_map1)

    show "map (\<lambda>a. snd a \<cdot>\<tau> \<sigma>) as = map (\<lambda>A. A \<cdot>\<tau> \<sigma>) (map snd as)"
      by simp

    show "Inr b = Inr B \<cdot>\<tau> \<sigma>"
      using b
      by simp
  qed

  moreover have "list_all2 (welltyped \<V>) (node_args n) (map (\<lambda>a. snd a \<cdot>\<tau> \<sigma>) as)"
    using args
    by (simp add: list_all2_map2)

  ultimately show "welltyped \<V> (Node n) (Inr b)"
    unfolding welltyped_Node_iff
    by blast
qed

end

text \<open>If the types decide the sorts and the nodes are constructible, the nodes realize the
  signature: arguments whose sorts fit the argument types of an entry have the sorts of its shape,
  so they make a node of the shape.\<close>

locale_ext sorted_free_term_pi_sort_deciding_type_system =
  sorted_free_term_pi_type_system +
  sorted_free_term_sort_deciding_type_system +
  constructible_node_functor
  via sorted_free_term_type_system, shaped_node_functor
begin

sublocale_ext sorted_free_term_realized_type_system
  via sorted_free_term_type_system
proof unfold_locales
  fix sh xs As B ts
  assume
    sig: "(xs, As, B) \<in> shaped_sig (pi_sig \<F> decl) sh" and
    args: "list_all2 (\<lambda>t A. fits (term_sort t) A) ts As"

  have shape: "list_all2 fits (shape_sorts sh) As"
    using sig
    by (simp add: mem_shaped_sig_iff)

  have "map term_sort ts = shape_sorts sh"
  proof (rule nth_equalityI)

    show "length (map term_sort ts) = length (shape_sorts sh)"
      using list_all2_lengthD[OF args] list_all2_lengthD[OF shape]
      by simp
  next
    fix i
    assume "i < length (map term_sort ts)"

    then show "map term_sort ts ! i = shape_sorts sh ! i"
      using args shape fits_unique
      by (auto simp: list_all2_conv_all_nth)
  qed

  then show "\<exists>n. node_shape n = sh \<and> node_args n = ts"
    by (rule node_exists)
next
  fix sh xs As B i y
  assume "(xs, As, B) \<in> shaped_sig (pi_sig \<F> decl) sh" "i < length xs" "xs ! i = Some y"

  then show "fits (var_sort y) (As ! i)"
    by (auto simp: mem_shaped_sig_iff list_all2_conv_all_nth)
next
  fix sh xs As B y
  assume "(xs, As, B) \<in> shaped_sig (pi_sig \<F> decl) sh" "Some y \<in> set xs"

  then show "\<exists>s. type_sort s = Some (var_sort y)"
    by (simp add: mem_shaped_sig_iff)
qed

end

locale sorted_free_term_pi_typed_update =
  sorted_free_term_pi_type_system where
    term_sort = term_sort and var_sort = var_sort and node_shape = node_shape +
  sorted_free_term_update where term_sort = term_sort and var_sort = var_sort
  for
    term_sort :: "'t \<Rightarrow> 'sort" and
    var_sort :: "'v \<Rightarrow> 'sort" and
    node_shape :: "'node \<Rightarrow> 'shape"
begin

sublocale sorted_free_term_typed_update where sig = "shaped_sig (pi_sig \<F> decl)"
  by unfold_locales

end

text \<open>The types of the variables are inhabited, if every constant kind has a ground type and every
  ground type of a kind has a ground term, of the sort of every variable that they fit. A ground
  term of a type is only asked for if there are variables: a declaration that binds its type
  types no term without them.\<close>

locale sorted_free_term_pi_inhabited_type_system =
  sorted_free_term_pi_typed_update +
  assumes
    kinds_have_ground_types:
      "\<And>\<V> x \<kappa>. type_sort (var_sort x) = None \<Longrightarrow>
        \<exists>\<tau>. is_ground \<tau> \<and> term_sort \<tau> = var_sort x \<and> \<V> \<turnstile> \<tau> : Inl \<kappa>" and
    types_have_ground_terms:
      "\<And>\<V> x \<tau> \<kappa>. vars_exist \<Longrightarrow> type_sort (var_sort x) = Some (term_sort \<tau>) \<Longrightarrow>
        is_ground \<tau> \<Longrightarrow> \<V> \<turnstile> \<tau> : \<kappa> \<Longrightarrow> is_kind \<kappa> \<Longrightarrow>
        \<exists>t. is_ground t \<and> term_sort t = var_sort x \<and> \<V> \<turnstile> t : Inr \<tau>"
begin

sublocale_ext witnessed_typed_substitution
  via typed_subst_update
proof unfold_locales
  fix \<V> x \<tau>
  assume
    exists_nonground: exists_nonground and
    x: "\<V> \<turnstile> x \<cdot>v id_subst : \<tau>" and
    ground: "type.is_ground \<tau>"

  have vars_exist: vars_exist
    using exists_nonground
    unfolding exists_nonground_iff_vars_exist .

  have fits: "fits (var_sort x) \<tau>" and
    \<tau>_welltyped: "\<And>\<tau>\<^sub>1. \<tau> = Inr \<tau>\<^sub>1 \<Longrightarrow> \<exists>\<kappa>. \<V> \<turnstile> \<tau>\<^sub>1 : \<kappa> \<and> is_kind \<kappa>"
    using x
    unfolding apply_subst_id_subst[OF vars_exist] welltyped_return_iff[OF vars_exist]
    by simp_all

  have "\<exists>t. is_ground t \<and> \<V> \<turnstile> t : \<tau> \<and> var_sort x = term_sort t"
  proof (cases \<tau>)
    case (Inl \<kappa>)

    then show ?thesis
      using fits kinds_have_ground_types[where \<V> = \<V> and x = x and \<kappa> = \<kappa>]
      by (auto simp: fits_def)
  next
    case (Inr \<tau>\<^sub>1)

    obtain \<kappa> where "\<V> \<turnstile> \<tau>\<^sub>1 : \<kappa>" and "is_kind \<kappa>"
      using \<tau>_welltyped[OF Inr]
      by blast

    moreover have "type_sort (var_sort x) = Some (term_sort \<tau>\<^sub>1)" and "is_ground \<tau>\<^sub>1"
      using fits ground
      unfolding Inr
      by (simp_all add: fits_def)

    ultimately obtain t where
      "is_ground t" "term_sort t = var_sort x" "\<V> \<turnstile> t : Inr \<tau>\<^sub>1"
      using types_have_ground_terms[OF vars_exist]
      by blast

    then show ?thesis
      unfolding Inr
      by auto
  qed

  then obtain t where "is_ground t" and "\<V> \<turnstile> t : \<tau>" and "var_sort x = term_sort t"
    by blast

  with vars_exist show "\<exists>\<gamma>. is_ground (x \<cdot>v \<gamma>) \<and> \<V> \<turnstile> x \<cdot>v \<gamma> : \<tau>"
    by (intro exI[of _ "id_subst\<lbrakk>x := t\<rbrakk>"]) simp
qed

end

locale sorted_free_term_pi_welltyped_signature =
  sorted_free_term_pi_type_system +
  assumes decl_welltyped: "\<And>sh as B. decl sh = Some (as, B) \<Longrightarrow> is_welltyped (map_of as \<circ> Some) B"
begin

sublocale sorted_free_term_welltyped_declarations where sig = "shaped_sig (pi_sig \<F> decl)"
proof unfold_locales
  fix sh xs As' b
  assume "(xs, As', Inr b) \<in> shaped_sig (pi_sig \<F> decl) sh"

  then have "(xs, As', Inr b) \<in> pi_sig \<F> decl sh"
    by (simp add: mem_shaped_sig_iff)

  then show "is_welltyped (map_of (zip xs As') \<circ> Some) b"
  proof (cases rule: pi_sig_cases)
    case mono

    then have False
      by simp

    then show ?thesis ..
  next
    case (decl as B)

    then show ?thesis
      using decl_welltyped[OF decl(1)]
      by (simp add: zip_map_fst_snd)
  qed
qed

end


subsection \<open>Extensions of \<open>\<Pi>\<close>-signatures\<close>

text \<open>A homomorphism of free terms extends a \<open>\<Pi>\<close>-signature, if the shapes of the source keep their
  kinds and their declarations in the target. The signature of the target then has, at a shape of
  the source, exactly the images of its entries.\<close>

locale sorted_free_term_pi_signature_extension =
  sorted_free_term_pi_typed_update where
    map_node = map_node and term_sort = term_sort and var_sort = var_sort and
    id_subst = id_subst and node_shape = node_shape and type_sort = type_sort and \<F> = \<F> and
    decl = decl +
  target: sorted_free_term_pi_type_system where
    node_sort = node_sort' and apply_arrow = apply_arrow' and id_arrow = id_arrow' and
    comp_arrow = comp_arrow' and out = out' and Node = Node' and apply_subst = apply_subst' and
    comp_subst = comp_subst' and node_to_set = node_to_set' and return = return' and
    subst_arrow = subst_arrow' and node_args = node_args' and type_sort = type_sort and \<F> = \<F>' and
    decl = decl' and map_node = map_node' and term_sort = term_sort' and var_sort = var_sort and
    id_subst = id_subst' and node_shape = node_shape' and shape_sorts = shape_sorts' +
  sorted_free_term_homomorphism where
    map_node = map_node and term_sort = term_sort and var_sort = var_sort and
    id_subst = id_subst and node_shape = node_shape and map_node' = map_node' and
    term_sort' = term_sort' and id_subst' = id_subst' and node_shape' = node_shape'
  for
    map_node :: "'node \<Rightarrow> 'arrow \<Rightarrow> 'node" and
    term_sort :: "'t \<Rightarrow> 'sort" and
    var_sort :: "'v \<Rightarrow> 'sort" and
    id_subst :: 'subst and
    node_shape :: "'node \<Rightarrow> 'shape" and
    map_node' :: "'node' \<Rightarrow> 'arrow' \<Rightarrow> 'node'" and
    term_sort' :: "'t' \<Rightarrow> 'sort" and
    id_subst' :: "'subst'" and
    node_shape' :: "'node' \<Rightarrow> 'shape'" and
    \<F> :: "'shape \<Rightarrow> 'const list \<Rightarrow> 'const option" and
    decl :: "'shape \<Rightarrow> (('v option \<times> ('const + 't)) list \<times> 't) option" and
    \<F>' :: "'shape' \<Rightarrow> 'const list \<Rightarrow> 'const option" and
    decl' :: "'shape' \<Rightarrow> (('v option \<times> ('const + 't')) list \<times> 't') option" and
    type_sort :: "'sort \<Rightarrow> 'sort option" and
    shape_sorts' :: "'shape' \<Rightarrow> 'sort list" +
  assumes
    shape_sorts_shape_embed: "\<And>sh. shape_sorts' (shape_embed sh) = shape_sorts sh" and
    mono_shape_embed: "\<And>sh. \<F>' (shape_embed sh) = \<F> sh" and
    decl_shape_embed:
      "\<And>sh. decl' (shape_embed sh) =
        map_option
          (map_prod (List.map (map_prod (\<lambda>x. x) (map_sum (\<lambda>c. c) embed))) embed) (decl sh)"
begin

lemma pi_sig_shape_embed:
  "pi_sig \<F>' decl' (shape_embed sh) =
    (\<lambda>(xs, As, B). (xs, List.map type_embed As, type_embed B)) ` pi_sig \<F> decl sh"
proof -

  have mono:
    "(\<lambda>(xs, As, B). (xs, List.map type_embed As, type_embed B)) ` mono_entries \<F> sh =
      mono_entries \<F> sh"
    by (fastforce simp: image_iff comp_def)

  have decl:
    "(\<lambda>(xs, As, B). (xs, List.map type_embed As, type_embed B)) `
      {(List.map fst as, List.map snd as, Inr B) | as B. decl sh = Some (as, B)} =
      {(List.map fst as, List.map snd as, Inr B) | as B.
        map_option (map_prod (List.map (map_prod (\<lambda>x. x) type_embed)) embed) (decl sh) =
          Some (as, B)}"
    by (force simp: image_iff comp_def)

  show ?thesis
    unfolding pi_sig_def mono_shape_embed decl_shape_embed image_Un mono decl ..
qed

text \<open>An embedded shape keeps the sorts of its arguments, and an embedded type fits the sorts that
  the type fits. So the entries of the target that fit an embedded shape are the images of the
  entries that fit the shape.\<close>

lemma shaped_sig_shape_embed:
  "target.shaped_sig (pi_sig \<F>' decl') (shape_embed sh) =
    (\<lambda>(xs, As, B). (xs, List.map type_embed As, type_embed B)) ` shaped_sig (pi_sig \<F> decl) sh"
proof -

  have fits: "target.fits s (type_embed A) \<longleftrightarrow> fits s A" for s A
    by (cases A) (simp_all add: fits_def target.fits_def term_sort_embed)

  show ?thesis
    unfolding target.shaped_sig_def shaped_sig_def pi_sig_shape_embed shape_sorts_shape_embed
    by (force simp: image_iff list_all2_map2 fits)
qed

end


subsection \<open>The witness extension of a \<open>\<Pi>\<close>-signature\<close>

text \<open>Over two levels of sorts, an extension of a \<open>\<Pi>\<close>-signature is a witness extension, if the
  target has a type constant of every kind and a witness \<open>w : \<Pi>\<alpha> : \<kappa>. \<alpha>\<close> for every kind \<open>\<kappa>\<close>, in
  the sorts of the variables, and adds nothing else: a shape that it adds with a kind is a type
  constant, as its kinds that fit the shape take no arguments, and a shape that it adds with a
  declaration is a witness. A witness binds a variable,
  so the target only adds one if there are variables. It is a homomorphism of signatures: the kinds
  are constants. Every kind of the target has a ground type, a type constant, and with variables
  every ground type of the target has a ground term, the witness at this type. So the types of
  the variables of the target are inhabited, if its substitutions can be updated.\<close>

locale_ext sorted_free_term_pi_witness_extension =
  sorted_free_term_pi_signature_extension +
  target: sorted_free_term_update where subst_update = subst_update'
  for subst_update'
  via target: sorted_free_term +
  assumes
    two_level_sorts: "\<And>s s'. type_sort s = Some s' \<Longrightarrow> type_sort s' = None" and
    type_constants:
      "\<And>x \<kappa>. type_sort (var_sort x) = None \<Longrightarrow>
        \<exists>n. node_sort' n = var_sort x \<and> node_args' n = [] \<and> \<F>' (node_shape' n) [] = Some \<kappa>" and
    witnesses:
      "\<And>x \<tau> \<kappa>. type_sort (var_sort x) = Some (term_sort' \<tau>) \<Longrightarrow>
        \<exists>n \<alpha>. node_sort' n = var_sort x \<and> node_args' n = [\<tau>] \<and>
          decl' (node_shape' n) = Some ([(Some \<alpha>, Inl \<kappa>)], return' \<alpha>)" and
    only_type_constants:
      "\<And>sh' \<kappa>s \<kappa>. sh' \<notin> range shape_embed \<Longrightarrow> \<F>' sh' \<kappa>s = Some \<kappa> \<Longrightarrow>
        list_all2 target.fits (shape_sorts' sh') (List.map Inl \<kappa>s) \<Longrightarrow> \<kappa>s = []" and
    only_witnesses:
      "\<And>sh' as B. sh' \<notin> range shape_embed \<Longrightarrow> decl' sh' = Some (as, B) \<Longrightarrow>
        vars_exist \<and> (\<exists>\<alpha> \<kappa>. as = [(Some \<alpha>, Inl \<kappa>)] \<and> B = return' \<alpha>)"
begin

sublocale_ext sorted_free_term_signature_homomorphism
  via sorted_free_term_typed_update, target: sorted_free_term_type_system
proof unfold_locales
  fix sh

  show
    "target.shaped_sig (pi_sig \<F>' decl') (shape_embed sh) =
      (\<lambda>(xs, As, B). (xs, List.map (map_sum (\<lambda>c. c) embed) As, map_sum (\<lambda>c. c) embed B)) `
        shaped_sig (pi_sig \<F> decl) sh"
    by (rule shaped_sig_shape_embed)
next
  fix \<kappa>
  assume "target.is_kind (map_sum (\<lambda>c. c) embed \<kappa>)"

  then have "isl (map_sum (\<lambda>c. c) embed \<kappa>)"
    using target.isl_if_is_kind two_level_sorts
    by blast

  then show "is_kind \<kappa>"
    by (cases \<kappa>) simp_all
qed

lemma target_kinds_have_ground_types:
  assumes "type_sort (var_sort x) = None"
  shows "\<exists>\<tau>. target.is_ground \<tau> \<and> term_sort' \<tau> = var_sort x \<and> target.welltyped \<V> \<tau> (Inl \<kappa>)"
proof -

  obtain n where
    n: "node_sort' n = var_sort x" "node_args' n = []" "\<F>' (node_shape' n) [] = Some \<kappa>"
    using type_constants[OF assms]
    by blast

  have
    "target.is_ground (Node' n)" "term_sort' (Node' n) = var_sort x"
    "target.welltyped \<V> (Node' n) (Inl \<kappa>)"
    using n
    by (auto simp: target.all_vars_Node target.to_set_node_args target.welltyped_Node_Inl_iff)

  then show ?thesis
    by blast
qed

lemma target_types_have_ground_terms:
  assumes
    vars_exist "type_sort (var_sort x) = Some (term_sort' \<tau>)" "target.is_ground \<tau>"
    "target.welltyped \<V> \<tau> \<kappa>" "target.is_kind \<kappa>"
  shows "\<exists>t. target.is_ground t \<and> term_sort' t = var_sort x \<and> target.welltyped \<V> t (Inr \<tau>)"
proof -

  have target_vars_exist: target.vars_exist
    using assms(1) vars_exist_iff
    by blast

  have "isl \<kappa>"
    using target.isl_if_is_kind assms(5) two_level_sorts
    by blast

  then obtain c where \<kappa>: "\<kappa> = Inl c"
    by (cases \<kappa>) simp_all

  obtain n \<alpha> where
    n: "node_sort' n = var_sort x" "node_args' n = [\<tau>]"
      "decl' (node_shape' n) = Some ([(Some \<alpha>, Inl c)], return' \<alpha>)"
    using witnesses[OF assms(2)]
    by blast

  have \<alpha>_sort: "var_sort \<alpha> = term_sort' \<tau>"
    using target.decl_sort[OF n(3)] assms(2) target.sort_return[OF target_vars_exist, of \<alpha>]
    unfolding n(1)
    by simp

  have \<sigma>: "apply_subst' \<alpha> (subst_update' id_subst' \<alpha> \<tau>) = \<tau>"
    using target.apply_subst.subst_update_same[OF target_vars_exist \<alpha>_sort] .

  have \<alpha>_type_sort: "\<exists>s. type_sort s = Some (var_sort \<alpha>)"
    using assms(2) \<alpha>_sort
    by auto

  have "target.welltyped \<V> (Node' n) (Inr \<tau>)"
    unfolding target.welltyped_Node_Inr_iff[OF target_vars_exist] n
    using
      \<alpha>_type_sort \<sigma> assms(4)
      target.subst_return[OF target_vars_exist, of \<alpha> "subst_update' id_subst' \<alpha> \<tau>"]
    unfolding \<kappa>
    by
      (intro
        exI[of _ "[(Some \<alpha>, Inl c)]"] exI[of _ "return' \<alpha>"]
        exI[of _ "subst_update' id_subst' \<alpha> \<tau>"])
      simp

  moreover have "target.is_ground (Node' n)"
    using assms(3)
    by (simp add: target.all_vars_Node target.to_set_node_args n(2))

  moreover have "term_sort' (Node' n) = var_sort x"
    using n(1)
    by simp

  ultimately show ?thesis
    by blast
qed

sublocale_ext target: sorted_free_term_pi_inhabited_type_system
  via target: sorted_free_term_pi_type_system, target: sorted_free_term_update
proof unfold_locales

  show
    "\<exists>\<tau>. target.is_ground \<tau> \<and> term_sort' \<tau> = var_sort x \<and> target.welltyped \<V> \<tau> (Inl \<kappa>)"
    if "type_sort (var_sort x) = None" for \<V> x \<kappa>
    using that
    by (rule target_kinds_have_ground_types)
next

  show "\<exists>t. target.is_ground t \<and> term_sort' t = var_sort x \<and> target.welltyped \<V> t (Inr \<tau>)"
    if
      target.vars_exist
      "type_sort (var_sort x) = Some (term_sort' \<tau>)"
      "target.is_ground \<tau>"
      "target.welltyped \<V> \<tau> \<kappa>"
      "target.is_kind \<kappa>"
    for \<V> x \<tau> \<kappa>
    using that
    unfolding vars_exist_iff
    by (rule target_types_have_ground_terms)
qed

text \<open>A shape that the target adds has one entry: it is a type constant or a witness.\<close>

lemma new_shape_cases:
  assumes "sh' \<notin> range shape_embed" "(xs, As, B) \<in> target.shaped_sig (pi_sig \<F>' decl') sh'"
  obtains
    (type_constant) \<kappa> where "target.shaped_sig (pi_sig \<F>' decl') sh' = {([], [], Inl \<kappa>)}"
  | (witness) \<alpha> \<kappa> where
      vars_exist
      "target.shaped_sig (pi_sig \<F>' decl') sh' = {([Some \<alpha>], [Inl \<kappa>], Inr (return' \<alpha>))}"
      "decl' sh' \<noteq> None"
  using assms(2)[unfolded target.mem_shaped_sig_iff, THEN conjunct1]
proof (cases rule: target.pi_sig_cases)
  case mono

  then obtain \<kappa>s \<kappa> where
    entry: "xs = replicate (length \<kappa>s) None" "As = List.map Inl \<kappa>s" "B = Inl \<kappa>" and
    \<kappa>s: "\<F>' sh' \<kappa>s = Some \<kappa>"
    by blast

  have fits: "list_all2 target.fits (shape_sorts' sh') As"
    using assms(2)
    unfolding target.mem_shaped_sig_iff
    by blast

  then have "\<kappa>s = []"
    using only_type_constants[OF assms(1) \<kappa>s]
    unfolding entry
    by blast

  then have \<kappa>: "\<F>' sh' [] = Some \<kappa>" and sorts: "shape_sorts' sh' = []"
    using \<kappa>s fits
    unfolding entry
    by auto

  have decl': "decl' sh' = None"
    using target.mono_decl_disjoint[OF \<kappa>] .

  have
    "(xs', As', B') \<in> target.shaped_sig (pi_sig \<F>' decl') sh' \<longleftrightarrow>
      (xs', As', B') = ([], [], Inl \<kappa>)" for xs' As' B'
    using \<kappa> sorts decl'
    unfolding target.mem_shaped_sig_iff pi_sig_def
    by auto

  then have "target.shaped_sig (pi_sig \<F>' decl') sh' = {([], [], Inl \<kappa>)}"
    by auto

  then show ?thesis
    by (rule type_constant)
next
  case (decl as B')

  obtain \<alpha> \<kappa> where
    vars_exist: vars_exist and as: "as = [(Some \<alpha>, Inl \<kappa>)]" and B': "B' = return' \<alpha>"
    using only_witnesses[OF assms(1) decl(1)]
    by blast

  have declared: "decl' sh' \<noteq> None"
    using decl(1)
    by simp

  have "\<F>' sh' \<kappa>s = None" for \<kappa>s
    using target.mono_decl_disjoint[of sh' \<kappa>s] decl(1)
    by fastforce

  then have "pi_sig \<F>' decl' sh' = {([Some \<alpha>], [Inl \<kappa>], Inr (return' \<alpha>))}"
    unfolding pi_sig_def decl(1) as B'
    by force

  then have "target.shaped_sig (pi_sig \<F>' decl') sh' = {([Some \<alpha>], [Inl \<kappa>], Inr (return' \<alpha>))}"
    using assms(2)
    by (auto simp: target.shaped_sig_def)

  with vars_exist show ?thesis
    using declared
    by (rule witness)
qed

end

end
