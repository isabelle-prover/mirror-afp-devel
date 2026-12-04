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
    ('v option list \<times> ('const + 't) list \<times> ('const + 't)) set"
where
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
  constant types, their kinds.\<close>

locale sorted_free_term_mono_signature =
  sorted_free_term_unification where
    term_sort = term_sort and var_sort = var_sort and node_shape = node_shape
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

sublocale sorted_free_term_types
  by unfold_locales

lemma pi_sig_cases:
  assumes "(xs, As', B') \<in> pi_sig \<F> decl sh"
  obtains
    (mono) "(xs, As', B') \<in> mono_entries \<F> sh"
  | (decl) as B where
      "decl sh = Some (as, B)" "xs = map fst as" "As' = map snd as" "B' = Inr B"
  using assms
  unfolding mem_pi_sig_iff
  by blast

sublocale sorted_free_term_type_system where sig = "pi_sig \<F> decl"
proof unfold_locales
  fix sh xs As' B' i
  assume decl: "(xs, As', B') \<in> pi_sig \<F> decl sh" and i: "i < length As'"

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
  assume "(xs, As', B') \<in> pi_sig \<F> decl sh"

  then show "type.vars B' \<subseteq> \<Union> (set_option ` set xs)"
    using decl_result_vars
    by (cases rule: pi_sig_cases) auto
next
  fix n xs As' B'
  assume "(xs, As', B') \<in> pi_sig \<F> decl (node_shape n)"

  then show
    "case B' of Inl _ \<Rightarrow> type_sort (node_sort n) = None
      | Inr \<tau> \<Rightarrow> type_sort (node_sort n) = Some (term_sort \<tau>)"
    using mono_sort decl_sort
    by (cases rule: pi_sig_cases) auto
next
  fix sh xs As B xs' As' B' \<sigma> \<sigma>'
  assume
    "(xs, As, B) \<in> pi_sig \<F> decl sh" "(xs', As', B') \<in> pi_sig \<F> decl sh"
    "(xs, As, B) \<noteq> (xs', As', B')" "map (\<lambda>A. A \<cdot>\<tau> \<sigma>) As = map (\<lambda>A. A \<cdot>\<tau> \<sigma>') As'"

  then show "list_all type.is_ground As \<and> type.is_ground B \<and> B = B'"
    by (auto simp: mem_pi_sig_iff comp_def dest: mono_decl_disjoint)
qed

named_notation welltyped: welltyped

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
    by (auto simp: mem_pi_sig_iff comp_def)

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

    show "(replicate (length \<tau>s) None, map Inl \<tau>s, Inl c) \<in> pi_sig \<F> decl (node_shape n)"
      using \<tau>s
      by (simp add: mem_pi_sig_iff)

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
  "welltyped \<V> (Node n) (Inr b) \<longleftrightarrow>
    (\<exists>as B \<sigma>. decl (node_shape n) = Some (as, B) \<and>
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
    \<sigma>: "list_all2 (\<lambda>x t. pred_option (\<lambda>y. y \<cdot>v \<sigma> = t) x) (map fst as) (node_args n)" and
    \<tau>s: "\<tau>s = map (\<lambda>A. A \<cdot>\<tau> \<sigma>) (map snd as)" and
    b: "b = B \<cdot>t \<sigma>"
    unfolding declares_def
    by (auto simp: mem_pi_sig_iff)

  show ?decl
  proof (intro exI conjI)

    show "decl (node_shape n) = Some (as, B)"
      by (fact decl)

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
    \<sigma>: "list_all2 (\<lambda>a t. pred_option (\<lambda>\<alpha>. \<alpha> \<cdot>v \<sigma> = t) (fst a)) as (node_args n)" and
    args: "list_all2 (\<lambda>t a. welltyped \<V> t (snd a \<cdot>\<tau> \<sigma>)) (node_args n) as" and
    b: "b = B \<cdot>t \<sigma>"
    by blast

  have "declares n (map (\<lambda>a. snd a \<cdot>\<tau> \<sigma>) as) (Inr b)"
    unfolding declares_def
  proof (intro exI conjI)

    show "(map fst as, map snd as, Inr B) \<in> pi_sig \<F> decl (node_shape n)"
      using decl
      by (simp add: mem_pi_sig_iff)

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

locale sorted_free_term_pi_typed_update =
  sorted_free_term_pi_type_system where
    term_sort = term_sort and var_sort = var_sort and node_shape = node_shape +
  sorted_free_term_update where term_sort = term_sort and var_sort = var_sort
  for
    term_sort :: "'t \<Rightarrow> 'sort" and
    var_sort :: "'v \<Rightarrow> 'sort" and
    node_shape :: "'node \<Rightarrow> 'shape"
begin

sublocale sorted_free_term_typed_update where sig = "pi_sig \<F> decl"
  by unfold_locales

end

text \<open>The types of the variables are inhabited, if every constant kind has a ground type and every
  ground type of a kind has a ground term, of the sort of every variable that they fit.\<close>

locale sorted_free_term_pi_inhabited_type_system =
  sorted_free_term_pi_typed_update +
  assumes
    kinds_have_ground_types:
      "\<And>\<V> x \<kappa>. type_sort (var_sort x) = None \<Longrightarrow>
        \<exists>\<tau>. is_ground \<tau> \<and> term_sort \<tau> = var_sort x \<and> \<V> \<turnstile> \<tau> : Inl \<kappa>" and
    types_have_ground_terms:
      "\<And>\<V> x \<tau> \<kappa>. type_sort (var_sort x) = Some (term_sort \<tau>) \<Longrightarrow> is_ground \<tau> \<Longrightarrow>
        \<V> \<turnstile> \<tau> : \<kappa> \<Longrightarrow> is_kind \<kappa> \<Longrightarrow>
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
      using types_have_ground_terms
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

sublocale sorted_free_term_welltyped_declarations where sig = "pi_sig \<F> decl"
proof unfold_locales
  fix sh xs As' b
  assume "(xs, As', Inr b) \<in> pi_sig \<F> decl sh"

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

end
