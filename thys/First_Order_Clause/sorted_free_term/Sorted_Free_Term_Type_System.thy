theory Sorted_Free_Term_Type_System
  imports
    Rigid_Sorted_Free_Term
    Abstract_Substitution.Sorted_Typed_Substitution
    Abstract_Substitution.Endomap_Abstract_Substitution_Lifting
    Abstract_Substitution.Substitution_Lifting
begin


section \<open>Typing free terms\<close>

text \<open>A type of a free term is a constant or an expression, and the substitutions of the
  expressions act on the types. This layer does not depend on a signature: an instance interprets
  it once and can use its facts when it proves the assumptions on its signature.\<close>

locale sorted_free_term_types =
  rigid_sorted_free_term where
    map_node = map_node and term_sort = term_sort and var_sort = var_sort and
    id_subst = id_subst and node_shape = node_shape +
  type: endomap_abstract_substitution_lifting where
    id_subst = id_subst and sub_subst = subst and sub_is_ground = is_ground and
    map = "map_sum (\<lambda>x :: 'const. x)" and to_set = Basic_BNFs.setr +
  type: substitution_lifting where
    id_subst = id_subst and sub_subst = subst and sub_vars = all_vars and
    sub_is_ground = is_ground and apply_subst = apply_subst and subst = type.subst and
    to_set = "Basic_BNFs.setr :: 'const + 't \<Rightarrow> 't set"
  for
    map_node :: "'node \<Rightarrow> 'arrow \<Rightarrow> 'node" and
    term_sort :: "'t \<Rightarrow> 'sort" and
    var_sort :: "'v \<Rightarrow> 'sort" and
    id_subst :: 'subst and
    node_shape :: "'node \<Rightarrow> 'shape"
begin

named_notation type_subst: type.subst

named_notation type_subst_option: type.subst_option

text \<open>The substitution leaves the constant types alone and substitutes the types that are
  expressions.\<close>

lemma type_subst_Inl [simp]: "Inl c \<cdot>\<tau> \<sigma> = Inl c"
  unfolding type.subst_def
  by simp

lemma type_subst_Inr [simp]: "Inr \<tau> \<cdot>\<tau> \<sigma> = Inr (\<tau> \<cdot>t \<sigma>)"
  unfolding type.subst_def
  by simp

lemma type_vars_Inl [simp]: "type.vars (Inl c) = {}"
  unfolding type.vars_def
  by simp

lemma type_vars_Inr [simp]: "type.vars (Inr \<tau>) = all_vars \<tau>"
  unfolding type.vars_def
  by simp

lemma type_is_ground_Inl [simp]: "type.is_ground (Inl c)"
  unfolding type.is_ground_def
  by simp

lemma type_is_ground_Inr [simp]: "type.is_ground (Inr \<tau>) \<longleftrightarrow> is_ground \<tau>"
  unfolding type.is_ground_def
  by simp

sublocale type: subst_eq_lifting where
  sub_subst = subst and sub_vars = all_vars and sub_is_ground = is_ground and
  subst = type.subst and to_set = Basic_BNFs.setr
  by unfold_locales

sublocale type: vars_subst_lifting where
  sub_subst = subst and sub_vars = all_vars and sub_is_ground = is_ground and
  subst = type.subst and to_set = Basic_BNFs.setr and
  base_subst = subst and base_vars = all_vars and base_is_ground = is_ground
  by unfold_locales

lemma map_type_subst_if_ground:
  assumes "list_all type.is_ground \<tau>s"
  shows "map (\<lambda>\<tau>. \<tau> \<cdot>\<tau> \<sigma>) \<tau>s = \<tau>s"
  using assms
  by (induction \<tau>s) auto

end

text \<open>The types of the expressions of a sort are constants, or expressions of a sort of types. A
  type fits a sort if it is a constant and the expressions of the sort are typed by constants, or
  if it is an expression of the sort of their types.\<close>

locale sorted_free_term_type_sorts =
  sorted_free_term_types where
    map_node = map_node and term_sort = term_sort and var_sort = var_sort and
    id_subst = id_subst and node_shape = node_shape
  for
    map_node :: "'node \<Rightarrow> 'arrow \<Rightarrow> 'node" and
    term_sort :: "'t \<Rightarrow> 'sort" and
    var_sort :: "'v \<Rightarrow> 'sort" and
    id_subst :: 'subst and
    node_shape :: "'node \<Rightarrow> 'shape" +
  fixes type_sort :: "'sort \<Rightarrow> 'sort option"
begin

definition fits :: "'sort \<Rightarrow> 'const + 't \<Rightarrow> bool" where
  "fits s \<tau> \<longleftrightarrow> (case \<tau> of Inl _ \<Rightarrow> type_sort s = None | Inr \<tau>\<^sub>1 \<Rightarrow> type_sort s = Some (term_sort \<tau>\<^sub>1))"

end

locale sorted_free_term_type_system =
  sorted_free_term_type_sorts where
    map_node = map_node and term_sort = term_sort and var_sort = var_sort and
    id_subst = id_subst and node_shape = node_shape
  for
    map_node :: "'node \<Rightarrow> 'arrow \<Rightarrow> 'node" and
    term_sort :: "'t \<Rightarrow> 'sort" and
    var_sort :: "'v \<Rightarrow> 'sort" and
    id_subst :: 'subst and
    node_shape :: "'node \<Rightarrow> 'shape" +
  fixes
    \<comment>\<open>A signature declares a shape by the variables that bind its arguments, the types of the
      arguments and the result type. Only arguments that a type refers to are bound, the others
      are @{const None}.

      Example (shape simplified):
        \<open>int  \<mapsto> { ([],                   [],             \<star>) }
        list \<mapsto> { ([None],               [\<star>],            \<star>) }
        zero \<mapsto> { ([],                   [],             int) }
        nil  \<mapsto> { ([Some \<alpha>],             [\<star>],            list \<alpha>) }
        cons \<mapsto> { ([Some \<alpha>, None, None], [\<star>, \<alpha>, list \<alpha>], list \<alpha>) }\<close>\<close>
    sig :: "'shape \<Rightarrow> ('v option list \<times> ('const + 't) list \<times> ('const + 't)) set"
  assumes
    \<comment>\<open>The argument types are just allowed to have type variables that bind preceding arguments\<close>
    sig_arg_vars:
      "\<And>sh xs As B i. (xs, As, B) \<in> sig sh \<Longrightarrow> i < length As \<Longrightarrow>
        type.vars (As ! i) \<subseteq> \<Union> (set_option ` set (take i xs))" and
    \<comment>\<open>The result type is just allowed to have type variables that bind arguments\<close>
    sig_result_vars:
      "\<And>sh xs As B. (xs, As, B) \<in> sig sh \<Longrightarrow> type.vars B \<subseteq> \<Union> (set_option ` set xs)" and
    sig_result_sort:
      "\<And>n xs As B. (xs, As, B) \<in> sig (node_shape n) \<Longrightarrow>
        (case B of Inl _ \<Rightarrow> type_sort (node_sort n) = None
          | Inr \<tau> \<Rightarrow> type_sort (node_sort n) = Some (term_sort \<tau>))" and
    (* TODO: Allow overlapping polymorphic declarations. This needs a typed unification that
       also unifies the argument types when it decomposes two nodes. *)
    \<comment>\<open>Different declarations of a shape only share an instance if they are ground and have the
      same result type. The typed unification relies on this: for \<open>f : \<Pi>\<alpha>. \<alpha> \<rightarrow> nat\<close> and
      \<open>f : \<Pi>\<alpha>. int \<rightarrow> nat\<close>, the terms \<open>f \<alpha>' x'\<close> with \<open>x' : \<alpha>'\<close> and \<open>f \<beta> y\<close> with \<open>y : int\<close>
      have the typed unifier \<open>\<alpha>', \<beta> \<mapsto> int, x' \<mapsto> y\<close>, but decomposing them gives
      \<open>\<alpha>' \<mapsto> \<beta>, x' \<mapsto> y\<close>, which is not type-preserving\<close>
    sig_overlapping_ground:
      "\<And>sh xs As B xs' As' B' \<sigma> \<sigma>' ts. (xs, As, B) \<in> sig sh \<Longrightarrow> (xs', As', B') \<in> sig sh \<Longrightarrow>
        (xs, As, B) \<noteq> (xs', As', B') \<Longrightarrow>
        list_all2 (\<lambda>x t. pred_option (\<lambda>y. y \<cdot>v \<sigma> = t) x) xs ts \<Longrightarrow>
        list_all2 (\<lambda>x t. pred_option (\<lambda>y. y \<cdot>v \<sigma>' = t) x) xs' ts \<Longrightarrow>
        map (\<lambda>A. type.subst A \<sigma>) As = map (\<lambda>A. type.subst A \<sigma>') As' \<Longrightarrow>
        list_all type.is_ground As \<and> type.is_ground B \<and> B = B'"
begin

text \<open>A node has the type @{term \<tau>} for the argument types @{term \<tau>s}, if a declaration of its
  shape, instantiated by a substitution that maps its bound variables to the arguments, gives
  them. The type is unique: all such substitutions instantiate a declaration in the same way, and
  different declarations that type the same node are ground and have the same result type.\<close>

definition declares :: "'node \<Rightarrow> ('const + 't) list \<Rightarrow> 'const + 't \<Rightarrow> bool" where
  "declares n \<tau>s \<tau> \<longleftrightarrow> (\<exists>xs As B \<sigma>. (xs, As, B) \<in> sig (node_shape n) \<and>
    list_all2 (\<lambda>x t. pred_option (\<lambda>y. y \<cdot>v \<sigma> = t) x) xs (node_args n) \<and>
    \<tau>s = map (\<lambda>A. A \<cdot>\<tau> \<sigma>) As \<and> \<tau> = B \<cdot>\<tau> \<sigma>)"

lemma instantiation_agree:
  assumes
    "list_all2 (\<lambda>x t. pred_option (\<lambda>y. f y = t) x) xs ts"
    "list_all2 (\<lambda>x t. pred_option (\<lambda>y. g y = t) x) xs ts"
  shows "\<forall>y \<in> \<Union> (set_option ` set xs). f y = g y"
proof (rule ballI)
  fix y
  assume "y \<in> \<Union> (set_option ` set xs)"

  then obtain i where "i < length xs" and "xs ! i = Some y"
    by (auto simp: in_set_conv_nth)

  then show "f y = g y"
    using list_all2_nthD[OF assms(1), of i] list_all2_nthD[OF assms(2), of i]
    by simp
qed

lemma instance_in_args:
  assumes "list_all2 (\<lambda>x t. pred_option (\<lambda>y. f y = t) x) xs ts" "Some y \<in> set xs"
  shows "f y \<in> set ts"
proof -

  obtain i where "i < length xs" and "xs ! i = Some y"
    using assms(2)
    by (auto simp: in_set_conv_nth)

  then have "f y = ts ! i" and "i < length ts"
    using list_all2_nthD[OF assms(1), of i] list_all2_lengthD[OF assms(1)]
    by simp_all

  then show ?thesis
    by simp
qed

lemma declares_unique:
  assumes "declares n \<tau>s \<tau>" "declares n \<tau>s \<tau>'"
  shows "\<tau> = \<tau>'"
proof -

  obtain xs As B \<sigma> where
    decl: "(xs, As, B) \<in> sig (node_shape n)" and
    \<sigma>: "list_all2 (\<lambda>x t. pred_option (\<lambda>y. y \<cdot>v \<sigma> = t) x) xs (node_args n)" and
    \<tau>s: "\<tau>s = map (\<lambda>A. A \<cdot>\<tau> \<sigma>) As" and
    \<tau>: "\<tau> = B \<cdot>\<tau> \<sigma>"
    using assms(1)
    unfolding declares_def
    by blast

  obtain xs' As' B' \<sigma>' where
    decl': "(xs', As', B') \<in> sig (node_shape n)" and
    \<sigma>': "list_all2 (\<lambda>x t. pred_option (\<lambda>y. y \<cdot>v \<sigma>' = t) x) xs' (node_args n)" and
    \<tau>s': "\<tau>s = map (\<lambda>A. A \<cdot>\<tau> \<sigma>') As'" and
    \<tau>': "\<tau>' = B' \<cdot>\<tau> \<sigma>'"
    using assms(2)
    unfolding declares_def
    by blast

  show ?thesis
  proof (cases "(xs', As', B') = (xs, As, B)")
    case True

    then have "list_all2 (\<lambda>x t. pred_option (\<lambda>y. y \<cdot>v \<sigma>' = t) x) xs (node_args n)"
      using \<sigma>'
      by simp

    with \<sigma> have "\<forall>y \<in> \<Union> (set_option ` set xs). y \<cdot>v \<sigma> = y \<cdot>v \<sigma>'"
      by (rule instantiation_agree)

    then show ?thesis
      unfolding \<tau> \<tau>'
      using True sig_result_vars[OF decl]
      by (auto intro: type.subst_eq)
  next
    case False

    have "map (\<lambda>A. A \<cdot>\<tau> \<sigma>) As = map (\<lambda>A. A \<cdot>\<tau> \<sigma>') As'"
      using \<tau>s \<tau>s'
      by simp

    then have "list_all type.is_ground As \<and> type.is_ground B \<and> B = B'"
      by (rule sig_overlapping_ground[OF decl decl' not_sym[OF False] \<sigma> \<sigma>'])

    then show ?thesis
      unfolding \<tau> \<tau>'
      by auto
  qed
qed

lemma declares_subst:
  assumes "declares n \<tau>s \<tau>"
  shows "declares (n \<cdot>n \<sigma>) (map (\<lambda>\<tau>. \<tau> \<cdot>\<tau> \<sigma>) \<tau>s) (\<tau> \<cdot>\<tau> \<sigma>)"
proof (cases vars_exist)
  case True

  obtain xs As B \<sigma>\<^sub>1 where
    decl: "(xs, As, B) \<in> sig (node_shape n)" and
    \<sigma>\<^sub>1: "list_all2 (\<lambda>x t. pred_option (\<lambda>y. y \<cdot>v \<sigma>\<^sub>1 = t) x) xs (node_args n)" and
    \<tau>s: "\<tau>s = map (\<lambda>A. A \<cdot>\<tau> \<sigma>\<^sub>1) As" and
    \<tau>: "\<tau> = B \<cdot>\<tau> \<sigma>\<^sub>1"
    using assms
    unfolding declares_def
    by blast

  have "list_all2 (\<lambda>x t. pred_option (\<lambda>y. y \<cdot>v \<sigma>\<^sub>1 \<odot> \<sigma> = t) x) xs (node_args (n \<cdot>n \<sigma>))"
    using \<sigma>\<^sub>1
    unfolding node_args_subst list.rel_map apply_subst.comp_subst_iff[OF True]
    by (rule list.rel_mono_strong) (auto simp: option.pred_set)

  then have "declares (n \<cdot>n \<sigma>) (map (\<lambda>A. A \<cdot>\<tau> \<sigma>\<^sub>1 \<odot> \<sigma>) As) (B \<cdot>\<tau> \<sigma>\<^sub>1 \<odot> \<sigma>)"
    unfolding declares_def node_shape_subst
    using decl
    by blast

  then show ?thesis
    unfolding \<tau>s \<tau>
    by (simp add: comp_def)
next
  case False

  then have ground: "is_ground t" for t
    unfolding exists_nonground_iff_vars_exist[symmetric]
    by blast

  then have "node_args (n \<cdot>n \<sigma>) = node_args n"
    by simp

  moreover have "\<tau> \<cdot>\<tau> \<sigma> = \<tau>" for \<tau>
  proof (cases \<tau>)
    case (Inr \<tau>\<^sub>1)

    then show ?thesis
      using ground[of \<tau>\<^sub>1]
      by simp
  qed simp

  ultimately show ?thesis
    using assms
    by (simp add: declares_def)
qed

lemma declares_vars:
  assumes "declares n \<tau>s \<tau>"
  shows "type.vars \<tau> \<subseteq> all_vars (Node n)"
proof -

  obtain xs As B \<sigma> where
    decl: "(xs, As, B) \<in> sig (node_shape n)" and
    \<sigma>: "list_all2 (\<lambda>x t. pred_option (\<lambda>y. y \<cdot>v \<sigma> = t) x) xs (node_args n)" and
    \<tau>: "\<tau> = B \<cdot>\<tau> \<sigma>"
    using assms
    unfolding declares_def
    by blast

  have "all_vars (y \<cdot>v \<sigma>) \<subseteq> all_vars (Node n)" if "Some y \<in> set xs" for y
  proof -

    have "y \<cdot>v \<sigma> \<in> node_to_set n"
      unfolding to_set_node_args
      using \<sigma> that
      by (rule instance_in_args)

    then show ?thesis
      unfolding all_vars_Node
      by blast
  qed

  then show ?thesis
    unfolding \<tau>
    using sig_result_vars[OF decl]
    by (cases B) (auto simp: all_vars.vars_subst)
qed

inductive welltyped ::
  "('v \<rightharpoonup> 'const + 't) \<Rightarrow> 't \<Rightarrow> 'const + 't \<Rightarrow> bool" (\<open>_ \<turnstile> _ : _\<close> [50, 0, 50] 50) for \<V> where
  return: "\<V> \<turnstile> return x : \<tau>"
  if vars_exist and
    "\<V> x = Some \<tau>"
    "fits (var_sort x) \<tau>"
    "\<forall>\<tau>\<^sub>1. \<tau> = Inr \<tau>\<^sub>1 \<longrightarrow>
      (\<exists>\<kappa>. \<V> \<turnstile> \<tau>\<^sub>1 : \<kappa> \<and> (isl \<kappa> \<or> (\<exists>\<tau>' t. is_ground t \<and> \<V> \<turnstile> t : Inr \<tau>' \<and> \<V> \<turnstile> \<tau>' : \<kappa>)))"

| Node: "\<V> \<turnstile> Node n : \<tau>"
    if "list_all2 (welltyped \<V>) (node_args n) \<tau>s" and "declares n \<tau>s \<tau>"

text \<open>The typing of a ground expression does not depend on the environment, and its type is
  ground.\<close>

lemma welltyped_if_is_ground:
  assumes "\<V> \<turnstile> t : \<tau>" "is_ground t"
  shows "\<V>' \<turnstile> t : \<tau>"
  using assms
proof (induction rule: welltyped.induct)
  case (Node n \<tau>s \<tau>)

  have "list_all2 (welltyped \<V>') (node_args n) \<tau>s"
  proof (rule list.rel_mono_strong[OF Node(1)])
    fix t \<tau>'
    assume
      t: "t \<in> set (node_args n)" and
      "\<tau>' \<in> set \<tau>s" and
      IH: "\<V> \<turnstile> t : \<tau>' \<and> (is_ground t \<longrightarrow> \<V>' \<turnstile> t : \<tau>')"

    have "t \<in> node_to_set n"
      unfolding to_set_node_args
      using t .

    then show "\<V>' \<turnstile> t : \<tau>'"
      using IH Node.prems
      by (simp add: is_ground_Node)
  qed

  then show ?case
    using Node(2)
    by (rule welltyped.Node)
qed (simp add: is_ground_return)

lemma type_is_ground_if_is_ground:
  assumes "\<V> \<turnstile> t : \<tau>" "is_ground t"
  shows "type.is_ground \<tau>"
  using assms(1)
proof (cases rule: welltyped.cases)
  case (return x)

  then show ?thesis
    using assms(2)
    by (simp add: is_ground_return)
next
  case (Node n \<tau>s)

  then have "type.vars \<tau> = {}"
    using declares_vars assms(2)
    by blast

  then show ?thesis
    by (cases \<tau>) simp_all
qed

text \<open>A kind is a constant, or the type of the type of a ground expression.\<close>

definition is_kind :: "'const + 't \<Rightarrow> bool" where
  "is_kind \<kappa> \<longleftrightarrow> isl \<kappa> \<or> (\<exists>\<tau> t. is_ground t \<and> Map.empty \<turnstile> t : Inr \<tau> \<and> Map.empty \<turnstile> \<tau> : \<kappa>)"

lemma is_kind_iff: "is_kind \<kappa> \<longleftrightarrow> isl \<kappa> \<or> (\<exists>\<tau> t. is_ground t \<and> \<V> \<turnstile> t : Inr \<tau> \<and> \<V> \<turnstile> \<tau> : \<kappa>)"
proof -

  have "\<V>' \<turnstile> t : Inr \<tau> \<and> \<V>' \<turnstile> \<tau> : \<kappa>"
    if "is_ground t" and "\<V>'' \<turnstile> t : Inr \<tau>" and "\<V>'' \<turnstile> \<tau> : \<kappa>" for \<V>' \<V>'' t \<tau>
  proof -

    have "is_ground \<tau>"
      using type_is_ground_if_is_ground[OF that(2, 1)]
      by simp

    then show ?thesis
      using that welltyped_if_is_ground
      by blast
  qed

  then show ?thesis
    unfolding is_kind_def
    by blast
qed

lemma is_kind_Inl [simp]: "is_kind (Inl c)"
  by (simp add: is_kind_def)

lemma type_is_ground_if_is_kind:
  assumes "is_kind \<kappa>"
  shows "type.is_ground \<kappa>"
proof (cases \<kappa>)
  case (Inr \<kappa>\<^sub>1)

  then obtain \<tau> t where t: "is_ground t" "Map.empty \<turnstile> t : Inr \<tau>" and \<tau>: "Map.empty \<turnstile> \<tau> : \<kappa>"
    using assms
    unfolding is_kind_def
    by auto

  have "is_ground \<tau>"
    using type_is_ground_if_is_ground[OF t(2, 1)]
    by simp

  with \<tau> show ?thesis
    by (rule type_is_ground_if_is_ground)
qed simp

lemma type_subst_if_is_kind:
  assumes "is_kind \<kappa>"
  shows "\<kappa> \<cdot>\<tau> \<sigma> = \<kappa>"
  using type_is_ground_if_is_kind[OF assms]
  by (rule type.subst_ident_if_ground)

lemma welltyped_return_iff:
  assumes vars_exist
  shows
    "\<V> \<turnstile> return x : \<tau> \<longleftrightarrow>
      \<V> x = Some \<tau> \<and> fits (var_sort x) \<tau> \<and> (\<forall>\<tau>\<^sub>1. \<tau> = Inr \<tau>\<^sub>1 \<longrightarrow> (\<exists>\<kappa>. \<V> \<turnstile> \<tau>\<^sub>1 : \<kappa> \<and> is_kind \<kappa>))"
proof
  assume "\<V> \<turnstile> return x : \<tau>"

  then show
    "\<V> x = Some \<tau> \<and> fits (var_sort x) \<tau> \<and> (\<forall>\<tau>\<^sub>1. \<tau> = Inr \<tau>\<^sub>1 \<longrightarrow> (\<exists>\<kappa>. \<V> \<turnstile> \<tau>\<^sub>1 : \<kappa> \<and> is_kind \<kappa>))"
    using assms
    by (cases rule: welltyped.cases) (auto simp: is_kind_iff[of _ \<V>])
next
  assume
    "\<V> x = Some \<tau> \<and> fits (var_sort x) \<tau> \<and> (\<forall>\<tau>\<^sub>1. \<tau> = Inr \<tau>\<^sub>1 \<longrightarrow> (\<exists>\<kappa>. \<V> \<turnstile> \<tau>\<^sub>1 : \<kappa> \<and> is_kind \<kappa>))"

  then show "\<V> \<turnstile> return x : \<tau>"
    using assms
    by (auto simp: is_kind_iff[of _ \<V>] intro: welltyped.return)
qed

lemma welltyped_Node_iff:
  "\<V> \<turnstile> Node n : \<tau> \<longleftrightarrow> (\<exists>\<tau>s. list_all2 (welltyped \<V>) (node_args n) \<tau>s \<and> declares n \<tau>s \<tau>)"
proof
  assume "\<V> \<turnstile> Node n : \<tau>"

  then show "\<exists>\<tau>s. list_all2 (welltyped \<V>) (node_args n) \<tau>s \<and> declares n \<tau>s \<tau>"
  proof (cases rule: welltyped.cases)
    case (return x)

    then show ?thesis
      by (metis return_neq_Node)
  next
    case (Node m \<tau>s)

    then show ?thesis
      by auto
  qed
next
  assume "\<exists>\<tau>s. list_all2 (welltyped \<V>) (node_args n) \<tau>s \<and> declares n \<tau>s \<tau>"

  then show "\<V> \<turnstile> Node n : \<tau>"
    by (auto intro: welltyped.Node)
qed

sublocale_ext sorted_base_typed_substitution where welltyped = welltyped
  via sorted_substitution_action, type: substitution_action
proof unfold_locales
  fix \<V>

  show "right_unique (welltyped \<V>)"
  proof (rule right_uniqueI)
    fix t \<tau> \<tau>'
    assume "\<V> \<turnstile> t : \<tau>" "\<V> \<turnstile> t : \<tau>'"

    then show "\<tau> = \<tau>'"
    proof (induction arbitrary: \<tau>' rule: welltyped.induct)
      case (return x \<tau>)

      then show ?case
        by (simp add: welltyped_return_iff)
    next
      case (Node n \<tau>s \<tau>)

      obtain \<tau>s' where
        \<tau>s': "list_all2 (welltyped \<V>) (node_args n) \<tau>s'" and
        \<tau>': "declares n \<tau>s' \<tau>'"
        using Node.prems
        unfolding welltyped_Node_iff
        by blast

      have "\<tau>s = \<tau>s'"
      proof (rule nth_equalityI)

        show "length \<tau>s = length \<tau>s'"
          using list_all2_lengthD[OF Node(1)] list_all2_lengthD[OF \<tau>s']
          by simp
      next
        fix i
        assume "i < length \<tau>s"

        then show "\<tau>s ! i = \<tau>s' ! i"
          using Node(1) \<tau>s'
          unfolding list_all2_conv_all_nth
          by auto
      qed

      then show ?case
        using Node(2) \<tau>'
        by (blast intro: declares_unique)
    qed
  qed
qed

named_notation type_subst_env: type_subst_env
named_notation type_preserving_on_dependencies: type_preserving_on_dependencies


subsection \<open>Properties of typed substitutions\<close>

sublocale_ext welltyped_id_subst
  via base_typed_variable_substitution
proof unfold_locales
  fix \<V> x \<tau>
  assume exists_nonground and "\<V> \<turnstile> x \<cdot>v id_subst : \<tau>"

  then show "\<V> x = Some \<tau>"
    using apply_subst_id_subst exists_nonground_iff_vars_exist welltyped_return_iff
    by simp
qed

sublocale_ext type_vars_subset
  via base_typed_substitution_action
proof unfold_locales
  fix \<V> t \<tau>
  assume "\<V> \<turnstile> t : \<tau>"

  then show "type.vars \<tau> \<subseteq> all_vars t \<union> \<Union> (type.vars ` ran (\<V> |` all_vars t))"
  proof (induction rule: welltyped.induct)
    case (return x \<tau>)

    have "(\<V> |` all_vars (return x)) x = Some \<tau>"
      using return.hyps(1, 2)
      by (simp add: all_vars_return)

    then have "\<tau> \<in> ran (\<V> |` all_vars (return x))"
      by (rule ranI)

    then show ?case
      by blast
  next
    case (Node n \<tau>s \<tau>)

    have length: "length (node_args n) = length \<tau>s"
      using Node(1)
      by (rule list_all2_lengthD)

    have "type.vars \<tau>' \<subseteq> all_vars (Node n) \<union> \<Union> (type.vars ` ran (\<V> |` all_vars (Node n)))"
      if \<tau>'_in: "\<tau>' \<in> set \<tau>s" for \<tau>'
    proof -

      obtain i where i: "i < length \<tau>s" and \<tau>': "\<tau>' = \<tau>s ! i"
        using \<tau>'_in
        by (auto simp: in_set_conv_nth)

      have IH:
        "type.vars \<tau>' \<subseteq>
          all_vars (node_args n ! i) \<union> \<Union> (type.vars ` ran (\<V> |` all_vars (node_args n ! i)))"
        using Node(1) i \<tau>'
        unfolding list_all2_conv_all_nth
        by auto

      have "node_args n ! i \<in> node_to_set n"
        unfolding to_set_node_args
        using i length
        by simp

      then have vars_subset: "all_vars (node_args n ! i) \<subseteq> all_vars (Node n)"
        unfolding all_vars_Node
        by blast

      then have "ran (\<V> |` all_vars (node_args n ! i)) \<subseteq> ran (\<V> |` all_vars (Node n))"
        by (auto simp: ran_def restrict_map_def split: if_splits)

      then show ?thesis
        using IH vars_subset
        by blast
    qed

    then show ?case
      using declares_vars[OF Node(2)]
      by blast
  qed
qed

lemma fits_type_subst [simp]: "fits s (\<tau> \<cdot>\<tau> \<sigma>) \<longleftrightarrow> fits s \<tau>"
  by (cases \<tau>) (simp_all add: fits_def)

lemma welltyped_fits:
  assumes "\<V> \<turnstile> t : \<tau>"
  shows "fits (term_sort t) \<tau>"
  using assms
proof (cases rule: welltyped.cases)
  case (return x)

  then show ?thesis
    by simp
next
  case (Node n \<tau>s)

  then obtain xs As B \<sigma> where "(xs, As, B) \<in> sig (node_shape n)" and "\<tau> = B \<cdot>\<tau> \<sigma>"
    unfolding declares_def
    by blast

  then show ?thesis
    using sig_result_sort[of xs As B n, folded fits_def] Node(1)
    by simp
qed

lemma isl_if_is_kind:
  assumes
    two_level_sorts: "\<forall>s s'. type_sort s = Some s' \<longrightarrow> type_sort s' = None" and
    kind: "is_kind \<kappa>"
  shows "isl \<kappa>"
proof (rule ccontr)
  assume "\<not> isl \<kappa>"

  then obtain \<tau> t where "Map.empty \<turnstile> t : Inr \<tau>" and "Map.empty \<turnstile> \<tau> : \<kappa>"
    using kind
    unfolding is_kind_def
    by blast

  then have "fits (term_sort t) (Inr \<tau>)" and "fits (term_sort \<tau>) \<kappa>"
    using welltyped_fits
    by blast+

  then show False
    using two_level_sorts \<open>\<not> isl \<kappa>\<close>
    unfolding fits_def
    by (auto split: sum.splits)
qed

lemma vars_exist_if_in_type_vars:
  assumes "x \<in> type.vars \<tau>"
  shows vars_exist
proof (cases \<tau>)
  case (Inl c)

  then show ?thesis
    using assms
    by simp
next
  case (Inr \<tau>\<^sub>1)

  then show ?thesis
    using assms occurs_var_vars_exist
    by (auto simp: all_vars_def)
qed

lemma return_welltyped_if_in_vars:
  assumes "\<V> \<turnstile> t\<^sub>1 : \<tau>" "x \<in> all_vars t\<^sub>1"
  shows "\<exists>\<tau>'. \<V> \<turnstile> return x : \<tau>'"
  using assms
proof (induction t\<^sub>1 arbitrary: \<tau> rule: term_induct)
  case (return y)

  then show ?case
    by (auto simp: all_vars_return)
next
  case (Node n)

  obtain t where t: "t \<in> node_to_set n" and x: "x \<in> all_vars t"
    using Node.prems(2)
    unfolding all_vars_Node
    by blast

  obtain \<tau>s where \<tau>s: "list_all2 (welltyped \<V>) (node_args n) \<tau>s"
    using Node.prems(1)
    unfolding welltyped_Node_iff
    by blast

  obtain i where i: "i < length (node_args n)" and t_i: "node_args n ! i = t"
    using t
    unfolding to_set_node_args in_set_conv_nth
    by blast

  have "\<V> \<turnstile> t : \<tau>s ! i"
    using list_all2_nthD[OF \<tau>s i]
    unfolding t_i .

  then show ?case
    using Node.IH[OF t] x
    by blast
qed

lemma depends_on_iff: "depends_on \<V> x y \<longleftrightarrow> vars_exist \<and> (\<exists>\<tau>. \<V> \<turnstile> return x : \<tau> \<and> y \<in> type.vars \<tau>)"
proof
  assume "depends_on \<V> x y"

  then obtain \<tau> where x: "\<V> \<turnstile> x \<cdot>v id_subst : \<tau>" and y: "y \<in> type.vars \<tau>"
    unfolding depends_on_def
    by blast

  have vars_exist
    using y
    by (rule vars_exist_if_in_type_vars)

  then show "vars_exist \<and> (\<exists>\<tau>. \<V> \<turnstile> return x : \<tau> \<and> y \<in> type.vars \<tau>)"
    using x y apply_subst_id_subst
    by auto
next
  assume "vars_exist \<and> (\<exists>\<tau>. \<V> \<turnstile> return x : \<tau> \<and> y \<in> type.vars \<tau>)"

  then show "depends_on \<V> x y"
    using apply_subst_id_subst
    unfolding depends_on_def
    by auto
qed

lemma depends_on_return_iff:
  assumes "\<V> \<turnstile> return x : \<tau>"
  shows "depends_on \<V> x y \<longleftrightarrow> y \<in> type.vars \<tau>"
  using assms right_uniqueD vars_exist_if_in_type_vars
  unfolding depends_on_iff
  by blast

lemma dependency_closure_return:
  assumes "\<V> \<turnstile> return x : \<tau>"
  shows "dependency_closure \<V> {x} = insert x (dependency_closure \<V> (type.vars \<tau>))"
proof -

  have "(depends_on \<V>)\<^sup>*\<^sup>* x y \<longleftrightarrow> y = x \<or> (\<exists>z \<in> type.vars \<tau>. (depends_on \<V>)\<^sup>*\<^sup>* z y)" for y
  proof
    assume "(depends_on \<V>)\<^sup>*\<^sup>* x y"

    then show "y = x \<or> (\<exists>z \<in> type.vars \<tau>. (depends_on \<V>)\<^sup>*\<^sup>* z y)"
      using depends_on_return_iff[OF assms]
      by (blast elim: converse_rtranclpE)
  next
    assume "y = x \<or> (\<exists>z \<in> type.vars \<tau>. (depends_on \<V>)\<^sup>*\<^sup>* z y)"

    then show "(depends_on \<V>)\<^sup>*\<^sup>* x y"
      using depends_on_return_iff[OF assms]
      by (blast intro: converse_rtranclp_into_rtranclp)
  qed

  then show ?thesis
    unfolding dependency_closure_def
    by blast
qed

lemma dependency_closure_not_welltyped:
  assumes "\<not> (vars_exist \<and> (\<exists>\<tau>. \<V> \<turnstile> return x : \<tau>))"
  shows "dependency_closure \<V> {x} = {x}"
proof -

  have "(depends_on \<V>)\<^sup>*\<^sup>* x y \<longleftrightarrow> y = x" for y
    using assms
    by (auto simp: depends_on_iff elim: converse_rtranclpE)

  then show ?thesis
    unfolding dependency_closure_def
    by blast
qed

lemma type_vars_dependency_closure:
  assumes "\<V> \<turnstile> t : \<tau>"
  shows "type.vars \<tau> \<subseteq> dependency_closure \<V> (all_vars t)"
  using assms
proof (cases rule: welltyped.cases)
  case (return x)

  then have x: "\<V> \<turnstile> return x : \<tau>" and t: "t = return x" and vars_exist: vars_exist
    using assms
    by auto

  show ?thesis
    unfolding t all_vars_return[OF vars_exist] dependency_closure_return[OF x]
    using subset_dependency_closure
    by blast
next
  case (Node n \<tau>s)

  then have "type.vars \<tau> \<subseteq> all_vars t"
    using declares_vars
    by blast

  then show ?thesis
    using subset_dependency_closure
    by blast
qed

sublocale_ext base_welltyped_vars
  via base_typed_substitution
proof unfold_locales
  fix \<V> x y
  assume "depends_on \<V> x y"

  then obtain \<tau> where vars_exist: vars_exist and x: "\<V> \<turnstile> return x : \<tau>" and y: "y \<in> type.vars \<tau>"
    unfolding depends_on_iff
    by blast

  then obtain \<tau>\<^sub>1 where \<tau>: "\<tau> = Inr \<tau>\<^sub>1" and y_e: "y \<in> all_vars \<tau>\<^sub>1"
    by (cases \<tau>) auto

  obtain \<kappa> where "\<V> \<turnstile> \<tau>\<^sub>1 : \<kappa>"
    using vars_exist x
    unfolding \<tau> welltyped_return_iff[OF vars_exist]
    by blast

  then have "\<exists>\<tau>'. \<V> \<turnstile> return y : \<tau>'"
    using y_e
    by (rule return_welltyped_if_in_vars)

  then show "is_welltyped \<V> (y \<cdot>v id_subst)"
    using vars_exist apply_subst_id_subst
    by simp
next
  fix \<V> t \<tau> x
  assume "\<V> \<turnstile> t : \<tau>" and x: "x \<in> all_vars t"

  then have "\<exists>\<tau>'. \<V> \<turnstile> return x : \<tau>'"
    by (rule return_welltyped_if_in_vars)

  moreover have vars_exist
    using x occurs_var_vars_exist
    unfolding all_vars_def
    by blast

  ultimately show "is_welltyped \<V> (x \<cdot>v id_subst)"
    using apply_subst_id_subst
    by simp
qed

text \<open>The dependencies are well-founded: a variable is only welltyped if its type is welltyped,
  and derivations are finite.\<close>

lemma accp_dependencies:
  assumes "\<V> \<turnstile> t\<^sub>1 : \<tau>" "x \<in> all_vars t\<^sub>1"
  shows "Wellfounded.accp (depends_on \<V>)\<inverse>\<inverse> x"
  using assms
proof (induction arbitrary: x rule: welltyped.induct)
  case (return z \<tau> x)

  have z: "\<V> \<turnstile> return z : \<tau>"
    using return.hyps return.IH
    by (blast intro: welltyped.return)

  have "Wellfounded.accp (depends_on \<V>)\<inverse>\<inverse> z"
  proof (rule accpI)
    fix y
    assume "(depends_on \<V>)\<inverse>\<inverse> y z"

    then have "y \<in> type.vars \<tau>"
      using depends_on_return_iff[OF z]
      by simp

    then obtain \<tau>\<^sub>1 where "\<tau> = Inr \<tau>\<^sub>1" and "y \<in> all_vars \<tau>\<^sub>1"
      by (cases \<tau>) auto

    then show "Wellfounded.accp (depends_on \<V>)\<inverse>\<inverse> y"
      using return.IH
      by blast
  qed

  moreover have "x = z"
    using return.hyps(1) return.prems
    by (simp add: all_vars_return)

  ultimately show ?case
    by blast
next
  case (Node n \<tau>s \<tau> x)

  obtain t where t: "t \<in> node_to_set n" and x: "x \<in> all_vars t"
    using Node.prems
    unfolding all_vars_Node
    by blast

  obtain i where i: "i < length (node_args n)" and t_i: "node_args n ! i = t"
    using t
    unfolding to_set_node_args in_set_conv_nth
    by blast

  show ?case
    using Node(1) i t_i x
    unfolding list_all2_conv_all_nth
    by blast
qed

sublocale_ext acyclic_dependencies
  via base_typed_substitution
proof unfold_locales
  fix \<V> x

  have "Wellfounded.accp (depends_on \<V>)\<inverse>\<inverse> x" for x
  proof (rule accpI)
    fix y
    assume "(depends_on \<V>)\<inverse>\<inverse> y x"

    then obtain \<tau> where vars_exist: vars_exist and x: "\<V> \<turnstile> return x : \<tau>" and y: "y \<in> type.vars \<tau>"
      unfolding depends_on_iff
      by blast

    then obtain \<tau>\<^sub>1 where \<tau>: "\<tau> = Inr \<tau>\<^sub>1" and y_e: "y \<in> all_vars \<tau>\<^sub>1"
      by (cases \<tau>) auto

    obtain \<kappa> where "\<V> \<turnstile> \<tau>\<^sub>1 : \<kappa>"
      using vars_exist x
      unfolding \<tau> welltyped_return_iff[OF vars_exist]
      by blast

    then show "Wellfounded.accp (depends_on \<V>)\<inverse>\<inverse> y"
      using y_e
      by (rule accp_dependencies)
  qed

  then have "wfp (depends_on \<V>)\<inverse>\<inverse>"
    by (simp add: wfp_iff_accp)

  then have "irreflp ((depends_on \<V>)\<inverse>\<inverse>)\<^sup>+\<^sup>+"
    by (rule wfp_imp_irreflp[OF wfp_tranclp])

  then show "\<not> (depends_on \<V>)\<^sup>+\<^sup>+ x x"
    unfolding tranclp_converse
    by (simp add: irreflp_def)
qed

text \<open>The dependency closure of a welltyped expression is finite, since derivations are.\<close>

lemma finite_dependency_closure_if_welltyped:
  assumes "\<V> \<turnstile> t\<^sub>1 : \<tau>"
  shows "finite (dependency_closure \<V> (all_vars t\<^sub>1))"
  using assms
proof (induction rule: welltyped.induct)
  case (return x \<tau>)

  have x: "\<V> \<turnstile> return x : \<tau>"
    using return.hyps return.IH
    by (blast intro: welltyped.return)

  have "finite (dependency_closure \<V> (type.vars \<tau>))"
  proof (cases \<tau>)
    case (Inl c)

    then show ?thesis
      by simp
  next
    case (Inr \<tau>\<^sub>1)

    then show ?thesis
      using return.IH
      by auto
  qed

  then show ?case
    using return.hyps(1) dependency_closure_return[OF x]
    by (simp add: all_vars_return)
next
  case (Node n \<tau>s \<tau>)

  have "finite (dependency_closure \<V> (all_vars t))" if t: "t \<in> node_to_set n" for t
  proof -

    obtain i where i: "i < length (node_args n)" and t_i: "node_args n ! i = t"
      using t
      unfolding to_set_node_args in_set_conv_nth
      by blast

    then show ?thesis
      using Node(1)
      unfolding list_all2_conv_all_nth
      by auto
  qed

  then have "finite (\<Union>t \<in> node_to_set n. dependency_closure \<V> (all_vars t))"
    by (rule finite_UN_I[OF node.finite_to_set])

  moreover have
    "dependency_closure \<V> (all_vars (Node n)) =
      (\<Union>t \<in> node_to_set n. dependency_closure \<V> (all_vars t))"
    unfolding all_vars_Node dependency_closure_def
    by blast

  ultimately show ?case
    by simp
qed

sublocale_ext finite_dependency_closure
  via base_typed_substitution
proof unfold_locales
  fix \<V> and X :: "'v set"
  assume finite_X: "finite X"

  have "finite (dependency_closure \<V> {x})" for x
  proof (cases "vars_exist \<and> (\<exists>\<tau>. \<V> \<turnstile> return x : \<tau>)")
    case True

    then obtain \<tau> where vars_exist: vars_exist and x: "\<V> \<turnstile> return x : \<tau>"
      by blast

    show ?thesis
      using finite_dependency_closure_if_welltyped[OF x] vars_exist
      by (simp add: all_vars_return)
  next
    case False

    then show ?thesis
      by (simp add: dependency_closure_not_welltyped)
  qed

  moreover have "dependency_closure \<V> X = (\<Union>x \<in> X. dependency_closure \<V> {x})"
    unfolding dependency_closure_def
    by blast

  ultimately show "finite (dependency_closure \<V> X)"
    using finite_X
    by simp
qed


subsection \<open>Stability of typing\<close>

lemma welltyped_subst_if_type_preserving:
  assumes "\<V> \<turnstile> t\<^sub>1 : \<tau>" "type_preserving_on (all_vars t\<^sub>1) \<V> \<V>' \<sigma>"
  shows "\<V>' \<turnstile> t\<^sub>1 \<cdot>t \<sigma> : \<tau> \<cdot>\<tau> \<sigma>"
  using assms
proof (induction rule: welltyped.induct)
  case (return x \<tau>)

  have "\<V> \<turnstile> return x : \<tau>"
    using return.hyps return.IH
    by (blast intro: welltyped.return)

  then have "\<V>' \<turnstile> x \<cdot>v \<sigma> : \<tau> \<cdot>\<tau> \<sigma>"
    using return.hyps(1) return.prems apply_subst_id_subst
    by (simp add: all_vars_return)

  then show ?case
    using return.hyps(1) subst_return
    by presburger
next
  case (Node n \<tau>s \<tau>)

  have "list_all2 (\<lambda>t \<tau>. \<V>' \<turnstile> t \<cdot>t \<sigma> : \<tau> \<cdot>\<tau> \<sigma>) (node_args n) \<tau>s"
  proof (rule list.rel_mono_strong[OF Node(1)])
    fix t \<tau>'
    assume
      t: "t \<in> set (node_args n)" and
      "\<tau>' \<in> set \<tau>s" and
      IH: "\<V> \<turnstile> t : \<tau>' \<and> (type_preserving_on (all_vars t) \<V> \<V>' \<sigma> \<longrightarrow> \<V>' \<turnstile> t \<cdot>t \<sigma> : \<tau>' \<cdot>\<tau> \<sigma>)"

    have "t \<in> node_to_set n"
      unfolding to_set_node_args
      using t .

    then have "all_vars t \<subseteq> all_vars (Node n)"
      unfolding all_vars_Node
      by blast

    then show "\<V>' \<turnstile> t \<cdot>t \<sigma> : \<tau>' \<cdot>\<tau> \<sigma>"
      using IH Node.prems
      by blast
  qed

  then have "list_all2 (welltyped \<V>') (node_args (n \<cdot>n \<sigma>)) (map (\<lambda>\<tau>. \<tau> \<cdot>\<tau> \<sigma>) \<tau>s)"
    by (simp add: list.rel_map)

  moreover have "declares (n \<cdot>n \<sigma>) (map (\<lambda>\<tau>. \<tau> \<cdot>\<tau> \<sigma>) \<tau>s) (\<tau> \<cdot>\<tau> \<sigma>)"
    using Node(2)
    by (rule declares_subst)

  ultimately show ?case
    unfolding subst_Node
    by (rule welltyped.Node)
qed

sublocale_ext generic_base_typed_subst_stability
  via generic_base_typed_abstract_substitution
proof unfold_locales
  fix \<V> \<V>' t \<sigma> \<tau>
  assume \<sigma>: "\<V> \<turnstile> \<sigma> : \<V>' on t" and t: "\<V> \<turnstile> t : \<tau>"

  have "type_preserving_on (all_vars t) \<V> \<V>' \<sigma>"
    using \<sigma> subset_dependency_closure
    by blast

  with t show "\<V>' \<turnstile> t \<cdot>t \<sigma> : \<tau> \<cdot>\<tau> \<sigma>"
    by (rule welltyped_subst_if_type_preserving)
qed


subsection \<open>Weakening and strengthening\<close>

sublocale_ext base_welltyped_weakening
  via base_typed_substitution
proof unfold_locales

  show weakening: "\<V>' \<turnstile> t\<^sub>1 : \<tau>" if "\<V> \<subseteq>\<^sub>m \<V>'" and "\<V> \<turnstile> t\<^sub>1 : \<tau>" for \<V> \<V>' t\<^sub>1 \<tau>
    using that(2)
  proof (induction rule: welltyped.induct)
    case (return x \<tau>)

    have "\<V>' x = Some \<tau>"
      using that(1) return.hyps(2)
      by (auto simp: map_le_def dom_def)

    then show ?case
      using return.hyps return.IH
      by (blast intro: welltyped.return)
  next
    case (Node n \<tau>s \<tau>)

    have "list_all2 (welltyped \<V>') (node_args n) \<tau>s"
      using Node(1)
      by (rule list_all2_mono) blast

    then show ?case
      using Node(2)
      by (rule welltyped.Node)
  qed

  show "\<V> |` dependency_closure \<V> (all_vars t\<^sub>1) \<turnstile> t\<^sub>1 : \<tau>" if "\<V> \<turnstile> t\<^sub>1 : \<tau>" for \<V> t\<^sub>1 \<tau>
    using that
  proof (induction rule: welltyped.induct)
    case (return x \<tau>)

    have x: "\<V> \<turnstile> return x : \<tau>"
      using return.hyps return.IH
      by (blast intro: welltyped.return)

    have closure: "dependency_closure \<V> (all_vars (return x)) =
      insert x (dependency_closure \<V> (type.vars \<tau>))"
      using return.hyps(1) dependency_closure_return[OF x]
      by (simp add: all_vars_return)

    have "\<exists>\<kappa>. \<V> |` dependency_closure \<V> (all_vars (return x)) \<turnstile> \<tau>\<^sub>1 : \<kappa> \<and> is_kind \<kappa>"
      if \<tau>: "\<tau> = Inr \<tau>\<^sub>1" for \<tau>\<^sub>1
    proof -

      obtain \<kappa> where \<kappa>: "\<V> |` dependency_closure \<V> (all_vars \<tau>\<^sub>1) \<turnstile> \<tau>\<^sub>1 : \<kappa>" and "is_kind \<kappa>"
        using return.IH \<tau>
        unfolding is_kind_iff[of _ \<V>]
        by blast

      have
        "\<V> |` dependency_closure \<V> (all_vars \<tau>\<^sub>1) \<subseteq>\<^sub>m
          \<V> |` dependency_closure \<V> (all_vars (return x))"
        using closure \<tau>
        by (auto intro!: restrict_map_le)

      then show ?thesis
        using \<kappa> \<open>is_kind \<kappa>\<close> weakening
        by blast
    qed

    moreover have "(\<V> |` dependency_closure \<V> (all_vars (return x))) x = Some \<tau>"
      using closure return.hyps(2)
      by simp

    ultimately show ?case
      unfolding welltyped_return_iff[OF return.hyps(1)]
      using return.hyps(3)
      by blast
  next
    case (Node n \<tau>s \<tau>)

    have "list_all2 (welltyped (\<V> |` dependency_closure \<V> (all_vars (Node n)))) (node_args n) \<tau>s"
    proof (rule list.rel_mono_strong[OF Node(1)])
      fix t \<tau>'
      assume
        t: "t \<in> set (node_args n)" and
        "\<tau>' \<in> set \<tau>s" and
        IH: "\<V> \<turnstile> t : \<tau>' \<and> \<V> |` dependency_closure \<V> (all_vars t) \<turnstile> t : \<tau>'"

      have "t \<in> node_to_set n"
        unfolding to_set_node_args
        using t .

      then have "all_vars t \<subseteq> all_vars (Node n)"
        unfolding all_vars_Node
        by blast

      then have
        "\<V> |` dependency_closure \<V> (all_vars t) \<subseteq>\<^sub>m
          \<V> |` dependency_closure \<V> (all_vars (Node n))"
        by (rule restrict_map_le[OF dependency_closure_mono])

      then show "\<V> |` dependency_closure \<V> (all_vars (Node n)) \<turnstile> t : \<tau>'"
        using IH weakening
        by blast
    qed

    then show ?case
      using Node(2)
      by (rule welltyped.Node)
  qed
qed

sublocale_ext welltyped_retyping
  via base_typed_substitution
proof unfold_locales
  fix \<V> x \<tau> \<gamma>
  assume
    exists_nonground: exists_nonground and
    x: "\<V> \<turnstile> x \<cdot>v id_subst : \<tau>" and
    \<gamma>: "type_preserving_within (dependency_closure \<V> (type.vars \<tau>)) \<V> \<gamma>" and
    ground: "type.is_ground (\<tau> \<cdot>\<tau> \<gamma>)"

  have vars_exist: vars_exist
    using exists_nonground
    unfolding exists_nonground_iff_vars_exist .

  have fits: "fits (var_sort x) \<tau>" and
    \<tau>_welltyped: "\<And>\<tau>\<^sub>1. \<tau> = Inr \<tau>\<^sub>1 \<Longrightarrow> \<exists>\<kappa>. \<V> \<turnstile> \<tau>\<^sub>1 : \<kappa> \<and> is_kind \<kappa>"
    using x
    unfolding apply_subst_id_subst[OF vars_exist] welltyped_return_iff[OF vars_exist]
    by simp_all

  have "\<exists>\<kappa>. \<V>(x \<mapsto> \<tau> \<cdot>\<tau> \<gamma>) \<turnstile> \<tau>\<^sub>1' : \<kappa> \<and> is_kind \<kappa>" if \<tau>_\<gamma>: "\<tau> \<cdot>\<tau> \<gamma> = Inr \<tau>\<^sub>1'" for \<tau>\<^sub>1'
  proof -

    obtain \<tau>\<^sub>1 where \<tau>: "\<tau> = Inr \<tau>\<^sub>1" and \<tau>\<^sub>1': "\<tau>\<^sub>1' = \<tau>\<^sub>1 \<cdot>t \<gamma>"
      using \<tau>_\<gamma>
      by (cases \<tau>) simp_all

    obtain \<kappa> where \<tau>\<^sub>1: "\<V> \<turnstile> \<tau>\<^sub>1 : \<kappa>" and \<kappa>: "is_kind \<kappa>"
      using \<tau>_welltyped[OF \<tau>]
      by blast

    have "type_preserving_on (all_vars \<tau>\<^sub>1) \<V> \<V> \<gamma>"
      using \<gamma> subset_dependency_closure
      unfolding \<tau> type_vars_Inr
      by (rule type_preserving_on_subset)

    with \<tau>\<^sub>1 have "\<V> \<turnstile> \<tau>\<^sub>1' : \<kappa> \<cdot>\<tau> \<gamma>"
      unfolding \<tau>\<^sub>1'
      by (rule welltyped_subst_if_type_preserving)

    moreover have "is_ground \<tau>\<^sub>1'"
      using ground \<tau>_\<gamma>
      by simp

    ultimately show ?thesis
      using is_ground_replace_\<V>_welltyped \<kappa>
      unfolding type_subst_if_is_kind[OF \<kappa>]
      by blast
  qed

  then show "\<V>(x \<mapsto> \<tau> \<cdot>\<tau> \<gamma>) \<turnstile> x \<cdot>v id_subst : \<tau> \<cdot>\<tau> \<gamma>"
    unfolding apply_subst_id_subst[OF vars_exist] welltyped_return_iff[OF vars_exist]
    using fits
    by simp
qed


subsection \<open>Renamings\<close>

lemma welltyped_rename:
  assumes
    \<rho>: "is_renaming \<rho>" and
    t\<^sub>1: "\<V> \<turnstile> t\<^sub>1 : \<tau>" and
    agree: "\<forall>x \<in> dependency_closure \<V> (all_vars t\<^sub>1). \<V>' (rename \<rho> x) = \<V> x \<cdot>\<tau>? \<rho>"
  shows "\<V>' \<turnstile> t\<^sub>1 \<cdot>t \<rho> : \<tau> \<cdot>\<tau> \<rho>"
proof -

  have "type_preserving_on (all_vars t\<^sub>1) \<V> \<V>' \<rho>"
  proof (intro ballI allI impI)
    fix x \<tau>\<^sub>x
    assume x: "x \<in> all_vars t\<^sub>1" and x_\<tau>: "\<V> \<turnstile> x \<cdot>v id_subst : \<tau>\<^sub>x"

    have vars_exist: vars_exist
      using x occurs_var_vars_exist
      unfolding all_vars_def
      by blast

    then have exists_nonground: exists_nonground
      unfolding exists_nonground_iff_vars_exist .

    have "Wellfounded.accp (depends_on \<V>)\<inverse>\<inverse> x"
      using t\<^sub>1 x
      by (rule accp_dependencies)

    moreover have "x \<in> dependency_closure \<V> (all_vars t\<^sub>1)"
      using x subset_dependency_closure
      by blast

    moreover have "\<V> \<turnstile> return x : \<tau>\<^sub>x"
      using x_\<tau> vars_exist apply_subst_id_subst
      by simp

    ultimately show "\<V>' \<turnstile> x \<cdot>v \<rho> : \<tau>\<^sub>x \<cdot>\<tau> \<rho>"
    proof (induction arbitrary: \<tau>\<^sub>x rule: Wellfounded.accp.induct)
      case (accI y \<tau>\<^sub>y)

      have y_\<rho>: "y \<cdot>v \<rho> = return (rename \<rho> y)"
        using id_subst_rename[OF exists_nonground \<rho>, of y] vars_exist apply_subst_id_subst
        by simp

      have "\<V>' (rename \<rho> y) = Some (\<tau>\<^sub>y \<cdot>\<tau> \<rho>)" and "fits (var_sort (rename \<rho> y)) (\<tau>\<^sub>y \<cdot>\<tau> \<rho>)"
        using accI.prems agree rename_sort[OF exists_nonground \<rho>]
        unfolding welltyped_return_iff[OF vars_exist]
        by simp_all

      moreover have "\<exists>\<kappa>. \<V>' \<turnstile> \<tau>\<^sub>1' : \<kappa> \<and> is_kind \<kappa>" if \<tau>_\<rho>: "\<tau>\<^sub>y \<cdot>\<tau> \<rho> = Inr \<tau>\<^sub>1'" for \<tau>\<^sub>1'
      proof -

        obtain \<tau>\<^sub>1 where \<tau>: "\<tau>\<^sub>y = Inr \<tau>\<^sub>1" and \<tau>\<^sub>1': "\<tau>\<^sub>1' = \<tau>\<^sub>1 \<cdot>t \<rho>"
          using \<tau>_\<rho>
          by (cases \<tau>\<^sub>y) auto

        obtain \<kappa> where \<tau>\<^sub>1: "\<V> \<turnstile> \<tau>\<^sub>1 : \<kappa>" and \<kappa>: "is_kind \<kappa>"
          using accI.prems(2)
          unfolding \<tau> welltyped_return_iff[OF vars_exist]
          by blast

        have "type_preserving_on (all_vars \<tau>\<^sub>1) \<V> \<V>' \<rho>"
          using
            accI.IH depends_on_return_iff[OF accI.prems(2)]
            dependency_closure_closed[OF accI.prems(1)] \<tau> vars_exist apply_subst_id_subst
          by auto

        with \<tau>\<^sub>1 have "\<V>' \<turnstile> \<tau>\<^sub>1' : \<kappa> \<cdot>\<tau> \<rho>"
          unfolding \<tau>\<^sub>1'
          by (rule welltyped_subst_if_type_preserving)

        with \<kappa> show ?thesis
          unfolding type_subst_if_is_kind[OF \<kappa>]
          by blast
      qed

      ultimately show ?case
        unfolding y_\<rho> welltyped_return_iff[OF vars_exist]
        by blast
    qed
  qed

  with t\<^sub>1 show ?thesis
    by (rule welltyped_subst_if_type_preserving)
qed

lemma node_subst_inverse:
  assumes "\<rho> \<odot> \<rho>' = id_subst"
  shows "n \<cdot>n \<rho> \<cdot>n \<rho>' = n"
proof -

  have "Node (n \<cdot>n \<rho> \<cdot>n \<rho>') = Node n \<cdot>t \<rho> \<odot> \<rho>'"
    by simp

  also have "\<dots> = Node n"
    unfolding assms
    by simp

  finally show ?thesis
    by simp
qed

lemma welltyped_if_rename_welltyped:
  assumes
    \<rho>: "is_renaming \<rho>" and
    \<rho>': "\<rho> \<odot> \<rho>' = id_subst" and
    "\<forall>x \<in> all_vars t\<^sub>1. is_welltyped \<V> (x \<cdot>v id_subst)"
    "\<forall>x \<in> dependency_closure \<V> (all_vars t\<^sub>1). \<V>' (rename \<rho> x) = \<V> x \<cdot>\<tau>? \<rho>"
    "\<V>' \<turnstile> t\<^sub>1 \<cdot>t \<rho> : \<tau>'"
  shows "\<V> \<turnstile> t\<^sub>1 : \<tau>' \<cdot>\<tau> \<rho>'"
  using assms(3-5)
proof (induction t\<^sub>1 arbitrary: \<tau>' rule: term_induct)
  case (return x)

  obtain \<tau> where x: "\<V> \<turnstile> return x : \<tau>"
    using return.hyps return.prems(1) apply_subst_id_subst
    by (auto simp: all_vars_return)

  have "\<V>' \<turnstile> return x \<cdot>t \<rho> : \<tau> \<cdot>\<tau> \<rho>"
    using \<rho> x return.prems(2)
    by (rule welltyped_rename)

  then have "\<tau>' = \<tau> \<cdot>\<tau> \<rho>"
    using return.prems(3) right_uniqueD
    by blast

  then have "\<tau>' \<cdot>\<tau> \<rho>' = \<tau>"
    using \<rho>'
    by (simp flip: type.subst_comp_subst)

  then show ?case
    using x
    by simp
next
  case (Node n)

  obtain \<tau>s' where
    \<tau>s': "list_all2 (welltyped \<V>') (map (\<lambda>t. t \<cdot>t \<rho>) (node_args n)) \<tau>s'" and
    \<tau>': "declares (n \<cdot>n \<rho>) \<tau>s' \<tau>'"
    using Node.prems(3)
    unfolding subst_Node welltyped_Node_iff node_args_subst
    by blast

  have "list_all2 (\<lambda>t \<tau>'. \<V> \<turnstile> t : \<tau>' \<cdot>\<tau> \<rho>') (node_args n) \<tau>s'"
  proof (rule list.rel_mono_strong[OF \<tau>s'[unfolded list.rel_map]])
    fix t \<tau>''
    assume t: "t \<in> set (node_args n)" and "\<tau>'' \<in> set \<tau>s'" and t_\<rho>: "\<V>' \<turnstile> t \<cdot>t \<rho> : \<tau>''"

    have t_in: "t \<in> node_to_set n"
      unfolding to_set_node_args
      using t .

    then have "all_vars t \<subseteq> all_vars (Node n)"
      unfolding all_vars_Node
      by blast

    then have
      "\<forall>x \<in> all_vars t. is_welltyped \<V> (x \<cdot>v id_subst)"
      "\<forall>x \<in> dependency_closure \<V> (all_vars t). \<V>' (rename \<rho> x) = \<V> x \<cdot>\<tau>? \<rho>"
      using Node.prems(1, 2) dependency_closure_mono
      by blast+

    then show "\<V> \<turnstile> t : \<tau>'' \<cdot>\<tau> \<rho>'"
      using Node.IH[OF t_in] t_\<rho>
      by blast
  qed

  then have "list_all2 (welltyped \<V>) (node_args n) (map (\<lambda>\<tau>. \<tau> \<cdot>\<tau> \<rho>') \<tau>s')"
    by (simp add: list.rel_map)

  moreover have "declares n (map (\<lambda>\<tau>. \<tau> \<cdot>\<tau> \<rho>') \<tau>s') (\<tau>' \<cdot>\<tau> \<rho>')"
    using declares_subst[OF \<tau>', of \<rho>'] node_subst_inverse[OF \<rho>']
    by simp

  ultimately show ?case
    by (rule welltyped.Node)
qed

sublocale_ext base_welltyped_renaming
  via base_typed_substitution
proof unfold_locales
  fix \<V> \<V>' t \<rho>
  assume
    \<rho>: "is_renaming \<rho>" and
    scope: "welltyped_env_on (all_vars t) \<V>" and
    agree: "\<forall>x \<in> dependency_closure \<V> (all_vars t). \<V>' (rename \<rho> x) = \<V> x \<cdot>\<tau>? \<rho>"

  obtain \<rho>' where \<rho>': "\<rho> \<odot> \<rho>' = id_subst"
    using \<rho>
    unfolding is_renaming_def
    by blast

  have vars: "\<forall>x \<in> all_vars t. is_welltyped \<V> (x \<cdot>v id_subst)"
    using scope subset_dependency_closure
    by blast

  show "type_of \<V>' (t \<cdot>t \<rho>) = type_of \<V> t \<cdot>\<tau>? \<rho>"
  proof (cases "is_welltyped \<V> t")
    case True

    then obtain \<tau> where "\<V> \<turnstile> t : \<tau>"
      by blast

    then have "\<V>' \<turnstile> t \<cdot>t \<rho> : \<tau> \<cdot>\<tau> \<rho>"
      by (rule welltyped_rename[OF \<rho> _ agree])

    then show ?thesis
      using \<open>\<V> \<turnstile> t : \<tau>\<close>
      by (simp add: type_of_Some_iff[symmetric])
  next
    case False

    have "\<not> is_welltyped \<V>' (t \<cdot>t \<rho>)"
      using False welltyped_if_rename_welltyped[OF \<rho> \<rho>' vars agree]
      by blast

    then show ?thesis
      using False
      by (simp add: type_of_def)
  qed
qed

sublocale_ext typed_environment_transport
  via base_welltyped_renaming
  by unfold_locales

end


section \<open>Types that decide the sort\<close>

text \<open>A type decides the sort of the expressions that have it: no two sorts have types of the same
  sort, and at most one sort has constants as types.\<close>

locale sorted_free_term_sort_deciding_type_system =
  sorted_free_term_type_system +
  assumes type_sort_inj: "\<And>s s'. type_sort s = type_sort s' \<Longrightarrow> s = s'"
begin

text \<open>So at most one sort fits a type.\<close>

lemma fits_unique:
  assumes "fits s A" "fits s' A"
  shows "s = s'"
  using assms type_sort_inj
  unfolding fits_def
  by (cases A) simp_all

end


section \<open>Signatures realized by nodes\<close>

text \<open>The nodes realize a signature if every entry has a node for arguments whose sorts fit the
  argument types, and if a binder fits the type declared for it and has the sort of the types of
  some sort. The last law also covers a binder that no type mentions: its values are type
  expressions, not terms of a sort without types.\<close>

locale sorted_free_term_realized_type_system =
  sorted_free_term_type_system +
  assumes
    sig_node:
      "\<And>sh xs As B ts. (xs, As, B) \<in> sig sh \<Longrightarrow> list_all2 (\<lambda>t A. fits (term_sort t) A) ts As \<Longrightarrow>
        \<exists>n. node_shape n = sh \<and> node_args n = ts" and
    sig_binder_fits:
      "\<And>sh xs As B i y. (xs, As, B) \<in> sig sh \<Longrightarrow> i < length xs \<Longrightarrow> xs ! i = Some y \<Longrightarrow>
        fits (var_sort y) (As ! i)" and
    sig_binder_type_sort:
      "\<And>sh xs As B y. (xs, As, B) \<in> sig sh \<Longrightarrow> Some y \<in> set xs \<Longrightarrow>
        \<exists>s. type_sort s = Some (var_sort y)"

end
