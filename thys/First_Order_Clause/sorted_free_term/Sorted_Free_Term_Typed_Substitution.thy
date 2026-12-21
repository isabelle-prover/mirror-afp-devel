theory Sorted_Free_Term_Typed_Substitution
  imports
    Sorted_Free_Term_Type_System
    Sorted_Free_Term_Renaming_Apart
begin


section \<open>Typed substitutions of free terms\<close>

text \<open>The constructions on typed substitutions that the typing of the free term stack supports
  together with further structure of the stack: updates, renaming apart and views on one sort.
  Each locale adds one such structure to the typing.\<close>


subsection \<open>Updates\<close>

locale sorted_free_term_typed_update =
  sorted_free_term_type_system where
    map_node = map_node and term_sort = term_sort and var_sort = var_sort and
    id_subst = id_subst and node_shape = node_shape +
  sorted_free_term_update where
    map_node = map_node and term_sort = term_sort and var_sort = var_sort and id_subst = id_subst
  for
    map_node :: "'node \<Rightarrow> 'arrow \<Rightarrow> 'node" and
    term_sort :: "'t \<Rightarrow> 'sort" and
    var_sort :: "'v \<Rightarrow> 'sort" and
    id_subst :: 'subst and
    node_shape :: "'node \<Rightarrow> 'shape"
begin

sublocale type: generic_subst_update_lifting where
  sub_subst = subst and sub_vars = all_vars and sub_is_ground = is_ground and
  subst = type.subst and to_set = Basic_BNFs.setr and is_valid_update = is_sorted_update
  by unfold_locales

sublocale_ext typed_subst_update where is_valid_update = is_sorted_update
  via base_typed_substitution
  by unfold_locales

sublocale_ext typed_merged_grounding
  via finite_dependency_closure, generic_subst_update
  by unfold_locales

end


subsection \<open>Renaming apart\<close>

locale sorted_free_term_typed_renaming_apart =
  sorted_free_term_typed_update where
    map_node = map_node and term_sort = term_sort and var_sort = var_sort and
    id_subst = id_subst and node_shape = node_shape +
  sorted_free_term_renaming_apart where
    map_node = map_node and term_sort = term_sort and var_sort = var_sort and
    id_subst = id_subst and node_shape = node_shape
  for
    map_node :: "'node \<Rightarrow> 'arrow \<Rightarrow> 'node" and
    term_sort :: "'t \<Rightarrow> 'sort" and
    var_sort :: "'v \<Rightarrow> 'sort" and
    id_subst :: 'subst and
    node_shape :: "'node \<Rightarrow> 'shape"
begin

sublocale_ext sorted_typed_renaming_apart
  via sorted_base_typed_substitution
  by unfold_locales

sublocale_ext valid_renamed_updates
  via generic_subst_update
  by unfold_locales (fact is_sorted_update_rename)

end


subsection \<open>Views on one sort\<close>

text \<open>The terms of one sort are typed as the terms they view, with all their variables, also
  those of other sorts. The view of the stack has only the variables of its sort, so the typed
  view is qualified.\<close>

locale sorted_free_term_typed_view =
  sorted_free_term_type_system where
    map_node = map_node and term_sort = term_sort and var_sort = var_sort and
    id_subst = id_subst and node_shape = node_shape +
  sorted_free_term_view where
    map_node = map_node and term_sort = term_sort and var_sort = var_sort and
    id_subst = id_subst and to = to and to_var = to_var
  for
    map_node :: "'node \<Rightarrow> 'arrow \<Rightarrow> 'node" and
    term_sort :: "'ts \<Rightarrow> 'sort" and
    var_sort :: "'vs \<Rightarrow> 'sort" and
    id_subst :: 'subst and
    node_shape :: "'node \<Rightarrow> 'shape" and
    to :: "'ts \<Rightarrow> 't" and
    to_var :: "'vs \<Rightarrow> 'v"
begin

abbreviation view_welltyped where
  "view_welltyped \<V> t \<equiv> welltyped \<V> (from t)"

sublocale_ext typed: based_typed_substitution_sort_view where
  view_vars = view_all_vars and view_welltyped = view_welltyped
  via sorted_base_typed_substitution, abstract_substitution_sort_view
  by
    unfold_locales
    (simp_all add: exists_nonground_iff_vars_exist view_exists_nonground_iff_vars_exist)

end


subsection \<open>Updates of views\<close>

text \<open>If no type depends on a variable of the view, updating a substitution at a variable of the
  view sort preserves the types.\<close>

locale sorted_free_term_typed_view_update =
  sorted_free_term_typed_view where
    map_node = map_node and term_sort = term_sort and var_sort = var_sort and
    id_subst = id_subst and node_shape = node_shape and to = to and to_var = to_var +
  sorted_free_term_typed_update where
    map_node = map_node and term_sort = term_sort and var_sort = var_sort and
    id_subst = id_subst and node_shape = node_shape +
  sorted_free_term_view_update where
    map_node = map_node and term_sort = term_sort and var_sort = var_sort and
    id_subst = id_subst and to = to and to_var = to_var +
  typed.view: view_independent_types where
    subst = view_subst and vars = view_all_vars and is_ground = view_is_ground and
    welltyped = view_welltyped and base_subst = subst and base_vars = all_vars and
    base_is_ground = is_ground and base_welltyped = welltyped and
    is_viewable = view.is_view_sort and to_view = to and from_view = "from" and
    subst_to_view = subst_to_view and subst_from_view = subst_from_view and
    type_subst = type.subst and type_vars = type.vars and type_is_ground = type.is_ground and
    id_subst = id_subst
  for
    map_node :: "'node \<Rightarrow> 'arrow \<Rightarrow> 'node" and
    term_sort :: "'ts \<Rightarrow> 'sort" and
    var_sort :: "'vs \<Rightarrow> 'sort" and
    id_subst :: 'subst and
    node_shape :: "'node \<Rightarrow> 'shape" and
    to :: "'ts \<Rightarrow> 't" and
    to_var :: "'vs \<Rightarrow> 'v"
begin

sublocale_ext typed.view: view_independent_typed_subst_update where
  subst = view_subst and vars = view_all_vars and is_ground = view_is_ground and
  welltyped = view_welltyped and base_welltyped = welltyped and
  is_viewable = view.is_view_sort and to_view = to and from_view = "from" and
  subst_to_view = subst_to_view and subst_from_view = subst_from_view and
  type_subst = type.subst and type_vars = type.vars and type_is_ground = type.is_ground
  via generic_ground_subst_update
  by unfold_locales

end


subsection \<open>Homomorphisms of signatures\<close>

text \<open>A homomorphism of free terms is a homomorphism of signatures, if a shape of the source has in
  the target exactly the images of its declarations. The constant types and the sorts are the same
  on both sides. The kinds of the target that are images are kinds of the source: a kind is a
  constant or the type of the type of a ground expression, and the target can have more ground
  expressions.\<close>

locale sorted_free_term_signature_homomorphism =
  sorted_free_term_typed_update where
    map_node = map_node and term_sort = term_sort and var_sort = var_sort and
    id_subst = id_subst and node_shape = node_shape and type_sort = type_sort and sig = sig +
  target: sorted_free_term_type_system where
    node_sort = node_sort' and apply_arrow = apply_arrow' and id_arrow = id_arrow' and
    comp_arrow = comp_arrow' and out = out' and Node = Node' and apply_subst = apply_subst' and
    comp_subst = comp_subst' and node_to_set = node_to_set' and return = return' and
    subst_arrow = subst_arrow' and node_args = node_args' and type_sort = type_sort and
    sig = sig' and map_node = map_node' and term_sort = term_sort' and var_sort = var_sort and
    id_subst = id_subst' and node_shape = node_shape' +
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
    sig :: "'shape \<Rightarrow> ('v option list \<times> ('const + 't) list \<times> ('const + 't)) set" and
    sig' :: "'shape' \<Rightarrow> ('v option list \<times> ('const + 't') list \<times> ('const + 't')) set" and
    type_sort :: "'sort \<Rightarrow> 'sort option" +
  assumes
    sig_shape_embed:
      "\<And>sh. sig' (shape_embed sh) =
        (\<lambda>(xs, As, B). (xs, List.map (map_sum (\<lambda>c. c) embed) As, map_sum (\<lambda>c. c) embed B)) `
          sig sh" and
    is_kind_reflected: "\<And>\<kappa>. target.is_kind (map_sum (\<lambda>c. c) embed \<kappa>) \<Longrightarrow> is_kind \<kappa>"
begin

abbreviation env_embed :: "('v \<rightharpoonup> 'const + 't) \<Rightarrow> ('v \<rightharpoonup> 'const + 't')" where
  "env_embed \<V> \<equiv> map_option type_embed \<circ> \<V>"

lemma fits_type_embed [simp]: "target.fits s (type_embed \<tau>) \<longleftrightarrow> fits s \<tau>"
  unfolding fits_def target.fits_def
  by (cases \<tau>) (simp_all add: term_sort_embed)

lemma type_embed_subst: "target.type.subst (type_embed \<tau>) (subst_embed \<sigma>) = type_embed (\<tau> \<cdot>\<tau> \<sigma>)"
  by (cases \<tau>) (simp_all add: embed_subst)

lemma type_vars_type_embed [simp]: "target.type.vars (type_embed \<tau>) = type.vars \<tau>"
  by (cases \<tau>) (simp_all add: all_vars_embed)


subsection \<open>Typing is preserved\<close>

lemma declares_node_embed:
  assumes vars_exist "declares n \<tau>s \<tau>"
  shows "target.declares (node_embed n) (List.map type_embed \<tau>s) (type_embed \<tau>)"
proof -

  obtain xs As B \<sigma> where
    sig: "(xs, As, B) \<in> sig (node_shape n)" and
    bound: "list_all2 (\<lambda>x t. pred_option (\<lambda>y. y \<cdot>v \<sigma> = t) x) xs (node_args n)" and
    \<tau>s: "\<tau>s = List.map (\<lambda>A. A \<cdot>\<tau> \<sigma>) As" and
    \<tau>: "\<tau> = B \<cdot>\<tau> \<sigma>"
    using assms(2)
    unfolding declares_def
    by blast

  have "(xs, List.map type_embed As, type_embed B) \<in> sig' (node_shape' (node_embed n))"
    using sig
    unfolding node_shape_node_embed sig_shape_embed
    by force

  moreover have
    "list_all2 (\<lambda>x t. pred_option (\<lambda>y. apply_subst' y (subst_embed \<sigma>) = t) x) xs
      (node_args' (node_embed n))"
    unfolding node_args_node_embed list_all2_map2
  proof (rule list_all2_mono[OF bound])
    fix x t
    assume "pred_option (\<lambda>y. y \<cdot>v \<sigma> = t) x"

    then show "pred_option (\<lambda>y. apply_subst' y (subst_embed \<sigma>) = embed t) x"
      using apply_subst_embed[OF assms(1)]
      by (cases x) simp_all
  qed

  ultimately show ?thesis
    unfolding target.declares_def \<tau>s \<tau>
    by (fastforce simp: type_embed_subst comp_def)
qed

lemma welltyped_embed:
  assumes vars_exist "\<V> \<turnstile> t : \<tau>"
  shows "target.welltyped (env_embed \<V>) (embed t) (type_embed \<tau>)"
  using assms(2)
proof (induction rule: welltyped.induct)
  case (return x \<tau>)

  show ?case
    unfolding embed_return[OF assms(1)]
  proof (rule target.welltyped.return)

    show
      "\<forall>\<tau>\<^sub>1. type_embed \<tau> = Inr \<tau>\<^sub>1 \<longrightarrow>
        (\<exists>\<kappa>. target.welltyped (env_embed \<V>) \<tau>\<^sub>1 \<kappa> \<and>
          (isl \<kappa> \<or> (\<exists>\<tau>' t. target.is_ground t \<and> target.welltyped (env_embed \<V>) t (Inr \<tau>') \<and>
            target.welltyped (env_embed \<V>) \<tau>' \<kappa>)))"
    proof (intro allI impI)
      fix \<tau>\<^sub>1'
      assume "type_embed \<tau> = Inr \<tau>\<^sub>1'"

      then obtain \<tau>\<^sub>1 where \<tau>: "\<tau> = Inr \<tau>\<^sub>1" and \<tau>\<^sub>1': "\<tau>\<^sub>1' = embed \<tau>\<^sub>1"
        by (cases \<tau>) auto

      obtain \<kappa> where
        \<kappa>: "target.welltyped (env_embed \<V>) (embed \<tau>\<^sub>1) (type_embed \<kappa>)" and
        kind:
          "isl \<kappa> \<or> (\<exists>\<tau>' t. is_ground t \<and>
            target.welltyped (env_embed \<V>) (embed t) (type_embed (Inr \<tau>')) \<and>
            target.welltyped (env_embed \<V>) (embed \<tau>') (type_embed \<kappa>))"
        using return.IH \<tau>
        by blast

      have
        "isl (type_embed \<kappa>) \<or> (\<exists>\<tau>' t. target.is_ground t \<and>
          target.welltyped (env_embed \<V>) t (Inr \<tau>') \<and>
          target.welltyped (env_embed \<V>) \<tau>' (type_embed \<kappa>))"
        using kind
      proof (elim disjE exE conjE)
        assume "isl \<kappa>"

        then show ?thesis
          by (cases \<kappa>) simp_all
      next
        fix \<tau>' t
        assume
          "is_ground t"
          "target.welltyped (env_embed \<V>) (embed t) (type_embed (Inr \<tau>'))"
          "target.welltyped (env_embed \<V>) (embed \<tau>') (type_embed \<kappa>)"

        then show ?thesis
          by (force simp: is_ground_embed)
      qed

      with \<kappa> show
        "\<exists>\<kappa>. target.welltyped (env_embed \<V>) \<tau>\<^sub>1' \<kappa> \<and>
          (isl \<kappa> \<or> (\<exists>\<tau>' t. target.is_ground t \<and> target.welltyped (env_embed \<V>) t (Inr \<tau>') \<and>
            target.welltyped (env_embed \<V>) \<tau>' \<kappa>))"
        unfolding \<tau>\<^sub>1'
        by blast
    qed
  qed (use return.hyps assms(1) in \<open>simp_all add: vars_exist_iff\<close>)
next
  case (Node n \<tau>s \<tau>)

  have
    "list_all2 (target.welltyped (env_embed \<V>)) (node_args' (node_embed n))
      (List.map type_embed \<tau>s)"
    using Node.IH
    unfolding node_args_node_embed list_all2_map1 list_all2_map2
    by (blast intro: list_all2_mono)

  moreover have "target.declares (node_embed n) (List.map type_embed \<tau>s) (type_embed \<tau>)"
    using assms(1) Node.hyps
    by (rule declares_node_embed)

  ultimately show ?case
    unfolding embed_Node
    by (rule target.welltyped.Node)
qed


subsection \<open>Typing is reflected\<close>

text \<open>A declaration that types the image of a node in the target is the image of a declaration
  that types the node. The substitution that instantiates it in the target maps its bound
  variables to images, and their preimages are the values of a substitution of the source.\<close>

lemma declares_reflected:
  assumes vars_exist "target.declares (node_embed n) (List.map type_embed \<tau>s) \<tau>'"
  shows "\<exists>\<tau>. \<tau>' = type_embed \<tau> \<and> declares n \<tau>s \<tau>"
proof -

  obtain xs As' B' \<sigma>' where
    sig': "(xs, As', B') \<in> sig' (node_shape' (node_embed n))" and
    bound':
      "list_all2 (\<lambda>x t. pred_option (\<lambda>y. apply_subst' y \<sigma>' = t) x) xs
        (node_args' (node_embed n))" and
    \<tau>s': "List.map type_embed \<tau>s = List.map (\<lambda>A. target.type.subst A \<sigma>') As'" and
    \<tau>': "\<tau>' = target.type.subst B' \<sigma>'"
    using assms(2)
    unfolding target.declares_def
    by blast

  obtain As B where
    sig: "(xs, As, B) \<in> sig (node_shape n)" and
    As': "As' = List.map type_embed As" and
    B': "B' = type_embed B"
    using sig'
    unfolding node_shape_node_embed sig_shape_embed
    by auto

  have bound:
    "list_all2 (\<lambda>x t. pred_option (\<lambda>y. apply_subst' y \<sigma>' = embed t) x) xs (node_args n)"
    using bound'
    unfolding node_args_node_embed list_all2_map2 .

  have bound_image: "apply_subst' y \<sigma>' = embed t"
    if "(Some y, t) \<in> set (zip xs (node_args n))" for y t
    using that bound
    unfolding list_all2_iff
    by fastforce

  define X where "X = \<Union> (set_option ` set xs)"

  define f where "f y = (SOME t. embed t = apply_subst' y \<sigma>')" for y

  have finite_X: "finite X"
    unfolding X_def
    by simp

  have f: "f y = t" if "(Some y, t) \<in> set (zip xs (node_args n))" for y t
    using bound_image[OF that] inj_embed
    unfolding f_def
    by (simp add: inj_eq)

  have sort: "var_sort y = term_sort t" if "(Some y, t) \<in> set (zip xs (node_args n))" for y t
    using bound_image[OF that] target.apply_subst.sort_apply_subst[of y \<sigma>'] assms(1)
    by (metis term_sort_embed vars_exist_iff)

  obtain \<sigma> where \<sigma>: "\<And>y. y \<in> X \<Longrightarrow> var_sort y = term_sort (f y) \<Longrightarrow> y \<cdot>v \<sigma> = f y"
    using apply_subst.obtain_subst_updates[OF finite_X, of f id_subst] assms(1)
    by meson

  have \<sigma>_bound: "y \<cdot>v \<sigma> = t" if "(Some y, t) \<in> set (zip xs (node_args n))" for y t
  proof -

    have "y \<in> X"
      using set_zip_leftD[OF that]
      unfolding X_def
      by force

    then show ?thesis
      using \<sigma>[of y] f[OF that] sort[OF that]
      by simp
  qed

  have bound_\<sigma>: "list_all2 (\<lambda>x t. pred_option (\<lambda>y. y \<cdot>v \<sigma> = t) x) xs (node_args n)"
    using bound \<sigma>_bound
    unfolding list_all2_iff
    by (auto simp: option.pred_set)

  have agree: "apply_subst' y \<sigma>' = apply_subst' y (subst_embed \<sigma>)" if "y \<in> X" for y
  proof -

    have "Some y \<in> set xs"
      using that
      unfolding X_def
      by (auto simp: option.set_sel elim: option.set_cases)

    then obtain t where t: "(Some y, t) \<in> set (zip xs (node_args n))"
      using list_all2_lengthD[OF bound] in_set_impl_in_set_zip1
      by metis

    show ?thesis
      using bound_image[OF t] \<sigma>_bound[OF t] apply_subst_embed[OF assms(1), of y \<sigma>]
      by simp
  qed

  have type_subst: "target.type.subst (type_embed A) \<sigma>' = type_embed (A \<cdot>\<tau> \<sigma>)"
    if "type.vars A \<subseteq> X" for A
    unfolding type_embed_subst[symmetric]
    using that agree
    by (fastforce intro: target.type.subst_eq)

  have As_vars: "type.vars A \<subseteq> X" if A: "A \<in> set As" for A
  proof -

    obtain i where i: "i < length As" "A = As ! i"
      using A
      by (metis in_set_conv_nth)

    show ?thesis
      using sig_arg_vars[OF sig i(1)] set_take_subset[of i xs]
      unfolding X_def i(2)
      by blast
  qed

  have "List.map type_embed \<tau>s = List.map type_embed (List.map (\<lambda>A. A \<cdot>\<tau> \<sigma>) As)"
    unfolding \<tau>s' As'
    using As_vars type_subst
    by simp

  then have \<tau>s: "\<tau>s = List.map (\<lambda>A. A \<cdot>\<tau> \<sigma>) As"
    using inj_type_embed inj_map_eq_map
    by blast

  have \<tau>: "\<tau>' = type_embed (B \<cdot>\<tau> \<sigma>)"
    using type_subst[of B] sig_result_vars[OF sig]
    unfolding \<tau>' B' X_def
    by simp

  show ?thesis
    using sig bound_\<sigma> \<tau>s \<tau>
    unfolding declares_def
    by blast
qed

text \<open>The induction is on the derivation in the target, for all preimages of its expression: the
  type of a variable is not a subterm of the variable.\<close>

lemma welltyped_reflected:
  assumes vars_exist "target.welltyped (env_embed \<V>) t' \<tau>'" "t' = embed t"
  shows "\<exists>\<tau>. \<tau>' = type_embed \<tau> \<and> \<V> \<turnstile> t : \<tau>"
  using assms(2, 3)
proof (induction arbitrary: t rule: target.welltyped.induct)
  case (return x \<tau>')

  have t: "t = return x"
  proof (cases t rule: term_cases)
    case (return y)

    then show ?thesis
      using \<open>return' x = embed t\<close> \<open>target.vars_exist\<close>
      by (simp add: embed_return)
  next
    case (Node n)

    then show ?thesis
      using \<open>return' x = embed t\<close> \<open>target.vars_exist\<close> target.return_neq_Node[of x "node_embed n"]
      by (simp add: embed_Node)
  qed

  obtain \<tau> where \<V>: "\<V> x = Some \<tau>" and \<tau>': "\<tau>' = type_embed \<tau>"
    using \<open>env_embed \<V> x = Some \<tau>'\<close>
    by auto

  have "\<exists>\<kappa>. \<V> \<turnstile> \<tau>\<^sub>1 : \<kappa> \<and> is_kind \<kappa>" if \<tau>: "\<tau> = Inr \<tau>\<^sub>1" for \<tau>\<^sub>1
  proof -

    obtain \<kappa>' where
      \<kappa>': "\<And>t. embed \<tau>\<^sub>1 = embed t \<Longrightarrow> \<exists>\<kappa>. \<kappa>' = type_embed \<kappa> \<and> \<V> \<turnstile> t : \<kappa>" and
      kind':
        "isl \<kappa>' \<or> (\<exists>\<tau>'' t'. target.is_ground t' \<and>
          target.welltyped (env_embed \<V>) t' (Inr \<tau>'') \<and> target.welltyped (env_embed \<V>) \<tau>'' \<kappa>')"
      using return.IH
      unfolding \<tau>' \<tau>
      by auto

    obtain \<kappa> where \<kappa>: "\<kappa>' = type_embed \<kappa>" "\<V> \<turnstile> \<tau>\<^sub>1 : \<kappa>"
      using \<kappa>'[OF refl]
      by blast

    have "target.is_kind \<kappa>'"
      using kind'
      unfolding target.is_kind_iff[of \<kappa>' "env_embed \<V>"] .

    then have "is_kind \<kappa>"
      unfolding \<kappa>(1)
      by (rule is_kind_reflected)

    with \<kappa>(2) show ?thesis
      by blast
  qed

  then show ?case
    using \<V> \<open>target.fits (var_sort x) \<tau>'\<close>
    unfolding t \<tau>' welltyped_return_iff[OF assms(1)]
    by auto
next
  case (Node n' \<tau>s' \<tau>')

  obtain n where t: "t = Node n" and n': "n' = node_embed n"
  proof (cases t rule: term_cases)
    case (return y)

    then show ?thesis
      using \<open>Node' n' = embed t\<close> assms(1) target.return_neq_Node[of y n']
      by (metis embed_return vars_exist_iff)
  next
    case (Node n)

    then show ?thesis
      using \<open>Node' n' = embed t\<close> that
      by (simp add: embed_Node)
  qed

  have "list_all2 (\<lambda>t \<tau>'. \<exists>\<tau>. \<tau>' = type_embed \<tau> \<and> \<V> \<turnstile> t : \<tau>) (node_args n) \<tau>s'"
    using Node.IH
    unfolding n' node_args_node_embed list_all2_map1
    by (fast elim: list_all2_mono)

  then have "\<exists>\<tau>s. \<tau>s' = List.map type_embed \<tau>s \<and> list_all2 (welltyped \<V>) (node_args n) \<tau>s"
  proof (induction rule: list_all2_induct)
    case Nil

    then show ?case
      by simp
  next
    case (Cons t ts \<tau>' \<tau>s')

    then show ?case
      by (force simp: map_eq_Cons_conv list_all2_Cons1)
  qed

  then obtain \<tau>s where
    \<tau>s': "\<tau>s' = List.map type_embed \<tau>s" and
    \<tau>s: "list_all2 (welltyped \<V>) (node_args n) \<tau>s"
    by blast

  obtain \<tau> where \<tau>': "\<tau>' = type_embed \<tau>" and declares: "declares n \<tau>s \<tau>"
    using declares_reflected[OF assms(1)] \<open>target.declares n' \<tau>s' \<tau>'\<close>
    unfolding n' \<tau>s'
    by blast

  show ?case
    using \<tau>s declares
    unfolding t \<tau>'
    by (blast intro: welltyped.Node)
qed

text \<open>With variables, an expression has a type in the source if and only if its image has the
  image of that type in the target.\<close>

theorem welltyped_embed_iff:
  assumes vars_exist
  shows
    "target.welltyped (env_embed \<V>) (embed t) \<tau>' \<longleftrightarrow> (\<exists>\<tau>. \<tau>' = type_embed \<tau> \<and> \<V> \<turnstile> t : \<tau>)"
  using welltyped_embed[OF assms] welltyped_reflected[OF assms _ refl]
  by blast


subsection \<open>A homomorphism of typed substitutions\<close>

sublocale_ext typed: base_typed_substitution_homomorphism where type_embed = type_embed
  via base_typed_substitution, target: base_typed_substitution
proof unfold_locales

  show "target.type.vars (type_embed \<tau>) = type.vars \<tau>" for \<tau>
    by (rule type_vars_type_embed)

  show "type_embed (\<tau> \<cdot>\<tau> \<sigma>) = target.type.subst (type_embed \<tau>) (subst_embed \<sigma>)" for \<tau> \<sigma>
    by (rule type_embed_subst[symmetric])

  show "target.type.is_ground (type_embed \<tau>) \<longleftrightarrow> type.is_ground \<tau>" for \<tau>
    by (simp add: type.is_ground_iff target.type.is_ground_iff)

  show "inj type_embed"
    by (rule inj_type_embed)
next
  fix \<V> t \<tau>'
  assume exists_nonground

  then show
    "target.welltyped (env_embed \<V>) (embed t) \<tau>' \<longleftrightarrow> (\<exists>\<tau>. \<tau>' = type_embed \<tau> \<and> \<V> \<turnstile> t : \<tau>)"
    unfolding exists_nonground_iff_vars_exist
    by (rule welltyped_embed_iff)
qed

end


subsection \<open>Homomorphisms of signatures with a view on one sort\<close>

text \<open>A homomorphism of signatures between free terms with a view on the same sort restricts to
  the views, along a map of the views that the homomorphism of the terms extends: the image of a
  view is the view of the image of the term it views.\<close>

locale sorted_free_term_signature_view_homomorphism =
  sorted_free_term_typed_view where
    map_node = map_node and term_sort = term_sort and var_sort = var_sort and
    id_subst = id_subst and node_shape = node_shape and to = to and to_var = to_var and
    type_sort = type_sort and sig = sig and view_sort = view_sort and from_var = from_var +
  target: sorted_free_term_typed_view where
    node_sort = node_sort' and apply_arrow = apply_arrow' and id_arrow = id_arrow' and
    comp_arrow = comp_arrow' and out = out' and Node = Node' and apply_subst = apply_subst' and
    comp_subst = comp_subst' and node_to_set = node_to_set' and return = return' and
    subst_arrow = subst_arrow' and node_args = node_args' and type_sort = type_sort and
    sig = sig' and view_sort = view_sort and "from" = from' and from_var = from_var and
    view_subst = view_subst' and view_apply_subst = view_apply_subst' and sort_vars = sort_vars' and
    map_node = map_node' and term_sort = term_sort' and var_sort = var_sort and
    id_subst = id_subst' and node_shape = node_shape' and to = to' and to_var = to_var +
  sorted_free_term_signature_homomorphism where
    map_node = map_node and term_sort = term_sort and var_sort = var_sort and
    id_subst = id_subst and node_shape = node_shape and map_node' = map_node' and
    term_sort' = term_sort' and id_subst' = id_subst' and node_shape' = node_shape' and
    sig = sig and sig' = sig' and type_sort = type_sort
  for
    map_node :: "'node \<Rightarrow> 'arrow \<Rightarrow> 'node" and
    term_sort :: "'ts \<Rightarrow> 'sort" and
    var_sort :: "'vs \<Rightarrow> 'sort" and
    id_subst :: 'subst and
    node_shape :: "'node \<Rightarrow> 'shape" and
    map_node' :: "'node' \<Rightarrow> 'arrow' \<Rightarrow> 'node'" and
    term_sort' :: "'ts' \<Rightarrow> 'sort" and
    id_subst' :: "'subst'" and
    node_shape' :: "'node' \<Rightarrow> 'shape'" and
    sig :: "'shape \<Rightarrow> ('vs option list \<times> ('const + 'ts) list \<times> ('const + 'ts)) set" and
    sig' :: "'shape' \<Rightarrow> ('vs option list \<times> ('const + 'ts') list \<times> ('const + 'ts')) set" and
    type_sort :: "'sort \<Rightarrow> 'sort option" and
    view_sort :: 'sort and
    to :: "'ts \<Rightarrow> 't" and
    to_var :: "'vs \<Rightarrow> 'v" and
    from_var :: "'v \<Rightarrow> 'vs" and
    to' :: "'ts' \<Rightarrow> 't'" and
    from' view_subst' view_apply_subst' sort_vars' +
  fixes view_embed :: "'t \<Rightarrow> 't'"
  assumes from_view_embed: "\<And>t. from' (view_embed t) = embed (from t)"
begin

sublocale_ext view: based_typed_substitution_homomorphism where embed = view_embed
  via
    typed: base_typed_substitution_homomorphism \<mapsto> base: base_typed_substitution_homomorphism,
    typed.view: based_typed_substitution \<mapsto> based_typed_substitution,
    target.typed.view: based_typed_substitution \<mapsto> target: based_typed_substitution
  by unfold_locales (rule from_view_embed)

end

end
