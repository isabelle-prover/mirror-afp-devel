theory Sorted_Free_Term_TF1_Type_System
  imports
    Sorted_Free_Term_Pi_Type_System
begin


section \<open>TF1\<close>

text \<open>A TF1 declaration lists the type parameters with their kinds before the types of the other
  arguments.\<close>

definition tf1_decl ::
  "('shape \<Rightarrow> (('v \<times> ('const + 't)) list \<times> 't list \<times> 't) option) \<Rightarrow>
    'shape \<Rightarrow> (('v option \<times> ('const + 't)) list \<times> 't) option" where
  "tf1_decl decl sh =
    map_option (\<lambda>(ps, As, B). (map (apfst Some) ps @ map (\<lambda>A. (None, Inr A)) As, B)) (decl sh)"

lemma mem_pi_sig_tf1_iff:
  "(xs, As', B') \<in> pi_sig \<F> (tf1_decl decl) sh \<longleftrightarrow>
    (xs, As', B') \<in> mono_entries \<F> sh \<or>
    (\<exists>ps As B. decl sh = Some (ps, As, B) \<and> xs = map (Some \<circ> fst) ps @ replicate (length As) None \<and>
      As' = map snd ps @ map Inr As \<and> B' = Inr B)"
  by (auto simp: mem_pi_sig_iff tf1_decl_def comp_def map_replicate_const)

lemma tf1_env: "map_of (map (apfst Some) ps @ map (\<lambda>A. (None, Inr A)) As) \<circ> Some = map_of ps"
proof
  fix \<alpha>

  show "(map_of (map (apfst Some) ps @ map (\<lambda>A. (None, Inr A)) As) \<circ> Some) \<alpha> = map_of ps \<alpha>"
    by (induction ps) (auto simp: map_of_eq_None_iff)
qed

text \<open>In TF1, the kinds of the type parameters are ground and the types only use the type
  parameters. A TF1 declaration is then a declaration of a \<open>\<Pi>\<close>-signature.\<close>

locale sorted_free_term_tf1_type_system =
  sorted_free_term_mono_signature where
    term_sort = term_sort and var_sort = var_sort and node_shape = node_shape and \<F> = \<F>
  for
    term_sort :: "'t \<Rightarrow> 'sort" and
    var_sort :: "'v \<Rightarrow> 'sort" and
    node_shape :: "'node \<Rightarrow> 'shape" and
    \<F> :: "'shape \<Rightarrow> 'const list \<Rightarrow> 'const option" +
  fixes decl :: "'shape \<Rightarrow> (('v \<times> ('const + 't)) list \<times> 't list \<times> 't) option"
  assumes
    tf1_decl_vars:
      "\<And>sh ps As B. decl sh = Some (ps, As, B) \<Longrightarrow>
        \<Union> (all_vars ` set As) \<union> all_vars B \<subseteq> fst ` set ps" and
    tf1_decl_kinds_ground:
      "\<And>sh ps As B \<alpha> k. decl sh = Some (ps, As, B) \<Longrightarrow> (\<alpha>, Inr k) \<in> set ps \<Longrightarrow> is_ground k" and
    tf1_decl_sort:
      "\<And>n ps As B. decl (node_shape n) = Some (ps, As, B) \<Longrightarrow>
        type_sort (node_sort n) = Some (term_sort B)" and
    tf1_mono_decl_disjoint: "\<And>sh \<kappa>s \<kappa>. \<F> sh \<kappa>s = Some \<kappa> \<Longrightarrow> decl sh = None"
begin

sublocale sorted_free_term_pi_type_system where decl = "tf1_decl decl"
proof unfold_locales
  fix sh as B i A
  assume "tf1_decl decl sh = Some (as, B)" and i: "i < length as" and A: "snd (as ! i) = Inr A"

  then obtain ps As where
    decl: "decl sh = Some (ps, As, B)" and
    as: "as = map (apfst Some) ps @ map (\<lambda>A. (None, Inr A)) As"
    by (auto simp: tf1_decl_def)

  show "all_vars A \<subseteq> \<Union> (set_option ` set (take i (map fst as)))"
  proof (cases "i < length ps")
    case True

    then have "snd (ps ! i) = Inr A"
      using A
      unfolding as
      by (simp add: nth_append)

    then have "(fst (ps ! i), Inr A) \<in> set ps"
      using nth_mem[OF True]
      by (metis prod.collapse)

    then show ?thesis
      using tf1_decl_kinds_ground[OF decl]
      by simp
  next
    case False

    then have "A = As ! (i - length ps)" and "i - length ps < length As"
      using i A
      unfolding as
      by (auto simp: nth_append)

    then have "A \<in> set As"
      by simp

    then have "all_vars A \<subseteq> fst ` set ps"
      using tf1_decl_vars[OF decl]
      by auto

    also have "\<dots> \<subseteq> \<Union> (set_option ` set (take (length ps) (map fst as)))"
      unfolding as
      by force

    also have "\<dots> \<subseteq> \<Union> (set_option ` set (take i (map fst as)))"
      using False set_take_subset_set_take[of "length ps" i "map fst as"]
      by auto

    finally show ?thesis .
  qed
next
  fix sh as B
  assume "tf1_decl decl sh = Some (as, B)"

  then obtain ps As where
    decl: "decl sh = Some (ps, As, B)" and
    as: "as = map (apfst Some) ps @ map (\<lambda>A. (None, Inr A)) As"
    by (auto simp: tf1_decl_def)

  have "all_vars B \<subseteq> fst ` set ps"
    using tf1_decl_vars[OF decl]
    by auto

  also have "\<dots> \<subseteq> \<Union> (set_option ` set (map fst as))"
    unfolding as
    by force

  finally show "all_vars B \<subseteq> \<Union> (set_option ` set (map fst as))" .
next
  fix n as B
  assume "tf1_decl decl (node_shape n) = Some (as, B)"

  then show "type_sort (node_sort n) = Some (term_sort B)"
    using tf1_decl_sort
    by (auto simp: tf1_decl_def)
next
  fix sh \<kappa>s \<kappa>
  assume "\<F> sh \<kappa>s = Some \<kappa>"

  then show "tf1_decl decl sh = None"
    using tf1_mono_decl_disjoint
    by (simp add: tf1_decl_def)
qed

lemma type_is_ground_decl_kind:
  assumes decl: "decl sh = Some (ps, As, B)" and p: "p \<in> set ps"
  shows "type.is_ground (snd p)"
  using assms
  by (cases "snd p"; cases p) (auto simp: tf1_decl_kinds_ground)

lemma decl_kinds_subst:
  assumes "decl sh = Some (ps, As, B)"
  shows "map (\<lambda>p. snd p \<cdot>\<tau> \<sigma>) ps = map snd ps"
  using type_is_ground_decl_kind[OF assms]
  by simp

lemma welltyped_Node_Inr_tf1_iff:
  assumes vars_exist
  shows
    "welltyped \<V> (Node n) (Inr b) \<longleftrightarrow>
      (\<exists>ps As B \<sigma> ts. decl (node_shape n) = Some (ps, As, B) \<and>
        list_all (\<lambda>p. \<exists>s. type_sort s = Some (var_sort (fst p))) ps \<and>
        node_args n = map (\<lambda>p. fst p \<cdot>v \<sigma>) ps @ ts \<and>
        list_all (\<lambda>p. welltyped \<V> (fst p \<cdot>v \<sigma>) (snd p)) ps \<and>
        list_all2 (\<lambda>t A. welltyped \<V> t (Inr (A \<cdot>t \<sigma>))) ts As \<and> b = B \<cdot>t \<sigma>)"
  (is "_ \<longleftrightarrow> ?tf1")
proof
  assume "welltyped \<V> (Node n) (Inr b)"

  then obtain \<tau>s' where
    args: "list_all2 (welltyped \<V>) (node_args n) \<tau>s'" and declares: "declares n \<tau>s' (Inr b)"
    unfolding welltyped_Node_iff
    by blast

  then obtain ps As B \<sigma> where
    decl: "decl (node_shape n) = Some (ps, As, B)" and
    binders: "list_all (\<lambda>p. \<exists>s. type_sort s = Some (var_sort (fst p))) ps" and
    \<sigma>: "list_all2 (\<lambda>x t. pred_option (\<lambda>y. y \<cdot>v \<sigma> = t) x)
      (map (Some \<circ> fst) ps @ replicate (length As) None) (node_args n)" and
    \<tau>s': "\<tau>s' = map (\<lambda>A. A \<cdot>\<tau> \<sigma>) (map snd ps @ map Inr As)" and
    b: "b = B \<cdot>t \<sigma>"
    unfolding declares_def
    by (auto simp: mem_shaped_sig_iff mem_pi_sig_tf1_iff list_all_iff)

  obtain us ts where
    args_eq: "node_args n = us @ ts" and ts: "length ts = length As" and
    us: "list_all2 (\<lambda>p t. fst p \<cdot>v \<sigma> = t) ps us"
    using \<sigma>
    unfolding list_all2_append1
    by (auto simp: list_all2_map1)

  have us_eq: "map (\<lambda>p. fst p \<cdot>v \<sigma>) ps = us"
    using us
    unfolding list_all2_eq list.rel_map(1) .

  have
    "list_all2 (welltyped \<V>) (map (\<lambda>p. fst p \<cdot>v \<sigma>) ps @ ts)
      (map snd ps @ map (\<lambda>A. Inr (A \<cdot>t \<sigma>)) As)"
    using args
    unfolding \<tau>s' args_eq us_eq[symmetric]
    by (simp add: comp_def decl_kinds_subst[OF decl])

  then have
    types: "list_all2 (welltyped \<V>) (map (\<lambda>p. fst p \<cdot>v \<sigma>) ps) (map snd ps)" and
    args': "list_all2 (welltyped \<V>) ts (map (\<lambda>A. Inr (A \<cdot>t \<sigma>)) As)"
    by (simp_all add: list_all2_append)

  show ?tf1
  proof (intro exI conjI)

    show "decl (node_shape n) = Some (ps, As, B)"
      by (fact decl)

    show "list_all (\<lambda>p. \<exists>s. type_sort s = Some (var_sort (fst p))) ps"
      by (fact binders)

    show "node_args n = map (\<lambda>p. fst p \<cdot>v \<sigma>) ps @ ts"
      unfolding args_eq us_eq ..

    show "list_all (\<lambda>p. welltyped \<V> (fst p \<cdot>v \<sigma>) (snd p)) ps"
      using types
      by (simp add: list_all2_map1 list_all2_map2 list_all2_conv_all_nth list_all_length)

    show "list_all2 (\<lambda>t A. welltyped \<V> t (Inr (A \<cdot>t \<sigma>))) ts As"
      using args'
      by (simp add: list_all2_map2)

    show "b = B \<cdot>t \<sigma>"
      by (fact b)
  qed
next
  assume ?tf1

  then obtain ps As B \<sigma> ts where
    decl: "decl (node_shape n) = Some (ps, As, B)" and
    binders: "list_all (\<lambda>p. \<exists>s. type_sort s = Some (var_sort (fst p))) ps" and
    args_eq: "node_args n = map (\<lambda>p. fst p \<cdot>v \<sigma>) ps @ ts" and
    types: "list_all (\<lambda>p. welltyped \<V> (fst p \<cdot>v \<sigma>) (snd p)) ps" and
    args': "list_all2 (\<lambda>t A. welltyped \<V> t (Inr (A \<cdot>t \<sigma>))) ts As" and
    b: "b = B \<cdot>t \<sigma>"
    by blast

  have args:
    "list_all2 (welltyped \<V>) (node_args n) (map snd ps @ map (\<lambda>A. Inr (A \<cdot>t \<sigma>)) As)"
    unfolding args_eq
  proof (rule list_all2_appendI)

    show "list_all2 (welltyped \<V>) (map (\<lambda>p. fst p \<cdot>v \<sigma>) ps) (map snd ps)"
      using types
      by (simp add: list_all2_map1 list_all2_map2 list_all2_conv_all_nth list_all_length)
  next

    show "list_all2 (welltyped \<V>) ts (map (\<lambda>A. Inr (A \<cdot>t \<sigma>)) As)"
      using args'
      by (simp add: list_all2_map2)
  qed

  have \<tau>s: "map snd ps @ map (\<lambda>A. Inr (A \<cdot>t \<sigma>)) As = map (\<lambda>A. A \<cdot>\<tau> \<sigma>) (map snd ps @ map Inr As)"
    by (simp add: comp_def decl_kinds_subst[OF decl])

  have \<sigma>:
    "list_all2 (\<lambda>x t. pred_option (\<lambda>y. y \<cdot>v \<sigma> = t) x)
      (map (Some \<circ> fst) ps @ replicate (length As) None) (node_args n)"
    unfolding args_eq
  proof (rule list_all2_appendI)

    show
      "list_all2 (\<lambda>x t. pred_option (\<lambda>y. y \<cdot>v \<sigma> = t) x) (map (Some \<circ> fst) ps)
        (map (\<lambda>p. fst p \<cdot>v \<sigma>) ps)"
      by (simp add: list_all2_conv_all_nth)
  next

    show "list_all2 (\<lambda>x t. pred_option (\<lambda>y. y \<cdot>v \<sigma> = t) x) (replicate (length As) None) ts"
      using list_all2_lengthD[OF args']
      by (simp add: list_all2_conv_all_nth)
  qed

  have "declares n (map snd ps @ map (\<lambda>A. Inr (A \<cdot>t \<sigma>)) As) (Inr b)"
    unfolding declares_def
  proof (intro exI conjI)

    have "list_all2 fits (shape_sorts (node_shape n)) (map snd ps @ map Inr As)"
      using args
      unfolding \<tau>s
      by (rule list_all2_fits_shape_sorts)

    moreover have
      "list_all2 (\<lambda>s x. pred_option (\<lambda>y. var_sort y = s) x) (shape_sorts (node_shape n))
        (map (Some \<circ> fst) ps @ replicate (length As) None)"
      using \<sigma>
      by (rule list_all2_binder_shape_sorts[OF assms])

    moreover have
      "\<forall>y. Some y \<in> set (map (Some \<circ> fst) ps @ replicate (length As) None) \<longrightarrow>
        (\<exists>s. type_sort s = Some (var_sort y))"
      using binders
      by (auto simp: list_all_iff)

    ultimately show
      "(map (Some \<circ> fst) ps @ replicate (length As) None, map snd ps @ map Inr As, Inr B)
        \<in> shaped_sig (pi_sig \<F> (tf1_decl decl)) (node_shape n)"
      using decl
      by (simp add: mem_shaped_sig_iff mem_pi_sig_tf1_iff)

    show
      "list_all2 (\<lambda>x t. pred_option (\<lambda>y. y \<cdot>v \<sigma> = t) x)
        (map (Some \<circ> fst) ps @ replicate (length As) None) (node_args n)"
      by (fact \<sigma>)

    show
      "map snd ps @ map (\<lambda>A. Inr (A \<cdot>t \<sigma>)) As =
        map (\<lambda>A. A \<cdot>\<tau> \<sigma>) (map snd ps @ map Inr As)"
      by (fact \<tau>s)

    show "Inr b = Inr B \<cdot>\<tau> \<sigma>"
      using b
      by simp
  qed

  with args show "welltyped \<V> (Node n) (Inr b)"
    unfolding welltyped_Node_iff
    by blast
qed

end

locale sorted_free_term_tf1_welltyped_signature =
  sorted_free_term_tf1_type_system +
  assumes tf1_decl_welltyped:
    "\<And>sh ps As B. decl sh = Some (ps, As, B) \<Longrightarrow> is_welltyped (map_of ps) B"
begin

sublocale sorted_free_term_pi_welltyped_signature where decl = "tf1_decl decl"
proof unfold_locales
  fix sh as B
  assume "tf1_decl decl sh = Some (as, B)"

  then obtain ps As where
    decl: "decl sh = Some (ps, As, B)" and
    as: "as = map (apfst Some) ps @ map (\<lambda>A. (None, Inr A)) As"
    by (auto simp: tf1_decl_def)

  show "is_welltyped (map_of as \<circ> Some) B"
    unfolding as tf1_env
    by (rule tf1_decl_welltyped[OF decl])
qed

end

end
