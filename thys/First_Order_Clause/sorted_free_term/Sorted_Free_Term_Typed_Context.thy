theory Sorted_Free_Term_Typed_Context
  imports
    Sorted_Free_Term_Typed_Substitution
    Sorted_Free_Term_Context
    Abstract_Critical_Pairs.Typed_Context
begin


section \<open>Typed contexts of free terms\<close>

text \<open>Replacing the hole of a context by a term of the same type keeps the type of the context, if
  no frame of the context holds its hole in an argument that a declaration binds. A bound argument
  occurs in the types of its node, like the type argument of @{text "nil\<langle>\<alpha>\<rangle>"}.\<close>

locale sorted_free_term_typed_context =
  sorted_free_term_type_system where
    map_node = map_node and term_sort = term_sort and var_sort = var_sort and
    id_subst = id_subst and node_shape = node_shape +
  sorted_free_term_context where
    map_node = map_node and term_sort = term_sort and var_sort = var_sort and
    id_subst = id_subst and node_shape = node_shape and plug = plug
  for
    map_node :: "'node \<Rightarrow> 'arrow \<Rightarrow> 'node" and
    term_sort :: "'t \<Rightarrow> 'sort" and
    var_sort :: "'v \<Rightarrow> 'sort" and
    id_subst :: 'subst and
    node_shape :: "'node \<Rightarrow> 'shape" and
    plug :: "'frame \<Rightarrow> 't \<Rightarrow> 'node"
begin

definition is_unbound_frame :: "'frame \<Rightarrow> bool" where
  "is_unbound_frame f \<longleftrightarrow>
    (\<forall>t xs As B. term_sort t = hole_sort f \<longrightarrow> (xs, As, B) \<in> sig (node_shape (plug f t)) \<longrightarrow>
      frame_index f < length xs \<longrightarrow> xs ! frame_index f = None)"

lemma welltyped_apply_context_subterm:
  assumes "context_fits c (term_sort t)" "\<V> \<turnstile> c\<langle>t\<rangle>\<^sub>s : \<tau>"
  shows "is_welltyped \<V> t"
  using assms
proof (induction c arbitrary: \<tau> rule: context_fits_induct)
  case Nil

  then show ?case
    by auto
next
  case (Cons f c)

  have "c\<langle>t\<rangle>\<^sub>s \<in> set (node_args (plug f c\<langle>t\<rangle>\<^sub>s))"
    using plug_in_node_to_set[OF Cons.hyps(2)]
    unfolding to_set_node_args .

  then obtain \<tau>' where "\<V> \<turnstile> c\<langle>t\<rangle>\<^sub>s : \<tau>'"
    using Cons.prems
    unfolding apply_context_Cons welltyped_Node_iff list_all2_conv_all_nth in_set_conv_nth
    by auto

  then show ?case
    by (rule Cons.IH)
qed

lemma welltyped_apply_context_replace:
  assumes
    fits: "context_fits c (term_sort t)" and
    sort: "term_sort t' = term_sort t" and
    unbound: "\<forall>f \<in> set c. is_unbound_frame f" and
    t: "\<V> \<turnstile> t : \<tau>'" and
    t': "\<V> \<turnstile> t' : \<tau>'" and
    c_t: "\<V> \<turnstile> c\<langle>t\<rangle>\<^sub>s : \<tau>"
  shows "\<V> \<turnstile> c\<langle>t'\<rangle>\<^sub>s : \<tau>"
  using fits unbound c_t
proof (induction c arbitrary: \<tau> rule: context_fits_induct)
  case Nil

  then show ?case
    using t t'
    by auto
next
  case (Cons f c)

  let ?n = "plug f c\<langle>t\<rangle>\<^sub>s" and ?i = "frame_index f"

  have sort_s: "term_sort c\<langle>t\<rangle>\<^sub>s = hole_sort f" and sort_s': "term_sort c\<langle>t'\<rangle>\<^sub>s = hole_sort f"
    using Cons.hyps fits_sort[OF Cons.hyps(1) sort]
    by simp_all

  have i: "?i < length (node_args ?n)"
    using sort_s
    by (rule frame_index_plug)

  have sort_i: "term_sort c\<langle>t'\<rangle>\<^sub>s = term_sort (node_args ?n ! ?i)"
    unfolding node_args_plug[OF sort_s] sort_s sort_s' ..

  have plug: "plug f c\<langle>t'\<rangle>\<^sub>s = node_update ?n ?i c\<langle>t'\<rangle>\<^sub>s"
    using plug_node_frame[OF i sort_i]
    unfolding node_frame_plug[OF sort_s] .

  have shape: "node_shape (plug f c\<langle>t'\<rangle>\<^sub>s) = node_shape ?n"
    unfolding plug
    using i sort_i
    by (rule node_shape_update)

  have args: "node_args (plug f c\<langle>t'\<rangle>\<^sub>s) = (node_args ?n)[?i := c\<langle>t'\<rangle>\<^sub>s]"
    unfolding plug
    using i sort_i
    by (rule node_args_update)

  obtain \<tau>s xs As B \<sigma> where
    \<tau>s_args: "list_all2 (welltyped \<V>) (node_args ?n) \<tau>s" and
    decl: "(xs, As, B) \<in> sig (node_shape ?n)" and
    \<sigma>: "list_all2 (\<lambda>x t. pred_option (\<lambda>y. y \<cdot>v \<sigma> = t) x) xs (node_args ?n)" and
    \<tau>s: "\<tau>s = map (\<lambda>A. A \<cdot>\<tau> \<sigma>) As" and
    \<tau>: "\<tau> = B \<cdot>\<tau> \<sigma>"
    using Cons.prems(2)
    unfolding apply_context_Cons welltyped_Node_iff declares_def
    by blast

  have "\<V> \<turnstile> c\<langle>t'\<rangle>\<^sub>s : \<tau>s ! ?i"
  proof (rule Cons.IH)

    show "\<forall>f \<in> set c. is_unbound_frame f"
      using Cons.prems(1)
      by simp
  next

    show "\<V> \<turnstile> c\<langle>t\<rangle>\<^sub>s : \<tau>s ! ?i"
      using list_all2_nthD[OF \<tau>s_args i]
      unfolding node_args_plug[OF sort_s] .
  qed

  with \<tau>s_args i have \<tau>s_args': "list_all2 (welltyped \<V>) (node_args (plug f c\<langle>t'\<rangle>\<^sub>s)) \<tau>s"
    unfolding args list_all2_conv_all_nth
    by (auto simp: nth_list_update)

  have "?i < length xs"
    using i list_all2_lengthD[OF \<sigma>]
    by simp

  then have "xs ! ?i = None"
    using Cons.prems(1) sort_s decl
    unfolding is_unbound_frame_def
    by auto

  with \<sigma> i have "list_all2 (\<lambda>x t. pred_option (\<lambda>y. y \<cdot>v \<sigma> = t) x) xs (node_args (plug f c\<langle>t'\<rangle>\<^sub>s))"
    unfolding args list_all2_conv_all_nth
    by (auto simp: nth_list_update)

  then have "declares (plug f c\<langle>t'\<rangle>\<^sub>s) \<tau>s \<tau>"
    unfolding declares_def shape
    using decl \<tau>s \<tau>
    by blast

  with \<tau>s_args' show ?case
    unfolding apply_context_Cons
    by (rule welltyped.Node)
qed

end


subsection \<open>Contexts of views\<close>

text \<open>The terms of a view are typed with their contexts, if the frames of the contexts of the view
  hold their holes in arguments that no declaration binds.\<close>

locale sorted_free_term_typed_context_view =
  sorted_free_term_typed_context where
    map_node = map_node and var_sort = var_sort and
    id_subst = id_subst and node_shape = node_shape and plug = plug +
  sorted_free_term_typed_view where
    map_node = map_node and var_sort = var_sort and
    id_subst = id_subst and node_shape = node_shape and to = to and to_var = to_var +
  sorted_free_term_context_view where
    map_node = map_node and var_sort = var_sort and
    id_subst = id_subst and node_shape = node_shape and plug = plug and to = to and
    to_var = to_var
  for
    map_node :: "'node \<Rightarrow> 'arrow \<Rightarrow> 'node" and
    var_sort :: "'vs \<Rightarrow> 'sort" and
    id_subst :: 'subst and
    node_shape :: "'node \<Rightarrow> 'shape" and
    plug :: "'frame \<Rightarrow> 'ts \<Rightarrow> 'node" and
    to :: "'ts \<Rightarrow> 't" and
    to_var :: "'vs \<Rightarrow> 'v" +
  assumes view_context_unbound: "\<And>c f. f \<in> set (context_from c) \<Longrightarrow> is_unbound_frame f"
begin

sublocale view: typed_context where
  welltyped = "view_welltyped \<V>" and apply_context = view_apply_context
  for \<V>
proof unfold_locales
  fix t t' c \<tau> \<tau>'
  assume t: "\<V> \<turnstile> from t : \<tau>'" and t': "\<V> \<turnstile> from t' : \<tau>'" and "\<V> \<turnstile> from c\<langle>t\<rangle> : \<tau>"

  then show "\<V> \<turnstile> from c\<langle>t'\<rangle> : \<tau>"
    using welltyped_apply_context_replace[OF _ _ _ t t'] view_context_unbound
    unfolding from_view_apply_context
    by simp
next
  fix c t \<tau>
  assume "\<V> \<turnstile> from c\<langle>t\<rangle> : \<tau>"

  then show "is_welltyped \<V> (from t)"
    unfolding from_view_apply_context
    by (rule welltyped_apply_context_subterm[rotated]) simp
qed

end


subsection \<open>Ground contexts of views\<close>

text \<open>A ground term has the types of the term it stands for, in the empty environment: the types of
  a ground term do not depend on the environment.\<close>

locale sorted_free_term_typed_context_view_grounding =
  sorted_free_term_typed_context_view +
  sorted_free_term_context_view_grounding
begin

abbreviation ground_welltyped where
  "ground_welltyped t\<^sub>G \<tau> \<equiv> welltyped Map.empty (from (view_from_ground t\<^sub>G)) \<tau>"

lemma welltyped_iff_ground_welltyped:
  assumes "view_is_ground t"
  shows "\<V> \<turnstile> from t : \<tau> \<longleftrightarrow> ground_welltyped (view_to_ground t) \<tau>"
  using assms is_ground_replace_\<V>_welltyped[of _ \<V> _ Map.empty]
  by simp

sublocale ground.view: typed_context where
  welltyped = ground_welltyped and apply_context = apply_ground_context
proof unfold_locales

  show "right_unique ground_welltyped"
    by (auto simp: right_unique_def)
next
  fix t\<^sub>G t\<^sub>G' c\<^sub>G \<tau> \<tau>'
  assume
    "ground_welltyped t\<^sub>G \<tau>'"
    "ground_welltyped t\<^sub>G' \<tau>'"
    "ground_welltyped c\<^sub>G\<langle>t\<^sub>G\<rangle>\<^sub>G \<tau>"

  then show "ground_welltyped c\<^sub>G\<langle>t\<^sub>G'\<rangle>\<^sub>G \<tau>"
    unfolding view.apply_context.from_ground_operation
    by (rule view.welltyped_context_compatible)
next
  fix c\<^sub>G t\<^sub>G \<tau>
  assume "ground_welltyped c\<^sub>G\<langle>t\<^sub>G\<rangle>\<^sub>G \<tau>"

  then show "is_welltyped Map.empty (from (view_from_ground t\<^sub>G))"
    unfolding view.apply_context.from_ground_operation
    by (rule view.welltyped_subterm)
qed

end


subsection \<open>Stratified typing\<close>

text \<open>The typing goes down the sort order, if the types of the expressions of a sort have a smaller
  sort. Then a variable only depends on variables of smaller sorts.\<close>

locale stratified_free_term_typed_context =
  sorted_free_term_typed_context where
    map_node = map_node and var_sort = var_sort and
    id_subst = id_subst and node_shape = node_shape and plug = plug +
  stratified_free_term_context where
    map_node = map_node and var_sort = var_sort and
    id_subst = id_subst and node_shape = node_shape and plug = plug
  for
    map_node :: "'node \<Rightarrow> 'arrow \<Rightarrow> 'node" and
    var_sort :: "'v \<Rightarrow> 'sort" and
    id_subst :: 'subst and
    node_shape :: "'node \<Rightarrow> 'shape" and
    plug :: "'frame \<Rightarrow> 't \<Rightarrow> 'node" +
  assumes type_sort_less: "\<And>s s'. type_sort s = Some s' \<Longrightarrow> sort_less s' s"
begin

lemma depends_on_sort_less:
  assumes "depends_on \<V> y x"
  shows "sort_less (var_sort x) (var_sort y)"
proof -

  obtain \<tau> where vars_exist: vars_exist and y: "\<V> \<turnstile> return y : \<tau>" and x: "x \<in> type.vars \<tau>"
    using assms
    unfolding depends_on_iff
    by blast

  then obtain \<tau>\<^sub>1 where \<tau>: "\<tau> = Inr \<tau>\<^sub>1" and x_\<tau>\<^sub>1: "x \<in> all_vars \<tau>\<^sub>1"
    by (cases \<tau>) simp_all

  have "type_sort (var_sort y) = Some (term_sort \<tau>\<^sub>1)"
    using welltyped_fits[OF y]
    unfolding \<tau> fits_def sort_return[OF vars_exist]
    by simp

  then show ?thesis
    using type_sort_less var_sort_le_term_sort[OF x_\<tau>\<^sub>1]
    by (blast intro: sort.le_less_trans)
qed

end

text \<open>No type depends on a variable of a view whose sort is maximal.\<close>

locale stratified_free_term_typed_context_view =
  stratified_free_term_typed_context where
    map_node = map_node and var_sort = var_sort and
    id_subst = id_subst and node_shape = node_shape and plug = plug +
  sorted_free_term_typed_context_view where
    map_node = map_node and var_sort = var_sort and
    id_subst = id_subst and node_shape = node_shape and plug = plug and to = to and
    to_var = to_var +
  stratified_free_term_context_view where
    map_node = map_node and var_sort = var_sort and
    id_subst = id_subst and node_shape = node_shape and plug = plug and to = to and
    to_var = to_var
  for
    map_node :: "'node \<Rightarrow> 'arrow \<Rightarrow> 'node" and
    var_sort :: "'vs \<Rightarrow> 'sort" and
    id_subst :: 'subst and
    node_shape :: "'node \<Rightarrow> 'shape" and
    plug :: "'frame \<Rightarrow> 'ts \<Rightarrow> 'node" and
    to :: "'ts \<Rightarrow> 't" and
    to_var :: "'vs \<Rightarrow> 'v"
begin

sublocale_ext typed.view: view_independent_types where
  subst = view_subst and vars = view_all_vars and is_ground = view_is_ground and
  welltyped = view_welltyped and is_viewable = view.is_view_sort and to_view = to and
  from_view = "from" and subst_to_view = subst_to_view and subst_from_view = subst_from_view
  via typed_substitution
proof unfold_locales
  fix \<V> x y
  assume "view.is_view_sort (x \<cdot>vs id_subst)"

  then show "\<not> depends_on \<V> y x"
    using depends_on_sort_less view_sort_maximal sort_apply_subst
    unfolding depends_on_iff exists_nonground_iff_vars_exist
    by metis
qed

end

end
