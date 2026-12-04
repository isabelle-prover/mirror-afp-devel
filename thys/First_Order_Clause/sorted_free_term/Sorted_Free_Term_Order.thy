theory Sorted_Free_Term_Order
  imports
    Sorted_Free_Term_Context
    Abstract_Reduction_Order.Grounded_Reduction_Order
begin


section \<open>Orders on sorted free terms and their sort views\<close>


subsection \<open>Properties on the sorted terms\<close>

text \<open>A well-founded order that is stable under substitutions.\<close>

locale sorted_free_term_order =
  sorted_free_term where
    map_node = map_node and term_sort = term_sort and var_sort = var_sort and id_subst = id_subst +
  wellfounded_strict_order where less = less +
  subst_stability where subst = "(\<cdot>t)" and R = less
  for
    map_node :: "'node \<Rightarrow> 'arrow \<Rightarrow> 'node" and
    term_sort :: "'t \<Rightarrow> 'sort" and
    var_sort :: "'v \<Rightarrow> 'sort" and
    id_subst :: 'subst and
    less :: "'t \<Rightarrow> 't \<Rightarrow> bool"

locale sorted_free_term_ground_total_order =
  sorted_free_term_order +
  restricted_total_strict_order where less = less and restriction = "{t. is_ground t}"

text \<open>A strict order that contains the child relation contains its transitive closure.\<close>

locale sorted_free_term_child_order =
  sorted_free_term where
    map_node = map_node and term_sort = term_sort and var_sort = var_sort and id_subst = id_subst +
  strict_order where less = less
  for
    map_node :: "'node \<Rightarrow> 'arrow \<Rightarrow> 'node" and
    term_sort :: "'t \<Rightarrow> 'sort" and
    var_sort :: "'v \<Rightarrow> 'sort" and
    id_subst :: 'subst and
    less :: "'t \<Rightarrow> 't \<Rightarrow> bool" +
  assumes less_child: "\<And>t n. t \<in> node_to_set n \<Longrightarrow> less t (Node n)"
begin

lemma less_if_trancl_child:
  assumes "(t, t') \<in> child\<^sup>+"
  shows "less t t'"
  using assms
proof (induction rule: trancl_induct)
  case (base t')

  then show ?case
    using less_child
    by blast
next
  case (step t' t'')

  then have "less t' t''"
    using less_child
    by blast

  then show ?case
    using step.IH transp
    unfolding transp_on_def
    by blast
qed

end

text \<open>An order that is compatible with replacing one argument of a node is compatible with all
  contexts that fit.\<close>

locale sorted_free_term_context_compatible_order =
  sorted_free_term_context where
    map_node = map_node and term_sort = term_sort and var_sort = var_sort and
    id_subst = id_subst and node_shape = node_shape and plug = plug +
  sorted_free_term_order where
    map_node = map_node and term_sort = term_sort and var_sort = var_sort and
    id_subst = id_subst
  for
    map_node :: "'node \<Rightarrow> 'arrow \<Rightarrow> 'node" and
    term_sort :: "'t \<Rightarrow> 'sort" and
    var_sort :: "'v \<Rightarrow> 'sort" and
    id_subst :: 'subst and
    node_shape :: "'node \<Rightarrow> 'shape" and
    plug :: "'frame \<Rightarrow> 't \<Rightarrow> 'node" +
  assumes
    less_node_update:
      "\<And>n i t t'. less t t' \<Longrightarrow> i < length (node_args n) \<Longrightarrow>
        term_sort t = term_sort (node_args n ! i) \<Longrightarrow> term_sort t' = term_sort t \<Longrightarrow>
        less (Node (node_update n i t)) (Node (node_update n i t'))"
begin

lemma less_apply_context:
  assumes "less t\<^sub>1 t\<^sub>2" "context_fits c (term_sort t\<^sub>1)" "term_sort t\<^sub>2 = term_sort t\<^sub>1"
  shows "less c\<langle>t\<^sub>1\<rangle>\<^sub>s c\<langle>t\<^sub>2\<rangle>\<^sub>s"
  using assms(2)
proof (induction c rule: context_fits_induct)
  case Nil

  show ?case
    using assms(1)
    by simp
next
  case (Cons f c)

  define n where "n = plug f c\<langle>t\<^sub>1\<rangle>\<^sub>s"

  have i: "frame_index f < length (node_args n)"
    unfolding n_def
    using Cons.hyps(2)
    by (rule frame_index_plug)

  have arg: "node_args n ! frame_index f = c\<langle>t\<^sub>1\<rangle>\<^sub>s"
    unfolding n_def
    using Cons.hyps(2)
    by (rule node_args_plug)

  have frame: "node_frame n (frame_index f) = f"
    unfolding n_def
    using Cons.hyps(2)
    by (rule node_frame_plug)

  have sort: "term_sort c\<langle>t\<^sub>2\<rangle>\<^sub>s = term_sort c\<langle>t\<^sub>1\<rangle>\<^sub>s"
    using Cons.hyps(1) assms(3) term_sort_apply_context[of c t\<^sub>2] term_sort_apply_context[of c t\<^sub>1]
    by simp

  have plug: "plug f t = node_update n (frame_index f) t" if "term_sort t = hole_sort f" for t
    using plug_node_frame[OF i, of t] that Cons.hyps(2)
    unfolding arg frame
    by simp

  have
    "less (Node (node_update n (frame_index f) c\<langle>t\<^sub>1\<rangle>\<^sub>s))
      (Node (node_update n (frame_index f) c\<langle>t\<^sub>2\<rangle>\<^sub>s))"
    using Cons.IH i
  proof (rule less_node_update)

    show "term_sort c\<langle>t\<^sub>1\<rangle>\<^sub>s = term_sort (node_args n ! frame_index f)"
      unfolding arg ..
  next

    show "term_sort c\<langle>t\<^sub>2\<rangle>\<^sub>s = term_sort c\<langle>t\<^sub>1\<rangle>\<^sub>s"
      by (rule sort)
  qed

  then show ?case
    using plug[OF Cons.hyps(2)] plug[of "c\<langle>t\<^sub>2\<rangle>\<^sub>s"] sort Cons.hyps(2)
    by simp
qed

end

text \<open>An order that contains the child relation has the subterm property.\<close>

locale sorted_free_term_subterm_property =
  sorted_free_term_context where
    map_node = map_node and term_sort = term_sort and var_sort = var_sort and
    id_subst = id_subst and node_shape = node_shape and plug = plug +
  sorted_free_term_child_order where
    map_node = map_node and term_sort = term_sort and var_sort = var_sort and
    id_subst = id_subst
  for
    map_node :: "'node \<Rightarrow> 'arrow \<Rightarrow> 'node" and
    term_sort :: "'t \<Rightarrow> 'sort" and
    var_sort :: "'v \<Rightarrow> 'sort" and
    id_subst :: 'subst and
    node_shape :: "'node \<Rightarrow> 'shape" and
    plug :: "'frame \<Rightarrow> 't \<Rightarrow> 'node"
begin

lemma less_apply_context_subterm:
  assumes "context_fits c (term_sort t)" "c \<noteq> []"
  shows "less t c\<langle>t\<rangle>\<^sub>s"
  using apply_context_child[OF assms]
  by (rule less_if_trancl_child)

end


subsection \<open>The order on sort views\<close>

text \<open>The order on a sort view is the pullback of the order along the embedding of the view.\<close>

locale sorted_free_term_view_order =
  sorted_free_term_view +
  sorted_free_term_order
begin

definition view_less where
  "view_less t t' \<longleftrightarrow> less (from t) (from t')"

sublocale view: wellfounded_strict_order_pullback where
  R = less and lift = "from" and less = view_less
proof unfold_locales
  fix t t'

  show "view_less t t' \<longleftrightarrow> less (from t) (from t')"
    by (rule view_less_def)
next

  show "wfp_on (range from) less"
    using wfp subset_UNIV
    by (rule wfp_on_subset)
qed

sublocale view: subst_stability where subst = view_subst and R = view_less
proof unfold_locales
  fix t t' \<sigma>
  assume "view_less t t'"

  then show "view_less (t \<cdot>t \<sigma>) (t' \<cdot>t \<sigma>)"
    unfolding view_less_def from_view_subst
    by (rule subst_stability)
qed

end

text \<open>On the ground terms of a sort view, the order is stable under grounding substitutions and
  well-founded. The order on the ground terms of the view compares the terms they embed into.\<close>

locale sorted_free_term_grounded_order =
  sorted_free_term_view_grounding +
  sorted_free_term_view_order
begin

sublocale view.ground: restricted_wellfounded_strict_order where
  less = view_less and restriction = "range view_from_ground"
proof unfold_locales

  show "wfp_on (range view_from_ground) view_less"
    using view.wfp subset_UNIV
    by (rule wfp_on_subset)
qed

abbreviation view_less\<^sub>G where
  "view_less\<^sub>G \<equiv> inv_imagep view_less view_from_ground"

sublocale view: ground_stable_order where
  subst = view_subst and is_ground = view_is_ground and
  to_ground = view_to_ground and from_ground = view_from_ground and
  subst_to_ground = view.subst_to_ground and subst_from_ground = view.subst_from_ground and
  ground_subst = const and less = view_less and less\<^sub>G = view_less\<^sub>G
proof unfold_locales
  fix t t' \<gamma>
  assume "view_is_ground (t \<cdot>t \<gamma>)" "view_is_ground (t' \<cdot>t \<gamma>)" "view_less t t'"

  then show "view_less (t \<cdot>t \<gamma>) (t' \<cdot>t \<gamma>)"
    by (intro view.subst_stability)
next
  fix t t'

  show "view_less\<^sub>G t t' \<longleftrightarrow> view_less (view_from_ground t) (view_from_ground t')"
    by (rule in_inv_imagep)
qed

sublocale view: ground_wellfounded_order where
  subst = view_subst and is_ground = view_is_ground and
  to_ground = view_to_ground and from_ground = view_from_ground and
  subst_to_ground = view.subst_to_ground and subst_from_ground = view.subst_from_ground and
  ground_subst = const and less = view_less and less\<^sub>G = view_less\<^sub>G
  by unfold_locales

end

text \<open>If the order is total on ground terms, it is total on the ground terms of every view.\<close>

locale sorted_free_term_grounded_total_order =
  sorted_free_term_grounded_order +
  sorted_free_term_ground_total_order
begin

sublocale view.ground: restricted_total_strict_order_pullback where
  R = less and lift = "from" and less = view_less and restriction = "range view_from_ground"
proof unfold_locales

  show "totalp_on (from ` range view_from_ground) less"
    using totalp
  proof (rule totalp_on_subset)

    show "from ` range view_from_ground \<subseteq> {t. is_ground t}"
      unfolding view.ground.range_from
      by auto
  qed
next

  show "inj from"
    by (metis injI view.to_from)
qed

sublocale view: ground_total_order where
  subst = view_subst and is_ground = view_is_ground and
  to_ground = view_to_ground and from_ground = view_from_ground and
  subst_to_ground = view.subst_to_ground and subst_from_ground = view.subst_from_ground and
  ground_subst = const and less = view_less and less\<^sub>G = view_less\<^sub>G
  by unfold_locales

end


subsection \<open>Compatibility with the contexts of sort views\<close>

text \<open>The contexts of a sort view fit all terms of the view sort, so the order on the view is
  compatible with the contexts of the view and has the subterm property in the sense of the order
  locales.\<close>

locale sorted_free_term_context_view_compatible_order =
  sorted_free_term_context_view +
  sorted_free_term_context_compatible_order +
  sorted_free_term_view_order
begin

sublocale view: context_compatible_order where
  less = view_less and apply_context = view_apply_context
proof unfold_locales
  fix t\<^sub>1 t\<^sub>2 c
  assume less: "view_less t\<^sub>1 t\<^sub>2"

  have "less (context_from c)\<langle>from t\<^sub>1\<rangle>\<^sub>s (context_from c)\<langle>from t\<^sub>2\<rangle>\<^sub>s"
  proof (rule less_apply_context)

    show "less (from t\<^sub>1) (from t\<^sub>2)"
      using less
      unfolding view_less_def .
  next

    show "context_fits (context_from c) (term_sort (from t\<^sub>1))"
      using view.from_is_viewable
      by (rule fits_view_context)
  next

    show "term_sort (from t\<^sub>2) = term_sort (from t\<^sub>1)"
      by simp
  qed

  then show "view_less c\<langle>t\<^sub>1\<rangle> c\<langle>t\<^sub>2\<rangle>"
    unfolding view_less_def from_view_apply_context .
qed

end

locale sorted_free_term_context_view_subterm_property =
  sorted_free_term_context_view +
  sorted_free_term_subterm_property +
  sorted_free_term_view_order
begin

sublocale view: subterm_property where
  less\<^sub>t = view_less and apply_context = view_apply_context and hole = view_hole and
  compose_context = view_compose_context
proof unfold_locales
  fix t c
  assume "c \<noteq> \<box>"

  then have "context_from c \<noteq> []"
    using from_view_hole context_view.from_eq
    by metis

  then have "less (from t) (context_from c)\<langle>from t\<rangle>\<^sub>s"
    using fits_view_context[OF view.from_is_viewable]
    by (intro less_apply_context_subterm)

  then show "view_less t c\<langle>t\<rangle>"
    unfolding view_less_def from_view_apply_context .
qed

end

locale sorted_free_term_context_view_simplification_order =
  sorted_free_term_context_view_compatible_order +
  sorted_free_term_context_view_subterm_property


subsection \<open>The order on ground terms\<close>

text \<open>Grounding commutes with putting terms into contexts, so the order on the ground terms of a
  sort view is compatible with the ground contexts of the view and has the subterm property. If the
  order is total on ground terms, it is a reduction order, and with the subterm property a
  simplification order, that is total on ground terms.\<close>

locale sorted_free_term_grounded_compatible_order =
  sorted_free_term_context_view_grounding +
  sorted_free_term_context_view_compatible_order +
  sorted_free_term_grounded_order
begin

sublocale view.restriction: context_compatible_order where
  less = view_less\<^sub>G and apply_context = apply_ground_context
proof unfold_locales
  fix c t\<^sub>1 t\<^sub>2
  assume "view_less\<^sub>G t\<^sub>1 t\<^sub>2"

  then show "view_less\<^sub>G c\<langle>t\<^sub>1\<rangle>\<^sub>G c\<langle>t\<^sub>2\<rangle>\<^sub>G"
    using view.less_context_compatible
    unfolding in_inv_imagep view.apply_context.from_ground_operation
    by blast
qed

end

locale sorted_free_term_grounded_subterm_property =
  sorted_free_term_context_view_grounding +
  sorted_free_term_context_view_subterm_property +
  sorted_free_term_grounded_order
begin

sublocale view.restriction: subterm_property where
  less\<^sub>t = view_less\<^sub>G and apply_context = apply_ground_context and
  hole = ground_hole and compose_context = compose_ground_context
proof unfold_locales
  fix t c
  assume "c \<noteq> \<box>\<^sub>G"

  then have "view_context_from_ground c \<noteq> \<box>"
    by simp

  then show "view_less\<^sub>G t c\<langle>t\<rangle>\<^sub>G"
    unfolding in_inv_imagep view.apply_context.from_ground_operation
    by (rule view.subterm_property)
qed

end

locale sorted_free_term_grounded_simplification_order =
  sorted_free_term_grounded_compatible_order +
  sorted_free_term_grounded_subterm_property

locale sorted_free_term_grounded_total_simplification_order =
  sorted_free_term_grounded_simplification_order +
  sorted_free_term_grounded_total_order

end
