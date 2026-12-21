theory Node_Functor
  imports
    Monoid_Action.BNF_Setup
    Sorted_Free_Term_Notation
begin

locale_ext sorted_node_functor =
  natural_functor where
    map = map_node and to_set = node_to_set and
    "apply" = apply_arrow and id = id_arrow and comp = comp_arrow +
  sorted_right_monoid_action where sort = node_sort +
  finite_to_set where to_set = node_to_set
  for
    node_to_set :: "'node \<Rightarrow> 't set" and
    map_node :: "'node \<Rightarrow> 'arrow \<Rightarrow> 'node" and
    node_sort :: "'node \<Rightarrow> 'sort" and
    apply_arrow id_arrow comp_arrow
  via right_monoid_action

text \<open>Lambek's lemma (J. Lambek, A fixpoint theorem for complete categories, Math. Z. 103 (1968),
  Lemma 2.2) states that a terminal object \<open>A \<rightarrow> T(A)\<close> of his category \<open>(1, T)\<close>, a final coalgebra
  in today's terms, is an isomorphism. Its dual for initial algebras is used here: for free terms
  over variables \<open>V\<close> it reads \<open>expr \<cong> V + F(expr)\<close>, witnessed with \<open>return\<close>, \<open>Node\<close> and \<open>out\<close> in
  \<open>indexed_free_term_structure\<close> below, so a node is an element of \<open>F(expr)\<close>. Rigidity says that \<open>F\<close>
  is a polynomial functor without symmetries, \<open>F(X) = (\<Sum>s \<in> F(1). X ^ arity s)\<close>, sorted as for a
  many-sorted signature. The shape type is \<open>F(1)\<close>, with \<open>node_shape\<close> as \<open>F(!)\<close>; it must be a
  parameter because the node functor only acts along arrows on expressions. \<open>node_args\<close> lists the
  positions, so \<open>node_eq_iff\<close> embeds \<open>F(expr)\<close> into the sum: two nodes of equal shape are equal
  exactly when their arguments are, which decomposition in unification relies on; structural
  recursion does not need it (\<open>expr_rec\<close>). Quotiented nodes, e.g. multisets for AC symbols, are not
  rigid. The shape and the arguments are natural for the arrows that keep the sorts of the
  arguments, such as the substitutions: such an arrow keeps the shape of a node and acts on its
  arguments one by one. A shape that records the sorts of the arguments is only stable under these
  arrows.\<close>
locale rigid_node_functor =
  node: sorted_node_functor where
    node_to_set = node_to_set and map_node = map_node and node_sort = node_sort
  for
    node_to_set :: "'node \<Rightarrow> 't set" and
    map_node :: "'node \<Rightarrow> 'arrow \<Rightarrow> 'node" and
    node_sort :: "'node \<Rightarrow> 'sort" +
  fixes
    node_shape :: "'node \<Rightarrow> 'shape" and
    node_args :: "'node \<Rightarrow> 't list" and
    term_sort :: "'t \<Rightarrow> 'sort"
  assumes
    node_eq_iff:
      "\<And>n m. n = m \<longleftrightarrow> node_shape n = node_shape m \<and> node_args n = node_args m" and
    to_set_node_args: "\<And>n. node_to_set n = set (node_args n)" and
    node_shape_arity:
      "\<And>n m. node_shape n = node_shape m \<Longrightarrow> length (node_args n) = length (node_args m)" and
    node_shape_sort:
      "\<And>n m. node_shape n = node_shape m \<Longrightarrow> node_sort n = node_sort m" and
    node_shape_arg_sort:
      "\<And>n m i. node_shape n = node_shape m \<Longrightarrow> i < length (node_args n) \<Longrightarrow>
        term_sort (node_args n ! i) = term_sort (node_args m ! i)" and
    node_shape_map:
      "\<And>n a. (\<And>t. term_sort (apply_arrow t a) = term_sort t) \<Longrightarrow>
        node_shape (map_node n a) = node_shape n" and
    node_args_map:
      "\<And>n a. (\<And>t. term_sort (apply_arrow t a) = term_sort t) \<Longrightarrow>
        node_args (map_node n a) = map (\<lambda>t. apply_arrow t a) (node_args n)"

text \<open>A shaped node functor: a shape fixes the sorts of the arguments of its nodes.\<close>

locale shaped_node_functor =
  rigid_node_functor where node_shape = node_shape and term_sort = term_sort
  for
    node_shape :: "'node \<Rightarrow> 'shape" and
    term_sort :: "'t \<Rightarrow> 'sort" +
  fixes shape_sorts :: "'shape \<Rightarrow> 'sort list"
  assumes node_args_sorts: "\<And>n. map term_sort (node_args n) = shape_sorts (node_shape n)"

text \<open>A constructible node functor is the converse direction of rigidity: arguments of the sorts of
  a shape make a node of the shape. So every shape of a sorted signature whose arguments fit has a
  node. Nodes whose arguments do not decide their sorts, such as nodes without a type system, need
  not be constructible.\<close>

locale constructible_node_functor =
  shaped_node_functor +
  assumes node_exists:
    "\<And>sh ts. map term_sort ts = shape_sorts sh \<Longrightarrow> \<exists>n. node_shape n = sh \<and> node_args n = ts"

text \<open>A positioned node functor replaces the argument at an index of a rigid node. This single
  operation suffices to address subterms with positions rather than contexts. The laws only
  constrain updates with an argument of the sort of the replaced one: in mixed-sort instances the
  update has to put the new argument into the summand of its position.\<close>

locale positioned_node_functor =
  rigid_node_functor where node_args = node_args and term_sort = term_sort
  for
    node_args :: "'node \<Rightarrow> 't list" and
    term_sort :: "'t \<Rightarrow> 'sort" +
  fixes
    node_update :: "'node \<Rightarrow> nat \<Rightarrow> 't \<Rightarrow> 'node"
  assumes
    node_shape_update [simp]:
      "\<And>n i t. i < length (node_args n) \<Longrightarrow> term_sort t = term_sort (node_args n ! i) \<Longrightarrow>
        node_shape (node_update n i t) = node_shape n" and
    node_args_update [simp]:
      "\<And>n i t. i < length (node_args n) \<Longrightarrow> term_sort t = term_sort (node_args n ! i) \<Longrightarrow>
        node_args (node_update n i t) = (node_args n)[i := t]"
begin

lemma node_sort_update [simp]:
  assumes "i < length (node_args n)" "term_sort t = term_sort (node_args n ! i)"
  shows "node_sort (node_update n i t) = node_sort n"
  using assms node_shape_sort node_shape_update
  by blast

lemma node_update_overwrite:
  assumes
    "i < length (node_args n)"
    "term_sort t = term_sort (node_args n ! i)"
    "term_sort t' = term_sort (node_args n ! i)"
  shows "node_update (node_update n i t) i t' = node_update n i t'"
  using assms node_eq_iff
  by simp_all

lemma node_update_swap:
  assumes
    "i \<noteq> j"
    "i < length (node_args n)"
    "j < length (node_args n)"
    "term_sort t = term_sort (node_args n ! i)"
    "term_sort t' = term_sort (node_args n ! j)"
  shows "node_update (node_update n i t) j t' = node_update (node_update n j t') i t"
  using assms node_eq_iff
  by (simp add: list_update_swap)

end

text \<open>A framed node functor also provides the one-hole nodes, the derivative of the node functor: a
  frame is a node with one argument cut out, at the index @{term frame_index} and of the sort @{term
  hole_sort}, giving a node of the sort @{term frame_sort}. Cutting out an argument gives a frame,
  and putting a term into the hole of a frame gives a node; on the frame of an index this is the
  update at that index. Lists of frames are the contexts of the free terms.\<close>

locale framed_node_functor =
  positioned_node_functor where node_args = node_args and term_sort = term_sort
  for
    node_args :: "'node \<Rightarrow> 't list" and
    term_sort :: "'t \<Rightarrow> 'sort" +
  fixes
    plug :: "'frame \<Rightarrow> 't \<Rightarrow> 'node" and
    node_frame :: "'node \<Rightarrow> nat \<Rightarrow> 'frame" and
    frame_index :: "'frame \<Rightarrow> nat" and
    hole_sort :: "'frame \<Rightarrow> 'sort" and
    frame_sort :: "'frame \<Rightarrow> 'sort"
  assumes
    plug_node_frame:
      "\<And>n i t. i < length (node_args n) \<Longrightarrow> term_sort t = term_sort (node_args n ! i) \<Longrightarrow>
        plug (node_frame n i) t = node_update n i t" and
    frame_index_node_frame:
      "\<And>n i. i < length (node_args n) \<Longrightarrow> frame_index (node_frame n i) = i" and
    hole_sort_node_frame:
      "\<And>n i. i < length (node_args n) \<Longrightarrow>
        hole_sort (node_frame n i) = term_sort (node_args n ! i)" and
    frame_index_plug:
      "\<And>f t. term_sort t = hole_sort f \<Longrightarrow> frame_index f < length (node_args (plug f t))" and
    node_frame_plug:
      "\<And>f t. term_sort t = hole_sort f \<Longrightarrow> node_frame (plug f t) (frame_index f) = f" and
    node_sort_plug: "\<And>f t. term_sort t = hole_sort f \<Longrightarrow> node_sort (plug f t) = frame_sort f"
begin

lemma node_args_plug:
  assumes "term_sort t = hole_sort f"
  shows "node_args (plug f t) ! frame_index f = t"
  using assms frame_index_plug hole_sort_node_frame node_args_update node_frame_plug plug_node_frame
  by (metis list_update_same_conv)

lemma plug_inject:
  assumes "term_sort t = hole_sort f" "term_sort t' = hole_sort f"
  shows "plug f t = plug f t' \<longleftrightarrow> t = t'"
  using assms(1,2) node_args_plug
  by metis

lemma plug_in_node_to_set:
  assumes "term_sort t = hole_sort f"
  shows "t \<in> node_to_set (plug f t)"
  using assms frame_index_plug node_args_plug to_set_node_args
  by (metis nth_mem)

end

locale natural_framed_node_functor =
  framed_node_functor +
  frame: sorted_node_functor where
    node_to_set = frame_to_set and map_node = map_frame and node_sort = hole_sort
  for
    frame_to_set :: "'frame \<Rightarrow> 't set" and
    map_frame +
  assumes
    map_node_plug:
      "\<And>f t \<phi>. term_sort t = hole_sort f \<Longrightarrow>
        map_node (plug f t) \<phi> = plug (map_frame f \<phi>) (apply_arrow t \<phi>)" and
    node_to_set_plug:
      "\<And>f t. term_sort t = hole_sort f \<Longrightarrow> node_to_set (plug f t) = insert t (frame_to_set f)" and
    frame_index_map [simp]: "\<And>f \<phi>. frame_index (map_frame f \<phi>) = frame_index f"
begin

text \<open>The frame at an index of a mapped node is the mapped frame, for the arrows that keep the
  sorts of the arguments.\<close>

lemma node_frame_map:
  assumes
    sort_apply_arrow: "\<And>t. term_sort (apply_arrow t \<phi>) = term_sort t" and
    i: "i < length (node_args n)"
  shows "node_frame (map_node n \<phi>) i = map_frame (node_frame n i) \<phi>"
proof -

  have sort: "term_sort (node_args n ! i) = hole_sort (node_frame n i)"
    using i
    by (simp add: hole_sort_node_frame)

  have "plug (node_frame n i) (node_args n ! i) = n"
    using i
    by (simp add: plug_node_frame node_eq_iff)

  then have "map_node n \<phi> = plug (map_frame (node_frame n i) \<phi>) (apply_arrow (node_args n ! i) \<phi>)"
    using sort map_node_plug
    by metis

  moreover have
    "term_sort (apply_arrow (node_args n ! i) \<phi>) = hole_sort (map_frame (node_frame n i) \<phi>)"
    using sort sort_apply_arrow
    by simp

  moreover have "frame_index (map_frame (node_frame n i) \<phi>) = i"
    using i
    by (simp add: frame_index_node_frame)

  ultimately show ?thesis
    using node_frame_plug
    by metis
qed

end


subsection \<open>Homomorphisms of rigid node functors\<close>

text \<open>A homomorphism of rigid node functors maps the nodes over one type of arguments to the nodes
  over another one, along a map of the arguments and a map of the shapes: the shape of the image of
  a node is the image of its shape, and its arguments are the images of its arguments. The map of
  the shapes is injective, the target can have more shapes.\<close>

locale rigid_node_functor_homomorphism =
  rigid_node_functor where
    node_to_set = node_to_set and map_node = map_node and node_shape = node_shape and
    node_args = node_args and term_sort = term_sort +
  target: rigid_node_functor where
    node_to_set = node_to_set' and map_node = map_node' and node_sort = node_sort' and
    apply_arrow = apply_arrow' and id_arrow = id_arrow' and comp_arrow = comp_arrow' and
    node_shape = node_shape' and node_args = node_args' and term_sort = term_sort' +
  shape_embed: injection where f = shape_embed
  for
    node_to_set :: "'node \<Rightarrow> 't set" and
    map_node :: "'node \<Rightarrow> 'arrow \<Rightarrow> 'node" and
    node_shape :: "'node \<Rightarrow> 'shape" and
    node_args :: "'node \<Rightarrow> 't list" and
    term_sort :: "'t \<Rightarrow> 'sort" and
    node_to_set' :: "'node' \<Rightarrow> 't' set" and
    map_node' :: "'node' \<Rightarrow> 'arrow' \<Rightarrow> 'node'" and
    node_shape' :: "'node' \<Rightarrow> 'shape'" and
    node_args' :: "'node' \<Rightarrow> 't' list" and
    term_sort' :: "'t' \<Rightarrow> 'sort'" and
    shape_embed :: "'shape \<Rightarrow> 'shape'" and
    node_sort' apply_arrow' id_arrow' comp_arrow' +
  fixes
    embed :: "'t \<Rightarrow> 't'" and
    node_embed :: "'node \<Rightarrow> 'node'"
  assumes
    node_shape_node_embed: "\<And>n. node_shape' (node_embed n) = shape_embed (node_shape n)" and
    node_args_node_embed: "\<And>n. node_args' (node_embed n) = List.map embed (node_args n)"
begin

text \<open>A pair of arrows keeps the sorts, if both arrows keep the sorts of the arguments.\<close>

definition keep_sorts :: "'arrow \<Rightarrow> 'arrow' \<Rightarrow> bool" where
  "keep_sorts a a' \<longleftrightarrow>
    (\<forall>t. term_sort (apply_arrow t a) = term_sort t) \<and>
    (\<forall>t. term_sort' (apply_arrow' t a') = term_sort' t)"

text \<open>It is a homomorphism of the natural functors of the nodes, for the pairs of arrows that keep
  the sorts: the arguments of the image of a node are the images of its arguments, and the
  embedding of the nodes commutes with such a pair, if the embedding of the arguments does on the
  arguments of the node.\<close>

sublocale_ext node: conditional_natural_functor_homomorphism where
  sub_embed = embed and embed = node_embed and is_compatible = keep_sorts
  via
    node: natural_functor \<mapsto> natural_functor,
    target.node: natural_functor \<mapsto> target: natural_functor
proof unfold_locales
  fix n

  show "node_to_set' (node_embed n) = embed ` node_to_set n"
    by (simp add: target.to_set_node_args to_set_node_args node_args_node_embed)
next
  fix n a a'
  assume
    keep_sorts: "keep_sorts a a'" and
    args: "\<And>t. t \<in> node_to_set n \<Longrightarrow> embed (apply_arrow t a) = apply_arrow' (embed t) a'"

  have
    sort: "term_sort (apply_arrow t a) = term_sort t" and
    sort': "term_sort' (apply_arrow' t' a') = term_sort' t'" for t t'
    using keep_sorts
    unfolding keep_sorts_def
    by simp_all

  show "node_embed (map_node n a) = map_node' (node_embed n) a'"
    unfolding target.node_eq_iff[of "node_embed (map_node n a)"]
    using args
    by
      (simp add:
        node_shape_node_embed node_args_node_embed node_shape_map[OF sort] node_args_map[OF sort]
        target.node_shape_map[OF sort'] target.node_args_map[OF sort'] to_set_node_args)
qed

text \<open>The map of the nodes is injective on a node, if the map of the arguments is injective on its
  arguments.\<close>

lemma node_embed_eq_imp_eq:
  assumes
    node_embed: "node_embed n = node_embed m" and
    args: "\<And>t t'. t \<in> node_to_set n \<Longrightarrow> embed t = embed t' \<Longrightarrow> t = t'"
  shows "n = m"
proof -

  have "node_shape n = node_shape m"
    using arg_cong[OF node_embed, of node_shape'] shape_embed.inj
    by (simp add: node_shape_node_embed inj_eq)

  moreover have "node_args n = node_args m"
  proof -

    have "List.map embed (node_args n) = List.map embed (node_args m)"
      using arg_cong[OF node_embed, of node_args']
      by (simp add: node_args_node_embed)

    then show ?thesis
      using args
      unfolding to_set_node_args
      by (metis list.inj_map_strong)
  qed

  ultimately show ?thesis
    unfolding node_eq_iff[of n] ..
qed

end

end
