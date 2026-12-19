theory Two_Sorted_Node_Functor
  imports
    Node_Functor
    Monoid_Action.Endomap_Natural_Bifunctor
    Monoid_Action.Two_Sorted_View
begin


section \<open>Node functors of two sorts\<close>

text \<open>The nodes of two sorts, e.g.\ of types and of terms, are a sum: a node of the first sort has
  arguments of the first sort, a node of the second sort arguments of both sorts. Each layer of
  @{theory Sorted_Free_Term.Node_Functor} carries over from the two summands to the sum, whose
  nodes and frames have their summand as sort.\<close>

locale two_sorted_node_functor =
  bipointed +
  first_node: sorted_node_functor where
    apply_arrow = fun_apply and id_arrow = id and comp_arrow = "(\<circ>>)" and
    node_to_set = left_node_to_set and map_node = left_map_node and node_sort = "const ()" +
  second_node: endomap_natural_bifunctor where
    bimap = right_bimap and first_to_set = right_first_to_set and
    second_to_set = right_second_to_set +
  second_node: sorted_node_functor where
    apply_arrow = endomap_pair.apply and id_arrow = endomap_pair.id and
    comp_arrow = endomap_pair.comp and
    node_to_set = second_node.to_set and map_node = second_node.map and node_sort = "const second"
  for
    left_node_to_set :: "'ln \<Rightarrow> 'a set" and
    left_map_node and
    right_bimap :: "('a \<Rightarrow> 'a) \<Rightarrow> ('b \<Rightarrow> 'b) \<Rightarrow> 'rn \<Rightarrow> 'rn" and
    right_first_to_set and right_second_to_set
begin

fun bimap :: "('a \<Rightarrow> 'a) \<Rightarrow> ('b \<Rightarrow> 'b) \<Rightarrow> 'ln + 'rn \<Rightarrow> 'ln + 'rn" where
  "bimap f g (Inl n) = Inl (left_map_node n f)"
| "bimap f g (Inr m) = Inr (right_bimap f g m)"

fun first_to_set :: "'ln + 'rn \<Rightarrow> 'a set" where
  "first_to_set (Inl n) = left_node_to_set n"
| "first_to_set (Inr m) = right_first_to_set m"

fun second_to_set :: "'ln + 'rn \<Rightarrow> 'b set" where
  "second_to_set (Inl n) = {}"
| "second_to_set (Inr m) = right_second_to_set m"

sublocale endomap_natural_bifunctor where
  bimap = bimap and first_to_set = first_to_set and second_to_set = second_to_set
proof unfold_locales
  fix n and f f' :: "'a \<Rightarrow> 'a" and g g' :: "'b \<Rightarrow> 'b"

  show "bimap f' g' (bimap f g n) = bimap (f \<circ>> f') (g \<circ>> g') n"
    by (cases n) (simp_all add: first_node.action_compatibility second_node.bimap_comp)

  show "bimap id id n = n"
    by (cases n) (simp_all add: second_node.bimap_id)

  show
    "first_to_set (bimap f g n) = f ` first_to_set n"
    "second_to_set (bimap f g n) = g ` second_to_set n"
    by (cases n; simp add: second_node.first_to_set_bimap second_node.second_to_set_bimap)+
next
  fix n and f f' :: "'a \<Rightarrow> 'a" and g g' :: "'b \<Rightarrow> 'b"
  assume "\<And>a. a \<in> first_to_set n \<Longrightarrow> f a = f' a" "\<And>b. b \<in> second_to_set n \<Longrightarrow> g b = g' b"

  then show "bimap f g n = bimap f' g' n"
    by (cases n) (auto intro: first_node.map_cong0 second_node.bimap_cong0)
qed

lemma map_simps [simp]:
  "map (Inl n) \<phi> = Inl (left_map_node n (fst \<phi>))" "map (Inr m) \<phi> = Inr (second_node.map m \<phi>)"
  by (simp_all add: map_def second_node.map_def)

lemma node_to_set_simps [simp]:
  "to_set (Inl n) = Inl ` left_node_to_set n" "to_set (Inr m) = second_node.to_set m"
  by (simp_all add: to_set_def second_node.to_set_def)

sublocale_ext sorted_node_functor where node_sort = sort
  via natural_functor
proof unfold_locales
  fix n :: "'ln + 'rn"

  show "sort (map n \<phi>) = sort n" for \<phi>
    by (cases n) simp_all

  show "finite (to_set n)"
    by (cases n) (simp_all add: first_node.finite_to_set second_node.finite_to_set)
qed

text \<open>The nodes of the second sort are a node functor of their arguments of the second sort.\<close>

sublocale right_node: sorted_node_functor where
  apply_arrow = fun_apply and id_arrow = id and comp_arrow = "(\<circ>>)" and
  node_to_set = right_second_to_set and map_node = "\<lambda>n g. right_bimap (\<lambda>a. a) g n" and
  node_sort = "const ()"
proof unfold_locales
  fix n :: 'rn and g g' :: "'b \<Rightarrow> 'b"

  show "right_bimap (\<lambda>a. a) (g \<circ>> g') n = right_bimap (\<lambda>a. a) g' (right_bimap (\<lambda>a. a) g n)"
    by (simp add: second_node.bimap_comp comp_def)

  show "right_bimap (\<lambda>a. a) id n = n"
    using second_node.bimap_id
    unfolding id_def .

  show "right_second_to_set (right_bimap (\<lambda>a. a) g n) = g ` right_second_to_set n"
    by (simp add: second_node.second_to_set_bimap)

  show "right_bimap (\<lambda>a. a) g n = right_bimap (\<lambda>a. a) g' n"
    if "\<And>b. b \<in> right_second_to_set n \<Longrightarrow> g b = g' b"
    using that
    by (rule second_node.bimap_cong0[OF refl])

  show "finite (right_second_to_set n)"
    using second_node.finite_to_set[of n]
    unfolding second_node.to_set_def
    by (simp add: finite_image_iff)
qed

end

locale_ext two_sorted_rigid_node_functor =
  two_sorted_node_functor +
  first_node: rigid_node_functor where
    node_shape = left_node_shape and node_args = left_node_args and term_sort = "const ()" +
  second_node: rigid_node_functor where
    apply_arrow = endomap_pair.apply and id_arrow = endomap_pair.id and
    comp_arrow = endomap_pair.comp and
    node_to_set = second_node.to_set and map_node = second_node.map and
    node_sort = "const second" and
    node_shape = right_node_shape and node_args = right_node_args and term_sort = sort
  for left_node_shape left_node_args right_node_shape right_node_args
  via first_node: sorted_node_functor
begin

primrec node_shape where
  "node_shape (Inl n) = Inl (left_node_shape n)"
| "node_shape (Inr m) = Inr (right_node_shape m)"

primrec node_args where
  "node_args (Inl n) = List.map Inl (left_node_args n)"
| "node_args (Inr m) = right_node_args m"

sublocale rigid_node_functor where
  apply_arrow = endomap_pair.apply and id_arrow = endomap_pair.id and
  comp_arrow = endomap_pair.comp and
  node_to_set = to_set and map_node = map and node_sort = sort and node_shape = node_shape and
  node_args = node_args and term_sort = sort
proof unfold_locales
  fix n m

  show "n = m \<longleftrightarrow> node_shape n = node_shape m \<and> node_args n = node_args m"
    by (cases n; cases m) (auto simp: first_node.node_eq_iff second_node.node_eq_iff)

  show "to_set n = set (node_args n)"
    by (cases n) (simp_all add: first_node.to_set_node_args second_node.to_set_node_args)

  show "length (node_args n) = length (node_args m)" "sort n = sort m"
    if "node_shape n = node_shape m"
    using that
    by (cases n; cases m; auto dest: first_node.node_shape_arity second_node.node_shape_arity)+

  show "sort (node_args n ! i) = sort (node_args m ! i)"
    if "node_shape n = node_shape m" "i < length (node_args n)"
    for i
    using that
    by (cases n; cases m; auto dest: first_node.node_shape_arity
        intro: second_node.node_shape_arg_sort)
next

  show
    "node_shape (map n \<phi>) = node_shape n"
    "node_args (map n \<phi>) = List.map (\<lambda>e. endomap_pair.apply e \<phi>) (node_args n)"
    if "\<And>e. sort (endomap_pair.apply e \<phi>) = sort e" for n \<phi>
    using that
    by (cases n; simp add:
        first_node.node_shape_map first_node.node_args_map
        second_node.node_shape_map second_node.node_args_map)+
qed

end

locale_ext two_sorted_positioned_node_functor =
  two_sorted_rigid_node_functor +
  first_node: positioned_node_functor where node_update = left_node_update +
  second_node: positioned_node_functor where
    apply_arrow = endomap_pair.apply and id_arrow = endomap_pair.id and
    comp_arrow = endomap_pair.comp and
    node_to_set = second_node.to_set and map_node = second_node.map and
    node_sort = "const second" and
    node_shape = right_node_shape and node_args = right_node_args and term_sort = sort and
    node_update = right_node_update
  for left_node_update right_node_update
  via first_node: rigid_node_functor
begin

primrec node_update where
  "node_update (Inl n) i e = Inl (left_node_update n i (projl e))"
| "node_update (Inr m) i e = Inr (right_node_update m i e)"

sublocale_ext positioned_node_functor where node_update = node_update
  via rigid_node_functor
proof unfold_locales

  show
    "node_shape (node_update n i e) = node_shape n"
    "node_args (node_update n i e) = (node_args n)[i := e]"
    if "i < length (node_args n)" "sort e = sort (node_args n ! i)" for n i e
    using that
    by (cases n; cases e; simp add: map_update first_neq_second first_neq_second[symmetric])+
qed

end

locale_ext two_sorted_framed_node_functor =
  two_sorted_positioned_node_functor +
  first_node: framed_node_functor where
    plug = left_plug and node_frame = left_node_frame and frame_index = left_frame_index and
    hole_sort = "const ()" and frame_sort = "const ()" +
  second_node: framed_node_functor where
    apply_arrow = endomap_pair.apply and id_arrow = endomap_pair.id and
    comp_arrow = endomap_pair.comp and
    node_to_set = second_node.to_set and map_node = second_node.map and
    node_sort = "const second" and
    node_shape = right_node_shape and node_args = right_node_args and term_sort = sort and
    node_update = right_node_update and plug = right_plug and node_frame = right_node_frame and
    frame_index = right_frame_index and hole_sort = right_hole_sort and frame_sort = "const second"
  for left_plug left_node_frame left_frame_index right_plug right_node_frame right_frame_index
    right_hole_sort
  via first_node: positioned_node_functor
begin

primrec plug where
  "plug (Inl f) e = Inl (left_plug f (projl e))"
| "plug (Inr f) e = Inr (right_plug f e)"

primrec node_frame where
  "node_frame (Inl n) i = Inl (left_node_frame n i)"
| "node_frame (Inr m) i = Inr (right_node_frame m i)"

primrec frame_index where
  "frame_index (Inl f) = left_frame_index f"
| "frame_index (Inr f) = right_frame_index f"

primrec hole_sort where
  "hole_sort (Inl f) = first"
| "hole_sort (Inr f) = right_hole_sort f"

sublocale_ext framed_node_functor where
  plug = plug and node_frame = node_frame and frame_index = frame_index and
  hole_sort = hole_sort and frame_sort = sort
  via positioned_node_functor
proof unfold_locales

  show "frame_index (node_frame n i) = i" "hole_sort (node_frame n i) = sort (node_args n ! i)"
    if "i < length (node_args n)" for n i
    using that
    by (cases n; simp add: first_node.frame_index_node_frame second_node.frame_index_node_frame
        second_node.hole_sort_node_frame)+

  show "plug (node_frame n i) e = node_update n i e"
    if "i < length (node_args n)" "sort e = sort (node_args n ! i)" for n i e
    using that
    by (cases n; cases e)
      (simp_all add: first_node.plug_node_frame second_node.plug_node_frame first_neq_second
        first_neq_second[symmetric])

  show "frame_index f < length (node_args (plug f e))" if "sort e = hole_sort f" for f e
    using that
    by (cases f) (simp_all add: first_node.frame_index_plug second_node.frame_index_plug)

  show "node_frame (plug f e) (frame_index f) = f" if "sort e = hole_sort f" for f e
    using that
    by (cases f) (simp_all add: first_node.node_frame_plug second_node.node_frame_plug)

  show "sort (plug f e) = sort f" for f e
    by (cases f) simp_all
qed

end

locale_ext two_sorted_natural_framed_node_functor =
  two_sorted_framed_node_functor +
  first_node: natural_framed_node_functor where
    frame_to_set = left_frame_to_set and map_frame = left_map_frame +
  second_node: natural_framed_node_functor where
    apply_arrow = endomap_pair.apply and id_arrow = endomap_pair.id and
    comp_arrow = endomap_pair.comp and
    node_to_set = second_node.to_set and map_node = second_node.map and
    node_sort = "const second" and
    node_shape = right_node_shape and node_args = right_node_args and term_sort = sort and
    node_update = right_node_update and plug = right_plug and node_frame = right_node_frame and
    frame_index = right_frame_index and hole_sort = right_hole_sort and
    frame_sort = "const second" and frame_to_set = right_frame_to_set and
    map_frame = right_map_frame +
  right_frame: nonempty_to_set where to_set = right_frame_to_set
  for left_frame_to_set left_map_frame right_frame_to_set right_map_frame
  via first_node: framed_node_functor
begin

primrec frame_to_set where
  "frame_to_set (Inl f) = Inl ` left_frame_to_set f"
| "frame_to_set (Inr f) = right_frame_to_set f"

primrec map_frame where
  "map_frame (Inl f) \<phi> = Inl (left_map_frame f (fst \<phi>))"
| "map_frame (Inr f) \<phi> = Inr (right_map_frame f \<phi>)"

sublocale_ext natural_framed_node_functor where
  frame_to_set = frame_to_set and map_frame = map_frame
  via framed_node_functor
proof unfold_locales
  fix f \<phi> \<psi>

  show "map_frame f (endomap_pair.comp \<phi> \<psi>) = map_frame (map_frame f \<phi>) \<psi>"
    using second_node.comp_def second_node.frame.map_comp
    by (cases f) (auto simp: first_node.frame.action_compatibility)

  show "map_frame f endomap_pair.id = f"
    using second_node.frame.map_id
    by (cases f) (simp_all add: second_node.id_def)

  show "frame_to_set (map_frame f \<phi>) = (\<lambda>e. endomap_pair.apply e \<phi>) ` frame_to_set f"
    by (cases f) (simp_all add: image_image)

  show "map_frame f \<phi> = map_frame f \<psi>"
    if "\<And>e. e \<in> frame_to_set f \<Longrightarrow> endomap_pair.apply e \<phi> = endomap_pair.apply e \<psi>"
    using that
    by
      (cases f)
      (fastforce intro!: first_node.frame.map_cong0 second_node.frame.map_cong0)+

  show "hole_sort (map_frame f \<phi>) = hole_sort f" "frame_index (map_frame f \<phi>) = frame_index f"
    by (cases f; simp)+

  show "finite (frame_to_set f)"
    by (cases f) (simp_all add: first_node.frame.finite_to_set second_node.frame.finite_to_set)

  show "map (plug f e) \<phi> = plug (map_frame f \<phi>) (endomap_pair.apply e \<phi>)"
    if sort: "sort e = hole_sort f" for e
  proof (cases f)
    case (Inl f')

    then obtain a where "e = Inl a"
      using sort first_neq_second
      by (cases e) auto

    with Inl show ?thesis
      by (simp add: first_node.map_node_plug)
  next
    case (Inr f')

    then show ?thesis
      using sort
      by (simp add: second_node.map_node_plug)
  qed

  show "to_set (plug f e) = insert e (frame_to_set f)" if "sort e = hole_sort f" for e
    using that
    by
      (cases f)
      (simp_all add: first_node.node_to_set_plug second_node.node_to_set_plug)
qed

sublocale frame: nonempty_to_set where to_set = frame_to_set
proof unfold_locales
  fix e

  obtain f where "e \<in> right_frame_to_set f"
    using right_frame.exists_functor
    by blast

  then show "\<exists>f. e \<in> frame_to_set f"
    by (metis frame_to_set.simps(2))
qed

end


subsection \<open>Homomorphisms of rigid node functors of two sorts\<close>

text \<open>A homomorphism of rigid node functors of two sorts is a homomorphism of the nodes of the
  first sort and one of the nodes of the second sort, whose arguments are mapped by the sum of the
  maps of both sorts. The sum of the two is a homomorphism of the nodes of the sum.\<close>

locale two_sorted_rigid_node_functor_homomorphism =
  two_sorted_rigid_node_functor where
    left_node_to_set = left_node_to_set and left_map_node = left_map_node and
    right_bimap = right_bimap and right_first_to_set = right_first_to_set and
    right_second_to_set = right_second_to_set and left_node_shape = left_node_shape and
    left_node_args = left_node_args and right_node_shape = right_node_shape and
    right_node_args = right_node_args and first = first and second = second +
  target: two_sorted_rigid_node_functor where
    left_node_to_set = left_node_to_set' and left_map_node = left_map_node' and
    right_bimap = right_bimap' and right_first_to_set = right_first_to_set' and
    right_second_to_set = right_second_to_set' and left_node_shape = left_node_shape' and
    left_node_args = left_node_args' and right_node_shape = right_node_shape' and
    right_node_args = right_node_args' and first = first and second = second +
  first_node: rigid_node_functor_homomorphism where
    node_to_set = left_node_to_set and map_node = left_map_node and
    node_shape = left_node_shape and node_args = left_node_args and term_sort = "const ()" and
    node_sort = "const ()" and apply_arrow = fun_apply and id_arrow = id and
    comp_arrow = "(\<circ>>)" and node_to_set' = left_node_to_set' and map_node' = left_map_node' and
    node_shape' = left_node_shape' and node_args' = left_node_args' and
    term_sort' = "const ()" and node_sort' = "const ()" and apply_arrow' = fun_apply and
    id_arrow' = id and comp_arrow' = "(\<circ>>)" and embed = left_embed and
    node_embed = left_node_embed and shape_embed = left_shape_embed +
  second_node: rigid_node_functor_homomorphism where
    node_to_set = second_node.to_set and map_node = second_node.map and
    node_shape = right_node_shape and node_args = right_node_args and term_sort = sort and
    node_sort = "const second" and apply_arrow = endomap_pair.apply and
    id_arrow = endomap_pair.id and comp_arrow = endomap_pair.comp and
    node_to_set' = target.second_node.to_set and map_node' = target.second_node.map and
    node_shape' = right_node_shape' and node_args' = right_node_args' and term_sort' = sort and
    node_sort' = "const second" and apply_arrow' = endomap_pair.apply and
    id_arrow' = endomap_pair.id and comp_arrow' = endomap_pair.comp and
    embed = "map_sum left_embed right_embed" and node_embed = right_node_embed and
    shape_embed = right_shape_embed
  for
    first second :: 'sort and
    left_node_to_set :: "'ln \<Rightarrow> 'a set" and
    left_map_node :: "'ln \<Rightarrow> ('a \<Rightarrow> 'a) \<Rightarrow> 'ln" and
    right_bimap :: "('a \<Rightarrow> 'a) \<Rightarrow> ('b \<Rightarrow> 'b) \<Rightarrow> 'rn \<Rightarrow> 'rn" and
    right_first_to_set :: "'rn \<Rightarrow> 'a set" and
    right_second_to_set :: "'rn \<Rightarrow> 'b set" and
    left_node_shape :: "'ln \<Rightarrow> 'ls" and
    left_node_args :: "'ln \<Rightarrow> 'a list" and
    right_node_shape :: "'rn \<Rightarrow> 'rs" and
    right_node_args :: "'rn \<Rightarrow> ('a + 'b) list" and
    left_node_to_set' :: "'ln' \<Rightarrow> 'a' set" and
    left_map_node' :: "'ln' \<Rightarrow> ('a' \<Rightarrow> 'a') \<Rightarrow> 'ln'" and
    right_bimap' :: "('a' \<Rightarrow> 'a') \<Rightarrow> ('b' \<Rightarrow> 'b') \<Rightarrow> 'rn' \<Rightarrow> 'rn'" and
    right_first_to_set' :: "'rn' \<Rightarrow> 'a' set" and
    right_second_to_set' :: "'rn' \<Rightarrow> 'b' set" and
    left_node_shape' :: "'ln' \<Rightarrow> 'ls'" and
    left_node_args' :: "'ln' \<Rightarrow> 'a' list" and
    right_node_shape' :: "'rn' \<Rightarrow> 'rs'" and
    right_node_args' :: "'rn' \<Rightarrow> ('a' + 'b') list" and
    left_embed :: "'a \<Rightarrow> 'a'" and
    right_embed :: "'b \<Rightarrow> 'b'" and
    left_node_embed :: "'ln \<Rightarrow> 'ln'" and
    right_node_embed :: "'rn \<Rightarrow> 'rn'" and
    left_shape_embed :: "'ls \<Rightarrow> 'ls'" and
    right_shape_embed :: "'rs \<Rightarrow> 'rs'"
begin

sublocale_ext rigid_node_functor_homomorphism where
  embed = "map_sum left_embed right_embed" and
  node_embed = "map_sum left_node_embed right_node_embed" and
  shape_embed = "map_sum left_shape_embed right_shape_embed"
  via rigid_node_functor, target: rigid_node_functor
proof unfold_locales
  fix n :: "'ln + 'rn"

  show
    "target.node_shape (map_sum left_node_embed right_node_embed n) =
      map_sum left_shape_embed right_shape_embed (node_shape n)"
    by (cases n) (simp_all add: first_node.node_shape_node_embed second_node.node_shape_node_embed)

  show
    "target.node_args (map_sum left_node_embed right_node_embed n) =
      List.map (map_sum left_embed right_embed) (node_args n)"
    by (cases n) (simp_all add: first_node.node_args_node_embed second_node.node_args_node_embed)

  show "inj (map_sum left_shape_embed right_shape_embed)"
    using first_node.shape_embed.inj second_node.shape_embed.inj
    by (simp add: sum.inj_map)
qed

end

end
