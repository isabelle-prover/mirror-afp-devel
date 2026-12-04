theory HOL_ex_Term_Node
  imports
    Sorted_Free_Term.Sorted_Free_Term_Base
    Sorted_Free_Term_Instances_Notation
begin

setup natural_functor_session

datatype (dead 'v, 't) term_node = Const_Node 'v | Comb_Node 't 't

abbreviation (input) term_node_map :: "('v, 't) term_node \<Rightarrow> ('t \<Rightarrow> 't) \<Rightarrow> ('v, 't) term_node" where
  "term_node_map n f \<equiv> map_term_node f n"

fun node_shape :: "('v, 't) term_node \<Rightarrow> 'v + unit" where
  "node_shape (Const_Node c) = Inl c"
| "node_shape (Comb_Node _ _) = Inr ()"

fun node_args :: "('v, 't) term_node \<Rightarrow> 't list" where
  "node_args (Const_Node c) = []"
| "node_args (Comb_Node M N) = [M, N]"

fun node_update :: "('v, 't) term_node \<Rightarrow> nat \<Rightarrow> 't \<Rightarrow> ('v, 't) term_node" where
  "node_update (Const_Node c) i t = Const_Node c"
| "node_update (Comb_Node M N) i t =
    (if i = 0 then Comb_Node t N else if i = 1 then Comb_Node M t else Comb_Node M N)"

text \<open>A frame is an application with one side cut out: @{term "Comb_Left N"} has its hole in the
  function and the argument \<open>N\<close>, @{term "Comb_Right M"} has the function \<open>M\<close> and its hole in the
  argument. Constants have no frames.\<close>

datatype 't term_frame = Comb_Left 't | Comb_Right 't

abbreviation (input) term_frame_map :: "'t term_frame \<Rightarrow> ('t \<Rightarrow> 't) \<Rightarrow> 't term_frame" where
  "term_frame_map frame f \<equiv> map_term_frame f frame"

fun plug :: "'t term_frame \<Rightarrow> 't \<Rightarrow> ('v, 't) term_node" where
  "plug (Comb_Left N) t = Comb_Node t N"
| "plug (Comb_Right M) t = Comb_Node M t"

fun node_frame :: "('v, 't) term_node \<Rightarrow> nat \<Rightarrow> 't term_frame" where
  "node_frame (Const_Node c) i = undefined"
| "node_frame (Comb_Node M N) i = (if i = 0 then Comb_Left N else Comb_Right M)"

fun frame_index :: "'t term_frame \<Rightarrow> nat" where
  "frame_index (Comb_Left N) = 0"
| "frame_index (Comb_Right M) = 1"

text \<open>The nodes with their frames are a framed node functor, natural over the maps of the arguments:
  plugging commutes with the maps, and the arguments of a plugged frame are the plugged term and the
  argument of the frame.\<close>

interpretation term_node_functor: natural_framed_node_functor where
  apply_arrow = fun_apply and id_arrow = id and comp_arrow = "(\<circ>>)" and
  node_to_set = set_term_node and map_node = term_node_map and
  term_sort = "const ()" and node_sort = "const ()" and
  node_shape = node_shape and node_args = node_args and node_update = node_update and
  plug = plug and node_frame = node_frame and frame_index = frame_index and
  hole_sort = "const ()" and frame_sort = "const ()" and
  frame_to_set = set_term_frame and map_frame = term_frame_map
proof unfold_locales
  fix n m :: "('v, 't) term_node" and f :: "'t \<Rightarrow> 't"

  show
    "(n = m) = (node_shape n = node_shape m \<and> node_args n = node_args m)"
    "node_shape n = node_shape m \<Longrightarrow> length (node_args n) = length (node_args m)"
    "set_term_node n = set (node_args n)"
    by (cases n; cases m; auto)+

  show
    "node_shape (map_term_node f n) = node_shape n"
    "node_args (map_term_node f n) = map f (node_args n)"
    by (cases n; simp)+
next
  fix n :: "('v, 't) term_node" and i t

  show "node_shape (node_update n i t) = node_shape n"
    by (cases n) simp_all

  assume "i < length (node_args n)"

  then show "node_args (node_update n i t) = (node_args n)[i := t]"
    by (cases n) (auto simp: less_Suc_eq)
next
  fix n :: "('v, 't) term_node" and i t
  assume i: "i < length (node_args n)"

  obtain M N where n: "n = Comb_Node M N"
    using i
    by (metis list.size(3) node_args.elims not_less_zero)

  have i_cases: "i = 0 \<or> i = 1"
    using i n less_Suc_eq
    by auto

  show "plug (node_frame n i) t = node_update n i t"
    using i_cases n
    by fastforce

  show "frame_index (node_frame n i) = i"
    using i_cases n
    by auto

  show "const () (node_frame n i) = const () (node_args n ! i)"
    by simp
next
  fix frame :: "'t term_frame" and t :: 't

  show "frame_index frame < length (node_args (plug frame t :: ('v, 't) term_node))"
    by (metis One_nat_def frame_index.elims length_Cons lessI list.size(3) node_args.simps(2)
        plug.elims zero_less_Suc)

  show "node_frame (plug frame t :: ('v, 't) term_node) (frame_index frame) = frame"
    by (metis One_nat_def frame_index.elims n_not_Suc_n node_frame.simps(2) plug.simps(1,2))

  show "const () (plug frame t :: ('v, 't) term_node) = const () frame"
    by simp
next

  show
    "map_term_node f (plug frame t) = plug (map_term_frame f frame) (f t)"
    "set_term_node (plug frame t) = insert t (set_term_frame frame)"
    for frame :: "'t term_frame" and t :: 't and f :: "'t \<Rightarrow> 't"
    by (cases frame; simp add: insert_commute)+

  show "frame_index (map_term_frame f frame) = frame_index frame"
    for frame :: "'t term_frame" and f :: "'t \<Rightarrow> 't"
    by (cases frame) simp_all
qed auto

text \<open>The parameters of the views of terms, from the substitution of the arguments of a node.\<close>

abbreviation (input) term_view_subst :: "('subst \<Rightarrow> 't \<Rightarrow> 't) \<Rightarrow> 't \<Rightarrow> 'subst \<Rightarrow> 't" where
  "term_view_subst subst_arrow t \<sigma> \<equiv> subst_arrow \<sigma> t"


section \<open>The terms of the term nodes\<close>

text \<open>The view of the terms is the identity on terms, with the lists of frames as contexts.\<close>

locale term_context_view =
  sorted_free_term_context_substitution where
    apply_arrow = fun_apply and id_arrow = id and comp_arrow = "(\<circ>>)" and
    node_to_set = set_term_node and map_node = term_node_map and
    term_sort = "const ()" and node_sort = "const ()" and
    var_sort = "const ()" and
    node_shape = node_shape and node_args = node_args and node_update = node_update and
    plug = plug and node_frame = node_frame and frame_index = frame_index and
    hole_sort = "const ()" and frame_sort = "const ()" and
    frame_to_set = set_term_frame and map_frame = term_frame_map
begin

sublocale_ext sorted_free_term_context_view_substitution where
  view_sort = "()" and to = id and "from" = id and to_var = id and from_var = id and
  view_subst = "term_view_subst subst_arrow" and view_apply_subst = apply_subst and
  sort_vars = all_vars and context_to = id and context_from = id and
  view_apply_context = apply_context and view_hole = "[]" and view_compose_context = "(@)" and
  view_context_map = "fun_map (map \<circ> map_term_frame)"
  via sorted_free_term_context_substitution
  by
    unfold_locales
    (simp_all add:
      context_fits_if_unisorted context_sort_if_unisorted functor_encoding.encoded_map_def)

end

text \<open>The base of the terms. A term type supplies its structure, substitutions, updates and
  unifiers, the grounding of its nodes, and the ground contexts of its ground terms; the locale
  proves the grounding of the frames and of the contexts.\<close>

locale term_base =
  term_context_view where Node = Node +
  sorted_free_term_update where
    apply_arrow = fun_apply and id_arrow = id and comp_arrow = "(\<circ>>)" and
    node_to_set = set_term_node and map_node = term_node_map and
    term_sort = "const ()" and node_sort = "const ()" and
    var_sort = "const ()" and Node = Node +
  sorted_free_term_unification where
    apply_arrow = fun_apply and id_arrow = id and comp_arrow = "(\<circ>>)" and
    node_to_set = set_term_node and map_node = term_node_map and
    term_sort = "const ()" and node_sort = "const ()" and
    var_sort = "const ()" and Node = Node and
    node_shape = node_shape and node_args = node_args +
  node_grounding where
    Node = Node and to_ground = to_ground and from_ground = from_ground and
    node_to_ground = "map_term_node to_ground" and node_from_ground = "map_term_node from_ground" +
  ground: sorted_frame_context_view where
    Node = ground_Node and plug = plug and term_sort = "const ()" and
    hole_sort = "const ()" and frame_sort = "const ()" and
    view_sort = "()" and to = id and "from" = id and
    context_to = id and context_from = id and
    view_apply_context = "frame_context.apply_context ground_Node plug" and view_hole = "[]" and
    view_compose_context = "(@)"
  for
    Node :: "('v, 't) term_node \<Rightarrow> 't" and
    to_ground :: "'t \<Rightarrow> 't\<^sub>G" and
    from_ground :: "'t\<^sub>G \<Rightarrow> 't"
begin

sublocale_ext sorted_free_term_node_grounding where ground_node_to_set = set_term_node
  via sorted_free_term_functions, node_grounding
  by
    unfold_locales
    (auto simp: term_node.set_map term_node.map_comp intro!: term_node.map_ident_strong)

sublocale_ext sorted_free_term_context_grounding where
  frame_to_ground = "map_term_frame to_ground" and
  frame_from_ground = "map_term_frame from_ground" and ground_term_sort = "const ()" and
  ground_hole_sort = "const ()"
  via sorted_free_term_context_substitution, ground: frame_context
proof unfold_locales

  show
    "to_ground (Node (plug frame t)) =
      ground_Node (plug (map_term_frame to_ground frame) (to_ground t))"
    for frame :: "'t term_frame" and t
    unfolding to_ground_Node
    by (cases frame) simp_all
qed (auto simp: term_frame.map_comp term_frame.set_map frame.is_ground_def
    intro!: term_frame.map_ident_strong intro: exI[of _ "from_ground undefined"])

sublocale_ext sorted_free_term_base where
  view_to_ground = to_ground and view_from_ground = from_ground and
  view_context_to_ground = context.ground.to and
  view_context_from_ground = context.ground.from and sort_less = bot
  via
    sorted_free_term_context_view_substitution,
    ground: sorted_frame_context_view,
    sorted_free_term_context_grounding
  by unfold_locales simp_all

end

text \<open>The base of the ground terms. A ground term type supplies its structure and its substitutions,
  updates and unifiers, which do nothing; the terms are their own grounding.\<close>

locale term_ground_base =
  sorted_free_ground_term where
    apply_arrow = fun_apply and id_arrow = id and comp_arrow = "(\<circ>>)" and
    node_to_set = set_term_node and map_node = term_node_map and
    term_sort = "const ()" and node_sort = "const ()" and
    var_sort = "const () :: unit \<Rightarrow> unit"
begin

sublocale_ext term_context_view
  via sorted_free_term
  by unfold_locales

sublocale_ext sorted_free_ground_term_base
  via sorted_free_ground_term, sorted_free_term_context_view
  by unfold_locales

end

end
