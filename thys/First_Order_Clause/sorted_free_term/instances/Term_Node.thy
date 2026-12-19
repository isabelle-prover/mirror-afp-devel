theory Term_Node
  imports
    Term_Frame
    Sorted_Free_Term.Sorted_Free_Term_Base
begin

text \<open>The node of a function application: a symbol and its arguments. Ground terms and first-order
  terms share it.\<close>

datatype (dead 'f, 't) term_node = Node (node_sym: 'f) (node_args: "'t list")

abbreviation (input) term_node_map :: "('f, 't) term_node \<Rightarrow> ('t \<Rightarrow> 't) \<Rightarrow> ('f, 't) term_node" where
  "term_node_map n f \<equiv> map_term_node f n"

fun node_shape :: "('f, 't) term_node \<Rightarrow> 'f \<times> nat" where
  "node_shape (Node f ts) = (f, length ts)"

text \<open>The positional update replaces one argument and keeps the symbol.\<close>

definition node_update :: "('f, 't) term_node \<Rightarrow> nat \<Rightarrow> 't \<Rightarrow> ('f, 't) term_node" where
  "node_update n i t = Node (node_sym n) ((node_args n)[i := t])"

text \<open>Plugging a term into the hole of a frame (\<^theory>\<open>Sorted_Free_Term_Instances.Term_Frame\<close>)
  gives a node again.\<close>

fun plug :: "('f, 't) term_frame \<Rightarrow> 't \<Rightarrow> ('f, 't) term_node" where
  "plug (Frame f ss ts) t = Node f (ss @ t # ts)"

fun node_frame :: "('f, 't) term_node \<Rightarrow> nat \<Rightarrow> ('f, 't) term_frame" where
  "node_frame (Node f ts) i = Frame f (take i ts) (drop (Suc i) ts)"

fun frame_index :: "('f, 't) term_frame \<Rightarrow> nat" where
  "frame_index (Frame _ ss _) = length ss"

text \<open>The nodes with their frames are a framed node functor, natural over the maps of the arguments:
  plugging commutes with the maps, and the arguments of a plugged frame are the plugged term and the
  arguments of the frame.\<close>

interpretation term_node_functor: natural_framed_node_functor where
  apply_arrow = fun_apply and id_arrow = id and comp_arrow = "(\<circ>>)" and
  node_to_set = set_term_node and map_node = term_node_map and
  term_sort = "const ()" and node_sort = "const ()" and
  node_shape = node_shape and node_args = node_args and node_update = node_update and
  plug = plug and node_frame = node_frame and frame_index = frame_index and
  hole_sort = "const ()" and frame_sort = "const ()" and
  frame_to_set = set_term_frame and map_frame = term_frame_map
proof unfold_locales
  fix n m :: "('f, 't) term_node" and f :: "'t \<Rightarrow> 't"

  show
    "(n = m) = (node_shape n = node_shape m \<and> node_args n = node_args m)"
    "node_shape n = node_shape m \<Longrightarrow> length (node_args n) = length (node_args m)"
    by (cases n; cases m; auto)+

  show
    "node_shape (map_term_node f n) = node_shape n"
    "node_args (map_term_node f n) = map f (node_args n)"
    by (cases n; simp)+
next
  fix n :: "('f, 't) term_node" and i t

  show
    "node_shape (node_update n i t) = node_shape n"
    "node_args (node_update n i t) = (node_args n)[i := t]"
    by (cases n; simp add: node_update_def)+
next
  fix n :: "('f, 't) term_node" and i t
  assume i: "i < length (node_args n)"

  obtain f ts where n: "n = Node f ts"
    by (cases n)

  show "plug (node_frame n i) t = node_update n i t"
    using i n
    by (metis node_frame.simps node_update_def plug.simps term_node.sel(1,2) upd_conv_take_nth_drop)

  show "frame_index (node_frame n i) = i"
    using i n
    by force

  show "const () (node_frame n i) = const () (node_args n ! i)"
    by simp
next
  fix frame :: "('f, 't) term_frame" and t

  show
    "frame_index frame < length (node_args (plug frame t))"
    "node_frame (plug frame t) (frame_index frame) = frame"
    "const () (plug frame t) = const () frame"
    by (cases frame; simp)+
next
  fix frame :: "('f, 't) term_frame" and t and f :: "'t \<Rightarrow> 't"

  show
    "map_term_node f (plug frame t) = plug (map_term_frame f frame) (f t)"
    "set_term_node (plug frame t) = insert t (set_term_frame frame)"
    unfolding plug.simps term_frame.map term_node.map
    by (cases frame; simp)+

  show "frame_index (map_term_frame f frame) = frame_index frame"
    by (cases frame) simp
qed (auto elim!: term_node.set_cases simp: term_node.set_sel)

text \<open>Plugging the frames of a context of \<^theory>\<open>First_Order_Terms.Subterm_and_Context\<close>
  is applying the context.\<close>

lemma apply_context_frames_of_actxt:
  "frame_context.apply_context (case_term_node f) plug (frames_of_actxt c) t = intp_actxt f c t"
  by (induction c) (simp_all add: frame_context.apply_context_def)

text \<open>The parameters of the views of terms, from the substitution of the arguments of a node.\<close>

abbreviation (input) term_view_subst :: "('subst \<Rightarrow> 't \<Rightarrow> 't) \<Rightarrow> 't \<Rightarrow> 'subst \<Rightarrow> 't" where
  "term_view_subst subst_arrow t \<sigma> \<equiv> subst_arrow \<sigma> t"


section \<open>The terms of the term nodes\<close>

text \<open>The view of the terms is the identity on terms, with the contexts of
  \<^theory>\<open>First_Order_Terms.Subterm_and_Context\<close>. Ground terms and first-order terms share it.\<close>

locale_ext term_context_view =
  sorted_free_term_context_substitution where var_sort = "const ()" and Node = "case_term_node Fun"
  for Fun :: "'f \<Rightarrow> 't list \<Rightarrow> 't"
  via registered term_node_functor: natural_framed_node_functor
begin

text \<open>A shape is a symbol with a number of arguments, all of the one sort, and every list of that
  number of arguments makes a node of the shape.\<close>

sublocale_ext constructible_node_functor where shape_sorts = "\<lambda>(_, n). replicate n ()"
  via rigid_node_functor
proof unfold_locales
  fix n :: "('f, 't) term_node"

  obtain f ts where n: "n = Node f ts"
    by (cases n)

  show "map (const ()) (node_args n) = (\<lambda>(_, n). replicate n ()) (node_shape n)"
    unfolding n
    by (simp add: list_eq_iff_nth_eq)
next
  fix sh :: "'f \<times> nat" and ts :: "'t list"
  assume ts: "map (const ()) ts = (\<lambda>(_, n). replicate n ()) sh"

  obtain f m where sh: "sh = (f, m)"
    by (cases sh)

  have "length ts = m"
    using ts
    unfolding sh
    by (auto dest: arg_cong[where f = length])

  then have "node_shape (Node f ts) = sh \<and> node_args (Node f ts) = ts"
    unfolding sh
    by simp

  then show "\<exists>n. node_shape n = sh \<and> node_args n = ts"
    by blast
qed

lemma context_subst_eq: "context.encoded_map c \<sigma> = map (map_term_frame (subst_arrow \<sigma>)) c"
  by (simp add: functor_encoding.encoded_map_def)

sublocale_ext sorted_free_term_context_view_substitution where
  view_sort = "()" and to = id and "from" = id and to_var = id and from_var = id and
  view_subst = "term_view_subst subst_arrow" and view_apply_subst = apply_subst and
  sort_vars = all_vars and context_to = actxt_of_frames and context_from = frames_of_actxt and
  view_apply_context = "intp_actxt Fun" and view_hole = "\<box>" and
  view_compose_context = "(\<circ>\<^sub>c)" and view_context_map = "fun_map map_args_actxt"
  via sorted_free_term_context_substitution
  by (unfold_locales,
      auto simp: context_fits_if_unisorted context_sort_if_unisorted apply_context_frames_of_actxt
        context_subst_eq functor_encoding.encoded_map_def)

end

text \<open>The base of the first-order terms. A term type supplies its structure, substitutions, updates
  and unifiers, the grounding of its nodes, and the ground contexts of its ground terms; the locale
  proves the grounding of the frames and of the contexts.\<close>

locale_ext term_base =
  term_context_view where Fun = Fun +
  sorted_free_term_update where var_sort = "const ()" and Node = "case_term_node Fun" +
  sorted_free_term_unification where var_sort = "const ()" and Node = "case_term_node Fun" +
  node_grounding where
    Node = "case_term_node Fun" and ground_Node = "case_term_node GFun" and
    to_ground = to_ground and from_ground = from_ground and
    node_to_ground = "map_term_node to_ground" and node_from_ground = "map_term_node from_ground" +
  ground: sorted_frame_context_view where
    Node = "case_term_node GFun" and plug = plug and term_sort = "const ()" and
    hole_sort = "const ()" and frame_sort = "const ()" and
    view_sort = "()" and to = id and "from" = id and
    context_to = actxt_of_frames and context_from = frames_of_actxt and
    view_apply_context = "intp_actxt GFun" and view_hole = "\<box>" and
    view_compose_context = "(\<circ>\<^sub>c)"
  for
    Fun :: "'f \<Rightarrow> 't list \<Rightarrow> 't" and
    GFun :: "'f \<Rightarrow> 't\<^sub>G list \<Rightarrow> 't\<^sub>G" and
    to_ground :: "'t \<Rightarrow> 't\<^sub>G" and
    from_ground :: "'t\<^sub>G \<Rightarrow> 't"
  via registered term_node_functor: rigid_node_functor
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
    "to_ground (case_term_node Fun (plug frame t)) =
      case_term_node GFun (plug (map_term_frame to_ground frame) (to_ground t))"
    for frame :: "('f, 't) term_frame" and t
    unfolding to_ground_Node
    by (cases frame) simp
qed (auto simp: term_frame.map_comp term_frame.set_map frame.is_ground_def
    intro!: term_frame.map_ident_strong intro: exI[of _ "from_ground undefined"])

sublocale_ext sorted_free_term_base where
  view_to_ground = to_ground and view_from_ground = from_ground and
  view_context_to_ground = "map_args_actxt to_ground" and
  view_context_from_ground = "map_args_actxt from_ground" and sort_less = bot
  via
    sorted_free_term_context_view_substitution,
    ground: sorted_frame_context_view,
    sorted_free_term_context_grounding
  by (unfold_locales, simp_all add: frame_context_to_ground_eq frame_context_from_ground_eq)

end

text \<open>The base of the ground terms. A ground term type supplies its structure and its substitutions,
  updates and unifiers, which do nothing; the terms are their own grounding, and so are their
  frames, their contexts and the contexts of their view.\<close>

locale term_ground_base =
  sorted_free_ground_term where
    apply_arrow = fun_apply and id_arrow = id and comp_arrow = "(\<circ>>)" and
    node_to_set = set_term_node and map_node = term_node_map and
    term_sort = "const ()" and node_sort = "const ()" and
    var_sort = "const () :: unit \<Rightarrow> unit" and Node = "case_term_node Fun"
  for Fun :: "'f \<Rightarrow> 't list \<Rightarrow> 't"
begin

sublocale_ext term_context_view
  via sorted_free_term
  by unfold_locales

sublocale_ext sorted_free_ground_term_base
  via sorted_free_ground_term, sorted_free_term_context_view
  by unfold_locales

sublocale_ext sorted_free_term_context_grounding where
  frame_to_ground = id and frame_from_ground = id and ground_Node = "case_term_node Fun" and
  ground_plug = plug and ground_term_sort = "const ()" and ground_hole_sort = "const ()"
  via sorted_free_term_context_substitution, sorted_free_term_grounding
  by unfold_locales (auto simp: is_ground_lifting.is_ground_def all_ground)

sublocale_ext sorted_free_term_base where
  ground_frame_sort = "const ()" and ground_to = id and ground_from = id and
  ground_context_to = actxt_of_frames and ground_context_from = frames_of_actxt and
  apply_ground_context = "intp_actxt Fun" and ground_hole = "\<box>" and
  compose_ground_context = "(\<circ>\<^sub>c)" and view_context_to_ground = id and
  view_context_from_ground = id and sort_less = bot
  via
    sorted_free_term_context_view_substitution,
    sorted_free_term_context_grounding,
    sorted_free_term_view_grounding,
    sorted_free_term_unification,
    sorted_free_term_update
  using frame_context_to_ground_eq frame_context_from_ground_eq
  by unfold_locales (simp_all add: frame_context_to_ground_eq frame_context_from_ground_eq)

end


section \<open>Extensions of the base\<close>

text \<open>The Knuth--Bendix order of the ground terms with a strict and total precedence and the
  coefficients 1.\<close>

locale_ext term_ground_kbo =
  term_ground_base +
  sorted_free_ground_term_base_total_kbo
  via sorted_free_ground_term_base
begin

text \<open>The order grounded along the identity, as for the grounding of the first-order terms.\<close>

sublocale_ext sorted_free_term_base_total_kbo
  via sorted_free_term_base
  by unfold_locales

end

end
