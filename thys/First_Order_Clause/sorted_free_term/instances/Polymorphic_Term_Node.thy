theory Polymorphic_Term_Node
  imports
    Term_Node
    Sorted_Free_Term.Two_Sorted_Free_Term
    Sorted_Free_Term.Sorted_Free_Term_TF1_Type_System
begin

text \<open>The nodes of the polymorphic terms are a sum: the type nodes are the nodes of the first-order
  terms (\<^theory>\<open>Sorted_Free_Term_Instances.Term_Node\<close>), and a term node has a symbol, its type
  arguments and its term arguments.\<close>

datatype (dead 'f, 'ty, 't) pterm_term_node = Term_Node 'f "'ty list" "'t list"

type_synonym ('tyf, 'f, 'ty, 't) pterm_node =
  "('tyf, 'ty) term_node + ('f, 'ty, 't) pterm_term_node"

lemma pterm_node_exhaust [case_names Type_Node Term_Node]:
  obtains g \<tau>s where "n = Inl (Node g \<tau>s)" | f \<tau>s ts where "n = Inr (Term_Node f \<tau>s ts)"
  by (metis term_node.exhaust pterm_term_node.exhaust sum.exhaust)

interpretation pterm_term_node_bifunctor: endomap_natural_bifunctor where
  bimap = map_pterm_term_node and first_to_set = set1_pterm_term_node and
  second_to_set = set2_pterm_term_node
  by
    unfold_locales
    (auto simp: pterm_term_node.set_map pterm_term_node.map_comp pterm_term_node.map_id
      intro: pterm_term_node.map_cong0)

interpretation pterm_term_node_bifunctor: finite_to_set where
  to_set = pterm_term_node_bifunctor.to_set
  by unfold_locales (auto simp: pterm_term_node_bifunctor.to_set_def)

fun pterm_term_node_shape :: "('f, 'ty, 't) pterm_term_node \<Rightarrow> 'f \<times> nat \<times> nat" where
  "pterm_term_node_shape (Term_Node f \<tau>s ts) = (f, length \<tau>s, length ts)"

fun pterm_term_node_args :: "('f, 'ty, 't) pterm_term_node \<Rightarrow> ('ty + 't) list" where
  "pterm_term_node_args (Term_Node f \<tau>s ts) = map Inl \<tau>s @ map Inr ts"

datatype pterm_sort = Type_Sort | Term_Sort

abbreviation pterm_sort_less where
  "pterm_sort_less s s' \<equiv> s = Type_Sort \<and> s' = Term_Sort"

global_interpretation pterm_sort: bipointed where first = Type_Sort and second = Term_Sort
  by unfold_locales simp

lemma to_set_Term_Node [simp]:
  "pterm_term_node_bifunctor.to_set (Term_Node f \<tau>s ts) = Inl ` set \<tau>s \<union> Inr ` set ts"
  by (simp add: pterm_term_node_bifunctor.to_set_def)

text \<open>Type arguments and term arguments live in one concatenated argument list, so the node update
  splits on the index.\<close>

fun pterm_term_node_update ::
  "('f, 'ty, 't) pterm_term_node \<Rightarrow> nat \<Rightarrow> 'ty + 't \<Rightarrow> ('f, 'ty, 't) pterm_term_node" where
  "pterm_term_node_update (Term_Node f \<tau>s ts) i (Inl \<tau>) = Term_Node f (\<tau>s[i := \<tau>]) ts"
| "pterm_term_node_update (Term_Node f \<tau>s ts) i (Inr t) = Term_Node f \<tau>s (ts[i - length \<tau>s := t])"

datatype (dead 'f, 'ty, 't) pterm_term_frame =
  Term_Type_Frame 'f "'ty list" "'ty list" "'t list" |
  Term_Frame 'f "'ty list" "'t list" "'t list"

type_synonym ('tyf, 'f, 'ty, 't) pterm_frame =
  "('tyf, 'ty) term_frame + ('f, 'ty, 't) pterm_term_frame"

lemma pterm_frame_exhaust [case_names Type_Frame Term_Type_Frame Term_Frame]:
  obtains
    g ls rs where "frame = Inl (Frame g ls rs)"
  | f ls rs ts where "frame = Inr (Term_Type_Frame f ls rs ts)"
  | f \<tau>s ls rs where "frame = Inr (Term_Frame f \<tau>s ls rs)"
  by (metis term_frame.exhaust pterm_term_frame.exhaust sum.exhaust)

fun pterm_term_plug :: "('f, 'ty, 't) pterm_term_frame \<Rightarrow> 'ty + 't \<Rightarrow> ('f, 'ty, 't) pterm_term_node"
  where
  "pterm_term_plug (Term_Type_Frame f ls rs ts) e = Term_Node f (ls @ projl e # rs) ts"
| "pterm_term_plug (Term_Frame f \<tau>s ls rs) e = Term_Node f \<tau>s (ls @ projr e # rs)"

fun pterm_term_node_frame ::
  "('f, 'ty, 't) pterm_term_node \<Rightarrow> nat \<Rightarrow> ('f, 'ty, 't) pterm_term_frame" where
  "pterm_term_node_frame (Term_Node f \<tau>s ts) i =
    (if i < length \<tau>s
     then Term_Type_Frame f (take i \<tau>s) (drop (Suc i) \<tau>s) ts
     else Term_Frame f \<tau>s (take (i - length \<tau>s) ts) (drop (Suc (i - length \<tau>s)) ts))"

fun pterm_term_frame_index :: "('f, 'ty, 't) pterm_term_frame \<Rightarrow> nat" where
  "pterm_term_frame_index (Term_Type_Frame f ls rs ts) = length ls"
| "pterm_term_frame_index (Term_Frame f \<tau>s ls rs) = length \<tau>s + length ls"

fun pterm_term_hole_sort :: "('f, 'ty, 't) pterm_term_frame \<Rightarrow> pterm_sort" where
  "pterm_term_hole_sort (Term_Type_Frame f ls rs ts) = Type_Sort"
| "pterm_term_hole_sort (Term_Frame f \<tau>s ls rs) = Term_Sort"

interpretation pterm_term_frame_bifunctor: endomap_natural_bifunctor where
  bimap = map_pterm_term_frame and first_to_set = set1_pterm_term_frame and
  second_to_set = set2_pterm_term_frame
  by
    unfold_locales
    (auto simp: pterm_term_frame.set_map pterm_term_frame.map_comp pterm_term_frame.map_id
      intro: pterm_term_frame.map_cong0)

interpretation pterm_term_frame_bifunctor: finite_to_set where
  to_set = pterm_term_frame_bifunctor.to_set
  by unfold_locales (auto simp: pterm_term_frame_bifunctor.to_set_def)

interpretation pterm_term_frame_bifunctor: nonempty_to_set where
  to_set = pterm_term_frame_bifunctor.to_set
proof unfold_locales
  fix e :: "'ty + 't"

  show "\<exists>frame. e \<in> pterm_term_frame_bifunctor.to_set frame"
  proof (cases e)
    case (Inl \<tau>)

    then show ?thesis
      by
        (intro exI[of _ "Term_Type_Frame undefined [\<tau>] [] []"])
        (simp add: pterm_term_frame_bifunctor.to_set_def)
  next
    case (Inr t)

    then show ?thesis
      by
        (intro exI[of _ "Term_Frame undefined [] [t] []"])
        (simp add: pterm_term_frame_bifunctor.to_set_def)
  qed
qed

text \<open>The term nodes with their frames are a framed node functor, as in \<open>Term_Node\<close>.\<close>

interpretation pterm_term_node: natural_framed_node_functor where
  apply_arrow = endomap_pair.apply and
  id_arrow = endomap_pair.id and comp_arrow = endomap_pair.comp and
  node_to_set = pterm_term_node_bifunctor.to_set and map_node = pterm_term_node_bifunctor.map and
  term_sort = pterm_sort.sort and node_sort = "const Term_Sort" and
  node_shape = pterm_term_node_shape and node_args = pterm_term_node_args and
  node_update = pterm_term_node_update and plug = pterm_term_plug and
  node_frame = pterm_term_node_frame and frame_index = pterm_term_frame_index and
  hole_sort = pterm_term_hole_sort and frame_sort = "const Term_Sort" and
  frame_to_set = pterm_term_frame_bifunctor.to_set and map_frame = pterm_term_frame_bifunctor.map
proof unfold_locales
  fix n m :: "('f, 'ty, 't) pterm_term_node" and a i and e :: "'ty + 't"

  show
    "pterm_term_node_bifunctor.to_set n = set (pterm_term_node_args n)"
    "n = m \<longleftrightarrow> pterm_term_node_shape n = pterm_term_node_shape m \<and>
      pterm_term_node_args n = pterm_term_node_args m"
    "pterm_term_node_shape (pterm_term_node_bifunctor.map n a) = pterm_term_node_shape n"
    "pterm_term_node_args (pterm_term_node_bifunctor.map n a) =
      map (\<lambda>e. endomap_pair.apply e a) (pterm_term_node_args n)"
    by (cases n; cases m; auto simp: pterm_term_node_bifunctor.map_def
        endomap_pair.apply_def endomap_pair.arrow_def)+

  show
    "length (pterm_term_node_args n) = length (pterm_term_node_args m)"
    "i < length (pterm_term_node_args n) \<Longrightarrow>
      pterm_sort.sort (pterm_term_node_args n ! i) = pterm_sort.sort (pterm_term_node_args m ! i)"
    if "pterm_term_node_shape n = pterm_term_node_shape m"
    using that
    by (cases n; cases m; auto simp: nth_append)+

  show "pterm_term_node_shape (pterm_term_node_update n i e) = pterm_term_node_shape n"
    by (cases n; cases e) simp_all

  show
    "pterm_term_node_args (pterm_term_node_update n i e) = (pterm_term_node_args n)[i := e]"
    "pterm_term_plug (pterm_term_node_frame n i) e = pterm_term_node_update n i e"
    if "i < length (pterm_term_node_args n)"
      "pterm_sort.sort e = pterm_sort.sort (pterm_term_node_args n ! i)"
    using that
    by (cases n; cases e;
        auto simp:
          nth_append map_update list_update_append upd_conv_take_nth_drop split: if_splits)+

  show
    "pterm_term_frame_index (pterm_term_node_frame n i) = i"
    "pterm_term_hole_sort (pterm_term_node_frame n i) =
      pterm_sort.sort (pterm_term_node_args n ! i)"
    if "i < length (pterm_term_node_args n)"
    using that
    by (cases n; auto simp: nth_append)+
next
  fix frame :: "('f, 'ty, 't) pterm_term_frame" and e :: "'ty + 't" and a

  show
    "pterm_term_frame_index frame < length (pterm_term_node_args (pterm_term_plug frame e))"
    "pterm_term_node_frame (pterm_term_plug frame e) (pterm_term_frame_index frame) = frame"
    "pterm_term_hole_sort (pterm_term_frame_bifunctor.map frame a) = pterm_term_hole_sort frame"
    "pterm_term_frame_index (pterm_term_frame_bifunctor.map frame a) = pterm_term_frame_index frame"
    by (cases frame; auto simp: pterm_term_frame_bifunctor.map_def)+

  show
    "pterm_term_node_bifunctor.map (pterm_term_plug frame e) a =
      pterm_term_plug (pterm_term_frame_bifunctor.map frame a)
        (endomap_pair.apply e a)"
    "pterm_term_node_bifunctor.to_set (pterm_term_plug frame e) =
      insert e (pterm_term_frame_bifunctor.to_set frame)"
    if "pterm_sort.sort e = pterm_term_hole_sort frame"
    using that
    by (cases frame; cases e;
        simp add: pterm_term_node_bifunctor.map_def pterm_term_frame_bifunctor.map_def
          endomap_pair.apply_def endomap_pair.arrow_def
          pterm_term_frame_bifunctor.to_set_def)+
qed simp_all

text \<open>The nodes of the polymorphic terms are the sum of the type nodes and the term nodes.\<close>

interpretation pterm_node: two_sorted_natural_framed_node_functor where
  first = Type_Sort and second = Term_Sort and left_node_to_set = set_term_node and
  left_map_node = term_node_map and left_node_shape = node_shape and left_node_args = node_args and
  left_node_update = node_update and left_plug = plug and left_node_frame = node_frame and
  left_frame_index = frame_index and left_frame_to_set = set_term_frame and
  left_map_frame = term_frame_map and right_bimap = map_pterm_term_node and
  right_first_to_set = set1_pterm_term_node and right_second_to_set = set2_pterm_term_node and
  right_node_shape = pterm_term_node_shape and right_node_args = pterm_term_node_args and
  right_node_update = pterm_term_node_update and right_plug = pterm_term_plug and
  right_node_frame = pterm_term_node_frame and right_frame_index = pterm_term_frame_index and
  right_hole_sort = pterm_term_hole_sort and
  right_frame_to_set = pterm_term_frame_bifunctor.to_set and
  right_map_frame = pterm_term_frame_bifunctor.map
  by unfold_locales

lemma pterm_node_to_set_map:
  "pterm_node.to_set (map_sum (map_term_node f) (map_pterm_term_node f g) n) =
    map_sum f g ` pterm_node.to_set n"
  by (cases n)
    (simp_all add: pterm_term_node_bifunctor.to_set_def pterm_term_node.set_map term_node.set_map
      image_Un image_image)

locale pterm_frame_context =
  sorted_free_term_context where
    apply_arrow = endomap_pair.apply and
    id_arrow = endomap_pair.id and comp_arrow = endomap_pair.comp and
    node_to_set = pterm_node.to_set and map_node = pterm_node.map and
    term_sort = pterm_sort.sort and node_sort = pterm_sort.sort and
    node_shape = pterm_node.node_shape and node_args = pterm_node.node_args and
    node_update = pterm_node.node_update and
    plug = "pterm_node.plug :: ('tyf, 'f, 'ty, 't) pterm_frame \<Rightarrow> _" and
    node_frame = pterm_node.node_frame and frame_index = pterm_node.frame_index and
    hole_sort = pterm_node.hole_sort and frame_sort = pterm_sort.sort
begin

sublocale_ext stratified_free_term_context where sort_less = pterm_sort_less
  via sorted_free_term_context
proof unfold_locales

  show "transp pterm_sort_less"
    by (rule transpI) simp
next

  show "asymp pterm_sort_less"
    by (rule asympI) simp
next
  fix frame :: "('tyf, 'f, 'ty, 't) pterm_frame"

  show "pterm_sort_less\<^sup>=\<^sup>= (pterm_node.hole_sort frame) (pterm_sort.sort frame)"
    by (cases frame rule: pterm_frame_exhaust) auto
qed

lemma term_frame_iff:
  "pterm_node.hole_sort frame = Term_Sort \<and> pterm_sort.sort frame = Term_Sort \<longleftrightarrow>
    (\<exists>g \<tau>s ls rs. frame = Inr (Term_Frame g \<tau>s ls rs))"
  by (cases frame) (auto elim: pterm_term_hole_sort.elims)

lemma type_frame_iff:
  "pterm_node.hole_sort frame = Type_Sort \<and> pterm_sort.sort frame = Type_Sort \<longleftrightarrow>
    (\<exists>g ls rs. frame = Inl (Frame g ls rs))"
  by (cases frame) (simp_all, metis term_frame.exhaust)

lemma term_view_context_iff:
  "context_fits c Term_Sort \<and> context_sort c Term_Sort = Term_Sort \<longleftrightarrow>
    (\<forall>f \<in> set c. \<exists>g \<tau>s ls rs. f = Inr (Term_Frame g \<tau>s ls rs))"
  unfolding sort_context_iff_frames[where c = c and s = Term_Sort] term_frame_iff ..

text \<open>The contexts from types to types are the lists of type frames.\<close>

lemma type_view_context_iff:
  "context_fits c Type_Sort \<and> context_sort c Type_Sort = Type_Sort \<longleftrightarrow>
    (\<forall>f \<in> set c. \<exists>g ls rs. f = Inl (Frame g ls rs))"
  unfolding sort_context_iff_frames[where c = c and s = Type_Sort] type_frame_iff ..

end

fun term_frame_of_pterm_frame ::
  "('tyf, 'f, 'ty, 't) pterm_frame \<Rightarrow> ('f \<times> 'ty list, 't) term_frame" where
  "term_frame_of_pterm_frame (Inr (Term_Frame f \<tau>s ls rs)) = Frame (f, \<tau>s) ls rs"
| "term_frame_of_pterm_frame _ = undefined"

fun pterm_frame_of_term_frame ::
  "('f \<times> 'ty list, 't) term_frame \<Rightarrow> ('tyf, 'f, 'ty, 't) pterm_frame" where
  "pterm_frame_of_term_frame (Frame (f, \<tau>s) ls rs) = Inr (Term_Frame f \<tau>s ls rs)"

interpretation term_frame_view: view where
  to = term_frame_of_pterm_frame and "from" = pterm_frame_of_term_frame and
  is_viewable = "\<lambda>frame. \<exists>g \<tau>s ls rs. frame = Inr (Term_Frame g \<tau>s ls rs)"
proof unfold_locales

  show
    "term_frame_of_pterm_frame (pterm_frame_of_term_frame F) = F"
    "\<exists>g \<tau>s ls rs. pterm_frame_of_term_frame F = Inr (Term_Frame g \<tau>s ls rs)"
    for F :: "('f \<times> 'ty list, 't) term_frame"
    by (cases F rule: pterm_frame_of_term_frame.cases, simp_all)+
qed auto

definition actxt_of_pterm_frames where
  "actxt_of_pterm_frames c = actxt_of_frames (map term_frame_of_pterm_frame c)"

definition pterm_frames_of_actxt where
  "pterm_frames_of_actxt c = map pterm_frame_of_term_frame (frames_of_actxt c)"

definition actxt_of_ptype_frames where
  "actxt_of_ptype_frames c = actxt_of_frames (map projl c)"

definition ptype_frames_of_actxt where
  "ptype_frames_of_actxt c = map Inl (frames_of_actxt c)"

abbreviation pnode_expr ::
  "('tyf \<Rightarrow> 'ty list \<Rightarrow> 'ty) \<Rightarrow> ('f \<Rightarrow> 'ty list \<Rightarrow> 't list \<Rightarrow> 't) \<Rightarrow>
    ('tyf, 'f, 'ty, 't) pterm_node \<Rightarrow> 'ty + 't" where
  "pnode_expr TFun PFun \<equiv> map_sum (case_term_node TFun) (case_pterm_term_node PFun)"

lemma apply_context_pterm_frames_of_actxt:
  "frame_context.apply_context (pnode_expr TFun PFun) pterm_node.plug
    (pterm_frames_of_actxt c) (Inr t) =
    Inr (intp_actxt (case_prod PFun) c t)"
proof (induction c)
  case Hole

  show ?case
    by (simp add: pterm_frames_of_actxt_def frame_context.apply_context_def)
next
  case (More f ss c ts)

  then show ?case
    by (cases f) (simp add: pterm_frames_of_actxt_def frame_context.apply_context_def)
qed

lemma apply_context_ptype_frames_of_actxt:
  "frame_context.apply_context (pnode_expr TFun PFun) pterm_node.plug
    (ptype_frames_of_actxt c) (Inl \<tau>) =
    Inl (intp_actxt TFun c \<tau>)"
  by (induction c) (simp_all add: ptype_frames_of_actxt_def frame_context.apply_context_def)

lemma pterm_frames_of_actxt_map:
  "pterm_frames_of_actxt (map_actxt (apsnd (map f)) g c) =
    map (map_sum (map_term_frame f) (map_pterm_term_frame f g)) (pterm_frames_of_actxt c)"
  by (induction c) (auto simp: pterm_frames_of_actxt_def)

lemma ptype_frames_of_actxt_map:
  "ptype_frames_of_actxt (map_args_actxt f c) =
    map (map_sum (map_term_frame f) (map_pterm_term_frame f g)) (ptype_frames_of_actxt c)"
  by (induction c) (simp_all add: ptype_frames_of_actxt_def)

text \<open>The parameters of the views on the terms and on the types.\<close>

abbreviation (input) pterm_view_subst where
  "pterm_view_subst subst_arrow t \<sigma> \<equiv> snd (subst_arrow \<sigma>) t"

abbreviation (input) ptype_view_subst where
  "ptype_view_subst subst_arrow \<tau> \<sigma> \<equiv> fst (subst_arrow \<sigma>) \<tau>"

abbreviation (input) pterm_view_apply_subst where
  "pterm_view_apply_subst apply_subst x \<sigma> \<equiv> projr (apply_subst (Inr x) \<sigma>)"

abbreviation (input) ptype_view_apply_subst where
  "ptype_view_apply_subst apply_subst a \<sigma> \<equiv> projl (apply_subst (Inl a) \<sigma>)"

abbreviation (input) pterm_sort_vars where
  "pterm_sort_vars vars t \<equiv> projr ` vars Term_Sort (Inr t)"

abbreviation (input) ptype_sort_vars where
  "ptype_sort_vars vars \<tau> \<equiv> projl ` vars Type_Sort (Inl \<tau>)"

abbreviation (input) pterm_view_context_map where
  "pterm_view_context_map c \<phi> \<equiv> map_actxt (apsnd (map (fst \<phi>))) (snd \<phi>) c"

locale_ext pterm_context_view =
  pterm_frame_context where var_sort = pterm_sort.sort and Node = "pnode_expr TFun PFun" +
  sorted_free_term_context_substitution where
    frame_to_set = pterm_node.frame_to_set and map_frame = pterm_node.map_frame
  for
    TFun :: "'tyf \<Rightarrow> 'ty list \<Rightarrow> 'ty" and
    PFun :: "'f \<Rightarrow> 'ty list \<Rightarrow> 't list \<Rightarrow> 't"
  via sorted_free_term_context
begin

lemma map_frame_eq:
  "pterm_node.map_frame f \<phi> =
    map_sum (map_term_frame (fst \<phi>)) (map_pterm_term_frame (fst \<phi>) (snd \<phi>)) f"
  by (cases f) (simp_all add: pterm_term_frame_bifunctor.map_def)

lemma context_subst_eq:
  "context.encoded_map c \<sigma> =
    map (map_sum (map_term_frame (fst (subst_arrow \<sigma>)))
      (map_pterm_term_frame (fst (subst_arrow \<sigma>)) (snd (subst_arrow \<sigma>)))) c"
  by (simp add: functor_encoding.encoded_map_def map_frame_eq)

sublocale_ext sorted_free_term_context_view_substitution where
  view_sort = Term_Sort and "from" = Inr and to = projr and from_var = Inr and to_var = projr and
  view_subst = "pterm_view_subst subst_arrow" and
  view_apply_subst = "pterm_view_apply_subst apply_subst" and
  sort_vars = "pterm_sort_vars vars" and
  context_to = actxt_of_pterm_frames and context_from = pterm_frames_of_actxt and
  view_apply_context = "intp_actxt (case_prod PFun)" and view_hole = "\<box>" and
  view_compose_context = "(\<circ>\<^sub>c)" and
  view_context_map = pterm_view_context_map
  via sorted_free_term_context_substitution
proof unfold_locales
  fix x \<sigma>
  assume "\<exists>t. all_vars (Inr t) \<noteq> {}"

  then have vars_exist
    using exists_nonground_iff_vars_exist
    by blast

  then show "Inr (projr (Inr x \<cdot>v \<sigma>)) = Inr x \<cdot>v \<sigma>"
    by (intro pterm_sort.right_view.from_to) (simp add: apply_subst.sort_apply_subst)
next

  show
    "pterm_frames_of_actxt (pterm_view_context_map c \<phi>) =
      map (\<lambda>frame. pterm_node.map_frame frame (id \<phi>)) (pterm_frames_of_actxt c)"
    for c :: "('f \<times> 'ty list, 't) actxt" and \<phi>
    by (simp add: pterm_frames_of_actxt_map map_frame_eq)
next

  show "Inr (intp_actxt (case_prod PFun) c t) = apply_context (pterm_frames_of_actxt c) (Inr t)"
    for c t
    by (rule apply_context_pterm_frames_of_actxt[symmetric])
qed (auto simp: term_view_context_iff actxt_of_pterm_frames_def pterm_frames_of_actxt_def
    endomap_pair.apply_def endomap_pair.arrow_def intro!: map_idI)

end

locale_ext pterm_node_grounding =
  sorted_free_term_functions where
    term_sort = pterm_sort.sort and var_sort = pterm_sort.sort and Node = Node +
  node_grounding where
    Node = Node and
    to_ground = "map_sum type_to_ground term_to_ground" and
    from_ground = "map_sum type_from_ground term_from_ground" and
    node_to_ground =
      "map_sum (map_term_node type_to_ground) (map_pterm_term_node type_to_ground term_to_ground)"
    and
    node_from_ground =
      "map_sum (map_term_node type_from_ground)
        (map_pterm_term_node type_from_ground term_from_ground)"
  for
    Node :: "('tyf, 'f, 'ty, 't) pterm_node \<Rightarrow> 'ty + 't" and
    type_to_ground :: "'ty \<Rightarrow> 'ty\<^sub>G" and
    term_to_ground :: "'t \<Rightarrow> 't\<^sub>G" and
    type_from_ground :: "'ty\<^sub>G \<Rightarrow> 'ty" and
    term_from_ground :: "'t\<^sub>G \<Rightarrow> 't"
  via registered pterm_node: sorted_node_functor
begin

sublocale_ext sorted_free_term_node_grounding where ground_node_to_set = pterm_node.to_set
  via sorted_free_term_functions, node_grounding
proof unfold_locales

  show
    "pterm_node.to_set
      (map_sum (map_term_node type_to_ground)
        (map_pterm_term_node type_to_ground term_to_ground) n) =
      map_sum type_to_ground term_to_ground ` pterm_node.to_set n" and
    "pterm_node.to_set
      (map_sum (map_term_node type_from_ground)
        (map_pterm_term_node type_from_ground term_from_ground) n\<^sub>G) =
      map_sum type_from_ground term_from_ground ` pterm_node.to_set n\<^sub>G"
    for n :: "('tyf, 'f, 'ty, 't) pterm_node" and n\<^sub>G :: "('tyf, 'f, 'ty\<^sub>G, 't\<^sub>G) pterm_node"
    by (simp_all add: pterm_node_to_set_map)
next

  show
    "map_sum (map_term_node type_from_ground)
      (map_pterm_term_node type_from_ground term_from_ground)
      (map_sum (map_term_node type_to_ground)
        (map_pterm_term_node type_to_ground term_to_ground) n) = n"
    if "\<And>e. e \<in> pterm_node.to_set n \<Longrightarrow>
      map_sum type_from_ground term_from_ground (map_sum type_to_ground term_to_ground e) = e"
    for n :: "('tyf, 'f, 'ty, 't) pterm_node"
    using that[of "Inl _"] that[of "Inr _"]
    by (cases n rule: pterm_node_exhaust) (auto intro: map_idI)
next

  show
    "map_sum (map_term_node type_to_ground) (map_pterm_term_node type_to_ground term_to_ground)
      (map_sum (map_term_node type_from_ground)
        (map_pterm_term_node type_from_ground term_from_ground) n\<^sub>G) = n\<^sub>G"
    if "\<And>e\<^sub>G. e\<^sub>G \<in> pterm_node.to_set n\<^sub>G \<Longrightarrow>
      map_sum type_to_ground term_to_ground (map_sum type_from_ground term_from_ground e\<^sub>G) = e\<^sub>G"
    for n\<^sub>G :: "('tyf, 'f, 'ty\<^sub>G, 't\<^sub>G) pterm_node"
    using that[of "Inl _"] that[of "Inr _"]
    by (cases n\<^sub>G rule: pterm_node_exhaust) (auto intro: map_idI)
qed

sublocale type_view.ground: view where
  to = type_to_ground and "from" = type_from_ground and is_viewable = "\<lambda>\<tau>. is_ground (Inl \<tau>)"
proof unfold_locales

  show "type_to_ground (type_from_ground \<tau>\<^sub>G) = \<tau>\<^sub>G" for \<tau>\<^sub>G
    using to_from[of "Inl \<tau>\<^sub>G"]
    by simp
next

  show "type_from_ground (type_to_ground \<tau>) = \<tau>" if "is_ground (Inl \<tau>)" for \<tau>
    using from_to[OF that]
    by simp
qed (use from_is_viewable[of "Inl _"] in simp_all)

sublocale term_view.ground: view where
  to = term_to_ground and "from" = term_from_ground and is_viewable = "\<lambda>t. is_ground (Inr t)"
proof unfold_locales

  show "term_to_ground (term_from_ground t\<^sub>G) = t\<^sub>G" for t\<^sub>G
    using to_from[of "Inr t\<^sub>G"]
    by simp
next

  show "term_from_ground (term_to_ground t) = t" if "is_ground (Inr t)" for t
    using from_to[OF that]
    by simp
qed (use from_is_viewable[of "Inr _"] in simp_all)

sublocale generic_sorted_exists_ground where is_ground = is_ground and expr_sort = pterm_sort.sort
proof unfold_locales

  show "\<exists>e. pterm_sort.sort e = s \<and> is_ground e" for s
    by (cases s)
      (auto intro: exI[of _ "Inl (type_from_ground undefined)"]
        exI[of _ "Inr (term_from_ground undefined)"])
qed

sublocale plug_grounding where
  plug = pterm_node.plug and term_sort = pterm_sort.sort and hole_sort = pterm_node.hole_sort and
  to_ground = "map_sum type_to_ground term_to_ground" and
  frame_to_ground =
    "map_sum (map_term_frame type_to_ground)
      (map_pterm_term_frame type_to_ground term_to_ground)" and
  ground_plug = pterm_node.plug and
  ground_term_sort = pterm_sort.sort and ground_hole_sort = pterm_node.hole_sort
proof unfold_locales
  fix frame :: "('tyf, 'f, 'ty, 't) pterm_frame" and e :: "'ty + 't"
  assume e: "pterm_sort.sort e = pterm_node.hole_sort frame"

  show
    "map_sum type_to_ground term_to_ground (Node (pterm_node.plug frame e)) =
      ground_Node
        (pterm_node.plug
          (map_sum (map_term_frame type_to_ground)
            (map_pterm_term_frame type_to_ground term_to_ground) frame)
          (map_sum type_to_ground term_to_ground e))"
    using e
    unfolding to_ground_Node
    by (cases frame rule: pterm_frame_exhaust; cases e) simp_all
next
  fix e :: "'ty + 't"

  show "pterm_sort.sort (map_sum type_to_ground term_to_ground e) = pterm_sort.sort e"
    by (cases e) simp_all
next
  fix frame :: "('tyf, 'f, 'ty, 't) pterm_frame"

  show
    "pterm_node.hole_sort
      (map_sum (map_term_frame type_to_ground)
        (map_pterm_term_frame type_to_ground term_to_ground) frame) =
      pterm_node.hole_sort frame"
    by (cases frame rule: pterm_frame_exhaust) simp_all
qed

sublocale frame: view where
  to =
    "map_sum (map_term_frame type_to_ground) (map_pterm_term_frame type_to_ground term_to_ground) ::
      ('tyf, 'f, 'ty, 't) pterm_frame \<Rightarrow> ('tyf, 'f, 'ty\<^sub>G, 't\<^sub>G) pterm_frame" and
  "from" =
    "map_sum (map_term_frame type_from_ground)
      (map_pterm_term_frame type_from_ground term_from_ground)" and
  is_viewable = "is_ground_lifting.is_ground pterm_node.frame_to_set is_ground"
proof unfold_locales
  fix
    frame :: "('tyf, 'f, 'ty, 't) pterm_frame" and
    frame\<^sub>G :: "('tyf, 'f, 'ty\<^sub>G, 't\<^sub>G) pterm_frame"

  show
    "is_ground_lifting.is_ground pterm_node.frame_to_set is_ground
      (map_sum (map_term_frame type_from_ground)
        (map_pterm_term_frame type_from_ground term_from_ground) frame\<^sub>G)"
    by (cases frame\<^sub>G)
      (auto simp: is_ground_lifting.is_ground_def term_frame.set_map pterm_term_frame.set_map
        pterm_term_frame_bifunctor.to_set_def)

  show
    "map_sum (map_term_frame type_from_ground)
      (map_pterm_term_frame type_from_ground term_from_ground)
      (map_sum (map_term_frame type_to_ground)
        (map_pterm_term_frame type_to_ground term_to_ground) frame) =
      frame"
    if "is_ground_lifting.is_ground pterm_node.frame_to_set is_ground frame"
    using that
    by (cases frame)
      (auto simp: is_ground_lifting.is_ground_def term_frame.map_comp pterm_term_frame.map_comp
        pterm_term_frame_bifunctor.to_set_def
        intro!: term_frame.map_ident_strong pterm_term_frame.map_ident_strong)
qed (simp add: sum.map_comp o_def term_frame.map_comp pterm_term_frame.map_comp)

sublocale term_view: view_grounding where
  "from" = Inr and to_ground = "map_sum type_to_ground term_to_ground" and
  view_to_ground = term_to_ground and ground_from = Inr
  by unfold_locales simp

sublocale type_view: view_grounding where
  "from" = Inl and to_ground = "map_sum type_to_ground term_to_ground" and
  view_to_ground = type_to_ground and ground_from = Inl
  by unfold_locales simp

end


section \<open>The terms of the polymorphic term nodes\<close>

text \<open>The base of the polymorphic terms, as in \<open>Term_Node\<close>, with the terms as the view. The types
  are a second view, with their grounding only.\<close>

locale_ext pterm_base =
  pterm_context_view where TFun = TFun and PFun = PFun +
  sorted_free_term_update where var_sort = pterm_sort.sort and Node = "pnode_expr TFun PFun" +
  sorted_free_term_unification where var_sort = pterm_sort.sort and Node = "pnode_expr TFun PFun" +
  pterm_node_grounding where
    Node = "pnode_expr TFun PFun" and ground_Node = "pnode_expr TGFun PGFun" and
    type_to_ground = type_to_ground and term_to_ground = term_to_ground and
    type_from_ground = type_from_ground and term_from_ground = term_from_ground +
  ground: sorted_frame_context_view where
    Node = "pnode_expr TGFun PGFun" and plug = pterm_node.plug and
    term_sort = pterm_sort.sort and hole_sort = pterm_node.hole_sort and
    frame_sort = pterm_sort.sort and
    view_sort = Term_Sort and to = projr and "from" = Inr and
    context_to = actxt_of_pterm_frames and context_from = pterm_frames_of_actxt and
    view_apply_context = "intp_actxt (case_prod PGFun)" and view_hole = "\<box>" and
    view_compose_context = "(\<circ>\<^sub>c)"
  for
    TFun :: "'tyf \<Rightarrow> 'ty list \<Rightarrow> 'ty" and
    PFun :: "'f \<Rightarrow> 'ty list \<Rightarrow> 't list \<Rightarrow> 't" and
    TGFun :: "'tyf \<Rightarrow> 'ty\<^sub>G list \<Rightarrow> 'ty\<^sub>G" and
    PGFun :: "'f \<Rightarrow> 'ty\<^sub>G list \<Rightarrow> 't\<^sub>G list \<Rightarrow> 't\<^sub>G" and
    type_to_ground :: "'ty \<Rightarrow> 'ty\<^sub>G" and
    term_to_ground :: "'t \<Rightarrow> 't\<^sub>G" and
    type_from_ground :: "'ty\<^sub>G \<Rightarrow> 'ty" and
    term_from_ground :: "'t\<^sub>G \<Rightarrow> 't"
  via registered pterm_node: rigid_node_functor
begin

sublocale_ext sorted_free_term_context_grounding
  via sorted_free_term_context_substitution, plug_grounding, frame: view, view
  by unfold_locales

sublocale_ext sorted_free_term_base where
  view_to_ground = term_to_ground and view_from_ground = term_from_ground and
  view_context_to_ground = "map_actxt (apsnd (map type_to_ground)) term_to_ground" and
  view_context_from_ground = "map_actxt (apsnd (map type_from_ground)) term_from_ground"
  via
    sorted_free_term_context_view_substitution,
    sorted_free_term_context_grounding,
    ground: sorted_frame_context_view,
    stratified_free_term_context
  by (unfold_locales, simp_all add: frame_context_to_ground_eq frame_context_from_ground_eq
      pterm_frames_of_actxt_map)

text \<open>A shape fixes the sorts of its arguments: a type node has type arguments, a term node its type
  arguments and then its term arguments.\<close>

sublocale_ext constructible_node_functor where
  shape_sorts =
    "case_sum (\<lambda>(_, n). replicate n Type_Sort)
      (\<lambda>(_, m, n). replicate m Type_Sort @ replicate n Term_Sort)"
  via rigid_node_functor
proof unfold_locales
  fix n :: "('tyf, 'f, 'ty, 't) pterm_node"

  show
    "map pterm_sort.sort (pterm_node.node_args n) =
      (case pterm_node.node_shape n of
        Inl (_, n) \<Rightarrow> replicate n Type_Sort
      | Inr (_, m, n) \<Rightarrow> replicate m Type_Sort @ replicate n Term_Sort)"
  proof (cases n rule: pterm_node_exhaust)
    case (Type_Node g \<tau>s)

    then show ?thesis
      by (simp add: comp_def map_replicate_const)
  next
    case (Term_Node f \<tau>s ts)

    then show ?thesis
      by (simp add: comp_def map_replicate_const)
  qed
next
  fix sh :: "('tyf \<times> nat) + ('f \<times> nat \<times> nat)" and ts :: "('ty + 't) list"
  assume ts:
    "map pterm_sort.sort ts =
      (case sh of
        Inl (_, n) \<Rightarrow> replicate n Type_Sort
      | Inr (_, m, n) \<Rightarrow> replicate m Type_Sort @ replicate n Term_Sort)"

  text \<open>The arguments of the type sort are types, those of the term sort terms.\<close>

  have types: "map Inl (map projl us) = us"
    if "map pterm_sort.sort us = replicate (length us) Type_Sort" for us :: "('ty + 't) list"
    using that
  proof (induction us)
    case Nil

    then show ?case
      by simp
  next
    case (Cons u us)

    show ?case
    proof (cases u)
      case (Inl a)

      then show ?thesis
        using Cons
        by simp
    next
      case (Inr b)

      then show ?thesis
        using Cons
        by simp
    qed
  qed

  have terms: "map Inr (map projr us) = us"
    if "map pterm_sort.sort us = replicate (length us) Term_Sort" for us :: "('ty + 't) list"
    using that
  proof (induction us)
    case Nil

    then show ?case
      by simp
  next
    case (Cons u us)

    show ?case
    proof (cases u)
      case (Inl a)

      then show ?thesis
        using Cons
        by simp
    next
      case (Inr b)

      then show ?thesis
        using Cons
        by simp
    qed
  qed

  show "\<exists>n. pterm_node.node_shape n = sh \<and> pterm_node.node_args n = ts"
  proof (cases sh)
    case (Inl sh')

    obtain g k where sh: "sh = Inl (g, k)"
      using Inl
      by (cases sh') simp

    have ts': "map pterm_sort.sort ts = replicate k Type_Sort"
      using ts
      unfolding sh
      by simp

    then have "length ts = k"
      by (auto dest: arg_cong[where f = length])

    then have
      "pterm_node.node_shape (Inl (Node g (map projl ts))) = sh \<and>
        pterm_node.node_args (Inl (Node g (map projl ts))) = ts"
      using types[of ts] ts'
      unfolding sh
      by auto

    then show ?thesis
      by blast
  next
    case (Inr sh')

    obtain f m k where sh: "sh = Inr (f, m, k)"
      using Inr
      by (cases sh' rule: prod_cases3) simp

    have ts': "map pterm_sort.sort ts = replicate m Type_Sort @ replicate k Term_Sort"
      using ts
      unfolding sh
      by simp

    then have length: "length ts = m + k"
      by (auto dest: arg_cong[where f = length])

    have take: "map pterm_sort.sort (take m ts) = replicate (length (take m ts)) Type_Sort"
      using arg_cong[OF ts', of "take m"] length
      by (auto simp: take_map[symmetric])

    have drop: "map pterm_sort.sort (drop m ts) = replicate (length (drop m ts)) Term_Sort"
      using arg_cong[OF ts', of "drop m"] length
      by (simp add: drop_map[symmetric])

    define n :: "('tyf, 'f, 'ty, 't) pterm_node" where
      "n = Inr (Term_Node f (map projl (take m ts)) (map projr (drop m ts)))"

    have "pterm_node.node_shape n = sh"
      using length
      unfolding n_def sh
      by simp

    moreover have "pterm_node.node_args n = ts"
      using types[OF take] terms[OF drop]
      unfolding n_def
      by simp

    ultimately show ?thesis
      by blast
  qed
qed

text \<open>The sort of the terms is maximal, so a term variable occurs only in terms.\<close>

sublocale_ext stratified_free_term_context_view
  via sorted_free_term_context_view, stratified_free_term_context
  by unfold_locales simp

sublocale_ext ptype: sorted_free_term_view_grounding where
  view_sort = Type_Sort and to = projl and "from" = Inl and to_var = projl and from_var = Inl and
  view_subst = "ptype_view_subst subst_arrow" and
  view_apply_subst = "ptype_view_apply_subst apply_subst" and
  sort_vars = "ptype_sort_vars vars" and
  view_to_ground = type_to_ground and view_from_ground = type_from_ground
  via sorted_free_term_grounding
proof unfold_locales
  fix a \<sigma>
  assume "\<exists>\<tau>. all_vars (Inl \<tau>) \<noteq> {}"

  then have vars_exist
    using exists_nonground_iff_vars_exist
    by blast

  then show "Inl (projl (apply_subst (Inl a) \<sigma>)) = apply_subst (Inl a) \<sigma>"
    by (intro pterm_sort.left_view.from_to) (simp add: apply_subst.sort_apply_subst)
qed (auto simp: endomap_pair.apply_def endomap_pair.arrow_def)

end

text \<open>The base of the ground polymorphic terms, as for the ground terms in \<open>Term_Node\<close>.\<close>

locale pterm_ground_base =
  sorted_free_ground_term where
    apply_arrow = endomap_pair.apply and id_arrow = endomap_pair.id and
    comp_arrow = endomap_pair.comp and node_to_set = pterm_node.to_set and
    map_node = pterm_node.map and term_sort = pterm_sort.sort and
    node_sort = pterm_sort.sort and
    var_sort = "pterm_sort.sort :: unit + unit \<Rightarrow> pterm_sort" and
    Node = "pnode_expr TFun PFun"
  for
    TFun :: "'tyf \<Rightarrow> 'ty list \<Rightarrow> 'ty" and
    PFun :: "'f \<Rightarrow> 'ty list \<Rightarrow> 't list \<Rightarrow> 't"
begin

sublocale_ext pterm_context_view
  via sorted_free_term
  by unfold_locales

sublocale_ext sorted_free_ground_term_base
  via sorted_free_ground_term, sorted_free_term_context_view
  by unfold_locales

end


section \<open>Extensions of the base\<close>

text \<open>The typed extensions of the base from \<^theory>\<open>Sorted_Free_Term.Sorted_Free_Term_Base\<close>. They prove
  that contexts bind no type parameter: the parameters of a declaration are type variables, and the
  hole of a context is a term.\<close>

text \<open>The terms are typed by types, the types by constants.\<close>

fun pterm_type_sort :: "pterm_sort \<Rightarrow> pterm_sort option" where
  "pterm_type_sort Type_Sort = None"
| "pterm_type_sort Term_Sort = Some Type_Sort"

lemma wfp_pterm_type_sort: "wfp (\<lambda>s' s. pterm_type_sort s = Some s')"
proof (rule wfp_if_convertible_to_nat[where f = "\<lambda>s. of_bool (s = Term_Sort)"])
  fix s' s
  assume "pterm_type_sort s = Some s'"

  then show "of_bool (s' = Term_Sort) < (of_bool (s = Term_Sort) :: nat)"
    by (cases s) auto
qed

locale_ext pterm_typed =
  pterm_base where TFun = TFun and PFun = PFun +
  sorted_free_term_tf1_type_system
  for
    TFun :: "'tyf \<Rightarrow> 'ty list \<Rightarrow> 'ty" and
    PFun :: "'f \<Rightarrow> 'ty list \<Rightarrow> 't list \<Rightarrow> 't"
  via rigid_sorted_free_term, shaped_node_functor +
  assumes decl_type_params:
    "\<And>sh ps As B y A. decl sh = Some (ps, As, B) \<Longrightarrow> (y, A) \<in> set ps \<Longrightarrow>
      pterm_sort.sort y = Type_Sort"
begin

sublocale_ext sorted_free_term_pi_typed_update
  via sorted_free_term_pi_type_system, sorted_free_term_update
  by unfold_locales

sublocale_ext sorted_free_term_typed_context
  via sorted_free_term_context, sorted_free_term_type_system
  by unfold_locales

sublocale_ext sorted_free_term_base_pi_type_system
  via sorted_free_term_base, sorted_free_term_pi_typed_update
proof unfold_locales
  fix c and f :: "('tyf, 'f, 'ty, 't) pterm_frame"
  assume "f \<in> set (pterm_frames_of_actxt c)"

  then obtain F where f: "f = pterm_frame_of_term_frame F"
    unfolding pterm_frames_of_actxt_def
    by auto

  show "is_unbound_frame f"
    unfolding is_unbound_frame_def
  proof (intro allI impI)
    fix t xs As B
    assume
      t: "pterm_sort.sort t = pterm_node.hole_sort f" and
      sig:
        "(xs, As, B) \<in> shaped_sig (pi_sig \<F> (tf1_decl decl))
          (pterm_node.node_shape (pterm_node.plug f t))" and
      i: "pterm_node.frame_index f < length xs"

    obtain g \<tau>s ls rs where F: "F = Frame (g, \<tau>s) ls rs"
      by (cases F rule: pterm_frame_of_term_frame.cases)

    have hole: "pterm_node.hole_sort f = Term_Sort"
      unfolding f F
      by simp

    have hole_binder:
      "pred_option (\<lambda>y. pterm_sort.sort y = Term_Sort) (xs ! pterm_node.frame_index f)"
      using list_all2_nthD2[OF shaped_sig_binder_sorts[OF sig] i] pterm_node.node_args_plug[OF t] t
        hole
      by simp

    have binders: "pterm_sort.sort y = Type_Sort" if "Some y \<in> set xs" for y
      using sig that
      by (fastforce simp: mem_shaped_sig_iff mem_pi_sig_tf1_iff dest: decl_type_params)

    show "xs ! pterm_node.frame_index f = None"
    proof (rule ccontr)
      assume "xs ! pterm_node.frame_index f \<noteq> None"

      then obtain y where y: "xs ! pterm_node.frame_index f = Some y"
        by blast

      have "pterm_sort.sort y = Term_Sort"
        using hole_binder y
        by simp

      moreover have "pterm_sort.sort y = Type_Sort"
        using binders nth_mem[OF i] y
        by simp

      ultimately show False
        by simp
    qed
  qed
qed

end

text \<open>The typed substitutions of the terms: typed updates, renaming apart and the view of the
  terms. The terms are typed by types, of the smaller sort, so no type depends on a term variable,
  as the term sort is maximal.\<close>

locale_ext pterm_typed_substitution =
  pterm_typed where type_sort = pterm_type_sort +
  sorted_free_term_context_view_critical_pairs
  via sorted_free_term_context_view_substitution
begin

sublocale_ext sorted_free_term_base_pi_typed_substitution
  via sorted_free_term_base_pi_type_system
proof unfold_locales
  fix s s'
  assume "pterm_type_sort s = Some s'"

  then show "pterm_sort_less s' s"
    by (cases s) simp_all
qed

end

end
