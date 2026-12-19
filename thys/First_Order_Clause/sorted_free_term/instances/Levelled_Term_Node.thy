theory Levelled_Term_Node
  imports
    Sorted_Free_Term.Sorted_Free_Term_Base
    Monoid_Action.Levelled_View
    Sorted_Free_Term_Instances_Notation
begin


section \<open>Levelled nodes\<close>

text \<open>The levelled terms are sorted by levels. Every argument of a node has an offset: an argument
  with offset \<open>d\<close> of a node on level \<open>l\<close> lives on level \<open>l + d\<close>. The arguments of the levels come in
  any order.\<close>

datatype (dead 'f, 'u) lterm_node = LNode (lnode_level: nat) 'f "(nat \<times> 'u) list"

fun lnode_map :: "('f, 'u) lterm_node \<Rightarrow> (nat \<Rightarrow> 'u \<Rightarrow> 'u) \<Rightarrow> ('f, 'u) lterm_node" where
  "lnode_map (LNode l f as) \<phi> = LNode l f (map (\<lambda>(d, u). (d, \<phi> (l + d) u)) as)"

fun largs :: "('f, 'u) lterm_node \<Rightarrow> (nat \<times> 'u) list" where
  "largs (LNode l f as) = map (apfst ((+) l)) as"

definition lnode_to_set :: "('f, 'u) lterm_node \<Rightarrow> (nat \<times> 'u) set" where
  "lnode_to_set n = set (largs n)"

fun lshape :: "('f, 'u) lterm_node \<Rightarrow> nat \<times> 'f \<times> nat list" where
  "lshape (LNode l f as) = (l, f, map fst as)"

fun lnode_update :: "('f, 'u) lterm_node \<Rightarrow> nat \<Rightarrow> nat \<times> 'u \<Rightarrow> ('f, 'u) lterm_node" where
  "lnode_update (LNode l f as) i e = LNode l f (as[i := (fst (as ! i), snd e)])"

datatype (dead 'f, 'u) lterm_frame = LFrame nat 'f "(nat \<times> 'u) list" nat "(nat \<times> 'u) list"

fun lplug :: "('f, 'u) lterm_frame \<Rightarrow> nat \<times> 'u \<Rightarrow> ('f, 'u) lterm_node" where
  "lplug (LFrame l f ls d rs) e = LNode l f (ls @ (d, snd e) # rs)"

fun lnode_frame :: "('f, 'u) lterm_node \<Rightarrow> nat \<Rightarrow> ('f, 'u) lterm_frame" where
  "lnode_frame (LNode l f as) i = LFrame l f (take i as) (fst (as ! i)) (drop (Suc i) as)"

fun lframe_index :: "('f, 'u) lterm_frame \<Rightarrow> nat" where
  "lframe_index (LFrame l f ls d rs) = length ls"

fun lhole_level :: "('f, 'u) lterm_frame \<Rightarrow> nat" where
  "lhole_level (LFrame l f ls d rs) = l + d"

fun lframe_level :: "('f, 'u) lterm_frame \<Rightarrow> nat" where
  "lframe_level (LFrame l f ls d rs) = l"

fun lframe_map :: "('f, 'u) lterm_frame \<Rightarrow> (nat \<Rightarrow> 'u \<Rightarrow> 'u) \<Rightarrow> ('f, 'u) lterm_frame" where
  "lframe_map (LFrame l f ls d rs) \<phi> =
    LFrame l f (map (\<lambda>(d', u). (d', \<phi> (l + d') u)) ls) d (map (\<lambda>(d', u). (d', \<phi> (l + d') u)) rs)"

fun lframe_to_set :: "('f, 'u) lterm_frame \<Rightarrow> (nat \<times> 'u) set" where
  "lframe_to_set (LFrame l f ls d rs) = apfst ((+) l) ` (set ls \<union> set rs)"

lemma map_apfst_plus_eq_iff [simp]:
  "map (apfst ((+) (l :: nat))) as = map (apfst ((+) l)) as' \<longleftrightarrow> as = as'"
proof (rule inj_map_eq_map)

  show "inj (apfst ((+) l))"
    by (auto simp: inj_on_def prod_eq_iff)
qed

lemma map_fst_list_update: "map fst (as[i := (fst (as ! i), u)]) = map fst as"
  by (cases "i < length as") (simp_all add: list_eq_iff_nth_eq nth_list_update)

lemma length_largs: "length (largs n) = length (snd (snd (lshape n)))"
  by (cases n) simp

lemma level_largs_nth:
  assumes "i < length (largs n)"
  shows "level (largs n ! i) = lnode_level n + snd (snd (lshape n)) ! i"
  using assms
  by (cases n) (simp add: level_def)

text \<open>The nodes with their frames are a framed node functor, as in \<open>Term_Node\<close>.\<close>

interpretation lterm_node_functor: natural_framed_node_functor where
  apply_arrow = lapply_arrow and id_arrow = lid_arrow and comp_arrow = lcomp_arrow and
  node_to_set = lnode_to_set and map_node = lnode_map and
  term_sort = level and node_sort = lnode_level and
  node_shape = lshape and node_args = largs and node_update = lnode_update and
  plug = lplug and node_frame = lnode_frame and frame_index = lframe_index and
  hole_sort = lhole_level and frame_sort = lframe_level and frame_to_set = lframe_to_set and
  map_frame = lframe_map
proof unfold_locales
  fix n :: "('f, 'u) lterm_node" and \<phi> \<psi> :: "nat \<Rightarrow> 'u \<Rightarrow> 'u"

  show "lnode_map n (lcomp_arrow \<phi> \<psi>) = lnode_map (lnode_map n \<phi>) \<psi>"
    by (cases n) (simp add: lcomp_arrow_def case_prod_beta)

  show "lnode_map n lid_arrow = n"
    by (cases n) (simp add: lid_arrow_def case_prod_beta)

  show "lnode_to_set (lnode_map n \<phi>) = (\<lambda>e. lapply_arrow e \<phi>) ` lnode_to_set n"
    by (cases n) (simp add: lnode_to_set_def image_image case_prod_beta lapply_arrow_def level_def)

  show "lnode_level (lnode_map n \<phi>) = lnode_level n"
    by (cases n) simp

  show "finite (lnode_to_set n)" and "lnode_to_set n = set (largs n)"
    by (simp_all add: lnode_to_set_def)
next
  fix n :: "('f, 'u) lterm_node" and f g :: "nat \<Rightarrow> 'u \<Rightarrow> 'u"
  assume eq: "\<And>e. e \<in> lnode_to_set n \<Longrightarrow> lapply_arrow e f = lapply_arrow e g"

  show "lnode_map n f = lnode_map n g"
  proof (cases n)
    case (LNode l h as)

    have "f (l + d) u = g (l + d) u" if "(d, u) \<in> set as" for d u
    proof -

      have "(l + d, u) \<in> lnode_to_set n"
        using that
        unfolding LNode lnode_to_set_def
        by force

      then show ?thesis
        using eq
        by fastforce
    qed

    then show ?thesis
      unfolding LNode
      by (auto intro!: map_cong)
  qed
next
  fix n m :: "('f, 'u) lterm_node"

  show "n = m \<longleftrightarrow> lshape n = lshape m \<and> largs n = largs m"
    by (cases n; cases m) auto
next
  fix n m :: "('f, 'u) lterm_node" and i
  assume shape: "lshape n = lshape m"

  show length_eq: "length (largs n) = length (largs m)"
    using shape
    by (simp add: length_largs)

  show level_eq: "lnode_level n = lnode_level m"
    using shape
    by (cases n; cases m) simp

  show "i < length (largs n) \<Longrightarrow> level (largs n ! i) = level (largs m ! i)"
    using shape length_eq level_eq
    by (simp add: level_largs_nth)
next
  fix n :: "('f, 'u) lterm_node" and \<phi> :: "nat \<Rightarrow> 'u \<Rightarrow> 'u"

  show "lshape (lnode_map n \<phi>) = lshape n"
    by (cases n) (simp add: case_prod_beta)

  show "largs (lnode_map n \<phi>) = map (\<lambda>e. lapply_arrow e \<phi>) (largs n)"
    by (cases n) (simp add: case_prod_beta lapply_arrow_def level_def)
next
  fix n :: "('f, 'u) lterm_node" and i and e :: "nat \<times> 'u"

  show "lshape (lnode_update n i e) = lshape n"
    by (cases n) (simp add: map_fst_list_update)

  assume "i < length (largs n)" "level e = level (largs n ! i)"

  then show "largs (lnode_update n i e) = (largs n)[i := e]"
    by (cases n; cases e) (simp add: map_update level_def)
next
  fix n :: "('f, 'u) lterm_node" and i and e :: "nat \<times> 'u"
  assume i: "i < length (largs n)"

  show "lplug (lnode_frame n i) e = lnode_update n i e"
    using i
    by (cases n) (simp add: upd_conv_take_nth_drop)

  show "lframe_index (lnode_frame n i) = i"
    using i
    by (cases n) simp

  show "lhole_level (lnode_frame n i) = level (largs n ! i)"
    using i
    by (cases n) (simp add: level_def)
next
  fix frame :: "('f, 'u) lterm_frame" and e :: "nat \<times> 'u"

  show
    "lframe_index frame < length (largs (lplug frame e))"
    "lnode_frame (lplug frame e) (lframe_index frame) = frame"
    "lnode_level (lplug frame e) = lframe_level frame"
    by (cases frame; simp)+
next
  fix frame :: "('f, 'u) lterm_frame" and \<phi> \<psi> :: "nat \<Rightarrow> 'u \<Rightarrow> 'u"

  show "lframe_map frame (lcomp_arrow \<phi> \<psi>) = lframe_map (lframe_map frame \<phi>) \<psi>"
    by (cases frame) (simp add: lcomp_arrow_def case_prod_beta)

  show "lframe_map frame lid_arrow = frame"
    by (cases frame) (simp add: lid_arrow_def case_prod_beta)

  show "lframe_to_set (lframe_map frame \<phi>) = (\<lambda>e. lapply_arrow e \<phi>) ` lframe_to_set frame"
    by (cases frame) (simp add: image_Un image_image case_prod_beta lapply_arrow_def level_def)

  show "lhole_level (lframe_map frame \<phi>) = lhole_level frame"
    by (cases frame) simp

  show "lframe_index (lframe_map frame \<phi>) = lframe_index frame"
    by (cases frame) simp

  show "finite (lframe_to_set frame)"
    by (cases frame) simp

  show "lframe_map frame \<phi> = lframe_map frame \<psi>"
    if eq: "\<And>e. e \<in> lframe_to_set frame \<Longrightarrow> lapply_arrow e \<phi> = lapply_arrow e \<psi>"
  proof (cases frame)
    case (LFrame l h ls d' rs)

    have "\<phi> (l + d) u = \<psi> (l + d) u" if "(d, u) \<in> set ls \<union> set rs" for d u
    proof -

      have "(l + d, u) \<in> lframe_to_set frame"
        using that
        unfolding LFrame
        by force

      then show ?thesis
        using eq
        by fastforce
    qed

    then show ?thesis
      unfolding LFrame
      by (auto intro!: map_cong)
  qed
next
  fix frame :: "('f, 'u) lterm_frame" and e :: "nat \<times> 'u" and \<phi> :: "nat \<Rightarrow> 'u \<Rightarrow> 'u"
  assume e: "level e = lhole_level frame"

  show "lnode_map (lplug frame e) \<phi> = lplug (lframe_map frame \<phi>) (lapply_arrow e \<phi>)"
    using e
    by (cases frame; cases e) simp

  show "lnode_to_set (lplug frame e) = insert e (lframe_to_set frame)"
    using e
    by (cases frame; cases e) (auto simp: lnode_to_set_def)
qed

interpretation lframe: nonempty_to_set where to_set = lframe_to_set
proof unfold_locales

  show "\<exists>frame. e \<in> lframe_to_set frame" for e :: "nat \<times> 'u"
  proof (cases e)
    case (Pair l u)

    have "e \<in> lframe_to_set (LFrame l undefined [] 0 [(0, u)])"
      unfolding Pair
      by simp

    then show ?thesis
      by (rule exI)
  qed
qed

lemma snd_lframe_to_set: "snd ` lframe_to_set frame = set_lterm_frame frame"
  by (cases frame) force

lemma lframe_to_set_map_lterm_frame:
  "lframe_to_set (map_lterm_frame h frame) = apsnd h ` lframe_to_set frame"
  by (cases frame) force

locale_ext lterm_frame_context =
  sorted_free_term_context
  via registered lterm_node_functor: framed_node_functor
begin

sublocale_ext stratified_free_term_context where sort_less = "(>)"
  via sorted_free_term_context
proof unfold_locales

  show "(>)\<^sup>=\<^sup>= (lhole_level frame) (lframe_level frame)" for frame :: "('f, 'u) lterm_frame"
    by (cases frame) auto
qed

lemma level_frame_iff:
  "lhole_level frame = l \<and> lframe_level frame = l \<longleftrightarrow> (\<exists>g ls rs. frame = LFrame l g ls 0 rs)"
  by (cases frame) auto

lemma level_context_iff:
  "context_fits c l \<and> context_sort c l = l \<longleftrightarrow> (\<forall>f \<in> set c. \<exists>g ls rs. f = LFrame l g ls 0 rs)"
  unfolding sort_context_iff_frames[where c = c and s = l] level_frame_iff ..

end

text \<open>A context on a level is a list of frames with the hole at offset \<open>0\<close>, the outermost first. A
  frame is given by its symbol and the arguments left and right of the hole.\<close>

type_synonym ('f, 'u) lctxt = "('f \<times> (nat \<times> 'u) list \<times> (nat \<times> 'u) list) list"

definition lctxt_apply :: "('f \<Rightarrow> (nat \<times> 'u) list \<Rightarrow> 'u) \<Rightarrow> ('f, 'u) lctxt \<Rightarrow> 'u \<Rightarrow> 'u" where
  "lctxt_apply LFun c u = foldr (\<lambda>(f, ls, rs) u. LFun f (ls @ (0, u) # rs)) c u"

definition lctxt_map :: "(nat \<Rightarrow> 'u \<Rightarrow> 'v) \<Rightarrow> ('f, 'u) lctxt \<Rightarrow> ('f, 'v) lctxt" where
  "lctxt_map \<phi> c =
    map (\<lambda>(f, ls, rs). (f, map (\<lambda>(d, u). (d, \<phi> d u)) ls, map (\<lambda>(d, u). (d, \<phi> d u)) rs)) c"

fun lctxt_frame_of_lterm_frame ::
  "('f, 'u) lterm_frame \<Rightarrow> 'f \<times> (nat \<times> 'u) list \<times> (nat \<times> 'u) list" where
  "lctxt_frame_of_lterm_frame (LFrame l f ls d rs) = (f, ls, rs)"

definition lctxt_of_lterm_frames :: "('f, 'u) lterm_frame list \<Rightarrow> ('f, 'u) lctxt" where
  "lctxt_of_lterm_frames c = map lctxt_frame_of_lterm_frame c"

definition lterm_frames_of_lctxt :: "nat \<Rightarrow> ('f, 'u) lctxt \<Rightarrow> ('f, 'u) lterm_frame list" where
  "lterm_frames_of_lctxt l c = map (\<lambda>(f, ls, rs). LFrame l f ls 0 rs) c"

lemma lterm_frames_of_lctxt_map:
  "lterm_frames_of_lctxt l (lctxt_map (\<lambda>d. \<phi> (l + d)) c) =
    map (\<lambda>frame. lframe_map frame \<phi>) (lterm_frames_of_lctxt l c)"
  by (simp add: lterm_frames_of_lctxt_def lctxt_map_def case_prod_beta)

lemma lterm_frames_of_lctxt_map_lterm_frame:
  "lterm_frames_of_lctxt l (lctxt_map (\<lambda>_. h) c) =
    map (map_lterm_frame h) (lterm_frames_of_lctxt l c)"
  by (simp add: lterm_frames_of_lctxt_def lctxt_map_def case_prod_beta map_prod_def)

fun lnode_expr :: "('f \<Rightarrow> (nat \<times> 'u) list \<Rightarrow> 'u) \<Rightarrow> ('f, 'u) lterm_node \<Rightarrow> nat \<times> 'u" where
  "lnode_expr LFun (LNode l f as) = (l, LFun f as)"

text \<open>The parameters of the view on the terms of level \<open>l\<close>.\<close>

abbreviation (input) lterm_view_subst where
  "lterm_view_subst subst_arrow l u \<sigma> \<equiv> subst_arrow \<sigma> l u"

abbreviation (input) lterm_view_apply_subst where
  "lterm_view_apply_subst apply_subst l x \<sigma> \<equiv> snd (apply_subst (l, x) \<sigma>)"

abbreviation (input) lterm_sort_vars where
  "lterm_sort_vars vars l u \<equiv> snd ` vars l (l, u)"

abbreviation (input) lterm_view_context_map where
  "lterm_view_context_map l c \<phi> \<equiv> lctxt_map (\<lambda>d. \<phi> (l + d)) c"

locale_ext lterm_context_view =
  lterm_frame_context where var_sort = level and Node = "lnode_expr LFun" +
  sorted_free_term_context_substitution where
    frame_to_set = lframe_to_set and map_frame = lframe_map
  for LFun :: "'f \<Rightarrow> (nat \<times> 'u) list \<Rightarrow> 'u"
  via sorted_free_term_context +
  fixes l :: nat
begin

lemma context_subst_eq:
  "context.encoded_map c \<sigma> = map (\<lambda>frame. lframe_map frame (subst_arrow \<sigma>)) c"
  by (simp add: functor_encoding.encoded_map_def)

sublocale_ext sorted_free_term_context_view_substitution where
  view_sort = l and to = snd and "from" = "Pair l" and to_var = snd and from_var = "Pair l" and
  view_subst = "lterm_view_subst subst_arrow l" and
  view_apply_subst = "lterm_view_apply_subst apply_subst l" and
  sort_vars = "lterm_sort_vars vars l" and context_to = lctxt_of_lterm_frames and
  context_from = "lterm_frames_of_lctxt l" and view_apply_context = "lctxt_apply LFun" and
  view_hole = "[]" and view_compose_context = "(@)" and
  view_context_map = "lterm_view_context_map l"
  via sorted_free_term_context_substitution
proof unfold_locales
  fix x \<sigma>
  assume "\<exists>u. all_vars (l, u) \<noteq> {}"

  then have vars_exist
    using exists_nonground_iff_vars_exist
    by blast

  then show "(l, snd ((l, x) \<cdot>v \<sigma>)) = (l, x) \<cdot>v \<sigma>"
    by (intro level_view.from_to) (simp add: apply_subst.sort_apply_subst)
next

  show
    "lterm_frames_of_lctxt l (lterm_view_context_map l c \<phi>) =
      map (\<lambda>frame. lframe_map frame (id \<phi>)) (lterm_frames_of_lctxt l c)"
    for c :: "('f, 'u) lctxt" and \<phi>
    by (simp add: lterm_frames_of_lctxt_map)
next

  show "lctxt_of_lterm_frames (lterm_frames_of_lctxt l c) = c" for c :: "('f, 'u) lctxt"
    by (simp add: lctxt_of_lterm_frames_def lterm_frames_of_lctxt_def comp_def case_prod_beta)
next

  show "lterm_frames_of_lctxt l (lctxt_of_lterm_frames c) = c"
    if "context_fits c l \<and> context_sort c l = l" for c
    using that
    unfolding level_context_iff lctxt_of_lterm_frames_def lterm_frames_of_lctxt_def
    by (auto intro!: map_idI)
next

  show "context_fits (lterm_frames_of_lctxt l c) l \<and> context_sort (lterm_frames_of_lctxt l c) l = l"
    for c :: "('f, 'u) lctxt"
    unfolding level_context_iff lterm_frames_of_lctxt_def
    by auto
next

  show "(l, lctxt_apply LFun c u) = apply_context (lterm_frames_of_lctxt l c) (l, u)" for c u
  proof (induction c)
    case Nil

    show ?case
      by (simp add: lctxt_apply_def lterm_frames_of_lctxt_def frame_context.apply_context_def)
  next
    case (Cons f c)

    from Cons.IH[symmetric] show ?case
      by (cases f)
        (simp add: lctxt_apply_def lterm_frames_of_lctxt_def frame_context.apply_context_def)
  qed
qed (simp_all add: lterm_frames_of_lctxt_def lctxt_apply_def)

end

locale_ext lterm_node_grounding =
  sorted_free_term_functions where term_sort = level and var_sort = level and Node = Node +
  node_grounding where
    Node = Node and to_ground = "apsnd term_to_ground" and
    from_ground = "apsnd term_from_ground" and
    node_to_ground = "map_lterm_node term_to_ground" and
    node_from_ground = "map_lterm_node term_from_ground"
  for
    Node :: "('f, 'u) lterm_node \<Rightarrow> nat \<times> 'u" and
    term_to_ground :: "'u \<Rightarrow> 'u\<^sub>G" and
    term_from_ground :: "'u\<^sub>G \<Rightarrow> 'u"
  via registered lterm_node_functor.node: sorted_node_functor
begin

sublocale_ext sorted_free_term_node_grounding where ground_node_to_set = lnode_to_set
  via sorted_free_term_functions, node_grounding
proof unfold_locales

  show "lnode_to_set (map_lterm_node term_to_ground n) = apsnd term_to_ground ` lnode_to_set n"
    for n :: "('f, 'u) lterm_node"
    by (cases n) (simp add: lnode_to_set_def image_image apfst_def map_prod_def split_def)
next

  show
    "lnode_to_set (map_lterm_node term_from_ground n\<^sub>G) =
      apsnd term_from_ground ` lnode_to_set n\<^sub>G"
    for n\<^sub>G :: "('f, 'u\<^sub>G) lterm_node"
    by (cases n\<^sub>G) (simp add: lnode_to_set_def image_image apfst_def map_prod_def split_def)
next

  show "map_lterm_node term_from_ground (map_lterm_node term_to_ground n) = n"
    if eq: "\<And>e. e \<in> lnode_to_set n \<Longrightarrow> apsnd term_from_ground (apsnd term_to_ground e) = e"
    for n :: "('f, 'u) lterm_node"
  proof -

    have "term_from_ground (term_to_ground u) = u" if "u \<in> snd ` lnode_to_set n" for u
      using that eq
      by force

    then show ?thesis
      by (cases n) (auto simp: lnode_to_set_def image_image map_prod_def split_def intro!: map_idI)
  qed
next

  show "map_lterm_node term_to_ground (map_lterm_node term_from_ground n\<^sub>G) = n\<^sub>G"
    if eq:
      "\<And>e\<^sub>G. e\<^sub>G \<in> lnode_to_set n\<^sub>G \<Longrightarrow> apsnd term_to_ground (apsnd term_from_ground e\<^sub>G) = e\<^sub>G"
    for n\<^sub>G :: "('f, 'u\<^sub>G) lterm_node"
  proof -

    have "term_to_ground (term_from_ground u\<^sub>G) = u\<^sub>G" if "u\<^sub>G \<in> snd ` lnode_to_set n\<^sub>G" for u\<^sub>G
      using that eq
      by force

    then show ?thesis
      by
        (cases n\<^sub>G)
        (auto simp: lnode_to_set_def image_image map_prod_def split_def intro!: map_idI)
  qed
qed

sublocale level_ground: view where
  to = term_to_ground and "from" = term_from_ground and is_viewable = "\<lambda>u. is_ground (l, u)"
  for l
proof unfold_locales

  show "term_to_ground (term_from_ground u\<^sub>G) = u\<^sub>G" for u\<^sub>G
    using to_from[of "(l, u\<^sub>G)"]
    by simp
next

  show "term_from_ground (term_to_ground u) = u" if "is_ground (l, u)" for u
    using from_to[OF that]
    by simp
qed (use from_is_viewable[of "(l, _)"] in simp_all)

sublocale generic_sorted_exists_ground where is_ground = is_ground and expr_sort = level
proof unfold_locales

  show "\<exists>e. level e = s \<and> is_ground e" for s
    by (rule exI[of _ "(s, term_from_ground undefined)"]) simp
qed

sublocale plug_grounding where
  plug = lplug and term_sort = level and hole_sort = lhole_level and
  to_ground = "apsnd term_to_ground" and frame_to_ground = "map_lterm_frame term_to_ground" and
  ground_plug = lplug and ground_term_sort = level and ground_hole_sort = lhole_level
proof unfold_locales
  fix frame :: "('f, 'u) lterm_frame" and e :: "nat \<times> 'u"

  show
    "apsnd term_to_ground (Node (lplug frame e)) =
      ground_Node (lplug (map_lterm_frame term_to_ground frame) (apsnd term_to_ground e))"
    unfolding to_ground_Node
    by (cases frame; cases e) simp_all
next
  fix e :: "nat \<times> 'u"

  show "level (apsnd term_to_ground e) = level e"
    by (cases e) simp
next
  fix frame :: "('f, 'u) lterm_frame"

  show "lhole_level (map_lterm_frame term_to_ground frame) = lhole_level frame"
    by (cases frame) simp_all
qed

sublocale frame: view where
  to = "map_lterm_frame term_to_ground :: ('f, 'u) lterm_frame \<Rightarrow> ('f, 'u\<^sub>G) lterm_frame" and
  "from" = "map_lterm_frame term_from_ground" and
  is_viewable = "is_ground_lifting.is_ground lframe_to_set is_ground"
  by
    unfold_locales
    (fastforce simp: lterm_frame.map_comp is_ground_lifting.is_ground_def
      lframe_to_set_map_lterm_frame snd_lframe_to_set[symmetric]
      intro!: lterm_frame.map_ident_strong intro: level_ground.from_to)+

sublocale view_grounding where
  "from" = "Pair l" and to_ground = "apsnd term_to_ground" and
  view_to_ground = term_to_ground and ground_from = "Pair l"
  for l
  by unfold_locales simp

end


section \<open>The terms of the levelled term nodes\<close>

text \<open>The base of the levelled terms, as in \<open>Term_Node\<close>, with the terms of level @{text l} as the
  view. A term type interprets it for every level.\<close>

locale lterm_base =
  lterm_context_view where LFun = LFun and l = l +
  sorted_free_term_update where
    apply_arrow = lapply_arrow and id_arrow = lid_arrow and comp_arrow = lcomp_arrow and
    node_to_set = lnode_to_set and map_node = lnode_map and
    term_sort = level and node_sort = lnode_level and var_sort = level and
    Node = "lnode_expr LFun" +
  sorted_free_term_unification where
    apply_arrow = lapply_arrow and id_arrow = lid_arrow and comp_arrow = lcomp_arrow and
    node_to_set = lnode_to_set and map_node = lnode_map and
    term_sort = level and node_sort = lnode_level and var_sort = level and
    Node = "lnode_expr LFun" and
    node_shape = lshape and node_args = largs +
  lterm_node_grounding where
    Node = "lnode_expr LFun" and ground_Node = "lnode_expr LGFun" and
    term_to_ground = term_to_ground and term_from_ground = term_from_ground +
  ground: sorted_frame_context_view where
    Node = "lnode_expr LGFun" and plug = lplug and term_sort = level and
    hole_sort = lhole_level and frame_sort = lframe_level and
    view_sort = l and to = snd and "from" = "Pair l" and
    context_to = lctxt_of_lterm_frames and context_from = "lterm_frames_of_lctxt l" and
    view_apply_context = "lctxt_apply LGFun" and view_hole = "[]" and
    view_compose_context = "(@)"
  for
    LFun :: "'f \<Rightarrow> (nat \<times> 'u) list \<Rightarrow> 'u" and
    LGFun :: "'f \<Rightarrow> (nat \<times> 'u\<^sub>G) list \<Rightarrow> 'u\<^sub>G" and
    term_to_ground :: "'u \<Rightarrow> 'u\<^sub>G" and
    term_from_ground :: "'u\<^sub>G \<Rightarrow> 'u" and
    l :: nat
begin

text \<open>A shape fixes the levels of the arguments of its nodes by their offsets, and arguments of
  these levels make a node of the shape.\<close>

sublocale_ext constructible_node_functor where shape_sorts = "\<lambda>(k, _, ds). map ((+) k) ds"
  via rigid_node_functor
proof unfold_locales
  fix n :: "('f, 'u) lterm_node"

  obtain k g as where n: "n = LNode k g as"
    by (cases n)

  show "map level (largs n) = (\<lambda>(k, _, ds). map ((+) k) ds) (lshape n)"
    unfolding n
    by (simp add: level_def)
next
  fix sh :: "nat \<times> 'f \<times> nat list" and ts :: "(nat \<times> 'u) list"
  assume ts: "map level ts = (\<lambda>(k, _, ds). map ((+) k) ds) sh"

  obtain k g ds where sh: "sh = (k, g, ds)"
    by (cases sh)

  have levels: "map fst ts = map ((+) k) ds"
    using ts
    unfolding sh
    by (simp add: level_def[abs_def])

  have "length ds = length ts"
    using levels
    by (auto dest: arg_cong[where f = length])

  then have "lshape (LNode k g (zip ds (map snd ts))) = sh"
    unfolding sh
    by simp

  moreover have "map (apfst ((+) k)) (zip ds (map snd ts)) = zip (map fst ts) (map snd ts)"
    unfolding levels
    by (auto simp: zip_map1)

  then have "largs (LNode k g (zip ds (map snd ts))) = ts"
    by (simp add: zip_map_fst_snd)

  ultimately have
    "lshape (LNode k g (zip ds (map snd ts))) = sh \<and> largs (LNode k g (zip ds (map snd ts))) = ts"
    by blast

  then show "\<exists>n. lshape n = sh \<and> largs n = ts"
    by blast
qed

sublocale_ext sorted_free_term_context_grounding
  via sorted_free_term_context_substitution, plug_grounding, frame: view, view
  by unfold_locales

sublocale_ext sorted_free_term_base where
  view_to_ground = term_to_ground and view_from_ground = term_from_ground and
  view_context_to_ground = "lctxt_map (\<lambda>_. term_to_ground)" and
  view_context_from_ground = "lctxt_map (\<lambda>_. term_from_ground)"
  via
    sorted_free_term_context_view_substitution,
    ground: sorted_frame_context_view,
    sorted_free_term_context_grounding,
    stratified_free_term_context
  by (unfold_locales, simp_all add: frame_context_to_ground_eq frame_context_from_ground_eq
      lterm_frames_of_lctxt_map_lterm_frame)

end

text \<open>The base of the terms of level @{text 0}. In the order @{text "(>)"} the level is the maximal
  sort, so a variable of level @{text 0} occurs only in terms of level @{text 0}. The greater
  levels are not maximal: their variables also occur in the terms of the levels below.\<close>

locale lterm_maximal_base =
  lterm_base where l = 0
begin

sublocale_ext stratified_free_term_context_view
  via sorted_free_term_context_view, stratified_free_term_context
  by unfold_locales simp

end

text \<open>The base of the ground levelled terms, as for the ground terms in \<open>Term_Node\<close>.\<close>

locale_ext lterm_ground_base =
  sorted_free_ground_term where
    term_sort = level and var_sort = "level :: nat \<times> unit \<Rightarrow> nat" and Node = "lnode_expr LFun"
  for LFun :: "'f \<Rightarrow> (nat \<times> 'u) list \<Rightarrow> 'u"
  via registered lterm_node_functor.node: sorted_node_functor +
  fixes l :: nat
begin

sublocale_ext lterm_context_view
  via sorted_free_term
  by unfold_locales

sublocale_ext sorted_free_ground_term_base
  via sorted_free_ground_term, sorted_free_term_context_view
  by unfold_locales

end


section \<open>Extensions of the base\<close>

text \<open>The typed extensions of the base, as in \<open>Polymorphic_Term_Node\<close>. Contexts bind no type
  parameter, as the arguments of level \<open>l\<close> bind nothing.\<close>

text \<open>The typed contexts of the terms of level \<open>l\<close>, for a \<open>\<Pi>\<close>-signature: the arguments of level
  \<open>l\<close> bind no type parameters, so replacing a subterm by one of the same type keeps the type of
  the term.\<close>
text \<open>The terms of a level are typed by terms one level up. The definition is no simp rule: it would
  also rewrite the sort parameter hidden in the typing judgement.\<close>

definition lterm_type_sort :: "nat \<Rightarrow> nat option" where
  "lterm_type_sort l = Some (Suc l)"

locale_ext lterm_typed =
  lterm_base where LFun = LFun +
  sorted_free_term_pi_typed_update
  for LFun :: "'f \<Rightarrow> (nat \<times> 'u) list \<Rightarrow> 'u"
  via rigid_sorted_free_term, shaped_node_functor +
  assumes decl_binder_levels:
    "\<And>k f ds as B y A. decl (k, f, ds) = Some (as, B) \<Longrightarrow> (Some y, A) \<in> set as \<Longrightarrow> level y \<noteq> k"
begin

sublocale_ext sorted_free_term_typed_context
  via sorted_free_term_context, sorted_free_term_type_system
  by unfold_locales

sublocale_ext sorted_free_term_base_pi_type_system
  via sorted_free_term_base, shaped_node_functor
proof unfold_locales
  fix c and frame :: "('f, 'u) lterm_frame"
  assume "frame \<in> set (lterm_frames_of_lctxt l c)"

  then obtain g ls rs where frame: "frame = LFrame l g ls 0 rs"
    unfolding lterm_frames_of_lctxt_def
    by auto

  show "is_unbound_frame frame"
    unfolding is_unbound_frame_def frame
  proof (intro allI impI)
    fix t xs As B
    assume
      "level t = lhole_level (LFrame l g ls 0 rs)" and
      sig: "(xs, As, B) \<in> shaped_sig (pi_sig \<F> decl) (lshape (lplug (LFrame l g ls 0 rs) t))" and
      i: "lframe_index (LFrame l g ls 0 rs) < length xs"

    from sig have
      "list_all2 (\<lambda>s x. pred_option (\<lambda>y. level y = s) x) (map ((+) l) (map fst ls @ 0 # map fst rs))
        xs"
      by (simp add: mem_shaped_sig_iff)

    then have level: "pred_option (\<lambda>y. level y = l) (xs ! length ls)"
      using i
      by (auto simp: nth_append dest: list_all2_nthD2)

    from sig have "(xs, As, B) \<in> pi_sig \<F> decl (l, g, map fst ls @ 0 # map fst rs)"
      by (simp add: mem_shaped_sig_iff)

    then show "xs ! lframe_index (LFrame l g ls 0 rs) = None"
    proof (cases rule: pi_sig_cases)
      case mono

      then show ?thesis
        using i
        by auto
    next
      case (decl as B')

      have "length ls < length as"
        using i decl(2)
        by simp

      have "fst (as ! length ls) = None"
      proof (rule ccontr)
        assume "fst (as ! length ls) \<noteq> None"

        then obtain y where y: "fst (as ! length ls) = Some y"
          by blast

        then have "as ! length ls = (Some y, snd (as ! length ls))"
          by (simp add: prod_eq_iff)

        then have "(Some y, snd (as ! length ls)) \<in> set as"
          using nth_mem[OF \<open>length ls < length as\<close>]
          by simp

        then have "level y \<noteq> l"
          by (rule decl_binder_levels[OF decl(1)])

        moreover have "level y = l"
          using level y decl(2) \<open>length ls < length as\<close>
          by (simp add: option.pred_set)

        ultimately show False
          by blast
      qed

      then show ?thesis
        using decl(2) \<open>length ls < length as\<close>
        by simp
    qed
  qed
qed

end

text \<open>The typed substitutions of the terms: typed updates, renaming apart and the view of level
  @{text 0}. The terms of a level are typed by terms one level up, of the smaller sort in the order
  @{text "(>)"}, so no type depends on a variable of level @{text 0}, the maximal sort. The views
  of greater levels have no such updates: a variable depends on the variables of its type.\<close>

locale_ext lterm_typed_substitution =
  lterm_typed where l = 0 and type_sort = lterm_type_sort +
  lterm_maximal_base +
  sorted_free_term_context_view_critical_pairs
  via sorted_free_term_context_view_substitution
begin

sublocale_ext sorted_free_term_base_pi_typed_substitution
  via sorted_free_term_base_pi_type_system
  by unfold_locales (simp_all add: lterm_type_sort_def)

end

end
