theory Sorted_Free_Term_Context
  imports
    Sorted_Free_Term_Rewriting
    Abstract_Substitution.Endomap_Abstract_Substitution_Lifting
    Abstract_Substitution.Substitution_Action_Lifting
    Abstract_Critical_Pairs.Nonground_Context
    Abstract_Reduction_Order.Restricted_Order
begin


section \<open>Contexts of sorted free terms\<close>

locale frame_context =
  fixes Node :: "'node \<Rightarrow> 't" and plug :: "'frame \<Rightarrow> 't \<Rightarrow> 'node"
begin

definition apply_context :: "'frame list \<Rightarrow> 't \<Rightarrow> 't" (\<open>_\<langle>_\<rangle>\<^sub>s\<close> [1000, 0] 1000) where
  "c\<langle>t\<rangle>\<^sub>s = foldr (\<lambda>f s. Node (plug f s)) c t"

lemma apply_context_Cons [simp]: "(f # c)\<langle>t\<rangle>\<^sub>s = Node (plug f c\<langle>t\<rangle>\<^sub>s)"
  unfolding apply_context_def
  by simp

sublocale "context" where
  apply_context = apply_context and hole = "[]" and compose_context = "(@)"
  by unfold_locales (simp_all add: apply_context_def)

end

locale sorted_frame_context =
  frame_context where plug = plug
  for
    plug :: "'frame \<Rightarrow> 't \<Rightarrow> 'node" +
  fixes
    term_sort :: "'t \<Rightarrow> 'sort" and
    hole_sort :: "'frame \<Rightarrow> 'sort" and
    frame_sort :: "'frame \<Rightarrow> 'sort"
  assumes
    term_sort_Node_plug:
      "\<And>f t. term_sort t = hole_sort f \<Longrightarrow> term_sort (Node (plug f t)) = frame_sort f"
begin

text \<open>The sort of a context applied to a term of sort \<open>s\<close>: the outermost frame decides, and the
  sort of the hole only matters for the empty context.\<close>

fun context_sort :: "'frame list \<Rightarrow> 'sort \<Rightarrow> 'sort" where
  "context_sort [] s = s"
| "context_sort (f # _) _ = frame_sort f"

fun context_fits :: "'frame list \<Rightarrow> 'sort \<Rightarrow> bool" where
  "context_fits [] _ \<longleftrightarrow> True"
| "context_fits (f # c) s \<longleftrightarrow> context_fits c s \<and> context_sort c s = hole_sort f"

lemma context_sort_append [simp]: "context_sort (c @ c') s = context_sort c (context_sort c' s)"
  by (induction c) simp_all

lemma context_fits_append:
  "context_fits (c @ c') s \<longleftrightarrow> context_fits c' s \<and> context_fits c (context_sort c' s)"
  by (induction c) simp_all

lemma context_sort_if_unisorted:
  assumes "\<And>f. frame_sort f = s"
  shows "context_sort c s = s"
  using assms
  by (cases c) simp_all

lemma context_fits_if_unisorted:
  assumes "\<And>f. hole_sort f = s" "\<And>f. frame_sort f = s"
  shows "context_fits c s"
  using assms context_sort_if_unisorted
  by (induction c) simp_all

lemma term_sort_apply_context:
  assumes "context_fits c (term_sort t)"
  shows "term_sort c\<langle>t\<rangle>\<^sub>s = context_sort c (term_sort t)"
  using assms
  by (induction c) (simp_all add: term_sort_Node_plug)

lemma context_fits_induct [consumes 1, case_names Nil Cons]:
  assumes
    "context_fits c (term_sort t)"
    "P []"
    "\<And>f c.
      context_fits c (term_sort t) \<Longrightarrow>
      term_sort c\<langle>t\<rangle>\<^sub>s = hole_sort f \<Longrightarrow>
      P c \<Longrightarrow>
      P (f # c)"
  shows "P c"
  using assms term_sort_apply_context
  by (induction c) simp_all

end

locale sorted_free_term_context =
  sorted_free_term_positions where
    map_node = map_node and term_sort = term_sort and var_sort = var_sort and
    id_subst = id_subst and node_shape = node_shape +
  framed_node_functor where
    map_node = map_node and term_sort = term_sort and node_shape = node_shape and plug = plug
  for
    map_node :: "'node \<Rightarrow> 'arrow \<Rightarrow> 'node" and
    term_sort :: "'t \<Rightarrow> 'sort" and
    var_sort :: "'v \<Rightarrow> 'sort" and
    id_subst :: 'subst and
    node_shape :: "'node \<Rightarrow> 'shape" and
    plug :: "'frame \<Rightarrow> 't \<Rightarrow> 'node"
begin

sublocale sorted_frame_context
  by unfold_locales (simp add: node_sort_plug)


subsection \<open>The contextual vocabulary\<close>

primrec context_at :: "'t \<Rightarrow> pos \<Rightarrow> 'frame list" (infixl \<open>!\<^sub>c\<close> 64) where
  "t !\<^sub>c [] = []"
| "t !\<^sub>c (i # p) =
    (case out t of
      Inl _ \<Rightarrow> []
    | Inr n \<Rightarrow> node_frame n i # ((node_args n ! i) !\<^sub>c p))"

definition hole_position :: "'frame list \<Rightarrow> pos" where
  "hole_position c = map frame_index c"


subsection \<open>Contexts and sorts\<close>

lemma fits_sort:
  assumes "context_fits c (term_sort t)" "term_sort t' = term_sort t"
  shows "context_fits c (term_sort t') \<and> term_sort c\<langle>t'\<rangle>\<^sub>s = term_sort c\<langle>t\<rangle>\<^sub>s"
  using assms term_sort_apply_context
  by simp


subsection \<open>Contexts and positions\<close>

lemma replace_at_context_at:
  assumes "p \<in> positions t" "term_sort s = term_sort (t !\<^sub>t p)"
  shows "t\<lbrakk>p \<leftarrow> s\<rbrakk> = (t !\<^sub>c p)\<langle>s\<rangle>\<^sub>s"
  using assms
proof (induction t p rule: positions_induct)
  case Nil

  then show ?case
    by simp
next
  case (Cons n i p)

  have "term_sort s = term_sort ((node_args n ! i) !\<^sub>t p)"
    using Cons.hyps(1) Cons.prems
    by simp

  moreover then have "term_sort ((node_args n ! i)\<lbrakk>p \<leftarrow> s\<rbrakk>) = term_sort (node_args n ! i)"
    using Cons.hyps(2) sort_replace_at
    by blast

  ultimately show ?case
    using Cons.IH Cons.hyps plug_node_frame
    by auto
qed

lemma fits_context_at:
  assumes "p \<in> positions t" "term_sort s = term_sort (t !\<^sub>t p)"
  shows "context_fits (t !\<^sub>c p) (term_sort s)"
  using assms
proof (induction t p rule: positions_induct)
  case Nil

  then show ?case
    by simp
next
  case (Cons n i p)

  have sort_s: "term_sort s = term_sort ((node_args n ! i) !\<^sub>t p)"
    using Cons.hyps(1) Cons.prems
    by simp

  have fits: "context_fits ((node_args n ! i) !\<^sub>c p) (term_sort s)"
    using Cons.IH Cons.hyps(2) sort_s
    by simp

  have "term_sort ((node_args n ! i) !\<^sub>c p)\<langle>s\<rangle>\<^sub>s = hole_sort (node_frame n i)"
    using hole_sort_node_frame Cons.hyps replace_at_context_at sort_replace_at sort_s
    by presburger

  then show ?case
    using fits Cons.hyps(2)
    by (simp add: term_sort_apply_context)
qed

lemma apply_context_at_subterm_at:
  assumes "p \<in> positions t"
  shows "(t !\<^sub>c p)\<langle>t !\<^sub>t p\<rangle>\<^sub>s = t"
  using assms replace_at_context_at replace_at_subterm_at
  by presburger

lemma hole_position_context_at:
  assumes "p \<in> positions t"
  shows "hole_position (t !\<^sub>c p) = p"
  using assms  frame_index_node_frame hole_position_def
  by (induction t p rule: positions_induct) auto

lemma hole_position_in_positions:
  assumes "context_fits c (term_sort t)"
  shows "hole_position c \<in> positions c\<langle>t\<rangle>\<^sub>s"
  using assms frame_index_plug hole_position_def node_args_plug
  by (induction c rule: context_fits_induct) auto

lemma subterm_at_hole_position:
  assumes "context_fits c (term_sort t)"
  shows "c\<langle>t\<rangle>\<^sub>s !\<^sub>t hole_position c = t"
  using assms frame_index_plug hole_position_def node_args_plug
  by (induction c rule: context_fits_induct) auto

lemma context_at_hole_position:
  assumes "context_fits c (term_sort t)"
  shows "c\<langle>t\<rangle>\<^sub>s !\<^sub>c hole_position c = c"
  using assms hole_position_def node_args_plug node_frame_plug
  by (induction c rule: context_fits_induct) auto


subsection \<open>Injectivity and size\<close>

lemma apply_context_inject:
  assumes "context_fits c (term_sort t)" "term_sort t' = term_sort t"
  shows "c\<langle>t\<rangle>\<^sub>s = c\<langle>t'\<rangle>\<^sub>s \<longleftrightarrow> t = t'"
  using assms(1,2) fits_sort subterm_at_hole_position
  by metis

lemma apply_context_child:
  assumes "context_fits c (term_sort t)" "c \<noteq> []"
  shows "(t, c\<langle>t\<rangle>\<^sub>s) \<in> child\<^sup>+"
  using assms
proof (induction c rule: context_fits_induct)
  case Nil

  then show ?case
    by blast
next
  case (Cons f c)

  have child: "(c\<langle>t\<rangle>\<^sub>s, (f # c)\<langle>t\<rangle>\<^sub>s) \<in> child"
    using Cons.hyps(2) plug_in_node_to_set
    by auto

  show ?case
  proof (cases "c = []")
    case True

    then show ?thesis
      using child
      by auto
  next
    case False

    then show ?thesis
      using Cons.IH child
      by (metis (lifting) Transitive_Closure.trancl_into_trancl)
  qed
qed

lemma hole_if_apply_context_ident:
  assumes "context_fits c (term_sort t)" "c\<langle>t\<rangle>\<^sub>s = t"
  shows "c = []"
  using assms apply_context_child wf_trancl[OF wf_child]
  by fastforce

end


subsection \<open>Stratified sorts\<close>

text \<open>The sorts are stratified if no frame lowers the sort: the sort of its hole is at most the sort
  of the frame, in a strict order of the sorts.\<close>

locale sort_stratified_frames =
  sort: strict_order where less = sort_less
  for sort_less :: "'sort \<Rightarrow> 'sort \<Rightarrow> bool" +
  fixes
    hole_sort :: "'frame \<Rightarrow> 'sort" and
    frame_sort :: "'frame \<Rightarrow> 'sort"
  assumes hole_sort_leq_frame_sort: "\<And>f. sort.less_eq (hole_sort f) (frame_sort f)"

text \<open>A single sort is stratified by the empty order. It is the constant \<open>bot\<close>, not \<open>\<lambda>_ _. False\<close>:
  for the abstraction, the irreflexivity law of the order would become the looping rewrite rule
  \<open>False \<equiv> False\<close>.\<close>

lemma single_sort_stratified_frames [locale_witness]:
  "sort_stratified_frames bot (const the_sort) (const the_sort)"
  by unfold_locales (auto intro: transpI)

locale stratified_free_term_context =
  sort_stratified_frames where hole_sort = hole_sort +
  sorted_free_term_context where
    map_node = map_node and var_sort = var_sort and
    id_subst = id_subst and node_shape = node_shape and plug = plug and
    hole_sort = hole_sort
  for
    plug :: "'frame \<Rightarrow> 't \<Rightarrow> 'node" and
    hole_sort :: "'frame \<Rightarrow> 'sort" and
    map_node :: "'node \<Rightarrow> 'arrow \<Rightarrow> 'node" and
    var_sort :: "'v \<Rightarrow> 'sort" and
    id_subst :: 'subst and
    node_shape :: "'node \<Rightarrow> 'shape"
begin

lemma sort_le_context_sort:
  assumes "context_fits c s"
  shows "sort.less_eq s (context_sort c s)"
  using assms
proof (induction c)
  case Nil

  show ?case
    by simp
next
  case (Cons f c)

  then show ?case
    using hole_sort_leq_frame_sort[of f]
    by (auto intro: sort.order_trans)
qed

lemma sort_le_apply_context:
  assumes "context_fits c (term_sort t)"
  shows "sort.less_eq (term_sort t) (term_sort c\<langle>t\<rangle>\<^sub>s)"
  using sort_le_context_sort[OF assms] term_sort_apply_context[OF assms]
  by simp

text \<open>No variable of a term has a greater sort than the term.\<close>

lemma var_sort_le_term_sort:
  assumes "x \<in> all_vars t"
  shows "sort.less_eq (var_sort x) (term_sort t)"
proof -

  obtain p where p: "p \<in> positions t" and t_p: "t !\<^sub>t p = return x"
    using assms occurs_var_position
    unfolding all_vars_def
    by blast

  have vars_exist: vars_exist
    using assms occurs_var_vars_exist
    unfolding all_vars_def
    by blast

  have fits: "context_fits (t !\<^sub>c p) (term_sort (return x))"
    using fits_context_at[OF p refl]
    unfolding t_p .

  show ?thesis
    using sort_le_apply_context[OF fits]
    unfolding apply_context_at_subterm_at[OF p, unfolded t_p] sort_return[OF vars_exist] .
qed

lemma sort_context_iff_frames:
  "context_fits c s \<and> context_sort c s = s \<longleftrightarrow> (\<forall>f \<in> set c. hole_sort f = s \<and> frame_sort f = s)"
proof (induction c)
  case Nil

  show ?case
    by simp
next
  case (Cons f c)

  show ?case
  proof (rule iffI)
    assume "context_fits (f # c) s \<and> context_sort (f # c) s = s"

    then have fits: "context_fits c s" and hole: "context_sort c s = hole_sort f" and
      frame: "frame_sort f = s"
      by simp_all

    have "sort.less_eq s (context_sort c s)"
      using fits
      by (rule sort_le_context_sort)

    moreover have "sort.less_eq (context_sort c s) s"
      using hole_sort_leq_frame_sort[of f]
      unfolding hole frame .

    ultimately have "context_sort c s = s"
      using sort.order_antisym
      by blast

    then show "\<forall>f' \<in> set (f # c). hole_sort f' = s \<and> frame_sort f' = s"
      using Cons.IH fits hole frame
      by simp
  next
    assume "\<forall>f' \<in> set (f # c). hole_sort f' = s \<and> frame_sort f' = s"

    then show "context_fits (f # c) s \<and> context_sort (f # c) s = s"
      using Cons.IH
      by simp
  qed
qed

end


section \<open>Substitutions and variables of contexts\<close>

locale sorted_free_term_context_substitution =
  sorted_free_term_context where
    map_node = map_node and term_sort = term_sort and var_sort = var_sort and
    id_subst = id_subst and node_shape = node_shape and plug = plug +
  natural_framed_node_functor where
    map_node = map_node and term_sort = term_sort and node_shape = node_shape and plug = plug +
  frame: nonempty_to_set where to_set = frame_to_set +
  frame: is_ground_lifting where to_set = frame_to_set and sub_is_ground = is_ground +
  "context": is_ground_lifting where to_set = set and sub_is_ground = frame.is_ground +
  frame: vars_lifting where to_set = frame_to_set and sub_vars = all_vars +
  "context": vars_lifting where to_set = set and sub_vars = frame.vars +
  frame: functor_encoding where map = map_frame and encode = subst_arrow +
  "context": functor_encoding where
    map = "fun_map map" and encode = "\<lambda>\<sigma> a. frame.encoded_map a \<sigma>"
  for
    map_node :: "'node \<Rightarrow> 'arrow \<Rightarrow> 'node" and
    term_sort :: "'t \<Rightarrow> 'sort" and
    var_sort :: "'v \<Rightarrow> 'sort" and
    id_subst :: 'subst and
    node_shape :: "'node \<Rightarrow> 'shape" and
    plug :: "'frame \<Rightarrow> 't \<Rightarrow> 'node"

text \<open>The substitutions, variables and groundness of frames and of contexts, i.e.\ lists of frames,
  are liftings of those of the terms.\<close>

locale sorted_free_term_context_liftings = sorted_free_term_context_substitution
begin

sublocale frame: encoded_abstract_substitution_lifting where
  comp = comp_arrow and id = id_arrow and "apply" = apply_arrow and
  map = map_frame and to_set = frame_to_set and encode = subst_arrow and
  comp_subst = "(\<odot>)" and sub_subst = "(\<cdot>t)" and
  sub_is_ground = is_ground
  by unfold_locales (rule refl)

sublocale frame: substitution_action_lifting where
  comp_subst = "(\<odot>)" and sub_subst = "(\<cdot>t)" and
  sub_is_ground = is_ground and sub_vars = all_vars and subst = frame.subst and
  to_set = frame_to_set
  by unfold_locales

sublocale "context": endomap_abstract_substitution_lifting where
  map = List.map and to_set = set and comp_subst = "(\<odot>)" and
  sub_subst = frame.subst and sub_is_ground = frame.is_ground
  by unfold_locales

sublocale "context": substitution_action_lifting where
  comp_subst = "(\<odot>)" and sub_subst = frame.subst and
  sub_is_ground = frame.is_ground and sub_vars = frame.vars and subst = context.subst and
  to_set = set
  by unfold_locales

end

context sorted_free_term_context_substitution
begin

interpretation sorted_free_term_context_liftings
  by unfold_locales

no_named_notation subst: subst

named_notation frame_subst: frame.encoded_map
named_notation context_subst: context.encoded_map

lemma apply_context_subst:
  assumes "context_fits c (term_sort t)"
  shows "c\<langle>t\<rangle>\<^sub>s \<cdot>t \<sigma> = (c \<cdot>c \<sigma>)\<langle>t \<cdot>t \<sigma>\<rangle>\<^sub>s"
  using assms
proof (induction c rule: context_fits_induct)
  case Nil

  show ?case
    by simp
next
  case (Cons f c)

  have
    "(f # c)\<langle>t\<rangle>\<^sub>s \<cdot>t \<sigma> = Node (map_node (plug f c\<langle>t\<rangle>\<^sub>s) (subst_arrow \<sigma>))"
    by simp

  also have "\<dots> = Node (plug (f \<cdot>f \<sigma>) (c\<langle>t\<rangle>\<^sub>s \<cdot>t \<sigma>))"
    using Cons.hyps(2) frame.subst_def map_node_plug
    by presburger

  also have "\<dots> = ((f # c) \<cdot>c \<sigma>)\<langle>t \<cdot>t \<sigma>\<rangle>\<^sub>s"
    using Cons.IH
    by (simp add: context.subst_def)

  finally show ?case .
qed

lemma fits_context_subst:
  assumes "context_fits c (term_sort t)"
  shows "context_fits (c \<cdot>c \<sigma>) (term_sort (t \<cdot>t \<sigma>))"
  using assms
proof (induction c rule: context_fits_induct)
  case Nil

  show ?case
    by simp
next
  case (Cons f c)

  have "term_sort (c \<cdot>c \<sigma>)\<langle>t \<cdot>t \<sigma>\<rangle>\<^sub>s = hole_sort (f \<cdot>f \<sigma>)"
    using apply_context_subst[OF Cons.hyps(1)] Cons.hyps(2) frame.sort_apply frame.subst_def
      sort_subst
    by metis

  then show ?case
    using Cons.IH context.subst_def
    by (auto simp: term_sort_apply_context)
qed

text \<open>The context at a position of an instance is the instance of the context at the position.\<close>

lemma node_frame_subst:
  assumes "i < length (node_args n)"
  shows "node_frame (n \<cdot>n \<sigma>) i = node_frame n i \<cdot>f \<sigma>"
  unfolding frame.subst_def
  using sort_subst assms
  by (rule node_frame_map)

lemma context_at_subst:
  assumes "p \<in> positions t"
  shows "(t \<cdot>t \<sigma>) !\<^sub>c p = (t !\<^sub>c p) \<cdot>c \<sigma>"
  using assms
  by (induction t p rule: positions_induct) (simp_all add: node_frame_subst context.subst_def)

lemma all_vars_apply_context:
  assumes "context_fits c (term_sort t)"
  shows "all_vars c\<langle>t\<rangle>\<^sub>s = context.vars c \<union> all_vars t"
  using assms
proof (induction c rule: context_fits_induct)
  case Nil

  show ?case
    by (simp add: context.empty_is_ground context.is_ground_imp)
next
  case (Cons f c)

  have "node_to_set (plug f c\<langle>t\<rangle>\<^sub>s) = insert c\<langle>t\<rangle>\<^sub>s (frame_to_set f)"
    using Cons.hyps(2)
    by (simp add: node_to_set_plug)

  then have "all_vars (f # c)\<langle>t\<rangle>\<^sub>s = all_vars c\<langle>t\<rangle>\<^sub>s \<union> frame.vars f"
    unfolding apply_context_Cons all_vars_Node frame.vars_def
    by simp

  moreover have "context.vars (f # c) = frame.vars f \<union> context.vars c"
    unfolding context.vars_def
    by simp

  ultimately show ?case
    using Cons.IH
    by blast
qed

lemma is_ground_apply_context:
  assumes "context_fits c (term_sort t)"
  shows "is_ground c\<langle>t\<rangle>\<^sub>s \<longleftrightarrow> context.is_ground c \<and> is_ground t"
  using all_vars_apply_context[OF assms]
  by (simp add: context.is_ground_def context.vars_def frame.is_ground_def frame.vars_def)

end


section \<open>Grounding of contexts\<close>

locale plug_grounding =
  fixes
    Node :: "'node \<Rightarrow> 't" and
    plug :: "'frame \<Rightarrow> 't \<Rightarrow> 'node" and
    term_sort :: "'t \<Rightarrow> 'sort" and
    hole_sort :: "'frame \<Rightarrow> 'sort" and
    to_ground :: "'t \<Rightarrow> 't\<^sub>G" and
    frame_to_ground :: "'frame \<Rightarrow> 'frame\<^sub>G" and
    ground_Node :: "'node\<^sub>G \<Rightarrow> 't\<^sub>G" and
    ground_plug :: "'frame\<^sub>G \<Rightarrow> 't\<^sub>G \<Rightarrow> 'node\<^sub>G" and
    ground_term_sort :: "'t\<^sub>G \<Rightarrow> 'sort" and
    ground_hole_sort :: "'frame\<^sub>G \<Rightarrow> 'sort"
  assumes
    to_ground_plug:
      "\<And>f t. term_sort t = hole_sort f \<Longrightarrow>
        to_ground (Node (plug f t)) =
          ground_Node (ground_plug (frame_to_ground f) (to_ground t))" and
    ground_term_sort_to_ground [simp]: "\<And>t. ground_term_sort (to_ground t) = term_sort t" and
    ground_hole_sort_frame_to_ground [simp]:
      "\<And>f. ground_hole_sort (frame_to_ground f) = hole_sort f"

locale sorted_free_term_context_grounding =
  sorted_free_term_context_substitution +
  sorted_free_term_grounding +
  plug_grounding +
  ground: frame_context where Node = ground_Node and plug = ground_plug +
  frame: view where
    to = frame_to_ground and "from" = frame_from_ground and is_viewable = frame.is_ground +
  "context.ground": endomap_grounding_conversions where
    map_to_ground = List.map and map_from_ground = List.map and sub_subst = frame.encoded_map and
    sub_to_ground = frame_to_ground and sub_from_ground = frame_from_ground
  for frame_from_ground

text \<open>The grounding of frames and contexts.\<close>

locale sorted_free_term_context_grounding_liftings =
  sorted_free_term_context_grounding +
  sorted_free_term_context_liftings
begin

sublocale frame: grounding where
  subst = frame.subst and is_ground = frame.is_ground and
  to_ground = frame_to_ground and from_ground = frame_from_ground
  by unfold_locales

sublocale "context": endomap_grounding_lifting where
  map = List.map and to_set = set and comp_subst = "(\<odot>)" and
  sub_subst = frame.subst and sub_is_ground = frame.is_ground and
  ground_map = List.map and ground_to_set = set and
  map_to_ground = List.map and map_from_ground = List.map and
  sub_to_ground = frame_to_ground and sub_from_ground = frame_from_ground and
  sub_subst_to_ground = "\<lambda>f \<sigma>. frame_to_ground (f \<cdot>f \<sigma>)" and
  sub_subst_from_ground = "\<lambda>f _. frame_from_ground f" and
  sub_ground_subst = const
  by unfold_locales

end

context sorted_free_term_context_grounding
begin

interpretation sorted_free_term_context_grounding_liftings
  by unfold_locales

named_notation sorted_apply_ground_context: ground.apply_context

lemma frame_context_to_ground_eq: "context.ground.to c = map frame_to_ground c"
  by (rule context.to_ground_eq)

lemma frame_context_from_ground_eq: "context.ground.from c = map frame_from_ground c"
  by (rule context.from_ground_eq)

lemma term_sort_from_ground [simp]: "term_sort (from_ground t\<^sub>G) = ground_term_sort t\<^sub>G"
  using ground_term_sort_to_ground to_from
  by metis

lemma hole_sort_frame_from_ground [simp]:
  "hole_sort (frame_from_ground f\<^sub>G) = ground_hole_sort f\<^sub>G"
  using frame.to_from ground_hole_sort_frame_to_ground
  by metis

lemma to_ground_apply_context:
  assumes "context_fits c (term_sort t)"
  shows "to_ground c\<langle>t\<rangle>\<^sub>s = (context.to_ground c)\<langle>to_ground t\<rangle>\<^sub>G\<^sub>s"
  using assms
proof (induction c rule: context_fits_induct)
  case Nil

  show ?case
    by (simp add: context.to_ground_eq)
next
  case (Cons f c)

  have
    "to_ground (f # c)\<langle>t\<rangle>\<^sub>s =
      ground_Node (ground_plug (frame_to_ground f) (to_ground c\<langle>t\<rangle>\<^sub>s))"
    using Cons.hyps(2) to_ground_plug
    by simp

  then show ?case
    using Cons.IH context.to_ground_eq
    by fastforce
qed

lemma from_ground_apply_context:
  assumes "context_fits (context.from_ground c) (term_sort (from_ground t))"
  shows "from_ground c\<langle>t\<rangle>\<^sub>G\<^sub>s = (context.from_ground c)\<langle>from_ground t\<rangle>\<^sub>s"
proof -

  have "is_ground (context.from_ground c)\<langle>from_ground t\<rangle>\<^sub>s"
    using assms is_ground_apply_context
    by simp

  moreover have
    "to_ground (context.from_ground c)\<langle>from_ground t\<rangle>\<^sub>s = c\<langle>t\<rangle>\<^sub>G\<^sub>s"
    using assms to_ground_apply_context
    by simp

  ultimately show ?thesis
    using from_to
    by metis
qed

end


section \<open>Contexts of sort views\<close>

locale sorted_frame_context_view =
  sorted_frame_context where
    plug = plug and term_sort = term_sort +
  view: sort_view where
    to = to and "from" = "from" and sort = term_sort and view_sort = view_sort +
  context_view: view where
    to = context_to and "from" = context_from and
    is_viewable = "\<lambda>c. context_fits c view_sort \<and> context_sort c view_sort = view_sort" +
  context_view: left_monoid_action_homomorphism where
    comp = view_compose_context and neutral = view_hole and action = view_apply_context and
    comp' = "(@)" and neutral' = "[]" and action' = apply_context and
    monoid_embed = context_from and embed = "from"
  for
    plug :: "'frame \<Rightarrow> 'ts \<Rightarrow> 'node" and
    term_sort :: "'ts \<Rightarrow> 'sort" and
    view_sort :: 'sort and
    to :: "'ts \<Rightarrow> 't" and
    "from" :: "'t \<Rightarrow> 'ts" and
    context_to :: "'frame list \<Rightarrow> 'c" and
    context_from :: "'c \<Rightarrow> 'frame list" and
    view_apply_context :: "'c \<Rightarrow> 't \<Rightarrow> 't" and
    view_hole :: 'c and
    view_compose_context :: "'c \<Rightarrow> 'c \<Rightarrow> 'c"
begin

named_notation apply_context: view_apply_context
named_notation hole: view_hole
named_notation compose_context: view_compose_context

abbreviation is_view_context :: "'frame list \<Rightarrow> bool" where
  "is_view_context c \<equiv> context_fits c view_sort \<and> context_sort c view_sort = view_sort"

lemma is_view_context_append:
  assumes "is_view_context c" "is_view_context c'"
  shows "is_view_context (c @ c')"
  using assms
  by (simp add: context_fits_append)

lemmas from_view_hole [simp] = context_view.monoid_embed_neutral

lemmas from_view_compose_context [simp] = context_view.monoid_embed_comp

lemmas from_view_apply_context = context_view.embed_action

lemma view_apply_context_eq: "c\<langle>t\<rangle> = to (context_from c)\<langle>from t\<rangle>\<^sub>s"
  by (simp flip: from_view_apply_context)

lemma view_hole_eq: "\<box> = context_to []"
  by (simp flip: from_view_hole)

lemma view_compose_context_eq: "c \<circ>\<^sub>c c' = context_to (context_from c @ context_from c')"
  by (simp flip: from_view_compose_context)

lemma fits_view_context:
  assumes "term_sort t = view_sort"
  shows "context_fits (context_from c) (term_sort t)"
  using assms
  by simp

lemma sort_apply_view_context:
  assumes "term_sort t = view_sort"
  shows "term_sort (context_from c)\<langle>t\<rangle>\<^sub>s = view_sort"
  using assms
  by (simp add: term_sort_apply_context)

sublocale view_context: left_monoid_action_embedding where
  comp = view_compose_context and neutral = view_hole and action = view_apply_context and
  comp' = "(@)" and neutral' = "[]" and action' = apply_context and
  monoid_embed = context_from and embed = "from"
  by unfold_locales (simp_all add: inj_def)

sublocale view: "context" where
  apply_context = view_apply_context and hole = view_hole and
  compose_context = view_compose_context
  by unfold_locales

sublocale view: context_rewriting where
  apply_context = view_apply_context and hole = view_hole and
  compose_context = view_compose_context
  by unfold_locales

end

locale sorted_free_term_context_view =
  sorted_free_term_context where
    map_node = map_node and term_sort = term_sort and var_sort = var_sort and
    id_subst = id_subst and node_shape = node_shape and plug = plug +
  sorted_free_term_view where
    map_node = map_node and term_sort = term_sort and var_sort = var_sort and
    id_subst = id_subst and to = to and "from" = "from" +
  sorted_frame_context_view where
    Node = Node and plug = plug and term_sort = term_sort and hole_sort = hole_sort and
    to = to and "from" = "from" and context_to = context_to
  for
    map_node :: "'node \<Rightarrow> 'arrow \<Rightarrow> 'node" and
    term_sort :: "'ts \<Rightarrow> 'sort" and
    var_sort :: "'vs \<Rightarrow> 'sort" and
    id_subst :: 'subst and
    node_shape :: "'node \<Rightarrow> 'shape" and
    plug :: "'frame \<Rightarrow> 'ts \<Rightarrow> 'node" and
    to :: "'ts \<Rightarrow> 't" and
    "from" :: "'t \<Rightarrow> 'ts" and
    context_to :: "'frame list \<Rightarrow> 'c"
begin

text \<open>The laws of the view of the terms under names of their own: the grounding of the view
  contexts (@{locale context_monoid_grounding}) adds a view under the same qualifier, whose laws
  would shadow \<open>view.from_to\<close> and \<open>view.to_from\<close>.\<close>

lemmas view_from_to = local.view.from_to
lemmas view_to_from = local.view.to_from

sublocale view: injective_context where apply_context = view_apply_context
  by unfold_locales (simp add: view_apply_context_eq apply_context_inject term_sort_apply_context)

sublocale view: context_ident_iff_hole where
  apply_context = view_apply_context and hole = view_hole and
  compose_context = view_compose_context
proof unfold_locales
  fix c t
  assume "c\<langle>t\<rangle> = t"

  then show "c = \<box>"
    using context_view.to_from fits_view_context hole_if_apply_context_ident
      local.view.from_is_viewable local.view.from_to sort_apply_view_context view_apply_context_eq
      view_hole_eq
    by metis
qed

lemma is_view_context_context_at:
  assumes "term_sort t = view_sort" "p \<in> positions t" "term_sort (t !\<^sub>t p) = view_sort"
  shows "is_view_context (t !\<^sub>c p)"
proof -

  have fits: "context_fits (t !\<^sub>c p) (term_sort (t !\<^sub>t p))"
    using assms(2) refl
    by (rule fits_context_at)

  then show ?thesis
    using assms term_sort_apply_context[OF fits] apply_context_at_subterm_at
    by metis
qed

end


section \<open>Substitutions and variables of view contexts\<close>

locale sorted_free_term_context_view_substitution =
  sorted_free_term_context_view where
    map_node = map_node and var_sort = var_sort and
    id_subst = id_subst and node_shape = node_shape and plug = plug +
  sorted_free_term_context_substitution where
    map_node = map_node and var_sort = var_sort and
    id_subst = id_subst and node_shape = node_shape and plug = plug +
  view_context: right_monoid_action_homomorphism where
    comp = comp_arrow and neutral = id_arrow and action = view_context_map and
    comp' = comp_arrow and neutral' = id_arrow and
    action' = "\<lambda>c \<phi>. map (\<lambda>frame. map_frame frame \<phi>) c" and
    monoid_embed = id and embed = context_from +
  view_context: functor_encoding where map = view_context_map and encode = subst_arrow +
  context_view: view_sort_vars where
    all_vars = context.vars and var_sort = var_sort and to_var = to_var and
    from_view = context_from and view_sort = view_sort
  for
    map_node :: "'node \<Rightarrow> 'arrow \<Rightarrow> 'node" and
    var_sort :: "'vs \<Rightarrow> 'sort" and
    id_subst :: 'subst and
    node_shape :: "'node \<Rightarrow> 'shape" and
    plug :: "'frame \<Rightarrow> 'ts \<Rightarrow> 'node" and
    view_context_map
begin

named_notation term_context_subst: view_context.encoded_map

abbreviation view_context_is_ground where
  "view_context_is_ground c \<equiv> context.is_ground (context_from c)"

abbreviation view_context_all_vars where
  "view_context_all_vars c \<equiv> context.vars (context_from c)"

lemma from_view_context_subst: "context_from (c \<cdot>t\<^sub>c \<sigma>) = context_from c \<cdot>c \<sigma>"
  by (simp add: view_context.embed_action functor_encoding.encoded_map_def)

end

text \<open>The view contexts as a view of the contexts, for the proofs only.\<close>

locale sorted_free_term_context_view_liftings =
  sorted_free_term_context_view_substitution +
  sorted_free_term_context_liftings
begin

sublocale context_view: abstract_substitution_view where
  subst = context.subst and is_ground = context.is_ground and
  to_view = context_to and from_view = context_from and is_viewable = is_view_context and
  view_subst = view_context.encoded_map and view_is_ground = view_context_is_ground
proof unfold_locales
  fix c \<sigma>

  show "c \<cdot>t\<^sub>c \<sigma> = context_to (context_from c \<cdot>c \<sigma>)"
    by (metis context_view.to_from from_view_context_subst)
next
  fix c

  show "view_context_is_ground c \<longleftrightarrow> context.is_ground (context_from c)"
    by (rule refl)
next
  fix c \<sigma>
  assume "is_view_context c"

  then have "c \<cdot>c \<sigma> = context_from (context_to c \<cdot>t\<^sub>c \<sigma>)"
    unfolding from_view_context_subst
    by simp

  then show "is_view_context (c \<cdot>c \<sigma>)"
    by (metis context_view.from_is_viewable)
qed

sublocale context_view: substitution_action_view where
  subst = context.subst and is_ground = context.is_ground and all_vars = context.vars and
  to_view = context_to and from_view = context_from and is_viewable = is_view_context and
  view_subst = view_context.encoded_map and view_is_ground = view_context_is_ground and
  subst_to_view = context_view.subst_to_view and subst_from_view = context_view.subst_from_view and
  sort_vars = context_view.sort_vars
  by unfold_locales

end

context sorted_free_term_context_view_substitution
begin

interpretation sorted_free_term_context_view_liftings
  by unfold_locales

sublocale view: context_substitution where
  subst = "(\<cdot>t)" and is_ground = view_is_ground and
  context_subst = view_context.encoded_map and context_is_ground = view_context_is_ground and
  apply_context = view_apply_context and hole = view_hole and
  compose_context = view_compose_context
proof unfold_locales
  fix c t \<sigma>

  show "c\<langle>t\<rangle> \<cdot>t \<sigma> = (c \<cdot>t\<^sub>c \<sigma>)\<langle>t \<cdot>t \<sigma>\<rangle>"
    unfolding view_apply_context_eq view_subst_eq context_view.view_subst_eq
    using apply_context_subst fits_view_context sort_apply_view_context
    by (simp add: context_view.from_view_to_view_subst)
qed

sublocale view.apply_context: vars_operation where
  subst = "(\<cdot>t)" and vars = sort_vars and is_ground = view_is_ground and
  left_subst = view_context.encoded_map and left_is_ground = view_context_is_ground and
  left_vars = context_view.sort_vars and operation = view_apply_context
proof unfold_locales
  fix c t

  have "from c\<langle>t\<rangle> = (context_from c)\<langle>from t\<rangle>\<^sub>s"
    unfolding view_apply_context_eq
    using sort_apply_view_context local.view.from_is_viewable local.view.from_to
    by simp

  moreover have
    "all_vars (context_from c)\<langle>from t\<rangle>\<^sub>s =
      context.vars (context_from c) \<union> all_vars (from t)"
    using all_vars_apply_context fits_view_context local.view.from_is_viewable
    by simp

  ultimately have
    "vars view_sort (from c\<langle>t\<rangle>) =
      {x \<in> context.vars (context_from c). var_sort x = view_sort} \<union> vars view_sort (from t)"
    by auto

  then show "sort_vars c\<langle>t\<rangle> = context_view.sort_vars c \<union> sort_vars t"
    unfolding sort_vars_filter context_view.sort_vars_filter
    by blast
qed

text \<open>The same for the terms of the view sort with all their variables.\<close>

sublocale all_vars.view.apply_context: vars_operation where
  subst = "(\<cdot>t)" and vars = view_all_vars and is_ground = view_is_ground and
  left_subst = view_context.encoded_map and left_is_ground = view_context_is_ground and
  left_vars = view_context_all_vars and operation = view_apply_context
proof unfold_locales
  fix c

  show "view_context_is_ground c \<Longrightarrow> context.vars (context_from c) = {}"
    by (rule context.is_ground_imp)
next
  fix c t

  show "all_vars (from c\<langle>t\<rangle>) = context.vars (context_from c) \<union> all_vars (from t)"
    unfolding from_view_apply_context
    using all_vars_apply_context fits_view_context local.view.from_is_viewable
    by simp
qed

end


section \<open>Grounding of view contexts\<close>

locale sorted_free_term_context_view_grounding =
  sorted_free_term_context_view_substitution +
  sorted_free_term_view_update +
  sorted_free_term_view_grounding +
  sorted_free_term_context_grounding +
  view_grounding +
  ground: sorted_frame_context_view where
    Node = ground_Node and plug = ground_plug and term_sort = ground_term_sort and
    hole_sort = ground_hole_sort and frame_sort = ground_frame_sort and view_sort = view_sort and
    to = ground_to and "from" = ground_from and context_to = ground_context_to and
    context_from = ground_context_from and view_apply_context = apply_ground_context and
    view_hole = ground_hole and view_compose_context = compose_ground_context +
  context_to_ground: view_grounding where
    "from" = context_from and to_ground = context.ground.to and
    view_to_ground = view_context_to_ground and ground_from = ground_context_from +
  context_from_ground: view_grounding where
    "from" = ground_context_from and to_ground = context.ground.from and
    view_to_ground = view_context_from_ground and ground_from = context_from
  for
    ground_to ground_context_to ground_context_from apply_ground_context ground_hole
    compose_ground_context view_context_to_ground view_context_from_ground ground_frame_sort
begin

interpretation sorted_free_term_context_grounding_liftings
  by unfold_locales

named_notation apply_ground_context: apply_ground_context
named_notation ground_hole: ground_hole
named_notation compose_ground_context: compose_ground_context

lemma ground_fits_to_ground:
  assumes "context_fits c (term_sort t)"
  shows "ground.context_fits (context.to_ground c) (ground_term_sort (to_ground t))"
  using assms
proof (induction c rule: context_fits_induct)
  case Nil

  show ?case
    by (simp add: context.to_ground_eq)
next
  case (Cons f c)

  have "ground_term_sort (context.to_ground c)\<langle>to_ground t\<rangle>\<^sub>G\<^sub>s = hole_sort f"
    using Cons.hyps to_ground_apply_context ground_term_sort_to_ground
    by metis

  then show ?case
    using Cons.IH context.to_ground_eq
    by (auto simp: ground.term_sort_apply_context)
qed

lemma fits_from_ground:
  assumes "ground.context_fits c\<^sub>G (ground_term_sort t\<^sub>G)"
  shows "context_fits (context.from_ground c\<^sub>G) (term_sort (from_ground t\<^sub>G))"
  using assms
proof (induction c\<^sub>G rule: ground.context_fits_induct)
  case Nil

  show ?case
    by (simp add: context.from_ground_eq)
next
  case (Cons f\<^sub>G c\<^sub>G)

  have
    "term_sort (context.from_ground c\<^sub>G)\<langle>from_ground t\<^sub>G\<rangle>\<^sub>s = ground_hole_sort f\<^sub>G"
    using Cons.IH Cons.hyps from_ground_apply_context term_sort_from_ground
    by metis

  then show ?case
    using Cons.IH context.from_ground_eq
    by (auto simp: term_sort_apply_context)
qed

lemma is_view_context_to_ground:
  assumes "is_view_context c"
  shows "ground.is_view_context (context.to_ground c)"
proof -

  obtain t\<^sub>G where sort_t\<^sub>G: "ground_term_sort t\<^sub>G = view_sort"
    using ground.view.exists_viewable
    by blast

  then have fits: "context_fits c (term_sort (from_ground t\<^sub>G))"
    using assms
    by simp

  then have ground_fits: "ground.context_fits (context.to_ground c) (ground_term_sort t\<^sub>G)"
    using ground_fits_to_ground[OF fits]
    by simp

  have "ground_term_sort (context.to_ground c)\<langle>t\<^sub>G\<rangle>\<^sub>G\<^sub>s = view_sort"
    using assms sort_t\<^sub>G to_ground_apply_context[OF fits] term_sort_apply_context[OF fits]
      ground_term_sort_to_ground term_sort_from_ground to_from
    by metis

  then show ?thesis
    using ground_fits sort_t\<^sub>G ground.term_sort_apply_context[OF ground_fits]
    by metis
qed

lemma view_to_ground_eq: "view_to_ground t = ground_to (to_ground (from t))"
  using from_view_to_ground ground.view.to_from
  by metis

end

text \<open>The grounding of the view contexts as a view of the grounding of the contexts, for the
  proofs only.\<close>

locale sorted_free_term_context_view_grounding_liftings =
  sorted_free_term_context_view_grounding +
  sorted_free_term_context_view_liftings +
  sorted_free_term_context_grounding_liftings
begin

sublocale context_view: abstract_substitution_grounding_view where
  subst = context.subst and is_ground = context.is_ground and
  to_ground = context.to_ground and from_ground = context.from_ground and
  to_view = context_to and from_view = context_from and is_viewable = is_view_context and
  view_subst = view_context.encoded_map and view_is_ground = view_context_is_ground and
  view_to_ground = view_context_to_ground and view_from_ground = view_context_from_ground
proof unfold_locales
  fix c\<^sub>G

  show "view_context_to_ground (view_context_from_ground c\<^sub>G) = c\<^sub>G"
    by (rule ground.context_view.from_eq[THEN iffD1]) simp
next
  fix c
  assume ground: "view_context_is_ground c"

  show "view_context_from_ground (view_context_to_ground c) = c"
    by (rule context_view.from_eq[THEN iffD1]) (simp add: ground)
qed simp

end

context sorted_free_term_context_view_grounding
begin

interpretation sorted_free_term_context_view_grounding_liftings
  by unfold_locales

sublocale view: context_monoid_grounding where
  subst = view_subst and is_ground = view_is_ground and
  to_ground = view_to_ground and from_ground = view_from_ground and
  apply_context = view_apply_context and hole = view_hole and
  compose_context = view_compose_context and
  context_to_ground = view_context_to_ground and
  context_from_ground = view_context_from_ground and
  context_is_ground = view_context_is_ground
proof unfold_locales
  fix c t

  have fits: "context_fits (context_from c) (term_sort (from t))"
    by simp

  have
    "view_to_ground c\<langle>t\<rangle> =
      ground_to (to_ground (context_from c)\<langle>from t\<rangle>\<^sub>s)"
    unfolding view_apply_context_eq view_to_ground_eq
    by (simp add: term_sort_apply_context)

  also have
    "\<dots> =
      ground_to (context.to_ground (context_from c))\<langle>to_ground (from t)\<rangle>\<^sub>G\<^sub>s"
    using fits to_ground_apply_context
    by presburger

  also have "\<dots> = (view_context_to_ground c)\<langle>view_to_ground t\<rangle>\<^sub>G"
    unfolding ground.view_apply_context_eq
    by simp

  finally show
    "view_to_ground c\<langle>t\<rangle> =
      (view_context_to_ground c)\<langle>view_to_ground t\<rangle>\<^sub>G" .
next
  fix c t

  show "view_is_ground c\<langle>t\<rangle> \<longleftrightarrow> view_context_is_ground c \<and> view_is_ground t"
    unfolding view_apply_context_eq
    using is_ground_apply_context
    by (simp add: term_sort_apply_context)
next
  fix c\<^sub>G c\<^sub>G'

  show
    "view_context_from_ground (c\<^sub>G \<circ>\<^sub>c\<^sub>G c\<^sub>G') =
      view_context_from_ground c\<^sub>G \<circ>\<^sub>c view_context_from_ground c\<^sub>G'"
    by (rule context_view.from_eq[THEN iffD1]) (simp add: context.from_ground_eq)
qed


section \<open>Substitution updates\<close>

sublocale sorted_free_term_positions_update
  by unfold_locales

lemma view_rewrite_to_ground:
  assumes
    step: "(s, s') \<in> rewrite {(l, r)}" and
    l: "is_ground l" "term_sort l = view_sort" and
    r: "is_ground r" "term_sort r = view_sort" and
    s: "term_sort s = view_sort"
  shows
    "(view_to_ground (to s), view_to_ground (to s')) \<in>
      ground.view.rewrite_in_context {(view_to_ground (to l), view_to_ground (to r))}"
proof -

  obtain p \<sigma> where
    p: "p \<in> positions s" and s_p: "s !\<^sub>t p = l \<cdot>ts \<sigma>" and s': "s' = s\<lbrakk>p \<leftarrow> r \<cdot>ts \<sigma>\<rbrakk>"
    using step
    unfolding rewrite_def
    by blast

  have fits: "context_fits (s !\<^sub>c p) (term_sort l)"
    using p
    by (rule fits_context_at) (simp add: s_p l)

  have apply_l: "(s !\<^sub>c p)\<langle>l\<rangle>\<^sub>s = s"
    using p s_p l apply_context_at_subterm_at
    by auto

  have apply_r: "(s !\<^sub>c p)\<langle>r\<rangle>\<^sub>s = s'"
    using all_subst_ident_if_ground assms(4,5) l(1,2) p replace_at_context_at s' s_p
    by presburger

  have view_context: "is_view_context (s !\<^sub>c p)"
    using fits apply_l s l(2) term_sort_apply_context[OF fits]
    by metis

  have "(context_to (s !\<^sub>c p))\<langle>to l\<rangle> = to s"
    unfolding view_apply_context_eq
    using view_context apply_l l
    by simp

  moreover have "(context_to (s !\<^sub>c p))\<langle>to r\<rangle> = to s'"
    unfolding view_apply_context_eq
    using view_context apply_r r
    by simp

  ultimately show ?thesis
    using view.apply_context.to_ground_operation
      ground.view.context_mem_rewrite_in_context_if_mem_rewrite_rules
    by (metis singletonI)
qed

lemma view_rewrites_to_ground:
  assumes
    steps: "(s, s') \<in> (rewrite {(l, r)})\<^sup>+" and
    l: "is_ground l" "term_sort l = view_sort" and
    r: "is_ground r" "term_sort r = view_sort" and
    s: "term_sort s = view_sort"
  shows
    "(view_to_ground (to s), view_to_ground (to s')) \<in>
      (ground.view.rewrite_in_context {(view_to_ground (to l), view_to_ground (to r))})\<^sup>+"
  using steps
proof (induction rule: trancl_induct)
  case (base s')

  then show ?case
    using view_rewrite_to_ground l r s
    by blast
next
  case (step s' s'')

  have "term_sort s' = view_sort"
    using step.hyps(1) s l r rewrites_sort sorted_trs_def
    by (metis (mono_tags, lifting) rtrancl_eq_or_trancl singletonD split_conv)

  then show ?case
    using step view_rewrite_to_ground l r
    by (metis Transitive_Closure.trancl_into_trancl)
qed

text \<open>Updating a grounding substitution at a variable of the view sort with a ground term of the
  view sort rewrites the ground instances of the terms of the view sort with all their variables.\<close>

sublocale all_vars.view: based_subst_update_rewriting where
  subst = view_subst and vars = view_all_vars and is_ground = view_is_ground and
  base_subst = "(\<cdot>ts)" and base_vars = all_vars and base_is_ground = is_ground and
  is_viewable = view.is_view_sort and to_view = to and from_view = "from" and
  subst_to_view = subst_to_view and subst_from_view = subst_from_view and
  is_valid_update = is_sorted_update and to_ground = view_to_ground and
  from_ground = view_from_ground
proof unfold_locales
  fix t \<gamma> x
  assume t_\<gamma>: "view_is_ground (view_subst t \<gamma>)" and x: "x \<in> all_vars (from t)"

  have "is_ground (from t \<cdot>ts \<gamma>)"
    using t_\<gamma>
    unfolding from_view_subst .

  then show "is_ground (x \<cdot>vs \<gamma>)"
    using x all_vars.vars_grounded_if_is_grounding
    by blast
next
  fix t \<gamma> x u
  assume
    t_\<gamma>: "view_is_ground (view_subst t \<gamma>)" and
    u: "view_is_ground u" and
    x: "x \<in> all_vars (from t)" and
    x_is_view_sort: "term_sort (x \<cdot>vs id_subst) = view_sort"

  have vars: vars_exist
    using x occurs_var_vars_exist
    unfolding all_vars_def
    by blast

  have sort_x: "var_sort x = term_sort (from u)"
    using x_is_view_sort sort_apply_subst vars exists_nonground_iff_vars_exist
    by simp

  have ground_t: "is_ground (from t \<cdot>ts \<gamma>)"
    using t_\<gamma>
    unfolding from_view_subst .

  have ground_x: "is_ground (x \<cdot>vs \<gamma>)"
    using ground_t x all_vars.vars_grounded_if_is_grounding
    by blast

  have sort_x_\<gamma>: "term_sort (x \<cdot>vs \<gamma>) = view_sort"
    using sort_x sort_apply_subst vars exists_nonground_iff_vars_exist
    by simp

  have
    "(from t \<cdot>ts subst_update \<gamma> x (from u), from t \<cdot>ts \<gamma>) \<in>
      (rewrite {(from u, x \<cdot>vs \<gamma>)})\<^sup>+"
    using ground_t u x sort_x
    by (rule subst_update_rewrite_steps)

  then have
    "(view_to_ground (to (from t \<cdot>ts subst_update \<gamma> x (from u))),
      view_to_ground (to (from t \<cdot>ts \<gamma>))) \<in>
      (ground.view.rewrite_in_context
        {(view_to_ground (to (from u)), view_to_ground (to (x \<cdot>vs \<gamma>)))})\<^sup>+"
    using u ground_x sort_x_\<gamma>
    by (intro view_rewrites_to_ground) simp_all

  then show
    "(view_to_ground (view_subst t (subst_update \<gamma> x (from u))), view_to_ground (view_subst t \<gamma>)) \<in>
      (ground.view.rewrite_in_context {(view_to_ground u, view_to_ground (to (x \<cdot>vs \<gamma>)))})\<^sup>+"
    by (simp add: view_subst_eq)
qed

end


section \<open>Lifting subterms of ground instances\<close>

text \<open>With stratified sorts, a context of the view sort consists of frames of the view sort only
  (@{thm [source] stratified_free_term_context.sort_context_iff_frames}). Hence a subterm of the
  view sort in a ground instance of a term of the view sort is the instance of a non-variable
  subterm, or it lies in the instance of a variable of the view sort. Without stratification this
  fails: a context of the view sort can pass through a variable of another sort.\<close>

locale stratified_free_term_context_view_grounding =
  sorted_free_term_context_view_grounding +
  stratified_free_term_context
begin

sublocale all_vars.view: context_lifting where
  subst = "(\<cdot>t)" and vars = view_all_vars and is_ground = view_is_ground and
  base_subst = "(\<cdot>ts)" and base_vars = all_vars and base_is_ground = is_ground and
  is_viewable = view.is_view_sort and to_view = to and from_view = "from" and
  subst_to_view = subst_to_view and subst_from_view = subst_from_view and
  context_subst = view_context.encoded_map and context_is_ground = view_context_is_ground and
  apply_context = view_apply_context and hole = view_hole and
  compose_context = view_compose_context
proof unfold_locales
  fix t \<gamma> c\<^sub>G t\<^sub>G
  assume t_\<gamma>: "t \<cdot>t \<gamma> = c\<^sub>G\<langle>t\<^sub>G\<rangle>"

  let ?c\<^sub>G = "context_from c\<^sub>G"
  let ?p = "hole_position ?c\<^sub>G"

  have sort_t\<^sub>G: "term_sort (from t\<^sub>G) = view_sort"
    using local.view.from_is_viewable
    by simp

  have from_t_\<gamma>: "from t \<cdot>ts \<gamma> = ?c\<^sub>G\<langle>from t\<^sub>G\<rangle>\<^sub>s"
    using t_\<gamma> from_view_subst from_view_apply_context
    by metis

  have fits: "context_fits ?c\<^sub>G (term_sort (from t\<^sub>G))"
    using sort_t\<^sub>G
    by (rule fits_view_context)

  have p: "?p \<in> positions (from t \<cdot>ts \<gamma>)" and
    t_\<gamma>_p: "(from t \<cdot>ts \<gamma>) !\<^sub>t ?p = from t\<^sub>G" and
    t_\<gamma>_c: "(from t \<cdot>ts \<gamma>) !\<^sub>c ?p = ?c\<^sub>G"
    unfolding from_t_\<gamma>
    using fits
    by (rule hole_position_in_positions, rule subterm_at_hole_position,
        rule context_at_hole_position)

  show
    "(\<exists>c t'. t = c\<langle>t'\<rangle> \<and> \<not> base.is_Var (from t') \<and> t' \<cdot>t \<gamma> = t\<^sub>G \<and> c \<cdot>t\<^sub>c \<gamma> = c\<^sub>G) \<or>
      (\<exists>x c\<^sub>G'. x \<in> all_vars (from t) \<and> view.is_view_sort (x \<cdot>vs id_subst) \<and>
        to (x \<cdot>vs \<gamma>) = c\<^sub>G'\<langle>t\<^sub>G\<rangle>)"
  proof (cases "?p \<in> positions (from t) \<and> \<not> is_var (from t !\<^sub>t ?p)")
    case True

    then have p': "?p \<in> positions (from t)" and not_var: "\<not> is_var (from t !\<^sub>t ?p)"
      by simp_all

    let ?c = "context_to (from t !\<^sub>c ?p)"
    let ?t = "to (from t !\<^sub>t ?p)"

    have t_p_\<gamma>: "(from t !\<^sub>t ?p) \<cdot>ts \<gamma> = from t\<^sub>G"
      using subterm_at_subst[OF p'] t_\<gamma>_p
      by simp

    have sort_t_p: "term_sort (from t !\<^sub>t ?p) = view_sort"
      using t_p_\<gamma> sort_subst sort_t\<^sub>G
      by metis

    have view_context: "is_view_context (from t !\<^sub>c ?p)"
      using local.view.from_is_viewable p' sort_t_p
      by (intro is_view_context_context_at) simp_all

    have "from ?c\<langle>?t\<rangle> = from t"
      unfolding from_view_apply_context context_view.from_to[OF view_context]
        view_from_to[OF sort_t_p]
      using p'
      by (rule apply_context_at_subterm_at)

    then have t: "t = ?c\<langle>?t\<rangle>"
      by (metis view_to_from)

    have "\<not> base.is_Var (from ?t)"
      unfolding view_from_to[OF sort_t_p] exists_nonground_iff_vars_exist
      using not_var apply_subst_id_subst out_return
      by (metis sum.disc(1))

    moreover have "from (?t \<cdot>t \<gamma>) = from t\<^sub>G"
      unfolding from_view_subst view_from_to[OF sort_t_p]
      by (rule t_p_\<gamma>)

    then have "?t \<cdot>t \<gamma> = t\<^sub>G"
      by (metis view_to_from)

    moreover have "context_from (?c \<cdot>t\<^sub>c \<gamma>) = ?c\<^sub>G"
      unfolding from_view_context_subst context_view.from_to[OF view_context]
        context_at_subst[OF p', symmetric]
      by (rule t_\<gamma>_c)

    then have "?c \<cdot>t\<^sub>c \<gamma> = c\<^sub>G"
      by (metis context_view.to_from)

    ultimately show ?thesis
      using t
      by blast
  next
    case False

    obtain q q' x where
      p_q: "?p = q @ q'" and
      q: "q \<in> positions (from t)" and
      x: "out (from t !\<^sub>t q) = Inl x"
      using pos_into_subst[OF p False]
      by blast

    have t_q: "from t !\<^sub>t q = return x"
      using x
      by (rule out_Inl_imp_return)

    have vars_exist: vars_exist
      using x
      by blast

    have fits_q: "context_fits (from t !\<^sub>c q) (term_sort (return x))"
      using fits_context_at[OF q refl]
      unfolding t_q .

    have from_t: "(from t !\<^sub>c q)\<langle>return x\<rangle>\<^sub>s = from t"
      using apply_context_at_subterm_at[OF q]
      unfolding t_q .

    have x_in: "x \<in> all_vars (from t)"
      using all_vars_apply_context[OF fits_q] all_vars_return[OF vars_exist]
      unfolding from_t
      by simp

    have q_\<gamma>: "q \<in> positions (from t \<cdot>ts \<gamma>)"
      using q
      by (rule positions_subst)

    have t_\<gamma>_q: "(from t \<cdot>ts \<gamma>) !\<^sub>t q = x \<cdot>vs \<gamma>"
      using subterm_at_subst[OF q] vars_exist
      unfolding t_q
      by (simp add: subst_return)

    have q': "q' \<in> positions (x \<cdot>vs \<gamma>)" and x_\<gamma>_q': "(x \<cdot>vs \<gamma>) !\<^sub>t q' = from t\<^sub>G"
      using p t_\<gamma>_p positions_append[OF q_\<gamma>] subterm_at_append[OF q_\<gamma>]
      unfolding p_q t_\<gamma>_q
      by simp_all

    have fits_q': "context_fits ((x \<cdot>vs \<gamma>) !\<^sub>c q') (term_sort (from t\<^sub>G))"
      using fits_context_at[OF q' refl]
      unfolding x_\<gamma>_q' .

    have "sort.less_eq (var_sort x) view_sort"
      using sort_le_apply_context[OF fits_q] local.view.from_is_viewable
      unfolding from_t
      by (simp add: sort_return[OF vars_exist])

    moreover have "sort.less_eq view_sort (var_sort x)"
      using sort_le_apply_context[OF fits_q'] apply_context_at_subterm_at[OF q'] sort_t\<^sub>G
        sort_apply_subst vars_exist exists_nonground_iff_vars_exist
      unfolding x_\<gamma>_q'
      by simp

    ultimately have sort_x: "var_sort x = view_sort"
      by (rule sort.order_antisym)

    have sort_x_\<gamma>: "term_sort (x \<cdot>vs \<gamma>) = view_sort"
      using sort_x sort_apply_subst vars_exist exists_nonground_iff_vars_exist
      by simp

    have view_context: "is_view_context ((x \<cdot>vs \<gamma>) !\<^sub>c q')"
      using sort_x_\<gamma> q'
      by (rule is_view_context_context_at) (simp add: x_\<gamma>_q' sort_t\<^sub>G)

    have "from (context_to ((x \<cdot>vs \<gamma>) !\<^sub>c q'))\<langle>t\<^sub>G\<rangle> = x \<cdot>vs \<gamma>"
      unfolding from_view_apply_context context_view.from_to[OF view_context] x_\<gamma>_q'[symmetric]
      using q'
      by (rule apply_context_at_subterm_at)

    then have "to (x \<cdot>vs \<gamma>) = (context_to ((x \<cdot>vs \<gamma>) !\<^sub>c q'))\<langle>t\<^sub>G\<rangle>"
      by (metis view_to_from)

    moreover have "view.is_view_sort (x \<cdot>vs id_subst)"
      using sort_x vars_exist
      by (simp add: apply_subst_id_subst)

    ultimately show ?thesis
      using x_in
      by blast
  qed
qed

end


section \<open>Views of a maximal sort\<close>

text \<open>With stratified sorts, no variable of a term has a greater sort than the term. So a variable
  of a view whose sort is maximal occurs only in terms of the view.\<close>

locale stratified_free_term_context_view =
  sorted_free_term_context_view +
  stratified_free_term_context +
  assumes view_sort_maximal: "\<And>s. \<not> sort_less view_sort s"
begin

sublocale_ext all_vars.view: is_viewable_if_view_var
  via all_vars.view: based_substitution_all_vars_view
proof unfold_locales
  fix b x
  assume x: "x \<in> all_vars b" and view: "view.is_view_sort (x \<cdot>vs id_subst)"

  have "var_view.is_view_sort x"
    using x view occurs_var_vars_exist apply_subst.sort_apply_subst
    unfolding all_vars_def
    by simp

  then show "view.is_view_sort b"
    using var_sort_le_term_sort[OF x] view_sort_maximal
    by simp
qed

end

end
