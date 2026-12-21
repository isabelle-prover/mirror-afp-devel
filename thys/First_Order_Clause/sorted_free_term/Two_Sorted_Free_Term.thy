theory Two_Sorted_Free_Term
  imports
    Two_Sorted_Node_Functor
    Sorted_Free_Term_Unification
    Abstract_Substitution.Two_Sorted_Substitution
begin


section \<open>Free terms of two sorts\<close>

fun out_sum :: "('a \<Rightarrow> 'v + 'n) \<Rightarrow> ('b \<Rightarrow> 'w + 'm) \<Rightarrow> 'a + 'b \<Rightarrow> ('v + 'w) + ('n + 'm)" where
  "out_sum f g (Inl a) = map_sum Inl Inl (f a)"
| "out_sum f g (Inr b) = map_sum Inr Inr (g b)"

text \<open>The terms of two sorts are the sum of the free terms of each sort: the terms of the first sort
  over the nodes of the first sort and the terms of the second sort over the nodes of the second
  sort and their arguments of the second sort. Both sorts have variables, and the substitutions of a
  sort are functions on its variables. The substitutions of the first sort also act on the terms of
  the second sort, on the arguments of the first sort of their nodes.\<close>

locale two_sorted_free_term =
  two_sorted_natural_framed_node_functor where
    left_node_to_set = left_node_to_set and right_bimap = right_bimap +
  left: sorted_free_term where
    apply_arrow = fun_apply and id_arrow = id and comp_arrow = "(\<circ>>)" and
    node_to_set = left_node_to_set and map_node = left_map_node and term_sort = "const ()" and
    node_sort = "const ()" and var_sort = "const ()" and return = left_return and
    Node = left_Node and out = left_out and apply_subst = fun_apply and
    subst_arrow = "\<lambda>f a. first_apply a f" and comp_subst = first_comp and id_subst = left_return +
  right: sorted_free_term where
    apply_arrow = fun_apply and id_arrow = id and comp_arrow = "(\<circ>>)" and
    node_to_set = right_second_to_set and map_node = "\<lambda>n g. right_bimap (\<lambda>a. a) g n" and
    term_sort = "const ()" and node_sort = "const ()" and var_sort = "const ()" and
    return = right_return and Node = right_Node and out = right_out and apply_subst = fun_apply and
    subst_arrow = "\<lambda>g b. second_apply b g" and comp_subst = second_comp and id_subst = right_return
  for
    left_node_to_set :: "'ln \<Rightarrow> 'a set" and
    right_bimap :: "('a \<Rightarrow> 'a) \<Rightarrow> ('b \<Rightarrow> 'b) \<Rightarrow> 'rn \<Rightarrow> 'rn" and
    left_return :: "'v \<Rightarrow> 'a" and right_return :: "'w \<Rightarrow> 'b" and
    left_Node and right_Node and left_out and right_out and
    first_comp :: "('v \<Rightarrow> 'a) \<Rightarrow> ('v \<Rightarrow> 'a) \<Rightarrow> 'v \<Rightarrow> 'a" and
    second_comp :: "('w \<Rightarrow> 'b) \<Rightarrow> ('w \<Rightarrow> 'b) \<Rightarrow> 'w \<Rightarrow> 'b" and
    first_apply :: "'a \<Rightarrow> ('v \<Rightarrow> 'a) \<Rightarrow> 'a" and
    second_apply :: "'b \<Rightarrow> ('w \<Rightarrow> 'b) \<Rightarrow> 'b" +
  assumes
    left_vars_exist: "\<exists>a x. left_out a = Inl x" and
    right_vars_exist: "\<exists>b x. right_out b = Inl x"
begin

text \<open>The sum of the terms of both sorts is built from the variables and nodes of both sorts. The
  children of a term of the first sort are of the first sort, so the children of the sum are
  well-founded.\<close>

sublocale sorted_free_term_structure where
  node_to_set = to_set and term_sort = sort and node_sort = sort and
  return = "map_sum left_return right_return" and Node = "map_sum left_Node right_Node" and
  out = "out_sum left_out right_out" and var_sort = sort
proof unfold_locales
  fix x y :: "_ + _" and n :: "_ + _" and e :: "_ + _"

  show "out_sum left_out right_out (map_sum left_return right_return x) = Inl x"
    by (cases x) (simp_all add: left_vars_exist right_vars_exist)

  show "sort (map_sum left_return right_return x) = sort x"
    by (cases x) simp_all

  show "out_sum left_out right_out (map_sum left_Node right_Node n) = Inr n"
    by (cases n) simp_all

  show "sort (map_sum left_Node right_Node n) = sort n"
    by (cases n) simp_all

  show "map_sum left_return right_return x = map_sum left_return right_return y \<longleftrightarrow> x = y"
    by (cases x; cases y) (simp_all add: left_vars_exist right_vars_exist)

  show
    "case_sum (map_sum left_return right_return) (map_sum left_Node right_Node)
      (out_sum left_out right_out e) = e"
  proof (cases e)
    case (Inl a)

    then show ?thesis
      using left.out_inverse[of a]
      by (cases "left_out a") simp_all
  next
    case (Inr b)

    then show ?thesis
      using right.out_inverse[of b]
      by (cases "right_out b") simp_all
  qed

  show "wf {(e, map_sum left_Node right_Node n) | e n. e \<in> to_set n}"
  proof (rule wfUNIVI)
    fix P :: "'a + 'b \<Rightarrow> bool" and e :: "'a + 'b"
    assume
      "\<forall>e. (\<forall>e'. (e', e) \<in> {(e, map_sum left_Node right_Node n) | e n. e \<in> to_set n} \<longrightarrow> P e') \<longrightarrow>
        P e"

    then have step: "P e"
      if "\<And>e' n. e = map_sum left_Node right_Node n \<Longrightarrow> e' \<in> to_set n \<Longrightarrow> P e'" for e
      using that
      by blast

    have left: "P (Inl a)" for a
    proof (induction a rule: left.term_induct)
      case (return x)

      show ?case
      proof (rule step)
        fix e' n
        assume "Inl (left_return x) = map_sum left_Node right_Node n"

        then show "P e'"
          by (cases n) (simp_all add: left_vars_exist)
      qed
    next
      case (Node m)

      show ?case
      proof (rule step)
        fix e' n
        assume "Inl (left_Node m) = map_sum left_Node right_Node n" "e' \<in> to_set n"

        then show "P e'"
          using Node.IH
          by (cases n) auto
      qed
    qed

    have right: "P (Inr b)" for b
    proof (induction b rule: right.term_induct)
      case (return x)

      show ?case
      proof (rule step)
        fix e' n
        assume "Inr (right_return x) = map_sum left_Node right_Node n"

        then show "P e'"
          by (cases n) (simp_all add: right_vars_exist)
      qed
    next
      case (Node m)

      show ?case
      proof (rule step)
        fix e' n
        assume "Inr (right_Node m) = map_sum left_Node right_Node n" "e' \<in> to_set n"

        then show "P e'"
          using Node.IH left
          by (cases n) (auto simp: second_node.to_set_def)
      qed
    qed

    show "P e"
      using left right
      by (cases e) simp_all
  qed
qed

text \<open>The substitutions of the first sort act on the terms of the second sort through the
  arguments of the first sort of their nodes.\<close>

definition lifted_apply :: "'b \<Rightarrow> ('v \<Rightarrow> 'a) \<Rightarrow> 'b" where
  "lifted_apply b f =
    right.term_rec right_return (\<lambda>n r. right_Node (right_bimap (\<lambda>a. first_apply a f) r n)) b"

lemma lifted_apply_return [simp]: "lifted_apply (right_return x) f = right_return x"
  by (simp add: lifted_apply_def right_vars_exist)

lemma lifted_apply_Node [simp]:
  "lifted_apply (right_Node n) f =
    right_Node (right_bimap (\<lambda>a. first_apply a f) (\<lambda>b. lifted_apply b f) n)"
  unfolding lifted_apply_def right.term_rec_Node
  by (auto intro: second_node.bimap_cong0)

definition act :: "('w \<Rightarrow> 'b) \<Rightarrow> ('v \<Rightarrow> 'a) \<Rightarrow> 'w \<Rightarrow> 'b" where
  "act g f x = lifted_apply (g x) f"

text \<open>The action laws of the lifted application follow by induction over the terms of the second
  sort.\<close>

sublocale two_sorted_variable_substitution_update where
  first_comp = first_comp and second_comp = second_comp and first_apply = first_apply and
  lifted_apply = lifted_apply and second_apply = second_apply and first_id = left_return and
  second_id = right_return and act = act and first_apply_subst = fun_apply and
  second_apply_subst = fun_apply and first_subst_update = fun_upd and second_subst_update = fun_upd
proof unfold_locales

  show lifted_apply_comp: "lifted_apply b (first_comp f f') = lifted_apply (lifted_apply b f) f'"
    for b f f'
  proof (induction b rule: right.term_induct)
    case (Node n)

    then show ?case
      by (auto simp: second_node.bimap_comp comp_def intro!: second_node.bimap_cong0)
  qed simp

  show lifted_apply_id: "lifted_apply b left_return = b" for b
    by (induction b rule: right.term_induct) simp_all

  show lifted_apply_second_apply:
    "lifted_apply (second_apply b g) f = second_apply (lifted_apply b f) (act g f)" for b f g
  proof (induction b rule: right.term_induct)
    case (return x)

    then show ?case
      by (simp add: act_def right.subst_return)
  next
    case (Node n)

    then show ?case
      by (auto simp: second_node.bimap_comp comp_def intro!: second_node.bimap_cong0)
  qed

  show
    "act g (first_comp f f') = act (act g f) f'"
    "act g left_return = g"
    "act (second_comp g g') f = second_comp (act g f) (act g' f)"
    for g g' f f'
    by (simp_all add: fun_eq_iff act_def lifted_apply_comp lifted_apply_id lifted_apply_second_apply
        right.apply_subst.comp_subst_iff[OF right_vars_exist])
qed (simp_all add: fun_eq_iff act_def left.subst_return[OF left_vars_exist]
    right.subst_return[OF right_vars_exist])

text \<open>The sum of the terms is a free term whose substitutions are the pairs of substitutions.\<close>

sublocale_ext sorted_free_term_update where
  apply_arrow = endomap_pair.apply and id_arrow = endomap_pair.id and
  comp_arrow = endomap_pair.comp and map_node = map and apply_subst = apply_subst and
  subst_arrow = arrow and comp_subst = comp and id_subst = id and subst_update = subst_update
  via sorted_free_term_structure
proof unfold_locales
  fix x :: "_ + _" and n :: "_ + _" and \<sigma> :: "(_ \<Rightarrow> _) \<times> (_ \<Rightarrow> _)"

  show "apply_subst x id = map_sum left_return right_return x"
    by (cases x) (simp_all add: id_def)

  show "endomap_pair.apply (map_sum left_return right_return x) (arrow \<sigma>) = apply_subst x \<sigma>"
    by
      (cases x)
      (simp_all add:
        arrow_def left_vars_exist right_vars_exist left.subst_return right.subst_return)

  show
    "endomap_pair.apply (map_sum left_Node right_Node n) (arrow \<sigma>) =
      map_sum left_Node right_Node (map n (arrow \<sigma>))"
    by (cases n) (simp_all add: arrow_def second_node.bimap_comp o_def second_node.map_def)
qed

sublocale_ext sorted_free_term_unification where subst_of = "subst_update id"
  via sorted_free_term, rigid_node_functor
  by unfold_locales

end


subsection \<open>Homomorphisms of free terms of two sorts\<close>

text \<open>A homomorphism of free terms of two sorts maps the terms of each sort, over the same
  variables, along a homomorphism of the nodes of both sorts
  (\<^locale>\<open>two_sorted_rigid_node_functor_homomorphism\<close>). The sum of the two maps is a
  homomorphism of the free terms of the sum; the substitutions, pairs of functions, are mapped by
  composing with the maps. This is the only place where the two sorts are taken apart.\<close>

locale two_sorted_free_term_homomorphism =
  two_sorted_free_term where
    first = first and second = second and left_return = left_return and
    right_return = right_return +
  target: two_sorted_free_term where
    first = first and second = second and left_map_node = left_map_node' and
    right_first_to_set = right_first_to_set' and right_second_to_set = right_second_to_set' and
    left_node_shape = left_node_shape' and left_node_args = left_node_args' and
    right_node_shape = right_node_shape' and right_node_args = right_node_args' and
    left_node_update = left_node_update' and right_node_update = right_node_update' and
    left_plug = left_plug' and left_node_frame = left_node_frame' and
    left_frame_index = left_frame_index' and right_plug = right_plug' and
    right_node_frame = right_node_frame' and right_frame_index = right_frame_index' and
    right_hole_sort = right_hole_sort' and left_frame_to_set = left_frame_to_set' and
    left_map_frame = left_map_frame' and right_frame_to_set = right_frame_to_set' and
    right_map_frame = right_map_frame' and left_node_to_set = left_node_to_set' and
    right_bimap = right_bimap' and left_return = left_return' and right_return = right_return' and
    left_Node = left_Node' and right_Node = right_Node' and left_out = left_out' and
    right_out = right_out' and first_comp = first_comp' and second_comp = second_comp' and
    first_apply = first_apply' and second_apply = second_apply' +
  two_sorted_rigid_node_functor_homomorphism where first = first and second = second
  for
    first second :: 'sort and
    left_return :: "'v \<Rightarrow> 'a" and
    right_return :: "'w \<Rightarrow> 'b" and
    left_return' :: "'v \<Rightarrow> 'a'" and
    right_return' :: "'w \<Rightarrow> 'b'" and
    left_node_update' right_node_update' left_plug' left_node_frame' left_frame_index' right_plug'
    right_node_frame' right_frame_index' right_hole_sort' left_frame_to_set' left_map_frame'
    right_frame_to_set' right_map_frame' left_Node' right_Node' left_out' right_out' first_comp'
    second_comp' first_apply' second_apply' +
  assumes
    left_out_embed:
      "\<And>a. left_out' (left_embed a) = map_sum (\<lambda>x. x) left_node_embed (left_out a)" and
    right_out_embed:
      "\<And>b. right_out' (right_embed b) = map_sum (\<lambda>x. x) right_node_embed (right_out b)"
begin

sublocale_ext sorted_free_term_homomorphism where
  subst_embed = "map_prod ((\<circ>) left_embed) ((\<circ>) right_embed)"
  via rigid_node_functor_homomorphism, rigid_sorted_free_term, target: rigid_sorted_free_term
proof unfold_locales
  fix t :: "'a + 'b"

  show
    "out_sum left_out' right_out' (map_sum left_embed right_embed t) =
      map_sum (\<lambda>x. x) (map_sum left_node_embed right_node_embed) (out_sum left_out right_out t)"
    by (cases t) (simp_all add: left_out_embed right_out_embed sum.map_comp o_def)

  show "sort (map_sum left_embed right_embed t) = sort t"
    by (cases t) simp_all
next

  show vars_exist
  proof -

    obtain a x where "left_out a = Inl x"
      using left_vars_exist
      by blast

    then have "out_sum left_out right_out (Inl a) = Inl (Inl x)"
      by simp

    then show ?thesis
      by blast
  qed
next
  fix x :: "'v + 'w" and \<sigma>

  show
    "target.apply_subst x (map_prod ((\<circ>) left_embed) ((\<circ>) right_embed) \<sigma>) =
      map_sum left_embed right_embed (apply_subst x \<sigma>)"
    by (cases x) simp_all
qed

end

end
