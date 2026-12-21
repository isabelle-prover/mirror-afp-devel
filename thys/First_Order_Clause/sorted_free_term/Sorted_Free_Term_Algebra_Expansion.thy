theory Sorted_Free_Term_Algebra_Expansion
  imports Sorted_Free_Term_Algebra_Homomorphism
begin


section \<open>Expansions of operations along a homomorphism of signatures\<close>

text \<open>Operations for the source of a homomorphism of signatures expand to the target. A shape of the
  source keeps its operation. A shape that the target adds takes some value that all its entries
  allow: a value of the result type of every entry whose bound variables have the values of the
  arguments and whose argument types have the arguments as values. The types are read in the
  source, so the choice does not refer to the expansion itself.\<close>

locale sorted_free_term_operations_expansion =
  sorted_free_term_signature_homomorphism +
  sorted_free_term_operations
begin

definition new_values where
  "new_values sh' vs =
    {a. \<forall>xs As B \<alpha>. (xs, List.map type_embed As, type_embed B) \<in> sig' sh' \<longrightarrow>
      list_all2 (\<lambda>x v. pred_option (\<lambda>y. \<alpha> y = v) x) xs vs \<longrightarrow>
      list_all2 (\<lambda>A v. v \<in> type_elements A \<alpha>) As vs \<longrightarrow> a \<in> type_elements B \<alpha>}"

text \<open>The values of a shape with one entry are the values of the result type of this entry.\<close>

lemma new_values_single_entry:
  assumes "sig' sh' = {(xs, List.map type_embed As, type_embed B)}"
  shows
    "new_values sh' vs =
      {a. \<forall>\<alpha>. list_all2 (\<lambda>x v. pred_option (\<lambda>y. \<alpha> y = v) x) xs vs \<longrightarrow>
        list_all2 (\<lambda>A v. v \<in> type_elements A \<alpha>) As vs \<longrightarrow> a \<in> type_elements B \<alpha>}"
proof -

  have "As' = As \<and> B' = B"
    if "List.map type_embed As' = List.map type_embed As" "type_embed B' = type_embed B"
    for As' B'
    using that inj_type_embed
    by (metis inj_eq list.inj_map_strong)

  then show ?thesis
    unfolding new_values_def assms
    by blast
qed

definition expand_operation where
  "expand_operation sh' vs =
    (if sh' \<in> range shape_embed then operation (the_inv shape_embed sh') vs
     else (SOME a. a \<in> new_values sh' vs))"

lemma expand_operation_shape_embed: "expand_operation (shape_embed sh) = operation sh"
  by (simp add: expand_operation_def fun_eq_iff the_inv_f_f shape_embed.inj)

sublocale sorted_free_term_operations_homomorphism where operation' = expand_operation
  by unfold_locales (rule expand_operation_shape_embed)

end


section \<open>Expansions of algebras\<close>

text \<open>The expansion of an algebra is an algebra, if every entry of a shape that the target adds
  has argument types and a result type of the source, and if such a shape has a value that all
  its entries allow, whenever its arguments have values of the argument types of one of them. The
  restriction of the expansion is the algebra it expands.\<close>

locale sorted_free_term_algebra_expansion =
  sorted_free_term_operations_expansion +
  sorted_free_term_algebra +
  assumes
    new_argument_types:
      "\<And>sh' xs As B. sh' \<notin> range shape_embed \<Longrightarrow> (xs, As, B) \<in> sig' sh' \<Longrightarrow>
        As \<in> range (List.map type_embed)" and
    new_result_type:
      "\<And>sh' xs As B. sh' \<notin> range shape_embed \<Longrightarrow> (xs, As, B) \<in> sig' sh' \<Longrightarrow> B \<in> range type_embed" and
    new_values_nonempty:
      "\<And>sh' xs As B vs \<alpha>. sh' \<notin> range shape_embed \<Longrightarrow> (xs, As, B) \<in> sig' sh' \<Longrightarrow>
        list_all2 (\<lambda>x v. pred_option (\<lambda>y. \<alpha> y = v) x) xs vs \<Longrightarrow>
        list_all2 (\<lambda>A v. v \<in> target.type_elements A \<alpha>) As vs \<Longrightarrow> new_values sh' vs \<noteq> {}"
begin

sublocale_ext target: sorted_free_term_algebra
  via target: sorted_free_term_operations
proof unfold_locales
  fix sh' xs As B vs \<alpha>
  assume
    sig: "(xs, As, B) \<in> sig' sh'" and
    bound: "list_all2 (\<lambda>x v. pred_option (\<lambda>y. \<alpha> y = v) x) xs vs" and
    args: "list_all2 (\<lambda>A v. v \<in> target.type_elements A \<alpha>) As vs"

  show "expand_operation sh' vs \<in> target.type_elements B \<alpha>"
  proof (cases "sh' \<in> range shape_embed")
    case True

    then obtain sh where sh': "sh' = shape_embed sh"
      by blast

    obtain As\<^sub>0 B\<^sub>0 where
      sig\<^sub>0: "(xs, As\<^sub>0, B\<^sub>0) \<in> sig sh" and
      As: "As = List.map type_embed As\<^sub>0" and
      B: "B = type_embed B\<^sub>0"
      using sig
      unfolding sh' sig_shape_embed
      by auto

    have "list_all2 (\<lambda>A v. v \<in> type_elements A \<alpha>) As\<^sub>0 vs"
      using args
      unfolding As
      by (simp add: list_all2_map1 type_elements_type_embed)

    then have "operation sh vs \<in> type_elements B\<^sub>0 \<alpha>"
      using sig\<^sub>0 bound operation_respects_sig
      by blast

    then show ?thesis
      unfolding sh' B expand_operation_shape_embed type_elements_type_embed .
  next
    case False

    obtain As\<^sub>0 B\<^sub>0 where As: "As = List.map type_embed As\<^sub>0" and B: "B = type_embed B\<^sub>0"
      using new_argument_types[OF False sig] new_result_type[OF False sig]
      by blast

    have args\<^sub>0: "list_all2 (\<lambda>A v. v \<in> type_elements A \<alpha>) As\<^sub>0 vs"
      using args
      unfolding As
      by (simp add: list_all2_map1 type_elements_type_embed)

    have "new_values sh' vs \<noteq> {}"
      using new_values_nonempty[OF False sig bound args] .

    then have "(SOME a. a \<in> new_values sh' vs) \<in> new_values sh' vs"
      by (simp add: some_in_eq)

    then have "expand_operation sh' vs \<in> type_elements B\<^sub>0 \<alpha>"
      using False sig bound args\<^sub>0
      unfolding As B new_values_def expand_operation_def
      by auto

    then show ?thesis
      unfolding B type_elements_type_embed .
  qed
qed

sublocale_ext sorted_free_term_algebra_homomorphism
  via sorted_free_term_operations_homomorphism
  by unfold_locales

end

end
