theory Uprod_Literal_Substitution_Lifting
  imports
    Uprod_Literal_Functor
    Literal_Substitution_Lifting
begin


section \<open>Equational atoms\<close>

locale uprod_substitution_lifting =
  endomap_abstract_substitution_lifting where map = map_uprod and to_set = set_uprod
begin

lemma subst_atom [simp]:
  "Upair t\<^sub>1 t\<^sub>2 \<cdot> \<sigma> = Upair (t\<^sub>1 \<cdot>\<^sub>s \<sigma>) (t\<^sub>2 \<cdot>\<^sub>s \<sigma>)"
  unfolding subst_def
  by simp

lemma atom_is_ground_term_is_ground [simp]:
  "is_ground (Upair t\<^sub>1 t\<^sub>2) \<longleftrightarrow> sub_is_ground t\<^sub>1 \<and> sub_is_ground t\<^sub>2"
  by (simp add: is_ground_def)

lemma obtain_from_atom_subst:
  assumes "Upair t\<^sub>1' t\<^sub>2' = a \<cdot> \<sigma>"
  obtains t\<^sub>1 t\<^sub>2
  where "a = Upair t\<^sub>1 t\<^sub>2" "t\<^sub>1' = t\<^sub>1 \<cdot>\<^sub>s \<sigma>" "t\<^sub>2' = t\<^sub>2 \<cdot>\<^sub>s \<sigma>"
  using assms
  unfolding subst_def
  by (cases a) force

end

text \<open>The groundings of an atom are the groundings of its terms.\<close>

locale uprod_grounding_lifting =
  uprod_substitution_lifting +
  endomap_grounding_lifting where
    map = map_uprod and to_set = set_uprod and
    ground_map = map_uprod and ground_to_set = set_uprod and
    map_to_ground = map_uprod and map_from_ground = map_uprod
begin

sublocale_ext endomap_grounding_lifting_to_multiset where
  to_mset = mset_uprod and ground_to_mset = mset_uprod
  via endomap_grounding_lifting
  by unfold_locales (simp_all add: mset_uprod_image_mset)

lemma atom_from_ground_term_from_ground [simp]:
  "from_ground (Upair t\<^sub>G\<^sub>1 t\<^sub>G\<^sub>2) = Upair (sub_from_ground t\<^sub>G\<^sub>1) (sub_from_ground t\<^sub>G\<^sub>2)"
  by (simp add: from_ground_eq)

lemma atom_to_ground_term_to_ground [simp]:
  "to_ground (Upair t\<^sub>1 t\<^sub>2) = Upair (sub_to_ground t\<^sub>1) (sub_to_ground t\<^sub>2)"
  by (simp add: to_ground_eq)

end

text \<open>The variables of an atom are the variables of its terms.\<close>

locale uprod_substitution_action_lifting =
  uprod_substitution_lifting +
  substitution_action_lifting where subst = subst and to_set = set_uprod
begin

lemma vars_atom [simp]: "vars (Upair t\<^sub>1 t\<^sub>2) = sub_vars t\<^sub>1 \<union> sub_vars t\<^sub>2"
  by (simp add: vars_def)

end


section \<open>Literals with equality\<close>

text \<open>Literals over equational atoms are two stacked liftings: the literals lift the atoms, and
  the atoms lift the terms.\<close>

locale uprod_literal_substitution_lifting =
  atom: uprod_substitution_lifting +
  literal: literal_substitution_lifting where
    sub_subst = atom.subst and sub_is_ground = atom.is_ground
begin

no_named_notation subst: atom.subst
no_named_notation subst: literal.subst

named_notation atom_subst: atom.subst
named_notation literal_subst: literal.subst

lemma obtain_from_pos_literal_subst:
  assumes "l \<cdot>l \<sigma> = t\<^sub>1' \<approx> t\<^sub>2'"
  obtains t\<^sub>1 t\<^sub>2
  where "l = t\<^sub>1 \<approx> t\<^sub>2" "t\<^sub>1' = t\<^sub>1 \<cdot>\<^sub>s \<sigma>" "t\<^sub>2' = t\<^sub>2 \<cdot>\<^sub>s \<sigma>"
  using assms atom.obtain_from_atom_subst literal.subst_pos_stable
  by (metis is_pos_def literal.sel(1) literal.subst_literal(3))

lemma obtain_from_neg_literal_subst:
  assumes "l \<cdot>l \<sigma> = t\<^sub>1' !\<approx> t\<^sub>2'"
  obtains t\<^sub>1 t\<^sub>2
  where "l = t\<^sub>1 !\<approx> t\<^sub>2" "t\<^sub>1 \<cdot>\<^sub>s \<sigma> = t\<^sub>1'" "t\<^sub>2 \<cdot>\<^sub>s \<sigma> = t\<^sub>2'"
  using assms atom.obtain_from_atom_subst literal.subst_neg_stable
  by (metis literal.collapse(2) literal.disc(2) literal.sel(2) literal.subst_literal(3))

lemmas obtain_from_literal_subst = obtain_from_pos_literal_subst obtain_from_neg_literal_subst

lemma literal_subst_eq_map_uprod_literal: "l \<cdot>l \<sigma> = map_uprod_literal (\<lambda>t. t \<cdot>\<^sub>s \<sigma>) l"
  unfolding literal.subst_def
  unfolding atom.subst_def ..

lemma literal_is_ground_uprod_literal_to_set:
  "literal.is_ground l \<longleftrightarrow> (\<forall>t \<in> uprod_literal_to_set l. sub_is_ground t)"
  unfolding literal.is_ground_def atom.is_ground_def
  by simp

end

text \<open>The groundings of a literal over equational atoms are the groundings of its terms.\<close>

locale uprod_literal_grounding_lifting =
  uprod_literal_substitution_lifting +
  atom: uprod_grounding_lifting +
  literal: literal_grounding_lifting where
    sub_subst = atom.subst and sub_is_ground = atom.is_ground and
    sub_to_ground = atom.to_ground and sub_from_ground = atom.from_ground and
    sub_subst_to_ground = atom.ground.subst_to and
    sub_subst_from_ground = atom.ground.subst_from and
    sub_ground_subst = atom.ground.subst'
begin

lemma literal_to_ground_eq_map_uprod_literal:
  "literal.to_ground l = map_uprod_literal sub_to_ground l"
  unfolding literal.to_ground_eq atom.to_ground_eq ..

lemma literal_from_ground_eq_map_uprod_literal:
  "literal.from_ground l\<^sub>G = map_uprod_literal sub_from_ground l\<^sub>G"
  unfolding literal.from_ground_eq atom.from_ground_eq ..

end

text \<open>The variables of a literal over equational atoms are the variables of its terms.\<close>

locale uprod_literal_substitution_action_lifting =
  uprod_literal_substitution_lifting +
  atom: uprod_substitution_action_lifting +
  literal: literal_substitution_action_lifting where
    sub_subst = atom.subst and sub_is_ground = atom.is_ground and sub_vars = atom.vars
begin

lemma literal_vars_eq_uprod_literal_to_set:
  "literal.vars l = \<Union> (sub_vars ` uprod_literal_to_set l)"
  unfolding literal.vars_def atom.vars_def
  by simp

end

text \<open>Both liftings of a substitution and of a grounding of terms to equational atoms and literals,
  as entailment needs them.\<close>

locale uprod_literal_liftings =
  uprod_literal_grounding_lifting +
  uprod_literal_substitution_action_lifting

end
