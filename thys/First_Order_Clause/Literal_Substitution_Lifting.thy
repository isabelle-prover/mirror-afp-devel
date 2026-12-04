theory Literal_Substitution_Lifting
  imports
    Literal_Functor
    Abstract_Substitution.Substitution_Lifting_To_Multiset
begin


section \<open>Literals\<close>

text \<open>Literals as a lifting of their atoms: substitutions act on the atom and keep the
  polarity.\<close>

locale literal_substitution_lifting =
  endomap_abstract_substitution_lifting where map = map_literal and to_set = set_literal
begin

lemma subst_literal [simp]:
  "Pos a \<cdot> \<sigma> = Pos (a \<cdot>\<^sub>s \<sigma>)"
  "Neg a \<cdot> \<sigma> = Neg (a \<cdot>\<^sub>s \<sigma>)"
  "atm_of (l \<cdot> \<sigma>) = atm_of l \<cdot>\<^sub>s \<sigma>"
  unfolding subst_def
  using literal.map_sel
  by auto

lemma subst_literal_if [simp]:
  "(if b then Pos else Neg) a \<cdot> \<rho> = (if b then Pos else Neg) (a \<cdot>\<^sub>s \<rho>)"
  by simp

lemma subst_polarity_stable:
  shows
    subst_neg_stable [simp]: "is_neg (l \<cdot> \<sigma>) \<longleftrightarrow> is_neg l" and
    subst_pos_stable [simp]: "is_pos (l \<cdot> \<sigma>) \<longleftrightarrow> is_pos l"
  by (auto simp: subst_def)

declare literal.discI [intro]

lemma obtain_from_pos_literal_subst:
  assumes "l \<cdot> \<sigma> = Pos a'"
  obtains a
  where "l = Pos a" "a' = a \<cdot>\<^sub>s \<sigma>"
  using assms subst_pos_stable
  by (metis is_pos_def literal.sel(1) subst_literal(3))

lemma obtain_from_neg_literal_subst:
  assumes "l \<cdot> \<sigma> = Neg a'"
  obtains a
  where "l = Neg a" "a' = a \<cdot>\<^sub>s \<sigma>"
  using assms subst_neg_stable
  by (metis literal.collapse(2) literal.disc(2) literal.sel(2) subst_literal(3))

lemmas obtain_from_literal_subst = obtain_from_pos_literal_subst obtain_from_neg_literal_subst

lemma literal_is_ground_atom_is_ground [intro]:
  "is_ground l \<longleftrightarrow> sub_is_ground (atm_of l)"
  by (cases l) (auto simp: is_ground_def)

end

text \<open>The groundings of a literal are the groundings of its atom.\<close>

locale literal_grounding_lifting =
  literal_substitution_lifting +
  endomap_grounding_lifting where
    map = map_literal and to_set = set_literal and
    ground_map = map_literal and ground_to_set = set_literal and
    map_to_ground = map_literal and map_from_ground = map_literal
begin

sublocale_ext endomap_grounding_lifting_to_multiset where
  to_mset = mset_literal and ground_to_mset = mset_literal
  via endomap_grounding_lifting
  by unfold_locales (simp_all add: mset_literal_map_literal)

lemma literal_from_ground_atom_from_ground [simp]:
  "from_ground (Neg a\<^sub>G) = Neg (sub_from_ground a\<^sub>G)"
  "from_ground (Pos a\<^sub>G) = Pos (sub_from_ground a\<^sub>G)"
  unfolding from_ground_eq
  by simp_all

lemma literal_from_ground_polarity_stable [simp]:
  shows
    neg_literal_from_ground_stable: "is_neg (from_ground l\<^sub>G) \<longleftrightarrow> is_neg l\<^sub>G" and
    pos_literal_from_ground_stable: "is_pos (from_ground l\<^sub>G) \<longleftrightarrow> is_pos l\<^sub>G"
  unfolding from_ground_eq
  by simp_all

lemma literal_to_ground_atom_to_ground [simp]:
  "to_ground (Pos a) = Pos (sub_to_ground a)"
  "to_ground (Neg a) = Neg (sub_to_ground a)"
  unfolding to_ground_eq
  by simp_all

end

text \<open>The variables of a literal are the variables of its atom.\<close>

locale literal_substitution_action_lifting =
  literal_substitution_lifting +
  substitution_action_lifting where subst = subst and to_set = set_literal
begin

lemma vars_literal [simp]:
  "vars (Pos a) = sub_vars a"
  "vars (Neg a) = sub_vars a"
  "vars ((if b then Pos else Neg) a) = sub_vars a"
  unfolding vars_def
  by simp_all

end

end
