theory Uprod_Literal_Functor
  imports
    Literal_Functor
    Uprod_Extra
begin

type_synonym 't atom = "'t uprod"

type_synonym 't clause = "'t atom clause"

abbreviation Pos_Upair where
  "Pos_Upair t t' \<equiv> Pos (Upair t t')"

abbreviation Neg_Upair where
  "Neg_Upair t t' \<equiv> Neg (Upair t t')"

named_notation pos_upair: Pos_Upair and neg_upair: Neg_Upair

lemma true_lit_uprod_iff_true_lit_prod [simp]:
  assumes "sym I"
  shows
    "upair ` I \<TTurnstile>l t \<approx> t' \<longleftrightarrow> I \<TTurnstile>l Pos (t, t')"
    "upair ` I \<TTurnstile>l t !\<approx> t' \<longleftrightarrow> I \<TTurnstile>l Neg (t, t')"
  unfolding true_lit_simps uprod_mem_image_iff_prod_mem[OF \<open>sym I\<close>]
  by simp_all

lemma obtain_literal:
  obtains t t' where "l = t \<approx> t' \<or> l = t !\<approx> t'"
  by (metis uprod_exhaust literal.exhaust)

abbreviation uprod_literal_to_set :: "'a atom literal \<Rightarrow> 'a set" where
  "uprod_literal_to_set l \<equiv> \<Union>(set_uprod ` set_literal l)"

lemma uprod_literal_to_set_atm_of: "uprod_literal_to_set l = set_uprod (atm_of l)"
  by (cases l) auto

abbreviation map_uprod_literal  :: "('a \<Rightarrow> 'b) \<Rightarrow> 'a atom literal \<Rightarrow> 'b atom literal" where
  "map_uprod_literal f \<equiv> map_literal (map_uprod f)"

abbreviation uprod_literal_to_mset :: "'a atom literal \<Rightarrow> 'a multiset" where
  "uprod_literal_to_mset l \<equiv> \<Sum>\<^sub># (image_mset mset_uprod (mset_literal l))"

lemma uprod_literal_to_mset_Pos [simp]: "uprod_literal_to_mset (Pos a) = mset_uprod a"
  by simp

lemma uprod_literal_to_mset_Neg [simp]:
  "uprod_literal_to_mset (Neg a) = mset_uprod a + mset_uprod a"
  by simp

global_interpretation uprod_literal_to_mset: literal_encoding uprod_literal_to_mset
proof (unfold_locales, rule injI)
  fix l l' :: "'t atom literal"
  assume "uprod_literal_to_mset l = uprod_literal_to_mset l'"

  then show "l = l'"
    by
      (cases l; cases l')
      (simp_all add:
        inj_eq[OF inj_mset_uprod] inj_eq[OF inj_mset_plus_same]
        mset_uprod_plus_neq mset_uprod_plus_neq[THEN not_sym])
qed simp_all

text \<open>Literals of atoms are the composition of the literal and the atom functors.\<close>

global_interpretation uprod_literal_functor: endomap_natural_functor_conversion_composition where
  sub_map = map_uprod and sub_to_set = set_uprod and sub_map' = map_uprod and
  sub_to_set' = set_uprod and sub_map_to = map_uprod and sub_map_from = map_uprod and
  map = map_literal and to_set = set_literal and map' = map_literal and to_set' = set_literal and
  map_to = map_literal and map_from = map_literal
  by unfold_locales (auto intro: literal.map_cong0 uprod.map_cong0)

global_interpretation
  uprod_literal_functor: nonempty_to_set_composition where
    sub_to_set = set_uprod and to_set = set_literal +
  uprod_literal_functor: singleton_to_set_composition where
    sub_to_set = set_uprod and to_set = set_literal +
  uprod_literal_functor: finite_to_set_composition where
    sub_to_set = set_uprod and to_set = set_literal
  by unfold_locales

end
