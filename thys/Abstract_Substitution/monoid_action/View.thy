theory View
  imports Monoid_Action
begin

locale view =
  fixes to :: "'a \<Rightarrow> 'b" and "from" :: "'b \<Rightarrow> 'a" and is_viewable :: "'a \<Rightarrow> bool"
  assumes
    to_from [simp]: "\<And>b. to (from b) = b" and
    from_to [simp]: "\<And>a. is_viewable a \<Longrightarrow> from (to a) = a" and
    from_is_viewable [simp]: "\<And>b. is_viewable (from b)"
begin

lemma range_from: "range from = {a. is_viewable a}"
proof -

  have "\<exists>b. from b = a" if "is_viewable a" for a
    by (metis that from_to)

  then show "range from = {a . is_viewable a}"
    by auto
qed

lemma to_from_id [simp]: "to \<circ> from = id"
  by auto

lemma surj_to: "surj to"
  by (metis rangeI to_from UNIV_eq_I)

lemma inj_from: "inj_on from domain"
  by (metis to_from inj_onI)

lemma inj_on_to: "inj_on to (from ` domain)"
  unfolding inj_on_def
  by simp

lemma bij_betw_to: "bij_betw to (from ` domain) domain"
  by (metis bij_betw_comp_iff bij_betw_id inj_from inj_on_imp_bij_betw to_from_id)

lemma bij_betw_from: "bij_betw from domain (from ` domain)"
  by (simp add: bij_betw_def inj_from)

lemma is_viewable_iff_in_range_from: "is_viewable a \<longleftrightarrow> a \<in> range from"
  using range_from
  by simp

corollary obtain_view:
  assumes "is_viewable a"
  obtains b where "from b = a"
  using assms from_to
  by blast

lemma from_eq [simp]: "from b = from b' \<longleftrightarrow> b = b'"
  by (metis to_from)

lemma to_eq [simp]:
  assumes "is_viewable a" "is_viewable a'"
  shows "to a = to a' \<longleftrightarrow> a = a'"
  using assms obtain_view
  by fastforce

lemma exists_viewable: "\<exists>a. is_viewable a"
  using from_is_viewable
  by blast

end

locale view_conversion =
  view where to = to and "from" = "from" +

  view': view where
    to = to' and "from" = from' and is_viewable = is_viewable' +

  conversion: view where
    to = convert_to and "from" = convert_from and is_viewable = is_convertible
  for
    to :: "'a \<Rightarrow> 'b" and
    "from" :: "'b \<Rightarrow> 'a" and

  to' :: "'a \<Rightarrow> 'a'" and
  from' :: "'a' \<Rightarrow> 'a" and
  is_viewable' :: "'a \<Rightarrow> bool" and

  convert_to :: "'b \<Rightarrow> 'b'" and
  convert_from :: "'b' \<Rightarrow> 'b" and
  is_convertible :: "'b \<Rightarrow> bool" +
  fixes
     is_convertible' :: "'a' \<Rightarrow> bool"
  assumes
    is_convertible_iff: "\<And>b. is_convertible b = is_viewable' (from b)" and
    is_convertible'_iff: "\<And>a. is_convertible' a = is_viewable (from' a)"
begin

definition convert_to' :: "'a' \<Rightarrow> 'b'" where
  "convert_to' a \<equiv> convert_to (to (from' a))"

definition convert_from' :: "'b' \<Rightarrow> 'a'" where
  "convert_from' b \<equiv> to' (from (convert_from b))"

sublocale conversion': view where
  to = convert_to' and "from" = convert_from' and is_viewable = is_convertible'
  using conversion.from_is_viewable is_convertible_iff is_convertible'_iff
  by unfold_locales (auto simp: convert_to'_def convert_from'_def)

end

locale arrow_view =
  conditional_right_monoid_action_conversion where
    apply_to = apply_to and apply_from = apply_from and is_convertible = is_viewable +
  view where to = to and "from" = "from" and is_viewable = is_viewable
  for
    apply_to :: "'a \<Rightarrow> 'to \<Rightarrow> 'b" and
    apply_from :: "'b \<Rightarrow> 'from \<Rightarrow> 'a" and
    to :: "'a \<Rightarrow> 'b" and
    "from" :: "'b \<Rightarrow> 'a" and
    is_viewable :: "'a \<Rightarrow> bool" +
  fixes
    to_arrow :: 'to and
    from_arrow :: 'from
  assumes
    to_arrow_eq: "\<And>a. apply_to a to_arrow = to a" and
    from_arrow_eq: "\<And>b. apply_from b from_arrow = from b"


subsection \<open>Homomorphisms of views\<close>

text \<open>A homomorphism of two views maps the views along a map of their bases: the base of the image
  of a view is the image of its base.\<close>

locale view_homomorphism =
  view where to = to and "from" = "from" and is_viewable = is_viewable +
  target: view where to = to' and "from" = from' and is_viewable = is_viewable'
  for
    to :: "'b \<Rightarrow> 'e" and
    "from" :: "'e \<Rightarrow> 'b" and
    is_viewable :: "'b \<Rightarrow> bool" and
    to' :: "'b' \<Rightarrow> 'e'" and
    from' :: "'e' \<Rightarrow> 'b'" and
    is_viewable' :: "'b' \<Rightarrow> bool" +
  fixes
    embed :: "'e \<Rightarrow> 'e'" and
    base_embed :: "'b \<Rightarrow> 'b'"
  assumes from_embed: "\<And>e. from' (embed e) = base_embed (from e)"
begin

lemma embed_eq: "embed e = to' (base_embed (from e))"
  by (metis from_embed target.to_from)

lemma is_viewable_base_embed:
  assumes "is_viewable b"
  shows "is_viewable' (base_embed b)"
  by (metis assms from_embed from_to target.from_is_viewable)

end

text \<open>A homomorphism of the actions on the bases restricts to the views.\<close>

locale view_action_homomorphism =
  view_homomorphism +
  base: right_action_homomorphism where
    action = base_action and action' = base_action' and embed = base_embed
  for
    base_action :: "'b \<Rightarrow> 'm \<Rightarrow> 'b" and
    base_action' :: "'b' \<Rightarrow> 'n \<Rightarrow> 'b'" +
  fixes
    action :: "'e \<Rightarrow> 'm \<Rightarrow> 'e" and
    action' :: "'e' \<Rightarrow> 'n \<Rightarrow> 'e'"
  assumes
    from_action: "\<And>e a. from (action e a) = base_action (from e) a" and
    from'_action': "\<And>e a. from' (action' e a) = base_action' (from' e) a"
begin

sublocale right_action_homomorphism where action = action and action' = action' and embed = embed
proof unfold_locales
  fix e a

  have "from' (embed (action e a)) = from' (action' (embed e) (monoid_embed a))"
    by (simp add: from_embed from_action from'_action' base.embed_action)

  then show "embed (action e a) = action' (embed e) (monoid_embed a)"
    by (metis target.to_from)
qed

end

end
