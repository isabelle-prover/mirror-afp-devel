theory Polymorphic_Witness_Signature
  imports Sorted_Free_Term_Instances.Polymorphic_Nonground_Term_Type_System
begin


section \<open>Signatures with a witness for every type\<close>

text \<open>A TF1 signature extends to one with a type constant and a symbol \<open>w : \<forall>\<alpha>. \<alpha>\<close>, the witness.
  The type constructors and symbols of the signature are those of the extended signature under
  \<^const>\<open>Some\<close>; \<^const>\<open>None\<close> is the type constant and the witness. The type constant is
  always there: every element of the type of type constructors has an arity.\<close>

fun witness_arity :: "('tyf \<Rightarrow> nat) \<Rightarrow> 'tyf option \<Rightarrow> nat" where
  "witness_arity arity None = 0"
| "witness_arity arity (Some g) = arity g"

text \<open>Types and terms embed by renaming their type constructors and symbols.\<close>

abbreviation embed_type :: "('tyf, 'tyv) term \<Rightarrow> ('tyf option, 'tyv) term" where
  "embed_type \<equiv> map_term Some id"

abbreviation embed_pterm ::
  "('tyf, 'tyv, 'f, 'v) pterm \<Rightarrow> ('tyf option, 'tyv, 'f option, 'v) pterm" where
  "embed_pterm \<equiv> map_pterm Some id Some id"

fun embed_type_node :: "('tyf, 'tyv) term_node \<Rightarrow> ('tyf option, 'tyv) term_node" where
  "embed_type_node (Node g \<tau>s) = Node (Some g) (map embed_type \<tau>s)"

fun embed_pterm_node ::
  "('f, ('tyf, 'tyv) term, ('tyf, 'tyv, 'f, 'v) pterm) pterm_term_node \<Rightarrow>
    ('f option, ('tyf option, 'tyv) term, ('tyf option, 'tyv, 'f option, 'v) pterm) pterm_term_node"
  where
  "embed_pterm_node (Term_Node f \<tau>s ts) =
    Term_Node (Some f) (map embed_type \<tau>s) (map embed_pterm ts)"

interpretation_ext pterm: two_sorted_free_term_homomorphism where
  left_embed = embed_type and right_embed = embed_pterm and left_node_embed = embed_type_node and
  right_node_embed = embed_pterm_node and left_shape_embed = "apfst Some" and
  right_shape_embed = "apfst Some"
  via two_sorted_free_term, two_sorted_free_term \<mapsto> target: two_sorted_free_term
proof unfold_locales
  fix n :: "('tyf, 'tyv) term_node"

  show
    "node_shape (embed_type_node n) = apfst Some (node_shape n)"
    "node_args (embed_type_node n) = map embed_type (node_args n)"
    by (cases n; simp)+
next
  fix n :: "('f, ('tyf, 'tyv) term, ('tyf, 'tyv, 'f, 'v) pterm) pterm_term_node"

  show
    "pterm_term_node_shape (embed_pterm_node n) = apfst Some (pterm_term_node_shape n)"
    "pterm_term_node_args (embed_pterm_node n) =
      map (map_sum embed_type embed_pterm) (pterm_term_node_args n)"
    by (cases n; simp)+
next
  fix \<tau> :: "('tyf, 'tyv) term"

  show "term_out (embed_type \<tau>) = map_sum (\<lambda>x. x) embed_type_node (term_out \<tau>)"
    by (cases \<tau>) simp_all
next
  fix t :: "('tyf, 'tyv, 'f, 'v) pterm"

  show "pterm_out (embed_pterm t) = map_sum (\<lambda>x. x) embed_pterm_node (pterm_out t)"
    by (cases t) simp_all
qed simp_all

text \<open>So do the expressions, their types and the typing environments.\<close>

abbreviation embed_pexpr ::
  "('tyf, 'tyv, 'f, 'v) pexpr \<Rightarrow> ('tyf option, 'tyv, 'f option, 'v) pexpr" where
  "embed_pexpr \<equiv> map_sum embed_type embed_pterm"

abbreviation embed_ptype ::
  "kind + ('tyf, 'tyv, 'f, 'v) pexpr \<Rightarrow> kind + ('tyf option, 'tyv, 'f option, 'v) pexpr" where
  "embed_ptype \<equiv> map_sum (\<lambda>\<kappa>. \<kappa>) embed_pexpr"

abbreviation embed_env ::
  "('x \<Rightarrow> (kind + ('tyf, 'tyv, 'f, 'v) pexpr) option) \<Rightarrow>
    'x \<Rightarrow> (kind + ('tyf option, 'tyv, 'f option, 'v) pexpr) option" where
  "embed_env \<V> \<equiv> map_option embed_ptype \<circ> \<V>"

fun witness_decl ::
  "('f \<Rightarrow> ('tyv list \<times> ('tyf, 'tyv) term list \<times> ('tyf, 'tyv) term) option) \<Rightarrow>
    'f option \<Rightarrow> ('tyv list \<times> ('tyf option, 'tyv) term list \<times> ('tyf option, 'tyv) term) option" where
  "witness_decl decl None = Some ([undefined], [], Var undefined)"
| "witness_decl decl (Some f) =
    map_option (map_prod id (map_prod (map embed_type) embed_type)) (decl f)"

lemma kinded_embed_type [simp]: "kinded (witness_arity arity) (embed_type \<tau>) \<longleftrightarrow> kinded arity \<tau>"
  by (induction \<tau>) simp_all

text \<open>A shape that the extended signature adds is the type constant or the witness.\<close>

lemma witness_shape_cases [consumes 1, case_names type_constant witness]:
  assumes "sh' \<notin> range (map_sum (apfst Some) (apfst Some))"
  obtains m where "sh' = Inl (None, m)" | m n where "sh' = Inr (None, m, n)"
proof -

  have
    "map_sum (apfst Some) (apfst Some) (Inl (g, m)) \<noteq> sh'"
    "map_sum (apfst Some) (apfst Some) (Inr (f, k)) \<noteq> sh'" for g f m k
    using assms
    by blast+

  then show ?thesis
    using that
    by (cases sh') force+
qed

lemma (in pterm_tf1_type_system) witness_type_system:
  "pterm_tf1_type_system (witness_arity type_arity) (witness_decl decl)"
proof unfold_locales
  fix f \<alpha>s \<tau>s \<tau>
  assume f: "witness_decl decl f = Some (\<alpha>s, \<tau>s, \<tau>)"

  show "\<Union> (vars_term ` set \<tau>s) \<union> vars_term \<tau> \<subseteq> set \<alpha>s"
    using f decl_vars
    by (cases f) (force simp: term.set_map)+

  show "kinded (witness_arity type_arity) \<tau>"
    using f decl_kinded
    by (cases f) auto
qed

locale pterm_tf1_witness_type_system =
  pterm_tf1_type_system where type_arity = type_arity and decl = decl
  for
    type_arity :: "'tyf \<Rightarrow> nat" and
    decl :: "'f \<Rightarrow> ('tyv list \<times> ('tyf, 'tyv) term list \<times> ('tyf, 'tyv) term) option"
begin

sublocale witness: pterm_tf1_type_system "witness_arity type_arity" "witness_decl decl"
  by (rule witness_type_system)

sublocale_ext embed: sorted_free_term_pi_witness_extension where
  embed = embed_pexpr and node_embed = "map_sum embed_type_node embed_pterm_node" and
  shape_embed = "map_sum (apfst Some) (apfst Some)" and
  subst_embed = "map_prod ((\<circ>) embed_type) ((\<circ>) embed_pterm)"
  via
    pterm: sorted_free_term_pi_typed_update \<mapsto> sorted_free_term_pi_typed_update,
    witness.pterm: sorted_free_term_pi_typed_update \<mapsto> target: sorted_free_term_pi_typed_update
proof unfold_locales
  fix sh :: "'tyf \<times> nat + 'f \<times> nat \<times> nat"

  show "witness.pterm_kinds (map_sum (apfst Some) (apfst Some) sh) = pterm_kinds sh"
    by (cases sh rule: pterm_decl.cases) (auto simp: fun_eq_iff)

  show
    "tf1_decl witness.pterm_decl (map_sum (apfst Some) (apfst Some) sh) =
      map_option (map_prod (map (map_prod (\<lambda>x. x) pterm.type_embed)) embed_pexpr)
        (tf1_decl pterm_decl sh)"
    by (cases sh rule: pterm_decl.cases) (auto simp: tf1_decl_def split: option.splits)
next
  fix s s'
  assume "pterm_type_sort s = Some s'"

  then show "pterm_type_sort s' = None"
    by (cases s) auto
next
  fix x :: "'tyv + 'v" and \<kappa>
  assume "pterm_type_sort (pterm_sort.sort x) = None"

  then show
    "\<exists>n. pterm_sort.sort n = pterm_sort.sort x \<and> pterm_node.node_args n = [] \<and>
      witness.pterm_kinds (pterm_node.node_shape n) [] = Some \<kappa>"
    by (cases x; cases \<kappa>; intro exI[of _ "Inl (Node None [])"]) auto
next
  fix x :: "'tyv + 'v" and \<tau> :: "('tyf option, 'tyv, 'f option, 'v) pexpr" and \<kappa>
  assume "pterm_type_sort (pterm_sort.sort x) = Some (pterm_sort.sort \<tau>)"

  then obtain \<tau>' where \<tau>: "\<tau> = Inl \<tau>'" and x: "pterm_sort.sort x = Term_Sort"
    by (cases x; cases \<tau>) auto

  show
    "\<exists>n \<alpha>. pterm_sort.sort n = pterm_sort.sort x \<and> pterm_node.node_args n = [\<tau>] \<and>
      tf1_decl witness.pterm_decl (pterm_node.node_shape n) =
        Some ([(Some \<alpha>, Inl \<kappa>)], pexpr_return \<alpha>)"
    unfolding \<tau> x
    by (intro exI[of _ "Inr (Term_Node None [\<tau>'] [])"] exI[of _ "Inl undefined"], cases \<kappa>)
      (auto simp: tf1_decl_def)
next
  fix sh' :: "'tyf option \<times> nat + 'f option \<times> nat \<times> nat" and \<kappa>s \<kappa>
  assume
    "sh' \<notin> range (map_sum (apfst Some) (apfst Some))"
    "witness.pterm_kinds sh' \<kappa>s = Some \<kappa>"
    "list_all2 witness.pterm.fits
      (case_sum (\<lambda>(_, n). replicate n Type_Sort)
        (\<lambda>(_, m, n). replicate m Type_Sort @ replicate n Term_Sort) sh')
      (map Inl \<kappa>s)"

  then show "\<kappa>s = []"
    by (cases sh' rule: witness_shape_cases)
      (auto simp: fun_eq_iff dest: list_all2_lengthD split: if_splits)
next
  fix
    sh' :: "'tyf option \<times> nat + 'f option \<times> nat \<times> nat" and
    as and B :: "('tyf option, 'tyv, 'f option, 'v) pexpr"
  assume
    "sh' \<notin> range (map_sum (apfst Some) (apfst Some))"
    "tf1_decl witness.pterm_decl sh' = Some (as, B)"

  then show
    "(\<exists>t x. pexpr_out t = Inl x) \<and> (\<exists>\<alpha> \<kappa>. as = [(Some \<alpha>, Inl \<kappa>)] \<and> B = pexpr_return \<alpha>)"
    by (cases sh' rule: witness_shape_cases)
      (auto simp: tf1_decl_def split: option.splits if_splits)
next
  fix sh :: "'tyf \<times> nat + 'f \<times> nat \<times> nat"

  show
    "case_sum (\<lambda>(_, n). replicate n Type_Sort)
      (\<lambda>(_, m, n). replicate m Type_Sort @ replicate n Term_Sort)
      (map_sum (apfst Some) (apfst Some) sh) =
      case_sum (\<lambda>(_, n). replicate n Type_Sort)
      (\<lambda>(_, m, n). replicate m Type_Sort @ replicate n Term_Sort) sh"
    by (cases sh) auto
qed

text \<open>The embedding restricts to the terms: the image of a term in the view is its embedding.\<close>

sublocale_ext embed: sorted_free_term_signature_view_homomorphism where view_embed = embed_pterm
  via
    pterm: sorted_free_term_typed_view \<mapsto> sorted_free_term_typed_view,
    witness.pterm: sorted_free_term_typed_view \<mapsto> target: sorted_free_term_typed_view,
    embed: sorted_free_term_signature_homomorphism \<mapsto> sorted_free_term_signature_homomorphism
  by unfold_locales simp

end

context pterm_tf1_witness_type_system
begin

text \<open>The extended signature has a ground type, the type constant, and a ground term of every
  ground type: the witness at that type.\<close>

sublocale witness: pterm_tf1_inhabited_type_system "witness_arity type_arity" "witness_decl decl"
proof unfold_locales

  show "\<exists>\<tau> :: ('tyf option, 'tyv) term. vars_term \<tau> = {} \<and> kinded (witness_arity type_arity) \<tau>"
    by (fastforce intro: exI[of _ "Fun None []"])
next
  fix \<tau> :: "('tyf option, 'tyv) term"
  assume ground: "vars_term \<tau> = {}" and kinded: "kinded (witness_arity type_arity) \<tau>"

  show
    "\<exists>t :: ('tyf option, 'tyv, 'f option, nat) pterm.
      witness.pterm.is_ground (Inr t) \<and> witness.welltyped_term Map.empty t \<tau>"
    using witness.pterm.is_ground_Node[of "Inr (Term_Node None [\<tau>] [])"] ground kinded
    by
      (force simp: witness.welltyped_PFun_iff witness.welltyped_type_iff
        intro: exI[of _ "PFun None [\<tau>] []"])
qed

end

end
