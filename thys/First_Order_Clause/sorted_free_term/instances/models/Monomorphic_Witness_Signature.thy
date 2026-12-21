theory Monomorphic_Witness_Signature
  imports Sorted_Free_Term_Instances.Monomorphic_Nonground_Term
begin


section \<open>Monomorphic signatures with a constant of every type\<close>

text \<open>A monomorphic signature extends to one with a constant of every type, the witness of the
  type. The symbols of the signature are those of the extended signature under \<^const>\<open>Inl\<close>;
  \<^term>\<open>Inr \<tau>\<close> is the witness of the type \<open>\<tau>\<close>.\<close>

fun witness_sig :: "('f \<Rightarrow> 'ty list \<Rightarrow> 'ty option) \<Rightarrow> 'f + 'ty \<Rightarrow> 'ty list \<Rightarrow> 'ty option" where
  "witness_sig \<F> (Inl f) \<tau>s = \<F> f \<tau>s"
| "witness_sig \<F> (Inr \<tau>) [] = Some \<tau>"
| "witness_sig \<F> (Inr \<tau>) (_ # _) = None"

text \<open>Terms embed by renaming their symbols. The embedding is a homomorphism of free terms
  (\<^locale>\<open>sorted_free_term_homomorphism\<close>).\<close>

abbreviation embed_term :: "('f, 'v) term \<Rightarrow> ('f + 'ty, 'v) term" where
  "embed_term \<equiv> map_term Inl id"

fun embed_term_node :: "('f, 'v) term_node \<Rightarrow> ('f + 'ty, 'v) term_node" where
  "embed_term_node (Node f ts) = Node (Inl f) (map embed_term ts)"

interpretation_ext "term": sorted_free_term_homomorphism where
  embed = "embed_term :: ('f, 'v) term \<Rightarrow> ('f + 'ty, 'v) term" and node_embed = embed_term_node and
  shape_embed = "apfst Inl" and subst_embed = "(\<circ>) embed_term"
  via rigid_sorted_free_term, rigid_sorted_free_term \<mapsto> target: rigid_sorted_free_term
proof unfold_locales
  fix n :: "('f, 'v) term_node"

  show
    "node_shape (embed_term_node n :: ('f + 'ty, 'v) term_node) = apfst Inl (node_shape n)"
    "node_args (embed_term_node n :: ('f + 'ty, 'v) term_node) = map embed_term (node_args n)"
    by (cases n; simp)+
next
  fix t :: "('f, 'v) term"

  show
    "term_out (embed_term t :: ('f + 'ty, 'v) term) =
      map_sum (\<lambda>x. x) embed_term_node (term_out t)"
    by (cases t) simp_all
qed simp_all

text \<open>The embedding is a witness extension of the signature
  (\<^locale>\<open>sorted_free_term_pi_witness_extension\<close>, without declarations).\<close>

locale term_monomorphic_witness_type_system =
  term_monomorphic_type_system where \<F> = \<F>
  for \<F> :: "'f \<Rightarrow> 'ty list \<Rightarrow> 'ty option"
begin

sublocale witness: term_monomorphic_type_system "witness_sig \<F>" .

text \<open>Every type has a ground term in the extended signature: its witness.\<close>

sublocale witness: term_monomorphic_inhabited_type_system "witness_sig \<F>"
proof unfold_locales
  fix c

  show "\<exists>t. witness.welltyped_gterm Map.empty t c"
    by (fastforce simp: witness.welltyped_GFun_iff intro: exI[of _ "GFun (Inr c) []"])
qed

sublocale_ext embed: sorted_free_term_pi_witness_extension where
  embed = embed_term and node_embed = embed_term_node and shape_embed = "apfst Inl" and
  subst_embed = "(\<circ>) embed_term"
  via
    "term": sorted_free_term_pi_typed_update \<mapsto> sorted_free_term_pi_typed_update,
    witness.term: sorted_free_term_pi_type_system \<mapsto> target: sorted_free_term_pi_type_system,
    witness.term: sorted_free_term_update \<mapsto> target: sorted_free_term_update
proof unfold_locales
  fix sh :: "'f \<times> nat"

  show "(witness_sig \<F> \<circ> fst) (apfst Inl sh) = (\<F> \<circ> fst) sh"
    by (cases sh) (simp add: fun_eq_iff)
next
  fix x :: 'v and c

  show
    "\<exists>n :: ('f + 'ty, 'v) term_node. const () n = const () x \<and> node_args n = [] \<and>
      (witness_sig \<F> \<circ> fst) (node_shape n) [] = Some c"
    by (intro exI[of _ "Node (Inr c) []"]) simp
next
  fix sh' :: "('f + 'ty) \<times> nat" and cs c
  assume "sh' \<notin> range (apfst Inl)" "(witness_sig \<F> \<circ> fst) sh' cs = Some c"

  then show "cs = []"
    by (cases sh'; cases "fst sh'"; cases cs) (auto simp: image_iff split: if_splits)
next
  fix sh :: "'f \<times> nat"

  show "(\<lambda>(_, n). replicate n ()) (apfst Inl sh) = (\<lambda>(_, n). replicate n ()) sh"
    by (simp split: prod.splits)
qed simp_all

text \<open>The embedding restricts to the view: the image of a term in the view is its embedding.\<close>

sublocale_ext embed: sorted_free_term_signature_view_homomorphism where view_embed = embed_term
  via
    "term": sorted_free_term_typed_view \<mapsto> sorted_free_term_typed_view,
    witness.term: sorted_free_term_typed_view \<mapsto> target: sorted_free_term_typed_view,
    embed: sorted_free_term_signature_homomorphism \<mapsto> sorted_free_term_signature_homomorphism
  by unfold_locales simp

end

end
