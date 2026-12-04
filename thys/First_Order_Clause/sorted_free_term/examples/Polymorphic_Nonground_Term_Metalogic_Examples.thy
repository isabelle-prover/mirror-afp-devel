theory Polymorphic_Nonground_Term_Metalogic_Examples
  imports
    Sorted_Free_Term_Instances.Polymorphic_Nonground_Term_Metalogic
    Polymorphic_Nonground_Term_Type_System_Examples
begin


section \<open>Example interpretation of TF1-to-Metalogic encoding\<close>

text \<open>We interpret @{locale pterm_tf1_metalogic} on the polymorphic list signature from
  \<^theory>\<open>Sorted_Free_Term_Examples.Polymorphic_Nonground_Term_Type_System_Examples\<close>, encoding type and
  term variables as indexed Metalogic variables.\<close>

fun example_enc_tyf :: "example_tycon \<Rightarrow> Core.name" where
  "example_enc_tyf Int_tycon = STR ''int''"
| "example_enc_tyf List_tycon = STR ''list''"

definition example_enc_tyv :: "nat \<Rightarrow> Core.variable" where
  "example_enc_tyv n = Core.Var (STR ''a'', int n)"

fun example_enc_f :: "example_symbol \<Rightarrow> Core.name" where
  "example_enc_f Int_zero = STR ''zero''"
| "example_enc_f List_nil = STR ''nil''"
| "example_enc_f List_cons = STR ''cons''"

definition example_enc_v :: "nat \<Rightarrow> Core.variable" where
  "example_enc_v n = Core.Var (STR ''x'', int n)"

text \<open>The encodings of the type constructors, type variables and symbols must be injective, and no
  type constructor may be encoded as \<open>fun\<close>; these are the goals left by \<open>unfold_locales\<close>.\<close>

interpretation example: pterm_tf1_metalogic where
  type_arity = example_arity and decl = example_decl and
  enc_tyf = example_enc_tyf and enc_tyv = example_enc_tyv and
  enc_f = example_enc_f and enc_v = example_enc_v
proof unfold_locales

  show "inj example_enc_tyf"
  proof (rule injI)
    fix g g'
    assume "example_enc_tyf g = example_enc_tyf g'"

    then show "g = g'"
      by (cases g; cases g') simp_all
  qed
next

  show "example_enc_tyf g \<noteq> STR ''fun''" for g
    by (cases g) simp_all
next

  show "inj example_enc_tyv"
    by (rule injI) (simp add: example_enc_tyv_def)
next

  show "inj example_enc_f"
  proof (rule injI)
    fix f f'
    assume "example_enc_f f = example_enc_f f'"

    then show "f = f'"
      by (cases f; cases f') simp_all
  qed
qed

text \<open>If the environment gives every type variable the kind \<open>\<star>\<close> and the type parameters of each
  declaration are distinct and used, the typing is equivalent to the Metalogic typing of the
  encoding, by \<open>example.welltyped_term_iff_metalogic\<close>.\<close>

lemma example_decl_used:
  assumes "example_decl f = Some (\<alpha>s, \<tau>s, \<tau>)"
  shows "distinct \<alpha>s \<and> set \<alpha>s \<subseteq> \<Union> (vars_term ` set \<tau>s) \<union> vars_term \<tau>"
  using assms
  by (auto elim!: example_decl.elims)

corollary example_welltyped_iff_metalogic:
  assumes "\<forall>\<alpha>. \<V> (Inl \<alpha>) = Some (Inl Star)"
  shows
    "\<V> \<turnstile> t : \<tau> \<longleftrightarrow>
      wf_term example.ml_\<Sigma> (example.enc_term \<V> t) \<and>
      has_typ (example.enc_term \<V> t) (example.enc_ty \<tau>)"
  using example.welltyped_term_iff_metalogic[OF assms example_decl_used] .

text \<open>A ground list of integers translates to a well-formed Metalogic term of type @{text "list
  int"}.\<close>

lemma
  "wf_term example.ml_\<Sigma> (example.enc_term \<V> (cons\<langle>Int\<rangle>(zero, nil\<langle>Int\<rangle>))) \<and>
    has_typ (example.enc_term \<V> (cons\<langle>Int\<rangle>(zero, nil\<langle>Int\<rangle>))) (example.enc_ty (List Int))"
  by
    (rule example.welltyped_term_imp_metalogic)
    (auto simp: example.welltyped_PFun_iff example.welltyped_type_iff)

text \<open>A polymorphic list term with type variable @{text \<alpha>} and term variables @{text x}, @{text
  xs}.\<close>

lemma
  assumes "\<V> \<turnstile> Term.Var \<alpha> : \<star>" "\<V> \<turnstile> PVar x : Term.Var \<alpha>" "\<V> \<turnstile> PVar xs : List (Term.Var \<alpha>)"
  shows
    "wf_term example.ml_\<Sigma> (example.enc_term \<V> (cons\<langle>Term.Var \<alpha>\<rangle>(PVar x, PVar xs))) \<and>
      has_typ
        (example.enc_term \<V> (cons\<langle>Term.Var \<alpha>\<rangle>(PVar x, PVar xs)))
        (example.enc_ty (List (Term.Var \<alpha>)))"
  using assms
  by
    (intro example.welltyped_term_imp_metalogic)
    (auto simp: example.welltyped_PFun_iff example.welltyped_PVar_iff example.welltyped_type_iff)

text \<open>An ill-typed application is rejected on the Metalogic side as well.\<close>

lemma
  assumes "\<forall>\<alpha>. \<V> (Inl \<alpha>) = Some (Inl Star)"
  shows
    "\<not> (wf_term example.ml_\<Sigma> (example.enc_term \<V> (cons\<langle>Int\<rangle>(nil\<langle>Int\<rangle>, nil\<langle>Int\<rangle>))) \<and>
      has_typ (example.enc_term \<V> (cons\<langle>Int\<rangle>(nil\<langle>Int\<rangle>, nil\<langle>Int\<rangle>))) (example.enc_ty \<tau>))"
  unfolding example_welltyped_iff_metalogic[OF assms, symmetric]
  by (auto simp: example.welltyped_PFun_iff)

end
