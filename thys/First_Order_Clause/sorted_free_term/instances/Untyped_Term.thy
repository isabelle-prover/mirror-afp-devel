theory Untyped_Term
  imports
    Monomorphic_Nonground_Term
    Abstract_Substitution.Single_Type_Substitution
begin

text \<open>Untyped terms have a single type: every symbol takes it for all of its arguments and gives it
  as its result. Every term is welltyped if the environment gives every variable this type.\<close>

definition untyped_sig :: "'f \<Rightarrow> unit list \<Rightarrow> unit option" where
  "untyped_sig f \<tau>s = Some ()"

interpretation untyped: term_monomorphic_inhabited_type_system untyped_sig
proof unfold_locales
  fix c

  show "\<exists>t. gterm_monomorphic_type_system.welltyped_gterm untyped_sig Map.empty t c"
    by
      (intro exI[of _ "GFun undefined []"])
      (simp add: gterm_monomorphic_type_system.welltyped_GFun_iff untyped_sig_def)
qed

named_notation welltyped: untyped.welltyped_term

named_notation welltyped_ground: untyped.welltyped_gterm

text \<open>Untyped terms have a single type, which is ground: an environment that gives the variables
  of a term this type types the term with it. Every variable has a ground instance of this type,
  a constant.\<close>

interpretation untyped.term: base_single_typed_substitution where
  comp_subst = "(\<odot>)" and id_subst = "Var :: 'v :: infinite \<Rightarrow> ('f, 'v) term" and
  apply_subst = fun_apply and subst = "(\<cdot>)" and vars = term.all_vars and
  is_ground = term.is_ground and type_subst = term.type.subst and
  type_vars = term.type.vars and type_is_ground = term.type.is_ground and
  welltyped = untyped.term.welltyped and the_type = "Inl ()"
proof unfold_locales
  fix \<V> and t :: "('f, 'v) term"

  show "\<V> \<turnstile> t : ()" if "\<forall>x \<in> term.all_vars t. \<V> x = Some (Inl ())"
    using that
  proof (induction t)
    case (Var x)

    then show ?case
      unfolding untyped.welltyped_Var_iff
      by (simp add: term.all_vars_return)
  next
    case (Fun f ts)

    have "list_all2 (\<lambda>t \<tau>. \<V> \<turnstile> t : \<tau>) ts (map (\<lambda>_. ()) ts)"
      unfolding list_all2_map2
    proof (rule list.rel_refl_strong)
      fix t
      assume "t \<in> set ts"

      then show "\<V> \<turnstile> t : ()"
        using Fun.prems term.all_vars_Node[of "Node f ts"]
        by (intro Fun.IH) auto
    qed

    moreover have "untyped_sig f (map (\<lambda>_. ()) ts) = Some ()"
      unfolding untyped_sig_def ..

    ultimately show ?case
      unfolding untyped.welltyped_Fun_iff
      by blast
  qed
next
  fix \<V> and t :: "('f, 'v) term" and \<tau>
  assume "untyped.term.welltyped \<V> t \<tau>"

  then obtain c where "\<tau> = Inl c"
    using untyped.term.welltyped_Inl
    by blast

  then show "\<tau> = Inl ()"
    by simp
next

  show "term.type.is_ground (Inl ())"
    by simp
qed

text \<open>The ground terms have the single type as well. They have no variables, so the ground
  instances of their variables are vacuous.\<close>

interpretation untyped.gterm: base_single_typed_substitution where
  comp_subst = trivial_comp_subst and id_subst = trivial_id_subst and
  apply_subst = trivial_apply_subst and subst = gterm.subst and vars = gterm.all_vars and
  is_ground = gterm.is_ground and type_subst = gterm.type.subst and
  type_vars = gterm.type.vars and type_is_ground = gterm.type.is_ground and
  welltyped = "untyped.gterm.welltyped :: _ \<Rightarrow> 'f gterm \<Rightarrow> _" and the_type = "Inl ()"
proof unfold_locales
  fix \<V> and t :: "'f gterm"

  show "\<V> \<turnstile>\<^sub>G t : ()"
  proof (induction t)
    case (GFun f ts)

    have "list_all2 (\<lambda>t \<tau>. \<V> \<turnstile>\<^sub>G t : \<tau>) ts (map (\<lambda>_. ()) ts)"
      unfolding list_all2_map2
      by (rule list.rel_refl_strong) (rule GFun.IH)

    moreover have "untyped_sig f (map (\<lambda>_. ()) ts) = Some ()"
      unfolding untyped_sig_def ..

    ultimately show ?case
      unfolding untyped.welltyped_GFun_iff
      by blast
  qed
next
  fix \<V> and t :: "'f gterm" and \<tau>
  assume "untyped.gterm.welltyped \<V> t \<tau>"

  then obtain c where "\<tau> = Inl c"
    using untyped.gterm.welltyped_Inl
    by blast

  then show "\<tau> = Inl ()"
    by simp
next

  show "gterm.type.is_ground (Inl ())"
    by simp
qed

end
