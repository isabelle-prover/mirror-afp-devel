theory Sorted_Free_Term_Typed_Substitution
  imports
    Sorted_Free_Term_Type_System
    Sorted_Free_Term_Renaming_Apart
begin


section \<open>Typed substitutions of free terms\<close>

text \<open>The constructions on typed substitutions that the typing of the free term stack supports
  together with further structure of the stack: updates, renaming apart and views on one sort.
  Each locale adds one such structure to the typing.\<close>


subsection \<open>Updates\<close>

locale sorted_free_term_typed_update =
  sorted_free_term_type_system where
    map_node = map_node and term_sort = term_sort and var_sort = var_sort and
    id_subst = id_subst and node_shape = node_shape +
  sorted_free_term_update where
    map_node = map_node and term_sort = term_sort and var_sort = var_sort and id_subst = id_subst
  for
    map_node :: "'node \<Rightarrow> 'arrow \<Rightarrow> 'node" and
    term_sort :: "'t \<Rightarrow> 'sort" and
    var_sort :: "'v \<Rightarrow> 'sort" and
    id_subst :: 'subst and
    node_shape :: "'node \<Rightarrow> 'shape"
begin

sublocale type: generic_subst_update_lifting where
  sub_subst = subst and sub_vars = all_vars and sub_is_ground = is_ground and
  subst = type.subst and to_set = Basic_BNFs.setr and is_valid_update = is_sorted_update
  by unfold_locales

sublocale_ext sorted_typed_subst_update
  via sorted_base_typed_substitution
  by unfold_locales

sublocale_ext typed_merged_grounding
  via finite_dependency_closure, generic_subst_update
  by unfold_locales

end


subsection \<open>Renaming apart\<close>

locale sorted_free_term_typed_renaming_apart =
  sorted_free_term_typed_update where
    map_node = map_node and term_sort = term_sort and var_sort = var_sort and
    id_subst = id_subst and node_shape = node_shape +
  sorted_free_term_renaming_apart where
    map_node = map_node and term_sort = term_sort and var_sort = var_sort and
    id_subst = id_subst and node_shape = node_shape
  for
    map_node :: "'node \<Rightarrow> 'arrow \<Rightarrow> 'node" and
    term_sort :: "'t \<Rightarrow> 'sort" and
    var_sort :: "'v \<Rightarrow> 'sort" and
    id_subst :: 'subst and
    node_shape :: "'node \<Rightarrow> 'shape"
begin

sublocale_ext sorted_typed_renaming_apart
  via sorted_base_typed_substitution
  by unfold_locales

sublocale_ext valid_renamed_updates
  via generic_subst_update
  by unfold_locales (fact is_sorted_update_rename)

end


subsection \<open>Views on one sort\<close>

text \<open>The terms of one sort are typed as the terms they view, with all their variables, also
  those of other sorts. The view of the stack has only the variables of its sort, so the typed
  view is qualified.\<close>

locale sorted_free_term_typed_view =
  sorted_free_term_type_system where
    map_node = map_node and term_sort = term_sort and var_sort = var_sort and
    id_subst = id_subst and node_shape = node_shape +
  sorted_free_term_view where
    map_node = map_node and term_sort = term_sort and var_sort = var_sort and
    id_subst = id_subst and to = to and to_var = to_var
  for
    map_node :: "'node \<Rightarrow> 'arrow \<Rightarrow> 'node" and
    term_sort :: "'ts \<Rightarrow> 'sort" and
    var_sort :: "'vs \<Rightarrow> 'sort" and
    id_subst :: 'subst and
    node_shape :: "'node \<Rightarrow> 'shape" and
    to :: "'ts \<Rightarrow> 't" and
    to_var :: "'vs \<Rightarrow> 'v"
begin

abbreviation view_welltyped where
  "view_welltyped \<V> t \<equiv> welltyped \<V> (from t)"

sublocale_ext typed: based_typed_substitution_sort_view where
  view_vars = view_all_vars and view_welltyped = view_welltyped
  via sorted_base_typed_substitution, abstract_substitution_sort_view
  by
    unfold_locales
    (simp_all add: exists_nonground_iff_vars_exist view_exists_nonground_iff_vars_exist)

end


subsection \<open>Updates of views\<close>

text \<open>If no type depends on a variable of the view, updating a substitution at a variable of the
  view sort preserves the types.\<close>

locale sorted_free_term_typed_view_update =
  sorted_free_term_typed_view where
    map_node = map_node and term_sort = term_sort and var_sort = var_sort and
    id_subst = id_subst and node_shape = node_shape and to = to and to_var = to_var +
  sorted_free_term_typed_update where
    map_node = map_node and term_sort = term_sort and var_sort = var_sort and
    id_subst = id_subst and node_shape = node_shape +
  sorted_free_term_view_update where
    map_node = map_node and term_sort = term_sort and var_sort = var_sort and
    id_subst = id_subst and to = to and to_var = to_var +
  typed.view: view_independent_types where
    subst = view_subst and vars = view_all_vars and is_ground = view_is_ground and
    welltyped = view_welltyped and base_subst = subst and base_vars = all_vars and
    base_is_ground = is_ground and base_welltyped = welltyped and
    is_viewable = view.is_view_sort and to_view = to and from_view = "from" and
    subst_to_view = subst_to_view and subst_from_view = subst_from_view and
    type_subst = type.subst and type_vars = type.vars and type_is_ground = type.is_ground and
    id_subst = id_subst
  for
    map_node :: "'node \<Rightarrow> 'arrow \<Rightarrow> 'node" and
    term_sort :: "'ts \<Rightarrow> 'sort" and
    var_sort :: "'vs \<Rightarrow> 'sort" and
    id_subst :: 'subst and
    node_shape :: "'node \<Rightarrow> 'shape" and
    to :: "'ts \<Rightarrow> 't" and
    to_var :: "'vs \<Rightarrow> 'v"
begin

sublocale_ext typed.view: view_independent_typed_subst_update where
  subst = view_subst and vars = view_all_vars and is_ground = view_is_ground and
  welltyped = view_welltyped and base_welltyped = welltyped and
  is_viewable = view.is_view_sort and to_view = to and from_view = "from" and
  subst_to_view = subst_to_view and subst_from_view = subst_from_view and
  type_subst = type.subst and type_vars = type.vars and type_is_ground = type.is_ground
  via generic_ground_subst_update
  by unfold_locales

end

end
