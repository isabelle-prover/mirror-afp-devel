theory Metalogic_Term_Node
  imports
    Sorted_Free_Term.Node_Functor
    Metalogic_ProofChecker.Core
    Sorted_Free_Term_Instances_Notation
begin

setup natural_functor_session


section \<open>Nodes for Metalogic terms and types\<close>

datatype ml_sort =
  ML_Type_Sort |
  ML_Term_Sort "Core.typ list"

text \<open>The expressions of \<^theory>\<open>Metalogic_ProofChecker.Core\<close> combine types (@{typ Core.typ}) and terms
  (@{typ Core.term}) indexed by the type context of their bound variables (@{typ "Core.typ list"}).
  Types have sort @{const ML_Type_Sort} and terms in context @{text Ts} have sort @{term
  "ML_Term_Sort Ts"}. All type constructors, including @{const Tv}, are nodes, so every type
  expression is ground and arrows act on the term sort only.\<close>

fun ml_expr_sort :: "Core.typ + (Core.typ list \<times> 't) \<Rightarrow> ml_sort" where
  "ml_expr_sort (Inl _) = ML_Type_Sort"
| "ml_expr_sort (Inr (Ts, _)) = ML_Term_Sort Ts"

fun ml_apply_arrow ::
  "Core.typ + (Core.typ list \<times> 't) \<Rightarrow> (Core.typ list \<Rightarrow> 't \<Rightarrow> 't) \<Rightarrow>
    Core.typ + (Core.typ list \<times> 't)" where
  "ml_apply_arrow (Inl T) _ = Inl T"
| "ml_apply_arrow (Inr (Ts, t)) \<phi> = Inr (Ts, \<phi> Ts t)"

definition ml_id_arrow :: "Core.typ list \<Rightarrow> 't \<Rightarrow> 't" where
  "ml_id_arrow _ t = t"

definition ml_comp_arrow ::
  "(Core.typ list \<Rightarrow> 't \<Rightarrow> 't) \<Rightarrow> (Core.typ list \<Rightarrow> 't \<Rightarrow> 't) \<Rightarrow> (Core.typ list \<Rightarrow> 't \<Rightarrow> 't)" where
  "ml_comp_arrow \<phi> \<psi> Ts t = \<psi> Ts (\<phi> Ts t)"

datatype 't ml_node =
  ML_Ty_Node Core.name "Core.typ list" |
  ML_Tv_Node Core.variable Core.sort |
  ML_Ct_Node "Core.typ list" Core.name Core.typ |
  ML_Bv_Node "Core.typ list" nat |
  ML_Abs_Node "Core.typ list" Core.typ 't |
  ML_App_Node "Core.typ list" 't 't

fun ml_node_sort :: "'t ml_node \<Rightarrow> ml_sort" where
  "ml_node_sort (ML_Ty_Node _ _) = ML_Type_Sort"
| "ml_node_sort (ML_Tv_Node _ _) = ML_Type_Sort"
| "ml_node_sort (ML_Ct_Node Ts _ _) = ML_Term_Sort Ts"
| "ml_node_sort (ML_Bv_Node Ts _) = ML_Term_Sort Ts"
| "ml_node_sort (ML_Abs_Node Ts _ _) = ML_Term_Sort Ts"
| "ml_node_sort (ML_App_Node Ts _ _) = ML_Term_Sort Ts"

fun ml_node_map :: "'t ml_node \<Rightarrow> (Core.typ list \<Rightarrow> 't \<Rightarrow> 't) \<Rightarrow> 't ml_node" where
  "ml_node_map (ML_Ty_Node \<kappa> Us) _ = ML_Ty_Node \<kappa> Us"
| "ml_node_map (ML_Tv_Node v S) _ = ML_Tv_Node v S"
| "ml_node_map (ML_Ct_Node Ts s T) _ = ML_Ct_Node Ts s T"
| "ml_node_map (ML_Bv_Node Ts i) _ = ML_Bv_Node Ts i"
| "ml_node_map (ML_Abs_Node Ts T t) \<phi> = ML_Abs_Node Ts T (\<phi> (T # Ts) t)"
| "ml_node_map (ML_App_Node Ts t u) \<phi> = ML_App_Node Ts (\<phi> Ts t) (\<phi> Ts u)"

fun ml_args :: "'t ml_node \<Rightarrow> (Core.typ + (Core.typ list \<times> 't)) list" where
  "ml_args (ML_Ty_Node _ Us) = map Inl Us"
| "ml_args (ML_Tv_Node _ _) = []"
| "ml_args (ML_Ct_Node _ _ _) = []"
| "ml_args (ML_Bv_Node _ _) = []"
| "ml_args (ML_Abs_Node Ts T t) = [Inr (T # Ts, t)]"
| "ml_args (ML_App_Node Ts t u) = [Inr (Ts, t), Inr (Ts, u)]"

definition ml_node_to_set :: "'t ml_node \<Rightarrow> (Core.typ + (Core.typ list \<times> 't)) set" where
  "ml_node_to_set n = set (ml_args n)"

datatype ml_shape =
  ML_Ty_Shape Core.name nat |
  ML_Tv_Shape Core.variable Core.sort |
  ML_Ct_Shape "Core.typ list" Core.name Core.typ |
  ML_Bv_Shape "Core.typ list" nat |
  ML_Abs_Shape "Core.typ list" Core.typ |
  ML_App_Shape "Core.typ list"

fun ml_node_shape :: "'t ml_node \<Rightarrow> ml_shape" where
  "ml_node_shape (ML_Ty_Node \<kappa> Us) = ML_Ty_Shape \<kappa> (length Us)"
| "ml_node_shape (ML_Tv_Node v S) = ML_Tv_Shape v S"
| "ml_node_shape (ML_Ct_Node Ts s T) = ML_Ct_Shape Ts s T"
| "ml_node_shape (ML_Bv_Node Ts i) = ML_Bv_Shape Ts i"
| "ml_node_shape (ML_Abs_Node Ts T _) = ML_Abs_Shape Ts T"
| "ml_node_shape (ML_App_Node Ts _ _) = ML_App_Shape Ts"

interpretation ml_node_functor: rigid_node_functor where
  apply_arrow = ml_apply_arrow and id_arrow = ml_id_arrow and comp_arrow = ml_comp_arrow and
  node_to_set = ml_node_to_set and map_node = ml_node_map and
  term_sort = ml_expr_sort and node_sort = ml_node_sort and
  node_shape = ml_node_shape and node_args = ml_args
proof unfold_locales
  fix \<phi> \<psi> \<chi> :: "Core.typ list \<Rightarrow> 't \<Rightarrow> 't"

  show
    "ml_comp_arrow (ml_comp_arrow \<phi> \<psi>) \<chi> = ml_comp_arrow \<phi> (ml_comp_arrow \<psi> \<chi>)"
    "ml_comp_arrow ml_id_arrow \<phi> = \<phi>"
    "ml_comp_arrow \<phi> ml_id_arrow = \<phi>"
    by (auto simp: fun_eq_iff ml_comp_arrow_def ml_id_arrow_def)
next
  fix e :: "Core.typ + (Core.typ list \<times> 't)" and \<phi> \<psi> :: "Core.typ list \<Rightarrow> 't \<Rightarrow> 't"

  show
    "ml_apply_arrow e (ml_comp_arrow \<phi> \<psi>) = ml_apply_arrow (ml_apply_arrow e \<phi>) \<psi>"
    "ml_apply_arrow e ml_id_arrow = e"
    by (cases e; auto simp: ml_comp_arrow_def ml_id_arrow_def)+
next
  fix n :: "'t ml_node" and \<phi> \<psi> :: "Core.typ list \<Rightarrow> 't \<Rightarrow> 't"

  show
    "ml_node_map n (ml_comp_arrow \<phi> \<psi>) = ml_node_map (ml_node_map n \<phi>) \<psi>"
    "ml_node_map n ml_id_arrow = n"
    "ml_node_to_set (ml_node_map n \<phi>) = (\<lambda>e. ml_apply_arrow e \<phi>) ` ml_node_to_set n"
    "ml_node_sort (ml_node_map n \<phi>) = ml_node_sort n"
    "finite (ml_node_to_set n)"
    "ml_node_to_set n = set (ml_args n)"
    "ml_node_shape (ml_node_map n \<phi>) = ml_node_shape n"
    "ml_args (ml_node_map n \<phi>) = map (\<lambda>e. ml_apply_arrow e \<phi>) (ml_args n)"
    by (cases n; auto simp: ml_comp_arrow_def ml_id_arrow_def ml_node_to_set_def image_image
        comp_def)+
next
  fix n :: "'t ml_node" and \<phi> \<psi> :: "Core.typ list \<Rightarrow> 't \<Rightarrow> 't"
  assume eq: "\<And>e. e \<in> ml_node_to_set n \<Longrightarrow> ml_apply_arrow e \<phi> = ml_apply_arrow e \<psi>"

  show "ml_node_map n \<phi> = ml_node_map n \<psi>"
    using eq[of "Inr (_, _)"]
    by (cases n) (auto simp: ml_node_to_set_def)
next
  fix n m :: "'t ml_node"

  show "n = m \<longleftrightarrow> ml_node_shape n = ml_node_shape m \<and> ml_args n = ml_args m"
    by (cases n; cases m) (auto simp: inj_map_eq_map[OF inj_Inl])
next
  fix n m :: "'t ml_node" and i
  assume "ml_node_shape n = ml_node_shape m"

  then show
    "length (ml_args n) = length (ml_args m)"
    "ml_node_sort n = ml_node_sort m"
    "i < length (ml_args n) \<Longrightarrow> ml_expr_sort (ml_args n ! i) = ml_expr_sort (ml_args m ! i)"
    by (cases n; cases m; auto simp: less_Suc_eq)+
qed

text \<open>Terms are typed by types, and types by constant kinds.\<close>

fun ml_type_sort :: "ml_sort \<Rightarrow> ml_sort option" where
  "ml_type_sort ML_Type_Sort = None"
| "ml_type_sort (ML_Term_Sort _) = Some ML_Type_Sort"

lemma wfp_ml_type_sort: "wfp (\<lambda>s' s. ml_type_sort s = Some s')"
  by
    (rule wfp_if_convertible_to_nat[where f = "\<lambda>s. of_bool (s \<noteq> ML_Type_Sort)"])
    (auto elim: ml_type_sort.elims)

end
