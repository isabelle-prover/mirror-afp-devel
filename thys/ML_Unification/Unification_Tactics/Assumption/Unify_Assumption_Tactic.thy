\<^marker>\<open>creator "Kevin Kappelmann"\<close>
theory Unify_Assumption_Tactic
  imports
    Unify_Assumption_Tactic_Base
    ML_Unifiers
begin

paragraph \<open>Summary\<close>
text \<open>Setup of assumption tactic and examples.\<close>

ML\<open>
\<^functor_instance>\<open>struct_name: Unify_Assumption
  functor_name: Unify_Assumption_Functor
  id: \<open>"uassm"\<close>
  more_args: \<open>val init_args = {
    normalisers = SOME Mixed_Comb_Unification.norms_fo_hop_comb_unify,
    unifier = SOME Mixed_Comb_Unification.fo_hop_comb_unify
  }\<close>\<close>
\<close>
local_setup \<open>Unify_Assumption.setup_attribute NONE\<close>
local_setup \<open>Unify_Assumption.setup_method NONE\<close>


paragraph \<open>Examples\<close>

experiment
begin

lemma "PROP P \<Longrightarrow> PROP P"
  by uassm

lemma
  assumes h: "\<And>P. PROP P"
  shows "PROP P x"
  using h by uassm

schematic_goal "\<And>x. PROP P (c :: 'a) \<Longrightarrow> PROP ?Y (x :: 'a)"
  by uassm

schematic_goal a: "PROP ?P (y :: 'a) \<Longrightarrow> PROP ?P (?x :: 'a)"
  by uassm \<comment>\<open>compare the result with following call\<close>
  (* by assumption *)

schematic_goal
  "PROP ?P (x :: 'a) \<Longrightarrow> PROP P (?x :: 'a)"
  by uassm \<comment>\<open>compare the result with following call\<close>
  (* by assumption *)

schematic_goal
  "\<And>x :: ?'a. PROP D \<Longrightarrow> (\<And>P (y :: ?'a). PROP P y x) \<Longrightarrow> PROP C \<Longrightarrow> PROP P x"
  by (uassm unifier: Higher_Order_Unification.unify) \<comment>\<open>the line below is equivalent\<close>
  (* supply [[uassm unifier: Higher_Order_Unification.unify]] by uassm *)

text \<open>Unlike @{method assumption}, @{method uassm} will not close the goal if the order of premises
of the assumption and the goal are different. Compare the following two examples:\<close>

lemma "\<And>x. PROP D \<Longrightarrow> (\<And>y. PROP A y \<Longrightarrow> PROP B x) \<Longrightarrow> PROP C \<Longrightarrow> PROP A x \<Longrightarrow> PROP B x"
  by uassm

lemma "\<And>x. PROP D \<Longrightarrow> (\<And>y. PROP A y \<Longrightarrow> PROP B x) \<Longrightarrow> PROP A x \<Longrightarrow> PROP C \<Longrightarrow> PROP B x"
  by assumption
  (* by uassm *)
end

end
