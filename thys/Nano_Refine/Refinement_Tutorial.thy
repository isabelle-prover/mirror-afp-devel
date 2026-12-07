(*
 * Copyright (c) 2026 Apple Inc. All rights reserved.
 *
 * SPDX-License-Identifier: BSD-2-Clause
 *)

chapter \<open>Tutorial\<close>

theory Refinement_Tutorial
  imports Refinement_Infrastructure
begin

unbundle lifting_syntax

text \<open>
This tutorial introduces the fundamental concepts of the refinement framework by example.
The framework provides a systematic approach to proving correctness of functional programs
by establishing relationships between different levels of abstraction.

It is generally recommended to step through each example line-by-line and inspect the proof states.
\<close>

paragraph \<open>What is Refinement?\<close>

text \<open>
Refinement is a formal method for proving that a concrete implementation correctly
realizes an abstract specification.
In the context of this framework, the abstract specification and concrete implementation
are both pure Isabelle/HOL functions.

The framework uses the \<^term>\<open>Transfer.Rel\<close> tag to mark refinement goals:
\<^item> \<^term>\<open>Transfer.Rel R c a\<close> means concrete value \<^term>\<open>c\<close> refines abstract value \<^term>\<open>a\<close>
  via relation \<^term>\<open>R\<close>
\<^item> Refinement relations \<open>R\<close> follow the type structure of \<open>c\<close> and \<open>a\<close>:
  function arrows \<open>\<Rightarrow>\<close> correspond to function relators \<open>===>\<close>
\<^item> The notation \<^term>\<open>Rel R a b\<close> is shorthand for \<^term>\<open>Transfer.Rel R a b\<close>
\<close>

paragraph \<open>Running Example: List-Set Refinement\<close>

text \<open>
We'll demonstrate the refinement framework through a concrete example: proving that
list operations correctly implement set operations. This showcases the key concepts
of refinement relations, proof methods, and automation.

Our main refinement relation connects lists to sets:
\<close>
definition
  "list_set_rel xs S = (S = set xs)"

text \<open>
\<^bold>\<open>Understanding the Relation:\<close>
\<^item> \<^term>\<open>list_set_rel\<close> relates a list \<^term>\<open>xs\<close> to a set \<^term>\<open>S\<close>
\<^item> The relation holds when \<^term>\<open>S = set xs\<close> (the set contains exactly the list elements)
\<^item> This allows us to prove that list operations refine corresponding set operations
\<close>

text \<open>
\<^bold>\<open>First Refinement Rule:\<close> We prove that \<^term>\<open>map\<close> refines \<^term>\<open>image\<close>:
\<close>
lemma map_image_refine: "((=) ===> list_set_rel ===> list_set_rel) map image"
  apply refine_start \<comment> \<open>Add \<open>Rel\<close> tag, and apply rule @{thm rrel_funI} repeatedly\<close>
  unfolding list_set_rel_def
  apply (refine_strip, simp) \<comment> \<open>\<open>refine_strip\<close> simply unfolds @{thm Transfer.Rel_def}\<close>
  \<comment> \<open>or simply:\<close>
  \<^cancel>\<open>apply refine_solve\<close>
  done

text \<open>
\<^bold>\<open>Understanding the Relation Type:\<close>
The type \<^term>\<open>((=) ===> list_set_rel ===> list_set_rel) map image\<close> can be read as:
\<^item> \<^term>\<open>(=)\<close> relates the function arguments: both \<^term>\<open>map\<close> and \<^term>\<open>image\<close> take the same function \<^term>\<open>f\<close>
\<^item> \<^term>\<open>list_set_rel\<close> relates the collection arguments: a list \<^term>\<open>xs\<close> to a set \<^term>\<open>S\<close>
\<^item> \<^term>\<open>list_set_rel\<close> relates the results: \<^term>\<open>map f xs\<close> to \<^term>\<open>f ` S\<close>

In other words: if we have a function \<^term>\<open>f\<close> and a list \<^term>\<open>xs\<close> that represents set \<^term>\<open>S\<close>,
then \<^term>\<open>map f xs\<close> represents the set \<^term>\<open>f ` S\<close>.
\<close>

text \<open>
\<^bold>\<open>Proof Strategy:\<close>
\<^item> \<open>refine_start\<close> adds the \<^term>\<open>Transfer.Rel\<close> tag and introduces function arguments
\<^item> Unfolding the relation definition reduces the goal to set equality
\<^item> \<open>refine_strip\<close> removes the \<^term>\<open>Transfer.Rel\<close> tag for direct reasoning
\<^item> Simplification completes the proof using \<^term>\<open>set (map f xs) = f ` set xs\<close>
\<close>

text \<open>\<^bold>\<open>Alternative Proofs\<close>:\<close>
lemma
  "((=) ===> list_set_rel ===> list_set_rel) map image"
  apply (intro rel_funI)
  unfolding list_set_rel_def
  by simp

lemma "((=) ===> list_set_rel ===> list_set_rel) map image"
  unfolding rel_fun_def list_set_rel_def by simp

text \<open>
\<^bold>\<open>Second Refinement Rule:\<close> We prove that \<^term>\<open>upt\<close> refines \<^term>\<open>atLeastLessThan\<close> (range sets):
\<close>
lemma upt_atLeastLessThan_refine:
  "((=) ===> (=) ===> list_set_rel) upt atLeastLessThan"
  apply refine_start
  unfolding list_set_rel_def
  apply (refine_strip, simp)
  \<comment> \<open>or simply:\<close>
  \<^cancel>\<open>apply refine_solve\<close>
  done

text \<open>
\<^bold>\<open>Understanding the Type:\<close>
\<^item> \<^term>\<open>((=) ===> (=) ===> list_set_rel) upt atLeastLessThan\<close>
\<^item> Both functions take two equal arguments (start and end indices)
\<^item> \<^term>\<open>upt i j\<close> produces \<open>[i, i+1, ..., j-1]\<close>
\<^item> \<^term>\<open>{i..<j}\<close> produces \<open>{i, i+1, ..., j-1}\<close>
\<^item> The results relate via \<^term>\<open>list_set_rel\<close>
\<close>
lemma
  "list_set_rel ([x + 1. x \<leftarrow> [0..<3]]) ((\<lambda>x. x + 1) ` {0..<3})"
  apply refine_init
  apply (refine_step add: map_image_refine)
   apply refine_solve
  apply (refine_step add: upt_atLeastLessThan_refine)
   apply (refine_strip, simp)
  apply refine_solve
  done

paragraph \<open>Proof Method Hierarchy -- Increasing Automation\<close>

text \<open>
The refinement framework provides several proof methods with increasing levels of automation:

\<^item> \<^bold>\<open>Manual Control:\<close> \<open>refine_step\<close> applies one refinement rule at a time
\<^item> \<^bold>\<open>Moderate Automation:\<close> \<open>refine_steps\<close> applies rules repeatedly and solves side-conditions
\<^item> \<^bold>\<open>Full Automation:\<close> \<open>refine\<close> initializes the goal and applies all available techniques

To debug a proof or understand what the automation is doing, you can always click on
a method and dissect its Eisbach method into individual steps.

Here's the same proof with increasing automation:
\<close>
lemma
  "list_set_rel ([x + 1. x \<leftarrow> [0..<3]]) ((\<lambda>x. x + 1) ` {0..<3})"
  apply refine_init
  apply (refine_step add: map_image_refine)
  apply (refine_steps add: upt_atLeastLessThan_refine)
  \<comment> \<open>apply steps repeatedly, and solve side-conditions\<close>
  done

text \<open>
\<^bold>\<open>Multiple Rules:\<close> You can provide multiple refinement rules to \<open>refine_steps\<close>:
\<close>
lemma
  "list_set_rel ([x + 1. x \<leftarrow> [0..<3]]) ((\<lambda>x. x + 1) ` {0..<3})"
  apply refine_init
  apply (refine_steps add: map_image_refine upt_atLeastLessThan_refine)
  done

text \<open>
\<^bold>\<open>Fully Automated:\<close> \<open>refine0\<close> combines initialization with automated proof search:
\<close>
lemma
  "list_set_rel ([x + 1. x \<leftarrow> [0..<3]]) ((\<lambda>x. x + 1) ` {0..<3})"
  by (refine0 add: map_image_refine upt_atLeastLessThan_refine)

text \<open>
\<^bold>\<open>Default Refinement Rules:\<close>

Instead of repeatedly specifying rules with \<open>add:\<close>, you can register them as default rules:
\<close>
lemmas [refine_rules] = map_image_refine upt_atLeastLessThan_refine
text \<open>
Now \<open>refine_step\<close>, \<open>refine_steps\<close>, and \<open>refine0\<close> will use these rules automatically.
This is particularly useful for building libraries of refinement rules that should always
be available.
\<close>
lemma
  "list_set_rel ([x + 1. x \<leftarrow> [0..<3]]) ((\<lambda>x. x + 1) ` {0..<3})"
  by refine0 \<comment> \<open>No need to specify rules - they're now defaults\<close>

paragraph \<open>When Refinement Relations Are Too Weak\<close>

text \<open>
Can we prove that \<^term>\<open>length\<close> refines \<^term>\<open>card\<close> under our \<^term>\<open>list_set_rel\<close>?
\<close>
lemma
  "(list_set_rel ===> (=)) (length) (card)"
  apply refine_start
  unfolding list_set_rel_def
  apply (refine_strip, simp)
  \<comment> \<open>Does not hold! Lists can have duplicates, but sets cannot.\<close>
  \<comment> \<open>For example: length [1,1,2] = 3 but card {1,2} = 2\<close>
  oops

text \<open>
\<^bold>\<open>Strengthening Relations:\<close>

We need a stronger relation that ensures the list has no duplicates:
\<close>
definition
  "list_set_rel_distinct xs S = (S = set xs \<and> distinct xs)"

text \<open>
This relation is stronger: it requires the list to have distinct elements.
Now we can prove the length/card refinement:
\<close>
lemma
  "(list_set_rel_distinct ===> (=)) (length) (card)"
  apply refine_start
  unfolding list_set_rel_distinct_def
  apply (refine_strip, simp)
  by (metis distinct_card) \<comment> \<open>Uses the fact that distinct lists have length = card\<close>

text \<open>
Here are two more refinements using this relation:
\<close>
lemma upt_atLeastLessThan_refine':
  "((=) ===> (=) ===> list_set_rel_distinct) upt atLeastLessThan"
  apply refine_start
  unfolding list_set_rel_distinct_def
  apply refine_solve
  done

lemma remdups_refine:
  "(list_set_rel ===> list_set_rel_distinct) remdups id"
  unfolding list_set_rel_distinct_def list_set_rel_def
  by refine0

text \<open>
\<^bold>\<open>Relation Weakening and Monotonicity:\<close>

Sometimes we have a refinement rule for a stronger relation, but our goal uses a weaker one.
For example, @{thm remdups_refine} produces \<^term>\<open>list_set_rel_distinct\<close>,
but our goal expects \<^term>\<open>list_set_rel\<close>.

The solution is \<^bold>\<open>weakening\<close>: if \<^term>\<open>R' \<le> R\<close> (relation \<^term>\<open>R'\<close> is stronger than \<^term>\<open>R\<close>),
then we can use a rule for \<^term>\<open>R'\<close> to prove a goal about \<^term>\<open>R\<close>.
\<close>
lemma list_set_rel_distinct_mono:
  "list_set_rel_distinct \<le> list_set_rel"
  apply safe
  unfolding list_set_rel_distinct_def list_set_rel_def
  by simp

lemma
  "list_set_rel ([x + 1. x \<leftarrow> remdups [0,0,2,2,2,1]]) ((\<lambda>x. x + 1) ` {0..<3::nat})"
  apply refine_init
  apply refine_step
   apply refine_solve
  \<^cancel>\<open>apply (refine_step add: remdups_refine)\<close> \<comment> \<open>this would fail due to mismatching relations\<close>
  \<comment> \<open>we need to apply ``weakening'' to use the fact that \<open>list_set_rel_distinct \<le> list_set_rel\<close>\<close>
  apply (refine_weaken add: remdups_refine)
  \<comment> \<open>Note that the refinement framework applies the rule although we haven't explicitly written
  \<open>id\<close> on the right-hand side\<close>
  subgoal
    apply (refine_strip, simp add: list_set_rel_def)
    apply auto
    done
  apply (rule list_set_rel_distinct_mono) \<comment> \<open>Proves the monotonicity constraint\<close>
  done

text \<open>
\<^bold>\<open>Streamlined Weakening Proof:\<close>

The framework provides automation for weakening through the \<open>mono_rules\<close> attribute
and the \<open>refine_mono\<close> method:
\<close>
lemma
  "list_set_rel ([x + 1. x \<leftarrow> remdups [0,0,2,2,2,1]]) ((\<lambda>x. x + 1) ` {0..<3::nat})"
proof -
  have [refine_fact]: "Rel list_set_rel [0, 0, 2, 2, 2, 1] {0..<3::nat}"
    by refine_strip (auto simp add: list_set_rel_def)
  note [mono_rules] = list_set_rel_distinct_mono \<comment> \<open>Register monotonicity rule\<close>
  note [refine_rules] = remdups_refine
  show ?thesis
    apply refine
    apply refine_weaken \<comment> \<open>Apply weakening automatically\<close>
    apply refine_solve
    apply refine_mono \<comment> \<open>applies \<open>mono_rules\<close> repeatedly to solve a \<open>\<le>\<close> goal\<close>
    done
qed

paragraph \<open>Refinement Rules With Side-Conditions\<close>

text \<open>We could attempt to prove this lemma:\<close>
lemma map_image_refine:
  "((=) ===> list_set_rel_distinct ===> list_set_rel_distinct) map image"
  apply refine_start \<comment> \<open>Add \<open>Rel\<close> tag, and apply rule @{thm rrel_funI} repeatedly\<close>
  unfolding list_set_rel_distinct_def
  apply (refine_strip, simp) \<comment> \<open>\<open>refine_strip\<close> simply unfolds @{thm Transfer.Rel_def}\<close>
  \<comment> \<open>or simply:\<close>
  \<^cancel>\<open>apply refine_solve\<close>
  \<comment> \<open>this cannot be proved\<close>
  oops

text \<open>
The reason we could not prove the lemma is that \<^term>\<open>map\<close> preserves
distinctness only when the function is injective.
Here is how to add this additional constraint to our refinement rule:
\<close>
lemma map_image_refine_distinct:
  "(list_set_rel_distinct ===> list_set_rel_distinct) (map f) (image f)" if "inj f"
  apply refine_start
  unfolding list_set_rel_distinct_def
  apply refine_strip
  using that inj_on_subset
  apply (subst distinct_map)
  by auto

text \<open>
\<^bold>\<open>Using Rules With Side-Conditions:\<close>

When applying such rules, the side-conditions become additional subgoals that must be proven:
\<close>
lemma
  "list_set_rel_distinct ([x + 1. x \<leftarrow> remdups [0..<3]]) ((\<lambda>x. x + 1) ` {0..<3::nat})"
  apply refine_init
  apply (refine_step add: map_image_refine_distinct)
  \<comment> \<open>the injectivity constraint became just another subgoal that can be solved with \<open>refine_solve\<close>\<close>
  apply (refine_steps add: remdups_refine; fail)
  apply refine_solve \<comment> \<open>Proves injectivity of \<open>\<lambda>x. x + 1\<close>\<close>
  done

text \<open>More streamlined proof:\<close>
lemma
  "list_set_rel_distinct ([x + 1. x \<leftarrow> remdups [0..<3]]) ((\<lambda>x. x + 1) ` {0..<3::nat})"
  by (refine add: map_image_refine_distinct remdups_refine)

paragraph \<open>Refining Union Operations\<close>

lemma append_union_refine[refine_rules]:
  "(list_set_rel ===> list_set_rel ===> list_set_rel) (@) (\<union>)"
  unfolding list_set_rel_def by refine

text \<open>How about \<^term>\<open>concat\<close> and \<open>\<Union>\<close>? \<open>\<longrightarrow>\<close> would need a new relation!
For this tutorial, we will stick to a simpler variant:\<close>
definition list_union where
  "list_union xs = (\<Union>x\<in>set xs. x)"

text \<open>Next, we want to prove this:\<close>
lemma
  "list_set_rel
    (concat [[x + 1, x + 2] . x \<leftarrow> [0, 10]])
    (list_union [{x + 1, x + 2} . x \<leftarrow> [0, 10]])"
  oops

\<comment> \<open>We need some more elementary refinements rules.\<close>
lemma concat_list_union_refine[refine_rules]:
  "(list_all2 list_set_rel ===> list_set_rel) concat list_union"
  apply refine_start
  unfolding list_set_rel_def list_union_def
  apply refine_strip
  apply simp
  using Sup_eqI Sup_least Sup_upper
  by (smt (verit, ccfv_threshold) imageE image_eqI in_set_conv_nth list_all2_conv_all_nth)

lemma Cons_insert_refine[refine_rules]:
  "((=) ===> list_set_rel ===> list_set_rel) Cons insert"
  apply refine_start
  unfolding list_set_rel_def
  apply refine_solve
  done

lemma Nil_empty_refine[refine_rules]:
  "list_set_rel [] {}"
  unfolding list_set_rel_def by refine

paragraph \<open>Handling Lambda Functions\<close>

text \<open>
When refinement goals involve lambda functions,
we sometimes need to handle function relators explicitly.
The framework provides \<open>rrel_funI\<close> to introduce function arguments:
\<close>
lemma
  "list_set_rel
    (concat [[x + 1, x + 2] . x \<leftarrow> [0, 10]])
    (list_union [{x + 1, x + 2} . x \<leftarrow> [0, 10]])"
  apply refine_init
  apply (refine_step add: concat_list_union_refine)
  apply (refine_step add: list.map_transfer)
  \<comment> \<open>for a library function \<open>f\<close> we can find existing theorems by searching for \<open>rel_fun f\<close>.\<close>
  \<^cancel>\<open>apply refine_solve\<close> \<comment> \<open>fails\<close>
  \<comment> \<open>we are stuck: we need to refine a lambda and we have a \<open>===>\<close> in the refinement relation\<close>
  \<comment> \<open>we can either prove a specific rule for the goal or ``restart'' refinement like so:\<close>
  apply (rule rrel_funI[where A = "(=)"])
  \<comment> \<open>usually we can simply write \<open>apply refine_start\<close>, but we needed to specify the relation here\<close>
  apply refine_steps \<comment> \<open>Now we can continue with normal refinement steps\<close>
  done

paragraph \<open>Handling \<^term>\<open>Let\<close>\<close>

text \<open>
The usual recipe is to unfold \<open>Let\<close> at the beginning of the refinement proof.
That is absolutely reasonable and usually works.
Goals with large terms could become hard to read, however.

Alternatively, one can try to keep \<open>Let\<close> around for better readability.
The following shows how the previous theorem can be re-stated with \<open>Let\<close>,
and how to refine \<open>Let\<close> using \<open>refine_let\<close>.
\<close>

lemma
  "list_set_rel
  (let
    xs = [[x + 1, x + 2] . x \<leftarrow> [0, 10]]
  in
    concat xs)
  (let
    xs = [{x + 1, x + 2} . x \<leftarrow> [0, 10]]
  in
    list_union xs)"
  apply refine_init
  text \<open>The following step does four things:
  \<^item> check that the head constant at the \<open>Let\<close> on the left-hand side is \<open>map\<close>
  \<^item> emit a tag \<open>\<paragraph>map\<close> to the assumptions (to set a ``bookmark'')
  \<^item> apply @{thm Let_refine}
  \<^item> apply @{thm list.map_transfer}
  \<close>
  apply (refine_let map add: list.map_transfer)
  apply (rule rrel_funI[where A = "(=)"])
  apply refine_steps
  done

paragraph \<open>Summary of Key Concepts\<close>

text \<open>
This tutorial has tried to cover the following concepts of the refinement framework:

\<^item> \<^bold>\<open>Refinement Relations:\<close> Binary relations that connect different abstraction levels
\<^item> \<^bold>\<open>Function Relators:\<close> The \<open>===>\<close> operator lifts relations to functions
\<^item> \<^bold>\<open>Proof Methods:\<close> From manual \<open>refine_step\<close> to automated \<open>refine\<close>
\<^item> \<^bold>\<open>Weakening:\<close> Using stronger relations to prove goals about weaker ones
\<^item> \<^bold>\<open>Side-Conditions:\<close> Additional constraints that become proof obligations
\<^item> \<^bold>\<open>Default Rules:\<close> Building libraries of refinement rules for automation
\<close>

paragraph \<open>General Workflow\<close>

text \<open>The following tries to give a rough recipe for the general workflow:

  \<^enum> State your theorem, using \<open>===>\<close>, adding any side-conditions as \<open>[refine_fact]\<close>.
  \<^enum> \<open>refine_start\<close>
  \<^enum> \<open>refine_steps\<close>
    \<^item> Does not terminate? Try \<open>refine_steps0\<close> or \<open>refine_step\<close>
  \<^enum> Inspect current goal
    \<^enum> It is a refinement goal:
      \<^item> Look for matching rules by querying for \<open>rel_fun\<close> and head constant.
      \<^item> Matching rule found? Try \<open>refine_step add: \<open>R\<close>\<close> and go back to 2.
      \<^item> Applying the rule failed? See troubleshooting below.
      \<^item> No rule found? Write a new one that applies to the current goal.
    \<^enum> The goal is a \<open>\<le>\<close>
      \<^item> Try \<open>refine_mono\<close>.
      \<^item> Does not solve it? Try \<open>(rule mono_rules)+\<close>; add missing rules to \<open>[mono_rules]\<close>.
    \<^enum> The goal is a side condition?
      \<^item> Try \<open>refine_solve\<close>.
      \<^item> If this fails, open a subgoal, apply \<open>refine_strip\<close> to remove the \<open>Rel\<close> tag,
        and work with your usual tricks.
  \<^enum> Go back to 3 until no goals remain.
  \<^enum> If your proof only consists of \<open>refine_start\<close> and \<open>refine_step(s)\<close>,
     you could now refactor it into a single \<open>refine\<close> or \<open>refine0\<close>.
\<close>

paragraph \<open>Troubleshooting\<close>

text \<open>Help, my rule doesn't apply:

\<^item> You can try to manually apply your rule \<open>R\<close>: \<open>apply (rule R[rrel_funD])\<close>
  (possibly with \<open>using [[unify_trace_failure]]\<close>)
\<^item> If your rule doesn't apply due to mismatching relations, try \<open>refine_weaken add: R\<close>
\<^item> If your rule doesn't apply due to mismatching lhs/rhs: you need a different rule
\<^item> If you need to move a \<open>\<lambda>\<close> out of the way first, try \<open>refine_start\<close> (see section on \<open>\<lambda>\<close> above)
\<close>

paragraph\<open>Tracing\<close>

text \<open>To trace the refinement, you can use the variants of refinement tactics
suffixed with a \<open>T\<close>, e.g. \<open>refine_stepT\<close>.
They emit tags to the goal that indicate which refinement rules were applied.\<close>

paragraph \<open>Tips \& Tricks\<close>

text \<open>
\<^item> To improve maintainability of your proofs, you can use Eisbach to clearly indicate
  where a weakening is applied:
  \<^verbatim>\<open>apply (match conclusion in \<open>Rel _ (zip _ _) _\<close> \<Rightarrow> refine_weaken)\<close>
\<close>

end