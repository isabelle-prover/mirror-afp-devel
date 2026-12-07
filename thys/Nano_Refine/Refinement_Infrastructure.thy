(*
 * Copyright (c) 2026 Apple Inc. All rights reserved.
 *
 * SPDX-License-Identifier: BSD-2-Clause
 *)

chapter \<open>Infrastructure\<close>

theory Refinement_Infrastructure
  imports AutoCorres2.Tagging
begin

section \<open>Intro\<close>

subsection \<open>Overview\<close>

text \<open>
Nano Refine is a lightweight framework for refinement proofs between pure Isabelle/HOL functions.
A refinement theorem states that a concrete function refines an abstract one
with respect to a relation that follows their types,
e.g.\ that \<open>map\<close> on lists refines \<open>image\<close> on sets.
Typically, the concrete side operates on implementation-oriented data
(e.g.\ machine words or lists), and the abstract side on mathematical data
(e.g.\ natural numbers or sets).

The entry consists of this theory, which provides the proof methods, followed by a tutorial,
a library of refinement rules, and an example on bounded machine-word arithmetic.
\<close>

subsection \<open>Key Principles\<close>

text \<open>
\<^item> \<^bold>\<open>Top-down proof construction\<close>: Proofs proceed top-down along the term structure.
  In contrast, \<open>transfer_prover\<close> constructs relations bottom-up.
\<^item> \<^bold>\<open>Bottom-up refinement\<close>: The concrete implementation is given, e.g.\ obtained
  by translation from a programming language, and is proved to refine an abstract specification.
  This is the opposite direction of stepwise refinement tools such as Autoref,
  which derive a concrete implementation from an abstract program.
\<^item> \<^bold>\<open>Relational reasoning\<close>: Binary relations connect different abstraction levels.
  The structure of these relations follows the types of functions.
  Type arrows \<open>\<Rightarrow>\<close> correspond to function relators \<open>===>\<close>.
\<^item> \<^bold>\<open>Compositional\<close>: Complex refinements are built from simpler ones.
\<^item> \<^bold>\<open>Automation\<close>: Unlike \<open>transfer_prover\<close>,
  this framework prioritizes predictability over full automation:
  proofs may require more manual guidance but offer greater control and more reliable outcomes.
\<close>

subsection \<open>Related Work\<close>

text \<open>
\<^item> \<^bold>\<open>Transfer.\<close> The \<open>transfer\<close> package and \<open>transfer_prover\<close> \<^cite>\<open>"Huffman-Kuncar:2013"\<close>
  construct relations bottom-up, following the structure of a term, and discharge
  premises by rules for specific properties such as \<^const>\<open>bi_unique\<close> or \<^const>\<open>bi_total\<close>.
  Nano Refine instead works top-down from a goal \<^term>\<open>Transfer.Rel R c a\<close>
  relating two given functions \<open>c\<close> and \<open>a\<close>.
  It reuses the infrastructure of \<open>transfer\<close>: the function relator \<^const>\<open>rel_fun\<close>,
  the \<^const>\<open>Transfer.Rel\<close> tag, and the shape of transfer rules.
  Thus, existing transfer rules can be used as refinement rules without modification.
\<^item> \<^bold>\<open>Conditional Parametricity.\<close> \<^verbatim>\<open>HOL-Library.Conditional_Parametricity\<close>
  \<^cite>\<open>"Gilcher-Lochbihler-Traytel:2017"\<close> is also
  goal-directed and also builds on \<^const>\<open>Transfer.Rel\<close>.
  It solves a different problem, however: it proves parametricity theorems
  \<open>R f f\<close> for a single constant from its definition,
  collecting the required relator properties as conditions.
  The AFP entry \<^verbatim>\<open>Conditional_Transfer_Rule\<close> \<^cite>\<open>"Milehins:2021"\<close>
  similarly synthesizes conditional transfer rules for constants.
  Nano Refine relates two \<^emph>\<open>different\<close> functions, which need not be related by
  their definitions at all.
\<^item> \<^bold>\<open>Parametricity and Autoref.\<close> The parametricity tool of the AFP entry
  \<^verbatim>\<open>Automatic_Refinement\<close> by Lammich \<^cite>\<open>"Lammich:2013"\<close> is technically closest:
  it also applies rules in a goal-directed manner, adjusting their arity, and handles \<open>Let\<close>.
  It lives in a different universe, however: relations are sets of pairs,
  with their own function relator.
  Hence existing transfer rules cannot be reused directly.
  Autoref, which builds on this tool, \<^emph>\<open>synthesizes\<close> a concrete implementation,
  guided by priorities and type-based heuristics.
  In contrast, Nano Refine verifies a given implementation against a given specification,
  i.e.\ refinement proceeds bottom-up.

What sets Nano Refine apart is the combination of the following features:
\<^item> \<^bold>\<open>Side conditions.\<close> Refinement rules can have arbitrary premises, such as
  injectivity of a function or bounds on machine words.
  When a rule is applied, its premises become ordinary subgoals, which
  \<open>refine_solve\<close> attempts to solve from user-provided \<open>refine_fact\<close>s, assumptions,
  or the simplifier. Side conditions that cannot be solved are left to the user.
\<^item> \<^bold>\<open>Weakening.\<close> A rule for a stronger relation can be applied to a goal with a weaker one
  (\<open>refine_weaken\<close>). The resulting \<open>\<le>\<close> goals are solved by a dedicated rule set
  \<open>mono_rules\<close>. The automated methods also try weakening against facts and assumptions.
  The related tools apply rules by resolution, so relations have to match exactly.
  Autoref can solve \<open>\<subseteq>\<close> goals between relations, but only where a rule
  states them as explicit side conditions.
\<^item> \<^bold>\<open>Predictable automation.\<close> The proof methods form a hierarchy of small Eisbach methods,
  from single steps (\<open>refine_step\<close>) to brute force (\<open>refine_all\<close>),
  which can be dissected when a proof fails.
  Rule precedence is explicit: newer \<open>refine_rules\<close> take precedence,
  and \<open>refine_rules_fallback\<close> are tried last.
\<^item> \<^bold>\<open>Readability.\<close> \<open>Let\<close>-bindings can be refined one at a time,
  leaving tags in the proof state, and tracing variants of the methods record the applied rules.
\<close>

text_raw \<open>
\begin{table}[h]
\centering
\begin{tabular}{l|c|c|c|c|c}
 & \textsf{transfer\_prover} & \textsf{Cond.\ Param.} & \textsf{Parametricity} & \textsf{Autoref} & \textsf{Nano Refine} \\ \hline
proof search & bottom-up & top-down & top-down & top-down & top-down \\
relates & $f$, $f'$ & $f$, $f$ & $f$, $f'$ & synthesizes $f'$ & $f$, $f'$ \\
relations & \textsf{rel\_fun} & \textsf{rel\_fun} & sets & sets & \textsf{rel\_fun} \\
side conditions & transfer rules & returned & left open & solvers & solvers / left open \\
weakening & no & no & no & no & yes \\
rule database & \textsf{transfer\_raw} & \textsf{transfer\_raw} & own & own & own \\
\end{tabular}
\caption{Comparison of Nano Refine with related tools}
\end{table}
\<close>

text \<open>
\<^bold>\<open>Rule database.\<close> Nano Refine does not use the transfer database (\<open>transfer_raw\<close>).
Since the proof methods try rules in order and keep the first successful result,
the order of rules determines the proof. Therefore, separate rule sets are maintained for explicit
control over precedence. Moreover, \<open>transfer_raw\<close> contains many rules generated by the lifting
package whose premises are relator properties. We conjecture (untested)
that these could lead to excessive backtracking in a top-down search.
\<close>

section \<open>Implementation\<close>

subsection \<open>Basic Definitions\<close>

text \<open>Facts and slots referred to by the ML implementation.\<close>

lemma rrel_funI [intro]:
  assumes "\<And>x y. A x y \<Longrightarrow> Transfer.Rel B (f x) (g y)"
  shows "Transfer.Rel (rel_fun A B) f g"
  using assms by (simp add: rel_fun_def Transfer.Rel_def)

text \<open>To prevent instantiation of schematic assumptions.\<close>
definition
  "PROTECTED (PROP x) \<equiv> PROP x"

text \<open>A slot for \<open>\<le>\<close> rules.\<close>
named_theorems mono_rules

lemma assm_tagI:
  P if "\<paragraph>t \<Longrightarrow> P"
  by (rule that, rule ASM_TAG_I)

ML_file \<open>nano_refine.ML\<close>

subsection \<open>Attributes\<close>

text \<open>This attribute is the main workhorse. It transforms refinement theorems of the form
\<open>(A ===> B) f g\<close> into \<open>intro\<close> rules of the form \<open>\<And>x y. A x y \<Longrightarrow> B (f x) (g y)\<close>.
We actually use \<open>rrel_funD\<close> in the proof methods, which can handle additional transfer tags:
\<open>Transfer.Rel (A ===> B) f g\<close> \<open>\<longrightarrow>\<close> \<open>\<And>x y. A x y \<Longrightarrow> Transfer.Rel B (f x) (g y)\<close>.
\<close>

attribute_setup rel_funD = \<open>
  Scan.lift (Args.mode "rear")
  >> (fn defer => Thm.rule_attribute [] (fn context =>
    Nano_Refine.rel_funD (not defer) (Context.proof_of context)))
\<close>
\<open>iterate \<open>THEN rel_funD\<close>, adding new assumptions at the back if mode \<open>(rear)\<close> is specified.\<close>

attribute_setup rrel_funD = \<open>
  Scan.lift (Args.mode "rear")
  >> (fn defer => Thm.rule_attribute [] (fn context =>
    Nano_Refine.rrel_funD (not defer) (Context.proof_of context)))
\<close>
\<open>iterate \<open>THEN rrel_funD\<close>, adding new assumptions at the back if mode \<open>(rear)\<close> is specified.\<close>


subsection \<open>Proof Methods\<close>

text \<open>
The \<open>transfer\<close> package tags proof states with \<open>Transfer.Rel\<close> to control unification.
We reuse this trick. We maintain the invariant that any refinement goal is of the form
\<open>Transfer.Rel R c a\<close>, where \<open>R\<close> is the refinement relation,
which refines the ``concrete'' value \<open>c\<close> to the ``abstract'' value \<open>a\<close>.

This yields two advantages:
\<^item> a clear distinction between refinement goals and side conditions
\<^item> fewer surprises by higher-order unification
\<close>

text \<open>Establishes the invariant -- adds the \<open>Rel\<close> tag.\<close>
method_setup refine_init =
  \<open>Scan.succeed (SIMPLE_METHOD' o Nano_Refine.refine_init_tac)\<close>
  \<open>add \<open>Transfer.Rel\<close> tag (if not already present)\<close>

text \<open>Apply rule \<open>rrel_funI\<close> but try to preserve names of bounds from lambdas.
      If the relation is a schematic variable, mark the assumption as \<open>PROTECTED\<close>.\<close>
method_setup rrel_funI =
  \<open>Scan.succeed (fn ctxt => SIMPLE_METHOD (Nano_Refine.rrel_funI_tac ctxt 1))\<close>
  "apply rrel_funI and restore lambda variable names; mark schematic relations as PROTECTED"

text \<open>Establishes the invariant, then turns \<open>(A ===> B ===> C) f g\<close>
into an intro goal with \<open>A\<close> and \<open>B\<close> as assumptions and \<open>C\<close> as the conclusion.\<close>
method refine_start0 = refine_init, (rrel_funI+)?

text \<open>Attribute for refinement rules, analogous to attribute \<open>transfer_rule\<close>.\<close>
named_theorems refine_rules
named_theorems refine_rules_fallback \<comment> \<open>low priority rules\<close>

text \<open>To get access to reversed \<open>refine_rules\<close>,
  such that rules that are installed later take precedence.
  Fallback rules are not reversed, so the newest low priority rules takes lowest precedence.\<close>
setup \<open>
Global_Theory.add_thms_dynamic (@{binding refine_rules_rev},
  fn context =>
    rev (Named_Theorems.get (Context.proof_of context) @{named_theorems refine_rules})
    @ Named_Theorems.get (Context.proof_of context) @{named_theorems refine_rules_fallback}
  )
\<close>

attribute_setup transfer_tag = \<open>
  Scan.succeed (Thm.rule_attribute [] (K Nano_Refine.add_rel_tag))
\<close>
\<open>add \<^term>\<open>Transfer.Rel\<close> tag\<close>

text \<open>Try to apply refinement rules in various combinations. Special treatment for \<open>id\<close> and \<open>o\<close>.\<close>
method refine_step uses add =
  rule_tac add[rrel_funD] refine_rules_rev[rrel_funD]
| rule_tac add[rrel_funD, unfolded id_def comp_def]
       refine_rules_rev[rrel_funD, unfolded id_def comp_def]
| rule_tac add[transfer_tag] refine_rules_rev[transfer_tag]
| rule_tac add[transfer_tag, unfolded id_def comp_def]
       refine_rules_rev[transfer_tag, unfolded id_def comp_def]

text \<open>Same but, with tracing.\<close>
method refine_stepT uses add =
  rule_tac add[tag, rrel_funD, push_tags] refine_rules_rev[tag, rrel_funD, push_tags]
| rule_tac add[tag, rrel_funD, unfolded id_def comp_def, push_tags]
       refine_rules_rev[tag, rrel_funD, unfolded id_def comp_def, push_tags]
| rule_tac add[transfer_tag] refine_rules_rev[transfer_tag]
| rule_tac add[transfer_tag, unfolded id_def comp_def]
       refine_rules_rev[transfer_tag, unfolded id_def comp_def]

text \<open>Solve refinement goal by assumption.\<close>
method_setup refine_tag_asm =
  \<open>Scan.succeed (SIMPLE_METHOD' o Nano_Refine.tag_asm_tac)\<close>
  \<open>Add \<open>Rel\<close> tag to assumptions\<close>
method_setup refine_strip_tag_asm =
  \<open>Scan.succeed (SIMPLE_METHOD' o Nano_Refine.strip_tag_asm_tac)\<close>
  \<open>Strip \<open>Rel\<close> tag from assumptions\<close>
method refine_assm = refine_tag_asm, assumption

text \<open>Sometimes we want to apply a rule \<open>(A ===> B) f g\<close> to a goal \<open>(A' ===> B') f g\<close>,
where \<open>A' \<le> A\<close> and \<open>B \<le> B'\<close>. This step is called ``weakening''.\<close>

lemma rel_mono:
  "Transfer.Rel B x y" if "Transfer.Rel A x y" "A \<le> B"
  using that unfolding Transfer.Rel_def by auto

lemma rel_mono':
  "Transfer.Rel B x y" if "Transfer.Rel A x y" "Transfer.Rel (\<le>) A B"
  using that unfolding Transfer.Rel_def by auto

method_setup refine_mono = \<open>
  Attrib.thms >> (fn add_thms => fn ctxt =>
    SIMPLE_METHOD (Nano_Refine.refine_mono_tac add_thms ctxt))
\<close> \<open>Solve \<open>\<le>\<close> goals.\<close>

text \<open>Remove all tags.\<close>
method refine_strip = unfold Transfer.Rel_def

text \<open>A fact slot for solving side conditions.\<close>
named_theorems refine_fact

text \<open>Solve a side condition.\<close>
method refine_solve0 uses add = rule add refine_fact; fail | refine_assm | assumption

text \<open>Solve a side condition, but also use the simplifier.\<close>
method refine_solve uses add = refine_solve0 add: add | simp add: Transfer.Rel_def; fail

text \<open>
Apply a weakening step in refinement proofs.

A weakening allows applying a refinement rule \<open>(A ===> B) f g\<close> to a goal \<open>(A' ===> B') f g\<close>
when \<open>A' \<le> A\<close> (the precondition can be strengthened) and \<open>B \<le> B'\<close> (the postcondition
can be weakened). This is achieved by first applying the monotonicity rule \<open>rel_mono\<close>,
then attempting to match the rule using \<open>refine_step\<close>.

Usage: Apply when \<open>refine_step\<close> fails due to relation mismatch but the relations
are ordered appropriately. The method will attempt to bridge the gap automatically.
The ordering constraints can subsequently be proven with \<open>refine_mono\<close>.
\<close>
method refine_weaken uses add =
  rule_tac rel_mono,
  refine_step add: add

method refine_weakenT uses add =
  rule_tac rel_mono,
  refine_stepT add: add

text \<open>Wrapper to make an Eisbach method \<open>m\<close> ``simple'': emulates \<open>apply - apply m\<close>.\<close>
method_setup simple' =
  \<open>Method.text_closure >> (fn text => fn ctxt => fn _ => Method.evaluate_runtime text ctxt [])\<close>
  "inserts facts, followed by argument method with empty chained facts"

method simple methods m = insert method_facts, simple' m

text \<open>Try to apply refinement rules and solve resulting side-conditions repeatedly.\<close>
method refine_steps0  uses add = simple \<open>(refine_step  add: add | refine_solve)+\<close>
method refine_steps0T uses add = simple \<open>(refine_stepT add: add | refine_solve)+\<close>

method refine_weaken_solve = simple \<open>rule_tac rel_mono, refine_solve, rule_tac mono_rules\<close>

text \<open>Try all of the above.\<close>
method refine_steps uses add = simple \<open>(
    refine_step add: add | refine_solve | solves refine_mono | refine_weaken_solve
  )+\<close>

method refine_stepsT uses add = simple \<open>(
    refine_stepT add: add | refine_solve | solves refine_mono | refine_weaken_solve
  )+\<close>

text \<open>Like \<open>refine_start0\<close> but also moves over product cases.\<close>
method refine_start = simple \<open>
  refine_init,
  (rrel_funI,
    (
      ((refine_tag_asm, erule case_prod_transfer[rrel_funD, rotated], refine_strip_tag_asm)?,
        rrel_funI)+
      )?
  )?\<close>

text \<open>Initialize goal, then try ``conservative'' refinement steps.\<close>
method refine0 uses add = simple \<open>(refine_start | refine_init), (refine_steps0 add: add)\<close>

text \<open>Initialize goal, then try all possible refinement steps.\<close>
method refine uses add = simple \<open>(refine_start | refine_init), (refine_steps add: add)\<close>

method_setup refine_defer =
  \<open>Scan.succeed (K (SIMPLE_METHOD Nano_Refine.defer_schematic_rel_fun_tac))\<close>
  \<open>Defer goal if it has schematic rel_fun relation\<close>

text \<open>Like \<open>refine\<close>, but handles multiple goals with schematic \<^term>\<open>rel_fun\<close> relations
  by deferring them until other goals have been solved.\<close>
method refine_all uses add = simple \<open>(refine_defer?, refine add: add)+\<close>


subsection \<open>Syntax\<close>

abbreviation "Rel r a b \<equiv> Transfer.Rel r a b"

bundle refine_syntax
begin

text \<open>This syntax can help to make long refinement goals more readable.\<close>
notation (output) Rel ("\<Parallel> (_) \<triangleright> /(_) /\<frown> /(_)")

unbundle lifting_syntax

end


subsection \<open>Let\<close>

text \<open>
The usual recipe is to unfold \<open>Let\<close> at the beginning of the refinement proof.
Alternatively, one can try to keep \<open>Let\<close> around for better readability.
The following can then be used to handle \<open>Let\<close>-bindings, one at a time.
\<close>

lemma Let_refine:
  "B (Let a f) (Let b g)"
  if "Transfer.Rel A a b" "Transfer.Rel (rel_fun A B) f g"
  using that
  unfolding rel_fun_def Let_def Transfer.Rel_def
  apply simp
  done

method refine_let0 uses add =
  rule_tac Let_refine[rrel_funD], refine_step add: add

text \<open>Helpers to insert tags from matched terms.\<close>

method_setup assm_tag_str = \<open>
  Args.term >> (fn t => fn ctxt =>
    SIMPLE_METHOD' (Nano_Refine.assm_tag_str_tac ctxt t))
\<close> "insert stringified term as assumption tag"

text \<open>Helpers to match head terms in \<open>Let\<close>.\<close>

method_setup match_let = \<open>
  Args.term >> (fn head => fn ctxt =>
    SIMPLE_METHOD (Nano_Refine.match_let_tac head 1))
\<close> "check that the bound term of the head \<open>Let\<close> has head \<open>t\<close>"

text \<open>
The following methods check that the head constant on the lhs is \<open>t\<close>.
If yes, \<open>refine_let0\<close> is applied.
At the same time, a tag is emitted to the goal to indicate where \<open>t\<close> was refined.
This can be used to improve readability and maintainability of proofs.
\<close>
method refine_let for t uses add =
  match_let t,
  assm_tag_str t,
  refine_let0 add: add

method refine_let_steps for t uses add =
  refine_let t add: add,
  (refine_steps0 add: add)?,
  (rrel_funI+)?

end