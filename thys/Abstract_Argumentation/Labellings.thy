(* D. Fuenmayor and A. Steen, August 2021 *)
(* This file contains labelling-based semantics for argumentation frameworks. *)
(* Auxiliary references:
 [BCG 2011] Baroni, P., M. Caminada and M. Giacomin, An introduction to argumentation semantics,
            Knowledge Engineering Review (2011)
*)
theory Labellings
  imports Argumentation_Base
begin

section \<open>Labelling-Based Argumentation Semantics\<close>

text \<open>We define legal argument labels, commitment between labellings, and the standard labelling
semantics over a restricted domain.\<close>

(***********************************************************)
(* Preliminary notions.                                    *)
(***********************************************************)

text \<open>The following definitions, based on [BCG 2011], apply to arbitrarily labelled arguments and
provide the building blocks for labelling semantics.\<close>

(* An argument is termed legally-in if all of its attackers are labelled out ([BCG 2011] Def. 9). *)
definition legallyIn :: \<open>'a Set \<Rightarrow> 'a Rel \<Rightarrow> 'a Labelling \<Rightarrow> 'a \<Rightarrow> bool\<close> ("legallyIn\<^sup>_")
  where \<open>legallyIn\<^sup>\<A> att Lab \<equiv> \<lambda>x.  (\<forall>y. \<A> y \<longrightarrow> (att y x) \<longrightarrow> out Lab y)\<close>

(* An argument is termed legally-out if it has an in-labelled attacker ([BCG 2011] Def. 9). *)
definition legallyOut :: \<open>'a Set \<Rightarrow> 'a Rel \<Rightarrow> 'a Labelling \<Rightarrow> 'a \<Rightarrow> bool\<close> ("legallyOut\<^sup>_")
  where \<open>legallyOut\<^sup>\<A> att Lab \<equiv>  \<lambda>x.  (\<exists>y. \<A> y \<and> (att y x) \<and> in Lab y)\<close>

(* An argument is termed legally-undec if it is neither legally-in nor legally-out ([BCG2011] Def. 17). *)
definition legallyUndec :: \<open>'a Set \<Rightarrow> 'a Rel \<Rightarrow> 'a Labelling \<Rightarrow> 'a \<Rightarrow> bool\<close> ("legallyUndec\<^sup>_")
  where \<open>legallyUndec\<^sup>\<A> att Lab \<equiv> \<lambda>x. \<not>legallyIn\<^sup>\<A> att Lab x \<and> \<not>legallyOut\<^sup>\<A> att Lab x\<close>

(* Def. 28 from [BCG 2011] *)
definition lessOrEquallyCommittedLab :: \<open>'a Labelling \<Rightarrow> 'a Set \<Rightarrow> 'a Labelling \<Rightarrow> bool\<close> ("_\<sqsubseteq>\<^sup>__") 
  where "L1 \<sqsubseteq>\<^sup>\<A> L2 \<equiv> (in(L1) \<subseteq>\<^sub>p\<^sup>\<A> in(L2)) \<and> (out(L1) \<subseteq>\<^sub>p\<^sup>\<A> out(L2))"
definition compatibleLab :: \<open>'a Labelling \<Rightarrow> 'a Set \<Rightarrow> 'a Labelling \<Rightarrow> bool\<close> ("_\<asymp>\<^sup>__")
  where "L1 \<asymp>\<^sup>\<A> L2 \<equiv> (in(L1) \<inter>\<^sub>p out(L2)) \<approx>\<^sup>\<A> \<lbrace>-\<rbrace> \<and> (out(L1) \<inter>\<^sub>p in(L2)) \<approx>\<^sup>\<A> \<lbrace>-\<rbrace>"


(***********************************************************)
(* Conflict-free labellings.                               *)
(***********************************************************)

text \<open>A labelling is conflict-free if (i) no in-labelled argument is legally out, meaning that it
has no in-labelled attacker, and (ii) every out-labelled argument is legally out [BCG 2011,
Definition 16].\<close>
definition conflictfreeLab :: \<open>'a Set \<Rightarrow> 'a Rel \<Rightarrow> 'a Labelling \<Rightarrow> bool\<close> ("conflictfreeLab\<^sup>_")
  where \<open>conflictfreeLab\<^sup>\<A> \<equiv> \<lambda>att Lab. \<forall>x. \<A> x \<longrightarrow> (in Lab x  \<longrightarrow> \<not>legallyOut\<^sup>\<A> att Lab x) \<and> (out Lab x \<longrightarrow> legallyOut\<^sup>\<A> att Lab x)\<close>


(***********************************************************)
(* Admissible labellings.                                  *)
(***********************************************************)

text \<open>A labelling is admissible if (i) every in-labelled argument is legally in and (ii) every
out-labelled argument is legally out [BCG 2011, Definition 10].\<close>
definition admissibleLab :: \<open>'a Set \<Rightarrow> 'a Rel \<Rightarrow> 'a Labelling \<Rightarrow> bool\<close> ("admissibleLab\<^sup>_")
  where \<open>admissibleLab\<^sup>\<A> \<equiv> \<lambda>att Lab. \<forall>x. \<A> x \<longrightarrow> (in Lab x \<longrightarrow> legallyIn\<^sup>\<A> att Lab x) \<and> (out Lab x \<longrightarrow> legallyOut\<^sup>\<A> att Lab x)\<close>


(***********************************************************)
(* Complete labellings.                                    *)
(***********************************************************)

text \<open>A complete labelling is an admissible labelling in which every undec-labelled argument is
legally undecided [BCG 2011, Definition 10].\<close>
definition completeLab :: \<open>'a Set \<Rightarrow> 'a Rel \<Rightarrow> 'a Labelling \<Rightarrow> bool\<close> ("completeLab\<^sup>_")
  where \<open>completeLab\<^sup>\<A> \<equiv> \<lambda>att Lab. admissibleLab\<^sup>\<A> att Lab \<and> (\<forall>x. \<A> x \<longrightarrow> undec Lab x \<longrightarrow> legallyUndec\<^sup>\<A> att Lab x)\<close>
 

text \<open>Equivalently, a labelling is complete if, for every argument A, (i) A is labelled in if and
only if all its attackers are labelled out, and (ii) A is labelled out if and only if it has
an in-labelled attacker [BCG 2011, Proposition 2].\<close>
definition completeLab2 :: \<open>'a Set \<Rightarrow> 'a Rel \<Rightarrow> 'a Labelling \<Rightarrow> bool\<close> ("completeLab2\<^sup>_")
  where \<open>completeLab2\<^sup>\<A> \<equiv> \<lambda>att Lab. (\<forall>x. \<A> x \<longrightarrow> (in Lab x \<longleftrightarrow> legallyIn\<^sup>\<A> att Lab x) \<and>
                                              (out Lab x \<longleftrightarrow> legallyOut\<^sup>\<A> att Lab x))\<close>

(* Both definitions, in fact, coincide: *)
lemma complete_defEq: \<open>completeLab\<^sup>\<A> att Lab \<longleftrightarrow> completeLab2\<^sup>\<A> att Lab\<close>
  by (smt (verit, ccfv_SIG) Label.exhaust Label.simps(3) Label.simps(5) admissibleLab_def
     completeLab2_def completeLab_def inset_def legallyIn_def legallyOut_def legallyUndec_def
      outset_def undecset_def)

(***********************************************************)
(* Grounded labellings.                                    *)
(***********************************************************)

text \<open>A grounded labelling is a complete labelling whose in-set is minimal, or equivalently least,
under set inclusion [BCG 2011, Definition 20]. The two definitions below are proved equivalent
in @{text "Lab_Properties.thy"}.\<close>
definition groundedLab :: \<open>'a Set \<Rightarrow> 'a Rel \<Rightarrow> 'a Labelling \<Rightarrow> bool\<close> ("groundedLab\<^sup>_")
  where \<open>groundedLab\<^sup>\<A> att Lab \<equiv> minimal\<^sup>\<A> (completeLab\<^sup>\<A> att) Lab in\<close>

definition groundedLab2 :: \<open>'a Set \<Rightarrow> 'a Rel \<Rightarrow> 'a Labelling \<Rightarrow> bool\<close> ("groundedLab2\<^sup>_")
  where \<open>groundedLab2\<^sup>\<A> att Lab \<equiv> least\<^sup>\<A> (completeLab\<^sup>\<A> att) Lab in\<close>

(***********************************************************)
(* Preferred labellings.                                   *)
(***********************************************************)

text \<open>Definition 22 from [BCG 2011].\<close>
definition preferredLab :: \<open>'a Set \<Rightarrow> 'a Rel \<Rightarrow> 'a Labelling \<Rightarrow> bool\<close> ("preferredLab\<^sup>_")
  where \<open>preferredLab\<^sup>\<A> att Lab \<equiv> maximal\<^sup>\<A> (completeLab\<^sup>\<A> att) Lab in\<close>

(***********************************************************)
(* Ideal labellings.                                       *)
(***********************************************************)

text \<open>A quasi-ideal labelling is an admissible labelling that is no more committed than any
preferred labelling.\<close>
definition qidealLab :: \<open>'a Set \<Rightarrow> 'a Rel \<Rightarrow> 'a Labelling \<Rightarrow> bool\<close> ("qidealLab\<^sup>_")
  where \<open>qidealLab\<^sup>\<A> att Lab \<equiv> admissibleLab\<^sup>\<A> att Lab \<and> (\<forall>L. preferredLab\<^sup>\<A> att L \<longrightarrow> Lab \<sqsubseteq>\<^sup>\<A> L)\<close>  

text \<open>The ideal labelling of AF is the greatest, or equivalently maximal, quasi-ideal labelling with
respect to @{text "\<sqsubseteq>"} [BCG 2011, Definition 29].\<close>
definition idealLab :: \<open>'a Set \<Rightarrow> 'a Rel \<Rightarrow> 'a Labelling \<Rightarrow> bool\<close> ("idealLab\<^sup>_")
  where \<open>idealLab\<^sup>\<A> att Lab \<equiv> qidealLab\<^sup>\<A> att Lab \<and> (\<forall>L. qidealLab\<^sup>\<A> att L \<longrightarrow> L \<sqsubseteq>\<^sup>\<A> Lab)\<close>
definition idealLab2 :: \<open>'a Set \<Rightarrow> 'a Rel \<Rightarrow> 'a Labelling \<Rightarrow> bool\<close> ("idealLab2\<^sup>_")
  where \<open>idealLab2\<^sup>\<A> att Lab \<equiv> qidealLab\<^sup>\<A> att Lab \<and> (\<forall>L. qidealLab\<^sup>\<A> att L \<and> Lab \<sqsubseteq>\<^sup>\<A> L \<longrightarrow> L \<cong>\<^sup>\<A> Lab)\<close> 

(***********************************************************)
(* Stable labellings.                                      *)
(***********************************************************)

text \<open>Definition 24 from [BCG 2011].\<close>
definition stableLab :: \<open>'a Set \<Rightarrow> 'a Rel \<Rightarrow> 'a Labelling \<Rightarrow> bool\<close> ("stableLab\<^sup>_")
  where \<open>stableLab\<^sup>\<A> att Lab \<equiv> completeLab\<^sup>\<A> att Lab \<and> (\<forall>x. \<A> x \<longrightarrow> Lab(x) \<noteq> Undec)\<close>

(***********************************************************)
(* Semi-stable labellings.                                 *)
(***********************************************************)

text \<open>Definition 26 from [BCG 2011].\<close>
definition semistableLab :: \<open>'a Set \<Rightarrow> 'a Rel \<Rightarrow> 'a Labelling \<Rightarrow> bool\<close> ("semistableLab\<^sup>_")
  where \<open>semistableLab\<^sup>\<A> att Lab \<equiv> minimal\<^sup>\<A> (completeLab\<^sup>\<A> att) Lab undec\<close>  

(***********************************************************)
(* Stage labellings.                                       *)
(***********************************************************)

text \<open>Definition 31 from [BCG 2011].\<close>
definition stageLab :: \<open>'a Set \<Rightarrow> 'a Rel \<Rightarrow> 'a Labelling \<Rightarrow> bool\<close> ("stageLab\<^sup>_")
  where \<open>stageLab\<^sup>\<A> att Lab \<equiv> minimal\<^sup>\<A> (conflictfreeLab\<^sup>\<A> att) Lab undec\<close>  




(* Technical: Include labellings into Defs collection *)
declare legallyIn_def[Defs] legallyOut_def[Defs] legallyUndec_def[Defs]
        lessOrEquallyCommittedLab_def[Defs] compatibleLab_def[Defs]
declare conflictfreeLab_def[Defs] admissibleLab_def[Defs] completeLab_def[Defs]
        completeLab2_def[Defs] groundedLab_def[Defs] groundedLab2_def[Defs]
        preferredLab_def[Defs] idealLab_def[Defs]  stableLab_def[Defs]
        semistableLab_def[Defs] stageLab_def[Defs] 

end
