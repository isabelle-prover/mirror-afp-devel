(*
Title:         Pointers for Rely-Guarantee Reasoning
Author(s):     Robert Colvin, Scott Heiner, Peter Hoefner, Roger Su
Year:          2026
License:       BSD 2-Clause
Maintainer(s): Robert Colvin <r.colvin@uq.edu.au>
               Peter Hoefner <peter@hoefner-online.de>
               Roger Su <roger.c.su@proton.me>
*)

section \<open>Pointers for Rely-Guarantee Library\label{sec:pointers}\<close>

theory Pointers
imports Main "HOL-Hoare_Parallel.RG_Syntax"
begin

type_synonym addr = nat

datatype pointer = Null | Ptr addr

record 'a heap =
  heap :: \<open>pointer \<Rightarrow> 'a\<close>

text \<open>In what follows, the type @{typ \<open>('a, 'b) heap_scheme\<close>} denotes
the state space, where each state is a record with a @{text heap} that
stores values of type @{typ 'a}. All remaining fields of the state are
collectively represented by the type @{typ 'b}.\<close>

fun deref :: \<open>('a, 'b) heap_scheme \<Rightarrow> pointer \<Rightarrow> 'a\<close> where
  \<open>deref s = heap s\<close>

fun struct_pointer
  :: \<open>('a, 'b) heap_scheme \<Rightarrow> pointer \<Rightarrow> ('a \<Rightarrow> 'c) \<Rightarrow> 'c\<close> where
  \<open>struct_pointer s p f = f (deref s p)\<close>

(*==================================================================*)
subsection \<open>Syntax and Translations\<close>

syntax "_deref_abbrev" :: \<open>'c \<Rightarrow> ('a, 'b) heap_scheme \<Rightarrow> 'd\<close> (\<open>*_\<close> 62)
translations "*n" \<rightharpoonup> " (\<acute>(CONST heap) \<acute>\<guillemotleft>n\<guillemotright>)"

syntax "_heap_update" :: \<open>idt \<Rightarrow> 'c \<Rightarrow> idt \<Rightarrow> 'd \<Rightarrow> 'b \<Rightarrow> 'a com\<close>
  (\<open>(\<acute>_[_].\<acute>_ \<rightarrow> _ := _)\<close> 61)
translations "\<acute>p[i].\<acute>n \<rightarrow> f := a" \<rightharpoonup>
  "CONST Basic \<guillemotleft>\<acute>(CONST heap_update (\<lambda>_. \<acute>(CONST heap)(n (\<acute>p i) :=
     (_update_name f (\<lambda>_. a)) (\<acute>(CONST heap)(n (\<acute>p i))))))\<guillemotright>"

syntax "_heap_update2" :: \<open>idt \<Rightarrow> 'c \<Rightarrow> idt \<Rightarrow> 'd \<Rightarrow> 'b \<Rightarrow> ('a \<Rightarrow> 'a)\<close>
  (\<open>(\<acute>_[_].\<acute>_ \<rightarrow> _ \<leftarrow> _)\<close> 61)
translations "\<acute>p[i].\<acute>n \<rightarrow> f \<leftarrow> a" \<rightharpoonup>
  "\<guillemotleft>\<acute>(CONST heap_update (\<lambda>_. \<acute>(CONST heap)(n (\<acute>p i) :=
     (_update_name f (\<lambda>_. a)) (\<acute>(CONST heap)(n (\<acute>p i))))))\<guillemotright>"

syntax "_heap_update" :: \<open>idt \<Rightarrow> 'c \<Rightarrow> idt \<Rightarrow> 'b \<Rightarrow> 'a com\<close>
  (\<open>(\<acute>_@_\<rightarrow> \<acute>_ := _)\<close> 61)
translations "\<acute>p@i\<rightarrow> \<acute>f := a" \<rightharpoonup>
  "CONST Basic \<guillemotleft>\<acute>(CONST heap_update (\<lambda>_. \<acute>(CONST heap)( (\<acute>p i) :=
     (_update_name f (\<lambda>_. a)) (\<acute>(CONST heap)( (\<acute>p i))))))\<guillemotright>"

end
