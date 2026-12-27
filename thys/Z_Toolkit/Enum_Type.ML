(* Create enumeration types *)

signature ENUM_TYPE =
sig
  val enum_type : bstring -> bstring list -> theory -> theory
end

structure Enum_Type : ENUM_TYPE =
struct

(* code copied from HOL/SPARK/TOOLS *)
fun define_overloaded_generic (binding,eq) lthy =
  let
    val ((c, _), rhs) = eq |> Syntax.check_term lthy |>
      Logic.dest_equals |>> dest_Free;
    val ((_, (_, thm)), lthy') = Local_Theory.define
      ((Binding.name c, NoSyn), (binding, rhs)) lthy
    val ctxt_thy = Proof_Context.init_global (Proof_Context.theory_of lthy');
    val thm' = singleton (Proof_Context.export lthy' ctxt_thy) thm
  in (thm', lthy')
end;
fun define_overloaded (name,eq) = define_overloaded_generic ((Binding.name name, @{attributes [code]}),eq);

fun mk_show_eq n ctxt =
  let 
      val show = Syntax.const @{const_name show}
      val ctr =   Proof_Context.read_const {proper = true, strict = false} ctxt n;
 in
    Syntax.check_term ctxt (
      HOLogic.mk_Trueprop (HOLogic.eq_const dummyT $ (show $ ctr)
                                   $ (HOLogic.mk_literal (Long_Name.base_name n)))
    )
  end; 

fun mk_show_fun tname ctrs lthy =
  let val typ = Syntax.read_typ lthy tname in
  Function_Fun.add_fun {verbose = false}
    [(Binding.name ("show_" ^ tname), SOME (typ --> @{typ "String.literal"}), NoSyn)]
    (map (fn n => ((Binding.empty_atts, mk_show_eq n lthy), [], [])) ctrs)
    (Function_Fun.fun_config) lthy
  end

fun mk_show_inst tname ctrs thy =
  let val lthy0 = Class.instantiation_cmd ([tname], [], "show") thy;
      val lthy1 = mk_show_fun tname ctrs lthy0;
  in Class.prove_instantiation_exit (fn _ => Class.intro_classes_tac lthy1 []) lthy1
  end


(* val enum_type = fn: bstring -> bstring list -> theory -> theory *)

fun enum_type tname cs thy =
  let 
    val thy0 = Named_Target.theory_map (BNF_FP_Def_Sugar.co_datatype_cmd BNF_FP_Rec_Sugar_Util.Least_FP BNF_LFP.construct_lfp ((K Plugin_Name.default_filter, true), 
        [((((([],Binding.name tname), Mixfix.NoSyn), map (fn n => (((Binding.empty, Binding.name n), []), Mixfix.NoSyn)) cs), (Binding.empty, Binding.empty, Binding.empty)),[])])) thy;
    val lthy2 = Class.instantiation_cmd ([tname], [], "enum") thy0;
    val ty = Syntax.read_typ lthy2 tname;
    val cs' = map (Syntax.read_term lthy2) cs;
    fun mk_def ty x v = \<^Const>\<open>Pure.eq ty for \<open>Const (x, ty)\<close> v\<close>;
    val (thm1, lthy3) = define_overloaded ("enum_" ^ tname, mk_def (HOLogic.listT ty) (@{const_name "enum_class.enum"}) (HOLogic.mk_list dummyT cs')) lthy2
    val (thm2, lthy4) = define_overloaded ("enum_all_" ^ tname, mk_def dummyT (@{const_name "enum_class.enum_all"}) (Abs ("P", dummyT, foldl1 HOLogic.mk_conj (map (fn c => Bound 0 $ c) cs')))) lthy3
    val (thm3, lthy5) = define_overloaded ("enum_ex_" ^ tname, mk_def dummyT (@{const_name "enum_class.enum_ex"}) (Abs ("P", dummyT, foldl1 HOLogic.mk_disj (map (fn c => Bound 0 $ c) cs')))) lthy4
    fun mk_def ty x v = \<^Const>\<open>Pure.eq ty for \<open>Free (x, ty)\<close> v\<close>;
    (* FIXME: The following proof relies on the splitting variable being called "x"; if it breaks this is probably why *)
    val thy1 = Class.prove_instantiation_exit
          (fn _ => EVERY [Class.intro_classes_tac lthy5 [], auto_tac (fold Simplifier.add_simp ([thm1, thm2, thm3]) lthy5), ALLGOALS (fn i => Induct_Tacs.case_tac lthy5 "x" [] NONE i THEN auto_tac lthy5)]) lthy5;
    val lthy6 = Class.instantiation_cmd ([tname], [], "default") thy1;
    val (_, lthy7) = Specification.definition {verbose = false} (SOME (Binding.name ("default_" ^ tname), NONE, NoSyn)) [] [] ((Binding.empty, []), mk_def dummyT ("default_" ^ tname) (nth cs' 0)) lthy6
    val thy2 = Class.prove_instantiation_exit (fn _ => Class.intro_classes_tac lthy7 []) lthy7
    val thy3 = mk_show_inst tname cs thy2
    val lthy8 = Named_Target.theory_init thy3
    val lthy9 = snd (Local_Theory.define 
           ((Binding.name tname, NoSyn)
         , ((Binding.name (tname ^ "_def")
           , @{attributes [code]})
           , Syntax.check_term lthy6 (\<^Const>\<open>top \<^Type>\<open>set ty\<close>\<close>))) lthy8)
(*    val lthy10 = Class.instantiation_cmd ([tname], [], "show") thy2; *)
  in
    Local_Theory.exit_global lthy9
  end
end