\<^marker>\<open>creator "Kevin Kappelmann"\<close>
subsection \<open>Setup Result Command\<close>
theory Setup_Result_Command
  imports Pure
  keywords "setup_result" :: thy_decl
begin

paragraph \<open>Summary\<close>
text \<open>Setup with result command\<close>
ML\<open>
  let
    fun setup_result (name, (source, pos)) =
      ML_Context.expression pos
        (ML_Lex.read "val" @ name @ ML_Lex.read "= Context.>>> (" @ source @ ML_Lex.read ")")
    val parse = Parse.embedded_ml
      -- ((\<^keyword>\<open>=\<close> || \<^keyword>\<open>\<equiv>\<close>)
      |-- Parse.position Parse.embedded_ml)
  in
    Outer_Syntax.command \<^command_keyword>\<open>setup_result\<close>
      "ML setup with result for global theory"
      (parse >> (setup_result #> Context.theory_map #> Toplevel.theory))
  end
\<close>

end
