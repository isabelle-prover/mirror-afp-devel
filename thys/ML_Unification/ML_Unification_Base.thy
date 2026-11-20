\<^marker>\<open>creator "Kevin Kappelmann"\<close>
section \<open>ML Unification Basics\<close>
theory ML_Unification_Base
  imports
    ML_Conversion_Utils
    ML_General_Utils
    ML_Logger
    ML_Binders
    ML_Normalisations
    ML_Theorem_Utils
    SpecCheck.SpecCheck_Show
begin

paragraph \<open>Summary\<close>
text \<open>Basic definitions and utilities for unification algorithms.\<close>

ML_file\<open>unification_base.ML\<close>
ML_file\<open>unification_util.ML\<close>

end
