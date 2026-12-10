\<^marker>\<open>creator "Kevin Kappelmann"\<close>
section \<open>States\<close>
theory Zippy_States
  imports
    ML_State
    ML_Morphs
    ML_Structured_Lenses
begin

ML_file\<open>universal_table_entry_lens.ML\<close>
ML_file\<open>zippy_monad_state.ML\<close>

ML_file\<open>zippy_state_lens_mixin_base.ML\<close>
ML_file\<open>zippy_state_lens_mixin.ML\<close>

ML_file\<open>zippy_ctxt_state_lens_mixin_base.ML\<close>
ML_file\<open>zippy_ctxt_state_lens_mixin.ML\<close>

end
