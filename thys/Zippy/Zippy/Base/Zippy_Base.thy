\<^marker>\<open>creator "Kevin Kappelmann"\<close>
section \<open>Zippy Base\<close>
theory Zippy_Base
  imports
    ML_Alternating_Zipper_Utils
    Zippy_Exceptions
    Zippy_Loggers
    Zippy_Shows
    Zippy_States
begin

ML_file\<open>zippy_monad_util.ML\<close>

ML_file\<open>zippy_base_base.ML\<close>
ML_file\<open>zippy_base.ML\<close>

ML\<open>
(*Grounding utilities needed to store zippy data/functions as context data (since only monomorphic
data can be stored in the generic context).*)
signature ZIPPY_GROUND_TYPES =
sig
  \<^imap>\<open>\<open>{i}\<close> => \<open>type p{i}\<close> stop: \<open>ML_Gen.ParaT_nargs ()\<close>\<close>
  \<^imap>\<open>\<open>{i}\<close> => \<open>type a{i}\<close>\<close>
end

structure Zippy_Unit_Ground_Types : ZIPPY_GROUND_TYPES =
struct
  \<^imap>\<open>\<open>{i}\<close> => \<open>type p{i} = unit\<close> stop: \<open>ML_Gen.ParaT_nargs ()\<close>\<close>
  \<^imap>\<open>\<open>{i}\<close> => \<open>type a{i} = unit\<close>\<close>
end

structure ML_Gen =
struct open ML_Gen
val ground_zipper_types = ML_Gen.setup_zipper_args'
  (NONE, SOME (fn i => \<^unchecked_name>\<open>GroundT.p\<close> ^ string_of_int (i + 1)))
  (NONE, SOME (fn i => \<^unchecked_name>\<open>GroundT.a\<close> ^ string_of_int (i + 1)))
val reset_zipper_types = ML_Gen.setup_zipper_args' (NONE, NONE) (NONE, NONE)
end
\<close>

end
