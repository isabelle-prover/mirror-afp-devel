(*  Title:      Zippy/df_postorder_enumerate_zipper.ML
    Author:     Kevin Kappelmann
*)
functor \<^eval>\<open>sfx_T_nargs "DF_Postorder_Enumerate_Zipper"\<close>(
    structure Z : \<^eval>\<open>sfx_T_nargs "ZIPPER_MORPHS"\<close>
    structure Co : \<^eval>\<open>sfx_ParaT_nargs "COROUTINE_UTIL"\<close>
    where type (@{ParaT_args} 'a, 'b) C.morph = (@{ParaT_args} 'a, 'b) Z.morph
  ) : \<^eval>\<open>sfx_T_nargs "ENUMERATE_ZIPPER"\<close>
  =
struct
structure Z = Z; open Z
structure Co = Co
local
  open Co.AE
  structure SC = \<^eval>\<open>sfx_ParaT_nargs "Semi_Category"\<close>(Co.AE); open SC
  structure M = \<^eval>\<open>sfx_ParaT_nargs "Monad"\<close>(Z.M); open M
  structure A = \<^eval>\<open>sfx_ParaT_nargs "Arrow"\<close>(Co.AE)
in
fun snoc mk_exn c1 f = Co.append_co c1 (Co.cons f (Co.throw (mk_exn ())))
fun enum_zipper mk_exn = Co.append_co
  (enum_zipper_down mk_exn)
  ((fn z => z |> (Right.morph >>> Co.resume (enum_zipper mk_exn))) |> Co.coroutine)
and enum_zipper_down mk_exn =
  (fn z => z |> catch'
    (Down.morph >>> Co.resume (enum_zipper mk_exn) >>> A.second (arr (fn c => snoc mk_exn c Up.morph)))
    (arr (fn z => (z, Co.throw (mk_exn ())))))
  |> Co.coroutine

local
  structure AC = \<^eval>\<open>sfx_ParaT_nargs "Kleisli_Arrow_Choice"\<close>(Z.M)
  fun move_fold move fold z x = Co.AE.optional move z >>= AC.opt (A.K x) (fn z => fold z x)
in
fun fold_zipper f z = fold_zipper_down f z >>> move_fold Right.morph (fold_zipper f) z
and fold_zipper_down f z = move_fold Down.morph (fold_zipper f) z >>> f z
end
end

end
