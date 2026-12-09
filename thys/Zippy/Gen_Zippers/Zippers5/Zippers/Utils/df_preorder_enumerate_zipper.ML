(*  Title:      Zippy/df_preorder_enumerate_zipper.ML
    Author:     Kevin Kappelmann
*)
functor \<^eval>\<open>sfx_T_nargs "DF_Preorder_Enumerate_Zipper"\<close>(
    structure Z : \<^eval>\<open>sfx_T_nargs "ZIPPER_MORPHS"\<close>
    structure Co : \<^eval>\<open>sfx_ParaT_nargs "COROUTINE_UTIL"\<close>
    where type (@{ParaT_args} 'a, 'b) C.morph = (@{ParaT_args} 'a, 'b) Z.morph
  ) : \<^eval>\<open>sfx_T_nargs "ENUMERATE_ZIPPER"\<close>
  =
struct
structure Z = Z; open Z
structure Co = Co
local
  structure SC = \<^eval>\<open>sfx_ParaT_nargs "Semi_Category"\<close>(Co.AE); open SC Co.AE
  structure A = \<^eval>\<open>sfx_ParaT_nargs "Arrow"\<close>(Co.AE)
in
fun enum_zipper mk_exn =
  let
    fun make n = arr (fn z => (z, next n)) |> Co.coroutine
    and next n = catch' (down n) (catch' (right n) (up_right n)) |> Co.coroutine
    and down n z = z |> (Down.morph >>> Co.resume (make (n + 1)))
    and right n z = z |> (Right.morph >>> Co.resume (make n))
    and up_right n z = z |> (if n <= 0
      then Co.AE.throw' (mk_exn ())
      else Up.morph >>> catch' (right (n - 1)) (up_right (n - 1)))
  in make 0 end
fun enum_zipper_down mk_exn =
  Co.cons (id ()) (Down.morph >>> Co.resume (enum_zipper mk_exn) |> Co.coroutine)

local
  structure AC = \<^eval>\<open>sfx_ParaT_nargs "Kleisli_Arrow_Choice"\<close>(Z.M)
  fun move_fold move fold z x = z |> (Co.AE.optional move >>> AC.opt (A.K x) (fn z => fold z x))
in
fun fold_zipper f z = fold_zipper_down f z >>> move_fold Right.morph (fold_zipper f) z
and fold_zipper_down f z = f z >>> move_fold Down.morph (fold_zipper f) z
end
end

end
