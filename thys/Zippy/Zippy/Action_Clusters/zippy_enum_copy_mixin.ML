(*  Title:      Zippy/zippy_enum_copy_mixin.ML
    Author:     Kevin Kappelmann
*)
signature ZIPPY_ENUM_COPY_MIXIN =
sig
  include ZIPPY_LOGGER_MIXIN_BASE
  include ZIPPY_COPY_MIXIN_BASE

  val copy_parents : copy_update_data -> (@{ParaT_args} @{AllT_args} zipper_to) emorph
end

functor Zippy_Enum_Copy_Mixin(
    structure Z : ZIPPY_ENUM_MIXIN
    structure Copy : ZIPPY_COPY_MIXIN
    sharing type Copy.zipper_from = Z.Z3.zipper
    sharing type Copy.zipper_to = Z.Z1.zipper
    sharing type Copy.M.t = Z.M.t
    structure Ctxt : ZIPPY_CTXT_STATE_LENS_MIXIN
    sharing type Ctxt.M.t = Copy.M.t
    structure Log : ZIPPY_LOGGER_MIXIN_BASE
    structure Show_To : ZIPPY_SHOW_MIXIN_BASE
    sharing type Show_To.t = Copy.zipper_to
  ) : ZIPPY_ENUM_COPY_MIXIN =
struct

open Z Copy Log
structure MU = Zippy_Monad_Util(M); open MU

local open SC Mo
in
fun copy_parents cud z1 = Ctxt.get () >>= (fn ctxt =>
  (@{log Logger.TRACE} ctxt (fn _ => [
      Pretty.block [Pretty.str "Copying parents of ", Show_To.pretty ctxt z1]
    ] |> Pretty.breaks |> Pretty.block |> Pretty.string_of);
  (Up1.morph >>> Up5.morph >>> Up4.morph >>> Z3.ZM.Unzip.morph >>> Z3.ZM.Zip.morph) z1
  >>= (fn z3 => DF_Post3.fold_zipper (Copy.get_run_copy cud) z3 z1)))
end

end

