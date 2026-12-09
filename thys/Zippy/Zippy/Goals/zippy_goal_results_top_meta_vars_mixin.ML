(*  Title:      Zippy/zippy_goal_results_top_meta_vars_mixin.ML
    Author:     Kevin Kappelmann
*)
signature ZIPPY_GOAL_RESULTS_TOP_META_VARS_MIXIN =
sig
  include ZIPPY_GOAL_RESULTS_TOP_META_VARS_MIXIN_BASE

  val may_take_more_results : @{AllT_args} Results.L.container -> bool
end

functor Zippy_Goal_Results_Top_Meta_Vars_Mixin(
    Goal_Results_Top_Meta_Vars : ZIPPY_GOAL_RESULTS_TOP_META_VARS_MIXIN_BASE
  ) : ZIPPY_GOAL_RESULTS_TOP_META_VARS_MIXIN =
struct

open Goal_Results_Top_Meta_Vars

structure Results = Zippy_Goal_Results_Mixin(Goal_Results_Top_Meta_Vars.Results)
structure Top_Meta_Vars = Zippy_Top_Meta_Vars_Mixin(Goal_Results_Top_Meta_Vars.Top_Meta_Vars)

fun may_take_more_results z = not (Results.has_results z) orelse not (Top_Meta_Vars.is_empty z)

end
