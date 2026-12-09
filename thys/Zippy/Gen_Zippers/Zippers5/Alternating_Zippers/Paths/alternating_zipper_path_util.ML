(*  Title:      Zippy/alternating_zipper_path_util.ML
    Author:     Kevin Kappelmann
*)
signature \<^eval>\<open>pfx_sfx_nargs "ALTERNATING_ZIPPER_PATH_UTIL"\<close> =
sig
  include \<^eval>\<open>pfx_sfx_nargs "ALTERNATING_ZIPPER_PATH"\<close>
  structure Z : \<^eval>\<open>pfx_sfx_nargs "ALTERNATING_ZIPPER"\<close>

  (*updates of the zippers when moving down*)
  type @{AllT_args} updates = {\<^imap>\<open>\<open>{i}\<close> => \<open>
    update{i} : (@{ParaT_args} @{AllT_args} Z.Z{i}.zipper, @{AllT_args} Z.Z{i}.zipper option) Z.morph\<close>
    sep: ","\<close>}
  val no_updates : @{AllT_args} updates

  \<^imap>\<open>\<open>{i}\<close> => \<open>
  val move_path{i} : @{AllT_args} updates -> path{i} ->
    (@{ParaT_args} @{AllT_args} Z.Z1.zipper, @{AllT_args} Z.Z{i}.zipper option) Z.morph
  val move_path_from_root_rev{i} : @{AllT_args} updates -> Zipper_Position.pos list ->
    (@{ParaT_args} @{AllT_args} Z.Z1.zipper, @{AllT_args} Z.Z{i}.zipper option) Z.morph
  val move_path_from_root{i} : @{AllT_args} updates -> Zipper_Position.pos list ->
    (@{ParaT_args} @{AllT_args} Z.Z1.zipper, @{AllT_args} Z.Z{i}.zipper option) Z.morph\<close>\<close>

  (*move from a zipper at the first path to the second path*)
  \<^imap>\<open>\<open>{i}\<close> => \<open>\<^imap>\<open>\<open>{j}\<close> => \<open>
  val move_path{i}_{j} : @{AllT_args} updates -> path{i} -> path{j} ->
    (@{ParaT_args} @{AllT_args} Z.Z{i}.zipper, @{AllT_args} Z.Z{j}.zipper option) Z.morph
  val move_path_from_root_rev{i}_{j} : @{AllT_args} updates -> Zipper_Position.pos list ->
    Zipper_Position.pos list ->
    (@{ParaT_args} @{AllT_args} Z.Z{i}.zipper, @{AllT_args} Z.Z{j}.zipper option) Z.morph
  val move_path_from_root{i}_{j} : @{AllT_args} updates -> Zipper_Position.pos list ->
    Zipper_Position.pos list ->
    (@{ParaT_args} @{AllT_args} Z.Z{i}.zipper, @{AllT_args} Z.Z{j}.zipper option) Z.morph
  \<close>\<close>\<close>\<close>
end

functor \<^eval>\<open>pfx_sfx_nargs "Alternating_Zipper_Path_Util"\<close>(
    Z : \<^eval>\<open>pfx_sfx_nargs "ALTERNATING_ZIPPER"\<close>
  ) : \<^eval>\<open>pfx_sfx_nargs "ALTERNATING_ZIPPER_PATH_UTIL"\<close> =
struct

open \<^eval>\<open>pfx_sfx_nargs "Alternating_Zipper_Path"\<close>
structure Z = Z; open Z
structure PosU = \<^eval>\<open>sfx_ParaT_nargs "Zipper_Position_Util"\<close>(M)

type @{AllT_args} updates = {\<^imap>\<open>\<open>{i}\<close> => \<open>
  update{i} : (@{ParaT_args} @{AllT_args} Z.Z{i}.zipper, @{AllT_args} Z.Z{i}.zipper option) Z.morph\<close>
  sep: ","\<close>}
val no_updates =
  {\<^imap>\<open>\<open>{i}\<close> => \<open>update{i} = fn z => M.pure (SOME z)\<close> sep: ", "\<close>}

local
  structure A = \<^eval>\<open>sfx_ParaT_nargs "Kleisli_Arrow"\<close>(M)
  structure SC = \<^eval>\<open>sfx_ParaT_nargs "Semi_Category"\<close>(A); open SC
  structure AC = \<^eval>\<open>sfx_ParaT_nargs "Kleisli_Arrow_Choice"\<close>(M)
  \<^imap>\<open>\<open>{i}\<close> => \<open>
  fun move_pos{i} pos = PosU.move_pos Z{i}.ZM.Left.morph Z{i}.ZM.Right.morph Z{i}.ZM.Down.morph pos
  fun update{i} (updates : @{AllT_args} updates) = #update{i} updates\<close>\<close>
  \<^imap>\<open>\<open>{j}\<close> => \<open>
  fun \<^imap>\<open>\<open>{k}\<close> => \<open>
  enter{j}_{k} updates (pos :: ps) = move_pos{k} pos
        >>> update{k} updates
        >>> AC.opt (A.K NONE) (fn z => down{j}_{k} updates z ps)
    | enter{j}_{k} _ [] = error "Invalid path length."
  and down{j}_{k} \<^eval>\<open>if {k} = {j} then "_ z [] = M.pure (SOME z)"
        else "_ _ [] = error \"Invalid path length.\""\<close>
    | down{j}_{k} updates z ps = z |> (Down{k}.morph
        >>> enter{j}_\<^eval>\<open>succ_mod_nzippers {k}\<close> updates ps)
  \<close> sep: "and"\<close>
  fun \<^imap>\<open>\<open>{k}\<close> => \<open>
      up{j}_{k} updates z 0 root ps = \<^eval>\<open>if {k} = 1 then
          "if root then z |> (Z1.ZM.Unzip.morph >>> Z1.ZM.Zip.morph >>> enter{j}_1 updates ps) "
        ^ "else down{j}_1 updates z ps"
        else "if root then error \"Invalid path length.\" else down{j}_{k} updates z ps"\<close>
    | up{j}_{k} updates z n root ps = z |> (Up{k}.morph
        >>> (fn z => up{j}_\<^eval>\<open>pred_mod_nzippers {k}\<close> updates z (n - 1) root ps))
  \<close> sep: "and"\<close>\<close>\<close>
  \<^imap>\<open>\<open>{i}\<close> => \<open>\<^imap>\<open>\<open>{j}\<close> => \<open>
  fun move{i}_{j} updates ps qs z = case chop_common_prefix (op =) (ps, qs) of
      ([], _) => up{j}_{i} updates z (length ps - 1) true qs
    | (_, (ps', qs')) => up{j}_{i} updates z (length ps') false qs'\<close>\<close>\<close>\<close>
in

\<^imap>\<open>\<open>{i}\<close> => \<open>
fun move_path_from_root_rev{i} updates ps = enter{i}_1 updates (rev ps)
fun move_path{i} updates = path_to_root_rev{i} #> move_path_from_root_rev{i} updates
fun move_path_from_root{i} updates ps = enter{i}_1 updates (map rev ps)\<close>\<close>

\<^imap>\<open>\<open>{i}\<close> => \<open>\<^imap>\<open>\<open>{j}\<close> => \<open>
fun move_path_from_root_rev{i}_{j} updates ps qs = move{i}_{j} updates (rev ps) (rev qs)
fun move_path{i}_{j} updates p q =
  move_path_from_root_rev{i}_{j} updates (path_to_root_rev{i} p) (path_to_root_rev{j} q)
fun move_path_from_root{i}_{j} updates ps qs = move{i}_{j} updates (map rev ps) (map rev qs)
\<close>\<close>\<close>\<close>
end

end
