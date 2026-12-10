(*  Title:      Zippy/universal_table_entry_lens.ML
    Author:     Kevin Kappelmann
*)
functor Universal_Table_Entry_Lens(type T; val init : T) :
  \<^eval>\<open>sfx_T_nargs "SSTRUCTURED_LENS"\<close>
  where type @{AllT_args} container = Universal.universal Inttab.table
  where type @{AllT_args} data = T
  =
\<^eval>\<open>sfx_T_nargs "SStructured_Lens"\<close>(
  structure L = \<^eval>\<open>sfx_ParaT_nargs "SLens_Kleisli_Identity"\<close>
  type @{AllT_args} container = Universal.universal Inttab.table
  type @{AllT_args} data = T
  val key = serial ()
  val tag = Universal.tag ()
  fun getter table = Inttab.lookup table key |> Option.map (Universal.tagProject tag)
    |> the_default init
  fun modifier (f, table) = Inttab.map_default (key, Universal.tagInject tag init)
    (Universal.tagProject tag #> f #> Universal.tagInject tag) table
  fun lens _ = L.mk_lens getter modifier)
