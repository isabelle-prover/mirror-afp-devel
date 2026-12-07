theory Locale_Witness
  imports Main
begin

attribute_setup locale_witness = \<open>Scan.succeed Locale.witness_add\<close>
  "add a theorem to the witness rules of intro_locales/unfold_locales"

end
