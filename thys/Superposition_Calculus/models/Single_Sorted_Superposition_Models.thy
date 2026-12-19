theory Single_Sorted_Superposition_Models
  imports
    Superposition_Calculus.Single_Sorted_Superposition
    Superposition_Models
begin


section \<open>Models of superposition on single-sorted terms\<close>

text \<open>Every single-sorted expression is viewable, so superposition on single-sorted terms has the
  models of \<^locale>\<open>superposition_calculus_models\<close>.\<close>

context single_sorted_superposition_calculus
begin

sublocale_ext superposition_calculus_models
  via superposition_calculus
  by unfold_locales simp

end

end
