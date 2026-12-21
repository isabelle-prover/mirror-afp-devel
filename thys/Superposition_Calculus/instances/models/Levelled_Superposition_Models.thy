theory Levelled_Superposition_Models
  imports
    Superposition_Calculus_Instances.Levelled_Superposition
    Superposition_Calculus_Models.Superposition_Models
begin


section \<open>Models of superposition on levelled terms\<close>

text \<open>The variables of a levelled term have at least its level, so a term with a variable of
  level @{text 0} has level @{text 0} (\<^locale>\<open>lterm_maximal_base\<close>). Then the calculus on
  levelled terms has the models of \<^locale>\<open>superposition_calculus_models\<close>.\<close>

context lterm_superposition_calculus
begin

sublocale_ext superposition_calculus_models
  via superposition_calculus
  by unfold_locales

end

text \<open>The structure of the classes of a congruence on the ground terms, as in
  \<open>Monomorphic_Superposition_Models\<close>.\<close>

locale_ext lterm_superposition_calculus_congruence =
  lterm_superposition_calculus +
  superposition_calculus_congruence
  via superposition_calculus_models

end
