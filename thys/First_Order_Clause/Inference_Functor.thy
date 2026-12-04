theory Inference_Functor
  imports Literal_Functor
begin

natural_functor_interpretations Calculus.inference

lemma set_inference_not_empty [iff]: "set_inference \<iota> \<noteq> {}"
  by (cases \<iota>) simp

end
