theory Ground_Term_Ground_Ordered_Resolution
  imports
    Typed_Ordered_Resolution.Ground_Ordered_Resolution_Soundness
    Typed_Ordered_Resolution.Ground_Ordered_Resolution_Completeness
    Regular_Tree_Relations.Ground_Terms
begin


section \<open>Ground ordered resolution on ground first-order terms\<close>

locale gterm_ground_ordered_resolution_calculus =
  ground_ordered_resolution_calculus where less\<^sub>t = less\<^sub>t
  for less\<^sub>t :: "'f gterm \<Rightarrow> 'f gterm \<Rightarrow> bool"

end
