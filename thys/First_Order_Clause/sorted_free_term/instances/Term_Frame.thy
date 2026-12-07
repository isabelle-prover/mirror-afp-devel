theory Term_Frame
  imports
    Monoid_Action.Monoid_Action_Morphism
    Monoid_Action.View
    First_Order_Terms.Subterm_and_Context
    Sorted_Free_Term.Node_Functor
    Sorted_Free_Term_Instances_Notation
begin

setup natural_functor_session

text \<open>A frame is a function application with one argument cut out: the symbol and the arguments
  before and after the hole. Plugging a term into the hole gives a node again.\<close>

datatype (dead 'f, 't) term_frame = Frame 'f "'t list" "'t list"

abbreviation (input) term_frame_map ::
  "('f, 't) term_frame \<Rightarrow> ('t \<Rightarrow> 't) \<Rightarrow> ('f, 't) term_frame" where
  "term_frame_map frame f \<equiv> map_term_frame f frame"

text \<open>The contexts of \<^theory>\<open>First_Order_Terms.Subterm_and_Context\<close> are the lists of frames: @{term "More
  f ss C ts"} is the frame @{term "Frame f ss ts"} followed by the frames of \<open>C\<close>.\<close>

primrec frames_of_actxt :: "('f, 'a) actxt \<Rightarrow> ('f, 'a) term_frame list" where
  "frames_of_actxt Hole = []"
| "frames_of_actxt (More f ss c ts) = Frame f ss ts # frames_of_actxt c"

fun actxt_of_frames :: "('f, 'a) term_frame list \<Rightarrow> ('f, 'a) actxt" where
  "actxt_of_frames [] = Hole"
| "actxt_of_frames (Frame f ss ts # c) = More f ss (actxt_of_frames c) ts"

text \<open>The two representations of contexts are views of each other, and the frames of a composed
  context are those of its parts: the conversion is a morphism of the context monoids.\<close>

interpretation actxt_frames: view where
  to = "frames_of_actxt :: ('f, 'a) actxt \<Rightarrow> _" and "from" = actxt_of_frames and
  is_viewable = "\<lambda>_. True"
proof unfold_locales
  fix fs :: "('f, 'a) term_frame list"

  show "frames_of_actxt (actxt_of_frames fs) = fs"
    by (induction fs rule: actxt_of_frames.induct) simp_all
next
  fix c :: "('f, 'a) actxt"

  show "actxt_of_frames (frames_of_actxt c) = c"
    by (induction c) simp_all
qed simp

interpretation actxt_frames: monoid_morphism where
  comp = "(\<circ>\<^sub>c)" and neutral = "\<box>" and comp' = "(@)" and neutral' = "[]" and
  monoid_map = "frames_of_actxt :: ('f, 'a) actxt \<Rightarrow> _"
proof unfold_locales
  fix c c' :: "('f, 'a) actxt"

  show "frames_of_actxt (c \<circ>\<^sub>c c') = frames_of_actxt c @ frames_of_actxt c'"
    by (induction c) simp_all
qed simp

declare actxt_frames.monoid_map_comp [simp]

lemma frames_of_actxt_map_args [simp]:
  "frames_of_actxt (map_args_actxt f c) = map (map_term_frame f) (frames_of_actxt c)"
  by (induction c) simp_all

lemma args_frames_of_actxt: "set2_actxt c = \<Union> (set_term_frame ` set (frames_of_actxt c))"
  by (induction c) auto

end
