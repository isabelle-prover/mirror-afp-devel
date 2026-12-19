theory Locale_Ext_Example
  imports
    Main
    Monoid_Action.Locale_Ext
begin


section \<open>Generic layer\<close>

locale base =
  fixes op :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" and e :: 'a
  assumes left_unit: "op e x = x"

text \<open>Extensions of the base: one adds only an assumption, one adds a new parameter.\<close>

locale base_comm = base +
  assumes comm: "op x y = op y x"

locale base_order = base +
  fixes less :: "'a \<Rightarrow> 'a \<Rightarrow> bool"

text \<open>Two copies of the base; the second one under the qualifier \<open>ground\<close>, with renamed
  parameters.\<close>

locale two_bases =
  base +
  ground: base where op = gop and e = ge
  for gop ge


section \<open>Instance layer: constants are plugged in once\<close>

locale nat_plus = base where op = "(+) :: nat \<Rightarrow> nat \<Rightarrow> nat" and e = 0

locale nat_two =
  base where op = "(+) :: nat \<Rightarrow> nat \<Rightarrow> nat" and e = 0 +
  ground: base where op = "(*) :: nat \<Rightarrow> nat \<Rightarrow> nat" and e = 1


subsection \<open>\<open>locale_ext\<close>\<close>

text \<open>Plain Isabelle would need \<open>where op = "(+)" and e = 0\<close> again. The anchor \<open>base\<close> says:
  take the parameters of \<open>base\<close> as \<open>nat_plus\<close> instantiates them.\<close>

locale_ext nat_plus_comm =
  nat_two +
  base_comm via base
  (* report: base_comm: 2 inherited, 0 by name, 0 given *)

text \<open>Without \<open>via\<close>, \<open>locale_ext\<close> is \<open>locale\<close>: here \<open>base_comm\<close> keeps its own
  parameters \<open>op\<close> and \<open>e\<close>.\<close>

locale_ext nat_plus_comm_plain =
  nat_plus +
  base_comm

text \<open>A parameter no anchor covers becomes a new parameter, as in \<open>locale\<close>.\<close>

locale_ext nat_plus_order =
  nat_plus +
  base_order via base
  (* report: \<dots>; new: less *)

text \<open>An explicit \<open>where\<close> always wins over the anchors.\<close>

locale_ext nat_plus_lt =
  nat_plus +
  base_order where less = "(<)"
  via base

text \<open>A qualified anchor: \<open>nat_two\<close> has \<open>base\<close> twice, the second copy under \<open>ground\<close>, and
  \<open>ground: base\<close> names that copy. \<open>base_comm\<close> has only one \<open>base\<close>, which receives \<open>op := (*)\<close>
  and \<open>e := 1\<close>.\<close>

locale_ext nat_times_comm =
  nat_two +
  base_comm via ground: base

text \<open>The same with the receiving instance named, as needed when the inheriting locale has
  several instances of the anchor's locale.\<close>

locale_ext nat_times_comm' =
  nat_two +
  base_comm via ground: base \<mapsto> base


locale base_comm2 = 
  base +
  ground: base where op = gop and e = ge +
  ground: base_comm where op = gop and e = ge for gop ge +
  assumes comm: "op x y = op y x"

(* 
TODO: Try this:
locale_ext nat_times_comm2 =
  nat_two +
  base_comm2 via nat_two \<mapsto> base_comm2.ground and nat_two.ground \<mapsto> base_comm2 *)
  


subsection \<open>\<open>sublocale_ext\<close>\<close>

text \<open>The anchors come from the locale we are in.\<close>

context nat_plus
begin

sublocale_ext base_comm
  via base
  by unfold_locales (fact add.commute)

end


subsection \<open>Anchors for every type\<close>

text \<open>No parameter of \<open>projection\<close> fixes the type of its instance of \<open>base\<close>, so the instance
  holds for every type; its type variable keeps the name \<open>'v\<close> it is declared with.\<close>

definition second :: "'a \<Rightarrow> 'a \<Rightarrow> 'a" where
  "second x y = y"

locale projection =
  fixes point :: nat
begin

sublocale second: base "second :: 'v \<Rightarrow> 'v \<Rightarrow> 'v" undefined
  by unfold_locales (simp add: second_def)

end

text \<open>A locale that fixes a type variable \<open>'v\<close>, also of a smaller sort, takes the instance at that
  type: here both copies of the base are over \<open>'v :: order\<close>.\<close>

locale projection_order =
  projection +
  ground: base where op = gop and e = ge
  for gop :: "'v :: order \<Rightarrow> 'v \<Rightarrow> 'v" and ge
begin

sublocale_ext two_bases
  via second: base \<mapsto> base, ground: base
  by unfold_locales

end


subsection \<open>Anchors up to \<open>\<eta>\<close>\<close>

text \<open>The locale package takes instances that differ by \<open>\<eta>\<close> as one, so two anchors may give a
  parameter such terms: here \<open>op\<close> is \<open>gop\<close> from one anchor and its expansion from the other.\<close>

locale base_comm_order = base_comm + base_order

locale base_expanded =
  base_comm where op = gop +
  base_order where op = "\<lambda>x y. gop x y"
  for gop :: "'a \<Rightarrow> 'a \<Rightarrow> 'a"
begin

sublocale_ext base_comm_order
  via base_comm, base_order
  by unfold_locales

end


subsection \<open>\<open>via registered\<close>\<close>

text \<open>After an interpretation, anchors can come from the registrations. The qualifier
  \<open>plus\<close> selects the registration \<open>plus: base\<close>.\<close>

interpretation plus: nat_plus
  by unfold_locales simp

(* TODO: Make the path not relative  *)
interpretation_ext plus: base_order where less = "(\<le>)"
  via base
  by unfold_locales

text \<open>With \<open>via registered\<close>, a locale or sublocale reads the anchors of each import from the
  registrations under that import's qualifier.\<close>

locale_ext plus_order =
  plus: base_order via registered base (* TODO: exhaustively *)

text \<open>Outside a locale, \<open>via registered\<close> is also accepted as an explicit synonym.\<close>

interpretation_ext plus: base_comm
  via registered base
  by unfold_locales (fact add.commute)


subsection \<open>\<open>interpretation_ext\<close> inside a \<open>locale\<close> and unnamed \<open>context\<close>\<close>

text \<open>Inside a locale, \<open>interpretation_ext\<close> takes anchors from the enclosing locale by default
  (matching \<open>sublocale_ext\<close>), inherits the locale's parameters by name, and preserves fixed
  type variables.\<close>

locale nat_plus_with_order = nat_plus +
  fixes less :: "nat \<Rightarrow> nat \<Rightarrow> bool"
begin

interpretation_ext ord: base_order
  via base
  by unfold_locales

text \<open>With \<open>via registered\<close> inside a locale, anchors come from registrations under the target's
  qualifier (for example, an earlier local interpretation).\<close>

interpretation reg: base where op = "(*) :: nat \<Rightarrow> nat \<Rightarrow> nat" and e = 1
  by unfold_locales simp

interpretation_ext reg: base_order where less = "(<)"
  via registered base
  by unfold_locales

lemma "1 * x = x" for x :: nat
  using reg.left_unit .

end

locale poly_with_order = base +
  fixes less :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
begin

interpretation_ext ord: base_order
  via base
  by unfold_locales

end

text \<open>Inside an unnamed \<open>context\<close>, \<open>interpretation_ext\<close> inherits \<open>fixes\<close> variables by name while
  taking anchors from registrations.\<close>

context
  fixes less :: "nat \<Rightarrow> nat \<Rightarrow> bool"
begin

interpretation_ext plus: base_order
  via base
  by unfold_locales

end


subsection \<open>Positional arguments, \<open>rewrites\<close>, and \<open>defines\<close> with \<open>via\<close>\<close>

locale base_double = base +
  fixes extra :: 'a
begin

definition double where
  "double x = op x x"

end

text \<open>Positional arguments (with \<open>_\<close> for anchored positions) work in all three commands.\<close>

locale_ext nat_plus_double =
  nat_plus +
  base_double _ _ 0 via base

interpretation_ext plus: base_double _ _ 0
  via base
  by unfold_locales

text \<open>\<open>rewrites\<close> clauses work with \<open>via\<close> in both \<open>interpretation_ext\<close> and \<open>sublocale_ext\<close>,
  including attributes and references to constants defined in the target locale.\<close>

interpretation times_rw: base where op = "(*) :: nat \<Rightarrow> nat \<Rightarrow> nat" and e = 1
  by unfold_locales simp

interpretation_ext times_rw: base_double where extra = 1
  rewrites times_rw_double[simp]: "times_rw.double x = x\<^sup>2"
  via base
  by
    unfold_locales
    (simp add: base_double.double_def[OF base_double.intro[OF times_rw.base_axioms]]
      power2_eq_square)

lemma "times_rw.double x = x\<^sup>2" ..

context nat_plus
begin

sublocale_ext pos_dbl: base_double _ _ 0
  via base
  by unfold_locales

sublocale_ext dbl: base_double where extra = 1
  via base
  defines my_double = "dbl.double" and my_quad = "\<lambda>x. my_double (my_double x)"
  by unfold_locales

lemma "my_double x = x + x" and "my_quad x = (x + x) + (x + x)"
  by (simp_all add: my_quad_def dbl.double_def)

sublocale_ext dbl_rw: base_double where extra = 2
  rewrites dbl_rw_double[simp]: "dbl_rw.double x = 2 * x"
  via base
  by
    unfold_locales
    (simp add: base_double.double_def[OF base_double.intro[OF base_axioms]] mult_2)

lemma "dbl_rw.double x = 2 * x" ..

end

sublocale_ext nat_plus \<subseteq> gdbl: base_double _ _ 3
  via base
  defines nat_double = "gdbl.double"
  by unfold_locales

end
