signature ZFUN_COMMAND =
sig
  datatype zfun = Zfun of string * (string * typ) list * typ * term * term
  datatype zfun_decl = ZfunDecl of string * (string * string) list * string * string list * string list
  val compile_zfun_decl: Proof.context -> zfun_decl -> zfun
  val compile_zfun: zfun_decl -> theory -> theory
  val parameterParser: Token.T list -> (string * string) list * Token.T list
  val nameParser: Token.T list -> (string * string) * Token.T list
  val zfun_parser: Token.T list -> zfun_decl * Token.T list
end

structure Zfun_Command: ZFUN_COMMAND =
struct

fun quint1 ((((a, b), c), d), e) = (a, b, c, d, e);

datatype zfun = Zfun of string * (string * typ) list * typ * term * term;

datatype zfun_decl = ZfunDecl of string * (string * string) list * string * string list * string list

fun add_free_types ps x =
  Term_Subst.instantiate_frees (TFrees.empty,
    Frees.build (ps |> fold (fn (n, t) => Frees.add ((n, dummyT), Free (n, t))))) x;

fun zfun_body (Zfun (n, ps, t, P, Q)) =
  let
      val res = "result"
      val Pt = Type.constraint HOLogic.boolT (add_free_types ps P)
      val Qt = Type.constraint HOLogic.boolT (add_free_types ((res, t) :: ps) Q)
      val p = HOLogic.mk_tuple (map (fn (i, t) => Free (i, t)) ps)
  in Logic.mk_equals (Syntax.free n, 
                Syntax.const @{const_name pfun_spec}
                  $ HOLogic.tupled_lambda p Pt
                  $ HOLogic.tupled_lambda p (HOLogic.tupled_lambda (Free (res, t)) Qt)) 
   end;

fun compile_zfun_decl ctxt (ZfunDecl (n, ps, t, P, Q)) =
  Zfun (n, map (fn (p, t) => (p, Syntax.read_typ ctxt t)) ps, Syntax.read_typ ctxt t, Library.foldr HOLogic.mk_conj (map (Syntax.parse_term ctxt) P, @{term True}), Library.foldr HOLogic.mk_conj (map (Syntax.parse_term ctxt) Q, @{term True}));

fun compile_zfun x thy = 
  let
      val lthy = (Named_Target.theory_init thy)
      val f = Syntax.check_term lthy (zfun_body (compile_zfun_decl lthy x))
  in Local_Theory.exit_global (snd (Specification.definition {verbose = false} NONE [] [] ((Binding.empty, []), f) lthy))
  end;

val nameParser = Parse.name -- (Parse.$$$ "::" |-- Parse.typ);

val parameterParser = 
  @{keyword "("} |-- Scan.repeat (nameParser --| @{keyword ","}) -- nameParser --| @{keyword ")"}
  >> (fn (xs, x) => xs @ [x])

val zfun_parser =
  (Parse.name -- parameterParser -- (Parse.$$$ "::" |-- Parse.typ) --
  Scan.repeat (@{keyword "precondition"} |-- Parse.term) --
  Scan.repeat (@{keyword "postcondition"} |-- Parse.term)) >> quint1 >> ZfunDecl

end
