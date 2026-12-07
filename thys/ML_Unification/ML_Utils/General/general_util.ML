(*  Title:      ML_Utils/general_util.ML
    Author:     Kevin Kappelmann

General ML utilities.
*)
signature GENERAL_UTIL =
sig
  val flip : ('a -> 'b -> 'c) -> 'b -> 'a -> 'c
  val fun_update : ('a -> bool) -> 'b -> ('a -> 'b) -> 'a -> 'b

  (*returns false on exceptions other than interrupts*)
  val try_bool : ('a -> bool) -> 'a -> bool

  (*options*)
  val fold_opt : ('a -> 'b -> 'b) -> 'a option -> 'b -> 'b

  (*lists*)
  val find_first_index : ('a -> bool) -> 'a list -> (int * 'a) option
  val find_indices : ('a -> bool) -> 'a list -> int list

  val fold_rev_index: (int * 'a -> 'b -> 'b) -> 'a list -> 'b -> 'b

  (*integers*)
  val succ : int -> int
  val pred : int -> int

  (*strings*)
  val replace : string -> string -> string -> string

  (* sequences *)
  (*raises exception if sequence is empty and returns the sequence otherwise*)
  val seq_try : exn -> 'a Seq.seq -> 'a Seq.seq
  val seq_is_empty : 'a Seq.seq -> (bool * 'a Seq.seq)
  (*computes every element at most once*)
  val seq_memo : 'a Seq.seq -> 'a Seq.seq
  val seq_zip : 'a Seq.seq -> 'b Seq.seq -> ('a * 'b) Seq.seq
  val seq_merge : 'a ord -> ('a Seq.seq * 'a Seq.seq) -> 'a Seq.seq
  (*uses passed callback if the nth pull takes longer than the nth timeout;
  timeouts smaller than 0 are ignored; timeouts smaller than 1ms always fail*)
  val seq_with_timeout : bool -> (int -> Time.time -> ('a * 'a Seq.seq) option) ->
    (int -> Time.time) -> 'a Seq.seq -> 'a Seq.seq
  val seq_with_timeout' : bool -> (int -> Time.time -> ('a * 'a Seq.seq) option) ->
    Time.time -> 'a Seq.seq -> 'a Seq.seq
end

structure General_Util : GENERAL_UTIL =
struct

fun flip f x y = f y x
fun fun_update p y f x = if p x then y else f x

fun try_bool f = try f #> (Option.getOpt o rpair false)

(*options*)
fun fold_opt f = the_default I o Option.map f

(*lists*)
fun find_first_index p = get_index (Option.filter p)

fun find_indices p xs =
  let
    fun find_indices _ [] is = rev is
      | find_indices i (x :: xs) is = find_indices (i + 1) xs (if p x then i :: is else is)
  in find_indices 0 xs [] end

fun fold_rev_index f =
  let fun fold_aux _ [] y = y
        | fold_aux i (x :: xs) y = f (i, x) (fold_aux (i + 1) xs y)
  in fold_aux 0 end

(*integers*)
fun succ x = x + 1
fun pred x = x - 1

(*strings*)
fun replace needle new s =
  if needle = "" then error "General_Util.replace: empty search string"
  else
    let
      val n = size needle
      val new = Substring.full new
      fun replace ss parts =
        let val (prefix, rest) = Substring.position needle ss
        in
          if Substring.isEmpty rest then
            if null parts then s else Substring.concat (rev (prefix :: parts))
          else replace (Substring.triml n rest) (new :: prefix :: parts)
        end
    in replace (Substring.full s) [] end

(* sequences *)
fun seq_is_empty sq = case Seq.pull sq of
    NONE => (true, Seq.empty)
  | SOME v => (false, Seq.make (fn () => SOME v))

fun seq_memo sq =
  let val res = Lazy.lazy (fn () => Seq.pull sq |> Option.map (apsnd seq_memo))
  in Seq.make (fn () => Lazy.force res) end

fun seq_zip xq yq = Seq.make (fn () => case Seq.pull xq of
    NONE => NONE
  | SOME (x, xq) => Seq.pull yq |> Option.map (fn (y, yq) => ((x, y), seq_zip xq yq)))

fun seq_try exn sq = case seq_is_empty sq of
    (true, _) => raise exn
  | (false, sq) => sq

fun seq_merge ord (xq, yq) =
  Seq.make (fn () => (case Seq.pull xq of
      NONE => Seq.pull yq
    | SOME (x, xq') => case Seq.pull yq of
        NONE => SOME (x, xq')
      | SOME (y, yq') => case ord (x, y) of
          GREATER => SOME (y, seq_merge ord (Seq.cons x xq', yq'))
        | _ => SOME (x, seq_merge ord (xq', Seq.cons y yq')))
  )

fun seq_with_timeout physical f_timeout timeout =
  let
    val apply_timeout = if physical then Timeout.apply_physical else Timeout.apply
    fun with_timeout i sq = Seq.make (fn _ =>
      let
        val time = timeout i
        val next = Option.map (apsnd (with_timeout (i + 1)))
      in
        if Time.< (time, Time.zeroTime) then next (Seq.pull sq)
        else if Timeout.ignored time then f_timeout i time
        else (next (apply_timeout time Seq.pull sq) handle Timeout.TIMEOUT t => f_timeout i t)
      end)
  in with_timeout 0 end

fun seq_with_timeout' physical f_timeout time =
  if Time.< (time, Time.zeroTime) then I else seq_with_timeout physical f_timeout (K time)

end
