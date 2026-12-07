(*  Title:      Logger/Data_Structures/binding_tree.ML
    Author:     Kevin Kappelmann

A hierarchical tree indexed on bindings.
*)
signature BINDING_TREE =
sig
  type 'a binding_tree
  val empty : 'a binding_tree
  val is_empty : 'a binding_tree -> bool

  val lookup: 'a binding_tree -> binding -> 'a option
  type path = string list
  val path_of : binding -> path
  val lookup_path: 'a binding_tree -> path -> 'a option

  exception INSERT
  (*raises INSERT if the entry is already set*)
  val insert : (binding * 'a) -> 'a binding_tree -> 'a binding_tree
  val insert_safe : (binding * 'a) -> 'a binding_tree -> 'a binding_tree

  exception DELETE
  (*deletes entry; raises DELETE if the corresponding entry is not set*)
  val delete : binding -> 'a binding_tree -> 'a binding_tree
  val delete_safe : binding -> 'a binding_tree -> 'a binding_tree
  (*like delete but also cuts off all subtrees*)
  val cut : binding -> 'a binding_tree -> 'a binding_tree
  (*does not cut subtrees if entry is not set*)
  val cut_safe : binding -> 'a binding_tree -> 'a binding_tree

  (*maps entry*)
  val map : binding -> ('a option -> 'a option) -> 'a binding_tree -> 'a binding_tree
  (*maps entry and all entries in subtrees*)
  val map_below : binding -> ('a option -> 'a option) -> 'a binding_tree -> 'a binding_tree
  (*folds over entry and all entries in subtrees*)
  val fold_below : binding -> ('a -> 'b -> 'b) -> 'a binding_tree -> 'b -> 'b

  val join : ('a option * 'a option -> 'a option) -> 'a binding_tree * 'a binding_tree ->
    'a binding_tree
  val merge : 'a binding_tree * 'a binding_tree -> 'a binding_tree
end

structure Binding_Tree : BINDING_TREE =
struct

structure HOT = HOption_Tree(TableMap(Symtab))

type path = string list
fun path_of binding = (Binding.path_of binding |> map fst) @ [Binding.name_of binding]

type 'a binding_tree = 'a HOT.hoption_tree
val empty = HOT.empty
val is_empty = HOT.is_empty
val lookup_path = HOT.lookup
fun lookup bt = lookup_path bt o path_of
exception INSERT = HOT.INSERT
fun insert p = HOT.insert (apfst path_of p)
fun insert_safe p = HOT.insert_safe (apfst path_of p)
exception DELETE = HOT.DELETE
fun delete binding = HOT.delete (path_of binding)
fun delete_safe  binding = HOT.delete_safe (path_of binding)
fun cut binding = HOT.cut (path_of binding)
fun cut_safe  binding = HOT.cut_safe (path_of binding)
fun map binding = HOT.map (path_of binding)
fun map_below binding = HOT.map_below (path_of binding)
fun fold_below binding = HOT.fold_below (path_of binding)
val join = HOT.join

fun merge p = join merge_options p

end
