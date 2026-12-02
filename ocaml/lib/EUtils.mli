(* STRINGS *)

module StringOT : Extracted.Orders.UsualOrderedType with type t = string

module StringSet : Extracted.MSetInterface.Sets
  with module E = StringOT
  and type t = Extracted.Utils.StringSet.t


(* FINITE TYPE *)

type fin = Extracted.Utils.fin =
| F1 of int
| FS of int * fin

val to_nat : int -> fin -> int

val to_fin : int -> int -> fin

module type FinSig = sig
  val n : int
end

module type FinSet = sig
  include FinSig
  include Extracted.MSetInterface.Sets with type E.t = fin

  val all : t
  val compl : t -> t
  val init : (elt -> bool) -> t
  val shrink : (t -> bool) -> t -> t
end

module MakeFinSet (S : FinSig) : FinSet

