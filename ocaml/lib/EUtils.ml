open Extracted

(* STRINGS *)

module StringOT = Utils.StringOT

module StringSet = Utils.StringSet


(* FINITE TYPE *)

type fin = Utils.fin =
| F1 of int
| FS of int * fin

let to_nat = Utils.to_nat

let to_fin = Utils.to_fin'

module type FinSig = Utils.FinSig

module type FinSet = Utils.FinSet

module MakeFinSet = Utils.MakeFinSet

