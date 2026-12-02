open Format

open Extracted
open Utils
open Features
open DT 
open CNF

(* Utils *)

val pp_print_fin : int -> formatter -> fin -> unit

val pp_print_finset : (module FinSet with type t = 'a) -> formatter -> 'a -> unit


(* Features *)

val pp_print_feature_kind : formatter -> featureKind -> unit

val pp_print_feature_sig : formatter -> featureSig -> unit

val pp_print_feature_vec : formatter -> featureVec -> unit


(* Decision Trees *)

val pp_print_dt : (formatter -> 'a -> unit) -> featureSig -> formatter -> 'a dt -> unit


(* CNF *)

val pp_print_literal : (formatter -> 'a -> unit) -> formatter -> 'a literal -> unit

val pp_print_clause : (formatter -> 'a -> unit) -> formatter -> 'a clause -> unit

val pp_print_cnf : (formatter -> 'a -> unit) -> formatter -> 'a cnf -> unit

