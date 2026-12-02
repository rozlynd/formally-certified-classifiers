open EUtils
open EXp

module type AXpFinder = sig
  module E : InputProblem
  module Xp : sig end

  val findAXp : E.S.t -> E.S.t
end

module type CXpFinder = sig
  module E : InputProblem
  module Xp : sig end

  val findCXp : E.S.t -> E.S.t
end

module type WCXpChecker = sig
  module E : InputProblem
  module Xp : sig end

  val checkWCXp : E.S.t -> bool
  val checkWCXpSound : E.S.t -> Extracted.Bool.reflect
end

module MakeAXpFinder (E_ : InputProblem) (Chk : WCXpChecker with module E = E_) : AXpFinder with module E = E_

module MakeCXpFinder (E_ : InputProblem) (Chk : WCXpChecker with module E = E_) : CXpFinder with module E = E_


(* ENUMERATION *)

module type Iterator = sig
  module S : FinSet

  type s

  val init : s
  val pick : s -> S.t option
  val block_up : S.t -> s -> s
  val block_down : S.t -> s -> s
end

module type Enumerator = sig
  module E : InputProblem

  module Xp : sig
    type coq_Xp =
    | Coq_isAXp of E.S.t
    | Coq_isCXp of E.S.t
  end

  type s

  val init : s
  val record : Xp.coq_Xp -> s -> s
  val get : s -> Xp.coq_Xp option
end

module MakeIterator
  (S_ : FinSet)
  (Sat : ESat.SatSolver)
  : Iterator
    with module S = S_
    and type s = S_.elt ECNF.cnf

module MakeEnumerator 
  (E_ : InputProblem)
  (It : Iterator with module S = E_.S)
  (Chk : WCXpChecker with module E = E_)
  (FdCXp : CXpFinder with module E = E_)
  (FdAXp : AXpFinder with module E = E_)
  : Enumerator
    with module E = E_
    and type s = It.s

