open EUtils
open EFeatures
open EXp
open EExplainers
open EDT

module type DTInputProblem = sig
  include FeatureSig
  include Output

  type t = K.t dt

  val eval : t -> featureVec -> K.t
  val k : t
  val v : featureVec

  module S : FinSet
end

module DtWCXpChecker (E_ : DTInputProblem) : WCXpChecker with module E = E_

module DtAXpFinder (E_ : DTInputProblem) : AXpFinder with module E = E_

module DtCXpFinder (E_ : DTInputProblem) : CXpFinder with module E = E_

