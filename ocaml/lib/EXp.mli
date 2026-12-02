open EUtils
open EFeatures

module type FeatureSig = sig
  val n : int
  val fs : featureSig
end

module type Output = sig
  module K : Extracted.Equalities.UsualDecidableType
end

module type InputProblem = sig
  include FeatureSig
  include Output

  type t
  val eval : t -> featureVec -> K.t
  val k : t
  val v : featureVec

  module S : FinSet
end

