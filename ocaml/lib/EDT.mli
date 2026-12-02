open EUtils
open EFeatures
open EXp

type 'k dt = 'k Extracted.DT.dt =
| Leaf of 'k
| Node of fin * testIndex * 'k dt * 'k dt

module type DT = sig
  include FeatureSig
  include Output

  type t = K.t dt

  val eval : t -> featureVec -> K.t
end

module MakeDT (F : FeatureSig) (O : Output) : sig
  type t = O.K.t dt
  val eval : t -> featureVec -> O.K.t
end

