open EUtils

type feature = Extracted.Features.feature
type dom = Extracted.Features.dom
type testIndex = Extracted.Features.testIndex

val boolean_feature : feature
val float_feature : feature
val string_enum_feature : StringSet.t -> feature

type featureKind = Extracted.Features.featureKind =
| Coq_isContinuousFeature
| Coq_isBooleanFeature
| Coq_isStringEnumFeature of StringSet.t

val getf : featureKind -> feature

type featureSig = Extracted.Features.featureSig =
| Coq_featureSigNil
| Coq_featureSigCons of int * featureKind * featureSig

type featureVec = Extracted.Features.featureVec =
| Coq_featureVecNil
| Coq_featureVecCons of featureKind * dom * int * featureSig * featureVec

val getFeatureKind : int -> featureSig -> fin -> featureKind
val getFeature : int -> featureSig -> fin -> feature
val getValue : int -> featureSig -> featureVec -> fin -> dom
val featureTest : int -> featureSig -> featureVec -> fin -> testIndex -> bool

