open EUtils
open Extracted

type feature = Features.feature
type dom = Features.dom
type testIndex = Features.testIndex

let boolean_feature = Features.boolean_feature
let float_feature = Features.float_feature
let string_enum_feature = Features.string_enum_feature

type featureKind = Features.featureKind =
| Coq_isContinuousFeature
| Coq_isBooleanFeature
| Coq_isStringEnumFeature of StringSet.t

let getf = Features.getf

type featureSig = Features.featureSig =
| Coq_featureSigNil
| Coq_featureSigCons of int * featureKind * featureSig

type featureVec = Features.featureVec =
| Coq_featureVecNil
| Coq_featureVecCons of featureKind * dom * int * featureSig * featureVec

let getFeatureKind = Features.getFeatureKind
let getFeature = Features.getFeature
let getValue = Features.getValue'
let featureTest = Features.featureTest'

