open EUtils
open EFeatures
open Extracted

type 'k dt = 'k DT.dt =
| Leaf of 'k
| Node of fin * testIndex * 'k dt * 'k dt

module type DT = DT.DT

module MakeDT = Extracted.DT.MakeDT

