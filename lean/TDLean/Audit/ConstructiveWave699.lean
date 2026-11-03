/-
  TDLean.Audit.ConstructiveWave699 -- axiom guards for: the exact count at height 100 by Turing's method, and RH on
  Turing's whole rectangle (W699).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxTuringExact100

/-! ### `Cx.count_exact_W100`, `Cx.rh_upto_100T` (W699)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.ZPt.widen' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ZPt.widen

/-- info: 'TDLean.Constructive.Cx.rW100_bd' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rW100_bd

/-- info: 'TDLean.Constructive.Cx.lowW100' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lowW100

/-- info: 'TDLean.Constructive.Cx.hinW' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hinW

/-- info: 'TDLean.Constructive.Cx.zsW' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zsW

/-- info: 'TDLean.Constructive.Cx.count_exact_W100' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.count_exact_W100

/-- info: 'TDLean.Constructive.Cx.no_extra_zeroW' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.no_extra_zeroW

/-- info: 'TDLean.Constructive.Cx.rh_upto_100T' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rh_upto_100T
