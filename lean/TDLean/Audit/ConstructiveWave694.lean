/-
  TDLean.Audit.ConstructiveWave694 -- axiom guards for: Turing's criterion with the far part of each side per
  height, and the far parts at heights 100 and 200 by certified quadrature (W694).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxTuringFarN
import TDLean.Constructive.CxFar100
import TDLean.Constructive.CxFar200

/-! ### `Cx.turing_certify_wideF`, `Cx.side_far_num`, `Cx.far100`, `Cx.far200` (W694)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.zside_bdF' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zside_bdF

/-- info: 'TDLean.Constructive.Cx.turing_moment_boundF' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.turing_moment_boundF

/-- info: 'TDLean.Constructive.Cx.turing_partialF' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.turing_partialF

/-- info: 'TDLean.Constructive.Cx.turing_certifyF' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.turing_certifyF

/-- info: 'TDLean.Constructive.Cx.turing_certify_ucF' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.turing_certify_ucF

/-- info: 'TDLean.Constructive.Cx.turing_certify_gam_numF' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.turing_certify_gam_numF

/-- info: 'TDLean.Constructive.Cx.turing_certify_wideF' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.turing_certify_wideF

/-- info: 'TDLean.Constructive.Cx.piece_logbox_far' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.piece_logbox_far

/-- info: 'TDLean.Constructive.Cx.side_far_num' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.side_far_num

/-- info: 'TDLean.Constructive.Cx.far100' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.far100

/-- info: 'TDLean.Constructive.Cx.far200' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.far200
