/-
  TDLean.Audit.ConstructiveWave693 -- axiom guards for: the near sides of Turing's rectangle at heights 100 and
  200 by certified quadrature (W693).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxSide100
import TDLean.Constructive.CxSide200

/-! ### `Cx.piece_logbox`, `Cx.side100`, `Cx.side200` (W693)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.R.sq_le_of_between' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.R.sq_le_of_between

/-- info: 'TDLean.Constructive.Cx.normSq_box' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.normSq_box

/-- info: 'TDLean.Constructive.Cx.piece_logbox' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.piece_logbox

/-- info: 'TDLean.Constructive.Cx.pcok100' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pcok100

/-- info: 'TDLean.Constructive.Cx.side100' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.side100

/-- info: 'TDLean.Constructive.Cx.pcok200' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pcok200

/-- info: 'TDLean.Constructive.Cx.side200' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.side200
