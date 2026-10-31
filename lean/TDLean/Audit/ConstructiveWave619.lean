/-
  TDLean.Audit.ConstructiveWave619 -- axiom guards for: The first moment of the Gamma factor vanishes on the right half (W619).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxGamMom

/-! ### The first moment of the Gamma factor vanishes on the right half (W619)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.rsub_C' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rsub_C

/-- info: 'TDLean.Constructive.Cx.gf_low_r' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gf_low_r

/-- info: 'TDLean.Constructive.Cx.gf_bdlow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gf_bdlow

/-- info: 'TDLean.Constructive.Cx.gmom_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gmom_zero

/-- info: 'TDLean.Constructive.Cx.wind1_re_G' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wind1_re_G

