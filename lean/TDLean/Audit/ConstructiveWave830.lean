/-
  TDLean.Audit.ConstructiveWave830 -- axiom guards for: pointwise ⇒ uniform zero-free half-plane at any σ ∈ [½,1) (zfhp_zfhpU); Move 8

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxQuasiZFH

/-! ### W830

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.db_regQ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.db_regQ

/-- info: 'TDLean.Constructive.Cx.zfh_local' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zfh_local

/-- info: 'TDLean.Constructive.Cx.sig_endQ' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sig_endQ

/-- info: 'TDLean.Constructive.Cx.zfhp_zfhpU' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zfhp_zfhpU
