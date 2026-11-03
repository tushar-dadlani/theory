/-
  TDLean.Audit.ConstructiveWave675 -- axiom guards for: (s − 1)ζ_E holomorphic (HoloOn) on the Euler–Maclaurin region
  with a margin, left of the critical strip included, and respecting equality (W675).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxZetaEHoloR

/-! ### `Cx.EzE_holo`, `Cx.EzE_resp` (W675)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.zE_uc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zE_uc

/-- info: 'TDLean.Constructive.Cx.zE_FB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zE_FB

/-- info: 'TDLean.Constructive.Cx.zE_hasD' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zE_hasD

/-- info: 'TDLean.Constructive.Cx.zE_Dbd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zE_Dbd

/-- info: 'TDLean.Constructive.Cx.ER_close' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ER_close

/-- info: 'TDLean.Constructive.Cx.hRegS' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hRegS

/-- info: 'TDLean.Constructive.Cx.EzE_holo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.EzE_holo

/-- info: 'TDLean.Constructive.Cx.EzE_resp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.EzE_resp
