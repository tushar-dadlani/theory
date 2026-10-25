/-
  TDLean.Audit.ConstructiveWave404 -- axiom guards for: Constructive ladder -- W404: a uniformly zero-free half-plane gives a power saving.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxZFHPS

/-! ### Constructive ladder -- W404: a uniformly zero-free half-plane gives a power saving

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.bits_le_log' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bits_le_log

/-- info: 'TDLean.Constructive.Cx.Mb_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Mb_le

/-- info: 'TDLean.Constructive.Cx.sq_le_exp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sq_le_exp

/-- info: 'TDLean.Constructive.Cx.pns_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pns_mono

/-- info: 'TDLean.Constructive.Cx.zfh_power_saving'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zfh_power_saving'

/-- info: 'TDLean.Constructive.Cx.zfh_power_saving' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zfh_power_saving

