/-
  TDLean.Audit.DualWave3 -- axiom guards for: Dual boundary emergence -- the constructive completion: Z-bar as down-closed predicates and as the inverse limit of clamped stages; classification iff LPO.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Dual.Stages
import TDLean.Dual.ZBar

/-! ### Dual boundary emergence -- the constructive completion: Z-bar as down-closed predicates and as the inverse limit of clamped stages; classification iff LPO

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Dual.ZBar.D_invol' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Dual.ZBar.D_invol

/-- info: 'TDLean.Dual.ZBar.D_fin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Dual.ZBar.D_fin

/-- info: 'TDLean.Dual.ZBar.D_anti' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Dual.ZBar.D_anti

/-- info: 'TDLean.Dual.ZBar.zb_ne_om' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Dual.ZBar.zb_ne_om

/-- info: 'TDLean.Dual.ZBar.fin_ne_zb' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Dual.ZBar.fin_ne_zb

/-- info: 'TDLean.Dual.ZBar.fin_ne_om' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Dual.ZBar.fin_ne_om

/-- info: 'TDLean.Dual.ZBar.zb_lo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Dual.ZBar.zb_lo

/-- info: 'TDLean.Dual.ZBar.zb_hi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Dual.ZBar.zb_hi

/-- info: 'TDLean.Dual.ZBar.zbS_t2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Dual.ZBar.zbS_t2

/-- info: 'TDLean.Dual.ZBar.D_cont' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Dual.ZBar.D_cont

/-- info: 'TDLean.Dual.ZBar.zb_lift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Dual.ZBar.zb_lift

/-- info: 'TDLean.Dual.ZBar.classify_of_LPO' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Dual.ZBar.classify_of_LPO

/-- info: 'TDLean.Dual.ZBar.LPO_of_classify' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Dual.ZBar.LPO_of_classify

/-- info: 'TDLean.Dual.ZBar.classify_iff_LPO' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Dual.ZBar.classify_iff_LPO

/-- info: 'TDLean.Dual.cl_cl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Dual.cl_cl

/-- info: 'TDLean.Dual.lt_cl_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Dual.lt_cl_iff

/-- info: 'TDLean.Dual.Thread.lim_lift_unique' depends on axioms: [Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Dual.Thread.lim_lift_unique

/-- info: 'TDLean.Dual.Thread.proj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Dual.Thread.proj

/-- info: 'TDLean.Dual.Thread.lt_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Dual.Thread.lt_iff

/-- info: 'TDLean.Dual.Thread.det' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Dual.Thread.det

/-- info: 'TDLean.Dual.Thread.toZ_toTh' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Dual.Thread.toZ_toTh

/-- info: 'TDLean.Dual.Thread.toTh_toZ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Dual.Thread.toTh_toZ

/-- info: 'TDLean.Dual.Thread.toZ_fin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Dual.Thread.toZ_fin

/-- info: 'TDLean.Dual.Thread.toZ_Z' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Dual.Thread.toZ_Z

/-- info: 'TDLean.Dual.Thread.toZ_W' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Dual.Thread.toZ_W

/-- info: 'TDLean.Dual.Thread.toZ_D' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Dual.Thread.toZ_D

