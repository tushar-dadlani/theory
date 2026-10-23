/-
  TDLean.Audit.DualWave4 -- axiom guards for: Dual boundary emergence -- direction 4: projective coordinates; z is the additive zero, omega the additive infinity, inversion exchanges series and parallel addition.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Dual.Proj

/-! ### Dual boundary emergence -- direction 4: projective coordinates; z is the additive zero, omega the additive infinity, inversion exchanges series and parallel addition

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Dual.PL.zero_add' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Dual.PL.zero_add

/-- info: 'TDLean.Dual.PL.add_comm' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Dual.PL.add_comm

/-- info: 'TDLean.Dual.PL.add_assoc' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Dual.PL.add_assoc

/-- info: 'TDLean.Dual.PL.add_om' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Dual.PL.add_om

/-- info: 'TDLean.Dual.PL.om_par' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Dual.PL.om_par

/-- info: 'TDLean.Dual.PL.par_z' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Dual.PL.par_z

/-- info: 'TDLean.Dual.PL.mul_z' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Dual.PL.mul_z

/-- info: 'TDLean.Dual.PL.mul_om' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Dual.PL.mul_om

/-- info: 'TDLean.Dual.PL.distrib' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Dual.PL.distrib

/-- info: 'TDLean.Dual.PL.D_add' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Dual.PL.D_add

/-- info: 'TDLean.Dual.PL.D_par' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Dual.PL.D_par

/-- info: 'TDLean.Dual.PL.add_degen_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Dual.PL.add_degen_iff

/-- info: 'TDLean.Dual.PL.par_degen_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Dual.PL.par_degen_iff

/-- info: 'TDLean.Dual.PL.mul_degen_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Dual.PL.mul_degen_iff

/-- info: 'TDLean.Dual.PL.zero_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Dual.PL.zero_unique

/-- info: 'TDLean.Dual.PL.zero_unique'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Dual.PL.zero_unique'

/-- info: 'TDLean.Dual.PL.absorb_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Dual.PL.absorb_unique

/-- info: 'TDLean.Dual.PL.par_one_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Dual.PL.par_one_unique

/-- info: 'TDLean.Dual.PL.fwd_mul' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Dual.PL.fwd_mul

/-- info: 'TDLean.Dual.PL.chart_respects' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Dual.PL.chart_respects

/-- info: 'TDLean.Dual.PL.chart_D' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Dual.PL.chart_D

/-- info: 'TDLean.Dual.PL.chart_fwd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Dual.PL.chart_fwd

/-- info: 'TDLean.Dual.PL.chart_bwd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Dual.PL.chart_bwd

/-- info: 'TDLean.Dual.PLR.zero_addR' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Dual.PLR.zero_addR

/-- info: 'TDLean.Dual.PLR.add_omR' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Dual.PLR.add_omR

/-- info: 'TDLean.Dual.PLR.om_parR' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Dual.PLR.om_parR

/-- info: 'TDLean.Dual.PLR.D_addR' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Dual.PLR.D_addR

/-- info: 'TDLean.Dual.PLR.zero_uniqueR' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Dual.PLR.zero_uniqueR

