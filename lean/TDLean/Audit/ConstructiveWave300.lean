/-
  TDLean.Audit.ConstructiveWave300 -- axiom guards for: Constructive ladder -- W300a-c: |zeta| bounded below on the whole log9 region, the region as a Newman region, Q = -zeta'/zeta - 1/(s-1) on the contour rectangle with one modulus.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxZFLow
import TDLean.Constructive.CxZFQ
import TDLean.Constructive.CxZFReg
import TDLean.Constructive.CxZFDeriv
import TDLean.Constructive.CxZeroFree

/-! ### Constructive ladder -- W300a-c: |zeta| bounded below on the whole log9 region, the region as a Newman region, Q = -zeta'/zeta - 1/(s-1) on the contour rectangle with one modulus

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.zero_free'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zero_free'

/-- info: 'TDLean.Constructive.Cx.zero_free_explicit'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zero_free_explicit'

/-- info: 'TDLean.Constructive.Cx.rloN' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rloN

/-- info: 'TDLean.Constructive.Cx.rhiN' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rhiN

/-- info: 'TDLean.Constructive.Cx.zeta_low_reg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta_low_reg

/-- info: 'TDLean.Constructive.Cx.zG_low' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zG_low

/-- info: 'TDLean.Constructive.Cx.zrg_apart' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zrg_apart

/-- info: 'TDLean.Constructive.Cx.zReg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zReg

/-- info: 'TDLean.Constructive.Cx.zcR_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zcR_bd

/-- info: 'TDLean.Constructive.Cx.clampZ_in' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.clampZ_in

/-- info: 'TDLean.Constructive.Cx.qTot_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qTot_eq

/-- info: 'TDLean.Constructive.Cx.zcR_in' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zcR_in

/-- info: 'TDLean.Constructive.Cx.zcover' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zcover

/-- info: 'TDLean.Constructive.Cx.zq_deriv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zq_deriv

/-- info: 'TDLean.Constructive.Cx.zq_ucs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zq_ucs

/-- info: 'TDLean.Constructive.Cx.zeta_log_reg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta_log_reg

/-- info: 'TDLean.Constructive.Cx.q_near' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.q_near

/-- info: 'TDLean.Constructive.Cx.q_far' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.q_far

/-- info: 'TDLean.Constructive.Cx.qTot_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qTot_bd
