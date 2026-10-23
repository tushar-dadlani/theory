/-
  TDLean.Audit.ConstructiveWave303 -- axiom guards for: Constructive ladder -- W303: psi_1 and psi with an explicit error term (rate exp(-c (log X)^(1/10))).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxPNTGrowth
import TDLean.Constructive.CxPNTRate
import TDLean.Constructive.CxPsiDiff

/-! ### Constructive ladder -- W303: psi_1 and psi with an explicit error term (rate exp(-c (log X)^(1/10)))

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.c2pi_norm_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.c2pi_norm_ge

/-- info: 'TDLean.Constructive.Cx.c2pi_sub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.c2pi_sub

/-- info: 'TDLean.Constructive.Cx.xc_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xc_le

/-- info: 'TDLean.Constructive.Cx.xs_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xs_le

/-- info: 'TDLean.Constructive.Cx.prate_q' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.prate_q

/-- info: 'TDLean.Constructive.Cx.psi1_param' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psi1_param

/-- info: 'TDLean.Constructive.Cx.zG_le3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zG_le3

/-- info: 'TDLean.Constructive.Cx.zA_le3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zA_le3

/-- info: 'TDLean.Constructive.Cx.zXA_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zXA_le

/-- info: 'TDLean.Constructive.Cx.den_le_m' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.den_le_m

/-- info: 'TDLean.Constructive.Cx.QB_le_m' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.QB_le_m

/-- info: 'TDLean.Constructive.Cx.pE1_le_m' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pE1_le_m

/-- info: 'TDLean.Constructive.Cx.EbdG_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.EbdG_mono

/-- info: 'TDLean.Constructive.Cx.psi1_rate' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psi1_rate

/-- info: 'TDLean.Constructive.Cx.psi1_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psi1_eq

/-- info: 'TDLean.Constructive.Cx.p1_succ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.p1_succ

/-- info: 'TDLean.Constructive.Cx.psiN_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psiN_mono

/-- info: 'TDLean.Constructive.Cx.p1_lower' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.p1_lower

/-- info: 'TDLean.Constructive.Cx.p1_upper' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.p1_upper

/-- info: 'TDLean.Constructive.Cx.psi_of_psi1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psi_of_psi1

/-- info: 'TDLean.Constructive.Cx.psi1_at' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psi1_at

/-- info: 'TDLean.Constructive.Cx.psi_rate' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psi_rate

