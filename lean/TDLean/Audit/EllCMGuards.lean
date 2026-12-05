/-
  TDLean.Audit.EllCMGuards -- axiom guards for the CM transformation law at `τ = i` (route C, C3-5, ID2):
  theta uniqueness (`CxEllUniq`), `∫₀¹ θ₃(πu) du = 1` (`CxEllThInt`), and `Cx.ellCM : EllCM` with the
  unconditional ID2 (`CxEllCM`).
-/
import TDLean.Constructive.CxEllCM

open TDLean.Constructive

/-- info: 'TDLean.Constructive.Cx.eu_phi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.eu_phi

/-- info: 'TDLean.Constructive.Cx.euC_rec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.euC_rec

/-- info: 'TDLean.Constructive.Cx.euC_all' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.euC_all

/-- info: 'TDLean.Constructive.Cx.eu_four_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.eu_four_zero

/-- info: 'TDLean.Constructive.Cx.eu_axis' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.eu_axis

/-- info: 'TDLean.Constructive.Cx.eu_c0_shift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.eu_c0_shift

/-- info: 'TDLean.Constructive.Cx.eu_rat01' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.eu_rat01

/-- info: 'TDLean.Constructive.Cx.eu_floor' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.eu_floor

/-- info: 'TDLean.Constructive.Cx.eu_rat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.eu_rat

/-- info: 'TDLean.Constructive.Cx.eu_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.eu_zero

/-- info: 'TDLean.Constructive.Cx.th3Ent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.th3Ent

/-- info: 'TDLean.Constructive.Cx.cmThE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.cmThE

/-- info: 'TDLean.Constructive.Cx.cmTh_1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.cmTh_1

/-- info: 'TDLean.Constructive.Cx.cmTh_i' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.cmTh_i

/-- info: 'TDLean.Constructive.Cx.cm_It' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.cm_It

/-- info: 'TDLean.Constructive.Cx.cmTh_c0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.cmTh_c0

/-- info: 'TDLean.Constructive.Cx.cmHE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.cmHE

/-- info: 'TDLean.Constructive.Cx.cmH_1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.cmH_1

/-- info: 'TDLean.Constructive.Cx.cmH_i' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.cmH_i

/-- info: 'TDLean.Constructive.Cx.cm_coef_lin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.cm_coef_lin

/-- info: 'TDLean.Constructive.Cx.cmG_c0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.cmG_c0

/-- info: 'TDLean.Constructive.Cx.cmH_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.cmH_eq

/-- info: 'TDLean.Constructive.Cx.cm3_lat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.cm3_lat

/-- info: 'TDLean.Constructive.Cx.cm1_lat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.cm1_lat

/-- info: 'TDLean.Constructive.Cx.ellCM' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.ellCM

/-- info: 'TDLean.Constructive.Cx.ellX_ID2_uncond' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.ellX_ID2_uncond

/-- info: 'TDLean.Constructive.Cx.ellX_ID2m_uncond' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.ellX_ID2m_uncond

/-- info: 'TDLean.Constructive.Cx.ellX_ID2v_uncond' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.ellX_ID2v_uncond
