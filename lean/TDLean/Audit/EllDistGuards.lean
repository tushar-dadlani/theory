/-
  TDLean.Audit.EllDistGuards -- axiom guards for the `(1+i)`-multiplication law at `τ = i` (route C, C3-5,
  ID3): `θ₂θ₄(πuw)` as a weight-one theta function, its lattice forms, `Cx.ellDist : EllDist` and the
  unconditional ID3 (`CxEllDist`).
-/
import TDLean.Constructive.CxEllDist

open TDLean.Constructive

/-- info: 'TDLean.Constructive.Cx.th2Ent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.th2Ent

/-- info: 'TDLean.Constructive.Cx.th4Ent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.th4Ent

/-- info: 'TDLean.Constructive.Cx.dHE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.dHE

/-- info: 'TDLean.Constructive.Cx.dH_1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.dH_1

/-- info: 'TDLean.Constructive.Cx.dH_i' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.dH_i

/-- info: 'TDLean.Constructive.Cx.dG_c0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.dG_c0

/-- info: 'TDLean.Constructive.Cx.dH_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.dH_eq

/-- info: 'TDLean.Constructive.Cx.dth3_re' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.dth3_re

/-- info: 'TDLean.Constructive.Cx.dC_0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.dC_0

/-- info: 'TDLean.Constructive.Cx.dC_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.dC_inv

/-- info: 'TDLean.Constructive.Cx.dL3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.dL3

/-- info: 'TDLean.Constructive.Cx.dL1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.dL1

/-- info: 'TDLean.Constructive.Cx.dGau_sq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.dGau_sq

/-- info: 'TDLean.Constructive.Cx.dL3sq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.dL3sq

/-- info: 'TDLean.Constructive.Cx.ellDist' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.ellDist

/-- info: 'TDLean.Constructive.Cx.ellX_ID3_uncond' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.ellX_ID3_uncond

/-- info: 'TDLean.Constructive.Cx.ellX_ID3m_uncond' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.ellX_ID3m_uncond

/-- info: 'TDLean.Constructive.Cx.ellX_ID3v_uncond' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.ellX_ID3v_uncond
