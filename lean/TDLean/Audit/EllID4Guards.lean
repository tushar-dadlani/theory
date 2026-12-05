/-
  TDLean.Audit.EllID4Guards -- axiom guards for ID4 (route C, C3-6, route (γ) of docs/c3_scoping.md §1.1):
  (E2) multiplied and in value form (`CxEllID4`); the special values `S(v₀) = −2h`, `S(½) = 2ih`,
  `X(z₂) = i`, `d = −4ih` (step 3) and ID4 `ORB·(X² + 1) = 4h(X² − 1)` with C5's normalisation (`CxEllID4b`).
-/
import TDLean.Constructive.CxEllID4b

open TDLean.Constructive

/-- info: 'TDLean.Constructive.Cx.id4_E2_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.id4_E2_alg

/-- info: 'TDLean.Constructive.Cx.id4_E2v_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.id4_E2v_alg

/-- info: 'TDLean.Constructive.Cx.id4_im' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.id4_im

/-- info: 'TDLean.Constructive.Cx.id4_link' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.id4_link

/-- info: 'TDLean.Constructive.Cx.ell_E2m' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.ell_E2m

/-- info: 'TDLean.Constructive.Cx.ell_E2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.ell_E2

/-- info: 'TDLean.Constructive.Cx.id4_S3_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.id4_S3_alg

/-- info: 'TDLean.Constructive.Cx.id4_orb_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.id4_orb_alg

/-- info: 'TDLean.Constructive.Cx.id4_y' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.id4_y

/-- info: 'TDLean.Constructive.Cx.id4_norm_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.id4_norm_alg

/-- info: 'TDLean.Constructive.Cx.la_z2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.la_z2

/-- info: 'TDLean.Constructive.Cx.id4_Sv0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.id4_Sv0

/-- info: 'TDLean.Constructive.Cx.id4_Shalf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.id4_Shalf

/-- info: 'TDLean.Constructive.Cx.ell_ID0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.ell_ID0

/-- info: 'TDLean.Constructive.Cx.ell_ID4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.ell_ID4

/-- info: 'TDLean.Constructive.Cx.ell_ORB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.ell_ORB
