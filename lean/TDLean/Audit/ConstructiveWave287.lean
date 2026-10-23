/-
  TDLean.Audit.ConstructiveWave287 -- axiom guards for: Constructive ladder -- W287: 3-4-1 for the log-derivative -zeta'/zeta and its bound near the pole (start of the c/log t zero-free region).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxLam341
import TDLean.Constructive.CxLamPole

/-! ### Constructive ladder -- W287: 3-4-1 for the log-derivative -zeta'/zeta and its bound near the pole (start of the c/log t zero-free region)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.lam_re' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lam_re

/-- info: 'TDLean.Constructive.Cx.lam341_term' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lam341_term

/-- info: 'TDLean.Constructive.Cx.dsum_341' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dsum_341

/-- info: 'TDLean.Constructive.Cx.re_le_of_norm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.re_le_of_norm

/-- info: 'TDLean.Constructive.Cx.lam_341' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lam_341

/-- info: 'TDLean.Constructive.Cx.sP_half' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sP_half

/-- info: 'TDLean.Constructive.Cx.sP_strip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sP_strip

/-- info: 'TDLean.Constructive.Cx.sP_re' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sP_re

/-- info: 'TDLean.Constructive.Cx.sP_norm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sP_norm

/-- info: 'TDLean.Constructive.Cx.sP_sub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sP_sub

/-- info: 'TDLean.Constructive.Cx.sP_pdom' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sP_pdom

/-- info: 'TDLean.Constructive.Cx.sP_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sP_inv

/-- info: 'TDLean.Constructive.Cx.xzP_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xzP_alg

/-- info: 'TDLean.Constructive.Cx.finP_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.finP_alg

/-- info: 'TDLean.Constructive.Cx.xce_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xce_alg

/-- info: 'TDLean.Constructive.Cx.lowerP_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lowerP_alg

/-- info: 'TDLean.Constructive.Cx.cm_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cm_alg

/-- info: 'TDLean.Constructive.Cx.normP' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.normP

/-- info: 'TDLean.Constructive.Cx.qhalfB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qhalfB

/-- info: 'TDLean.Constructive.Cx.qfinB' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qfinB

/-- info: 'TDLean.Constructive.Cx.lam_pole' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lam_pole

