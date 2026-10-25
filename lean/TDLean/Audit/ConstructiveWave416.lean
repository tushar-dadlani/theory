/-
  TDLean.Audit.ConstructiveWave416 -- axiom guards for: W416: the Perron contour for 1/zeta in a zero-free half-plane.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxZFHMu

/-! ### W416: the Perron contour for 1/zeta in a zero-free half-plane

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.gU_resp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gU_resp

/-- info: 'TDLean.Constructive.Cx.gU_mu' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gU_mu

/-- info: 'TDLean.Constructive.Cx.gfam_U' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gfam_U

/-- info: 'TDLean.Constructive.Cx.ZFC.ruT_respects' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ZFC.ruT_respects

/-- info: 'TDLean.Constructive.Cx.ZFC.ruT_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ZFC.ruT_eq

/-- info: 'TDLean.Constructive.Cx.ZFC.ru_deriv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ZFC.ru_deriv

/-- info: 'TDLean.Constructive.Cx.ZFC.holo_ruT' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ZFC.holo_ruT

/-- info: 'TDLean.Constructive.Cx.ZFC.Fm_respects' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ZFC.Fm_respects

/-- info: 'TDLean.Constructive.Cx.ZFC.contour_valM' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ZFC.contour_valM

/-- info: 'TDLean.Constructive.Cx.ZFC.edge_mu' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ZFC.edge_mu

