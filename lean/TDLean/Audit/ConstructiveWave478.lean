/-
  TDLean.Audit.ConstructiveWave478 -- axiom guards for: Selberg S1: mean value theorem for Dirichlet polynomials.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxDirMVT
import TDLean.Constructive.CxDirPoly

/-! ### Selberg S1: mean value theorem for Dirichlet polynomials

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.intI_DP_sq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.intI_DP_sq

/-- info: 'TDLean.Constructive.Cx.offdiag_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.offdiag_bd

/-- info: 'TDLean.Constructive.Cx.diag_int' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.diag_int

/-- info: 'TDLean.Constructive.Cx.dp_mvt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dp_mvt

/-- info: 'TDLean.Constructive.Cx.amgm_sum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.amgm_sum

/-- info: 'TDLean.Constructive.Cx.wHsum_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wHsum_le

