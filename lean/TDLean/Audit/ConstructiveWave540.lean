/-
  TDLean.Audit.ConstructiveWave540 -- axiom guards for: W540: the first moment of a triple Dirichlet polynomial, |int G - x0 y0^2 (q-p)| <= 8 sum|x| (sum|y|)^2 (Selberg L3c).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxFirstMom

/-! ### W540: the first moment of a triple Dirichlet polynomial, |int G - x0 y0^2 (q-p)| <= 8 sum|x| (sum|y|)^2 (Selberg L3c)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.hsum_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hsum_le

/-- info: 'TDLean.Constructive.Cx.tri_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tri_bd

/-- info: 'TDLean.Constructive.Cx.int8_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.int8_bd

/-- info: 'TDLean.Constructive.Cx.fmom_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fmom_bd

