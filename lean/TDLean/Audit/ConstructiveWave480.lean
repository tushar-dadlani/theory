/-
  TDLean.Audit.ConstructiveWave480 -- axiom guards for: Selberg A3-A4: the Dirichlet series of zeta^(-1/2) and its Perron formula.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxAlPerron
import TDLean.Constructive.CxAlphaSer

/-! ### Selberg A3-A4: the Dirichlet series of zeta^(-1/2) and its Perron formula

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.alSer_sq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.alSer_sq

/-- info: 'TDLean.Constructive.Cx.dconv_int' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dconv_int

/-- info: 'TDLean.Constructive.Cx.alT_dbound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.alT_dbound

/-- info: 'TDLean.Constructive.Cx.al_perron' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.al_perron

/-- info: 'TDLean.Constructive.Cx.termA_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.termA_bd

