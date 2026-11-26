/-
  TDLean.Audit.ConstructiveWave1393 -- axiom guards for: W1393: evenly spaced generalized integers continue zeta past Re w = 1.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxBeurlingInt

/-! ### W1393: evenly spaced generalized integers continue zeta past Re w = 1

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.ev_master' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ev_master

/-- info: 'TDLean.Constructive.Cx.ev_brk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ev_brk

/-- info: 'TDLean.Constructive.Cx.ESys.F_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ESys.F_bd

/-- info: 'TDLean.Constructive.Cx.ESys.F'_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ESys.F'_bd

/-- info: 'TDLean.Constructive.Cx.ESys.F_rem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ESys.F_rem

/-- info: 'TDLean.Constructive.Cx.ESys.F_dbd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ESys.F_dbd

/-- info: 'TDLean.Constructive.Cx.ESys.F'_dbd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ESys.F'_dbd

/-- info: 'TDLean.Constructive.Cx.ESys.D_hasDeriv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ESys.D_hasDeriv

/-- info: 'TDLean.Constructive.Cx.ESys.G_hasDeriv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ESys.G_hasDeriv

/-- info: 'TDLean.Constructive.Cx.ESys.zetaP_tends' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ESys.zetaP_tends

