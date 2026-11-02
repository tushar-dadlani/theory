/-
  TDLean.Audit.ConstructiveWave666 -- axiom guards for: the sharp Euler–Maclaurin bound on `Re s ≥ −p` and the sample
  bound of the Jensen budget at the samples only, K_J = 6135 + 15 lg lg c (W666).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxZetaLogJ

/-! ### `Cx.zetaE_bitsG`, `Cx.zmodel_up_s`, `lg X ≤ L + a + c_h + 6`, `K_J = 6135 + 15 lg lg c` (W666)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.npow_bits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.npow_bits

/-- info: 'TDLean.Constructive.Cx.emtail_bits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.emtail_bits

/-- info: 'TDLean.Constructive.Cx.zetaE_bits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zetaE_bits

/-- info: 'TDLean.Constructive.Cx.zetaE_bitsG' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zetaE_bitsG

/-- info: 'TDLean.Constructive.Cx.za_hN' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.za_hN

/-- info: 'TDLean.Constructive.Cx.zmodel_up_s' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zmodel_up_s

/-- info: 'TDLean.Constructive.Cx.lg_zXs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lg_zXs

/-- info: 'TDLean.Constructive.Cx.zKJ_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zKJ_spec

/-- info: 'TDLean.Constructive.Cx.zeta_logint_logJ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta_logint_logJ
