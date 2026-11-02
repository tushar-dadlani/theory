/-
  TDLean.Audit.ConstructiveWave663 -- axiom guards for: the Euler–Maclaurin bound as a degree-7 polynomial, and the
  Jensen constant K_J = 66774 + 20 lg lg c (W663).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxZetaLogJ

/-! ### `z_EB(S) ≤ (12 + 300(j+2))(S+2)⁷`, `lg X ≤ 8L + 16`, `K_J = 66774 + 20 lg lg c` (W663)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.zEB_dom' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zEB_dom

/-- info: 'TDLean.Constructive.Cx.lg_bpX' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lg_bpX

/-- info: 'TDLean.Constructive.Cx.lg_zUB7' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lg_zUB7

/-- info: 'TDLean.Constructive.Cx.zKJ_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zKJ_spec

/-- info: 'TDLean.Constructive.Cx.zeta_logint_logJ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta_logint_logJ
