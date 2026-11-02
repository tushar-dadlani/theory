/-
  TDLean.Audit.ConstructiveWave665 -- axiom guards for: L₁ with 25^B, λ₀ = 10⌈(2m + L₁)/27⌉, the tight master parameter,
  K_J = 8242 + 15 lg lg c (W665).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxZetaLogJ

/-! ### `1200^B ≤ 49^B 25^B`, `m` in natural units, `m ≤ 76 + 2 lg(lg C + 182)`, `K_J = 8242 + 15 lg lg c` (W665)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.zL_hN' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zL_hN

/-- info: 'TDLean.Constructive.Cx.hP_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hP_ok

/-- info: 'TDLean.Constructive.Cx.bpm_tight' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bpm_tight

/-- info: 'TDLean.Constructive.Cx.bpm_F2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bpm_F2

/-- info: 'TDLean.Constructive.Cx.zKJ_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zKJ_spec

/-- info: 'TDLean.Constructive.Cx.zeta_logint_logJ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta_logint_logJ
