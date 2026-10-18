/-
  TDLean.Audit.ConstructiveWave118 -- axiom guards for: Constructive ladder --
  |zeta(sigma + it)| = O(log t) near sigma = 1.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxZetaLog

/-! ### Constructive ladder -- the logarithmic bound

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.cterm_le1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cterm_le1

/-- info: 'TDLean.Constructive.Cx.eta_tail' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.eta_tail

/-- info: 'TDLean.Constructive.Cx.dsum_ctel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dsum_ctel

/-- info: 'TDLean.Constructive.Cx.zetaC_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zetaC_split

/-- info: 'TDLean.Constructive.Cx.npow_sum_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.npow_sum_bd

/-- info: 'TDLean.Constructive.Cx.zeta_log_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta_log_bound
