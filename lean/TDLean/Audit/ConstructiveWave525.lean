/-
  TDLean.Audit.ConstructiveWave525 -- axiom guards for: |K|^2 on blocks and eps-weighted (Selberg D25).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxKubd

/-! ### |K|^2 on blocks and eps-weighted (Selberg D25)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.para_ubd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.para_ubd

/-- info: 'TDLean.Constructive.Cx.K_ubd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.K_ubd

/-- info: 'TDLean.Constructive.Cx.K_blk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.K_blk

/-- info: 'TDLean.Constructive.Cx.K_theta' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.K_theta

