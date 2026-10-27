/-
  TDLean.Audit.ConstructiveWave510 -- axiom guards for: Selberg D10 — the off-diagonal of one pair of pairs.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxOffS

/-! ### Selberg D10 — the off-diagonal of one pair of pairs

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.sum_invSucc_Hh' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sum_invSucc_Hh

/-- info: 'TDLean.Constructive.Cx.offd_sum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.offd_sum

/-- info: 'TDLean.Constructive.Cx.Uf_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Uf_eq

/-- info: 'TDLean.Constructive.Cx.offd_block' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.offd_block

