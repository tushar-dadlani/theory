/-
  TDLean.Audit.ConstructiveWave519 -- axiom guards for: Selberg D19 — one pair of pairs against its main term.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxPPmain

/-! ### Selberg D19 — one pair of pairs against its main term

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.rexp_uci'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rexp_uci'

/-- info: 'TDLean.Constructive.Cx.Dg_uci' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Dg_uci

/-- info: 'TDLean.Constructive.Cx.pp_main' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pp_main

