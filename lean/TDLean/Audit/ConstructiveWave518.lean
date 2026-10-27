/-
  TDLean.Audit.ConstructiveWave518 -- axiom guards for: Selberg D18 — the theta-part of |K|^2 as a sum over pairs of pairs.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxK2int

/-! ### Selberg D18 — the theta-part of |K|^2 as a sum over pairs of pairs

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.intI_re_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.intI_re_mono

/-- info: 'TDLean.Constructive.Cx.pp_uci' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pp_uci

/-- info: 'TDLean.Constructive.Cx.K2_sq_pt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.K2_sq_pt

/-- info: 'TDLean.Constructive.Cx.K2_sq_int' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.K2_sq_int

