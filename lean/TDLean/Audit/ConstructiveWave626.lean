/-
  TDLean.Audit.ConstructiveWave626 -- axiom guards for: G = K e^L everywhere and the Gamma factor along the critical line (W626).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxGamLeft

/-! ### G = K e^L everywhere and the Gamma factor along the critical line (W626)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.gm_ratio' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gm_ratio

/-- info: 'TDLean.Constructive.Cx.GFd_resp2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.GFd_resp2

/-- info: 'TDLean.Constructive.Cx.vp_FDl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.vp_FDl

/-- info: 'TDLean.Constructive.Cx.vp_Zl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.vp_Zl

/-- info: 'TDLean.Constructive.Cx.vp_LDmi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.vp_LDmi

/-- info: 'TDLean.Constructive.Cx.gf_lft' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gf_lft

