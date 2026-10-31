/-
  TDLean.Audit.ConstructiveWave615 -- axiom guards for: The first moment of xi on a rectangle symmetric about the critical line (W615).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxXiFirst

/-! ### The first moment of xi on a rectangle symmetric about the critical line (W615)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.cj_intI' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cj_intI

/-- info: 'TDLean.Constructive.Cx.cj_Iwd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cj_Iwd

/-- info: 'TDLean.Constructive.Cx.cj_Xid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cj_Xid

/-- info: 'TDLean.Constructive.Cx.wXi_refl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wXi_refl

/-- info: 'TDLean.Constructive.Cx.wXi_left_re' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wXi_left_re

/-- info: 'TDLean.Constructive.Cx.wind1_re_xi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wind1_re_xi

