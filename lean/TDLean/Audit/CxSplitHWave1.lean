/-
  TDLean.Audit.CxSplitHWave1 -- axiom guards for the split series of C3-3 (CxSplitH, CxSplitH2):
  the definition `Cx.Hs`, its coefficients `Cx.hsA`/`Cx.hsB` and its second-order (Wirtinger)
  remainder `Cx.Hs_rem` -- exactly `[propext, Quot.sound]`.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxSplitH2

/-! Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.Hs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Hs

/-- info: 'TDLean.Constructive.Cx.hsA' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hsA

/-- info: 'TDLean.Constructive.Cx.hsB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hsB

/-- info: 'TDLean.Constructive.Cx.Hs_rem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Hs_rem

/-- info: 'TDLean.Constructive.Cx.Hs1_rem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Hs1_rem

/-- info: 'TDLean.Constructive.Cx.Hs2_rem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Hs2_rem

/-- info: 'TDLean.Constructive.Cx.gs_rem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gs_rem

/-- info: 'TDLean.Constructive.Cx.du_rem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.du_rem

/-- info: 'TDLean.Constructive.Cx.LS2_rem4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.LS2_rem4
