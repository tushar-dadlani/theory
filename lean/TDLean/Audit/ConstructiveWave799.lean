/-
  TDLean.Audit.ConstructiveWave799 -- axiom guards for: four equivalent forms and the consequences of RH for ξ′ and ζ′ (W799), reformulations and consequences of RH:
  `Cx.sg_line`, `Cx.sg_refl`, `Cx.sign_mono : XiSign → XiMono` (a nonnegative derivative on `Re w ≥ 1/4` and the
  mirror image in the line; the two cases are joined by the stability of `≤`); `Cx.rh_sign`,
  `Cx.rh_iff_sign : RiemannHypothesis ↔ XiSign`, `Cx.rh_iff_monoS : RiemannHypothesis ↔ XiMonoS`; under RH:
  `Cx.rh_sign_bd`, `Cx.rh_sign_gap` (the sign with a rate), `Cx.rh_xid_nozero`, `Cx.rh_xid_nozero_left`,
  `Cx.rh_xid_online` (every zero of ξ′ is on the critical line), `Cx.rh_speiser12`, `Cx.rh_speiser12_apart`
  (`ζ′(s) ≠ 0` for `0 < Re s < 1/2`, `|Im s| ≥ 12`: one direction of Speiser's theorem). None of the four
  equivalent statements is proved; RH stays open

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxMonoRHCons

/-! ### W799

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.sg_line' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sg_line

/-- info: 'TDLean.Constructive.Cx.sg_refl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sg_refl

/-- info: 'TDLean.Constructive.Cx.sign_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sign_mono

/-- info: 'TDLean.Constructive.Cx.rh_sign' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rh_sign

/-- info: 'TDLean.Constructive.Cx.rh_iff_sign' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rh_iff_sign

/-- info: 'TDLean.Constructive.Cx.rh_iff_monoS' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rh_iff_monoS

/-- info: 'TDLean.Constructive.Cx.rh_sign_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rh_sign_bd

/-- info: 'TDLean.Constructive.Cx.rh_sign_gap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rh_sign_gap

/-- info: 'TDLean.Constructive.Cx.rh_xid_nozero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rh_xid_nozero

/-- info: 'TDLean.Constructive.Cx.rh_xid_nozero_left' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rh_xid_nozero_left

/-- info: 'TDLean.Constructive.Cx.rh_xid_online' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rh_xid_online

/-- info: 'TDLean.Constructive.Cx.rh_speiser12' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rh_speiser12

/-- info: 'TDLean.Constructive.Cx.rh_speiser12_apart' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rh_speiser12_apart
