/-
  TDLean.Audit.ConstructiveWave787 -- axiom guards for: the Phragmén–Lindelöf principle for a vertical strip (W787): `F` holomorphic on every rectangle
  `[a, X] × [−(T+1), T+1]` (`Cx.plRct`), `|F|² ≤ 1` on the two vertical lines and `|F|² ≤ exp (A·k + B)` on
  `|Im z| ≤ k` -- then `|F|² ≤ 1` on the strip (`Cx.strip_pl`; `Cx.strip_pl_gen` for a growth function that is
  below `ε·T²` along a sequence of heights). Route: `Cx.max_mod_rect` (W786) for `F(z)·exp(ε z²)` on one
  rectangle (`Cx.plCore`), then the comparison of powers `Cx.plRoot`. An unconditional tool of complex analysis;
  it says nothing about the zeros of ζ

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxPLStrip

/-! ### W787

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.plRct' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.plRct

/-- info: 'TDLean.Constructive.Cx.plWre' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.plWre

/-- info: 'TDLean.Constructive.Cx.plWns' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.plWns

/-- info: 'TDLean.Constructive.Cx.plSide' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.plSide

/-- info: 'TDLean.Constructive.Cx.plUnw' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.plUnw

/-- info: 'TDLean.Constructive.Cx.plSqLe' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.plSqLe

/-- info: 'TDLean.Constructive.Cx.plAbsPos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.plAbsPos

/-- info: 'TDLean.Constructive.Cx.plAbsNeg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.plAbsNeg

/-- info: 'TDLean.Constructive.Cx.plSqNeg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.plSqNeg

/-- info: 'TDLean.Constructive.Cx.plEle2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.plEle2

/-- info: 'TDLean.Constructive.Cx.plCore' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.plCore

/-- info: 'TDLean.Constructive.Cx.plEle3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.plEle3

/-- info: 'TDLean.Constructive.Cx.plUnitQ' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.plUnitQ

/-- info: 'TDLean.Constructive.Cx.plFinal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.plFinal

/-- info: 'TDLean.Constructive.Cx.strip_pl_gen' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.strip_pl_gen

/-- info: 'TDLean.Constructive.Cx.plMqInv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.plMqInv

/-- info: 'TDLean.Constructive.Cx.plGrowNat' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.plGrowNat

/-- info: 'TDLean.Constructive.Cx.strip_pl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.strip_pl
