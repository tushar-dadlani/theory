/-
  TDLean.Audit.ConstructiveWave1331 -- axiom guards for: W1331: L(s, a) for periodic coefficient data on Re s > 0 (lch_per_psb, lchL0, lchP, lchP_eq); Move 21 L-function layer.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxLchPer

/-! ### W1331: L(s, a) for periodic coefficient data on Re s > 0 (lch_per_psb, lchL0, lchP, lchP_eq); Move 21 L-function layer

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.lch_esum_shift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lch_esum_shift

/-- info: 'TDLean.Constructive.Cx.lch_esum_mz' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lch_esum_mz

/-- info: 'TDLean.Constructive.Cx.lch_per_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lch_per_bd

/-- info: 'TDLean.Constructive.Cx.lch_per_psb' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lch_per_psb

/-- info: 'TDLean.Constructive.Cx.lchL0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lchL0

/-- info: 'TDLean.Constructive.Cx.lch_per_pt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lch_per_pt

/-- info: 'TDLean.Constructive.Cx.lchMean' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lchMean

/-- info: 'TDLean.Constructive.Cx.lchCen' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lchCen

/-- info: 'TDLean.Constructive.Cx.lchCen_per' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lchCen_per

/-- info: 'TDLean.Constructive.Cx.lchCen_mz' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lchCen_mz

/-- info: 'TDLean.Constructive.Cx.lchMean_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lchMean_le

/-- info: 'TDLean.Constructive.Cx.lchCen_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lchCen_le

/-- info: 'TDLean.Constructive.Cx.lchP' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lchP

/-- info: 'TDLean.Constructive.Cx.lchP_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lchP_eq

