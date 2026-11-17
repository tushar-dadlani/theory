/-
  TDLean.Audit.ConstructiveWave822 -- axiom guards for: a generic contour shift between two horizontal lines (shift_gen); Move 7 stage 2

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxShiftGen

/-! ### W822

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.sgR' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sgR

/-- info: 'TDLean.Constructive.Cx.sgR_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sgR_bd

/-- info: 'TDLean.Constructive.Cx.sgs_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sgs_alg

/-- info: 'TDLean.Constructive.Cx.qabs_sub_le' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qabs_sub_le

/-- info: 'TDLean.Constructive.Cx.vside_gen' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.vside_gen

/-- info: 'TDLean.Constructive.Cx.shift_gen' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.shift_gen
