/-
  TDLean.Audit.ConstructiveWave499 -- axiom guards for: P3c (Selberg): one pair of the mollified kernel.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxKern2

/-! ### P3c (Selberg): one pair of the mollified kernel

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.Hline_uci' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Hline_uci

/-- info: 'TDLean.Constructive.Cx.Hline_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Hline_bd

/-- info: 'TDLean.Constructive.Cx.Fpair_uci' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Fpair_uci

/-- info: 'TDLean.Constructive.Cx.pair_id' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pair_id

