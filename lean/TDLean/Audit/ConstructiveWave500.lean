/-
  TDLean.Audit.ConstructiveWave500 -- axiom guards for: P3d (Selberg): the whole mollified kernel and averaging.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxKern3

/-! ### P3d (Selberg): the whole mollified kernel and averaging

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.sum_id' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sum_id

/-- info: 'TDLean.Constructive.Cx.Kmol_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Kmol_bd

/-- info: 'TDLean.Constructive.Cx.kfun_uci' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.kfun_uci

/-- info: 'TDLean.Constructive.Cx.avg_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.avg_eq

