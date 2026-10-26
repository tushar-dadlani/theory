/-
  TDLean.Audit.ConstructiveWave433 -- axiom guards for: W433 Rouche counting for rescaled models.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxRoucheSc

/-! ### W433 Rouche counting for rescaled models

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.peval_pder_pscale' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.peval_pder_pscale

/-- info: 'TDLean.Constructive.Cx.wF_scale' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wF_scale

/-- info: 'TDLean.Constructive.Cx.poly_count_sc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.poly_count_sc

/-- info: 'TDLean.Constructive.Cx.lowf_sc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lowf_sc

/-- info: 'TDLean.Constructive.Cx.rouche_count_sc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rouche_count_sc

/-- info: 'TDLean.Constructive.Cx.rouche_count_sc2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rouche_count_sc2

/-- info: 'TDLean.Constructive.Cx.wcount_cover' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wcount_cover

/-- info: 'TDLean.Constructive.Cx.ins_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ins_pos

/-- info: 'TDLean.Constructive.Cx.ins_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ins_mem

/-- info: 'TDLean.Constructive.Cx.insHead_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.insHead_mem

