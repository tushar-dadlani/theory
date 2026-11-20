/-
  TDLean.Audit.ConstructiveWave1099 -- axiom guards for: RH implies Weil positivity for every admissible weight nonnegative on the real line (grh_weil_nonneg); Move 16

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxGWRH

/-! ### W1099

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.GLinePos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.GLinePos

/-- info: 'TDLean.Constructive.Cx.gωT' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gωT

/-- info: 'TDLean.Constructive.Cx.gtfW_near' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gtfW_near

/-- info: 'TDLean.Constructive.Cx.gwindW_eqk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gwindW_eqk

/-- info: 'TDLean.Constructive.Cx.grh_read_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.grh_read_pos

/-- info: 'TDLean.Constructive.Cx.grh_windW_small' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.grh_windW_small

/-- info: 'TDLean.Constructive.Cx.grh_windW_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.grh_windW_pos

/-- info: 'TDLean.Constructive.Cx.gweil_nonneg_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gweil_nonneg_of

/-- info: 'TDLean.Constructive.Cx.grh_weil_nonneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.grh_weil_nonneg
