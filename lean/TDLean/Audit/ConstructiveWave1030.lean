/-
  TDLean.Audit.ConstructiveWave1030 -- axiom guards for: the prime 2 is necessary and sufficient for Weil positivity on PWL(19/50) (prime2_nec_suff_1950); Move 13

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxWeilPrime1950

/-! ### W1030

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.hb3_1950' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hb3_1950

/-- info: 'TDLean.Constructive.Cx.lam_1950' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lam_1950

/-- info: 'TDLean.Constructive.Cx.full_semi_1950' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.full_semi_1950

/-- info: 'TDLean.Constructive.Cx.semi_pos_1950' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.semi_pos_1950

/-- info: 'TDLean.Constructive.Cx.prime2_nec_suff_1950' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.prime2_nec_suff_1950
