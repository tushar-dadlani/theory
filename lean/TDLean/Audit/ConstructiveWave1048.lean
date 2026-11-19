/-
  TDLean.Audit.ConstructiveWave1048 -- axiom guards for: the reciprocal identity along partial sums (lz_one); Move 14

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxLiZero

/-! ### W1048

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.lz_esum_congrEq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lz_esum_congrEq

/-- info: 'TDLean.Constructive.Cx.lz_tri' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lz_tri

/-- info: 'TDLean.Constructive.Cx.lz_term' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lz_term

/-- info: 'TDLean.Constructive.Cx.lz_prod' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lz_prod

/-- info: 'TDLean.Constructive.Cx.lz_delta' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lz_delta

/-- info: 'TDLean.Constructive.Cx.lzPhi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lzPhi

/-- info: 'TDLean.Constructive.Cx.lz_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lz_one

/-- info: 'TDLean.Constructive.Cx.lzT' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lzT

/-- info: 'TDLean.Constructive.Cx.lz_bern' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lz_bern
