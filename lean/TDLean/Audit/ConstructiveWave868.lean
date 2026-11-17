/-
  TDLean.Audit.ConstructiveWave868 -- axiom guards for: the right edge of the Weil contour integrates to the arithmetic side WArith (edgeF_int); Move 7 stage 3

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxWeilArith

/-! ### W868

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.edgeF' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.edgeF

/-- info: 'TDLean.Constructive.Cx.edgeG' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.edgeG

/-- info: 'TDLean.Constructive.Cx.ea_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ea_alg

/-- info: 'TDLean.Constructive.Cx.edgeF_pt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.edgeF_pt

/-- info: 'TDLean.Constructive.Cx.lam_loc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lam_loc

/-- info: 'TDLean.Constructive.Cx.lam_dec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lam_dec

/-- info: 'TDLean.Constructive.Cx.edgeG_loc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.edgeG_loc

/-- info: 'TDLean.Constructive.Cx.edgeG_dec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.edgeG_dec

/-- info: 'TDLean.Constructive.Cx.edgeF_loc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.edgeF_loc

/-- info: 'TDLean.Constructive.Cx.edgeF_dec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.edgeF_dec

/-- info: 'TDLean.Constructive.Cx.WArith' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.WArith

/-- info: 'TDLean.Constructive.Cx.wa_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wa_alg

/-- info: 'TDLean.Constructive.Cx.edgeF_int' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.edgeF_int
