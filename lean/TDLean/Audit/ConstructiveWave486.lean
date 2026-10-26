/-
  TDLean.Audit.ConstructiveWave486 -- axiom guards for: A6d (Selberg): local double sums, W_ρ multiplicative bound.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxLocBd

/-! ### A6d (Selberg): local double sums, W_ρ multiplicative bound

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.loc_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.loc_one

/-- info: 'TDLean.Constructive.Cx.loc_ge2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.loc_ge2

/-- info: 'TDLean.Constructive.Cx.loc_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.loc_bd

/-- info: 'TDLean.Constructive.Cx.loc2_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.loc2_eq

/-- info: 'TDLean.Constructive.Cx.loc_prod' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.loc_prod

/-- info: 'TDLean.Constructive.Cx.W_le_loc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.W_le_loc

