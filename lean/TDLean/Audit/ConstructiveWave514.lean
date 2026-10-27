/-
  TDLean.Audit.ConstructiveWave514 -- axiom guards for: Selberg D14 — one pair of pairs of the kernel.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxPairPP

/-! ### Selberg D14 — one pair of pairs of the kernel

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.pp_pt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pp_pt

/-- info: 'TDLean.Constructive.Cx.dsum2_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dsum2_split

/-- info: 'TDLean.Constructive.Cx.pp_int_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pp_int_bd

