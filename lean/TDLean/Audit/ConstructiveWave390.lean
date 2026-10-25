/-
  TDLean.Audit.ConstructiveWave390 -- axiom guards for: Constructive ladder -- W390: the disk chain with the polynomial bound for zeta.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxZetaChain

/-! ### Constructive ladder -- W390: the disk chain with the polynomial bound for zeta

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.zeta_chain_gen' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta_chain_gen

/-- info: 'TDLean.Constructive.Cx.Gz_poly_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Gz_poly_bd

/-- info: 'TDLean.Constructive.Cx.zeta_chain_poly' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta_chain_poly

