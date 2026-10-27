/-
  TDLean.Audit.ConstructiveWave551 -- axiom guards for: W551: the mean square with Selberg's saving near the origin: abstract inner region, unweighted dyadic blocks (Selberg Fx6).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxDgen
import TDLean.Constructive.CxDinner

/-! ### W551: the mean square with Selberg's saving near the origin: abstract inner region, unweighted dyadic blocks (Selberg Fx6)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.blk_x0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.blk_x0

/-- info: 'TDLean.Constructive.Cx.pos_dyad_g' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pos_dyad_g

/-- info: 'TDLean.Constructive.Cx.inner_dyad' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.inner_dyad

/-- info: 'TDLean.Constructive.Cx.dyad_k_g' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dyad_k_g

/-- info: 'TDLean.Constructive.Cx.D_split_g' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.D_split_g

/-- info: 'TDLean.Constructive.Cx.D_mol_g' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.D_mol_g

/-- info: 'TDLean.Constructive.Cx.D_num_g' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.D_num_g

/-- info: 'TDLean.Constructive.Cx.inner_mol' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.inner_mol

