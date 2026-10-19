/-
  TDLean.Audit.ConstructiveWave150 -- axiom guards for: Constructive ladder --
  Riemann's ξ: entire, symmetric, and ζ on the strip.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxXi

/-- info: 'TDLean.Constructive.Cx.xi_sym_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xi_sym_alg

/-- info: 'TDLean.Constructive.Cx.xi_pol_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xi_pol_alg

/-- info: 'TDLean.Constructive.Cx.ldist_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ldist_alg

/-- info: 'TDLean.Constructive.Cx.Lz_respects' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Lz_respects

/-- info: 'TDLean.Constructive.Cx.Lz_symm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Lz_symm

/-- info: 'TDLean.Constructive.Cx.Xi_respects' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Xi_respects

/-- info: 'TDLean.Constructive.Cx.Xi_symm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Xi_symm

/-- info: 'TDLean.Constructive.Cx.Xi_holo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Xi_holo

/-- info: 'TDLean.Constructive.Cx.Xi_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Xi_zero

/-- info: 'TDLean.Constructive.Cx.Xi_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Xi_eq

/-- info: 'TDLean.Constructive.Cx.Xi_strip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Xi_strip

/-- info: 'TDLean.Constructive.Cx.Lz' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Lz

/-- info: 'TDLean.Constructive.Cx.Xi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Xi
