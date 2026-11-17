/-
  TDLean.Audit.ConstructiveWave899 -- axiom guards for: each term of the digamma series in closed form (wsF_val); Move 10, stage C

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxPsiJk

/-! ### W899

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.gAk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gAk

/-- info: 'TDLean.Constructive.Cx.combA' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.combA

/-- info: 'TDLean.Constructive.Cx.eIm_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.eIm_zero

/-- info: 'TDLean.Constructive.Cx.pk_comm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pk_comm

/-- info: 'TDLean.Constructive.Cx.gA_dist' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gA_dist

/-- info: 'TDLean.Constructive.Cx.gA_point' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gA_point

/-- info: 'TDLean.Constructive.Cx.hu00' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hu00

/-- info: 'TDLean.Constructive.Cx.gA_loc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gA_loc

/-- info: 'TDLean.Constructive.Cx.gA_dec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gA_dec

/-- info: 'TDLean.Constructive.Cx.VAk_resp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.VAk_resp

/-- info: 'TDLean.Constructive.Cx.gA_fin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gA_fin

/-- info: 'TDLean.Constructive.Cx.gA_int' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gA_int

/-- info: 'TDLean.Constructive.Cx.cI2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cI2

/-- info: 'TDLean.Constructive.Cx.rk_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rk_alg

/-- info: 'TDLean.Constructive.Cx.inv_eqA' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.inv_eqA

/-- info: 'TDLean.Constructive.Cx.wsF_alg2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wsF_alg2

/-- info: 'TDLean.Constructive.Cx.wsF_pt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wsF_pt

/-- info: 'TDLean.Constructive.Cx.wsF_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wsF_alg

/-- info: 'TDLean.Constructive.Cx.wsF_val' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wsF_val
