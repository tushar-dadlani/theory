/-
  TDLean.Audit.ConstructiveWave389 -- axiom guards for: Constructive ladder -- W389: the disk chain for (s-1)zeta in a zero-free half-plane.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxRegLip
import TDLean.Constructive.CxZetaChain

/-! ### Constructive ladder -- W389: the disk chain for (s-1)zeta in a zero-free half-plane

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.reg_comb' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.reg_comb

/-- info: 'TDLean.Constructive.Cx.reg_diam' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.reg_diam

/-- info: 'TDLean.Constructive.Cx.reg_lip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.reg_lip

/-- info: 'TDLean.Constructive.Cx.clR_fix' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.clR_fix

/-- info: 'TDLean.Constructive.Cx.zeta1_hasDerivE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta1_hasDerivE

/-- info: 'TDLean.Constructive.Cx.Gz_der' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Gz_der

/-- info: 'TDLean.Constructive.Cx.zeta1_start' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta1_start

/-- info: 'TDLean.Constructive.Cx.zeta_chain_low' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta_chain_low

