/-
  TDLean.Audit.ConstructiveWave843 -- axiom guards for: the Ihara zeta in spectral form, trivial poles, RH ⇔ Ramanujan factorwise and the σ-ladder (ihara_rh_iff_ram, ihara_sig_iff); Move 9

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxIharaZeta

/-! ### W843

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.ihPw' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ihPw

/-- info: 'TDLean.Constructive.Cx.ihProd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ihProd

/-- info: 'TDLean.Constructive.Cx.ihTP' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ihTP

/-- info: 'TDLean.Constructive.Cx.ihTN' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ihTN

/-- info: 'TDLean.Constructive.Cx.ihZinv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ihZinv

/-- info: 'TDLean.Constructive.Cx.ih_tp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ih_tp

/-- info: 'TDLean.Constructive.Cx.ih_tn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ih_tn

/-- info: 'TDLean.Constructive.Cx.ih_mul0r' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ih_mul0r

/-- info: 'TDLean.Constructive.Cx.ih_mul0l' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ih_mul0l

/-- info: 'TDLean.Constructive.Cx.ihProd_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ihProd_zero

/-- info: 'TDLean.Constructive.Cx.ihZinv_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ihZinv_zero

/-- info: 'TDLean.Constructive.Cx.IharaRH' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.IharaRH

/-- info: 'TDLean.Constructive.Cx.IharaRHz' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.IharaRHz

/-- info: 'TDLean.Constructive.Cx.IharaRam' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.IharaRam

/-- info: 'TDLean.Constructive.Cx.ihara_rh_iff_ram' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ihara_rh_iff_ram

/-- info: 'TDLean.Constructive.Cx.ihara_rhz_ram' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ihara_rhz_ram

/-- info: 'TDLean.Constructive.Cx.IharaSig' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.IharaSig

/-- info: 'TDLean.Constructive.Cx.IharaRamS' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.IharaRamS

/-- info: 'TDLean.Constructive.Cx.ihara_sig_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ihara_sig_iff

/-- info: 'TDLean.Constructive.Cx.ihara_sig_half' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ihara_sig_half
