/-
  TDLean.Audit.ConstructiveWave850 -- axiom guards for: RH for the Ihara zeta of K₃,₃ and the Petersen graph, with spectra certified by walk counts (k33_rh, pet_rh); Move 9

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxIharaInst

/-! ### W850

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.gSuccL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gSuccL

/-- info: 'TDLean.Constructive.Cx.gOff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gOff

/-- info: 'TDLean.Constructive.Cx.gNB' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gNB

/-- info: 'TDLean.Constructive.Cx.k4_nb' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.k4_nb

/-- info: 'TDLean.Constructive.Cx.k4_trace' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.k4_trace

/-- info: 'TDLean.Constructive.Cx.zpProdL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zpProdL

/-- info: 'TDLean.Constructive.Cx.ii_lin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ii_lin

/-- info: 'TDLean.Constructive.Cx.ii_pairA' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ii_pairA

/-- info: 'TDLean.Constructive.Cx.ii_lins' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ii_lins

/-- info: 'TDLean.Constructive.Cx.ii_ram_int' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ii_ram_int

/-- info: 'TDLean.Constructive.Cx.ii_ram_ints' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ii_ram_ints

/-- info: 'TDLean.Constructive.Cx.qcPairs' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qcPairs

/-- info: 'TDLean.Constructive.Cx.ii_pairs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ii_pairs

/-- info: 'TDLean.Constructive.Cx.ii_ram_pairs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ii_ram_pairs

/-- info: 'TDLean.Constructive.Cx.gk33' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gk33

/-- info: 'TDLean.Constructive.Cx.k33P' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.k33P

/-- info: 'TDLean.Constructive.Cx.k33Triv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.k33Triv

/-- info: 'TDLean.Constructive.Cx.k33NT' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.k33NT

/-- info: 'TDLean.Constructive.Cx.k33_fac' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.k33_fac

/-- info: 'TDLean.Constructive.Cx.k33_cert' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.k33_cert

/-- info: 'TDLean.Constructive.Cx.k33_zeta' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.k33_zeta

/-- info: 'TDLean.Constructive.Cx.k33_spec' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.k33_spec

/-- info: 'TDLean.Constructive.Cx.k33_ram' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.k33_ram

/-- info: 'TDLean.Constructive.Cx.k33_rh' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.k33_rh

/-- info: 'TDLean.Constructive.Cx.gpet' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gpet

/-- info: 'TDLean.Constructive.Cx.petP' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.petP

/-- info: 'TDLean.Constructive.Cx.petTriv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.petTriv

/-- info: 'TDLean.Constructive.Cx.petNT' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.petNT

/-- info: 'TDLean.Constructive.Cx.pet_fac' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pet_fac

/-- info: 'TDLean.Constructive.Cx.pet_cert' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pet_cert

/-- info: 'TDLean.Constructive.Cx.pet_zeta' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pet_zeta

/-- info: 'TDLean.Constructive.Cx.pet_spec' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pet_spec

/-- info: 'TDLean.Constructive.Cx.pet_ram' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pet_ram

/-- info: 'TDLean.Constructive.Cx.pet_rh' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pet_rh
