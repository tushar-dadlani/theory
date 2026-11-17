/-
  TDLean.Audit.ConstructiveWave848 -- axiom guards for: quadratic-irrational eigenvalues and C₅: RH for its Ihara zeta (qc_pair, qc_ram, c5_rh); Move 9

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxIharaQCert

/-! ### W848

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.qcQuart' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qcQuart

/-- info: 'TDLean.Constructive.Cx.qc_I1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qc_I1

/-- info: 'TDLean.Constructive.Cx.qc_pair' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qc_pair

/-- info: 'TDLean.Constructive.Cx.qc_sq_core' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qc_sq_core

/-- info: 'TDLean.Constructive.Cx.qc_sq_leR' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qc_sq_leR

/-- info: 'TDLean.Constructive.Cx.qc_sq_leL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qc_sq_leL

/-- info: 'TDLean.Constructive.Cx.qc_sq_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qc_sq_bd

/-- info: 'TDLean.Constructive.Cx.qc_ram' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qc_ram

/-- info: 'TDLean.Constructive.Cx.gC5' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gC5

/-- info: 'TDLean.Constructive.Cx.c5_char' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.c5_char

/-- info: 'TDLean.Constructive.Cx.c5_ib' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.c5_ib

/-- info: 'TDLean.Constructive.Cx.c5_bass' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.c5_bass

/-- info: 'TDLean.Constructive.Cx.c5_split' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.c5_split

/-- info: 'TDLean.Constructive.Cx.c5_closed' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.c5_closed

/-- info: 'TDLean.Constructive.Cx.c5_D' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.c5_D

/-- info: 'TDLean.Constructive.Cx.c5d' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.c5d

/-- info: 'TDLean.Constructive.Cx.c5Lams' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.c5Lams

/-- info: 'TDLean.Constructive.Cx.c5_A' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.c5_A

/-- info: 'TDLean.Constructive.Cx.c5_nt_eval' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.c5_nt_eval

/-- info: 'TDLean.Constructive.Cx.c5_ram' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.c5_ram

/-- info: 'TDLean.Constructive.Cx.c5_rh' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.c5_rh
