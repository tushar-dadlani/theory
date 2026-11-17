/-
  TDLean.Audit.ConstructiveWave896 -- axiom guards for: line data for e^{imz}K⁴K_a (lineA_loc, lineA_tdecay); Move 10, stage C

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxPsiLineA

/-! ### W896

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.pyk' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pyk

/-- info: 'TDLean.Constructive.Cx.pkB' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pkB

/-- info: 'TDLean.Constructive.Cx.pyk_abs' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pyk_abs

/-- info: 'TDLean.Constructive.Cx.KAk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.KAk

/-- info: 'TDLean.Constructive.Cx.PsA' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.PsA

/-- info: 'TDLean.Constructive.Cx.lineA' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lineA

/-- info: 'TDLean.Constructive.Cx.psA_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psA_split

/-- info: 'TDLean.Constructive.Cx.pq_half' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pq_half

/-- info: 'TDLean.Constructive.Cx.pq_four' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pq_four

/-- info: 'TDLean.Constructive.Cx.KA_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.KA_bd

/-- info: 'TDLean.Constructive.Cx.pbox_sh' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pbox_sh

/-- info: 'TDLean.Constructive.Cx.psA_ucs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psA_ucs

/-- info: 'TDLean.Constructive.Cx.lineA_loc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lineA_loc

/-- info: 'TDLean.Constructive.Cx.td_mul4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.td_mul4

/-- info: 'TDLean.Constructive.Cx.lineA_tdecay' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lineA_tdecay

/-- info: 'TDLean.Constructive.Cx.pk_up' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pk_up

/-- info: 'TDLean.Constructive.Cx.pk_dn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pk_dn

/-- info: 'TDLean.Constructive.Cx.pk_dn0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pk_dn0

/-- info: 'TDLean.Constructive.Cx.farA_up' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.farA_up

/-- info: 'TDLean.Constructive.Cx.farA_dn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.farA_dn

/-- info: 'TDLean.Constructive.Cx.far0_up' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.far0_up

/-- info: 'TDLean.Constructive.Cx.far0_dn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.far0_dn
