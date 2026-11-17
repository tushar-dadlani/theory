/-
  TDLean.Audit.ConstructiveWave875 -- axiom guards for: weighted residues at exact polynomial roots, repeated roots allowed (hres_list, poly_wres); Move 7 stage 4

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxWeilRHRes

/-! ### W875

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.HIn' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.HIn

/-- info: 'TDLean.Constructive.Cx.hIns' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hIns

/-- info: 'TDLean.Constructive.Cx.hsumL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hsumL

/-- info: 'TDLean.Constructive.Cx.hIns_mem' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hIns_mem

/-- info: 'TDLean.Constructive.Cx.wE_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wE_mono

/-- info: 'TDLean.Constructive.Cx.wE_le_wE2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wE_le_wE2

/-- info: 'TDLean.Constructive.Cx.hin_in' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hin_in

/-- info: 'TDLean.Constructive.Cx.hIns_in' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hIns_in

/-- info: 'TDLean.Constructive.Cx.hq_eps' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hq_eps

/-- info: 'TDLean.Constructive.Cx.hq_he' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hq_he

/-- info: 'TDLean.Constructive.Cx.hq_near' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hq_near

/-- info: 'TDLean.Constructive.Cx.hq_edge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hq_edge

/-- info: 'TDLean.Constructive.Cx.hres_pt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hres_pt

/-- info: 'TDLean.Constructive.Cx.hres_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hres_bd

/-- info: 'TDLean.Constructive.Cx.hHr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hHr

/-- info: 'TDLean.Constructive.Cx.hres_in' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hres_in

/-- info: 'TDLean.Constructive.Cx.hres_out' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hres_out

/-- info: 'TDLean.Constructive.Cx.hwkn_ucs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hwkn_ucs

/-- info: 'TDLean.Constructive.Cx.hmul_zero_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hmul_zero_alg

/-- info: 'TDLean.Constructive.Cx.hws_ucs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hws_ucs

/-- info: 'TDLean.Constructive.Cx.hc2_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hc2_alg

/-- info: 'TDLean.Constructive.Cx.hc0_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hc0_alg

/-- info: 'TDLean.Constructive.Cx.hres_list' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hres_list

/-- info: 'TDLean.Constructive.Cx.hsumL_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hsumL_one

/-- info: 'TDLean.Constructive.Cx.hres_count' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hres_count

/-- info: 'TDLean.Constructive.Cx.root_norm_sep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.root_norm_sep

/-- info: 'TDLean.Constructive.Cx.poly_wres' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.poly_wres
