/-
  TDLean.Audit.ConstructiveWave928 -- axiom guards for: the half-translate weight and its digamma term (SH, gwPsi_SH); Move 10

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxSpecPsiH

/-! ### W928

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.SHL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.SHL

/-- info: 'TDLean.Constructive.Cx.SH' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.SH

/-- info: 'TDLean.Constructive.Cx.SHpos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.SHpos

/-- info: 'TDLean.Constructive.Cx.SHg0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.SHg0

/-- info: 'TDLean.Constructive.Cx.gwInt0_SH' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gwInt0_SH

/-- info: 'TDLean.Constructive.Cx.wEh' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wEh

/-- info: 'TDLean.Constructive.Cx.wc1H' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wc1H

/-- info: 'TDLean.Constructive.Cx.wc2H' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wc2H

/-- info: 'TDLean.Constructive.Cx.wc3H' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wc3H

/-- info: 'TDLean.Constructive.Cx.wc4H' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wc4H

/-- info: 'TDLean.Constructive.Cx.wDH' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wDH

/-- info: 'TDLean.Constructive.Cx.wf4H' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wf4H

/-- info: 'TDLean.Constructive.Cx.JrS_SH' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.JrS_SH

/-- info: 'TDLean.Constructive.Cx.wsF_realH' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wsF_realH

/-- info: 'TDLean.Constructive.Cx.gwsF_splitH' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gwsF_splitH

/-- info: 'TDLean.Constructive.Cx.wEh_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wEh_le

/-- info: 'TDLean.Constructive.Cx.eh_le1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.eh_le1

/-- info: 'TDLean.Constructive.Cx.wDH_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wDH_bd

/-- info: 'TDLean.Constructive.Cx.pdb4H_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pdb4H_alg

/-- info: 'TDLean.Constructive.Cx.db4SH' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.db4SH

/-- info: 'TDLean.Constructive.Cx.wGH' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wGH

/-- info: 'TDLean.Constructive.Cx.wGH_eqv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wGH_eqv

/-- info: 'TDLean.Constructive.Cx.wPsiRH' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wPsiRH

/-- info: 'TDLean.Constructive.Cx.wPsiRH_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wPsiRH_alg

/-- info: 'TDLean.Constructive.Cx.gwPsi_SH' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gwPsi_SH

/-- info: 'TDLean.Constructive.Cx.qp2' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qp2

/-- info: 'TDLean.Constructive.Cx.qp2_nn' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qp2_nn

/-- info: 'TDLean.Constructive.Cx.em1_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.em1_le

/-- info: 'TDLean.Constructive.Cx.eh_geo0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.eh_geo0

/-- info: 'TDLean.Constructive.Cx.tsQ2' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tsQ2

/-- info: 'TDLean.Constructive.Cx.tsQ2_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tsQ2_eq

/-- info: 'TDLean.Constructive.Cx.tsQ2_le' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tsQ2_le

/-- info: 'TDLean.Constructive.Cx.wDH_geo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wDH_geo

/-- info: 'TDLean.Constructive.Cx.gcTH' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gcTH

/-- info: 'TDLean.Constructive.Cx.wf4H_tb' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wf4H_tb

/-- info: 'TDLean.Constructive.Cx.tail_normH' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tail_normH

/-- info: 'TDLean.Constructive.Cx.gHk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gHk

/-- info: 'TDLean.Constructive.Cx.gHRs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gHRs

/-- info: 'TDLean.Constructive.Cx.dsum_re4H' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dsum_re4H

/-- info: 'TDLean.Constructive.Cx.wGH_near' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wGH_near

/-- info: 'TDLean.Constructive.Cx.gyh' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gyh

/-- info: 'TDLean.Constructive.Cx.eh_y' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.eh_y

/-- info: 'TDLean.Constructive.Cx.gHlo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gHlo

/-- info: 'TDLean.Constructive.Cx.gHhi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gHhi

/-- info: 'TDLean.Constructive.Cx.gHok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gHok

/-- info: 'TDLean.Constructive.Cx.gHchk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gHchk

/-- info: 'TDLean.Constructive.Cx.gHq_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gHq_alg

/-- info: 'TDLean.Constructive.Cx.gHok_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gHok_spec

/-- info: 'TDLean.Constructive.Cx.gHR_in' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gHR_in

/-- info: 'TDLean.Constructive.Cx.GHLq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.GHLq

/-- info: 'TDLean.Constructive.Cx.GHUq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.GHUq

/-- info: 'TDLean.Constructive.Cx.gHchk12' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gHchk12

/-- info: 'TDLean.Constructive.Cx.wGH_in' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wGH_in
