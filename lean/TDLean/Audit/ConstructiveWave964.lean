/-
  TDLean.Audit.ConstructiveWave964 -- axiom guards for: checker generation 3: oscillatory pairs and period-reduced block starts, proved sound (PzCert, pz_cert_sound); Move 11

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxPhiG3

/-! ### W964

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.pzSqL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pzSqL

/-- info: 'TDLean.Constructive.Cx.pzMx' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pzMx

/-- info: 'TDLean.Constructive.Cx.pzSqH' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pzSqH

/-- info: 'TDLean.Constructive.Cx.pz_ofQsub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pz_ofQsub

/-- info: 'TDLean.Constructive.Cx.pz_sqL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pz_sqL

/-- info: 'TDLean.Constructive.Cx.pz_mx' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pz_mx

/-- info: 'TDLean.Constructive.Cx.pz_sqH' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pz_sqH

/-- info: 'TDLean.Constructive.Cx.pzWOK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pzWOK

/-- info: 'TDLean.Constructive.Cx.pz_wenc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pz_wenc

/-- info: 'TDLean.Constructive.Cx.pzABq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pzABq

/-- info: 'TDLean.Constructive.Cx.pz_ABq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pz_ABq

/-- info: 'TDLean.Constructive.Cx.pzYe' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pzYe

/-- info: 'TDLean.Constructive.Cx.pzYsE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pzYsE

/-- info: 'TDLean.Constructive.Cx.pzYsOK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pzYsOK

/-- info: 'TDLean.Constructive.Cx.pz_sq0' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pz_sq0

/-- info: 'TDLean.Constructive.Cx.pz_q4' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pz_q4

/-- info: 'TDLean.Constructive.Cx.pz_ys' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pz_ys

/-- info: 'TDLean.Constructive.Cx.pzLB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pzLB

/-- info: 'TDLean.Constructive.Cx.pzOK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pzOK

/-- info: 'TDLean.Constructive.Cx.pz_core' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pz_core

/-- info: 'TDLean.Constructive.Cx.pzKb' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pzKb

/-- info: 'TDLean.Constructive.Cx.pzY1' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pzY1

/-- info: 'TDLean.Constructive.Cx.pzY2' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pzY2

/-- info: 'TDLean.Constructive.Cx.PzB' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.PzB

/-- info: 'TDLean.Constructive.Cx.pzBlk' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pzBlk

/-- info: 'TDLean.Constructive.Cx.pzBOK' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pzBOK

/-- info: 'TDLean.Constructive.Cx.pz_blk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pz_blk

/-- info: 'TDLean.Constructive.Cx.pzC0L' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pzC0L

/-- info: 'TDLean.Constructive.Cx.pzC0H' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pzC0H

/-- info: 'TDLean.Constructive.Cx.pzS0L' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pzS0L

/-- info: 'TDLean.Constructive.Cx.pzS0H' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pzS0H

/-- info: 'TDLean.Constructive.Cx.pzLBI' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pzLBI

/-- info: 'TDLean.Constructive.Cx.pzChkI' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pzChkI

/-- info: 'TDLean.Constructive.Cx.pz_int' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pz_int

/-- info: 'TDLean.Constructive.Cx.pzChkL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pzChkL

/-- info: 'TDLean.Constructive.Cx.pzChkB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pzChkB

/-- info: 'TDLean.Constructive.Cx.pz_chkL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pz_chkL

/-- info: 'TDLean.Constructive.Cx.pz_block' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pz_block

/-- info: 'TDLean.Constructive.Cx.pzChkC' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pzChkC

/-- info: 'TDLean.Constructive.Cx.pz_cov' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pz_cov

/-- info: 'TDLean.Constructive.Cx.pz_chkC_cons' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pz_chkC_cons

/-- info: 'TDLean.Constructive.Cx.pzChk0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pzChk0

/-- info: 'TDLean.Constructive.Cx.pz_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pz_zero

/-- info: 'TDLean.Constructive.Cx.pzRk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pzRk

/-- info: 'TDLean.Constructive.Cx.pzRkOK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pzRkOK

/-- info: 'TDLean.Constructive.Cx.pz_tk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pz_tk

/-- info: 'TDLean.Constructive.Cx.pzYT' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pzYT

/-- info: 'TDLean.Constructive.Cx.pzYTOK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pzYTOK

/-- info: 'TDLean.Constructive.Cx.pz_yt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pz_yt

/-- info: 'TDLean.Constructive.Cx.pzDT' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pzDT

/-- info: 'TDLean.Constructive.Cx.pzTailOK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pzTailOK

/-- info: 'TDLean.Constructive.Cx.pz_tail' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pz_tail

/-- info: 'TDLean.Constructive.Cx.pz_all' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pz_all

/-- info: 'TDLean.Constructive.Cx.PzCert' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.PzCert

/-- info: 'TDLean.Constructive.Cx.pzCertChk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pzCertChk

/-- info: 'TDLean.Constructive.Cx.pz_cert_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pz_cert_sound

/-- info: 'TDLean.Constructive.Cx.pz_cert_eps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pz_cert_eps

/-- info: 'TDLean.Constructive.Cx.pz_certChk_mk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pz_certChk_mk
