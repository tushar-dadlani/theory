/-
  TDLean.Audit.ConstructiveWave952 -- axiom guards for: a faster certificate checker by blocks, angle addition and grouping, proved sound (PyCert, pyCertChk, py_cert_sound); Move 11

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxPhiFast

/-! ### W952

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.pyLin' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pyLin

/-- info: 'TDLean.Constructive.Cx.py_lin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.py_lin

/-- info: 'TDLean.Constructive.Cx.qmulLo' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qmulLo

/-- info: 'TDLean.Constructive.Cx.qmulHi' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qmulHi

/-- info: 'TDLean.Constructive.Cx.py_dnn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.py_dnn

/-- info: 'TDLean.Constructive.Cx.py_mulLo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.py_mulLo

/-- info: 'TDLean.Constructive.Cx.py_negb' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.py_negb

/-- info: 'TDLean.Constructive.Cx.py_negb'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.py_negb'

/-- info: 'TDLean.Constructive.Cx.py_mulHi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.py_mulHi

/-- info: 'TDLean.Constructive.Cx.pyCL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pyCL

/-- info: 'TDLean.Constructive.Cx.pyCH' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pyCH

/-- info: 'TDLean.Constructive.Cx.pySL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pySL

/-- info: 'TDLean.Constructive.Cx.pySH' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pySH

/-- info: 'TDLean.Constructive.Cx.py_addR' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.py_addR

/-- info: 'TDLean.Constructive.Cx.py_addR'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.py_addR'

/-- info: 'TDLean.Constructive.Cx.py_addtrig' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.py_addtrig

/-- info: 'TDLean.Constructive.Cx.pyWt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pyWt

/-- info: 'TDLean.Constructive.Cx.py_ws_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.py_ws_split

/-- info: 'TDLean.Constructive.Cx.py_ws_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.py_ws_eq

/-- info: 'TDLean.Constructive.Cx.pyWtLB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pyWtLB

/-- info: 'TDLean.Constructive.Cx.pyWtOK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pyWtOK

/-- info: 'TDLean.Constructive.Cx.py_wt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.py_wt

/-- info: 'TDLean.Constructive.Cx.py_lip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.py_lip

/-- info: 'TDLean.Constructive.Cx.pyXA' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pyXA

/-- info: 'TDLean.Constructive.Cx.pyXB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pyXB

/-- info: 'TDLean.Constructive.Cx.py_xs_grp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.py_xs_grp

/-- info: 'TDLean.Constructive.Cx.pyLinU' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pyLinU

/-- info: 'TDLean.Constructive.Cx.py_linU' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.py_linU

/-- info: 'TDLean.Constructive.Cx.pyXAlo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pyXAlo

/-- info: 'TDLean.Constructive.Cx.pyXAhi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pyXAhi

/-- info: 'TDLean.Constructive.Cx.pyXBlo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pyXBlo

/-- info: 'TDLean.Constructive.Cx.pyXBhi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pyXBhi

/-- info: 'TDLean.Constructive.Cx.py_xab' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.py_xab

/-- info: 'TDLean.Constructive.Cx.pyAlo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pyAlo

/-- info: 'TDLean.Constructive.Cx.pyAhi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pyAhi

/-- info: 'TDLean.Constructive.Cx.pyBlo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pyBlo

/-- info: 'TDLean.Constructive.Cx.pyBhi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pyBhi

/-- info: 'TDLean.Constructive.Cx.py_m2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.py_m2

/-- info: 'TDLean.Constructive.Cx.py_m2'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.py_m2'

/-- info: 'TDLean.Constructive.Cx.py_AB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.py_AB

/-- info: 'TDLean.Constructive.Cx.PyPar' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.PyPar

/-- info: 'TDLean.Constructive.Cx.pyGoodB' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pyGoodB

/-- info: 'TDLean.Constructive.Cx.pyBcL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pyBcL

/-- info: 'TDLean.Constructive.Cx.pyBcH' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pyBcH

/-- info: 'TDLean.Constructive.Cx.pyBsL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pyBsL

/-- info: 'TDLean.Constructive.Cx.pyBsH' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pyBsH

/-- info: 'TDLean.Constructive.Cx.pyR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pyR

/-- info: 'TDLean.Constructive.Cx.pyrcL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pyrcL

/-- info: 'TDLean.Constructive.Cx.pyrcH' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pyrcH

/-- info: 'TDLean.Constructive.Cx.pyrsL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pyrsL

/-- info: 'TDLean.Constructive.Cx.pyrsH' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pyrsH

/-- info: 'TDLean.Constructive.Cx.pyC0L' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pyC0L

/-- info: 'TDLean.Constructive.Cx.pyC0H' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pyC0H

/-- info: 'TDLean.Constructive.Cx.pyS0L' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pyS0L

/-- info: 'TDLean.Constructive.Cx.pyS0H' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pyS0H

/-- info: 'TDLean.Constructive.Cx.pyCLi' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pyCLi

/-- info: 'TDLean.Constructive.Cx.pyCHi' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pyCHi

/-- info: 'TDLean.Constructive.Cx.pySLi' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pySLi

/-- info: 'TDLean.Constructive.Cx.pySHi' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pySHi

/-- info: 'TDLean.Constructive.Cx.pyLBI' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pyLBI

/-- info: 'TDLean.Constructive.Cx.pyChkI' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pyChkI

/-- info: 'TDLean.Constructive.Cx.py_eTadj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.py_eTadj

/-- info: 'TDLean.Constructive.Cx.py_eTadj'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.py_eTadj'

/-- info: 'TDLean.Constructive.Cx.py_blk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.py_blk

/-- info: 'TDLean.Constructive.Cx.py_int' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.py_int

/-- info: 'TDLean.Constructive.Cx.pyChkL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pyChkL

/-- info: 'TDLean.Constructive.Cx.pyTB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pyTB

/-- info: 'TDLean.Constructive.Cx.pyChkB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pyChkB

/-- info: 'TDLean.Constructive.Cx.py_chkL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.py_chkL

/-- info: 'TDLean.Constructive.Cx.py_block' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.py_block

/-- info: 'TDLean.Constructive.Cx.pyChkC' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pyChkC

/-- info: 'TDLean.Constructive.Cx.pyEnd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pyEnd

/-- info: 'TDLean.Constructive.Cx.py_cov' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.py_cov

/-- info: 'TDLean.Constructive.Cx.py_chkC_cons' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.py_chkC_cons

/-- info: 'TDLean.Constructive.Cx.py_all' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.py_all

/-- info: 'TDLean.Constructive.Cx.PyCert' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.PyCert

/-- info: 'TDLean.Constructive.Cx.pyCertChk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pyCertChk

/-- info: 'TDLean.Constructive.Cx.py_cert_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.py_cert_sound

/-- info: 'TDLean.Constructive.Cx.py_cert_eps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.py_cert_eps
