/-
  TDLean.Audit.ConstructiveWave920 -- axiom guards for: Weil s functional at the cross weight certified (gWArith_S1, WFam1_in); Move 10

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxWeilFam1

/-! ### W920

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.hj' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hj

/-- info: 'TDLean.Constructive.Cx.ePj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ePj

/-- info: 'TDLean.Constructive.Cx.eMj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.eMj

/-- info: 'TDLean.Constructive.Cx.ePj_in' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ePj_in

/-- info: 'TDLean.Constructive.Cx.eMj_in' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.eMj_in

/-- info: 'TDLean.Constructive.Cx.eP1c' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.eP1c

/-- info: 'TDLean.Constructive.Cx.eP2c' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.eP2c

/-- info: 'TDLean.Constructive.Cx.eP3c' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.eP3c

/-- info: 'TDLean.Constructive.Cx.eM1c' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.eM1c

/-- info: 'TDLean.Constructive.Cx.eM2c' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.eM2c

/-- info: 'TDLean.Constructive.Cx.eM3c' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.eM3c

/-- info: 'TDLean.Constructive.Cx.c0q1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.c0q1

/-- info: 'TDLean.Constructive.Cx.chPI' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.chPI

/-- info: 'TDLean.Constructive.Cx.chMI' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.chMI

/-- info: 'TDLean.Constructive.Cx.chP_in' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.chP_in

/-- info: 'TDLean.Constructive.Cx.chM_in' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.chM_in

/-- info: 'TDLean.Constructive.Cx.polR1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.polR1

/-- info: 'TDLean.Constructive.Cx.polI1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.polI1

/-- info: 'TDLean.Constructive.Cx.pole1_in' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pole1_in

/-- info: 'TDLean.Constructive.Cx.logR1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.logR1

/-- info: 'TDLean.Constructive.Cx.logI1' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.logI1

/-- info: 'TDLean.Constructive.Cx.log1_in' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.log1_in

/-- info: 'TDLean.Constructive.Cx.gwLogPi_S1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gwLogPi_S1

/-- info: 'TDLean.Constructive.Cx.digSI' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.digSI

/-- info: 'TDLean.Constructive.Cx.gamI' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gamI

/-- info: 'TDLean.Constructive.Cx.h2I' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.h2I

/-- info: 'TDLean.Constructive.Cx.h1I' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.h1I

/-- info: 'TDLean.Constructive.Cx.psiI1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psiI1

/-- info: 'TDLean.Constructive.Cx.psi1_in' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psi1_in

/-- info: 'TDLean.Constructive.Cx.W1r' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.W1r

/-- info: 'TDLean.Constructive.Cx.gWArith_S1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gWArith_S1

/-- info: 'TDLean.Constructive.Cx.W1I' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.W1I

/-- info: 'TDLean.Constructive.Cx.W1r_in' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.W1r_in

/-- info: 'TDLean.Constructive.Cx.wFL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wFL

/-- info: 'TDLean.Constructive.Cx.wFU' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wFU

/-- info: 'TDLean.Constructive.Cx.W1I_lo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.W1I_lo

/-- info: 'TDLean.Constructive.Cx.W1I_hi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.W1I_hi

/-- info: 'TDLean.Constructive.Cx.WFam1_in' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.WFam1_in
