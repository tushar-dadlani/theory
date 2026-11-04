/-
  TDLean.Audit.ConstructiveWave700 -- axiom guards for: Turing's method at heights 200 and 235, the exact count 158
  and RH on Turing's rectangle up to height 200 (W700).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxTuring235

/-! ### `Cx.turing_235`, `Cx.count_exact_W200`, `Cx.rh_upto_200T` (W700)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.crit_closeG' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.crit_closeG

/-- info: 'TDLean.Constructive.Cx.theta235' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.theta235

/-- info: 'TDLean.Constructive.Cx.thChk235' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.thChk235

/-- info: 'TDLean.Constructive.Cx.thSum235' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.thSum235

/-- info: 'TDLean.Constructive.Cx.rT235_bd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rT235_bd

/-- info: 'TDLean.Constructive.Cx.apart_of_im_gapE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.apart_of_im_gapE

/-- info: 'TDLean.Constructive.Cx.condT2_all' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.condT2_all

/-- info: 'TDLean.Constructive.Cx.keyT2' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.keyT2

/-- info: 'TDLean.Constructive.Cx.qsumHT2' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qsumHT2

/-- info: 'TDLean.Constructive.Cx.zsT2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zsT2

/-- info: 'TDLean.Constructive.Cx.h0sT2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.h0sT2

/-- info: 'TDLean.Constructive.Cx.hapT2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hapT2

/-- info: 'TDLean.Constructive.Cx.sumHT2_lo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sumHT2_lo

/-- info: 'TDLean.Constructive.Cx.zeros_new_235' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeros_new_235

/-- info: 'TDLean.Constructive.Cx.zseg235' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zseg235

/-- info: 'TDLean.Constructive.Cx.zre1175' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zre1175

/-- info: 'TDLean.Constructive.Cx.re_zeta_seg_235' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.re_zeta_seg_235

/-- info: 'TDLean.Constructive.Cx.side235' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.side235

/-- info: 'TDLean.Constructive.Cx.far235' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.far235

/-- info: 'TDLean.Constructive.Cx.hinT2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hinT2

/-- info: 'TDLean.Constructive.Cx.hcT2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hcT2

/-- info: 'TDLean.Constructive.Cx.turing_235' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.turing_235

/-- info: 'TDLean.Constructive.Cx.rW200_bd' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rW200_bd

/-- info: 'TDLean.Constructive.Cx.lowW200' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lowW200

/-- info: 'TDLean.Constructive.Cx.hinW2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hinW2

/-- info: 'TDLean.Constructive.Cx.zsW2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zsW2

/-- info: 'TDLean.Constructive.Cx.count_exact_W200' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.count_exact_W200

/-- info: 'TDLean.Constructive.Cx.no_extra_zeroW2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.no_extra_zeroW2

/-- info: 'TDLean.Constructive.Cx.rh_upto_200T' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rh_upto_200T
