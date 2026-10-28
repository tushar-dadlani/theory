/-
  TDLean.Audit.ConstructiveWave574 -- axiom guards for: W574: ten zeros on the critical line below 50.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxPhaseHalf14
import TDLean.Constructive.CxPhaseHalf15
import TDLean.Constructive.CxPhaseHalf21
import TDLean.Constructive.CxPhaseHalf22
import TDLean.Constructive.CxPhaseHalf25
import TDLean.Constructive.CxPhaseHalf26
import TDLean.Constructive.CxPhaseHalf32
import TDLean.Constructive.CxPhaseHalf33
import TDLean.Constructive.CxPhaseHalf37
import TDLean.Constructive.CxPhaseHalf38
import TDLean.Constructive.CxPhaseHalf40
import TDLean.Constructive.CxPhaseHalf41
import TDLean.Constructive.CxPhaseHalf43
import TDLean.Constructive.CxPhaseHalf44
import TDLean.Constructive.CxPhaseHalf47
import TDLean.Constructive.CxPhaseHalf485
import TDLean.Constructive.CxPhaseHalf49
import TDLean.Constructive.CxPhaseHalf50
import TDLean.Constructive.CxZSign
import TDLean.Constructive.CxZeroList50
import TDLean.Constructive.CxZetaHalf14
import TDLean.Constructive.CxZetaHalf15
import TDLean.Constructive.CxZetaHalf21
import TDLean.Constructive.CxZetaHalf22
import TDLean.Constructive.CxZetaHalf25
import TDLean.Constructive.CxZetaHalf26
import TDLean.Constructive.CxZetaHalf32
import TDLean.Constructive.CxZetaHalf33
import TDLean.Constructive.CxZetaHalf37
import TDLean.Constructive.CxZetaHalf38
import TDLean.Constructive.CxZetaHalf40
import TDLean.Constructive.CxZetaHalf41
import TDLean.Constructive.CxZetaHalf43
import TDLean.Constructive.CxZetaHalf44
import TDLean.Constructive.CxZetaHalf47
import TDLean.Constructive.CxZetaHalf485
import TDLean.Constructive.CxZetaHalf49
import TDLean.Constructive.CxZetaHalf50

/-! ### W574: ten zeros on the critical line below 50

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.cos_add_per' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cos_add_per

/-- info: 'TDLean.Constructive.Cx.sgY1_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sgY1_le

/-- info: 'TDLean.Constructive.Cx.xi14_nonneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xi14_nonneg

/-- info: 'TDLean.Constructive.Cx.xi15_nonpos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xi15_nonpos

/-- info: 'TDLean.Constructive.Cx.xi21_nonpos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xi21_nonpos

/-- info: 'TDLean.Constructive.Cx.xi33_nonpos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xi33_nonpos

/-- info: 'TDLean.Constructive.Cx.xi485_nonpos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xi485_nonpos

/-- info: 'TDLean.Constructive.Cx.xi50_nonneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xi50_nonneg

/-- info: 'TDLean.Constructive.Cx.zeta_zero_14_15' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta_zero_14_15

/-- info: 'TDLean.Constructive.Cx.zeta_zero_21_22' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta_zero_21_22

/-- info: 'TDLean.Constructive.Cx.zeta_zero_25_26' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta_zero_25_26

/-- info: 'TDLean.Constructive.Cx.zeta_zero_32_33' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta_zero_32_33

/-- info: 'TDLean.Constructive.Cx.zeta_zero_37_38' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta_zero_37_38

/-- info: 'TDLean.Constructive.Cx.zeta_zero_40_41' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta_zero_40_41

/-- info: 'TDLean.Constructive.Cx.zeta_zero_43_44' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta_zero_43_44

/-- info: 'TDLean.Constructive.Cx.zeta_zero_47_485' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta_zero_47_485

/-- info: 'TDLean.Constructive.Cx.zeta_zero_49_50' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta_zero_49_50

/-- info: 'TDLean.Constructive.Cx.ten_zeros_50' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ten_zeros_50

/-- info: 'TDLean.Constructive.Cx.zeta_half14' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta_half14

/-- info: 'TDLean.Constructive.Cx.phase_half14' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.phase_half14

/-- info: 'TDLean.Constructive.Cx.zeta_half15' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta_half15

/-- info: 'TDLean.Constructive.Cx.phase_half15' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.phase_half15

/-- info: 'TDLean.Constructive.Cx.zeta_half21' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta_half21

/-- info: 'TDLean.Constructive.Cx.phase_half21' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.phase_half21

/-- info: 'TDLean.Constructive.Cx.zeta_half22' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta_half22

/-- info: 'TDLean.Constructive.Cx.phase_half22' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.phase_half22

/-- info: 'TDLean.Constructive.Cx.zeta_half25' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta_half25

/-- info: 'TDLean.Constructive.Cx.phase_half25' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.phase_half25

/-- info: 'TDLean.Constructive.Cx.zeta_half26' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta_half26

/-- info: 'TDLean.Constructive.Cx.phase_half26' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.phase_half26

/-- info: 'TDLean.Constructive.Cx.zeta_half32' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta_half32

/-- info: 'TDLean.Constructive.Cx.phase_half32' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.phase_half32

/-- info: 'TDLean.Constructive.Cx.zeta_half33' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta_half33

/-- info: 'TDLean.Constructive.Cx.phase_half33' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.phase_half33

/-- info: 'TDLean.Constructive.Cx.zeta_half37' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta_half37

/-- info: 'TDLean.Constructive.Cx.phase_half37' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.phase_half37

/-- info: 'TDLean.Constructive.Cx.zeta_half38' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta_half38

/-- info: 'TDLean.Constructive.Cx.phase_half38' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.phase_half38

/-- info: 'TDLean.Constructive.Cx.zeta_half40' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta_half40

/-- info: 'TDLean.Constructive.Cx.phase_half40' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.phase_half40

/-- info: 'TDLean.Constructive.Cx.zeta_half41' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta_half41

/-- info: 'TDLean.Constructive.Cx.phase_half41' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.phase_half41

/-- info: 'TDLean.Constructive.Cx.zeta_half43' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta_half43

/-- info: 'TDLean.Constructive.Cx.phase_half43' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.phase_half43

/-- info: 'TDLean.Constructive.Cx.zeta_half44' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta_half44

/-- info: 'TDLean.Constructive.Cx.phase_half44' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.phase_half44

/-- info: 'TDLean.Constructive.Cx.zeta_half47' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta_half47

/-- info: 'TDLean.Constructive.Cx.phase_half47' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.phase_half47

/-- info: 'TDLean.Constructive.Cx.zeta_half485' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta_half485

/-- info: 'TDLean.Constructive.Cx.phase_half485' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.phase_half485

/-- info: 'TDLean.Constructive.Cx.zeta_half49' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta_half49

/-- info: 'TDLean.Constructive.Cx.phase_half49' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.phase_half49

/-- info: 'TDLean.Constructive.Cx.zeta_half50' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta_half50

/-- info: 'TDLean.Constructive.Cx.phase_half50' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.phase_half50

