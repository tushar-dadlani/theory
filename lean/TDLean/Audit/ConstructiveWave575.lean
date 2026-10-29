/-
  TDLean.Audit.ConstructiveWave575 -- axiom guards for: W575: Backlund's condition at height 51.5 (Re zeta ≥ 1/2 on sigma in [1/2,2]).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxPhaseHalf515
import TDLean.Constructive.CxZetaSeg
import TDLean.Constructive.CxZetaSeg515
import TDLean.Constructive.CxZetaSeg515P0
import TDLean.Constructive.CxZetaSeg515P1
import TDLean.Constructive.CxZetaSeg515P10
import TDLean.Constructive.CxZetaSeg515P11
import TDLean.Constructive.CxZetaSeg515P12
import TDLean.Constructive.CxZetaSeg515P13
import TDLean.Constructive.CxZetaSeg515P14
import TDLean.Constructive.CxZetaSeg515P15
import TDLean.Constructive.CxZetaSeg515P16
import TDLean.Constructive.CxZetaSeg515P17
import TDLean.Constructive.CxZetaSeg515P18
import TDLean.Constructive.CxZetaSeg515P19
import TDLean.Constructive.CxZetaSeg515P2
import TDLean.Constructive.CxZetaSeg515P20
import TDLean.Constructive.CxZetaSeg515P21
import TDLean.Constructive.CxZetaSeg515P22
import TDLean.Constructive.CxZetaSeg515P23
import TDLean.Constructive.CxZetaSeg515P24
import TDLean.Constructive.CxZetaSeg515P25
import TDLean.Constructive.CxZetaSeg515P26
import TDLean.Constructive.CxZetaSeg515P27
import TDLean.Constructive.CxZetaSeg515P28
import TDLean.Constructive.CxZetaSeg515P29
import TDLean.Constructive.CxZetaSeg515P3
import TDLean.Constructive.CxZetaSeg515P30
import TDLean.Constructive.CxZetaSeg515P31
import TDLean.Constructive.CxZetaSeg515P32
import TDLean.Constructive.CxZetaSeg515P33
import TDLean.Constructive.CxZetaSeg515P34
import TDLean.Constructive.CxZetaSeg515P35
import TDLean.Constructive.CxZetaSeg515P36
import TDLean.Constructive.CxZetaSeg515P37
import TDLean.Constructive.CxZetaSeg515P38
import TDLean.Constructive.CxZetaSeg515P39
import TDLean.Constructive.CxZetaSeg515P4
import TDLean.Constructive.CxZetaSeg515P40
import TDLean.Constructive.CxZetaSeg515P5
import TDLean.Constructive.CxZetaSeg515P6
import TDLean.Constructive.CxZetaSeg515P7
import TDLean.Constructive.CxZetaSeg515P8
import TDLean.Constructive.CxZetaSeg515P9

/-! ### W575: Backlund's condition at height 51.5 (Re zeta ≥ 1/2 on sigma in [1/2,2])

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.td_mod2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.td_mod2

/-- info: 'TDLean.Constructive.Cx.td_spec2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.td_spec2

/-- info: 'TDLean.Constructive.Cx.tchk2_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tchk2_spec

/-- info: 'TDLean.Constructive.Cx.inZB_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.inZB_mul

/-- info: 'TDLean.Constructive.Cx.inZB_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.inZB_inv

/-- info: 'TDLean.Constructive.Cx.norm_pow_sub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.norm_pow_sub

/-- info: 'TDLean.Constructive.Cx.norm_emS_var' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.norm_emS_var

/-- info: 'TDLean.Constructive.Cx.norm_emS_le2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.norm_emS_le2

/-- info: 'TDLean.Constructive.Cx.tail_box_gen' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tail_box_gen

/-- info: 'TDLean.Constructive.Cx.zetaE_box2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zetaE_box2

/-- info: 'TDLean.Constructive.Cx.zseg_box' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zseg_box

/-- info: 'TDLean.Constructive.Cx.zseg_re_lo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zseg_re_lo

/-- info: 'TDLean.Constructive.Cx.piece515_0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.piece515_0

/-- info: 'TDLean.Constructive.Cx.piece515_1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.piece515_1

/-- info: 'TDLean.Constructive.Cx.piece515_2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.piece515_2

/-- info: 'TDLean.Constructive.Cx.piece515_3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.piece515_3

/-- info: 'TDLean.Constructive.Cx.piece515_4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.piece515_4

/-- info: 'TDLean.Constructive.Cx.piece515_5' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.piece515_5

/-- info: 'TDLean.Constructive.Cx.piece515_6' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.piece515_6

/-- info: 'TDLean.Constructive.Cx.piece515_7' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.piece515_7

/-- info: 'TDLean.Constructive.Cx.piece515_8' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.piece515_8

/-- info: 'TDLean.Constructive.Cx.piece515_9' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.piece515_9

/-- info: 'TDLean.Constructive.Cx.piece515_10' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.piece515_10

/-- info: 'TDLean.Constructive.Cx.piece515_11' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.piece515_11

/-- info: 'TDLean.Constructive.Cx.piece515_12' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.piece515_12

/-- info: 'TDLean.Constructive.Cx.piece515_13' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.piece515_13

/-- info: 'TDLean.Constructive.Cx.piece515_14' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.piece515_14

/-- info: 'TDLean.Constructive.Cx.piece515_15' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.piece515_15

/-- info: 'TDLean.Constructive.Cx.piece515_16' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.piece515_16

/-- info: 'TDLean.Constructive.Cx.piece515_17' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.piece515_17

/-- info: 'TDLean.Constructive.Cx.piece515_18' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.piece515_18

/-- info: 'TDLean.Constructive.Cx.piece515_19' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.piece515_19

/-- info: 'TDLean.Constructive.Cx.piece515_20' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.piece515_20

/-- info: 'TDLean.Constructive.Cx.piece515_21' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.piece515_21

/-- info: 'TDLean.Constructive.Cx.piece515_22' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.piece515_22

/-- info: 'TDLean.Constructive.Cx.piece515_23' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.piece515_23

/-- info: 'TDLean.Constructive.Cx.piece515_24' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.piece515_24

/-- info: 'TDLean.Constructive.Cx.piece515_25' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.piece515_25

/-- info: 'TDLean.Constructive.Cx.piece515_26' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.piece515_26

/-- info: 'TDLean.Constructive.Cx.piece515_27' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.piece515_27

/-- info: 'TDLean.Constructive.Cx.piece515_28' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.piece515_28

/-- info: 'TDLean.Constructive.Cx.piece515_29' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.piece515_29

/-- info: 'TDLean.Constructive.Cx.piece515_30' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.piece515_30

/-- info: 'TDLean.Constructive.Cx.piece515_31' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.piece515_31

/-- info: 'TDLean.Constructive.Cx.piece515_32' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.piece515_32

/-- info: 'TDLean.Constructive.Cx.piece515_33' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.piece515_33

/-- info: 'TDLean.Constructive.Cx.piece515_34' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.piece515_34

/-- info: 'TDLean.Constructive.Cx.piece515_35' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.piece515_35

/-- info: 'TDLean.Constructive.Cx.piece515_36' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.piece515_36

/-- info: 'TDLean.Constructive.Cx.piece515_37' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.piece515_37

/-- info: 'TDLean.Constructive.Cx.piece515_38' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.piece515_38

/-- info: 'TDLean.Constructive.Cx.piece515_39' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.piece515_39

/-- info: 'TDLean.Constructive.Cx.piece515_40' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.piece515_40

/-- info: 'TDLean.Constructive.Cx.re_zeta_seg_515' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.re_zeta_seg_515

/-- info: 'TDLean.Constructive.Cx.phase_half515' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.phase_half515

