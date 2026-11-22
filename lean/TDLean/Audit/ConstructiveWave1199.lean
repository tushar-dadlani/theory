/-
  TDLean.Audit.ConstructiveWave1199 -- axiom guards for: Davenport–Heilbronn control: CxDHNeg; Move 19 (a function known to violate its own RH; says nothing about ζ)

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxDHNeg

/-! ### W1199

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.dhF' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhF

/-- info: 'TDLean.Constructive.Cx.dhTq_in' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhTq_in

/-- info: 'TDLean.Constructive.Cx.dhRowsOK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhRowsOK

/-- info: 'TDLean.Constructive.Cx.dhRowsI' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhRowsI

/-- info: 'TDLean.Constructive.Cx.dhRows_in' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhRows_in

/-- info: 'TDLean.Constructive.Cx.dhR_0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhR_0

/-- info: 'TDLean.Constructive.Cx.dhR_1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhR_1

/-- info: 'TDLean.Constructive.Cx.dhR_2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhR_2

/-- info: 'TDLean.Constructive.Cx.dhR_3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhR_3

/-- info: 'TDLean.Constructive.Cx.dhR_4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhR_4

/-- info: 'TDLean.Constructive.Cx.dhR_5' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhR_5

/-- info: 'TDLean.Constructive.Cx.dhR_6' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhR_6

/-- info: 'TDLean.Constructive.Cx.dhR_7' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhR_7

/-- info: 'TDLean.Constructive.Cx.dhR_8' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhR_8

/-- info: 'TDLean.Constructive.Cx.dhR_9' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhR_9

/-- info: 'TDLean.Constructive.Cx.dhR_10' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhR_10

/-- info: 'TDLean.Constructive.Cx.dhR_11' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhR_11

/-- info: 'TDLean.Constructive.Cx.dhR_12' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhR_12

/-- info: 'TDLean.Constructive.Cx.dhR_13' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhR_13

/-- info: 'TDLean.Constructive.Cx.dhR_14' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhR_14

/-- info: 'TDLean.Constructive.Cx.dhR_15' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhR_15

/-- info: 'TDLean.Constructive.Cx.dhR_16' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhR_16

/-- info: 'TDLean.Constructive.Cx.dhR_17' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhR_17

/-- info: 'TDLean.Constructive.Cx.dhR_18' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhR_18

/-- info: 'TDLean.Constructive.Cx.dhR_19' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhR_19

/-- info: 'TDLean.Constructive.Cx.dhR_20' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhR_20

/-- info: 'TDLean.Constructive.Cx.dhR_21' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhR_21

/-- info: 'TDLean.Constructive.Cx.dhR_22' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhR_22

/-- info: 'TDLean.Constructive.Cx.dhR_23' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhR_23

/-- info: 'TDLean.Constructive.Cx.dhR_24' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhR_24

/-- info: 'TDLean.Constructive.Cx.dhR_25' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhR_25

/-- info: 'TDLean.Constructive.Cx.dhR_26' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhR_26

/-- info: 'TDLean.Constructive.Cx.dhR_27' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhR_27

/-- info: 'TDLean.Constructive.Cx.dhR_28' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhR_28

/-- info: 'TDLean.Constructive.Cx.dhR_29' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhR_29

/-- info: 'TDLean.Constructive.Cx.dhR_30' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhR_30

/-- info: 'TDLean.Constructive.Cx.dhR_31' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhR_31

/-- info: 'TDLean.Constructive.Cx.dhR_32' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhR_32

/-- info: 'TDLean.Constructive.Cx.dhR_33' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhR_33

/-- info: 'TDLean.Constructive.Cx.dhR_34' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhR_34

/-- info: 'TDLean.Constructive.Cx.dhR_35' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhR_35

/-- info: 'TDLean.Constructive.Cx.dhR_36' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhR_36

/-- info: 'TDLean.Constructive.Cx.dhR_37' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhR_37

/-- info: 'TDLean.Constructive.Cx.dhR_38' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhR_38

/-- info: 'TDLean.Constructive.Cx.dhR_39' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhR_39

/-- info: 'TDLean.Constructive.Cx.dhR_40' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhR_40

/-- info: 'TDLean.Constructive.Cx.dhR_41' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhR_41

/-- info: 'TDLean.Constructive.Cx.dhR_42' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhR_42

/-- info: 'TDLean.Constructive.Cx.dhR_43' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhR_43

/-- info: 'TDLean.Constructive.Cx.dhR_44' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhR_44

/-- info: 'TDLean.Constructive.Cx.dhR_45' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhR_45

/-- info: 'TDLean.Constructive.Cx.dhR_46' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhR_46

/-- info: 'TDLean.Constructive.Cx.dhR_47' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhR_47

/-- info: 'TDLean.Constructive.Cx.dhR_48' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhR_48

/-- info: 'TDLean.Constructive.Cx.dhR_49' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhR_49

/-- info: 'TDLean.Constructive.Cx.dhR_50' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhR_50

/-- info: 'TDLean.Constructive.Cx.dhR_51' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhR_51

/-- info: 'TDLean.Constructive.Cx.dhR_52' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhR_52

/-- info: 'TDLean.Constructive.Cx.dhR_53' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhR_53

/-- info: 'TDLean.Constructive.Cx.dhR_54' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhR_54

/-- info: 'TDLean.Constructive.Cx.dhR_55' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhR_55

/-- info: 'TDLean.Constructive.Cx.dhR_56' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhR_56

/-- info: 'TDLean.Constructive.Cx.dhR_57' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhR_57

/-- info: 'TDLean.Constructive.Cx.dhR_58' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhR_58

/-- info: 'TDLean.Constructive.Cx.dhR_59' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhR_59

/-- info: 'TDLean.Constructive.Cx.dhR_60' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhR_60

/-- info: 'TDLean.Constructive.Cx.dhR_61' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhR_61

/-- info: 'TDLean.Constructive.Cx.dhR_62' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhR_62

/-- info: 'TDLean.Constructive.Cx.dhR_63' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhR_63

/-- info: 'TDLean.Constructive.Cx.dhR_64' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhR_64

/-- info: 'TDLean.Constructive.Cx.dhR_65' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhR_65

/-- info: 'TDLean.Constructive.Cx.dhR_66' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhR_66

/-- info: 'TDLean.Constructive.Cx.dhR_67' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhR_67

/-- info: 'TDLean.Constructive.Cx.dhR_68' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhR_68

/-- info: 'TDLean.Constructive.Cx.dhR_69' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhR_69

/-- info: 'TDLean.Constructive.Cx.dhR_70' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhR_70

/-- info: 'TDLean.Constructive.Cx.dhR_71' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhR_71

/-- info: 'TDLean.Constructive.Cx.dhR_72' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhR_72

/-- info: 'TDLean.Constructive.Cx.dhR_73' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhR_73

/-- info: 'TDLean.Constructive.Cx.dhR_74' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhR_74

/-- info: 'TDLean.Constructive.Cx.dhR_75' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhR_75

/-- info: 'TDLean.Constructive.Cx.dhR_76' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhR_76

/-- info: 'TDLean.Constructive.Cx.dhR_77' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhR_77

/-- info: 'TDLean.Constructive.Cx.dhR_78' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhR_78

/-- info: 'TDLean.Constructive.Cx.dhR_79' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhR_79

/-- info: 'TDLean.Constructive.Cx.dhR_80' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhR_80

/-- info: 'TDLean.Constructive.Cx.dhR_81' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhR_81

/-- info: 'TDLean.Constructive.Cx.dhR_82' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhR_82

/-- info: 'TDLean.Constructive.Cx.dhR_83' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhR_83

/-- info: 'TDLean.Constructive.Cx.dhR_84' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhR_84

/-- info: 'TDLean.Constructive.Cx.dhR_85' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhR_85

/-- info: 'TDLean.Constructive.Cx.dhR_86' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhR_86

/-- info: 'TDLean.Constructive.Cx.dhR_87' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhR_87

/-- info: 'TDLean.Constructive.Cx.dhR_88' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhR_88

/-- info: 'TDLean.Constructive.Cx.dhR_89' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhR_89

/-- info: 'TDLean.Constructive.Cx.dhR_90' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhR_90

/-- info: 'TDLean.Constructive.Cx.dhR_91' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhR_91

/-- info: 'TDLean.Constructive.Cx.dhR_92' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhR_92

/-- info: 'TDLean.Constructive.Cx.dhR_93' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhR_93

/-- info: 'TDLean.Constructive.Cx.dhR_94' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhR_94

/-- info: 'TDLean.Constructive.Cx.dhR_95' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhR_95

/-- info: 'TDLean.Constructive.Cx.dhR_96' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhR_96

/-- info: 'TDLean.Constructive.Cx.dhR_97' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhR_97

/-- info: 'TDLean.Constructive.Cx.dhR_98' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhR_98

/-- info: 'TDLean.Constructive.Cx.dhR_99' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhR_99

/-- info: 'TDLean.Constructive.Cx.dhR_100' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhR_100

/-- info: 'TDLean.Constructive.Cx.dhR_101' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhR_101

/-- info: 'TDLean.Constructive.Cx.dhR_102' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhR_102

/-- info: 'TDLean.Constructive.Cx.dhR_103' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhR_103

/-- info: 'TDLean.Constructive.Cx.dhR_104' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhR_104

/-- info: 'TDLean.Constructive.Cx.dhR_105' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhR_105

/-- info: 'TDLean.Constructive.Cx.dhR_106' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhR_106

/-- info: 'TDLean.Constructive.Cx.dhR_107' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhR_107

/-- info: 'TDLean.Constructive.Cx.dhR_108' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhR_108

/-- info: 'TDLean.Constructive.Cx.dhRs' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhRs

/-- info: 'TDLean.Constructive.Cx.dhRs_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhRs_ok

/-- info: 'TDLean.Constructive.Cx.dhF_val' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhF_val

/-- info: 'TDLean.Constructive.Cx.dh_wflow_neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dh_wflow_neg

/-- info: 'TDLean.Constructive.Cx.dh_not_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dh_not_pos
