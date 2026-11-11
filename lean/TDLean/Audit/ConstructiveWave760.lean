/-
  TDLean.Audit.ConstructiveWave760 -- axiom guards for: tile covers with shared expansions (one Taylor expansion of
  (s − 1) ζ(s) for many rectangles) and the kernel-checked boxes n = 0 … 31 of the target on them

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxBandS0
import TDLean.Constructive.CxBandS1
import TDLean.Constructive.CxBandS2
import TDLean.Constructive.CxBandS3
import TDLean.Constructive.CxBandS4
import TDLean.Constructive.CxBandS5
import TDLean.Constructive.CxBandS6
import TDLean.Constructive.CxBandS7
import TDLean.Constructive.CxBandS8
import TDLean.Constructive.CxBandS9
import TDLean.Constructive.CxBandS10
import TDLean.Constructive.CxBandS11
import TDLean.Constructive.CxBandS12
import TDLean.Constructive.CxBandS13
import TDLean.Constructive.CxBandS14
import TDLean.Constructive.CxBandS15
import TDLean.Constructive.CxBandS16
import TDLean.Constructive.CxBandS17
import TDLean.Constructive.CxBandS18
import TDLean.Constructive.CxBandS19
import TDLean.Constructive.CxBandS20
import TDLean.Constructive.CxBandS21
import TDLean.Constructive.CxBandS22
import TDLean.Constructive.CxBandS23
import TDLean.Constructive.CxBandS24
import TDLean.Constructive.CxBandS25
import TDLean.Constructive.CxBandS26
import TDLean.Constructive.CxBandS27
import TDLean.Constructive.CxBandS28
import TDLean.Constructive.CxBandS29
import TDLean.Constructive.CxBandS30
import TDLean.Constructive.CxBandS31

/-! ### W760

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.emS_poly' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.emS_poly

/-- info: 'TDLean.Constructive.Cx.norm_emS_le4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.norm_emS_le4

/-- info: 'TDLean.Constructive.Cx.gsChk_spec' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gsChk_spec

/-- info: 'TDLean.Constructive.Cx.zetaG_box4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zetaG_box4

/-- info: 'TDLean.Constructive.Cx.ztile_G4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ztile_G4

/-- info: 'TDLean.Constructive.Cx.ztile_G_low4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ztile_G_low4

/-- info: 'TDLean.Constructive.Cx.bt_cover4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bt_cover4

/-- info: 'TDLean.Constructive.Cx.band_of_tiles4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.band_of_tiles4

/-- info: 'TDLean.Constructive.Cx.rhTest_of_tiles4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rhTest_of_tiles4

/-- info: 'TDLean.Constructive.Cx.tile_sound4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tile_sound4

/-- info: 'TDLean.Constructive.Cx.tileSys4_passes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tileSys4_passes

/-- info: 'TDLean.Constructive.Cx.tileSys4_rh' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tileSys4_rh

/-- info: 'TDLean.Constructive.Cx.band_tilesS0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.band_tilesS0

/-- info: 'TDLean.Constructive.Cx.rhTest_tilesS0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rhTest_tilesS0

/-- info: 'TDLean.Constructive.Cx.tileSys4_passesS0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tileSys4_passesS0

/-- info: 'TDLean.Constructive.Cx.band_tilesS1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.band_tilesS1

/-- info: 'TDLean.Constructive.Cx.rhTest_tilesS1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rhTest_tilesS1

/-- info: 'TDLean.Constructive.Cx.tileSys4_passesS1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tileSys4_passesS1

/-- info: 'TDLean.Constructive.Cx.band_tilesS2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.band_tilesS2

/-- info: 'TDLean.Constructive.Cx.rhTest_tilesS2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rhTest_tilesS2

/-- info: 'TDLean.Constructive.Cx.tileSys4_passesS2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tileSys4_passesS2

/-- info: 'TDLean.Constructive.Cx.band_tilesS3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.band_tilesS3

/-- info: 'TDLean.Constructive.Cx.rhTest_tilesS3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rhTest_tilesS3

/-- info: 'TDLean.Constructive.Cx.tileSys4_passesS3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tileSys4_passesS3

/-- info: 'TDLean.Constructive.Cx.band_tilesS4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.band_tilesS4

/-- info: 'TDLean.Constructive.Cx.rhTest_tilesS4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rhTest_tilesS4

/-- info: 'TDLean.Constructive.Cx.tileSys4_passesS4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tileSys4_passesS4

/-- info: 'TDLean.Constructive.Cx.band_tilesS5' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.band_tilesS5

/-- info: 'TDLean.Constructive.Cx.rhTest_tilesS5' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rhTest_tilesS5

/-- info: 'TDLean.Constructive.Cx.tileSys4_passesS5' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tileSys4_passesS5

/-- info: 'TDLean.Constructive.Cx.band_tilesS6' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.band_tilesS6

/-- info: 'TDLean.Constructive.Cx.rhTest_tilesS6' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rhTest_tilesS6

/-- info: 'TDLean.Constructive.Cx.tileSys4_passesS6' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tileSys4_passesS6

/-- info: 'TDLean.Constructive.Cx.band_tilesS7' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.band_tilesS7

/-- info: 'TDLean.Constructive.Cx.rhTest_tilesS7' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rhTest_tilesS7

/-- info: 'TDLean.Constructive.Cx.tileSys4_passesS7' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tileSys4_passesS7

/-- info: 'TDLean.Constructive.Cx.band_tilesS8' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.band_tilesS8

/-- info: 'TDLean.Constructive.Cx.rhTest_tilesS8' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rhTest_tilesS8

/-- info: 'TDLean.Constructive.Cx.tileSys4_passesS8' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tileSys4_passesS8

/-- info: 'TDLean.Constructive.Cx.band_tilesS9' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.band_tilesS9

/-- info: 'TDLean.Constructive.Cx.rhTest_tilesS9' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rhTest_tilesS9

/-- info: 'TDLean.Constructive.Cx.tileSys4_passesS9' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tileSys4_passesS9

/-- info: 'TDLean.Constructive.Cx.band_tilesS10' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.band_tilesS10

/-- info: 'TDLean.Constructive.Cx.rhTest_tilesS10' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rhTest_tilesS10

/-- info: 'TDLean.Constructive.Cx.tileSys4_passesS10' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tileSys4_passesS10

/-- info: 'TDLean.Constructive.Cx.band_tilesS11' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.band_tilesS11

/-- info: 'TDLean.Constructive.Cx.rhTest_tilesS11' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rhTest_tilesS11

/-- info: 'TDLean.Constructive.Cx.tileSys4_passesS11' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tileSys4_passesS11

/-- info: 'TDLean.Constructive.Cx.band_tilesS12' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.band_tilesS12

/-- info: 'TDLean.Constructive.Cx.rhTest_tilesS12' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rhTest_tilesS12

/-- info: 'TDLean.Constructive.Cx.tileSys4_passesS12' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tileSys4_passesS12

/-- info: 'TDLean.Constructive.Cx.band_tilesS13' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.band_tilesS13

/-- info: 'TDLean.Constructive.Cx.rhTest_tilesS13' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rhTest_tilesS13

/-- info: 'TDLean.Constructive.Cx.tileSys4_passesS13' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tileSys4_passesS13

/-- info: 'TDLean.Constructive.Cx.band_tilesS14' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.band_tilesS14

/-- info: 'TDLean.Constructive.Cx.rhTest_tilesS14' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rhTest_tilesS14

/-- info: 'TDLean.Constructive.Cx.tileSys4_passesS14' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tileSys4_passesS14

/-- info: 'TDLean.Constructive.Cx.band_tilesS15' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.band_tilesS15

/-- info: 'TDLean.Constructive.Cx.rhTest_tilesS15' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rhTest_tilesS15

/-- info: 'TDLean.Constructive.Cx.tileSys4_passesS15' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tileSys4_passesS15

/-- info: 'TDLean.Constructive.Cx.band_tilesS16' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.band_tilesS16

/-- info: 'TDLean.Constructive.Cx.rhTest_tilesS16' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rhTest_tilesS16

/-- info: 'TDLean.Constructive.Cx.tileSys4_passesS16' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tileSys4_passesS16

/-- info: 'TDLean.Constructive.Cx.band_tilesS17' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.band_tilesS17

/-- info: 'TDLean.Constructive.Cx.rhTest_tilesS17' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rhTest_tilesS17

/-- info: 'TDLean.Constructive.Cx.tileSys4_passesS17' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tileSys4_passesS17

/-- info: 'TDLean.Constructive.Cx.band_tilesS18' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.band_tilesS18

/-- info: 'TDLean.Constructive.Cx.rhTest_tilesS18' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rhTest_tilesS18

/-- info: 'TDLean.Constructive.Cx.tileSys4_passesS18' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tileSys4_passesS18

/-- info: 'TDLean.Constructive.Cx.band_tilesS19' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.band_tilesS19

/-- info: 'TDLean.Constructive.Cx.rhTest_tilesS19' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rhTest_tilesS19

/-- info: 'TDLean.Constructive.Cx.tileSys4_passesS19' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tileSys4_passesS19

/-- info: 'TDLean.Constructive.Cx.band_tilesS20' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.band_tilesS20

/-- info: 'TDLean.Constructive.Cx.rhTest_tilesS20' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rhTest_tilesS20

/-- info: 'TDLean.Constructive.Cx.tileSys4_passesS20' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tileSys4_passesS20

/-- info: 'TDLean.Constructive.Cx.band_tilesS21' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.band_tilesS21

/-- info: 'TDLean.Constructive.Cx.rhTest_tilesS21' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rhTest_tilesS21

/-- info: 'TDLean.Constructive.Cx.tileSys4_passesS21' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tileSys4_passesS21

/-- info: 'TDLean.Constructive.Cx.band_tilesS22' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.band_tilesS22

/-- info: 'TDLean.Constructive.Cx.rhTest_tilesS22' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rhTest_tilesS22

/-- info: 'TDLean.Constructive.Cx.tileSys4_passesS22' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tileSys4_passesS22

/-- info: 'TDLean.Constructive.Cx.band_tilesS23' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.band_tilesS23

/-- info: 'TDLean.Constructive.Cx.rhTest_tilesS23' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rhTest_tilesS23

/-- info: 'TDLean.Constructive.Cx.tileSys4_passesS23' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tileSys4_passesS23

/-- info: 'TDLean.Constructive.Cx.band_tilesS24' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.band_tilesS24

/-- info: 'TDLean.Constructive.Cx.rhTest_tilesS24' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rhTest_tilesS24

/-- info: 'TDLean.Constructive.Cx.tileSys4_passesS24' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tileSys4_passesS24

/-- info: 'TDLean.Constructive.Cx.band_tilesS25' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.band_tilesS25

/-- info: 'TDLean.Constructive.Cx.rhTest_tilesS25' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rhTest_tilesS25

/-- info: 'TDLean.Constructive.Cx.tileSys4_passesS25' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tileSys4_passesS25

/-- info: 'TDLean.Constructive.Cx.band_tilesS26' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.band_tilesS26

/-- info: 'TDLean.Constructive.Cx.rhTest_tilesS26' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rhTest_tilesS26

/-- info: 'TDLean.Constructive.Cx.tileSys4_passesS26' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tileSys4_passesS26

/-- info: 'TDLean.Constructive.Cx.band_tilesS27' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.band_tilesS27

/-- info: 'TDLean.Constructive.Cx.rhTest_tilesS27' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rhTest_tilesS27

/-- info: 'TDLean.Constructive.Cx.tileSys4_passesS27' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tileSys4_passesS27

/-- info: 'TDLean.Constructive.Cx.band_tilesS28' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.band_tilesS28

/-- info: 'TDLean.Constructive.Cx.rhTest_tilesS28' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rhTest_tilesS28

/-- info: 'TDLean.Constructive.Cx.tileSys4_passesS28' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tileSys4_passesS28

/-- info: 'TDLean.Constructive.Cx.band_tilesS29' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.band_tilesS29

/-- info: 'TDLean.Constructive.Cx.rhTest_tilesS29' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rhTest_tilesS29

/-- info: 'TDLean.Constructive.Cx.tileSys4_passesS29' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tileSys4_passesS29

/-- info: 'TDLean.Constructive.Cx.band_tilesS30' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.band_tilesS30

/-- info: 'TDLean.Constructive.Cx.rhTest_tilesS30' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rhTest_tilesS30

/-- info: 'TDLean.Constructive.Cx.tileSys4_passesS30' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tileSys4_passesS30

/-- info: 'TDLean.Constructive.Cx.band_tilesS31' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.band_tilesS31

/-- info: 'TDLean.Constructive.Cx.rhTest_tilesS31' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rhTest_tilesS31

/-- info: 'TDLean.Constructive.Cx.tileSys4_passesS31' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tileSys4_passesS31
