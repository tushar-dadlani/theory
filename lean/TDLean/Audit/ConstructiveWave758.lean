/-
  TDLean.Audit.ConstructiveWave758 -- axiom guards for: tile covers as certificates of the target (band_of_tiles, tileSys), the kernel-checked boxes n = 0 … 14, and the ζ quadtree toward the pole s = 1 (W758).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxRHTile
import TDLean.Constructive.CxBand0
import TDLean.Constructive.CxBand1
import TDLean.Constructive.CxBand2
import TDLean.Constructive.CxBand3
import TDLean.Constructive.CxBand4
import TDLean.Constructive.CxBand5
import TDLean.Constructive.CxBand6
import TDLean.Constructive.CxBand7
import TDLean.Constructive.CxBand8
import TDLean.Constructive.CxBand9
import TDLean.Constructive.CxBand10
import TDLean.Constructive.CxBand11
import TDLean.Constructive.CxBand12
import TDLean.Constructive.CxBand13
import TDLean.Constructive.CxBand14
import TDLean.Constructive.CxPoleZ17
import TDLean.Constructive.CxBandZ0

/-! ### W758

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.bt_le_stable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bt_le_stable

/-- info: 'TDLean.Constructive.Cx.bt_le_total' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bt_le_total

/-- info: 'TDLean.Constructive.Cx.bt_neg_le_abs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bt_neg_le_abs

/-- info: 'TDLean.Constructive.Cx.bt_In' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bt_In

/-- info: 'TDLean.Constructive.Cx.BT' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.BT

/-- info: 'TDLean.Constructive.Cx.bt_chk' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bt_chk

/-- info: 'TDLean.Constructive.Cx.bt_Avoid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bt_Avoid

/-- info: 'TDLean.Constructive.Cx.bt_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bt_sound

/-- info: 'TDLean.Constructive.Cx.bt_full' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bt_full

/-- info: 'TDLean.Constructive.Cx.bt_full_avoid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bt_full_avoid

/-- info: 'TDLean.Constructive.Cx.bt_holes' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bt_holes

/-- info: 'TDLean.Constructive.Cx.bt_holes_avoid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bt_holes_avoid

/-- info: 'TDLean.Constructive.Cx.bt_all' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bt_all

/-- info: 'TDLean.Constructive.Cx.bt_all_spec' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bt_all_spec

/-- info: 'TDLean.Constructive.Cx.bt_all_of' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bt_all_of

/-- info: 'TDLean.Constructive.Cx.bt_terms' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bt_terms

/-- info: 'TDLean.Constructive.Cx.bt_terms_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bt_terms_spec

/-- info: 'TDLean.Constructive.Cx.bt_terms_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bt_terms_of

/-- info: 'TDLean.Constructive.Cx.bt_GLow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bt_GLow

/-- info: 'TDLean.Constructive.Cx.bt_ZLow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bt_ZLow

/-- info: 'TDLean.Constructive.Cx.bt_GLow_stable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bt_GLow_stable

/-- info: 'TDLean.Constructive.Cx.bt_ZLow_stable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bt_ZLow_stable

/-- info: 'TDLean.Constructive.Cx.bt_GLow_conj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bt_GLow_conj

/-- info: 'TDLean.Constructive.Cx.bt_ZLow_conj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bt_ZLow_conj

/-- info: 'TDLean.Constructive.Cx.bt_rhox' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bt_rhox

/-- info: 'TDLean.Constructive.Cx.bt_rho' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bt_rho

/-- info: 'TDLean.Constructive.Cx.bt_rhox_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bt_rhox_le

/-- info: 'TDLean.Constructive.Cx.bt_rho_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bt_rho_le

/-- info: 'TDLean.Constructive.Cx.bt_G_of_Z' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bt_G_of_Z

/-- info: 'TDLean.Constructive.Cx.bt_LG' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bt_LG

/-- info: 'TDLean.Constructive.Cx.bt_LZG' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bt_LZG

/-- info: 'TDLean.Constructive.Cx.bt_LZ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bt_LZ

/-- info: 'TDLean.Constructive.Cx.bt_LN' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bt_LN

/-- info: 'TDLean.Constructive.Cx.bt_LG_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bt_LG_sound

/-- info: 'TDLean.Constructive.Cx.bt_LZ_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bt_LZ_sound

/-- info: 'TDLean.Constructive.Cx.bt_LZG_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bt_LZG_sound

/-- info: 'TDLean.Constructive.Cx.bt_LN_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bt_LN_sound

/-- info: 'TDLean.Constructive.Cx.bt_chkG' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bt_chkG

/-- info: 'TDLean.Constructive.Cx.bt_chkZ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bt_chkZ

/-- info: 'TDLean.Constructive.Cx.bt_coverG' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bt_coverG

/-- info: 'TDLean.Constructive.Cx.bt_coverZ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bt_coverZ

/-- info: 'TDLean.Constructive.Cx.bt_leafG' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bt_leafG

/-- info: 'TDLean.Constructive.Cx.bt_leafZG' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bt_leafZG

/-- info: 'TDLean.Constructive.Cx.bt_leafZ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bt_leafZ

/-- info: 'TDLean.Constructive.Cx.bt_holeG' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bt_holeG

/-- info: 'TDLean.Constructive.Cx.bt_holeZ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bt_holeZ

/-- info: 'TDLean.Constructive.Cx.bt_hsG' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bt_hsG

/-- info: 'TDLean.Constructive.Cx.bt_vsG' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bt_vsG

/-- info: 'TDLean.Constructive.Cx.bt_hsZ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bt_hsZ

/-- info: 'TDLean.Constructive.Cx.bt_vsZ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bt_vsZ

/-- info: 'TDLean.Constructive.Cx.bt_out_of_norm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bt_out_of_norm

/-- info: 'TDLean.Constructive.Cx.zcover_norm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zcover_norm

/-- info: 'TDLean.Constructive.Cx.gcover_norm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gcover_norm

/-- info: 'TDLean.Constructive.Cx.band_of_tiles' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.band_of_tiles

/-- info: 'TDLean.Constructive.Cx.rhTest_of_tiles' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rhTest_of_tiles

/-- info: 'TDLean.Constructive.Cx.TileCert' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.TileCert

/-- info: 'TDLean.Constructive.Cx.tileChk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tileChk

/-- info: 'TDLean.Constructive.Cx.tileLvl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tileLvl

/-- info: 'TDLean.Constructive.Cx.tile_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tile_sound

/-- info: 'TDLean.Constructive.Cx.tileSys' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tileSys

/-- info: 'TDLean.Constructive.Cx.tileChk_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tileChk_of

/-- info: 'TDLean.Constructive.Cx.tileSys_passes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tileSys_passes

/-- info: 'TDLean.Constructive.Cx.tileSys_rh' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tileSys_rh

/-! ### W758 instances (generated modules: headline theorems) -/

/-- info: 'TDLean.Constructive.Cx.band_tiles0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.band_tiles0

/-- info: 'TDLean.Constructive.Cx.rhTest_tiles0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rhTest_tiles0

/-- info: 'TDLean.Constructive.Cx.tileSys_passes0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tileSys_passes0

/-- info: 'TDLean.Constructive.Cx.band_tiles1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.band_tiles1

/-- info: 'TDLean.Constructive.Cx.rhTest_tiles1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rhTest_tiles1

/-- info: 'TDLean.Constructive.Cx.tileSys_passes1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tileSys_passes1

/-- info: 'TDLean.Constructive.Cx.band_tiles2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.band_tiles2

/-- info: 'TDLean.Constructive.Cx.rhTest_tiles2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rhTest_tiles2

/-- info: 'TDLean.Constructive.Cx.tileSys_passes2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tileSys_passes2

/-- info: 'TDLean.Constructive.Cx.band_tiles3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.band_tiles3

/-- info: 'TDLean.Constructive.Cx.rhTest_tiles3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rhTest_tiles3

/-- info: 'TDLean.Constructive.Cx.tileSys_passes3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tileSys_passes3

/-- info: 'TDLean.Constructive.Cx.band_tiles4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.band_tiles4

/-- info: 'TDLean.Constructive.Cx.rhTest_tiles4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rhTest_tiles4

/-- info: 'TDLean.Constructive.Cx.tileSys_passes4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tileSys_passes4

/-- info: 'TDLean.Constructive.Cx.band_tiles5' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.band_tiles5

/-- info: 'TDLean.Constructive.Cx.rhTest_tiles5' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rhTest_tiles5

/-- info: 'TDLean.Constructive.Cx.tileSys_passes5' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tileSys_passes5

/-- info: 'TDLean.Constructive.Cx.band_tiles6' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.band_tiles6

/-- info: 'TDLean.Constructive.Cx.rhTest_tiles6' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rhTest_tiles6

/-- info: 'TDLean.Constructive.Cx.tileSys_passes6' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tileSys_passes6

/-- info: 'TDLean.Constructive.Cx.band_tiles7' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.band_tiles7

/-- info: 'TDLean.Constructive.Cx.rhTest_tiles7' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rhTest_tiles7

/-- info: 'TDLean.Constructive.Cx.tileSys_passes7' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tileSys_passes7

/-- info: 'TDLean.Constructive.Cx.band_tiles8' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.band_tiles8

/-- info: 'TDLean.Constructive.Cx.rhTest_tiles8' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rhTest_tiles8

/-- info: 'TDLean.Constructive.Cx.tileSys_passes8' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tileSys_passes8

/-- info: 'TDLean.Constructive.Cx.band_tiles9' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.band_tiles9

/-- info: 'TDLean.Constructive.Cx.rhTest_tiles9' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rhTest_tiles9

/-- info: 'TDLean.Constructive.Cx.tileSys_passes9' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tileSys_passes9

/-- info: 'TDLean.Constructive.Cx.band_tiles10' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.band_tiles10

/-- info: 'TDLean.Constructive.Cx.rhTest_tiles10' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rhTest_tiles10

/-- info: 'TDLean.Constructive.Cx.tileSys_passes10' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tileSys_passes10

/-- info: 'TDLean.Constructive.Cx.band_tiles11' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.band_tiles11

/-- info: 'TDLean.Constructive.Cx.rhTest_tiles11' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rhTest_tiles11

/-- info: 'TDLean.Constructive.Cx.tileSys_passes11' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tileSys_passes11

/-- info: 'TDLean.Constructive.Cx.band_tiles12' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.band_tiles12

/-- info: 'TDLean.Constructive.Cx.rhTest_tiles12' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rhTest_tiles12

/-- info: 'TDLean.Constructive.Cx.tileSys_passes12' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tileSys_passes12

/-- info: 'TDLean.Constructive.Cx.band_tiles13' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.band_tiles13

/-- info: 'TDLean.Constructive.Cx.rhTest_tiles13' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rhTest_tiles13

/-- info: 'TDLean.Constructive.Cx.tileSys_passes13' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tileSys_passes13

/-- info: 'TDLean.Constructive.Cx.band_tiles14' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.band_tiles14

/-- info: 'TDLean.Constructive.Cx.rhTest_tiles14' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rhTest_tiles14

/-- info: 'TDLean.Constructive.Cx.tileSys_passes14' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tileSys_passes14

/-- info: 'TDLean.Constructive.Cx.band_tilesZ0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.band_tilesZ0

/-- info: 'TDLean.Constructive.Cx.rhTest_tilesZ0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rhTest_tilesZ0

/-- info: 'TDLean.Constructive.Cx.tileSys_passesZ0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tileSys_passesZ0

/-- info: 'TDLean.Constructive.Cx.zpole_low17' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zpole_low17

/-- info: 'TDLean.Constructive.Cx.zpole_norm17' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zpole_norm17

/-- info: 'TDLean.Constructive.Cx.zpole_ring17_3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zpole_ring17_3

/-- info: 'TDLean.Constructive.Cx.zpole_ring17_4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zpole_ring17_4

/-- info: 'TDLean.Constructive.Cx.zpole_ring17_5' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zpole_ring17_5

/-- info: 'TDLean.Constructive.Cx.zpole_ring17_6' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zpole_ring17_6

/-- info: 'TDLean.Constructive.Cx.zpole_ring17_7' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zpole_ring17_7

/-- info: 'TDLean.Constructive.Cx.zpole_ring17_8' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zpole_ring17_8

/-- info: 'TDLean.Constructive.Cx.zpole_ring17_9' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zpole_ring17_9

/-- info: 'TDLean.Constructive.Cx.zpole_ring17_10' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zpole_ring17_10

/-- info: 'TDLean.Constructive.Cx.zpole_ring17_11' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zpole_ring17_11

/-- info: 'TDLean.Constructive.Cx.zpole_ring17_12' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zpole_ring17_12

/-- info: 'TDLean.Constructive.Cx.zpole_ring17_13' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zpole_ring17_13

/-- info: 'TDLean.Constructive.Cx.zpole_ring17_14' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zpole_ring17_14

/-- info: 'TDLean.Constructive.Cx.zpole_ring17_15' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zpole_ring17_15

/-- info: 'TDLean.Constructive.Cx.zpole_ring17_16' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zpole_ring17_16
