/-
  TDLean.Audit.EllLinkGuards2 -- axiom guards for the C3-4 analytic link, steps C1-C4
  (`CxEllLinkF`, `CxEllLinkN`, ...).
-/
import TDLean.Constructive.CxEllLink

open TDLean.Constructive

/-- info: 'TDLean.Constructive.Cx.lnkG_add1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.lnkG_add1

/-- info: 'TDLean.Constructive.Cx.la_strip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.la_strip

/-- info: 'TDLean.Constructive.Cx.lnkRw_uci' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.lnkRw_uci

/-- info: 'TDLean.Constructive.Cx.lnkF_ucs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.lnkF_ucs

/-- info: 'TDLean.Constructive.Cx.lnkF_der' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.lnkF_der

/-- info: 'TDLean.Constructive.Cx.lnkA_const' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.lnkA_const

/-- info: 'TDLean.Constructive.Cx.lnkG_addI' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.lnkG_addI

/-- info: 'TDLean.Constructive.Cx.lnkA_addI' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.lnkA_addI

/-- info: 'TDLean.Constructive.Cx.lnkG_neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.lnkG_neg

/-- info: 'TDLean.Constructive.Cx.lnkA_neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.lnkA_neg

/-- info: 'TDLean.Constructive.Cx.ent_lip0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.ent_lip0

/-- info: 'TDLean.Constructive.Cx.lnkT_lip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.lnkT_lip

/-- info: 'TDLean.Constructive.Cx.lnk_nmi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.lnk_nmi

/-- info: 'TDLean.Constructive.Cx.lnk_far' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.lnk_far

/-- info: 'TDLean.Constructive.Cx.lnkMk_dom' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.lnkMk_dom

/-- info: 'TDLean.Constructive.Cx.Hs1_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.Hs1_split

/-- info: 'TDLean.Constructive.Cx.lnkD_bd0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.lnkD_bd0

/-- info: 'TDLean.Constructive.Cx.lnkG_bd0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.lnkG_bd0

/-- info: 'TDLean.Constructive.Cx.intI_small' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.intI_small

/-- info: 'TDLean.Constructive.Cx.intI_diff_small' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.intI_diff_small

/-- info: 'TDLean.Constructive.Cx.per_cross' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.per_cross

/-- info: 'TDLean.Constructive.Cx.strip_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.strip_pos

/-- info: 'TDLean.Constructive.Cx.strip_neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.strip_neg

/-- info: 'TDLean.Constructive.Cx.la_mid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.la_mid

/-- info: 'TDLean.Constructive.Cx.lnkA_cross' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.lnkA_cross

/-- info: 'TDLean.Constructive.Cx.lnkA_sym' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.lnkA_sym

/-- info: 'TDLean.Constructive.Cx.lnkA_rec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.lnkA_rec

/-- info: 'TDLean.Constructive.Cx.lnkC_m1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.lnkC_m1

/-- info: 'TDLean.Constructive.Cx.AZ_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.AZ_zero

/-- info: 'TDLean.Constructive.Cx.AZ_all' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.AZ_all

/-- info: 'TDLean.Constructive.Cx.lnkA_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.lnkA_zero

/-- info: 'TDLean.Constructive.Cx.lnkD_bdLAB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.lnkD_bdLAB

/-- info: 'TDLean.Constructive.Cx.lnk_coef_pt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.lnk_coef_pt

/-- info: 'TDLean.Constructive.Cx.lnk_coef_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.lnk_coef_zero

/-- info: 'TDLean.Constructive.Cx.lnkD_zero_rat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.lnkD_zero_rat

/-- info: 'TDLean.Constructive.Cx.lnkAp_close' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.lnkAp_close

/-- info: 'TDLean.Constructive.Cx.lnkAp_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.lnkAp_split

/-- info: 'TDLean.Constructive.Cx.la_shift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.la_shift

/-- info: 'TDLean.Constructive.Cx.lnk_la_neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.lnk_la_neg

/-- info: 'TDLean.Constructive.Cx.Zr_shift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.Zr_shift

/-- info: 'TDLean.Constructive.Cx.Zr_pt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.Zr_pt

/-- info: 'TDLean.Constructive.Cx.la_near' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.la_near

/-- info: 'TDLean.Constructive.Cx.lnkD_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.lnkD_zero

/-- info: 'TDLean.Constructive.Cx.ell_link' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.ell_link

