/-
  TDLean.Audit.EllApart4Guards -- axiom guards for the C3-7 remainder (route C): the inverse of `h = H(z₂)`
  via the link at `z₂` and a one-sided theta series (`CxEllHInv`); `X(z₂) = i` unconditionally and the
  inverses of `X ∓ i` and `x² + 1` at `p`-torsion points (`CxEllApart4`); C5's (ORB) and ID4 at torsion points
  with every apartness hypothesis discharged (`CxEllOrbTors`).
-/
import TDLean.Constructive.CxEllOrbTors

open TDLean.Constructive

/-- info: 'TDLean.Constructive.Cx.hiG_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.hiG_eq

/-- info: 'TDLean.Constructive.Cx.hi_link' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.hi_link

/-- info: 'TDLean.Constructive.Cx.hi_pair0_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.hi_pair0_ge

/-- info: 'TDLean.Constructive.Cx.hiE_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.hiE_le

/-- info: 'TDLean.Constructive.Cx.hi_term_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.hi_term_bd

/-- info: 'TDLean.Constructive.Cx.hiB_ratio' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.hiB_ratio

/-- info: 'TDLean.Constructive.Cx.hi_geo8' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.hi_geo8

/-- info: 'TDLean.Constructive.Cx.hi_tail_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.hi_tail_bd

/-- info: 'TDLean.Constructive.Cx.hi_G_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.hi_G_ge

/-- info: 'TDLean.Constructive.Cx.hiG_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.hiG_inv

/-- info: 'TDLean.Constructive.Cx.id4h_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.id4h_inv

/-- info: 'TDLean.Constructive.Cx.id4h_inv_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.id4h_inv_spec

/-- info: 'TDLean.Constructive.Cx.a4_th1_shZ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.a4_th1_shZ

/-- info: 'TDLean.Constructive.Cx.a4_red_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.a4_red_pos

/-- info: 'TDLean.Constructive.Cx.a4_th1_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.a4_th1_inv

/-- info: 'TDLean.Constructive.Cx.a4_XD_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.a4_XD_inv

/-- info: 'TDLean.Constructive.Cx.a4_XDv0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.a4_XDv0

/-- info: 'TDLean.Constructive.Cx.a4_XDh' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.a4_XDh

/-- info: 'TDLean.Constructive.Cx.a4_XDz2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.a4_XDz2

/-- info: 'TDLean.Constructive.Cx.ell_ID0_uncond' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.ell_ID0_uncond

/-- info: 'TDLean.Constructive.Cx.ellX_z2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.ellX_z2

/-- info: 'TDLean.Constructive.Cx.ellX_iz2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.ellX_iz2

/-- info: 'TDLean.Constructive.Cx.a4_oddA_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.a4_oddA_pos

/-- info: 'TDLean.Constructive.Cx.a4_XNmiD_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.a4_XNmiD_inv

/-- info: 'TDLean.Constructive.Cx.a4_XNpiD_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.a4_XNpiD_inv

/-- info: 'TDLean.Constructive.Cx.apXv4_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.apXv4_spec

/-- info: 'TDLean.Constructive.Cx.a4_xp_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.a4_xp_alg

/-- info: 'TDLean.Constructive.Cx.apXp_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.apXp_inv

/-- info: 'TDLean.Constructive.Cx.a4_strip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.a4_strip

/-- info: 'TDLean.Constructive.Cx.la_zp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.la_zp

/-- info: 'TDLean.Constructive.Cx.la_zm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.la_zm

/-- info: 'TDLean.Constructive.Cx.la_zpi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.la_zpi

/-- info: 'TDLean.Constructive.Cx.la_zmi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.la_zmi

/-- info: 'TDLean.Constructive.Cx.a4_XDi_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.a4_XDi_inv

/-- info: 'TDLean.Constructive.Cx.ell_ORB_tors' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.ell_ORB_tors

/-- info: 'TDLean.Constructive.Cx.ell_ID4_tors' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.ell_ID4_tors
