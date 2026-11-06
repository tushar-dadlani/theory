/-
  TDLean.Audit.PureRealWave38 -- axiom guards for: F11: Re zeta(sigma + 308i) >= 1/2 for every real sigma in [1/2, 33/16].

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.ZLine308

/-! ### F11: Re zeta(sigma + 308i) >= 1/2 for every real sigma in [1/2, 33/16]

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.CauchySeq.lim_congr' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CauchySeq.lim_congr

/-- info: 'TDLean.PureReal.C.zetaE_congr' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.zetaE_congr

/-- info: 'TDLean.PureReal.idx_comm' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.idx_comm

/-- info: 'TDLean.PureReal.R.walk' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.walk

/-- info: 'TDLean.PureReal.PZLine308.tau' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZLine308.tau

/-- info: 'TDLean.PureReal.PZLine308.sL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZLine308.sL

/-- info: 'TDLean.PureReal.PZLine308.sR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZLine308.sR

/-- info: 'TDLean.PureReal.PZLine308.aP' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZLine308.aP

/-- info: 'TDLean.PureReal.PZLine308.bP' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZLine308.bP

/-- info: 'TDLean.PureReal.PZLine308.overlaps' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZLine308.overlaps

/-- info: 'TDLean.PureReal.PZLine308.h0' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZLine308.h0

/-- info: 'TDLean.PureReal.PZLine308.hN' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZLine308.hN

/-- info: 'TDLean.PureReal.PZLine308.hS' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZLine308.hS

/-- info: 'TDLean.PureReal.PZLine308.hσ' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZLine308.hσ

/-- info: 'TDLean.PureReal.PZLine308.re_zeta_ge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZLine308.re_zeta_ge

/-! ### The 53 pieces (`re_zeta_ge`, `zok`, `terms_all` of each) -/

/-- info: 'TDLean.PureReal.PZE308P0.re_zeta_ge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P0.re_zeta_ge

/-- info: 'TDLean.PureReal.PZE308P0.zok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P0.zok

/-- info: 'TDLean.PureReal.PZE308P0.terms_all' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P0.terms_all

/-- info: 'TDLean.PureReal.PZE308P1.re_zeta_ge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P1.re_zeta_ge

/-- info: 'TDLean.PureReal.PZE308P1.zok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P1.zok

/-- info: 'TDLean.PureReal.PZE308P1.terms_all' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P1.terms_all

/-- info: 'TDLean.PureReal.PZE308P2.re_zeta_ge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P2.re_zeta_ge

/-- info: 'TDLean.PureReal.PZE308P2.zok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P2.zok

/-- info: 'TDLean.PureReal.PZE308P2.terms_all' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P2.terms_all

/-- info: 'TDLean.PureReal.PZE308P3.re_zeta_ge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P3.re_zeta_ge

/-- info: 'TDLean.PureReal.PZE308P3.zok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P3.zok

/-- info: 'TDLean.PureReal.PZE308P3.terms_all' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P3.terms_all

/-- info: 'TDLean.PureReal.PZE308P4.re_zeta_ge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P4.re_zeta_ge

/-- info: 'TDLean.PureReal.PZE308P4.zok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P4.zok

/-- info: 'TDLean.PureReal.PZE308P4.terms_all' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P4.terms_all

/-- info: 'TDLean.PureReal.PZE308P5.re_zeta_ge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P5.re_zeta_ge

/-- info: 'TDLean.PureReal.PZE308P5.zok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P5.zok

/-- info: 'TDLean.PureReal.PZE308P5.terms_all' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P5.terms_all

/-- info: 'TDLean.PureReal.PZE308P6.re_zeta_ge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P6.re_zeta_ge

/-- info: 'TDLean.PureReal.PZE308P6.zok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P6.zok

/-- info: 'TDLean.PureReal.PZE308P6.terms_all' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P6.terms_all

/-- info: 'TDLean.PureReal.PZE308P7.re_zeta_ge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P7.re_zeta_ge

/-- info: 'TDLean.PureReal.PZE308P7.zok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P7.zok

/-- info: 'TDLean.PureReal.PZE308P7.terms_all' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P7.terms_all

/-- info: 'TDLean.PureReal.PZE308P8.re_zeta_ge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P8.re_zeta_ge

/-- info: 'TDLean.PureReal.PZE308P8.zok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P8.zok

/-- info: 'TDLean.PureReal.PZE308P8.terms_all' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P8.terms_all

/-- info: 'TDLean.PureReal.PZE308P9.re_zeta_ge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P9.re_zeta_ge

/-- info: 'TDLean.PureReal.PZE308P9.zok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P9.zok

/-- info: 'TDLean.PureReal.PZE308P9.terms_all' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P9.terms_all

/-- info: 'TDLean.PureReal.PZE308P10.re_zeta_ge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P10.re_zeta_ge

/-- info: 'TDLean.PureReal.PZE308P10.zok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P10.zok

/-- info: 'TDLean.PureReal.PZE308P10.terms_all' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P10.terms_all

/-- info: 'TDLean.PureReal.PZE308P11.re_zeta_ge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P11.re_zeta_ge

/-- info: 'TDLean.PureReal.PZE308P11.zok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P11.zok

/-- info: 'TDLean.PureReal.PZE308P11.terms_all' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P11.terms_all

/-- info: 'TDLean.PureReal.PZE308P12.re_zeta_ge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P12.re_zeta_ge

/-- info: 'TDLean.PureReal.PZE308P12.zok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P12.zok

/-- info: 'TDLean.PureReal.PZE308P12.terms_all' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P12.terms_all

/-- info: 'TDLean.PureReal.PZE308P13.re_zeta_ge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P13.re_zeta_ge

/-- info: 'TDLean.PureReal.PZE308P13.zok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P13.zok

/-- info: 'TDLean.PureReal.PZE308P13.terms_all' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P13.terms_all

/-- info: 'TDLean.PureReal.PZE308P14.re_zeta_ge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P14.re_zeta_ge

/-- info: 'TDLean.PureReal.PZE308P14.zok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P14.zok

/-- info: 'TDLean.PureReal.PZE308P14.terms_all' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P14.terms_all

/-- info: 'TDLean.PureReal.PZE308P15.re_zeta_ge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P15.re_zeta_ge

/-- info: 'TDLean.PureReal.PZE308P15.zok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P15.zok

/-- info: 'TDLean.PureReal.PZE308P15.terms_all' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P15.terms_all

/-- info: 'TDLean.PureReal.PZE308P16.re_zeta_ge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P16.re_zeta_ge

/-- info: 'TDLean.PureReal.PZE308P16.zok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P16.zok

/-- info: 'TDLean.PureReal.PZE308P16.terms_all' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P16.terms_all

/-- info: 'TDLean.PureReal.PZE308P17.re_zeta_ge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P17.re_zeta_ge

/-- info: 'TDLean.PureReal.PZE308P17.zok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P17.zok

/-- info: 'TDLean.PureReal.PZE308P17.terms_all' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P17.terms_all

/-- info: 'TDLean.PureReal.PZE308P18.re_zeta_ge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P18.re_zeta_ge

/-- info: 'TDLean.PureReal.PZE308P18.zok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P18.zok

/-- info: 'TDLean.PureReal.PZE308P18.terms_all' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P18.terms_all

/-- info: 'TDLean.PureReal.PZE308P19.re_zeta_ge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P19.re_zeta_ge

/-- info: 'TDLean.PureReal.PZE308P19.zok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P19.zok

/-- info: 'TDLean.PureReal.PZE308P19.terms_all' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P19.terms_all

/-- info: 'TDLean.PureReal.PZE308P20.re_zeta_ge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P20.re_zeta_ge

/-- info: 'TDLean.PureReal.PZE308P20.zok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P20.zok

/-- info: 'TDLean.PureReal.PZE308P20.terms_all' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P20.terms_all

/-- info: 'TDLean.PureReal.PZE308P21.re_zeta_ge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P21.re_zeta_ge

/-- info: 'TDLean.PureReal.PZE308P21.zok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P21.zok

/-- info: 'TDLean.PureReal.PZE308P21.terms_all' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P21.terms_all

/-- info: 'TDLean.PureReal.PZE308P22.re_zeta_ge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P22.re_zeta_ge

/-- info: 'TDLean.PureReal.PZE308P22.zok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P22.zok

/-- info: 'TDLean.PureReal.PZE308P22.terms_all' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P22.terms_all

/-- info: 'TDLean.PureReal.PZE308P23.re_zeta_ge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P23.re_zeta_ge

/-- info: 'TDLean.PureReal.PZE308P23.zok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P23.zok

/-- info: 'TDLean.PureReal.PZE308P23.terms_all' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P23.terms_all

/-- info: 'TDLean.PureReal.PZE308P24.re_zeta_ge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P24.re_zeta_ge

/-- info: 'TDLean.PureReal.PZE308P24.zok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P24.zok

/-- info: 'TDLean.PureReal.PZE308P24.terms_all' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P24.terms_all

/-- info: 'TDLean.PureReal.PZE308P25.re_zeta_ge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P25.re_zeta_ge

/-- info: 'TDLean.PureReal.PZE308P25.zok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P25.zok

/-- info: 'TDLean.PureReal.PZE308P25.terms_all' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P25.terms_all

/-- info: 'TDLean.PureReal.PZE308P26.re_zeta_ge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P26.re_zeta_ge

/-- info: 'TDLean.PureReal.PZE308P26.zok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P26.zok

/-- info: 'TDLean.PureReal.PZE308P26.terms_all' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P26.terms_all

/-- info: 'TDLean.PureReal.PZE308P27.re_zeta_ge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P27.re_zeta_ge

/-- info: 'TDLean.PureReal.PZE308P27.zok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P27.zok

/-- info: 'TDLean.PureReal.PZE308P27.terms_all' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P27.terms_all

/-- info: 'TDLean.PureReal.PZE308P28.re_zeta_ge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P28.re_zeta_ge

/-- info: 'TDLean.PureReal.PZE308P28.zok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P28.zok

/-- info: 'TDLean.PureReal.PZE308P28.terms_all' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P28.terms_all

/-- info: 'TDLean.PureReal.PZE308P29.re_zeta_ge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P29.re_zeta_ge

/-- info: 'TDLean.PureReal.PZE308P29.zok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P29.zok

/-- info: 'TDLean.PureReal.PZE308P29.terms_all' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P29.terms_all

/-- info: 'TDLean.PureReal.PZE308P30.re_zeta_ge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P30.re_zeta_ge

/-- info: 'TDLean.PureReal.PZE308P30.zok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P30.zok

/-- info: 'TDLean.PureReal.PZE308P30.terms_all' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P30.terms_all

/-- info: 'TDLean.PureReal.PZE308P31.re_zeta_ge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P31.re_zeta_ge

/-- info: 'TDLean.PureReal.PZE308P31.zok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P31.zok

/-- info: 'TDLean.PureReal.PZE308P31.terms_all' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P31.terms_all

/-- info: 'TDLean.PureReal.PZE308P32.re_zeta_ge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P32.re_zeta_ge

/-- info: 'TDLean.PureReal.PZE308P32.zok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P32.zok

/-- info: 'TDLean.PureReal.PZE308P32.terms_all' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P32.terms_all

/-- info: 'TDLean.PureReal.PZE308P33.re_zeta_ge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P33.re_zeta_ge

/-- info: 'TDLean.PureReal.PZE308P33.zok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P33.zok

/-- info: 'TDLean.PureReal.PZE308P33.terms_all' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P33.terms_all

/-- info: 'TDLean.PureReal.PZE308P34.re_zeta_ge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P34.re_zeta_ge

/-- info: 'TDLean.PureReal.PZE308P34.zok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P34.zok

/-- info: 'TDLean.PureReal.PZE308P34.terms_all' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P34.terms_all

/-- info: 'TDLean.PureReal.PZE308P35.re_zeta_ge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P35.re_zeta_ge

/-- info: 'TDLean.PureReal.PZE308P35.zok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P35.zok

/-- info: 'TDLean.PureReal.PZE308P35.terms_all' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P35.terms_all

/-- info: 'TDLean.PureReal.PZE308P36.re_zeta_ge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P36.re_zeta_ge

/-- info: 'TDLean.PureReal.PZE308P36.zok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P36.zok

/-- info: 'TDLean.PureReal.PZE308P36.terms_all' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P36.terms_all

/-- info: 'TDLean.PureReal.PZE308P37.re_zeta_ge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P37.re_zeta_ge

/-- info: 'TDLean.PureReal.PZE308P37.zok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P37.zok

/-- info: 'TDLean.PureReal.PZE308P37.terms_all' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P37.terms_all

/-- info: 'TDLean.PureReal.PZE308P38.re_zeta_ge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P38.re_zeta_ge

/-- info: 'TDLean.PureReal.PZE308P38.zok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P38.zok

/-- info: 'TDLean.PureReal.PZE308P38.terms_all' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P38.terms_all

/-- info: 'TDLean.PureReal.PZE308P39.re_zeta_ge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P39.re_zeta_ge

/-- info: 'TDLean.PureReal.PZE308P39.zok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P39.zok

/-- info: 'TDLean.PureReal.PZE308P39.terms_all' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P39.terms_all

/-- info: 'TDLean.PureReal.PZE308P40.re_zeta_ge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P40.re_zeta_ge

/-- info: 'TDLean.PureReal.PZE308P40.zok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P40.zok

/-- info: 'TDLean.PureReal.PZE308P40.terms_all' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P40.terms_all

/-- info: 'TDLean.PureReal.PZE308P41.re_zeta_ge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P41.re_zeta_ge

/-- info: 'TDLean.PureReal.PZE308P41.zok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P41.zok

/-- info: 'TDLean.PureReal.PZE308P41.terms_all' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P41.terms_all

/-- info: 'TDLean.PureReal.PZE308P42.re_zeta_ge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P42.re_zeta_ge

/-- info: 'TDLean.PureReal.PZE308P42.zok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P42.zok

/-- info: 'TDLean.PureReal.PZE308P42.terms_all' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P42.terms_all

/-- info: 'TDLean.PureReal.PZE308P43.re_zeta_ge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P43.re_zeta_ge

/-- info: 'TDLean.PureReal.PZE308P43.zok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P43.zok

/-- info: 'TDLean.PureReal.PZE308P43.terms_all' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P43.terms_all

/-- info: 'TDLean.PureReal.PZE308P44.re_zeta_ge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P44.re_zeta_ge

/-- info: 'TDLean.PureReal.PZE308P44.zok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P44.zok

/-- info: 'TDLean.PureReal.PZE308P44.terms_all' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P44.terms_all

/-- info: 'TDLean.PureReal.PZE308P45.re_zeta_ge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P45.re_zeta_ge

/-- info: 'TDLean.PureReal.PZE308P45.zok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P45.zok

/-- info: 'TDLean.PureReal.PZE308P45.terms_all' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P45.terms_all

/-- info: 'TDLean.PureReal.PZE308P46.re_zeta_ge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P46.re_zeta_ge

/-- info: 'TDLean.PureReal.PZE308P46.zok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P46.zok

/-- info: 'TDLean.PureReal.PZE308P46.terms_all' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P46.terms_all

/-- info: 'TDLean.PureReal.PZE308P47.re_zeta_ge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P47.re_zeta_ge

/-- info: 'TDLean.PureReal.PZE308P47.zok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P47.zok

/-- info: 'TDLean.PureReal.PZE308P47.terms_all' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P47.terms_all

/-- info: 'TDLean.PureReal.PZE308P48.re_zeta_ge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P48.re_zeta_ge

/-- info: 'TDLean.PureReal.PZE308P48.zok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P48.zok

/-- info: 'TDLean.PureReal.PZE308P48.terms_all' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P48.terms_all

/-- info: 'TDLean.PureReal.PZE308P49.re_zeta_ge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P49.re_zeta_ge

/-- info: 'TDLean.PureReal.PZE308P49.zok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P49.zok

/-- info: 'TDLean.PureReal.PZE308P49.terms_all' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P49.terms_all

/-- info: 'TDLean.PureReal.PZE308P50.re_zeta_ge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P50.re_zeta_ge

/-- info: 'TDLean.PureReal.PZE308P50.zok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P50.zok

/-- info: 'TDLean.PureReal.PZE308P50.terms_all' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P50.terms_all

/-- info: 'TDLean.PureReal.PZE308P51.re_zeta_ge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P51.re_zeta_ge

/-- info: 'TDLean.PureReal.PZE308P51.zok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P51.zok

/-- info: 'TDLean.PureReal.PZE308P51.terms_all' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P51.terms_all

/-- info: 'TDLean.PureReal.PZE308P52.re_zeta_ge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P52.re_zeta_ge

/-- info: 'TDLean.PureReal.PZE308P52.zok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P52.zok

/-- info: 'TDLean.PureReal.PZE308P52.terms_all' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZE308P52.terms_all
