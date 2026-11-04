/-
  TDLean.Constructive.CxZetaSeg235 -- **Backlund's condition at height `235`: `Re ζ(σ + 235i) ≥ 1/2` for every real
  `σ ∈ [1/2, 33/16]`** (W700, generator of W575). The `34` overlapping σ-intervals of the pieces `CxZetaSeg235P0` … `P33` cover it;
  a real `x` is placed in one of them by cotransitivity (`R.Lt.cotrans`, `Cx.ltQ`) along the chain of overlaps of width
  `1/1024`. Each piece is a kernel certificate uniform in `σ` (`Cx.zseg_re_lo`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxZetaSeg235P0
import TDLean.Constructive.CxZetaSeg235P1
import TDLean.Constructive.CxZetaSeg235P2
import TDLean.Constructive.CxZetaSeg235P3
import TDLean.Constructive.CxZetaSeg235P4
import TDLean.Constructive.CxZetaSeg235P5
import TDLean.Constructive.CxZetaSeg235P6
import TDLean.Constructive.CxZetaSeg235P7
import TDLean.Constructive.CxZetaSeg235P8
import TDLean.Constructive.CxZetaSeg235P9
import TDLean.Constructive.CxZetaSeg235P10
import TDLean.Constructive.CxZetaSeg235P11
import TDLean.Constructive.CxZetaSeg235P12
import TDLean.Constructive.CxZetaSeg235P13
import TDLean.Constructive.CxZetaSeg235P14
import TDLean.Constructive.CxZetaSeg235P15
import TDLean.Constructive.CxZetaSeg235P16
import TDLean.Constructive.CxZetaSeg235P17
import TDLean.Constructive.CxZetaSeg235P18
import TDLean.Constructive.CxZetaSeg235P19
import TDLean.Constructive.CxZetaSeg235P20
import TDLean.Constructive.CxZetaSeg235P21
import TDLean.Constructive.CxZetaSeg235P22
import TDLean.Constructive.CxZetaSeg235P23
import TDLean.Constructive.CxZetaSeg235P24
import TDLean.Constructive.CxZetaSeg235P25
import TDLean.Constructive.CxZetaSeg235P26
import TDLean.Constructive.CxZetaSeg235P27
import TDLean.Constructive.CxZetaSeg235P28
import TDLean.Constructive.CxZetaSeg235P29
import TDLean.Constructive.CxZetaSeg235P30
import TDLean.Constructive.CxZetaSeg235P31
import TDLean.Constructive.CxZetaSeg235P32
import TDLean.Constructive.CxZetaSeg235P33

namespace TDLean.Constructive

open Q

namespace Cx

-- One kernel call per term; synchronous elaboration (asynchronous theorem elaboration makes each
-- `decide +kernel` slower by ~0.3 s per preceding theorem in the file: 45 min instead of 90 s here).
set_option Elab.async false
set_option linter.style.longLine false
set_option maxRecDepth 20000

abbrev ts235 : Q := (235 : Q)

/-- **`1/2 ≤ Re ζ(x + 235i)` for every real `x ∈ [1/2, 33/16]`**, for any strip data of `ζ_C`. -/
theorem re_zeta_seg_235 {x : R} (hx1 : R.Le (R.ofQ (invSucc 1)) x) (hx2 : R.Le x (R.ofQ ⟨33, 16, by decide⟩)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ ts235⟩) (hS : R.Le (norm ⟨x, R.ofQ ts235⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ ts235⟩ (ofR (R.ofQ 1))) :
    R.Le (R.ofQ (invSucc 1)) (zetaC j S ⟨x, R.ofQ ts235⟩ hs hS a).re := by
  rcases (ltQ (a := ⟨527, 1024, by decide⟩) (b := ⟨33, 64, by decide⟩) 2048 (by decide)).cotrans x with h1 | h1
  · rcases (ltQ (a := ⟨543, 1024, by decide⟩) (b := ⟨17, 32, by decide⟩) 2048 (by decide)).cotrans x with h2 | h2
    · rcases (ltQ (a := ⟨559, 1024, by decide⟩) (b := ⟨35, 64, by decide⟩) 2048 (by decide)).cotrans x with h3 | h3
      · rcases (ltQ (a := ⟨575, 1024, by decide⟩) (b := ⟨9, 16, by decide⟩) 2048 (by decide)).cotrans x with h4 | h4
        · rcases (ltQ (a := ⟨591, 1024, by decide⟩) (b := ⟨37, 64, by decide⟩) 2048 (by decide)).cotrans x with h5 | h5
          · rcases (ltQ (a := ⟨607, 1024, by decide⟩) (b := ⟨19, 32, by decide⟩) 2048 (by decide)).cotrans x with h6 | h6
            · rcases (ltQ (a := ⟨639, 1024, by decide⟩) (b := ⟨5, 8, by decide⟩) 2048 (by decide)).cotrans x with h7 | h7
              · rcases (ltQ (a := ⟨671, 1024, by decide⟩) (b := ⟨21, 32, by decide⟩) 2048 (by decide)).cotrans x with h8 | h8
                · rcases (ltQ (a := ⟨703, 1024, by decide⟩) (b := ⟨11, 16, by decide⟩) 2048 (by decide)).cotrans x with h9 | h9
                  · rcases (ltQ (a := ⟨735, 1024, by decide⟩) (b := ⟨23, 32, by decide⟩) 2048 (by decide)).cotrans x with h10 | h10
                    · rcases (ltQ (a := ⟨767, 1024, by decide⟩) (b := ⟨3, 4, by decide⟩) 2048 (by decide)).cotrans x with h11 | h11
                      · rcases (ltQ (a := ⟨799, 1024, by decide⟩) (b := ⟨25, 32, by decide⟩) 2048 (by decide)).cotrans x with h12 | h12
                        · rcases (ltQ (a := ⟨831, 1024, by decide⟩) (b := ⟨13, 16, by decide⟩) 2048 (by decide)).cotrans x with h13 | h13
                          · rcases (ltQ (a := ⟨863, 1024, by decide⟩) (b := ⟨27, 32, by decide⟩) 2048 (by decide)).cotrans x with h14 | h14
                            · rcases (ltQ (a := ⟨927, 1024, by decide⟩) (b := ⟨29, 32, by decide⟩) 2048 (by decide)).cotrans x with h15 | h15
                              · rcases (ltQ (a := ⟨991, 1024, by decide⟩) (b := ⟨31, 32, by decide⟩) 2048 (by decide)).cotrans x with h16 | h16
                                · rcases (ltQ (a := ⟨1055, 1024, by decide⟩) (b := ⟨33, 32, by decide⟩) 2048 (by decide)).cotrans x with h17 | h17
                                  · rcases (ltQ (a := ⟨1119, 1024, by decide⟩) (b := ⟨35, 32, by decide⟩) 2048 (by decide)).cotrans x with h18 | h18
                                    · rcases (ltQ (a := ⟨1183, 1024, by decide⟩) (b := ⟨37, 32, by decide⟩) 2048 (by decide)).cotrans x with h19 | h19
                                      · rcases (ltQ (a := ⟨1247, 1024, by decide⟩) (b := ⟨39, 32, by decide⟩) 2048 (by decide)).cotrans x with h20 | h20
                                        · rcases (ltQ (a := ⟨1311, 1024, by decide⟩) (b := ⟨41, 32, by decide⟩) 2048 (by decide)).cotrans x with h21 | h21
                                          · rcases (ltQ (a := ⟨1375, 1024, by decide⟩) (b := ⟨43, 32, by decide⟩) 2048 (by decide)).cotrans x with h22 | h22
                                            · rcases (ltQ (a := ⟨1439, 1024, by decide⟩) (b := ⟨45, 32, by decide⟩) 2048 (by decide)).cotrans x with h23 | h23
                                              · rcases (ltQ (a := ⟨1503, 1024, by decide⟩) (b := ⟨47, 32, by decide⟩) 2048 (by decide)).cotrans x with h24 | h24
                                                · rcases (ltQ (a := ⟨1567, 1024, by decide⟩) (b := ⟨49, 32, by decide⟩) 2048 (by decide)).cotrans x with h25 | h25
                                                  · rcases (ltQ (a := ⟨1631, 1024, by decide⟩) (b := ⟨51, 32, by decide⟩) 2048 (by decide)).cotrans x with h26 | h26
                                                    · rcases (ltQ (a := ⟨1695, 1024, by decide⟩) (b := ⟨53, 32, by decide⟩) 2048 (by decide)).cotrans x with h27 | h27
                                                      · rcases (ltQ (a := ⟨1759, 1024, by decide⟩) (b := ⟨55, 32, by decide⟩) 2048 (by decide)).cotrans x with h28 | h28
                                                        · rcases (ltQ (a := ⟨1823, 1024, by decide⟩) (b := ⟨57, 32, by decide⟩) 2048 (by decide)).cotrans x with h29 | h29
                                                          · rcases (ltQ (a := ⟨1887, 1024, by decide⟩) (b := ⟨59, 32, by decide⟩) 2048 (by decide)).cotrans x with h30 | h30
                                                            · rcases (ltQ (a := ⟨1951, 1024, by decide⟩) (b := ⟨61, 32, by decide⟩) 2048 (by decide)).cotrans x with h31 | h31
                                                              · rcases (ltQ (a := ⟨2015, 1024, by decide⟩) (b := ⟨63, 32, by decide⟩) 2048 (by decide)).cotrans x with h32 | h32
                                                                · rcases (ltQ (a := ⟨2079, 1024, by decide⟩) (b := ⟨65, 32, by decide⟩) 2048 (by decide)).cotrans x with h33 | h33
                                                                  · exact piece235_33 (R.le_of_lt h33) hx2 hs hS a
                                                                  · exact piece235_32 (R.le_of_lt h32) (R.le_of_lt h33) hs hS a
                                                                · exact piece235_31 (R.le_of_lt h31) (R.le_of_lt h32) hs hS a
                                                              · exact piece235_30 (R.le_of_lt h30) (R.le_of_lt h31) hs hS a
                                                            · exact piece235_29 (R.le_of_lt h29) (R.le_of_lt h30) hs hS a
                                                          · exact piece235_28 (R.le_of_lt h28) (R.le_of_lt h29) hs hS a
                                                        · exact piece235_27 (R.le_of_lt h27) (R.le_of_lt h28) hs hS a
                                                      · exact piece235_26 (R.le_of_lt h26) (R.le_of_lt h27) hs hS a
                                                    · exact piece235_25 (R.le_of_lt h25) (R.le_of_lt h26) hs hS a
                                                  · exact piece235_24 (R.le_of_lt h24) (R.le_of_lt h25) hs hS a
                                                · exact piece235_23 (R.le_of_lt h23) (R.le_of_lt h24) hs hS a
                                              · exact piece235_22 (R.le_of_lt h22) (R.le_of_lt h23) hs hS a
                                            · exact piece235_21 (R.le_of_lt h21) (R.le_of_lt h22) hs hS a
                                          · exact piece235_20 (R.le_of_lt h20) (R.le_of_lt h21) hs hS a
                                        · exact piece235_19 (R.le_of_lt h19) (R.le_of_lt h20) hs hS a
                                      · exact piece235_18 (R.le_of_lt h18) (R.le_of_lt h19) hs hS a
                                    · exact piece235_17 (R.le_of_lt h17) (R.le_of_lt h18) hs hS a
                                  · exact piece235_16 (R.le_of_lt h16) (R.le_of_lt h17) hs hS a
                                · exact piece235_15 (R.le_of_lt h15) (R.le_of_lt h16) hs hS a
                              · exact piece235_14 (R.le_of_lt h14) (R.le_of_lt h15) hs hS a
                            · exact piece235_13 (R.le_of_lt h13) (R.le_of_lt h14) hs hS a
                          · exact piece235_12 (R.le_of_lt h12) (R.le_of_lt h13) hs hS a
                        · exact piece235_11 (R.le_of_lt h11) (R.le_of_lt h12) hs hS a
                      · exact piece235_10 (R.le_of_lt h10) (R.le_of_lt h11) hs hS a
                    · exact piece235_9 (R.le_of_lt h9) (R.le_of_lt h10) hs hS a
                  · exact piece235_8 (R.le_of_lt h8) (R.le_of_lt h9) hs hS a
                · exact piece235_7 (R.le_of_lt h7) (R.le_of_lt h8) hs hS a
              · exact piece235_6 (R.le_of_lt h6) (R.le_of_lt h7) hs hS a
            · exact piece235_5 (R.le_of_lt h5) (R.le_of_lt h6) hs hS a
          · exact piece235_4 (R.le_of_lt h4) (R.le_of_lt h5) hs hS a
        · exact piece235_3 (R.le_of_lt h3) (R.le_of_lt h4) hs hS a
      · exact piece235_2 (R.le_of_lt h2) (R.le_of_lt h3) hs hS a
    · exact piece235_1 (R.le_of_lt h1) (R.le_of_lt h2) hs hS a
  · exact piece235_0 hx1 (R.le_of_lt h1) hs hS a

end Cx

end TDLean.Constructive
