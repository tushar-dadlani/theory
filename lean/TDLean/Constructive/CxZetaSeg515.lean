/-
  TDLean.Constructive.CxZetaSeg515 -- **Backlund's condition at height `103/2`: `Re ζ(σ + 103/2i) ≥ 1/2` for every real
  `σ ∈ [1/2, 2]`** (W575). The `41` overlapping σ-intervals of the pieces `CxZetaSeg515P0` … `P40` cover `[1/2, 2]`;
  a real `x` is placed in one of them by cotransitivity (`R.Lt.cotrans`, `Cx.ltQ`) along the chain of overlaps of width
  `1/1024`. Each piece is a kernel certificate uniform in `σ` (`Cx.zseg_re_lo`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxZetaSeg515P0
import TDLean.Constructive.CxZetaSeg515P1
import TDLean.Constructive.CxZetaSeg515P2
import TDLean.Constructive.CxZetaSeg515P3
import TDLean.Constructive.CxZetaSeg515P4
import TDLean.Constructive.CxZetaSeg515P5
import TDLean.Constructive.CxZetaSeg515P6
import TDLean.Constructive.CxZetaSeg515P7
import TDLean.Constructive.CxZetaSeg515P8
import TDLean.Constructive.CxZetaSeg515P9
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
import TDLean.Constructive.CxZetaSeg515P40

namespace TDLean.Constructive

open Q

namespace Cx

-- One kernel call per term; synchronous elaboration (asynchronous theorem elaboration makes each
-- `decide +kernel` slower by ~0.3 s per preceding theorem in the file: 45 min instead of 90 s here).
set_option Elab.async false
set_option linter.style.longLine false

abbrev t515 : Q := ⟨103, 2, by decide⟩

/-- **`1/2 ≤ Re ζ(x + 103/2i)` for every real `x ∈ [1/2, 2]`**, for any strip data of `ζ_C`. -/
theorem re_zeta_seg_515 {x : R} (hx1 : R.Le (R.ofQ (invSucc 1)) x) (hx2 : R.Le x (R.ofQ 2)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ t515⟩) (hS : R.Le (norm ⟨x, R.ofQ t515⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ t515⟩ (ofR (R.ofQ 1))) :
    R.Le (R.ofQ (invSucc 1)) (zetaC j S ⟨x, R.ofQ t515⟩ hs hS a).re := by
  rcases (ltQ (a := ⟨527, 1024, by decide⟩) (b := ⟨33, 64, by decide⟩) 2048 (by decide)).cotrans x with h1 | h1
  · rcases (ltQ (a := ⟨543, 1024, by decide⟩) (b := ⟨17, 32, by decide⟩) 2048 (by decide)).cotrans x with h2 | h2
    · rcases (ltQ (a := ⟨559, 1024, by decide⟩) (b := ⟨35, 64, by decide⟩) 2048 (by decide)).cotrans x with h3 | h3
      · rcases (ltQ (a := ⟨575, 1024, by decide⟩) (b := ⟨9, 16, by decide⟩) 2048 (by decide)).cotrans x with h4 | h4
        · rcases (ltQ (a := ⟨591, 1024, by decide⟩) (b := ⟨37, 64, by decide⟩) 2048 (by decide)).cotrans x with h5 | h5
          · rcases (ltQ (a := ⟨607, 1024, by decide⟩) (b := ⟨19, 32, by decide⟩) 2048 (by decide)).cotrans x with h6 | h6
            · rcases (ltQ (a := ⟨623, 1024, by decide⟩) (b := ⟨39, 64, by decide⟩) 2048 (by decide)).cotrans x with h7 | h7
              · rcases (ltQ (a := ⟨639, 1024, by decide⟩) (b := ⟨5, 8, by decide⟩) 2048 (by decide)).cotrans x with h8 | h8
                · rcases (ltQ (a := ⟨655, 1024, by decide⟩) (b := ⟨41, 64, by decide⟩) 2048 (by decide)).cotrans x with h9 | h9
                  · rcases (ltQ (a := ⟨671, 1024, by decide⟩) (b := ⟨21, 32, by decide⟩) 2048 (by decide)).cotrans x with h10 | h10
                    · rcases (ltQ (a := ⟨687, 1024, by decide⟩) (b := ⟨43, 64, by decide⟩) 2048 (by decide)).cotrans x with h11 | h11
                      · rcases (ltQ (a := ⟨703, 1024, by decide⟩) (b := ⟨11, 16, by decide⟩) 2048 (by decide)).cotrans x with h12 | h12
                        · rcases (ltQ (a := ⟨719, 1024, by decide⟩) (b := ⟨45, 64, by decide⟩) 2048 (by decide)).cotrans x with h13 | h13
                          · rcases (ltQ (a := ⟨751, 1024, by decide⟩) (b := ⟨47, 64, by decide⟩) 2048 (by decide)).cotrans x with h14 | h14
                            · rcases (ltQ (a := ⟨783, 1024, by decide⟩) (b := ⟨49, 64, by decide⟩) 2048 (by decide)).cotrans x with h15 | h15
                              · rcases (ltQ (a := ⟨815, 1024, by decide⟩) (b := ⟨51, 64, by decide⟩) 2048 (by decide)).cotrans x with h16 | h16
                                · rcases (ltQ (a := ⟨847, 1024, by decide⟩) (b := ⟨53, 64, by decide⟩) 2048 (by decide)).cotrans x with h17 | h17
                                  · rcases (ltQ (a := ⟨879, 1024, by decide⟩) (b := ⟨55, 64, by decide⟩) 2048 (by decide)).cotrans x with h18 | h18
                                    · rcases (ltQ (a := ⟨911, 1024, by decide⟩) (b := ⟨57, 64, by decide⟩) 2048 (by decide)).cotrans x with h19 | h19
                                      · rcases (ltQ (a := ⟨943, 1024, by decide⟩) (b := ⟨59, 64, by decide⟩) 2048 (by decide)).cotrans x with h20 | h20
                                        · rcases (ltQ (a := ⟨975, 1024, by decide⟩) (b := ⟨61, 64, by decide⟩) 2048 (by decide)).cotrans x with h21 | h21
                                          · rcases (ltQ (a := ⟨1007, 1024, by decide⟩) (b := ⟨63, 64, by decide⟩) 2048 (by decide)).cotrans x with h22 | h22
                                            · rcases (ltQ (a := ⟨1039, 1024, by decide⟩) (b := ⟨65, 64, by decide⟩) 2048 (by decide)).cotrans x with h23 | h23
                                              · rcases (ltQ (a := ⟨1071, 1024, by decide⟩) (b := ⟨67, 64, by decide⟩) 2048 (by decide)).cotrans x with h24 | h24
                                                · rcases (ltQ (a := ⟨1103, 1024, by decide⟩) (b := ⟨69, 64, by decide⟩) 2048 (by decide)).cotrans x with h25 | h25
                                                  · rcases (ltQ (a := ⟨1135, 1024, by decide⟩) (b := ⟨71, 64, by decide⟩) 2048 (by decide)).cotrans x with h26 | h26
                                                    · rcases (ltQ (a := ⟨1167, 1024, by decide⟩) (b := ⟨73, 64, by decide⟩) 2048 (by decide)).cotrans x with h27 | h27
                                                      · rcases (ltQ (a := ⟨1231, 1024, by decide⟩) (b := ⟨77, 64, by decide⟩) 2048 (by decide)).cotrans x with h28 | h28
                                                        · rcases (ltQ (a := ⟨1295, 1024, by decide⟩) (b := ⟨81, 64, by decide⟩) 2048 (by decide)).cotrans x with h29 | h29
                                                          · rcases (ltQ (a := ⟨1359, 1024, by decide⟩) (b := ⟨85, 64, by decide⟩) 2048 (by decide)).cotrans x with h30 | h30
                                                            · rcases (ltQ (a := ⟨1423, 1024, by decide⟩) (b := ⟨89, 64, by decide⟩) 2048 (by decide)).cotrans x with h31 | h31
                                                              · rcases (ltQ (a := ⟨1487, 1024, by decide⟩) (b := ⟨93, 64, by decide⟩) 2048 (by decide)).cotrans x with h32 | h32
                                                                · rcases (ltQ (a := ⟨1551, 1024, by decide⟩) (b := ⟨97, 64, by decide⟩) 2048 (by decide)).cotrans x with h33 | h33
                                                                  · rcases (ltQ (a := ⟨1615, 1024, by decide⟩) (b := ⟨101, 64, by decide⟩) 2048 (by decide)).cotrans x with h34 | h34
                                                                    · rcases (ltQ (a := ⟨1679, 1024, by decide⟩) (b := ⟨105, 64, by decide⟩) 2048 (by decide)).cotrans x with h35 | h35
                                                                      · rcases (ltQ (a := ⟨1743, 1024, by decide⟩) (b := ⟨109, 64, by decide⟩) 2048 (by decide)).cotrans x with h36 | h36
                                                                        · rcases (ltQ (a := ⟨1807, 1024, by decide⟩) (b := ⟨113, 64, by decide⟩) 2048 (by decide)).cotrans x with h37 | h37
                                                                          · rcases (ltQ (a := ⟨1871, 1024, by decide⟩) (b := ⟨117, 64, by decide⟩) 2048 (by decide)).cotrans x with h38 | h38
                                                                            · rcases (ltQ (a := ⟨1935, 1024, by decide⟩) (b := ⟨121, 64, by decide⟩) 2048 (by decide)).cotrans x with h39 | h39
                                                                              · rcases (ltQ (a := ⟨1999, 1024, by decide⟩) (b := ⟨125, 64, by decide⟩) 2048 (by decide)).cotrans x with h40 | h40
                                                                                · exact piece515_40 (R.le_of_lt h40) hx2 hs hS a
                                                                                · exact piece515_39 (R.le_of_lt h39) (R.le_of_lt h40) hs hS a
                                                                              · exact piece515_38 (R.le_of_lt h38) (R.le_of_lt h39) hs hS a
                                                                            · exact piece515_37 (R.le_of_lt h37) (R.le_of_lt h38) hs hS a
                                                                          · exact piece515_36 (R.le_of_lt h36) (R.le_of_lt h37) hs hS a
                                                                        · exact piece515_35 (R.le_of_lt h35) (R.le_of_lt h36) hs hS a
                                                                      · exact piece515_34 (R.le_of_lt h34) (R.le_of_lt h35) hs hS a
                                                                    · exact piece515_33 (R.le_of_lt h33) (R.le_of_lt h34) hs hS a
                                                                  · exact piece515_32 (R.le_of_lt h32) (R.le_of_lt h33) hs hS a
                                                                · exact piece515_31 (R.le_of_lt h31) (R.le_of_lt h32) hs hS a
                                                              · exact piece515_30 (R.le_of_lt h30) (R.le_of_lt h31) hs hS a
                                                            · exact piece515_29 (R.le_of_lt h29) (R.le_of_lt h30) hs hS a
                                                          · exact piece515_28 (R.le_of_lt h28) (R.le_of_lt h29) hs hS a
                                                        · exact piece515_27 (R.le_of_lt h27) (R.le_of_lt h28) hs hS a
                                                      · exact piece515_26 (R.le_of_lt h26) (R.le_of_lt h27) hs hS a
                                                    · exact piece515_25 (R.le_of_lt h25) (R.le_of_lt h26) hs hS a
                                                  · exact piece515_24 (R.le_of_lt h24) (R.le_of_lt h25) hs hS a
                                                · exact piece515_23 (R.le_of_lt h23) (R.le_of_lt h24) hs hS a
                                              · exact piece515_22 (R.le_of_lt h22) (R.le_of_lt h23) hs hS a
                                            · exact piece515_21 (R.le_of_lt h21) (R.le_of_lt h22) hs hS a
                                          · exact piece515_20 (R.le_of_lt h20) (R.le_of_lt h21) hs hS a
                                        · exact piece515_19 (R.le_of_lt h19) (R.le_of_lt h20) hs hS a
                                      · exact piece515_18 (R.le_of_lt h18) (R.le_of_lt h19) hs hS a
                                    · exact piece515_17 (R.le_of_lt h17) (R.le_of_lt h18) hs hS a
                                  · exact piece515_16 (R.le_of_lt h16) (R.le_of_lt h17) hs hS a
                                · exact piece515_15 (R.le_of_lt h15) (R.le_of_lt h16) hs hS a
                              · exact piece515_14 (R.le_of_lt h14) (R.le_of_lt h15) hs hS a
                            · exact piece515_13 (R.le_of_lt h13) (R.le_of_lt h14) hs hS a
                          · exact piece515_12 (R.le_of_lt h12) (R.le_of_lt h13) hs hS a
                        · exact piece515_11 (R.le_of_lt h11) (R.le_of_lt h12) hs hS a
                      · exact piece515_10 (R.le_of_lt h10) (R.le_of_lt h11) hs hS a
                    · exact piece515_9 (R.le_of_lt h9) (R.le_of_lt h10) hs hS a
                  · exact piece515_8 (R.le_of_lt h8) (R.le_of_lt h9) hs hS a
                · exact piece515_7 (R.le_of_lt h7) (R.le_of_lt h8) hs hS a
              · exact piece515_6 (R.le_of_lt h6) (R.le_of_lt h7) hs hS a
            · exact piece515_5 (R.le_of_lt h5) (R.le_of_lt h6) hs hS a
          · exact piece515_4 (R.le_of_lt h4) (R.le_of_lt h5) hs hS a
        · exact piece515_3 (R.le_of_lt h3) (R.le_of_lt h4) hs hS a
      · exact piece515_2 (R.le_of_lt h2) (R.le_of_lt h3) hs hS a
    · exact piece515_1 (R.le_of_lt h1) (R.le_of_lt h2) hs hS a
  · exact piece515_0 hx1 (R.le_of_lt h1) hs hS a

end Cx

end TDLean.Constructive
