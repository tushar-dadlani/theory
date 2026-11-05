/-
  TDLean.Constructive.CxZetaSeg344 -- **Backlund's condition at height `344`: `Re ζ(σ + 344i) ≥ 1/2` for every real
  `σ ∈ [1/2, 33/16]`** (W692, generator of W575). The `52` overlapping σ-intervals of the pieces `CxZetaSeg344P0` … `P51` cover it;
  a real `x` is placed in one of them by cotransitivity (`R.Lt.cotrans`, `Cx.ltQ`) along the chain of overlaps of width
  `1/1024`. Each piece is a kernel certificate uniform in `σ` (`Cx.zseg_re_lo`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxZetaSeg344P0
import TDLean.Constructive.CxZetaSeg344P1
import TDLean.Constructive.CxZetaSeg344P2
import TDLean.Constructive.CxZetaSeg344P3
import TDLean.Constructive.CxZetaSeg344P4
import TDLean.Constructive.CxZetaSeg344P5
import TDLean.Constructive.CxZetaSeg344P6
import TDLean.Constructive.CxZetaSeg344P7
import TDLean.Constructive.CxZetaSeg344P8
import TDLean.Constructive.CxZetaSeg344P9
import TDLean.Constructive.CxZetaSeg344P10
import TDLean.Constructive.CxZetaSeg344P11
import TDLean.Constructive.CxZetaSeg344P12
import TDLean.Constructive.CxZetaSeg344P13
import TDLean.Constructive.CxZetaSeg344P14
import TDLean.Constructive.CxZetaSeg344P15
import TDLean.Constructive.CxZetaSeg344P16
import TDLean.Constructive.CxZetaSeg344P17
import TDLean.Constructive.CxZetaSeg344P18
import TDLean.Constructive.CxZetaSeg344P19
import TDLean.Constructive.CxZetaSeg344P20
import TDLean.Constructive.CxZetaSeg344P21
import TDLean.Constructive.CxZetaSeg344P22
import TDLean.Constructive.CxZetaSeg344P23
import TDLean.Constructive.CxZetaSeg344P24
import TDLean.Constructive.CxZetaSeg344P25
import TDLean.Constructive.CxZetaSeg344P26
import TDLean.Constructive.CxZetaSeg344P27
import TDLean.Constructive.CxZetaSeg344P28
import TDLean.Constructive.CxZetaSeg344P29
import TDLean.Constructive.CxZetaSeg344P30
import TDLean.Constructive.CxZetaSeg344P31
import TDLean.Constructive.CxZetaSeg344P32
import TDLean.Constructive.CxZetaSeg344P33
import TDLean.Constructive.CxZetaSeg344P34
import TDLean.Constructive.CxZetaSeg344P35
import TDLean.Constructive.CxZetaSeg344P36
import TDLean.Constructive.CxZetaSeg344P37
import TDLean.Constructive.CxZetaSeg344P38
import TDLean.Constructive.CxZetaSeg344P39
import TDLean.Constructive.CxZetaSeg344P40
import TDLean.Constructive.CxZetaSeg344P41
import TDLean.Constructive.CxZetaSeg344P42
import TDLean.Constructive.CxZetaSeg344P43
import TDLean.Constructive.CxZetaSeg344P44
import TDLean.Constructive.CxZetaSeg344P45
import TDLean.Constructive.CxZetaSeg344P46
import TDLean.Constructive.CxZetaSeg344P47
import TDLean.Constructive.CxZetaSeg344P48
import TDLean.Constructive.CxZetaSeg344P49
import TDLean.Constructive.CxZetaSeg344P50
import TDLean.Constructive.CxZetaSeg344P51

namespace TDLean.Constructive

open Q

namespace Cx

-- One kernel call per term; synchronous elaboration (asynchronous theorem elaboration makes each
-- `decide +kernel` slower by ~0.3 s per preceding theorem in the file: 45 min instead of 90 s here).
set_option Elab.async false
set_option linter.style.longLine false
set_option maxRecDepth 20000

abbrev t344 : Q := (344 : Q)

/-- **`1/2 ≤ Re ζ(x + 344i)` for every real `x ∈ [1/2, 33/16]`**, for any strip data of `ζ_C`. -/
theorem re_zeta_seg_344 {x : R} (hx1 : R.Le (R.ofQ (invSucc 1)) x) (hx2 : R.Le x (R.ofQ ⟨33, 16, by decide⟩)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ t344⟩) (hS : R.Le (norm ⟨x, R.ofQ t344⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ t344⟩ (ofR (R.ofQ 1))) :
    R.Le (R.ofQ (invSucc 1)) (zetaC j S ⟨x, R.ofQ t344⟩ hs hS a).re := by
  rcases (ltQ (a := ⟨519, 1024, by decide⟩) (b := ⟨65, 128, by decide⟩) 2048 (by decide)).cotrans x with h1 | h1
  · rcases (ltQ (a := ⟨527, 1024, by decide⟩) (b := ⟨33, 64, by decide⟩) 2048 (by decide)).cotrans x with h2 | h2
    · rcases (ltQ (a := ⟨535, 1024, by decide⟩) (b := ⟨67, 128, by decide⟩) 2048 (by decide)).cotrans x with h3 | h3
      · rcases (ltQ (a := ⟨543, 1024, by decide⟩) (b := ⟨17, 32, by decide⟩) 2048 (by decide)).cotrans x with h4 | h4
        · rcases (ltQ (a := ⟨551, 1024, by decide⟩) (b := ⟨69, 128, by decide⟩) 2048 (by decide)).cotrans x with h5 | h5
          · rcases (ltQ (a := ⟨559, 1024, by decide⟩) (b := ⟨35, 64, by decide⟩) 2048 (by decide)).cotrans x with h6 | h6
            · rcases (ltQ (a := ⟨567, 1024, by decide⟩) (b := ⟨71, 128, by decide⟩) 2048 (by decide)).cotrans x with h7 | h7
              · rcases (ltQ (a := ⟨575, 1024, by decide⟩) (b := ⟨9, 16, by decide⟩) 2048 (by decide)).cotrans x with h8 | h8
                · rcases (ltQ (a := ⟨583, 1024, by decide⟩) (b := ⟨73, 128, by decide⟩) 2048 (by decide)).cotrans x with h9 | h9
                  · rcases (ltQ (a := ⟨591, 1024, by decide⟩) (b := ⟨37, 64, by decide⟩) 2048 (by decide)).cotrans x with h10 | h10
                    · rcases (ltQ (a := ⟨599, 1024, by decide⟩) (b := ⟨75, 128, by decide⟩) 2048 (by decide)).cotrans x with h11 | h11
                      · rcases (ltQ (a := ⟨607, 1024, by decide⟩) (b := ⟨19, 32, by decide⟩) 2048 (by decide)).cotrans x with h12 | h12
                        · rcases (ltQ (a := ⟨615, 1024, by decide⟩) (b := ⟨77, 128, by decide⟩) 2048 (by decide)).cotrans x with h13 | h13
                          · rcases (ltQ (a := ⟨623, 1024, by decide⟩) (b := ⟨39, 64, by decide⟩) 2048 (by decide)).cotrans x with h14 | h14
                            · rcases (ltQ (a := ⟨631, 1024, by decide⟩) (b := ⟨79, 128, by decide⟩) 2048 (by decide)).cotrans x with h15 | h15
                              · rcases (ltQ (a := ⟨639, 1024, by decide⟩) (b := ⟨5, 8, by decide⟩) 2048 (by decide)).cotrans x with h16 | h16
                                · rcases (ltQ (a := ⟨647, 1024, by decide⟩) (b := ⟨81, 128, by decide⟩) 2048 (by decide)).cotrans x with h17 | h17
                                  · rcases (ltQ (a := ⟨655, 1024, by decide⟩) (b := ⟨41, 64, by decide⟩) 2048 (by decide)).cotrans x with h18 | h18
                                    · rcases (ltQ (a := ⟨671, 1024, by decide⟩) (b := ⟨21, 32, by decide⟩) 2048 (by decide)).cotrans x with h19 | h19
                                      · rcases (ltQ (a := ⟨687, 1024, by decide⟩) (b := ⟨43, 64, by decide⟩) 2048 (by decide)).cotrans x with h20 | h20
                                        · rcases (ltQ (a := ⟨703, 1024, by decide⟩) (b := ⟨11, 16, by decide⟩) 2048 (by decide)).cotrans x with h21 | h21
                                          · rcases (ltQ (a := ⟨719, 1024, by decide⟩) (b := ⟨45, 64, by decide⟩) 2048 (by decide)).cotrans x with h22 | h22
                                            · rcases (ltQ (a := ⟨735, 1024, by decide⟩) (b := ⟨23, 32, by decide⟩) 2048 (by decide)).cotrans x with h23 | h23
                                              · rcases (ltQ (a := ⟨751, 1024, by decide⟩) (b := ⟨47, 64, by decide⟩) 2048 (by decide)).cotrans x with h24 | h24
                                                · rcases (ltQ (a := ⟨767, 1024, by decide⟩) (b := ⟨3, 4, by decide⟩) 2048 (by decide)).cotrans x with h25 | h25
                                                  · rcases (ltQ (a := ⟨783, 1024, by decide⟩) (b := ⟨49, 64, by decide⟩) 2048 (by decide)).cotrans x with h26 | h26
                                                    · rcases (ltQ (a := ⟨799, 1024, by decide⟩) (b := ⟨25, 32, by decide⟩) 2048 (by decide)).cotrans x with h27 | h27
                                                      · rcases (ltQ (a := ⟨815, 1024, by decide⟩) (b := ⟨51, 64, by decide⟩) 2048 (by decide)).cotrans x with h28 | h28
                                                        · rcases (ltQ (a := ⟨831, 1024, by decide⟩) (b := ⟨13, 16, by decide⟩) 2048 (by decide)).cotrans x with h29 | h29
                                                          · rcases (ltQ (a := ⟨863, 1024, by decide⟩) (b := ⟨27, 32, by decide⟩) 2048 (by decide)).cotrans x with h30 | h30
                                                            · rcases (ltQ (a := ⟨895, 1024, by decide⟩) (b := ⟨7, 8, by decide⟩) 2048 (by decide)).cotrans x with h31 | h31
                                                              · rcases (ltQ (a := ⟨927, 1024, by decide⟩) (b := ⟨29, 32, by decide⟩) 2048 (by decide)).cotrans x with h32 | h32
                                                                · rcases (ltQ (a := ⟨959, 1024, by decide⟩) (b := ⟨15, 16, by decide⟩) 2048 (by decide)).cotrans x with h33 | h33
                                                                  · rcases (ltQ (a := ⟨991, 1024, by decide⟩) (b := ⟨31, 32, by decide⟩) 2048 (by decide)).cotrans x with h34 | h34
                                                                    · rcases (ltQ (a := ⟨1023, 1024, by decide⟩) (b := (1 : Q)) 2048 (by decide)).cotrans x with h35 | h35
                                                                      · rcases (ltQ (a := ⟨1087, 1024, by decide⟩) (b := ⟨17, 16, by decide⟩) 2048 (by decide)).cotrans x with h36 | h36
                                                                        · rcases (ltQ (a := ⟨1151, 1024, by decide⟩) (b := ⟨9, 8, by decide⟩) 2048 (by decide)).cotrans x with h37 | h37
                                                                          · rcases (ltQ (a := ⟨1215, 1024, by decide⟩) (b := ⟨19, 16, by decide⟩) 2048 (by decide)).cotrans x with h38 | h38
                                                                            · rcases (ltQ (a := ⟨1279, 1024, by decide⟩) (b := ⟨5, 4, by decide⟩) 2048 (by decide)).cotrans x with h39 | h39
                                                                              · rcases (ltQ (a := ⟨1343, 1024, by decide⟩) (b := ⟨21, 16, by decide⟩) 2048 (by decide)).cotrans x with h40 | h40
                                                                                · rcases (ltQ (a := ⟨1407, 1024, by decide⟩) (b := ⟨11, 8, by decide⟩) 2048 (by decide)).cotrans x with h41 | h41
                                                                                  · rcases (ltQ (a := ⟨1471, 1024, by decide⟩) (b := ⟨23, 16, by decide⟩) 2048 (by decide)).cotrans x with h42 | h42
                                                                                    · rcases (ltQ (a := ⟨1535, 1024, by decide⟩) (b := ⟨3, 2, by decide⟩) 2048 (by decide)).cotrans x with h43 | h43
                                                                                      · rcases (ltQ (a := ⟨1599, 1024, by decide⟩) (b := ⟨25, 16, by decide⟩) 2048 (by decide)).cotrans x with h44 | h44
                                                                                        · rcases (ltQ (a := ⟨1663, 1024, by decide⟩) (b := ⟨13, 8, by decide⟩) 2048 (by decide)).cotrans x with h45 | h45
                                                                                          · rcases (ltQ (a := ⟨1727, 1024, by decide⟩) (b := ⟨27, 16, by decide⟩) 2048 (by decide)).cotrans x with h46 | h46
                                                                                            · rcases (ltQ (a := ⟨1791, 1024, by decide⟩) (b := ⟨7, 4, by decide⟩) 2048 (by decide)).cotrans x with h47 | h47
                                                                                              · rcases (ltQ (a := ⟨1855, 1024, by decide⟩) (b := ⟨29, 16, by decide⟩) 2048 (by decide)).cotrans x with h48 | h48
                                                                                                · rcases (ltQ (a := ⟨1919, 1024, by decide⟩) (b := ⟨15, 8, by decide⟩) 2048 (by decide)).cotrans x with h49 | h49
                                                                                                  · rcases (ltQ (a := ⟨1983, 1024, by decide⟩) (b := ⟨31, 16, by decide⟩) 2048 (by decide)).cotrans x with h50 | h50
                                                                                                    · rcases (ltQ (a := ⟨2047, 1024, by decide⟩) (b := (2 : Q)) 2048 (by decide)).cotrans x with h51 | h51
                                                                                                      · exact piece344_51 (R.le_of_lt h51) hx2 hs hS a
                                                                                                      · exact piece344_50 (R.le_of_lt h50) (R.le_of_lt h51) hs hS a
                                                                                                    · exact piece344_49 (R.le_of_lt h49) (R.le_of_lt h50) hs hS a
                                                                                                  · exact piece344_48 (R.le_of_lt h48) (R.le_of_lt h49) hs hS a
                                                                                                · exact piece344_47 (R.le_of_lt h47) (R.le_of_lt h48) hs hS a
                                                                                              · exact piece344_46 (R.le_of_lt h46) (R.le_of_lt h47) hs hS a
                                                                                            · exact piece344_45 (R.le_of_lt h45) (R.le_of_lt h46) hs hS a
                                                                                          · exact piece344_44 (R.le_of_lt h44) (R.le_of_lt h45) hs hS a
                                                                                        · exact piece344_43 (R.le_of_lt h43) (R.le_of_lt h44) hs hS a
                                                                                      · exact piece344_42 (R.le_of_lt h42) (R.le_of_lt h43) hs hS a
                                                                                    · exact piece344_41 (R.le_of_lt h41) (R.le_of_lt h42) hs hS a
                                                                                  · exact piece344_40 (R.le_of_lt h40) (R.le_of_lt h41) hs hS a
                                                                                · exact piece344_39 (R.le_of_lt h39) (R.le_of_lt h40) hs hS a
                                                                              · exact piece344_38 (R.le_of_lt h38) (R.le_of_lt h39) hs hS a
                                                                            · exact piece344_37 (R.le_of_lt h37) (R.le_of_lt h38) hs hS a
                                                                          · exact piece344_36 (R.le_of_lt h36) (R.le_of_lt h37) hs hS a
                                                                        · exact piece344_35 (R.le_of_lt h35) (R.le_of_lt h36) hs hS a
                                                                      · exact piece344_34 (R.le_of_lt h34) (R.le_of_lt h35) hs hS a
                                                                    · exact piece344_33 (R.le_of_lt h33) (R.le_of_lt h34) hs hS a
                                                                  · exact piece344_32 (R.le_of_lt h32) (R.le_of_lt h33) hs hS a
                                                                · exact piece344_31 (R.le_of_lt h31) (R.le_of_lt h32) hs hS a
                                                              · exact piece344_30 (R.le_of_lt h30) (R.le_of_lt h31) hs hS a
                                                            · exact piece344_29 (R.le_of_lt h29) (R.le_of_lt h30) hs hS a
                                                          · exact piece344_28 (R.le_of_lt h28) (R.le_of_lt h29) hs hS a
                                                        · exact piece344_27 (R.le_of_lt h27) (R.le_of_lt h28) hs hS a
                                                      · exact piece344_26 (R.le_of_lt h26) (R.le_of_lt h27) hs hS a
                                                    · exact piece344_25 (R.le_of_lt h25) (R.le_of_lt h26) hs hS a
                                                  · exact piece344_24 (R.le_of_lt h24) (R.le_of_lt h25) hs hS a
                                                · exact piece344_23 (R.le_of_lt h23) (R.le_of_lt h24) hs hS a
                                              · exact piece344_22 (R.le_of_lt h22) (R.le_of_lt h23) hs hS a
                                            · exact piece344_21 (R.le_of_lt h21) (R.le_of_lt h22) hs hS a
                                          · exact piece344_20 (R.le_of_lt h20) (R.le_of_lt h21) hs hS a
                                        · exact piece344_19 (R.le_of_lt h19) (R.le_of_lt h20) hs hS a
                                      · exact piece344_18 (R.le_of_lt h18) (R.le_of_lt h19) hs hS a
                                    · exact piece344_17 (R.le_of_lt h17) (R.le_of_lt h18) hs hS a
                                  · exact piece344_16 (R.le_of_lt h16) (R.le_of_lt h17) hs hS a
                                · exact piece344_15 (R.le_of_lt h15) (R.le_of_lt h16) hs hS a
                              · exact piece344_14 (R.le_of_lt h14) (R.le_of_lt h15) hs hS a
                            · exact piece344_13 (R.le_of_lt h13) (R.le_of_lt h14) hs hS a
                          · exact piece344_12 (R.le_of_lt h12) (R.le_of_lt h13) hs hS a
                        · exact piece344_11 (R.le_of_lt h11) (R.le_of_lt h12) hs hS a
                      · exact piece344_10 (R.le_of_lt h10) (R.le_of_lt h11) hs hS a
                    · exact piece344_9 (R.le_of_lt h9) (R.le_of_lt h10) hs hS a
                  · exact piece344_8 (R.le_of_lt h8) (R.le_of_lt h9) hs hS a
                · exact piece344_7 (R.le_of_lt h7) (R.le_of_lt h8) hs hS a
              · exact piece344_6 (R.le_of_lt h6) (R.le_of_lt h7) hs hS a
            · exact piece344_5 (R.le_of_lt h5) (R.le_of_lt h6) hs hS a
          · exact piece344_4 (R.le_of_lt h4) (R.le_of_lt h5) hs hS a
        · exact piece344_3 (R.le_of_lt h3) (R.le_of_lt h4) hs hS a
      · exact piece344_2 (R.le_of_lt h2) (R.le_of_lt h3) hs hS a
    · exact piece344_1 (R.le_of_lt h1) (R.le_of_lt h2) hs hS a
  · exact piece344_0 hx1 (R.le_of_lt h1) hs hS a

end Cx

end TDLean.Constructive
