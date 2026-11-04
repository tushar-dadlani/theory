/-
  TDLean.Constructive.CxSide235 -- **the near side of Turing's rectangle at height `235` by certified quadrature** (W700):
  `|∫_{1/4}^{17/20} log |ζ(2t + 235i)| dt| ≤ 69/100` (`side235`), the hypothesis `hNT` of `turing_certify_wideF`, as
  `side100`/`side200` (W693). The `28` pieces of `CxZetaSeg235` that meet `σ ∈ [½, 17/10]` give boxes of `ζ`, hence
  `α/2 ≤ log |ζ| ≤ β/2` (`piece_logbox`), and the integral lies in `[0.4635, 0.6747]`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxSideQuad
import TDLean.Constructive.CxTuringZRe235

namespace TDLean.Constructive

open Q

namespace Cx

set_option Elab.async false
set_option linter.style.longLine false
set_option maxRecDepth 20000

theorem hh1_235 : Q.Le 1 (235 : Q) := by decide
theorem hhH_235 : Q.Le (Q.abs (235 : Q)) (mq 235) := by decide

theorem qb235_0 {x : R} (h1 : R.Le (R.ofQ sa235_0) x) (h2 : R.Le x (R.ofQ sb235_0)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (235 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (235 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (235 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (235 : Q)⟩ hs hS a) (zdBox2 sa235_0 sb235_0 t235_0 zd235_0) :=
  zseg_box zd235_0 (by have h := zc235_0; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs235_0 h1 h2 hs hS a
theorem ea235_0 : R.Le (R.exp (R.ofQ ⟨175, 64, by decide⟩)) (R.ofQ ⟨16442079, 1048576, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb235_0 : R.Le (R.ofQ ⟨52715523, 1048576, by decide⟩) (R.exp (R.ofQ ⟨63, 16, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk235_0 : pcChk sa235_0 sb235_0 ⟨1, 4, by decide⟩ ⟨33, 128, by decide⟩ ⟨654235, 262144, by decide⟩ ⟨16442079, 1048576, by decide⟩ ⟨52715523, 1048576, by decide⟩ (zdBox2 sa235_0 sb235_0 t235_0 zd235_0) = true := by decide +kernel

theorem qb235_1 {x : R} (h1 : R.Le (R.ofQ sa235_1) x) (h2 : R.Le x (R.ofQ sb235_1)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (235 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (235 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (235 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (235 : Q)⟩ hs hS a) (zdBox2 sa235_1 sb235_1 t235_1 zd235_1) :=
  zseg_box zd235_1 (by have h := zc235_1; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs235_1 h1 h2 hs hS a
theorem ea235_1 : R.Le (R.exp (R.ofQ ⟨171, 64, by decide⟩)) (R.ofQ ⟨15516597, 1048576, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb235_1 : R.Le (R.ofQ ⟨50105401, 1048576, by decide⟩) (R.exp (R.ofQ ⟨249, 64, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk235_1 : pcChk sa235_1 sb235_1 ⟨33, 128, by decide⟩ ⟨17, 64, by decide⟩ ⟨79523, 32768, by decide⟩ ⟨15516597, 1048576, by decide⟩ ⟨50105401, 1048576, by decide⟩ (zdBox2 sa235_1 sb235_1 t235_1 zd235_1) = true := by decide +kernel

theorem qb235_2 {x : R} (h1 : R.Le (R.ofQ sa235_2) x) (h2 : R.Le x (R.ofQ sb235_2)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (235 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (235 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (235 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (235 : Q)⟩ hs hS a) (zdBox2 sa235_2 sb235_2 t235_2 zd235_2) :=
  zseg_box zd235_2 (by have h := zc235_2; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs235_2 h1 h2 hs hS a
theorem ea235_2 : R.Le (R.exp (R.ofQ ⟨85, 32, by decide⟩)) (R.ofQ ⟨15250435, 1048576, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb235_2 : R.Le (R.ofQ ⟨46162655, 1048576, by decide⟩) (R.exp (R.ofQ ⟨61, 16, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk235_2 : pcChk sa235_2 sb235_2 ⟨17, 64, by decide⟩ ⟨35, 128, by decide⟩ ⟨1195537, 524288, by decide⟩ ⟨15250435, 1048576, by decide⟩ ⟨46162655, 1048576, by decide⟩ (zdBox2 sa235_2 sb235_2 t235_2 zd235_2) = true := by decide +kernel

theorem qb235_3 {x : R} (h1 : R.Le (R.ofQ sa235_3) x) (h2 : R.Le x (R.ofQ sb235_3)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (235 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (235 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (235 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (235 : Q)⟩ hs hS a) (zdBox2 sa235_3 sb235_3 t235_3 zd235_3) :=
  zseg_box zd235_3 (by have h := zc235_3; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs235_3 h1 h2 hs hS a
theorem ea235_3 : R.Le (R.exp (R.ofQ ⟨169, 64, by decide⟩)) (R.ofQ ⟨14962281, 1048576, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb235_3 : R.Le (R.ofQ ⟨10653033, 262144, by decide⟩) (R.exp (R.ofQ ⟨239, 64, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk235_3 : pcChk sa235_3 sb235_3 ⟨35, 128, by decide⟩ ⟨9, 32, by decide⟩ ⟨2248401, 1048576, by decide⟩ ⟨14962281, 1048576, by decide⟩ ⟨10653033, 262144, by decide⟩ (zdBox2 sa235_3 sb235_3 t235_3 zd235_3) = true := by decide +kernel

theorem qb235_4 {x : R} (h1 : R.Le (R.ofQ sa235_4) x) (h2 : R.Le x (R.ofQ sb235_4)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (235 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (235 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (235 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (235 : Q)⟩ hs hS a) (zdBox2 sa235_4 sb235_4 t235_4 zd235_4) :=
  zseg_box zd235_4 (by have h := zc235_4; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs235_4 h1 h2 hs hS a
theorem ea235_4 : R.Le (R.exp (R.ofQ ⟨167, 64, by decide⟩)) (R.ofQ ⟨7328283, 524288, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb235_4 : R.Le (R.ofQ ⟨4926169, 131072, by decide⟩) (R.exp (R.ofQ ⟨117, 32, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk235_4 : pcChk sa235_4 sb235_4 ⟨9, 32, by decide⟩ ⟨37, 128, by decide⟩ ⟨2115861, 1048576, by decide⟩ ⟨7328283, 524288, by decide⟩ ⟨4926169, 131072, by decide⟩ (zdBox2 sa235_4 sb235_4 t235_4 zd235_4) = true := by decide +kernel

theorem qb235_5 {x : R} (h1 : R.Le (R.ofQ sa235_5) x) (h2 : R.Le x (R.ofQ sb235_5)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (235 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (235 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (235 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (235 : Q)⟩ hs hS a) (zdBox2 sa235_5 sb235_5 t235_5 zd235_5) :=
  zseg_box zd235_5 (by have h := zc235_5; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs235_5 h1 h2 hs hS a
theorem ea235_5 : R.Le (R.exp (R.ofQ ⟨83, 32, by decide⟩)) (R.ofQ ⟨7168613, 524288, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb235_5 : R.Le (R.ofQ ⟨36515361, 1048576, by decide⟩) (R.exp (R.ofQ ⟨229, 64, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk235_5 : pcChk sa235_5 sb235_5 ⟨37, 128, by decide⟩ ⟨19, 64, by decide⟩ ⟨996335, 524288, by decide⟩ ⟨7168613, 524288, by decide⟩ ⟨36515361, 1048576, by decide⟩ (zdBox2 sa235_5 sb235_5 t235_5 zd235_5) = true := by decide +kernel

theorem qb235_6 {x : R} (h1 : R.Le (R.ofQ sa235_6) x) (h2 : R.Le x (R.ofQ sb235_6)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (235 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (235 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (235 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (235 : Q)⟩ hs hS a) (zdBox2 sa235_6 sb235_6 t235_6 zd235_6) :=
  zseg_box zd235_6 (by have h := zc235_6; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs235_6 h1 h2 hs hS a
theorem ea235_6 : R.Le (R.exp (R.ofQ ⟨33, 16, by decide⟩)) (R.ofQ ⟨8387593, 1048576, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb235_6 : R.Le (R.ofQ ⟨45954467, 1048576, by decide⟩) (R.exp (R.ofQ ⟨243, 64, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk235_6 : pcChk sa235_6 sb235_6 ⟨19, 64, by decide⟩ ⟨5, 16, by decide⟩ ⟨1332155, 524288, by decide⟩ ⟨8387593, 1048576, by decide⟩ ⟨45954467, 1048576, by decide⟩ (zdBox2 sa235_6 sb235_6 t235_6 zd235_6) = true := by decide +kernel

theorem qb235_7 {x : R} (h1 : R.Le (R.ofQ sa235_7) x) (h2 : R.Le x (R.ofQ sb235_7)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (235 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (235 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (235 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (235 : Q)⟩ hs hS a) (zdBox2 sa235_7 sb235_7 t235_7 zd235_7) :=
  zseg_box zd235_7 (by have h := zc235_7; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs235_7 h1 h2 hs hS a
theorem ea235_7 : R.Le (R.exp (R.ofQ ⟨133, 64, by decide⟩)) (R.ofQ ⟨2142063, 262144, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb235_7 : R.Le (R.ofQ ⟨38710809, 1048576, by decide⟩) (R.exp (R.ofQ ⟨29, 8, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk235_7 : pcChk sa235_7 sb235_7 ⟨5, 16, by decide⟩ ⟨21, 64, by decide⟩ ⟨2339635, 1048576, by decide⟩ ⟨2142063, 262144, by decide⟩ ⟨38710809, 1048576, by decide⟩ (zdBox2 sa235_7 sb235_7 t235_7 zd235_7) = true := by decide +kernel

theorem qb235_8 {x : R} (h1 : R.Le (R.ofQ sa235_8) x) (h2 : R.Le x (R.ofQ sb235_8)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (235 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (235 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (235 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (235 : Q)⟩ hs hS a) (zdBox2 sa235_8 sb235_8 t235_8 zd235_8) :=
  zseg_box zd235_8 (by have h := zc235_8; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs235_8 h1 h2 hs hS a
theorem ea235_8 : R.Le (R.exp (R.ofQ ⟨133, 64, by decide⟩)) (R.ofQ ⟨4309201, 524288, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb235_8 : R.Le (R.ofQ ⟨16447047, 524288, by decide⟩) (R.exp (R.ofQ ⟨111, 32, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk235_8 : pcChk sa235_8 sb235_8 ⟨21, 64, by decide⟩ ⟨11, 32, by decide⟩ ⟨1030443, 524288, by decide⟩ ⟨4309201, 524288, by decide⟩ ⟨16447047, 524288, by decide⟩ (zdBox2 sa235_8 sb235_8 t235_8 zd235_8) = true := by decide +kernel

theorem qb235_9 {x : R} (h1 : R.Le (R.ofQ sa235_9) x) (h2 : R.Le x (R.ofQ sb235_9)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (235 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (235 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (235 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (235 : Q)⟩ hs hS a) (zdBox2 sa235_9 sb235_9 t235_9 zd235_9) :=
  zseg_box zd235_9 (by have h := zc235_9; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs235_9 h1 h2 hs hS a
theorem ea235_9 : R.Le (R.exp (R.ofQ ⟨133, 64, by decide⟩)) (R.ofQ ⟨8565239, 1048576, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb235_9 : R.Le (R.ofQ ⟨14094385, 524288, by decide⟩) (R.exp (R.ofQ ⟨53, 16, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk235_9 : pcChk sa235_9 sb235_9 ⟨11, 32, by decide⟩ ⟨23, 64, by decide⟩ ⟨910547, 524288, by decide⟩ ⟨8565239, 1048576, by decide⟩ ⟨14094385, 524288, by decide⟩ (zdBox2 sa235_9 sb235_9 t235_9 zd235_9) = true := by decide +kernel

theorem qb235_10 {x : R} (h1 : R.Le (R.ofQ sa235_10) x) (h2 : R.Le x (R.ofQ sb235_10)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (235 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (235 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (235 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (235 : Q)⟩ hs hS a) (zdBox2 sa235_10 sb235_10 t235_10 zd235_10) :=
  zseg_box zd235_10 (by have h := zc235_10; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs235_10 h1 h2 hs hS a
theorem ea235_10 : R.Le (R.exp (R.ofQ ⟨33, 16, by decide⟩)) (R.ofQ ⟨8432679, 1048576, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb235_10 : R.Le (R.ofQ ⟨24354603, 1048576, by decide⟩) (R.exp (R.ofQ ⟨203, 64, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk235_10 : pcChk sa235_10 sb235_10 ⟨23, 64, by decide⟩ ⟨3, 8, by decide⟩ ⟨1614391, 1048576, by decide⟩ ⟨8432679, 1048576, by decide⟩ ⟨24354603, 1048576, by decide⟩ (zdBox2 sa235_10 sb235_10 t235_10 zd235_10) = true := by decide +kernel

theorem qb235_11 {x : R} (h1 : R.Le (R.ofQ sa235_11) x) (h2 : R.Le x (R.ofQ sb235_11)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (235 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (235 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (235 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (235 : Q)⟩ hs hS a) (zdBox2 sa235_11 sb235_11 t235_11 zd235_11) :=
  zseg_box zd235_11 (by have h := zc235_11; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs235_11 h1 h2 hs hS a
theorem ea235_11 : R.Le (R.exp (R.ofQ ⟨65, 32, by decide⟩)) (R.ofQ ⟨2060265, 262144, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb235_11 : R.Le (R.ofQ ⟨21207697, 1048576, by decide⟩) (R.exp (R.ofQ ⟨97, 32, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk235_11 : pcChk sa235_11 sb235_11 ⟨3, 8, by decide⟩ ⟨25, 64, by decide⟩ ⟨1435833, 1048576, by decide⟩ ⟨2060265, 262144, by decide⟩ ⟨21207697, 1048576, by decide⟩ (zdBox2 sa235_11 sb235_11 t235_11 zd235_11) = true := by decide +kernel

theorem qb235_12 {x : R} (h1 : R.Le (R.ofQ sa235_12) x) (h2 : R.Le x (R.ofQ sb235_12)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (235 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (235 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (235 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (235 : Q)⟩ hs hS a) (zdBox2 sa235_12 sb235_12 t235_12 zd235_12) :=
  zseg_box zd235_12 (by have h := zc235_12; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs235_12 h1 h2 hs hS a
theorem ea235_12 : R.Le (R.exp (R.ofQ ⟨129, 64, by decide⟩)) (R.ofQ ⟨4003623, 524288, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb235_12 : R.Le (R.ofQ ⟨18606471, 1048576, by decide⟩) (R.exp (R.ofQ ⟨93, 32, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk235_12 : pcChk sa235_12 sb235_12 ⟨25, 64, by decide⟩ ⟨13, 32, by decide⟩ ⟨1281247, 1048576, by decide⟩ ⟨4003623, 524288, by decide⟩ ⟨18606471, 1048576, by decide⟩ (zdBox2 sa235_12 sb235_12 t235_12 zd235_12) = true := by decide +kernel

theorem qb235_13 {x : R} (h1 : R.Le (R.ofQ sa235_13) x) (h2 : R.Le x (R.ofQ sb235_13)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (235 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (235 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (235 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (235 : Q)⟩ hs hS a) (zdBox2 sa235_13 sb235_13 t235_13 zd235_13) :=
  zseg_box zd235_13 (by have h := zc235_13; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs235_13 h1 h2 hs hS a
theorem ea235_13 : R.Le (R.exp (R.ofQ ⟨63, 32, by decide⟩)) (R.ofQ ⟨1936231, 262144, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb235_13 : R.Le (R.ofQ ⟨16441317, 1048576, by decide⟩) (R.exp (R.ofQ ⟨89, 32, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk235_13 : pcChk sa235_13 sb235_13 ⟨13, 32, by decide⟩ ⟨27, 64, by decide⟩ ⟨143389, 131072, by decide⟩ ⟨1936231, 262144, by decide⟩ ⟨16441317, 1048576, by decide⟩ (zdBox2 sa235_13 sb235_13 t235_13 zd235_13) = true := by decide +kernel

theorem qb235_14 {x : R} (h1 : R.Le (R.ofQ sa235_14) x) (h2 : R.Le x (R.ofQ sb235_14)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (235 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (235 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (235 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (235 : Q)⟩ hs hS a) (zdBox2 sa235_14 sb235_14 t235_14 zd235_14) :=
  zseg_box zd235_14 (by have h := zc235_14; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs235_14 h1 h2 hs hS a
theorem ea235_14 : R.Le (R.exp (R.ofQ ⟨25, 16, by decide⟩)) (R.ofQ ⟨2548085, 524288, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb235_14 : R.Le (R.ofQ ⟨143523, 8192, by decide⟩) (R.exp (R.ofQ ⟨185, 64, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk235_14 : pcChk sa235_14 sb235_14 ⟨27, 64, by decide⟩ ⟨29, 64, by decide⟩ ⟨1439335, 1048576, by decide⟩ ⟨2548085, 524288, by decide⟩ ⟨143523, 8192, by decide⟩ (zdBox2 sa235_14 sb235_14 t235_14 zd235_14) = true := by decide +kernel

theorem qb235_15 {x : R} (h1 : R.Le (R.ofQ sa235_15) x) (h2 : R.Le x (R.ofQ sb235_15)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (235 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (235 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (235 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (235 : Q)⟩ hs hS a) (zdBox2 sa235_15 sb235_15 t235_15 zd235_15) :=
  zseg_box zd235_15 (by have h := zc235_15; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs235_15 h1 h2 hs hS a
theorem ea235_15 : R.Le (R.exp (R.ofQ ⟨25, 16, by decide⟩)) (R.ofQ ⟨2562543, 524288, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb235_15 : R.Le (R.ofQ ⟨14170365, 1048576, by decide⟩) (R.exp (R.ofQ ⟨21, 8, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk235_15 : pcChk sa235_15 sb235_15 ⟨29, 64, by decide⟩ ⟨31, 64, by decide⟩ ⟨571213, 524288, by decide⟩ ⟨2562543, 524288, by decide⟩ ⟨14170365, 1048576, by decide⟩ (zdBox2 sa235_15 sb235_15 t235_15 zd235_15) = true := by decide +kernel

theorem qb235_16 {x : R} (h1 : R.Le (R.ofQ sa235_16) x) (h2 : R.Le x (R.ofQ sb235_16)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (235 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (235 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (235 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (235 : Q)⟩ hs hS a) (zdBox2 sa235_16 sb235_16 t235_16 zd235_16) :=
  zseg_box zd235_16 (by have h := zc235_16; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs235_16 h1 h2 hs hS a
theorem ea235_16 : R.Le (R.exp (R.ofQ ⟨99, 64, by decide⟩)) (R.ofQ ⟨5002477, 1048576, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb235_16 : R.Le (R.ofQ ⟨5633065, 524288, by decide⟩) (R.exp (R.ofQ ⟨153, 64, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk235_16 : pcChk sa235_16 sb235_16 ⟨31, 64, by decide⟩ ⟨33, 64, by decide⟩ ⟨57457, 65536, by decide⟩ ⟨5002477, 1048576, by decide⟩ ⟨5633065, 524288, by decide⟩ (zdBox2 sa235_16 sb235_16 t235_16 zd235_16) = true := by decide +kernel

theorem qb235_17 {x : R} (h1 : R.Le (R.ofQ sa235_17) x) (h2 : R.Le x (R.ofQ sb235_17)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (235 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (235 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (235 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (235 : Q)⟩ hs hS a) (zdBox2 sa235_17 sb235_17 t235_17 zd235_17) :=
  zseg_box zd235_17 (by have h := zc235_17; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs235_17 h1 h2 hs hS a
theorem ea235_17 : R.Le (R.exp (R.ofQ ⟨3, 2, by decide⟩)) (R.ofQ ⟨4792725, 1048576, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb235_17 : R.Le (R.ofQ ⟨9200595, 1048576, by decide⟩) (R.exp (R.ofQ ⟨35, 16, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk235_17 : pcChk sa235_17 sb235_17 ⟨33, 64, by decide⟩ ⟨35, 64, by decide⟩ ⟨375029, 524288, by decide⟩ ⟨4792725, 1048576, by decide⟩ ⟨9200595, 1048576, by decide⟩ (zdBox2 sa235_17 sb235_17 t235_17 zd235_17) = true := by decide +kernel

theorem qb235_18 {x : R} (h1 : R.Le (R.ofQ sa235_18) x) (h2 : R.Le x (R.ofQ sb235_18)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (235 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (235 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (235 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (235 : Q)⟩ hs hS a) (zdBox2 sa235_18 sb235_18 t235_18 zd235_18) :=
  zseg_box zd235_18 (by have h := zc235_18; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs235_18 h1 h2 hs hS a
theorem ea235_18 : R.Le (R.exp (R.ofQ ⟨23, 16, by decide⟩)) (R.ofQ ⟨4539847, 1048576, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb235_18 : R.Le (R.ofQ ⟨7691931, 1048576, by decide⟩) (R.exp (R.ofQ ⟨129, 64, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk235_18 : pcChk sa235_18 sb235_18 ⟨35, 64, by decide⟩ ⟨37, 64, by decide⟩ ⟨620355, 1048576, by decide⟩ ⟨4539847, 1048576, by decide⟩ ⟨7691931, 1048576, by decide⟩ (zdBox2 sa235_18 sb235_18 t235_18 zd235_18) = true := by decide +kernel

theorem qb235_19 {x : R} (h1 : R.Le (R.ofQ sa235_19) x) (h2 : R.Le x (R.ofQ sb235_19)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (235 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (235 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (235 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (235 : Q)⟩ hs hS a) (zdBox2 sa235_19 sb235_19 t235_19 zd235_19) :=
  zseg_box zd235_19 (by have h := zc235_19; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs235_19 h1 h2 hs hS a
theorem ea235_19 : R.Le (R.exp (R.ofQ ⟨11, 8, by decide⟩)) (R.ofQ ⟨4272161, 1048576, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb235_19 : R.Le (R.ofQ ⟨6562559, 1048576, by decide⟩) (R.exp (R.ofQ ⟨119, 64, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk235_19 : pcChk sa235_19 sb235_19 ⟨37, 64, by decide⟩ ⟨39, 64, by decide⟩ ⟨64989, 131072, by decide⟩ ⟨4272161, 1048576, by decide⟩ ⟨6562559, 1048576, by decide⟩ (zdBox2 sa235_19 sb235_19 t235_19 zd235_19) = true := by decide +kernel

theorem qb235_20 {x : R} (h1 : R.Le (R.ofQ sa235_20) x) (h2 : R.Le x (R.ofQ sb235_20)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (235 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (235 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (235 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (235 : Q)⟩ hs hS a) (zdBox2 sa235_20 sb235_20 t235_20 zd235_20) :=
  zseg_box zd235_20 (by have h := zc235_20; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs235_20 h1 h2 hs hS a
theorem ea235_20 : R.Le (R.exp (R.ofQ ⟨21, 16, by decide⟩)) (R.ofQ ⟨2003457, 524288, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb235_20 : R.Le (R.ofQ ⟨5697909, 1048576, by decide⟩) (R.exp (R.ofQ ⟨55, 32, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk235_20 : pcChk sa235_20 sb235_20 ⟨39, 64, by decide⟩ ⟨41, 64, by decide⟩ ⟨441285, 1048576, by decide⟩ ⟨2003457, 524288, by decide⟩ ⟨5697909, 1048576, by decide⟩ (zdBox2 sa235_20 sb235_20 t235_20 zd235_20) = true := by decide +kernel

theorem qb235_21 {x : R} (h1 : R.Le (R.ofQ sa235_21) x) (h2 : R.Le x (R.ofQ sb235_21)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (235 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (235 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (235 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (235 : Q)⟩ hs hS a) (zdBox2 sa235_21 sb235_21 t235_21 zd235_21) :=
  zseg_box zd235_21 (by have h := zc235_21; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs235_21 h1 h2 hs hS a
theorem ea235_21 : R.Le (R.exp (R.ofQ ⟨5, 4, by decide⟩)) (R.ofQ ⟨3753947, 1048576, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb235_21 : R.Le (R.ofQ ⟨1255575, 262144, by decide⟩) (R.exp (R.ofQ ⟨51, 32, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk235_21 : pcChk sa235_21 sb235_21 ⟨41, 64, by decide⟩ ⟨43, 64, by decide⟩ ⟨379057, 1048576, by decide⟩ ⟨3753947, 1048576, by decide⟩ ⟨1255575, 262144, by decide⟩ (zdBox2 sa235_21 sb235_21 t235_21 zd235_21) = true := by decide +kernel

theorem qb235_22 {x : R} (h1 : R.Le (R.ofQ sa235_22) x) (h2 : R.Le x (R.ofQ sb235_22)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (235 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (235 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (235 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (235 : Q)⟩ hs hS a) (zdBox2 sa235_22 sb235_22 t235_22 zd235_22) :=
  zseg_box zd235_22 (by have h := zc235_22; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs235_22 h1 h2 hs hS a
theorem ea235_22 : R.Le (R.exp (R.ofQ ⟨19, 16, by decide⟩)) (R.ofQ ⟨1759157, 524288, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb235_22 : R.Le (R.ofQ ⟨1121155, 262144, by decide⟩) (R.exp (R.ofQ ⟨95, 64, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk235_22 : pcChk sa235_22 sb235_22 ⟨43, 64, by decide⟩ ⟨45, 64, by decide⟩ ⟨329259, 1048576, by decide⟩ ⟨1759157, 524288, by decide⟩ ⟨1121155, 262144, by decide⟩ (zdBox2 sa235_22 sb235_22 t235_22 zd235_22) = true := by decide +kernel

theorem qb235_23 {x : R} (h1 : R.Le (R.ofQ sa235_23) x) (h2 : R.Le x (R.ofQ sb235_23)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (235 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (235 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (235 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (235 : Q)⟩ hs hS a) (zdBox2 sa235_23 sb235_23 t235_23 zd235_23) :=
  zseg_box zd235_23 (by have h := zc235_23; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs235_23 h1 h2 hs hS a
theorem ea235_23 : R.Le (R.exp (R.ofQ ⟨9, 8, by decide⟩)) (R.ofQ ⟨3302077, 1048576, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb235_23 : R.Le (R.ofQ ⟨1012403, 262144, by decide⟩) (R.exp (R.ofQ ⟨11, 8, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk235_23 : pcChk sa235_23 sb235_23 ⟨45, 64, by decide⟩ ⟨47, 64, by decide⟩ ⟨144483, 524288, by decide⟩ ⟨3302077, 1048576, by decide⟩ ⟨1012403, 262144, by decide⟩ (zdBox2 sa235_23 sb235_23 t235_23 zd235_23) = true := by decide +kernel

theorem qb235_24 {x : R} (h1 : R.Le (R.ofQ sa235_24) x) (h2 : R.Le x (R.ofQ sb235_24)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (235 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (235 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (235 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (235 : Q)⟩ hs hS a) (zdBox2 sa235_24 sb235_24 t235_24 zd235_24) :=
  zseg_box zd235_24 (by have h := zc235_24; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs235_24 h1 h2 hs hS a
theorem ea235_24 : R.Le (R.exp (R.ofQ ⟨17, 16, by decide⟩)) (R.ofQ ⟨97047, 32768, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb235_24 : R.Le (R.ofQ ⟨1846231, 524288, by decide⟩) (R.exp (R.ofQ ⟨41, 32, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk235_24 : pcChk sa235_24 sb235_24 ⟨47, 64, by decide⟩ ⟨49, 64, by decide⟩ ⟨256007, 1048576, by decide⟩ ⟨97047, 32768, by decide⟩ ⟨1846231, 524288, by decide⟩ (zdBox2 sa235_24 sb235_24 t235_24 zd235_24) = true := by decide +kernel

theorem qb235_25 {x : R} (h1 : R.Le (R.ofQ sa235_25) x) (h2 : R.Le x (R.ofQ sb235_25)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (235 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (235 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (235 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (235 : Q)⟩ hs hS a) (zdBox2 sa235_25 sb235_25 t235_25 zd235_25) :=
  zseg_box zd235_25 (by have h := zc235_25; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs235_25 h1 h2 hs hS a
theorem ea235_25 : R.Le (R.exp (R.ofQ (1 : Q))) (R.ofQ ⟨1463919, 524288, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb235_25 : R.Le (R.ofQ ⟨3395369, 1048576, by decide⟩) (R.exp (R.ofQ ⟨77, 64, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk235_25 : pcChk sa235_25 sb235_25 ⟨49, 64, by decide⟩ ⟨51, 64, by decide⟩ ⟨228759, 1048576, by decide⟩ ⟨1463919, 524288, by decide⟩ ⟨3395369, 1048576, by decide⟩ (zdBox2 sa235_25 sb235_25 t235_25 zd235_25) = true := by decide +kernel

theorem qb235_26 {x : R} (h1 : R.Le (R.ofQ sa235_26) x) (h2 : R.Le x (R.ofQ sb235_26)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (235 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (235 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (235 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (235 : Q)⟩ hs hS a) (zdBox2 sa235_26 sb235_26 t235_26 zd235_26) :=
  zseg_box zd235_26 (by have h := zc235_26; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs235_26 h1 h2 hs hS a
theorem ea235_26 : R.Le (R.exp (R.ofQ ⟨61, 64, by decide⟩)) (R.ofQ ⟨2767793, 1048576, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb235_26 : R.Le (R.ofQ ⟨1572667, 524288, by decide⟩) (R.exp (R.ofQ ⟨9, 8, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk235_26 : pcChk sa235_26 sb235_26 ⟨51, 64, by decide⟩ ⟨53, 64, by decide⟩ ⟨102999, 524288, by decide⟩ ⟨2767793, 1048576, by decide⟩ ⟨1572667, 524288, by decide⟩ (zdBox2 sa235_26 sb235_26 t235_26 zd235_26) = true := by decide +kernel

theorem qb235_27 {x : R} (h1 : R.Le (R.ofQ sa235_27) x) (h2 : R.Le x (R.ofQ sb235_27)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (235 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (235 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (235 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (235 : Q)⟩ hs hS a) (zdBox2 sa235_27 sb235_27 t235_27 zd235_27) :=
  zseg_box zd235_27 (by have h := zc235_27; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs235_27 h1 h2 hs hS a
theorem ea235_27 : R.Le (R.exp (R.ofQ ⟨57, 64, by decide⟩)) (R.ofQ ⟨2623849, 1048576, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb235_27 : R.Le (R.ofQ ⟨91647, 32768, by decide⟩) (R.exp (R.ofQ ⟨67, 64, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk235_27 : pcChk sa235_27 sb235_27 ⟨53, 64, by decide⟩ ⟨17, 20, by decide⟩ ⟨186797, 1048576, by decide⟩ ⟨2623849, 1048576, by decide⟩ ⟨91647, 32768, by decide⟩ (zdBox2 sa235_27 sb235_27 t235_27 zd235_27) = true := by decide +kernel

/-- The pieces `(q, α/2, β/2)` over `t ∈ [1/4, 17/20]`. -/
def pl235 : List (Q × Q × Q) := [
  (⟨17, 64, by decide⟩, qhalf * ⟨171, 64, by decide⟩, qhalf * ⟨249, 64, by decide⟩),
  (⟨35, 128, by decide⟩, qhalf * ⟨85, 32, by decide⟩, qhalf * ⟨61, 16, by decide⟩),
  (⟨9, 32, by decide⟩, qhalf * ⟨169, 64, by decide⟩, qhalf * ⟨239, 64, by decide⟩),
  (⟨37, 128, by decide⟩, qhalf * ⟨167, 64, by decide⟩, qhalf * ⟨117, 32, by decide⟩),
  (⟨19, 64, by decide⟩, qhalf * ⟨83, 32, by decide⟩, qhalf * ⟨229, 64, by decide⟩),
  (⟨5, 16, by decide⟩, qhalf * ⟨33, 16, by decide⟩, qhalf * ⟨243, 64, by decide⟩),
  (⟨21, 64, by decide⟩, qhalf * ⟨133, 64, by decide⟩, qhalf * ⟨29, 8, by decide⟩),
  (⟨11, 32, by decide⟩, qhalf * ⟨133, 64, by decide⟩, qhalf * ⟨111, 32, by decide⟩),
  (⟨23, 64, by decide⟩, qhalf * ⟨133, 64, by decide⟩, qhalf * ⟨53, 16, by decide⟩),
  (⟨3, 8, by decide⟩, qhalf * ⟨33, 16, by decide⟩, qhalf * ⟨203, 64, by decide⟩),
  (⟨25, 64, by decide⟩, qhalf * ⟨65, 32, by decide⟩, qhalf * ⟨97, 32, by decide⟩),
  (⟨13, 32, by decide⟩, qhalf * ⟨129, 64, by decide⟩, qhalf * ⟨93, 32, by decide⟩),
  (⟨27, 64, by decide⟩, qhalf * ⟨63, 32, by decide⟩, qhalf * ⟨89, 32, by decide⟩),
  (⟨29, 64, by decide⟩, qhalf * ⟨25, 16, by decide⟩, qhalf * ⟨185, 64, by decide⟩),
  (⟨31, 64, by decide⟩, qhalf * ⟨25, 16, by decide⟩, qhalf * ⟨21, 8, by decide⟩),
  (⟨33, 64, by decide⟩, qhalf * ⟨99, 64, by decide⟩, qhalf * ⟨153, 64, by decide⟩),
  (⟨35, 64, by decide⟩, qhalf * ⟨3, 2, by decide⟩, qhalf * ⟨35, 16, by decide⟩),
  (⟨37, 64, by decide⟩, qhalf * ⟨23, 16, by decide⟩, qhalf * ⟨129, 64, by decide⟩),
  (⟨39, 64, by decide⟩, qhalf * ⟨11, 8, by decide⟩, qhalf * ⟨119, 64, by decide⟩),
  (⟨41, 64, by decide⟩, qhalf * ⟨21, 16, by decide⟩, qhalf * ⟨55, 32, by decide⟩),
  (⟨43, 64, by decide⟩, qhalf * ⟨5, 4, by decide⟩, qhalf * ⟨51, 32, by decide⟩),
  (⟨45, 64, by decide⟩, qhalf * ⟨19, 16, by decide⟩, qhalf * ⟨95, 64, by decide⟩),
  (⟨47, 64, by decide⟩, qhalf * ⟨9, 8, by decide⟩, qhalf * ⟨11, 8, by decide⟩),
  (⟨49, 64, by decide⟩, qhalf * ⟨17, 16, by decide⟩, qhalf * ⟨41, 32, by decide⟩),
  (⟨51, 64, by decide⟩, qhalf * (1 : Q), qhalf * ⟨77, 64, by decide⟩),
  (⟨53, 64, by decide⟩, qhalf * ⟨61, 64, by decide⟩, qhalf * ⟨9, 8, by decide⟩),
  (qr 17 19, qhalf * ⟨57, 64, by decide⟩, qhalf * ⟨67, 64, by decide⟩)]

abbrev px235 : Q × Q × Q := (⟨33, 128, by decide⟩, qhalf * ⟨175, 64, by decide⟩, qhalf * ⟨63, 16, by decide⟩)

theorem pcok235 : PcOK (fun t => logAbsU (zseg (235 : Q) 235 hh1_235 hhH_235) 1 (R.ofQ (qr 2 0) * t)) 1 (invSucc 3) (px235 :: pl235) :=
  ⟨by decide, by decide, piece_logbox hh1_235 hhH_235 qb235_0 pk235_0 ea235_0 eb235_0,
    ⟨by decide, by decide, piece_logbox hh1_235 hhH_235 qb235_1 pk235_1 ea235_1 eb235_1,
    ⟨by decide, by decide, piece_logbox hh1_235 hhH_235 qb235_2 pk235_2 ea235_2 eb235_2,
    ⟨by decide, by decide, piece_logbox hh1_235 hhH_235 qb235_3 pk235_3 ea235_3 eb235_3,
    ⟨by decide, by decide, piece_logbox hh1_235 hhH_235 qb235_4 pk235_4 ea235_4 eb235_4,
    ⟨by decide, by decide, piece_logbox hh1_235 hhH_235 qb235_5 pk235_5 ea235_5 eb235_5,
    ⟨by decide, by decide, piece_logbox hh1_235 hhH_235 qb235_6 pk235_6 ea235_6 eb235_6,
    ⟨by decide, by decide, piece_logbox hh1_235 hhH_235 qb235_7 pk235_7 ea235_7 eb235_7,
    ⟨by decide, by decide, piece_logbox hh1_235 hhH_235 qb235_8 pk235_8 ea235_8 eb235_8,
    ⟨by decide, by decide, piece_logbox hh1_235 hhH_235 qb235_9 pk235_9 ea235_9 eb235_9,
    ⟨by decide, by decide, piece_logbox hh1_235 hhH_235 qb235_10 pk235_10 ea235_10 eb235_10,
    ⟨by decide, by decide, piece_logbox hh1_235 hhH_235 qb235_11 pk235_11 ea235_11 eb235_11,
    ⟨by decide, by decide, piece_logbox hh1_235 hhH_235 qb235_12 pk235_12 ea235_12 eb235_12,
    ⟨by decide, by decide, piece_logbox hh1_235 hhH_235 qb235_13 pk235_13 ea235_13 eb235_13,
    ⟨by decide, by decide, piece_logbox hh1_235 hhH_235 qb235_14 pk235_14 ea235_14 eb235_14,
    ⟨by decide, by decide, piece_logbox hh1_235 hhH_235 qb235_15 pk235_15 ea235_15 eb235_15,
    ⟨by decide, by decide, piece_logbox hh1_235 hhH_235 qb235_16 pk235_16 ea235_16 eb235_16,
    ⟨by decide, by decide, piece_logbox hh1_235 hhH_235 qb235_17 pk235_17 ea235_17 eb235_17,
    ⟨by decide, by decide, piece_logbox hh1_235 hhH_235 qb235_18 pk235_18 ea235_18 eb235_18,
    ⟨by decide, by decide, piece_logbox hh1_235 hhH_235 qb235_19 pk235_19 ea235_19 eb235_19,
    ⟨by decide, by decide, piece_logbox hh1_235 hhH_235 qb235_20 pk235_20 ea235_20 eb235_20,
    ⟨by decide, by decide, piece_logbox hh1_235 hhH_235 qb235_21 pk235_21 ea235_21 eb235_21,
    ⟨by decide, by decide, piece_logbox hh1_235 hhH_235 qb235_22 pk235_22 ea235_22 eb235_22,
    ⟨by decide, by decide, piece_logbox hh1_235 hhH_235 qb235_23 pk235_23 ea235_23 eb235_23,
    ⟨by decide, by decide, piece_logbox hh1_235 hhH_235 qb235_24 pk235_24 ea235_24 eb235_24,
    ⟨by decide, by decide, piece_logbox hh1_235 hhH_235 qb235_25 pk235_25 ea235_25 eb235_25,
    ⟨by decide, by decide, piece_logbox hh1_235 hhH_235 qb235_26 pk235_26 ea235_26 eb235_26,
    ⟨by decide, by decide, piece_logbox hh1_235 hhH_235 qb235_27 pk235_27 ea235_27 eb235_27,
    trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

/-- **`|∫_{1/4}^{17/20} log |ζ(2t + 235i)| dt| ≤ 69/100`**, in the form of the side hypotheses of `turing_certify_wide`. -/
theorem side235 : ∀ {h : R → R} {M : Nat} {ωh : Nat → Nat} (hh : R.UCOn h M ωh) (h1 : Q.Le (Q.abs (invSucc 3)) (mq M))
      (h2 : Q.Le (Q.abs (qr 17 19)) (mq M)),
      (∀ q, Q.Le (invSucc 3) q → Q.Le q (qr 17 19) →
        R.Eqv (h (R.ofQ q)) (logAbsU (zseg (235 : Q) 235 hh1_235 hhH_235) 1 (R.ofQ (qr 2 0) * R.ofQ q))) →
      R.Le (R.abs (R.integral hh h1 h2)) (R.ofQ ⟨69, 100, by decide⟩) :=
  side_num_bd hh1_235 hhH_235 (zseg_low_of hh1_235 hhH_235 zseg235) pl235 px235 pcok235 rfl (by decide +kernel) (by decide +kernel)

end Cx

end TDLean.Constructive
