/-
  TDLean.Constructive.CxSide200 -- **the near side of Turing's rectangle at height `200` by certified quadrature** (W693):
  `|∫_{1/4}^{17/20} log |ζ(2t + 200i)| dt| ≤ 7/10` (`side200`), the hypothesis `hNB`/`hNT` of `turing_certify_wide`.
  The `28` pieces of the segment certificate at height `200` that meet `σ ∈ [½, 17/10]` give boxes of `ζ`
  (`zseg_box`), hence `α/2 ≤ log |ζ| ≤ β/2` with certified `e^α ≤ A`, `B ≤ e^β` (`piece_logbox`), and the integral lies in
  `[0.4501, 0.6928]` (`side_num_bd`; the true value is about `0.5953`).
  The proved bound of W689 at this height is about `974`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxSideQuad
import TDLean.Constructive.CxTuringZRe

namespace TDLean.Constructive

open Q

namespace Cx

set_option Elab.async false
set_option linter.style.longLine false
set_option maxRecDepth 20000

theorem hh1_200 : Q.Le 1 (200 : Q) := by decide
theorem hhH_200 : Q.Le (Q.abs (200 : Q)) (mq 200) := by decide

theorem qb200_0 {x : R} (h1 : R.Le (R.ofQ sa200_0) x) (h2 : R.Le x (R.ofQ sb200_0)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (200 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (200 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (200 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (200 : Q)⟩ hs hS a) (zdBox2 sa200_0 sb200_0 t200_0 zd200_0) :=
  zseg_box zd200_0 (by have h := zc200_0; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs200_0 h1 h2 hs hS a
theorem ea200_0 : R.Le (R.exp (R.ofQ ⟨39, 16, by decide⟩)) (R.ofQ ⟨6129467, 524288, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb200_0 : R.Le (R.ofQ ⟨52938427, 1048576, by decide⟩) (R.exp (R.ofQ ⟨63, 16, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk200_0 : pcChk sa200_0 sb200_0 ⟨1, 4, by decide⟩ ⟨33, 128, by decide⟩ ⟨4499679, 1048576, by decide⟩ ⟨6129467, 524288, by decide⟩ ⟨52938427, 1048576, by decide⟩ (zdBox2 sa200_0 sb200_0 t200_0 zd200_0) = true := by decide +kernel

theorem qb200_1 {x : R} (h1 : R.Le (R.ofQ sa200_1) x) (h2 : R.Le x (R.ofQ sb200_1)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (200 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (200 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (200 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (200 : Q)⟩ hs hS a) (zdBox2 sa200_1 sb200_1 t200_1 zd200_1) :=
  zseg_box zd200_1 (by have h := zc200_1; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs200_1 h1 h2 hs hS a
theorem ea200_1 : R.Le (R.exp (R.ofQ ⟨153, 64, by decide⟩)) (R.ofQ ⟨2931391, 262144, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb200_1 : R.Le (R.ofQ ⟨12613355, 262144, by decide⟩) (R.exp (R.ofQ ⟨249, 64, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk200_1 : pcChk sa200_1 sb200_1 ⟨33, 128, by decide⟩ ⟨17, 64, by decide⟩ ⟨4362791, 1048576, by decide⟩ ⟨2931391, 262144, by decide⟩ ⟨12613355, 262144, by decide⟩ (zdBox2 sa200_1 sb200_1 t200_1 zd200_1) = true := by decide +kernel

theorem qb200_2 {x : R} (h1 : R.Le (R.ofQ sa200_2) x) (h2 : R.Le x (R.ofQ sb200_2)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (200 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (200 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (200 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (200 : Q)⟩ hs hS a) (zdBox2 sa200_2 sb200_2 t200_2 zd200_2) :=
  zseg_box zd200_2 (by have h := zc200_2; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs200_2 h1 h2 hs hS a
theorem ea200_2 : R.Le (R.exp (R.ofQ ⟨153, 64, by decide⟩)) (R.ofQ ⟨1457943, 131072, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb200_2 : R.Le (R.ofQ ⟨5839415, 131072, by decide⟩) (R.exp (R.ofQ ⟨61, 16, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk200_2 : pcChk sa200_2 sb200_2 ⟨17, 64, by decide⟩ ⟨35, 128, by decide⟩ ⟨1038765, 262144, by decide⟩ ⟨1457943, 131072, by decide⟩ ⟨5839415, 131072, by decide⟩ (zdBox2 sa200_2 sb200_2 t200_2 zd200_2) = true := by decide +kernel

theorem qb200_3 {x : R} (h1 : R.Le (R.ofQ sa200_3) x) (h2 : R.Le x (R.ofQ sb200_3)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (200 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (200 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (200 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (200 : Q)⟩ hs hS a) (zdBox2 sa200_3 sb200_3 t200_3 zd200_3) :=
  zseg_box zd200_3 (by have h := zc200_3; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs200_3 h1 h2 hs hS a
theorem ea200_3 : R.Le (R.exp (R.ofQ ⟨19, 8, by decide⟩)) (R.ofQ ⟨2893979, 262144, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb200_3 : R.Le (R.ofQ ⟨10831683, 262144, by decide⟩) (R.exp (R.ofQ ⟨15, 4, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk200_3 : pcChk sa200_3 sb200_3 ⟨35, 128, by decide⟩ ⟨9, 32, by decide⟩ ⟨247465, 65536, by decide⟩ ⟨2893979, 262144, by decide⟩ ⟨10831683, 262144, by decide⟩ (zdBox2 sa200_3 sb200_3 t200_3 zd200_3) = true := by decide +kernel

theorem qb200_4 {x : R} (h1 : R.Le (R.ofQ sa200_4) x) (h2 : R.Le x (R.ofQ sb200_4)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (200 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (200 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (200 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (200 : Q)⟩ hs hS a) (zdBox2 sa200_4 sb200_4 t200_4 zd200_4) :=
  zseg_box zd200_4 (by have h := zc200_4; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs200_4 h1 h2 hs hS a
theorem ea200_4 : R.Le (R.exp (R.ofQ ⟨19, 8, by decide⟩)) (R.ofQ ⟨11466029, 1048576, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb200_4 : R.Le (R.ofQ ⟨628913, 16384, by decide⟩) (R.exp (R.ofQ ⟨235, 64, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk200_4 : pcChk sa200_4 sb200_4 ⟨9, 32, by decide⟩ ⟨37, 128, by decide⟩ ⟨1887559, 524288, by decide⟩ ⟨11466029, 1048576, by decide⟩ ⟨628913, 16384, by decide⟩ (zdBox2 sa200_4 sb200_4 t200_4 zd200_4) = true := by decide +kernel

theorem qb200_5 {x : R} (h1 : R.Le (R.ofQ sa200_5) x) (h2 : R.Le x (R.ofQ sb200_5)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (200 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (200 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (200 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (200 : Q)⟩ hs hS a) (zdBox2 sa200_5 sb200_5 t200_5 zd200_5) :=
  zseg_box zd200_5 (by have h := zc200_5; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs200_5 h1 h2 hs hS a
theorem ea200_5 : R.Le (R.exp (R.ofQ ⟨151, 64, by decide⟩)) (R.ofQ ⟨44285, 4096, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb200_5 : R.Le (R.ofQ ⟨9363389, 262144, by decide⟩) (R.exp (R.ofQ ⟨115, 32, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk200_5 : pcChk sa200_5 sb200_5 ⟨37, 128, by decide⟩ ⟨19, 64, by decide⟩ ⟨56271, 16384, by decide⟩ ⟨44285, 4096, by decide⟩ ⟨9363389, 262144, by decide⟩ (zdBox2 sa200_5 sb200_5 t200_5 zd200_5) = true := by decide +kernel

theorem qb200_6 {x : R} (h1 : R.Le (R.ofQ sa200_6) x) (h2 : R.Le x (R.ofQ sb200_6)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (200 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (200 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (200 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (200 : Q)⟩ hs hS a) (zdBox2 sa200_6 sb200_6 t200_6 zd200_6) :=
  zseg_box zd200_6 (by have h := zc200_6; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs200_6 h1 h2 hs hS a
theorem ea200_6 : R.Le (R.exp (R.ofQ ⟨119, 64, by decide⟩)) (R.ofQ ⟨108369, 16384, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb200_6 : R.Le (R.ofQ ⟨46255689, 1048576, by decide⟩) (R.exp (R.ofQ ⟨61, 16, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk200_6 : pcChk sa200_6 sb200_6 ⟨19, 64, by decide⟩ ⟨5, 16, by decide⟩ ⟨513171, 131072, by decide⟩ ⟨108369, 16384, by decide⟩ ⟨46255689, 1048576, by decide⟩ (zdBox2 sa200_6 sb200_6 t200_6 zd200_6) = true := by decide +kernel

theorem qb200_7 {x : R} (h1 : R.Le (R.ofQ sa200_7) x) (h2 : R.Le x (R.ofQ sb200_7)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (200 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (200 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (200 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (200 : Q)⟩ hs hS a) (zdBox2 sa200_7 sb200_7 t200_7 zd200_7) :=
  zseg_box zd200_7 (by have h := zc200_7; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs200_7 h1 h2 hs hS a
theorem ea200_7 : R.Le (R.exp (R.ofQ ⟨61, 32, by decide⟩)) (R.ofQ ⟨7204579, 1048576, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb200_7 : R.Le (R.ofQ ⟨19694957, 524288, by decide⟩) (R.exp (R.ofQ ⟨117, 32, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk200_7 : pcChk sa200_7 sb200_7 ⟨5, 16, by decide⟩ ⟨21, 64, by decide⟩ ⟨3704947, 1048576, by decide⟩ ⟨7204579, 1048576, by decide⟩ ⟨19694957, 524288, by decide⟩ (zdBox2 sa200_7 sb200_7 t200_7 zd200_7) = true := by decide +kernel

theorem qb200_8 {x : R} (h1 : R.Le (R.ofQ sa200_8) x) (h2 : R.Le x (R.ofQ sb200_8)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (200 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (200 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (200 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (200 : Q)⟩ hs hS a) (zdBox2 sa200_8 sb200_8 t200_8 zd200_8) :=
  zseg_box zd200_8 (by have h := zc200_8; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs200_8 h1 h2 hs hS a
theorem ea200_8 : R.Le (R.exp (R.ofQ ⟨123, 64, by decide⟩)) (R.ofQ ⟨1840135, 262144, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb200_8 : R.Le (R.ofQ ⟨16898859, 524288, by decide⟩) (R.exp (R.ofQ ⟨7, 2, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk200_8 : pcChk sa200_8 sb200_8 ⟨21, 64, by decide⟩ ⟨11, 32, by decide⟩ ⟨3352057, 1048576, by decide⟩ ⟨1840135, 262144, by decide⟩ ⟨16898859, 524288, by decide⟩ (zdBox2 sa200_8 sb200_8 t200_8 zd200_8) = true := by decide +kernel

theorem qb200_9 {x : R} (h1 : R.Le (R.ofQ sa200_9) x) (h2 : R.Le x (R.ofQ sb200_9)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (200 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (200 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (200 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (200 : Q)⟩ hs hS a) (zdBox2 sa200_9 sb200_9 t200_9 zd200_9) :=
  zseg_box zd200_9 (by have h := zc200_9; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs200_9 h1 h2 hs hS a
theorem ea200_9 : R.Le (R.exp (R.ofQ ⟨31, 16, by decide⟩)) (R.ofQ ⟨3711347, 524288, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb200_9 : R.Le (R.ofQ ⟨912929, 32768, by decide⟩) (R.exp (R.ofQ ⟨107, 32, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk200_9 : pcChk sa200_9 sb200_9 ⟨11, 32, by decide⟩ ⟨23, 64, by decide⟩ ⟨1520157, 524288, by decide⟩ ⟨3711347, 524288, by decide⟩ ⟨912929, 32768, by decide⟩ (zdBox2 sa200_9 sb200_9 t200_9 zd200_9) = true := by decide +kernel

theorem qb200_10 {x : R} (h1 : R.Le (R.ofQ sa200_10) x) (h2 : R.Le x (R.ofQ sb200_10)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (200 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (200 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (200 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (200 : Q)⟩ hs hS a) (zdBox2 sa200_10 sb200_10 t200_10 zd200_10) :=
  zseg_box zd200_10 (by have h := zc200_10; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs200_10 h1 h2 hs hS a
theorem ea200_10 : R.Le (R.exp (R.ofQ ⟨31, 16, by decide⟩)) (R.ofQ ⟨3704411, 524288, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb200_10 : R.Le (R.ofQ ⟨25432363, 1048576, by decide⟩) (R.exp (R.ofQ ⟨103, 32, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk200_10 : pcChk sa200_10 sb200_10 ⟨23, 64, by decide⟩ ⟨3, 8, by decide⟩ ⟨345533, 131072, by decide⟩ ⟨3704411, 524288, by decide⟩ ⟨25432363, 1048576, by decide⟩ (zdBox2 sa200_10 sb200_10 t200_10 zd200_10) = true := by decide +kernel

theorem qb200_11 {x : R} (h1 : R.Le (R.ofQ sa200_11) x) (h2 : R.Le x (R.ofQ sb200_11)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (200 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (200 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (200 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (200 : Q)⟩ hs hS a) (zdBox2 sa200_11 sb200_11 t200_11 zd200_11) :=
  zseg_box zd200_11 (by have h := zc200_11; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs200_11 h1 h2 hs hS a
theorem ea200_11 : R.Le (R.exp (R.ofQ ⟨123, 64, by decide⟩)) (R.ofQ ⟨7334749, 1048576, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb200_11 : R.Le (R.ofQ ⟨2786691, 131072, by decide⟩) (R.exp (R.ofQ ⟨197, 64, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk200_11 : pcChk sa200_11 sb200_11 ⟨3, 8, by decide⟩ ⟨25, 64, by decide⟩ ⟨2519235, 1048576, by decide⟩ ⟨7334749, 1048576, by decide⟩ ⟨2786691, 131072, by decide⟩ (zdBox2 sa200_11 sb200_11 t200_11 zd200_11) = true := by decide +kernel

theorem qb200_12 {x : R} (h1 : R.Le (R.ofQ sa200_12) x) (h2 : R.Le x (R.ofQ sb200_12)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (200 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (200 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (200 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (200 : Q)⟩ hs hS a) (zdBox2 sa200_12 sb200_12 t200_12 zd200_12) :=
  zseg_box zd200_12 (by have h := zc200_12; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs200_12 h1 h2 hs hS a
theorem ea200_12 : R.Le (R.exp (R.ofQ ⟨61, 32, by decide⟩)) (R.ofQ ⟨7214157, 1048576, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb200_12 : R.Le (R.ofQ ⟨19671943, 1048576, by decide⟩) (R.exp (R.ofQ ⟨189, 64, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk200_12 : pcChk sa200_12 sb200_12 ⟨25, 64, by decide⟩ ⟨13, 32, by decide⟩ ⟨2301221, 1048576, by decide⟩ ⟨7214157, 1048576, by decide⟩ ⟨19671943, 1048576, by decide⟩ (zdBox2 sa200_12 sb200_12 t200_12 zd200_12) = true := by decide +kernel

theorem qb200_13 {x : R} (h1 : R.Le (R.ofQ sa200_13) x) (h2 : R.Le x (R.ofQ sb200_13)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (200 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (200 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (200 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (200 : Q)⟩ hs hS a) (zdBox2 sa200_13 sb200_13 t200_13 zd200_13) :=
  zseg_box zd200_13 (by have h := zc200_13; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs200_13 h1 h2 hs hS a
theorem ea200_13 : R.Le (R.exp (R.ofQ ⟨121, 64, by decide⟩)) (R.ofQ ⟨3529311, 524288, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb200_13 : R.Le (R.ofQ ⟨17469069, 1048576, by decide⟩) (R.exp (R.ofQ ⟨91, 32, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk200_13 : pcChk sa200_13 sb200_13 ⟨13, 32, by decide⟩ ⟨27, 64, by decide⟩ ⟨2106781, 1048576, by decide⟩ ⟨3529311, 524288, by decide⟩ ⟨17469069, 1048576, by decide⟩ (zdBox2 sa200_13 sb200_13 t200_13 zd200_13) = true := by decide +kernel

theorem qb200_14 {x : R} (h1 : R.Le (R.ofQ sa200_14) x) (h2 : R.Le x (R.ofQ sb200_14)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (200 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (200 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (200 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (200 : Q)⟩ hs hS a) (zdBox2 sa200_14 sb200_14 t200_14 zd200_14) :=
  zseg_box zd200_14 (by have h := zc200_14; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs200_14 h1 h2 hs hS a
theorem ea200_14 : R.Le (R.exp (R.ofQ ⟨97, 64, by decide⟩)) (R.ofQ ⟨4870135, 1048576, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb200_14 : R.Le (R.ofQ ⟨4839713, 262144, by decide⟩) (R.exp (R.ofQ ⟨47, 16, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk200_14 : pcChk sa200_14 sb200_14 ⟨27, 64, by decide⟩ ⟨29, 64, by decide⟩ ⟨1140755, 524288, by decide⟩ ⟨4870135, 1048576, by decide⟩ ⟨4839713, 262144, by decide⟩ (zdBox2 sa200_14 sb200_14 t200_14 zd200_14) = true := by decide +kernel

theorem qb200_15 {x : R} (h1 : R.Le (R.ofQ sa200_15) x) (h2 : R.Le x (R.ofQ sb200_15)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (200 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (200 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (200 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (200 : Q)⟩ hs hS a) (zdBox2 sa200_15 sb200_15 t200_15 zd200_15) :=
  zseg_box zd200_15 (by have h := zc200_15; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs200_15 h1 h2 hs hS a
theorem ea200_15 : R.Le (R.exp (R.ofQ ⟨49, 32, by decide⟩)) (R.ofQ ⟨4950635, 1048576, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb200_15 : R.Le (R.ofQ ⟨3774395, 262144, by decide⟩) (R.exp (R.ofQ ⟨43, 16, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk200_15 : pcChk sa200_15 sb200_15 ⟨29, 64, by decide⟩ ⟨31, 64, by decide⟩ ⟨1894065, 1048576, by decide⟩ ⟨4950635, 1048576, by decide⟩ ⟨3774395, 262144, by decide⟩ (zdBox2 sa200_15 sb200_15 t200_15 zd200_15) = true := by decide +kernel

theorem qb200_16 {x : R} (h1 : R.Le (R.ofQ sa200_16) x) (h2 : R.Le x (R.ofQ sb200_16)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (200 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (200 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (200 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (200 : Q)⟩ hs hS a) (zdBox2 sa200_16 sb200_16 t200_16 zd200_16) :=
  zseg_box zd200_16 (by have h := zc200_16; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs200_16 h1 h2 hs hS a
theorem ea200_16 : R.Le (R.exp (R.ofQ ⟨97, 64, by decide⟩)) (R.ofQ ⟨610597, 131072, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb200_16 : R.Le (R.ofQ ⟨12095875, 1048576, by decide⟩) (R.exp (R.ofQ ⟨79, 32, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk200_16 : pcChk sa200_16 sb200_16 ⟨31, 64, by decide⟩ ⟨33, 64, by decide⟩ ⟨1587901, 1048576, by decide⟩ ⟨610597, 131072, by decide⟩ ⟨12095875, 1048576, by decide⟩ (zdBox2 sa200_16 sb200_16 t200_16 zd200_16) = true := by decide +kernel

theorem qb200_17 {x : R} (h1 : R.Le (R.ofQ sa200_17) x) (h2 : R.Le x (R.ofQ sb200_17)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (200 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (200 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (200 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (200 : Q)⟩ hs hS a) (zdBox2 sa200_17 sb200_17 t200_17 zd200_17) :=
  zseg_box zd200_17 (by have h := zc200_17; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs200_17 h1 h2 hs hS a
theorem ea200_17 : R.Le (R.exp (R.ofQ ⟨95, 64, by decide⟩)) (R.ofQ ⟨2364161, 524288, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb200_17 : R.Le (R.ofQ ⟨9928087, 1048576, by decide⟩) (R.exp (R.ofQ ⟨145, 64, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk200_17 : pcChk sa200_17 sb200_17 ⟨33, 64, by decide⟩ ⟨35, 64, by decide⟩ ⟨1343563, 1048576, by decide⟩ ⟨2364161, 524288, by decide⟩ ⟨9928087, 1048576, by decide⟩ (zdBox2 sa200_17 sb200_17 t200_17 zd200_17) = true := by decide +kernel

theorem qb200_18 {x : R} (h1 : R.Le (R.ofQ sa200_18) x) (h2 : R.Le x (R.ofQ sb200_18)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (200 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (200 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (200 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (200 : Q)⟩ hs hS a) (zdBox2 sa200_18 sb200_18 t200_18 zd200_18) :=
  zseg_box zd200_18 (by have h := zc200_18; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs200_18 h1 h2 hs hS a
theorem ea200_18 : R.Le (R.exp (R.ofQ ⟨23, 16, by decide⟩)) (R.ofQ ⟨2260593, 524288, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb200_18 : R.Le (R.ofQ ⟨8324937, 1048576, by decide⟩) (R.exp (R.ofQ ⟨67, 32, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk200_18 : pcChk sa200_18 sb200_18 ⟨35, 64, by decide⟩ ⟨37, 64, by decide⟩ ⟨1146637, 1048576, by decide⟩ ⟨2260593, 524288, by decide⟩ ⟨8324937, 1048576, by decide⟩ (zdBox2 sa200_18 sb200_18 t200_18 zd200_18) = true := by decide +kernel

theorem qb200_19 {x : R} (h1 : R.Le (R.ofQ sa200_19) x) (h2 : R.Le x (R.ofQ sb200_19)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (200 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (200 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (200 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (200 : Q)⟩ hs hS a) (zdBox2 sa200_19 sb200_19 t200_19 zd200_19) :=
  zseg_box zd200_19 (by have h := zc200_19; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs200_19 h1 h2 hs hS a
theorem ea200_19 : R.Le (R.exp (R.ofQ ⟨89, 64, by decide⟩)) (R.ofQ ⟨2145193, 524288, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb200_19 : R.Le (R.ofQ ⟨7112717, 1048576, by decide⟩) (R.exp (R.ofQ ⟨31, 16, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk200_19 : pcChk sa200_19 sb200_19 ⟨37, 64, by decide⟩ ⟨39, 64, by decide⟩ ⟨493199, 524288, by decide⟩ ⟨2145193, 524288, by decide⟩ ⟨7112717, 1048576, by decide⟩ (zdBox2 sa200_19 sb200_19 t200_19 zd200_19) = true := by decide +kernel

theorem qb200_20 {x : R} (h1 : R.Le (R.ofQ sa200_20) x) (h2 : R.Le x (R.ofQ sb200_20)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (200 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (200 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (200 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (200 : Q)⟩ hs hS a) (zdBox2 sa200_20 sb200_20 t200_20 zd200_20) :=
  zseg_box zd200_20 (by have h := zc200_20; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs200_20 h1 h2 hs hS a
theorem ea200_20 : R.Le (R.exp (R.ofQ ⟨85, 64, by decide⟩)) (R.ofQ ⟨4053413, 1048576, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb200_20 : R.Le (R.ofQ ⟨772133, 131072, by decide⟩) (R.exp (R.ofQ ⟨115, 64, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk200_20 : pcChk sa200_20 sb200_20 ⟨39, 64, by decide⟩ ⟨41, 64, by decide⟩ ⟨854809, 1048576, by decide⟩ ⟨4053413, 1048576, by decide⟩ ⟨772133, 131072, by decide⟩ (zdBox2 sa200_20 sb200_20 t200_20 zd200_20) = true := by decide +kernel

theorem qb200_21 {x : R} (h1 : R.Le (R.ofQ sa200_21) x) (h2 : R.Le x (R.ofQ sb200_21)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (200 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (200 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (200 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (200 : Q)⟩ hs hS a) (zdBox2 sa200_21 sb200_21 t200_21 zd200_21) :=
  zseg_box zd200_21 (by have h := zc200_21; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs200_21 h1 h2 hs hS a
theorem ea200_21 : R.Le (R.exp (R.ofQ ⟨81, 64, by decide⟩)) (R.ofQ ⟨3821093, 1048576, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb200_21 : R.Le (R.ofQ ⟨2720559, 524288, by decide⟩) (R.exp (R.ofQ ⟨107, 64, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk200_21 : pcChk sa200_21 sb200_21 ⟨41, 64, by decide⟩ ⟨43, 64, by decide⟩ ⟨745795, 1048576, by decide⟩ ⟨3821093, 1048576, by decide⟩ ⟨2720559, 524288, by decide⟩ (zdBox2 sa200_21 sb200_21 t200_21 zd200_21) = true := by decide +kernel

theorem qb200_22 {x : R} (h1 : R.Le (R.ofQ sa200_22) x) (h2 : R.Le x (R.ofQ sb200_22)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (200 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (200 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (200 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (200 : Q)⟩ hs hS a) (zdBox2 sa200_22 sb200_22 t200_22 zd200_22) :=
  zseg_box zd200_22 (by have h := zc200_22; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs200_22 h1 h2 hs hS a
theorem ea200_22 : R.Le (R.exp (R.ofQ ⟨77, 64, by decide⟩)) (R.ofQ ⟨899931, 262144, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb200_22 : R.Le (R.ofQ ⟨4852221, 1048576, by decide⟩) (R.exp (R.ofQ ⟨25, 16, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk200_22 : pcChk sa200_22 sb200_22 ⟨43, 64, by decide⟩ ⟨45, 64, by decide⟩ ⟨327363, 524288, by decide⟩ ⟨899931, 262144, by decide⟩ ⟨4852221, 1048576, by decide⟩ (zdBox2 sa200_22 sb200_22 t200_22 zd200_22) = true := by decide +kernel

theorem qb200_23 {x : R} (h1 : R.Le (R.ofQ sa200_23) x) (h2 : R.Le x (R.ofQ sb200_23)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (200 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (200 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (200 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (200 : Q)⟩ hs hS a) (zdBox2 sa200_23 sb200_23 t200_23 zd200_23) :=
  zseg_box zd200_23 (by have h := zc200_23; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs200_23 h1 h2 hs hS a
theorem ea200_23 : R.Le (R.exp (R.ofQ ⟨37, 32, by decide⟩)) (R.ofQ ⟨3392617, 1048576, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb200_23 : R.Le (R.ofQ ⟨1093405, 262144, by decide⟩) (R.exp (R.ofQ ⟨93, 64, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk200_23 : pcChk sa200_23 sb200_23 ⟨45, 64, by decide⟩ ⟨47, 64, by decide⟩ ⟨578051, 1048576, by decide⟩ ⟨3392617, 1048576, by decide⟩ ⟨1093405, 262144, by decide⟩ (zdBox2 sa200_23 sb200_23 t200_23 zd200_23) = true := by decide +kernel

theorem qb200_24 {x : R} (h1 : R.Le (R.ofQ sa200_24) x) (h2 : R.Le x (R.ofQ sb200_24)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (200 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (200 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (200 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (200 : Q)⟩ hs hS a) (zdBox2 sa200_24 sb200_24 t200_24 zd200_24) :=
  zseg_box zd200_24 (by have h := zc200_24; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs200_24 h1 h2 hs hS a
theorem ea200_24 : R.Le (R.exp (R.ofQ ⟨35, 32, by decide⟩)) (R.ofQ ⟨1600583, 524288, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb200_24 : R.Le (R.ofQ ⟨3979193, 1048576, by decide⟩) (R.exp (R.ofQ ⟨87, 64, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk200_24 : pcChk sa200_24 sb200_24 ⟨47, 64, by decide⟩ ⟨49, 64, by decide⟩ ⟨513017, 1048576, by decide⟩ ⟨1600583, 524288, by decide⟩ ⟨3979193, 1048576, by decide⟩ (zdBox2 sa200_24 sb200_24 t200_24 zd200_24) = true := by decide +kernel

theorem qb200_25 {x : R} (h1 : R.Le (R.ofQ sa200_25) x) (h2 : R.Le x (R.ofQ sb200_25)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (200 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (200 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (200 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (200 : Q)⟩ hs hS a) (zdBox2 sa200_25 sb200_25 t200_25 zd200_25) :=
  zseg_box zd200_25 (by have h := zc200_25; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs200_25 h1 h2 hs hS a
theorem ea200_25 : R.Le (R.exp (R.ofQ ⟨33, 32, by decide⟩)) (R.ofQ ⟨1512789, 524288, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb200_25 : R.Le (R.ofQ ⟨3650053, 1048576, by decide⟩) (R.exp (R.ofQ ⟨81, 64, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk200_25 : pcChk sa200_25 sb200_25 ⟨49, 64, by decide⟩ ⟨51, 64, by decide⟩ ⟨457479, 1048576, by decide⟩ ⟨1512789, 524288, by decide⟩ ⟨3650053, 1048576, by decide⟩ (zdBox2 sa200_25 sb200_25 t200_25 zd200_25) = true := by decide +kernel

theorem qb200_26 {x : R} (h1 : R.Le (R.ofQ sa200_26) x) (h2 : R.Le x (R.ofQ sb200_26)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (200 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (200 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (200 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (200 : Q)⟩ hs hS a) (zdBox2 sa200_26 sb200_26 t200_26 zd200_26) :=
  zseg_box zd200_26 (by have h := zc200_26; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs200_26 h1 h2 hs hS a
theorem ea200_26 : R.Le (R.exp (R.ofQ ⟨63, 64, by decide⟩)) (R.ofQ ⟨2865353, 1048576, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb200_26 : R.Le (R.ofQ ⟨1686159, 524288, by decide⟩) (R.exp (R.ofQ ⟨19, 16, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk200_26 : pcChk sa200_26 sb200_26 ⟨51, 64, by decide⟩ ⟨53, 64, by decide⟩ ⟨409747, 1048576, by decide⟩ ⟨2865353, 1048576, by decide⟩ ⟨1686159, 524288, by decide⟩ (zdBox2 sa200_26 sb200_26 t200_26 zd200_26) = true := by decide +kernel

theorem qb200_27 {x : R} (h1 : R.Le (R.ofQ sa200_27) x) (h2 : R.Le x (R.ofQ sb200_27)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (200 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (200 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (200 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (200 : Q)⟩ hs hS a) (zdBox2 sa200_27 sb200_27 t200_27 zd200_27) :=
  zseg_box zd200_27 (by have h := zc200_27; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs200_27 h1 h2 hs hS a
theorem ea200_27 : R.Le (R.exp (R.ofQ ⟨59, 64, by decide⟩)) (R.ofQ ⟨2719599, 1048576, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb200_27 : R.Le (R.ofQ ⟨3135619, 1048576, by decide⟩) (R.exp (R.ofQ ⟨9, 8, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk200_27 : pcChk sa200_27 sb200_27 ⟨53, 64, by decide⟩ ⟨17, 20, by decide⟩ ⟨184241, 524288, by decide⟩ ⟨2719599, 1048576, by decide⟩ ⟨3135619, 1048576, by decide⟩ (zdBox2 sa200_27 sb200_27 t200_27 zd200_27) = true := by decide +kernel

/-- The pieces `(q, α/2, β/2)` over `t ∈ [1/4, 17/20]`. -/
def pl200 : List (Q × Q × Q) := [
  (⟨17, 64, by decide⟩, qhalf * ⟨153, 64, by decide⟩, qhalf * ⟨249, 64, by decide⟩),
  (⟨35, 128, by decide⟩, qhalf * ⟨153, 64, by decide⟩, qhalf * ⟨61, 16, by decide⟩),
  (⟨9, 32, by decide⟩, qhalf * ⟨19, 8, by decide⟩, qhalf * ⟨15, 4, by decide⟩),
  (⟨37, 128, by decide⟩, qhalf * ⟨19, 8, by decide⟩, qhalf * ⟨235, 64, by decide⟩),
  (⟨19, 64, by decide⟩, qhalf * ⟨151, 64, by decide⟩, qhalf * ⟨115, 32, by decide⟩),
  (⟨5, 16, by decide⟩, qhalf * ⟨119, 64, by decide⟩, qhalf * ⟨61, 16, by decide⟩),
  (⟨21, 64, by decide⟩, qhalf * ⟨61, 32, by decide⟩, qhalf * ⟨117, 32, by decide⟩),
  (⟨11, 32, by decide⟩, qhalf * ⟨123, 64, by decide⟩, qhalf * ⟨7, 2, by decide⟩),
  (⟨23, 64, by decide⟩, qhalf * ⟨31, 16, by decide⟩, qhalf * ⟨107, 32, by decide⟩),
  (⟨3, 8, by decide⟩, qhalf * ⟨31, 16, by decide⟩, qhalf * ⟨103, 32, by decide⟩),
  (⟨25, 64, by decide⟩, qhalf * ⟨123, 64, by decide⟩, qhalf * ⟨197, 64, by decide⟩),
  (⟨13, 32, by decide⟩, qhalf * ⟨61, 32, by decide⟩, qhalf * ⟨189, 64, by decide⟩),
  (⟨27, 64, by decide⟩, qhalf * ⟨121, 64, by decide⟩, qhalf * ⟨91, 32, by decide⟩),
  (⟨29, 64, by decide⟩, qhalf * ⟨97, 64, by decide⟩, qhalf * ⟨47, 16, by decide⟩),
  (⟨31, 64, by decide⟩, qhalf * ⟨49, 32, by decide⟩, qhalf * ⟨43, 16, by decide⟩),
  (⟨33, 64, by decide⟩, qhalf * ⟨97, 64, by decide⟩, qhalf * ⟨79, 32, by decide⟩),
  (⟨35, 64, by decide⟩, qhalf * ⟨95, 64, by decide⟩, qhalf * ⟨145, 64, by decide⟩),
  (⟨37, 64, by decide⟩, qhalf * ⟨23, 16, by decide⟩, qhalf * ⟨67, 32, by decide⟩),
  (⟨39, 64, by decide⟩, qhalf * ⟨89, 64, by decide⟩, qhalf * ⟨31, 16, by decide⟩),
  (⟨41, 64, by decide⟩, qhalf * ⟨85, 64, by decide⟩, qhalf * ⟨115, 64, by decide⟩),
  (⟨43, 64, by decide⟩, qhalf * ⟨81, 64, by decide⟩, qhalf * ⟨107, 64, by decide⟩),
  (⟨45, 64, by decide⟩, qhalf * ⟨77, 64, by decide⟩, qhalf * ⟨25, 16, by decide⟩),
  (⟨47, 64, by decide⟩, qhalf * ⟨37, 32, by decide⟩, qhalf * ⟨93, 64, by decide⟩),
  (⟨49, 64, by decide⟩, qhalf * ⟨35, 32, by decide⟩, qhalf * ⟨87, 64, by decide⟩),
  (⟨51, 64, by decide⟩, qhalf * ⟨33, 32, by decide⟩, qhalf * ⟨81, 64, by decide⟩),
  (⟨53, 64, by decide⟩, qhalf * ⟨63, 64, by decide⟩, qhalf * ⟨19, 16, by decide⟩),
  (qr 17 19, qhalf * ⟨59, 64, by decide⟩, qhalf * ⟨9, 8, by decide⟩)]

abbrev px200 : Q × Q × Q := (⟨33, 128, by decide⟩, qhalf * ⟨39, 16, by decide⟩, qhalf * ⟨63, 16, by decide⟩)

theorem pcok200 : PcOK (fun t => logAbsU (zseg (200 : Q) 200 hh1_200 hhH_200) 1 (R.ofQ (qr 2 0) * t)) 1 (invSucc 3) (px200 :: pl200) :=
  ⟨by decide, by decide, piece_logbox hh1_200 hhH_200 qb200_0 pk200_0 ea200_0 eb200_0,
    ⟨by decide, by decide, piece_logbox hh1_200 hhH_200 qb200_1 pk200_1 ea200_1 eb200_1,
    ⟨by decide, by decide, piece_logbox hh1_200 hhH_200 qb200_2 pk200_2 ea200_2 eb200_2,
    ⟨by decide, by decide, piece_logbox hh1_200 hhH_200 qb200_3 pk200_3 ea200_3 eb200_3,
    ⟨by decide, by decide, piece_logbox hh1_200 hhH_200 qb200_4 pk200_4 ea200_4 eb200_4,
    ⟨by decide, by decide, piece_logbox hh1_200 hhH_200 qb200_5 pk200_5 ea200_5 eb200_5,
    ⟨by decide, by decide, piece_logbox hh1_200 hhH_200 qb200_6 pk200_6 ea200_6 eb200_6,
    ⟨by decide, by decide, piece_logbox hh1_200 hhH_200 qb200_7 pk200_7 ea200_7 eb200_7,
    ⟨by decide, by decide, piece_logbox hh1_200 hhH_200 qb200_8 pk200_8 ea200_8 eb200_8,
    ⟨by decide, by decide, piece_logbox hh1_200 hhH_200 qb200_9 pk200_9 ea200_9 eb200_9,
    ⟨by decide, by decide, piece_logbox hh1_200 hhH_200 qb200_10 pk200_10 ea200_10 eb200_10,
    ⟨by decide, by decide, piece_logbox hh1_200 hhH_200 qb200_11 pk200_11 ea200_11 eb200_11,
    ⟨by decide, by decide, piece_logbox hh1_200 hhH_200 qb200_12 pk200_12 ea200_12 eb200_12,
    ⟨by decide, by decide, piece_logbox hh1_200 hhH_200 qb200_13 pk200_13 ea200_13 eb200_13,
    ⟨by decide, by decide, piece_logbox hh1_200 hhH_200 qb200_14 pk200_14 ea200_14 eb200_14,
    ⟨by decide, by decide, piece_logbox hh1_200 hhH_200 qb200_15 pk200_15 ea200_15 eb200_15,
    ⟨by decide, by decide, piece_logbox hh1_200 hhH_200 qb200_16 pk200_16 ea200_16 eb200_16,
    ⟨by decide, by decide, piece_logbox hh1_200 hhH_200 qb200_17 pk200_17 ea200_17 eb200_17,
    ⟨by decide, by decide, piece_logbox hh1_200 hhH_200 qb200_18 pk200_18 ea200_18 eb200_18,
    ⟨by decide, by decide, piece_logbox hh1_200 hhH_200 qb200_19 pk200_19 ea200_19 eb200_19,
    ⟨by decide, by decide, piece_logbox hh1_200 hhH_200 qb200_20 pk200_20 ea200_20 eb200_20,
    ⟨by decide, by decide, piece_logbox hh1_200 hhH_200 qb200_21 pk200_21 ea200_21 eb200_21,
    ⟨by decide, by decide, piece_logbox hh1_200 hhH_200 qb200_22 pk200_22 ea200_22 eb200_22,
    ⟨by decide, by decide, piece_logbox hh1_200 hhH_200 qb200_23 pk200_23 ea200_23 eb200_23,
    ⟨by decide, by decide, piece_logbox hh1_200 hhH_200 qb200_24 pk200_24 ea200_24 eb200_24,
    ⟨by decide, by decide, piece_logbox hh1_200 hhH_200 qb200_25 pk200_25 ea200_25 eb200_25,
    ⟨by decide, by decide, piece_logbox hh1_200 hhH_200 qb200_26 pk200_26 ea200_26 eb200_26,
    ⟨by decide, by decide, piece_logbox hh1_200 hhH_200 qb200_27 pk200_27 ea200_27 eb200_27,
    trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

/-- **`|∫_{1/4}^{17/20} log |ζ(2t + 200i)| dt| ≤ 7/10`**, in the form of the side hypotheses of `turing_certify_wide`. -/
theorem side200 : ∀ {h : R → R} {M : Nat} {ωh : Nat → Nat} (hh : R.UCOn h M ωh) (h1 : Q.Le (Q.abs (invSucc 3)) (mq M))
      (h2 : Q.Le (Q.abs (qr 17 19)) (mq M)),
      (∀ q, Q.Le (invSucc 3) q → Q.Le q (qr 17 19) →
        R.Eqv (h (R.ofQ q)) (logAbsU (zseg (200 : Q) 200 hh1_200 hhH_200) 1 (R.ofQ (qr 2 0) * R.ofQ q))) →
      R.Le (R.abs (R.integral hh h1 h2)) (R.ofQ ⟨7, 10, by decide⟩) :=
  side_num_bd hh1_200 hhH_200 (zseg_low_of hh1_200 hhH_200 zseg200) pl200 px200 pcok200 rfl (by decide +kernel) (by decide +kernel)

end Cx

end TDLean.Constructive
