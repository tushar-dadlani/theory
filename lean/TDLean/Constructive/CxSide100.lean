/-
  TDLean.Constructive.CxSide100 -- **the near side of Turing's rectangle at height `100` by certified quadrature** (W693):
  `|∫_{1/4}^{17/20} log |ζ(2t + 100i)| dt| ≤ 39/100` (`side100`), the hypothesis `hNB`/`hNT` of `turing_certify_wide`.
  The `34` pieces of the segment certificate at height `100` that meet `σ ∈ [½, 17/10]` give boxes of `ζ`
  (`zseg_box`), hence `α/2 ≤ log |ζ| ≤ β/2` with certified `e^α ≤ A`, `B ≤ e^β` (`piece_logbox`), and the integral lies in
  `[0.1990, 0.3799]` (`side_num_bd`; the true value is about `0.2937`).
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

theorem hh1_100 : Q.Le 1 (100 : Q) := by decide
theorem hhH_100 : Q.Le (Q.abs (100 : Q)) (mq 100) := by decide

theorem qb100_0 {x : R} (h1 : R.Le (R.ofQ sa100_0) x) (h2 : R.Le x (R.ofQ sb100_0)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (100 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (100 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (100 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (100 : Q)⟩ hs hS a) (zdBox2 sa100_0 sb100_0 t100_0 zd100_0) :=
  zseg_box zd100_0 (by have h := zc100_0; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs100_0 h1 h2 hs hS a
theorem ea100_0 : R.Le (R.exp (R.ofQ ⟨89, 64, by decide⟩)) (R.ofQ ⟨4324109, 1048576, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb100_0 : R.Le (R.ofQ ⟨2879, 256, by decide⟩) (R.exp (R.ofQ ⟨39, 16, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk100_0 : pcChk sa100_0 sb100_0 ⟨1, 4, by decide⟩ ⟨33, 128, by decide⟩ ⟨640303, 1048576, by decide⟩ ⟨4324109, 1048576, by decide⟩ ⟨2879, 256, by decide⟩ (zdBox2 sa100_0 sb100_0 t100_0 zd100_0) = true := by decide +kernel

theorem qb100_1 {x : R} (h1 : R.Le (R.ofQ sa100_1) x) (h2 : R.Le x (R.ofQ sb100_1)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (100 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (100 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (100 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (100 : Q)⟩ hs hS a) (zdBox2 sa100_1 sb100_1 t100_1 zd100_1) :=
  zseg_box zd100_1 (by have h := zc100_1; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs100_1 h1 h2 hs hS a
theorem ea100_1 : R.Le (R.exp (R.ofQ ⟨43, 32, by decide⟩)) (R.ofQ ⟨513653, 131072, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb100_1 : R.Le (R.ofQ ⟨2849359, 262144, by decide⟩) (R.exp (R.ofQ ⟨77, 32, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk100_1 : pcChk sa100_1 sb100_1 ⟨33, 128, by decide⟩ ⟨17, 64, by decide⟩ ⟨638761, 1048576, by decide⟩ ⟨513653, 131072, by decide⟩ ⟨2849359, 262144, by decide⟩ (zdBox2 sa100_1 sb100_1 t100_1 zd100_1) = true := by decide +kernel

theorem qb100_2 {x : R} (h1 : R.Le (R.ofQ sa100_2) x) (h2 : R.Le x (R.ofQ sb100_2)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (100 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (100 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (100 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (100 : Q)⟩ hs hS a) (zdBox2 sa100_2 sb100_2 t100_2 zd100_2) :=
  zseg_box zd100_2 (by have h := zc100_2; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs100_2 h1 h2 hs hS a
theorem ea100_2 : R.Le (R.exp (R.ofQ ⟨85, 64, by decide⟩)) (R.ofQ ⟨4056271, 1048576, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb100_2 : R.Le (R.ofQ ⟨5358311, 524288, by decide⟩) (R.exp (R.ofQ ⟨75, 32, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk100_2 : pcChk sa100_2 sb100_2 ⟨17, 64, by decide⟩ ⟨35, 128, by decide⟩ ⟨600315, 1048576, by decide⟩ ⟨4056271, 1048576, by decide⟩ ⟨5358311, 524288, by decide⟩ (zdBox2 sa100_2 sb100_2 t100_2 zd100_2) = true := by decide +kernel

theorem qb100_3 {x : R} (h1 : R.Le (R.ofQ sa100_3) x) (h2 : R.Le x (R.ofQ sb100_3)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (100 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (100 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (100 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (100 : Q)⟩ hs hS a) (zdBox2 sa100_3 sb100_3 t100_3 zd100_3) :=
  zseg_box zd100_3 (by have h := zc100_3; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs100_3 h1 h2 hs hS a
theorem ea100_3 : R.Le (R.exp (R.ofQ ⟨21, 16, by decide⟩)) (R.ofQ ⟨4000707, 1048576, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb100_3 : R.Le (R.ofQ ⟨10092069, 1048576, by decide⟩) (R.exp (R.ofQ ⟨73, 32, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk100_3 : pcChk sa100_3 sb100_3 ⟨35, 128, by decide⟩ ⟨9, 32, by decide⟩ ⟨70579, 131072, by decide⟩ ⟨4000707, 1048576, by decide⟩ ⟨10092069, 1048576, by decide⟩ (zdBox2 sa100_3 sb100_3 t100_3 zd100_3) = true := by decide +kernel

theorem qb100_4 {x : R} (h1 : R.Le (R.ofQ sa100_4) x) (h2 : R.Le x (R.ofQ sb100_4)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (100 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (100 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (100 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (100 : Q)⟩ hs hS a) (zdBox2 sa100_4 sb100_4 t100_4 zd100_4) :=
  zseg_box zd100_4 (by have h := zc100_4; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs100_4 h1 h2 hs hS a
theorem ea100_4 : R.Le (R.exp (R.ofQ ⟨83, 64, by decide⟩)) (R.ofQ ⟨492883, 131072, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb100_4 : R.Le (R.ofQ ⟨9518429, 1048576, by decide⟩) (R.exp (R.ofQ ⟨143, 64, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk100_4 : pcChk sa100_4 sb100_4 ⟨9, 32, by decide⟩ ⟨37, 128, by decide⟩ ⟨531509, 1048576, by decide⟩ ⟨492883, 131072, by decide⟩ ⟨9518429, 1048576, by decide⟩ (zdBox2 sa100_4 sb100_4 t100_4 zd100_4) = true := by decide +kernel

theorem qb100_5 {x : R} (h1 : R.Le (R.ofQ sa100_5) x) (h2 : R.Le x (R.ofQ sb100_5)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (100 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (100 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (100 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (100 : Q)⟩ hs hS a) (zdBox2 sa100_5 sb100_5 t100_5 zd100_5) :=
  zseg_box zd100_5 (by have h := zc100_5; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs100_5 h1 h2 hs hS a
theorem ea100_5 : R.Le (R.exp (R.ofQ ⟨41, 32, by decide⟩)) (R.ofQ ⟨485477, 131072, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb100_5 : R.Le (R.ofQ ⟨8990913, 1048576, by decide⟩) (R.exp (R.ofQ ⟨139, 64, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk100_5 : pcChk sa100_5 sb100_5 ⟨37, 128, by decide⟩ ⟨19, 64, by decide⟩ ⟨250379, 524288, by decide⟩ ⟨485477, 131072, by decide⟩ ⟨8990913, 1048576, by decide⟩ (zdBox2 sa100_5 sb100_5 t100_5 zd100_5) = true := by decide +kernel

theorem qb100_6 {x : R} (h1 : R.Le (R.ofQ sa100_6) x) (h2 : R.Le x (R.ofQ sb100_6)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (100 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (100 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (100 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (100 : Q)⟩ hs hS a) (zdBox2 sa100_6 sb100_6 t100_6 zd100_6) :=
  zseg_box zd100_6 (by have h := zc100_6; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs100_6 h1 h2 hs hS a
theorem ea100_6 : R.Le (R.exp (R.ofQ ⟨81, 64, by decide⟩)) (R.ofQ ⟨3823387, 1048576, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb100_6 : R.Le (R.ofQ ⟨2126309, 262144, by decide⟩) (R.exp (R.ofQ ⟨135, 64, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk100_6 : pcChk sa100_6 sb100_6 ⟨19, 64, by decide⟩ ⟨39, 128, by decide⟩ ⟨236103, 524288, by decide⟩ ⟨3823387, 1048576, by decide⟩ ⟨2126309, 262144, by decide⟩ (zdBox2 sa100_6 sb100_6 t100_6 zd100_6) = true := by decide +kernel

theorem qb100_7 {x : R} (h1 : R.Le (R.ofQ sa100_7) x) (h2 : R.Le x (R.ofQ sb100_7)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (100 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (100 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (100 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (100 : Q)⟩ hs hS a) (zdBox2 sa100_7 sb100_7 t100_7 zd100_7) :=
  zseg_box zd100_7 (by have h := zc100_7; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs100_7 h1 h2 hs hS a
theorem ea100_7 : R.Le (R.exp (R.ofQ ⟨5, 4, by decide⟩)) (R.ofQ ⟨1881077, 524288, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb100_7 : R.Le (R.ofQ ⟨8057551, 1048576, by decide⟩) (R.exp (R.ofQ ⟨33, 16, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk100_7 : pcChk sa100_7 sb100_7 ⟨39, 128, by decide⟩ ⟨5, 16, by decide⟩ ⟨445691, 1048576, by decide⟩ ⟨1881077, 524288, by decide⟩ ⟨8057551, 1048576, by decide⟩ (zdBox2 sa100_7 sb100_7 t100_7 zd100_7) = true := by decide +kernel

theorem qb100_8 {x : R} (h1 : R.Le (R.ofQ sa100_8) x) (h2 : R.Le x (R.ofQ sb100_8)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (100 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (100 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (100 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (100 : Q)⟩ hs hS a) (zdBox2 sa100_8 sb100_8 t100_8 zd100_8) :=
  zseg_box zd100_8 (by have h := zc100_8; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs100_8 h1 h2 hs hS a
theorem ea100_8 : R.Le (R.exp (R.ofQ ⟨79, 64, by decide⟩)) (R.ofQ ⟨115639, 32768, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb100_8 : R.Le (R.ofQ ⟨7644405, 1048576, by decide⟩) (R.exp (R.ofQ ⟨129, 64, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk100_8 : pcChk sa100_8 sb100_8 ⟨5, 16, by decide⟩ ⟨41, 128, by decide⟩ ⟨421063, 1048576, by decide⟩ ⟨115639, 32768, by decide⟩ ⟨7644405, 1048576, by decide⟩ (zdBox2 sa100_8 sb100_8 t100_8 zd100_8) = true := by decide +kernel

theorem qb100_9 {x : R} (h1 : R.Le (R.ofQ sa100_9) x) (h2 : R.Le x (R.ofQ sb100_9)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (100 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (100 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (100 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (100 : Q)⟩ hs hS a) (zdBox2 sa100_9 sb100_9 t100_9 zd100_9) :=
  zseg_box zd100_9 (by have h := zc100_9; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs100_9 h1 h2 hs hS a
theorem ea100_9 : R.Le (R.exp (R.ofQ ⟨39, 32, by decide⟩)) (R.ofQ ⟨3638563, 1048576, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb100_9 : R.Le (R.ofQ ⟨7262693, 1048576, by decide⟩) (R.exp (R.ofQ ⟨125, 64, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk100_9 : pcChk sa100_9 sb100_9 ⟨41, 128, by decide⟩ ⟨21, 64, by decide⟩ ⟨49773, 131072, by decide⟩ ⟨3638563, 1048576, by decide⟩ ⟨7262693, 1048576, by decide⟩ (zdBox2 sa100_9 sb100_9 t100_9 zd100_9) = true := by decide +kernel

theorem qb100_10 {x : R} (h1 : R.Le (R.ofQ sa100_10) x) (h2 : R.Le x (R.ofQ sb100_10)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (100 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (100 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (100 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (100 : Q)⟩ hs hS a) (zdBox2 sa100_10 sb100_10 t100_10 zd100_10) :=
  zseg_box zd100_10 (by have h := zc100_10; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs100_10 h1 h2 hs hS a
theorem ea100_10 : R.Le (R.exp (R.ofQ ⟨77, 64, by decide⟩)) (R.ofQ ⟨3576753, 1048576, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb100_10 : R.Le (R.ofQ ⟨6909627, 1048576, by decide⟩) (R.exp (R.ofQ ⟨61, 32, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk100_10 : pcChk sa100_10 sb100_10 ⟨21, 64, by decide⟩ ⟨43, 128, by decide⟩ ⟨376927, 1048576, by decide⟩ ⟨3576753, 1048576, by decide⟩ ⟨6909627, 1048576, by decide⟩ (zdBox2 sa100_10 sb100_10 t100_10 zd100_10) = true := by decide +kernel

theorem qb100_11 {x : R} (h1 : R.Le (R.ofQ sa100_11) x) (h2 : R.Le x (R.ofQ sb100_11)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (100 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (100 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (100 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (100 : Q)⟩ hs hS a) (zdBox2 sa100_11 sb100_11 t100_11 zd100_11) :=
  zseg_box zd100_11 (by have h := zc100_11; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs100_11 h1 h2 hs hS a
theorem ea100_11 : R.Le (R.exp (R.ofQ ⟨19, 16, by decide⟩)) (R.ofQ ⟨1757621, 524288, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb100_11 : R.Le (R.ofQ ⟨6582689, 1048576, by decide⟩) (R.exp (R.ofQ ⟨119, 64, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk100_11 : pcChk sa100_11 sb100_11 ⟨43, 128, by decide⟩ ⟨11, 32, by decide⟩ ⟨357171, 1048576, by decide⟩ ⟨1757621, 524288, by decide⟩ ⟨6582689, 1048576, by decide⟩ (zdBox2 sa100_11 sb100_11 t100_11 zd100_11) = true := by decide +kernel

theorem qb100_12 {x : R} (h1 : R.Le (R.ofQ sa100_12) x) (h2 : R.Le x (R.ofQ sb100_12)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (100 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (100 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (100 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (100 : Q)⟩ hs hS a) (zdBox2 sa100_12 sb100_12 t100_12 zd100_12) :=
  zseg_box zd100_12 (by have h := zc100_12; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs100_12 h1 h2 hs hS a
theorem ea100_12 : R.Le (R.exp (R.ofQ ⟨75, 64, by decide⟩)) (R.ofQ ⟨1727111, 524288, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb100_12 : R.Le (R.ofQ ⟨6279613, 1048576, by decide⟩) (R.exp (R.ofQ ⟨29, 16, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk100_12 : pcChk sa100_12 sb100_12 ⟨11, 32, by decide⟩ ⟨45, 128, by decide⟩ ⟨42351, 131072, by decide⟩ ⟨1727111, 524288, by decide⟩ ⟨6279613, 1048576, by decide⟩ (zdBox2 sa100_12 sb100_12 t100_12 zd100_12) = true := by decide +kernel

theorem qb100_13 {x : R} (h1 : R.Le (R.ofQ sa100_13) x) (h2 : R.Le x (R.ofQ sb100_13)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (100 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (100 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (100 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (100 : Q)⟩ hs hS a) (zdBox2 sa100_13 sb100_13 t100_13 zd100_13) :=
  zseg_box zd100_13 (by have h := zc100_13; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs100_13 h1 h2 hs hS a
theorem ea100_13 : R.Le (R.exp (R.ofQ ⟨53, 64, by decide⟩)) (R.ofQ ⟨2450211, 1048576, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb100_13 : R.Le (R.ofQ ⟨7439923, 1048576, by decide⟩) (R.exp (R.ofQ ⟨127, 64, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk100_13 : pcChk sa100_13 sb100_13 ⟨45, 128, by decide⟩ ⟨47, 128, by decide⟩ ⟨139999, 262144, by decide⟩ ⟨2450211, 1048576, by decide⟩ ⟨7439923, 1048576, by decide⟩ (zdBox2 sa100_13 sb100_13 t100_13 zd100_13) = true := by decide +kernel

theorem qb100_14 {x : R} (h1 : R.Le (R.ofQ sa100_14) x) (h2 : R.Le x (R.ofQ sb100_14)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (100 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (100 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (100 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (100 : Q)⟩ hs hS a) (zdBox2 sa100_14 sb100_14 t100_14 zd100_14) :=
  zseg_box zd100_14 (by have h := zc100_14; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs100_14 h1 h2 hs hS a
theorem ea100_14 : R.Le (R.exp (R.ofQ ⟨53, 64, by decide⟩)) (R.ofQ ⟨2449499, 1048576, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb100_14 : R.Le (R.ofQ ⟨6691227, 1048576, by decide⟩) (R.exp (R.ofQ ⟨15, 8, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk100_14 : pcChk sa100_14 sb100_14 ⟨47, 128, by decide⟩ ⟨49, 128, by decide⟩ ⟨249733, 524288, by decide⟩ ⟨2449499, 1048576, by decide⟩ ⟨6691227, 1048576, by decide⟩ (zdBox2 sa100_14 sb100_14 t100_14 zd100_14) = true := by decide +kernel

theorem qb100_15 {x : R} (h1 : R.Le (R.ofQ sa100_15) x) (h2 : R.Le x (R.ofQ sb100_15)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (100 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (100 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (100 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (100 : Q)⟩ hs hS a) (zdBox2 sa100_15 sb100_15 t100_15 zd100_15) :=
  zseg_box zd100_15 (by have h := zc100_15; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs100_15 h1 h2 hs hS a
theorem ea100_15 : R.Le (R.exp (R.ofQ ⟨13, 16, by decide⟩)) (R.ofQ ⟨1218911, 524288, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb100_15 : R.Le (R.ofQ ⟨3027893, 524288, by decide⟩) (R.exp (R.ofQ ⟨57, 32, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk100_15 : pcChk sa100_15 sb100_15 ⟨49, 128, by decide⟩ ⟨51, 128, by decide⟩ ⟨223487, 524288, by decide⟩ ⟨1218911, 524288, by decide⟩ ⟨3027893, 524288, by decide⟩ (zdBox2 sa100_15 sb100_15 t100_15 zd100_15) = true := by decide +kernel

theorem qb100_16 {x : R} (h1 : R.Le (R.ofQ sa100_16) x) (h2 : R.Le x (R.ofQ sb100_16)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (100 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (100 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (100 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (100 : Q)⟩ hs hS a) (zdBox2 sa100_16 sb100_16 t100_16 zd100_16) :=
  zseg_box zd100_16 (by have h := zc100_16; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs100_16 h1 h2 hs hS a
theorem ea100_16 : R.Le (R.exp (R.ofQ ⟨13, 16, by decide⟩)) (R.ofQ ⟨302195, 131072, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb100_16 : R.Le (R.ofQ ⟨5513763, 1048576, by decide⟩) (R.exp (R.ofQ ⟨27, 16, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk100_16 : pcChk sa100_16 sb100_16 ⟨51, 128, by decide⟩ ⟨53, 128, by decide⟩ ⟨401411, 1048576, by decide⟩ ⟨302195, 131072, by decide⟩ ⟨5513763, 1048576, by decide⟩ (zdBox2 sa100_16 sb100_16 t100_16 zd100_16) = true := by decide +kernel

theorem qb100_17 {x : R} (h1 : R.Le (R.ofQ sa100_17) x) (h2 : R.Le x (R.ofQ sb100_17)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (100 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (100 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (100 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (100 : Q)⟩ hs hS a) (zdBox2 sa100_17 sb100_17 t100_17 zd100_17) :=
  zseg_box zd100_17 (by have h := zc100_17; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs100_17 h1 h2 hs hS a
theorem ea100_17 : R.Le (R.exp (R.ofQ ⟨51, 64, by decide⟩)) (R.ofQ ⟨1195363, 524288, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb100_17 : R.Le (R.ofQ ⟨5049167, 1048576, by decide⟩) (R.exp (R.ofQ ⟨51, 32, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk100_17 : pcChk sa100_17 sb100_17 ⟨53, 128, by decide⟩ ⟨55, 128, by decide⟩ ⟨90455, 262144, by decide⟩ ⟨1195363, 524288, by decide⟩ ⟨5049167, 1048576, by decide⟩ (zdBox2 sa100_17 sb100_17 t100_17 zd100_17) = true := by decide +kernel

theorem qb100_18 {x : R} (h1 : R.Le (R.ofQ sa100_18) x) (h2 : R.Le x (R.ofQ sb100_18)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (100 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (100 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (100 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (100 : Q)⟩ hs hS a) (zdBox2 sa100_18 sb100_18 t100_18 zd100_18) :=
  zseg_box zd100_18 (by have h := zc100_18; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs100_18 h1 h2 hs hS a
theorem ea100_18 : R.Le (R.exp (R.ofQ ⟨25, 32, by decide⟩)) (R.ofQ ⟨1179501, 524288, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb100_18 : R.Le (R.ofQ ⟨4649055, 1048576, by decide⟩) (R.exp (R.ofQ ⟨97, 64, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk100_18 : pcChk sa100_18 sb100_18 ⟨55, 128, by decide⟩ ⟨57, 128, by decide⟩ ⟨81845, 262144, by decide⟩ ⟨1179501, 524288, by decide⟩ ⟨4649055, 1048576, by decide⟩ (zdBox2 sa100_18 sb100_18 t100_18 zd100_18) = true := by decide +kernel

theorem qb100_19 {x : R} (h1 : R.Le (R.ofQ sa100_19) x) (h2 : R.Le x (R.ofQ sb100_19)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (100 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (100 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (100 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (100 : Q)⟩ hs hS a) (zdBox2 sa100_19 sb100_19 t100_19 zd100_19) :=
  zseg_box zd100_19 (by have h := zc100_19; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs100_19 h1 h2 hs hS a
theorem ea100_19 : R.Le (R.exp (R.ofQ ⟨49, 64, by decide⟩)) (R.ofQ ⟨2323775, 1048576, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb100_19 : R.Le (R.ofQ ⟨1075725, 262144, by decide⟩) (R.exp (R.ofQ ⟨23, 16, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk100_19 : pcChk sa100_19 sb100_19 ⟨57, 128, by decide⟩ ⟨59, 128, by decide⟩ ⟨148691, 524288, by decide⟩ ⟨2323775, 1048576, by decide⟩ ⟨1075725, 262144, by decide⟩ (zdBox2 sa100_19 sb100_19 t100_19 zd100_19) = true := by decide +kernel

theorem qb100_20 {x : R} (h1 : R.Le (R.ofQ sa100_20) x) (h2 : R.Le x (R.ofQ sb100_20)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (100 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (100 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (100 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (100 : Q)⟩ hs hS a) (zdBox2 sa100_20 sb100_20 t100_20 zd100_20) :=
  zseg_box zd100_20 (by have h := zc100_20; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs100_20 h1 h2 hs hS a
theorem ea100_20 : R.Le (R.exp (R.ofQ ⟨3, 4, by decide⟩)) (R.ofQ ⟨2286183, 1048576, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb100_20 : R.Le (R.ofQ ⟨4002105, 1048576, by decide⟩) (R.exp (R.ofQ ⟨87, 64, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk100_20 : pcChk sa100_20 sb100_20 ⟨59, 128, by decide⟩ ⟨61, 128, by decide⟩ ⟨271219, 1048576, by decide⟩ ⟨2286183, 1048576, by decide⟩ ⟨4002105, 1048576, by decide⟩ (zdBox2 sa100_20 sb100_20 t100_20 zd100_20) = true := by decide +kernel

theorem qb100_21 {x : R} (h1 : R.Le (R.ofQ sa100_21) x) (h2 : R.Le x (R.ofQ sb100_21)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (100 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (100 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (100 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (100 : Q)⟩ hs hS a) (zdBox2 sa100_21 sb100_21 t100_21 zd100_21) :=
  zseg_box zd100_21 (by have h := zc100_21; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs100_21 h1 h2 hs hS a
theorem ea100_21 : R.Le (R.exp (R.ofQ ⟨47, 64, by decide⟩)) (R.ofQ ⟨2247143, 1048576, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb100_21 : R.Le (R.ofQ ⟨1869807, 524288, by decide⟩) (R.exp (R.ofQ ⟨83, 64, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk100_21 : pcChk sa100_21 sb100_21 ⟨61, 128, by decide⟩ ⟨63, 128, by decide⟩ ⟨124183, 524288, by decide⟩ ⟨2247143, 1048576, by decide⟩ ⟨1869807, 524288, by decide⟩ (zdBox2 sa100_21 sb100_21 t100_21 zd100_21) = true := by decide +kernel

theorem qb100_22 {x : R} (h1 : R.Le (R.ofQ sa100_22) x) (h2 : R.Le x (R.ofQ sb100_22)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (100 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (100 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (100 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (100 : Q)⟩ hs hS a) (zdBox2 sa100_22 sb100_22 t100_22 zd100_22) :=
  zseg_box zd100_22 (by have h := zc100_22; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs100_22 h1 h2 hs hS a
theorem ea100_22 : R.Le (R.exp (R.ofQ ⟨23, 32, by decide⟩)) (R.ofQ ⟨2207381, 1048576, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb100_22 : R.Le (R.ofQ ⟨877407, 262144, by decide⟩) (R.exp (R.ofQ ⟨79, 64, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk100_22 : pcChk sa100_22 sb100_22 ⟨63, 128, by decide⟩ ⟨65, 128, by decide⟩ ⟨228375, 1048576, by decide⟩ ⟨2207381, 1048576, by decide⟩ ⟨877407, 262144, by decide⟩ (zdBox2 sa100_22 sb100_22 t100_22 zd100_22) = true := by decide +kernel

theorem qb100_23 {x : R} (h1 : R.Le (R.ofQ sa100_23) x) (h2 : R.Le x (R.ofQ sb100_23)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (100 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (100 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (100 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (100 : Q)⟩ hs hS a) (zdBox2 sa100_23 sb100_23 t100_23 zd100_23) :=
  zseg_box zd100_23 (by have h := zc100_23; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs100_23 h1 h2 hs hS a
theorem ea100_23 : R.Le (R.exp (R.ofQ ⟨15, 32, by decide⟩)) (R.ofQ ⟨1716157, 1048576, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb100_23 : R.Le (R.ofQ ⟨1933073, 524288, by decide⟩) (R.exp (R.ofQ ⟨85, 64, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk100_23 : pcChk sa100_23 sb100_23 ⟨65, 128, by decide⟩ ⟨69, 128, by decide⟩ ⟨83015, 262144, by decide⟩ ⟨1716157, 1048576, by decide⟩ ⟨1933073, 524288, by decide⟩ (zdBox2 sa100_23 sb100_23 t100_23 zd100_23) = true := by decide +kernel

theorem qb100_24 {x : R} (h1 : R.Le (R.ofQ sa100_24) x) (h2 : R.Le x (R.ofQ sb100_24)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (100 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (100 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (100 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (100 : Q)⟩ hs hS a) (zdBox2 sa100_24 sb100_24 t100_24 zd100_24) :=
  zseg_box zd100_24 (by have h := zc100_24; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs100_24 h1 h2 hs hS a
theorem ea100_24 : R.Le (R.exp (R.ofQ ⟨15, 32, by decide⟩)) (R.ofQ ⟨1726031, 1048576, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb100_24 : R.Le (R.ofQ ⟨3385715, 1048576, by decide⟩) (R.exp (R.ofQ ⟨77, 64, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk100_24 : pcChk sa100_24 sb100_24 ⟨69, 128, by decide⟩ ⟨73, 128, by decide⟩ ⟨276843, 1048576, by decide⟩ ⟨1726031, 1048576, by decide⟩ ⟨3385715, 1048576, by decide⟩ (zdBox2 sa100_24 sb100_24 t100_24 zd100_24) = true := by decide +kernel

theorem qb100_25 {x : R} (h1 : R.Le (R.ofQ sa100_25) x) (h2 : R.Le x (R.ofQ sb100_25)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (100 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (100 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (100 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (100 : Q)⟩ hs hS a) (zdBox2 sa100_25 sb100_25 t100_25 zd100_25) :=
  zseg_box zd100_25 (by have h := zc100_25; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs100_25 h1 h2 hs hS a
theorem ea100_25 : R.Le (R.exp (R.ofQ ⟨15, 32, by decide⟩)) (R.ofQ ⟨860301, 524288, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb100_25 : R.Le (R.ofQ ⟨754485, 262144, by decide⟩) (R.exp (R.ofQ ⟨69, 64, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk100_25 : pcChk sa100_25 sb100_25 ⟨73, 128, by decide⟩ ⟨77, 128, by decide⟩ ⟨234119, 1048576, by decide⟩ ⟨860301, 524288, by decide⟩ ⟨754485, 262144, by decide⟩ (zdBox2 sa100_25 sb100_25 t100_25 zd100_25) = true := by decide +kernel

theorem qb100_26 {x : R} (h1 : R.Le (R.ofQ sa100_26) x) (h2 : R.Le x (R.ofQ sb100_26)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (100 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (100 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (100 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (100 : Q)⟩ hs hS a) (zdBox2 sa100_26 sb100_26 t100_26 zd100_26) :=
  zseg_box zd100_26 (by have h := zc100_26; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs100_26 h1 h2 hs hS a
theorem ea100_26 : R.Le (R.exp (R.ofQ ⟨15, 32, by decide⟩)) (R.ofQ ⟨1705279, 1048576, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb100_26 : R.Le (R.ofQ ⟨2731725, 1048576, by decide⟩) (R.exp (R.ofQ ⟨63, 64, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk100_26 : pcChk sa100_26 sb100_26 ⟨77, 128, by decide⟩ ⟨81, 128, by decide⟩ ⟨200817, 1048576, by decide⟩ ⟨1705279, 1048576, by decide⟩ ⟨2731725, 1048576, by decide⟩ (zdBox2 sa100_26 sb100_26 t100_26 zd100_26) = true := by decide +kernel

theorem qb100_27 {x : R} (h1 : R.Le (R.ofQ sa100_27) x) (h2 : R.Le x (R.ofQ sb100_27)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (100 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (100 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (100 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (100 : Q)⟩ hs hS a) (zdBox2 sa100_27 sb100_27 t100_27 zd100_27) :=
  zseg_box zd100_27 (by have h := zc100_27; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs100_27 h1 h2 hs hS a
theorem ea100_27 : R.Le (R.exp (R.ofQ ⟨29, 64, by decide⟩)) (R.ofQ ⟨841959, 524288, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb100_27 : R.Le (R.ofQ ⟨1252781, 524288, by decide⟩) (R.exp (R.ofQ ⟨57, 64, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk100_27 : pcChk sa100_27 sb100_27 ⟨81, 128, by decide⟩ ⟨85, 128, by decide⟩ ⟨87319, 524288, by decide⟩ ⟨841959, 524288, by decide⟩ ⟨1252781, 524288, by decide⟩ (zdBox2 sa100_27 sb100_27 t100_27 zd100_27) = true := by decide +kernel

theorem qb100_28 {x : R} (h1 : R.Le (R.ofQ sa100_28) x) (h2 : R.Le x (R.ofQ sb100_28)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (100 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (100 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (100 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (100 : Q)⟩ hs hS a) (zdBox2 sa100_28 sb100_28 t100_28 zd100_28) :=
  zseg_box zd100_28 (by have h := zc100_28; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs100_28 h1 h2 hs hS a
theorem ea100_28 : R.Le (R.exp (R.ofQ ⟨7, 16, by decide⟩)) (R.ofQ ⟨25925, 16384, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb100_28 : R.Le (R.ofQ ⟨72635, 32768, by decide⟩) (R.exp (R.ofQ ⟨13, 16, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk100_28 : pcChk sa100_28 sb100_28 ⟨85, 128, by decide⟩ ⟨89, 128, by decide⟩ ⟨76931, 524288, by decide⟩ ⟨25925, 16384, by decide⟩ ⟨72635, 32768, by decide⟩ (zdBox2 sa100_28 sb100_28 t100_28 zd100_28) = true := by decide +kernel

theorem qb100_29 {x : R} (h1 : R.Le (R.ofQ sa100_29) x) (h2 : R.Le x (R.ofQ sb100_29)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (100 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (100 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (100 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (100 : Q)⟩ hs hS a) (zdBox2 sa100_29 sb100_29 t100_29 zd100_29) :=
  zseg_box zd100_29 (by have h := zc100_29; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs100_29 h1 h2 hs hS a
theorem ea100_29 : R.Le (R.exp (R.ofQ ⟨27, 64, by decide⟩)) (R.ofQ ⟨1632949, 1048576, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb100_29 : R.Le (R.ofQ ⟨544293, 262144, by decide⟩) (R.exp (R.ofQ ⟨3, 4, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk100_29 : pcChk sa100_29 sb100_29 ⟨89, 128, by decide⟩ ⟨93, 128, by decide⟩ ⟨137199, 1048576, by decide⟩ ⟨1632949, 1048576, by decide⟩ ⟨544293, 262144, by decide⟩ (zdBox2 sa100_29 sb100_29 t100_29 zd100_29) = true := by decide +kernel

theorem qb100_30 {x : R} (h1 : R.Le (R.ofQ sa100_30) x) (h2 : R.Le x (R.ofQ sb100_30)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (100 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (100 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (100 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (100 : Q)⟩ hs hS a) (zdBox2 sa100_30 sb100_30 t100_30 zd100_30) :=
  zseg_box zd100_30 (by have h := zc100_30; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs100_30 h1 h2 hs hS a
theorem ea100_30 : R.Le (R.exp (R.ofQ ⟨13, 32, by decide⟩)) (R.ofQ ⟨1606369, 1048576, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb100_30 : R.Le (R.ofQ ⟨1028125, 524288, by decide⟩) (R.exp (R.ofQ ⟨45, 64, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk100_30 : pcChk sa100_30 sb100_30 ⟨93, 128, by decide⟩ ⟨97, 128, by decide⟩ ⟨61839, 524288, by decide⟩ ⟨1606369, 1048576, by decide⟩ ⟨1028125, 524288, by decide⟩ (zdBox2 sa100_30 sb100_30 t100_30 zd100_30) = true := by decide +kernel

theorem qb100_31 {x : R} (h1 : R.Le (R.ofQ sa100_31) x) (h2 : R.Le x (R.ofQ sb100_31)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (100 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (100 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (100 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (100 : Q)⟩ hs hS a) (zdBox2 sa100_31 sb100_31 t100_31 zd100_31) :=
  zseg_box zd100_31 (by have h := zc100_31; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs100_31 h1 h2 hs hS a
theorem ea100_31 : R.Le (R.exp (R.ofQ ⟨25, 64, by decide⟩)) (R.ofQ ⟨790115, 524288, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb100_31 : R.Le (R.ofQ ⟨1955753, 1048576, by decide⟩) (R.exp (R.ofQ ⟨41, 64, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk100_31 : pcChk sa100_31 sb100_31 ⟨97, 128, by decide⟩ ⟨101, 128, by decide⟩ ⟨112569, 1048576, by decide⟩ ⟨790115, 524288, by decide⟩ ⟨1955753, 1048576, by decide⟩ (zdBox2 sa100_31 sb100_31 t100_31 zd100_31) = true := by decide +kernel

theorem qb100_32 {x : R} (h1 : R.Le (R.ofQ sa100_32) x) (h2 : R.Le x (R.ofQ sb100_32)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (100 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (100 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (100 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (100 : Q)⟩ hs hS a) (zdBox2 sa100_32 sb100_32 t100_32 zd100_32) :=
  zseg_box zd100_32 (by have h := zc100_32; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs100_32 h1 h2 hs hS a
theorem ea100_32 : R.Le (R.exp (R.ofQ ⟨3, 8, by decide⟩)) (R.ofQ ⟨1555001, 1048576, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb100_32 : R.Le (R.ofQ ⟨116959, 65536, by decide⟩) (R.exp (R.ofQ ⟨39, 64, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk100_32 : pcChk sa100_32 sb100_32 ⟨101, 128, by decide⟩ ⟨105, 128, by decide⟩ ⟨12915, 131072, by decide⟩ ⟨1555001, 1048576, by decide⟩ ⟨116959, 65536, by decide⟩ (zdBox2 sa100_32 sb100_32 t100_32 zd100_32) = true := by decide +kernel

theorem qb100_33 {x : R} (h1 : R.Le (R.ofQ sa100_33) x) (h2 : R.Le x (R.ofQ sb100_33)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (100 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (100 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (100 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (100 : Q)⟩ hs hS a) (zdBox2 sa100_33 sb100_33 t100_33 zd100_33) :=
  zseg_box zd100_33 (by have h := zc100_33; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs100_33 h1 h2 hs hS a
theorem ea100_33 : R.Le (R.exp (R.ofQ ⟨23, 64, by decide⟩)) (R.ofQ ⟨1530941, 1048576, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb100_33 : R.Le (R.ofQ ⟨899869, 524288, by decide⟩) (R.exp (R.ofQ ⟨9, 16, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk100_33 : pcChk sa100_33 sb100_33 ⟨105, 128, by decide⟩ ⟨17, 20, by decide⟩ ⟨47757, 524288, by decide⟩ ⟨1530941, 1048576, by decide⟩ ⟨899869, 524288, by decide⟩ (zdBox2 sa100_33 sb100_33 t100_33 zd100_33) = true := by decide +kernel

/-- The pieces `(q, α/2, β/2)` over `t ∈ [1/4, 17/20]`. -/
def pl100 : List (Q × Q × Q) := [
  (⟨17, 64, by decide⟩, qhalf * ⟨43, 32, by decide⟩, qhalf * ⟨77, 32, by decide⟩),
  (⟨35, 128, by decide⟩, qhalf * ⟨85, 64, by decide⟩, qhalf * ⟨75, 32, by decide⟩),
  (⟨9, 32, by decide⟩, qhalf * ⟨21, 16, by decide⟩, qhalf * ⟨73, 32, by decide⟩),
  (⟨37, 128, by decide⟩, qhalf * ⟨83, 64, by decide⟩, qhalf * ⟨143, 64, by decide⟩),
  (⟨19, 64, by decide⟩, qhalf * ⟨41, 32, by decide⟩, qhalf * ⟨139, 64, by decide⟩),
  (⟨39, 128, by decide⟩, qhalf * ⟨81, 64, by decide⟩, qhalf * ⟨135, 64, by decide⟩),
  (⟨5, 16, by decide⟩, qhalf * ⟨5, 4, by decide⟩, qhalf * ⟨33, 16, by decide⟩),
  (⟨41, 128, by decide⟩, qhalf * ⟨79, 64, by decide⟩, qhalf * ⟨129, 64, by decide⟩),
  (⟨21, 64, by decide⟩, qhalf * ⟨39, 32, by decide⟩, qhalf * ⟨125, 64, by decide⟩),
  (⟨43, 128, by decide⟩, qhalf * ⟨77, 64, by decide⟩, qhalf * ⟨61, 32, by decide⟩),
  (⟨11, 32, by decide⟩, qhalf * ⟨19, 16, by decide⟩, qhalf * ⟨119, 64, by decide⟩),
  (⟨45, 128, by decide⟩, qhalf * ⟨75, 64, by decide⟩, qhalf * ⟨29, 16, by decide⟩),
  (⟨47, 128, by decide⟩, qhalf * ⟨53, 64, by decide⟩, qhalf * ⟨127, 64, by decide⟩),
  (⟨49, 128, by decide⟩, qhalf * ⟨53, 64, by decide⟩, qhalf * ⟨15, 8, by decide⟩),
  (⟨51, 128, by decide⟩, qhalf * ⟨13, 16, by decide⟩, qhalf * ⟨57, 32, by decide⟩),
  (⟨53, 128, by decide⟩, qhalf * ⟨13, 16, by decide⟩, qhalf * ⟨27, 16, by decide⟩),
  (⟨55, 128, by decide⟩, qhalf * ⟨51, 64, by decide⟩, qhalf * ⟨51, 32, by decide⟩),
  (⟨57, 128, by decide⟩, qhalf * ⟨25, 32, by decide⟩, qhalf * ⟨97, 64, by decide⟩),
  (⟨59, 128, by decide⟩, qhalf * ⟨49, 64, by decide⟩, qhalf * ⟨23, 16, by decide⟩),
  (⟨61, 128, by decide⟩, qhalf * ⟨3, 4, by decide⟩, qhalf * ⟨87, 64, by decide⟩),
  (⟨63, 128, by decide⟩, qhalf * ⟨47, 64, by decide⟩, qhalf * ⟨83, 64, by decide⟩),
  (⟨65, 128, by decide⟩, qhalf * ⟨23, 32, by decide⟩, qhalf * ⟨79, 64, by decide⟩),
  (⟨69, 128, by decide⟩, qhalf * ⟨15, 32, by decide⟩, qhalf * ⟨85, 64, by decide⟩),
  (⟨73, 128, by decide⟩, qhalf * ⟨15, 32, by decide⟩, qhalf * ⟨77, 64, by decide⟩),
  (⟨77, 128, by decide⟩, qhalf * ⟨15, 32, by decide⟩, qhalf * ⟨69, 64, by decide⟩),
  (⟨81, 128, by decide⟩, qhalf * ⟨15, 32, by decide⟩, qhalf * ⟨63, 64, by decide⟩),
  (⟨85, 128, by decide⟩, qhalf * ⟨29, 64, by decide⟩, qhalf * ⟨57, 64, by decide⟩),
  (⟨89, 128, by decide⟩, qhalf * ⟨7, 16, by decide⟩, qhalf * ⟨13, 16, by decide⟩),
  (⟨93, 128, by decide⟩, qhalf * ⟨27, 64, by decide⟩, qhalf * ⟨3, 4, by decide⟩),
  (⟨97, 128, by decide⟩, qhalf * ⟨13, 32, by decide⟩, qhalf * ⟨45, 64, by decide⟩),
  (⟨101, 128, by decide⟩, qhalf * ⟨25, 64, by decide⟩, qhalf * ⟨41, 64, by decide⟩),
  (⟨105, 128, by decide⟩, qhalf * ⟨3, 8, by decide⟩, qhalf * ⟨39, 64, by decide⟩),
  (qr 17 19, qhalf * ⟨23, 64, by decide⟩, qhalf * ⟨9, 16, by decide⟩)]

abbrev px100 : Q × Q × Q := (⟨33, 128, by decide⟩, qhalf * ⟨89, 64, by decide⟩, qhalf * ⟨39, 16, by decide⟩)

theorem pcok100 : PcOK (fun t => logAbsU (zseg (100 : Q) 100 hh1_100 hhH_100) 1 (R.ofQ (qr 2 0) * t)) 1 (invSucc 3) (px100 :: pl100) :=
  ⟨by decide, by decide, piece_logbox hh1_100 hhH_100 qb100_0 pk100_0 ea100_0 eb100_0,
    ⟨by decide, by decide, piece_logbox hh1_100 hhH_100 qb100_1 pk100_1 ea100_1 eb100_1,
    ⟨by decide, by decide, piece_logbox hh1_100 hhH_100 qb100_2 pk100_2 ea100_2 eb100_2,
    ⟨by decide, by decide, piece_logbox hh1_100 hhH_100 qb100_3 pk100_3 ea100_3 eb100_3,
    ⟨by decide, by decide, piece_logbox hh1_100 hhH_100 qb100_4 pk100_4 ea100_4 eb100_4,
    ⟨by decide, by decide, piece_logbox hh1_100 hhH_100 qb100_5 pk100_5 ea100_5 eb100_5,
    ⟨by decide, by decide, piece_logbox hh1_100 hhH_100 qb100_6 pk100_6 ea100_6 eb100_6,
    ⟨by decide, by decide, piece_logbox hh1_100 hhH_100 qb100_7 pk100_7 ea100_7 eb100_7,
    ⟨by decide, by decide, piece_logbox hh1_100 hhH_100 qb100_8 pk100_8 ea100_8 eb100_8,
    ⟨by decide, by decide, piece_logbox hh1_100 hhH_100 qb100_9 pk100_9 ea100_9 eb100_9,
    ⟨by decide, by decide, piece_logbox hh1_100 hhH_100 qb100_10 pk100_10 ea100_10 eb100_10,
    ⟨by decide, by decide, piece_logbox hh1_100 hhH_100 qb100_11 pk100_11 ea100_11 eb100_11,
    ⟨by decide, by decide, piece_logbox hh1_100 hhH_100 qb100_12 pk100_12 ea100_12 eb100_12,
    ⟨by decide, by decide, piece_logbox hh1_100 hhH_100 qb100_13 pk100_13 ea100_13 eb100_13,
    ⟨by decide, by decide, piece_logbox hh1_100 hhH_100 qb100_14 pk100_14 ea100_14 eb100_14,
    ⟨by decide, by decide, piece_logbox hh1_100 hhH_100 qb100_15 pk100_15 ea100_15 eb100_15,
    ⟨by decide, by decide, piece_logbox hh1_100 hhH_100 qb100_16 pk100_16 ea100_16 eb100_16,
    ⟨by decide, by decide, piece_logbox hh1_100 hhH_100 qb100_17 pk100_17 ea100_17 eb100_17,
    ⟨by decide, by decide, piece_logbox hh1_100 hhH_100 qb100_18 pk100_18 ea100_18 eb100_18,
    ⟨by decide, by decide, piece_logbox hh1_100 hhH_100 qb100_19 pk100_19 ea100_19 eb100_19,
    ⟨by decide, by decide, piece_logbox hh1_100 hhH_100 qb100_20 pk100_20 ea100_20 eb100_20,
    ⟨by decide, by decide, piece_logbox hh1_100 hhH_100 qb100_21 pk100_21 ea100_21 eb100_21,
    ⟨by decide, by decide, piece_logbox hh1_100 hhH_100 qb100_22 pk100_22 ea100_22 eb100_22,
    ⟨by decide, by decide, piece_logbox hh1_100 hhH_100 qb100_23 pk100_23 ea100_23 eb100_23,
    ⟨by decide, by decide, piece_logbox hh1_100 hhH_100 qb100_24 pk100_24 ea100_24 eb100_24,
    ⟨by decide, by decide, piece_logbox hh1_100 hhH_100 qb100_25 pk100_25 ea100_25 eb100_25,
    ⟨by decide, by decide, piece_logbox hh1_100 hhH_100 qb100_26 pk100_26 ea100_26 eb100_26,
    ⟨by decide, by decide, piece_logbox hh1_100 hhH_100 qb100_27 pk100_27 ea100_27 eb100_27,
    ⟨by decide, by decide, piece_logbox hh1_100 hhH_100 qb100_28 pk100_28 ea100_28 eb100_28,
    ⟨by decide, by decide, piece_logbox hh1_100 hhH_100 qb100_29 pk100_29 ea100_29 eb100_29,
    ⟨by decide, by decide, piece_logbox hh1_100 hhH_100 qb100_30 pk100_30 ea100_30 eb100_30,
    ⟨by decide, by decide, piece_logbox hh1_100 hhH_100 qb100_31 pk100_31 ea100_31 eb100_31,
    ⟨by decide, by decide, piece_logbox hh1_100 hhH_100 qb100_32 pk100_32 ea100_32 eb100_32,
    ⟨by decide, by decide, piece_logbox hh1_100 hhH_100 qb100_33 pk100_33 ea100_33 eb100_33,
    trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

/-- **`|∫_{1/4}^{17/20} log |ζ(2t + 100i)| dt| ≤ 39/100`**, in the form of the side hypotheses of `turing_certify_wide`. -/
theorem side100 : ∀ {h : R → R} {M : Nat} {ωh : Nat → Nat} (hh : R.UCOn h M ωh) (h1 : Q.Le (Q.abs (invSucc 3)) (mq M))
      (h2 : Q.Le (Q.abs (qr 17 19)) (mq M)),
      (∀ q, Q.Le (invSucc 3) q → Q.Le q (qr 17 19) →
        R.Eqv (h (R.ofQ q)) (logAbsU (zseg (100 : Q) 100 hh1_100 hhH_100) 1 (R.ofQ (qr 2 0) * R.ofQ q))) →
      R.Le (R.abs (R.integral hh h1 h2)) (R.ofQ ⟨39, 100, by decide⟩) :=
  side_num_bd hh1_100 hhH_100 (zseg_low_of hh1_100 hhH_100 zseg100) pl100 px100 pcok100 rfl (by decide +kernel) (by decide +kernel)

end Cx

end TDLean.Constructive
