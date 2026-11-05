/-
  TDLean.Constructive.CxSide344 -- **the near side of Turing's rectangle at height `344` by certified quadrature** (W739):
  `|∫_{1/4}^{17/20} log |ζ(2t + 344i)| dt| ≤ 3/5` (`side344`), the hypothesis `hNT` of `turing_certify_wideF`, as
  `side100`/`side200` (W693). The `47` pieces of `CxZetaSeg344` that meet `σ ∈ [½, 17/10]` give boxes of `ζ`, hence
  `α/2 ≤ log |ζ| ≤ β/2` (`piece_logbox`), and the integral lies in `[0.3068, 0.5809]`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxSideQuad
import TDLean.Constructive.CxTuringZRe344

namespace TDLean.Constructive

open Q

namespace Cx

set_option Elab.async false
set_option linter.style.longLine false
set_option maxRecDepth 20000

theorem hh1_344 : Q.Le 1 (344 : Q) := by decide
theorem hhH_344 : Q.Le (Q.abs (344 : Q)) (mq 344) := by decide

theorem qb344_0 {x : R} (h1 : R.Le (R.ofQ sa344_0) x) (h2 : R.Le x (R.ofQ sb344_0)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (344 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (344 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (344 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (344 : Q)⟩ hs hS a) (zdBox2 sa344_0 sb344_0 t344_0 zd344_0) :=
  zseg_box zd344_0 (by have h := zc344_0; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs344_0 h1 h2 hs hS a
theorem ea344_0 : R.Le (R.exp (R.ofQ ⟨37, 32, by decide⟩)) (R.ofQ ⟨1710217, 524288, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb344_0 : R.Le (R.ofQ ⟨520397, 16384, by decide⟩) (R.exp (R.ofQ ⟨223, 64, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk344_0 : pcChk sa344_0 sb344_0 ⟨1, 4, by decide⟩ ⟨65, 256, by decide⟩ ⟨4407655, 1048576, by decide⟩ ⟨1710217, 524288, by decide⟩ ⟨520397, 16384, by decide⟩ (zdBox2 sa344_0 sb344_0 t344_0 zd344_0) = true := by decide +kernel

theorem qb344_1 {x : R} (h1 : R.Le (R.ofQ sa344_1) x) (h2 : R.Le x (R.ofQ sb344_1)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (344 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (344 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (344 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (344 : Q)⟩ hs hS a) (zdBox2 sa344_1 sb344_1 t344_1 zd344_1) :=
  zseg_box zd344_1 (by have h := zc344_1; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs344_1 h1 h2 hs hS a
theorem ea344_1 : R.Le (R.exp (R.ofQ ⟨17, 16, by decide⟩)) (R.ofQ ⟨3097337, 1048576, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb344_1 : R.Le (R.ofQ ⟨33884001, 1048576, by decide⟩) (R.exp (R.ofQ ⟨7, 2, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk344_1 : pcChk sa344_1 sb344_1 ⟨65, 256, by decide⟩ ⟨33, 128, by decide⟩ ⟨2207421, 524288, by decide⟩ ⟨3097337, 1048576, by decide⟩ ⟨33884001, 1048576, by decide⟩ (zdBox2 sa344_1 sb344_1 t344_1 zd344_1) = true := by decide +kernel

theorem qb344_2 {x : R} (h1 : R.Le (R.ofQ sa344_2) x) (h2 : R.Le x (R.ofQ sb344_2)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (344 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (344 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (344 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (344 : Q)⟩ hs hS a) (zdBox2 sa344_2 sb344_2 t344_2 zd344_2) :=
  zseg_box zd344_2 (by have h := zc344_2; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs344_2 h1 h2 hs hS a
theorem ea344_2 : R.Le (R.exp (R.ofQ ⟨35, 32, by decide⟩)) (R.ofQ ⟨3222593, 1048576, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb344_2 : R.Le (R.ofQ ⟨32366353, 1048576, by decide⟩) (R.exp (R.ofQ ⟨221, 64, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk344_2 : pcChk sa344_2 sb344_2 ⟨33, 128, by decide⟩ ⟨67, 256, by decide⟩ ⟨2143807, 524288, by decide⟩ ⟨3222593, 1048576, by decide⟩ ⟨32366353, 1048576, by decide⟩ (zdBox2 sa344_2 sb344_2 t344_2 zd344_2) = true := by decide +kernel

theorem qb344_3 {x : R} (h1 : R.Le (R.ofQ sa344_3) x) (h2 : R.Le x (R.ofQ sb344_3)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (344 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (344 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (344 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (344 : Q)⟩ hs hS a) (zdBox2 sa344_3 sb344_3 t344_3 zd344_3) :=
  zseg_box zd344_3 (by have h := zc344_3; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs344_3 h1 h2 hs hS a
theorem ea344_3 : R.Le (R.exp (R.ofQ ⟨73, 64, by decide⟩)) (R.ofQ ⟨835599, 262144, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb344_3 : R.Le (R.ofQ ⟨30936169, 1048576, by decide⟩) (R.exp (R.ofQ ⟨109, 32, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk344_3 : pcChk sa344_3 sb344_3 ⟨67, 256, by decide⟩ ⟨17, 64, by decide⟩ ⟨4164573, 1048576, by decide⟩ ⟨835599, 262144, by decide⟩ ⟨30936169, 1048576, by decide⟩ (zdBox2 sa344_3 sb344_3 t344_3 zd344_3) = true := by decide +kernel

theorem qb344_4 {x : R} (h1 : R.Le (R.ofQ sa344_4) x) (h2 : R.Le x (R.ofQ sb344_4)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (344 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (344 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (344 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (344 : Q)⟩ hs hS a) (zdBox2 sa344_4 sb344_4 t344_4 zd344_4) :=
  zseg_box zd344_4 (by have h := zc344_4; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs344_4 h1 h2 hs hS a
theorem ea344_4 : R.Le (R.exp (R.ofQ ⟨75, 64, by decide⟩)) (R.ofQ ⟨54011, 16384, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb344_4 : R.Le (R.ofQ ⟨29587841, 1048576, by decide⟩) (R.exp (R.ofQ ⟨215, 64, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk344_4 : pcChk sa344_4 sb344_4 ⟨17, 64, by decide⟩ ⟨69, 256, by decide⟩ ⟨4045563, 1048576, by decide⟩ ⟨54011, 16384, by decide⟩ ⟨29587841, 1048576, by decide⟩ (zdBox2 sa344_4 sb344_4 t344_4 zd344_4) = true := by decide +kernel

theorem qb344_5 {x : R} (h1 : R.Le (R.ofQ sa344_5) x) (h2 : R.Le x (R.ofQ sb344_5)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (344 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (344 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (344 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (344 : Q)⟩ hs hS a) (zdBox2 sa344_5 sb344_5 t344_5 zd344_5) :=
  zseg_box zd344_5 (by have h := zc344_5; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs344_5 h1 h2 hs hS a
theorem ea344_5 : R.Le (R.exp (R.ofQ ⟨77, 64, by decide⟩)) (R.ofQ ⟨1782755, 524288, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb344_5 : R.Le (R.ofQ ⟨55305, 2048, by decide⟩) (R.exp (R.ofQ ⟨53, 16, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk344_5 : pcChk sa344_5 sb344_5 ⟨69, 256, by decide⟩ ⟨35, 128, by decide⟩ ⟨982609, 262144, by decide⟩ ⟨1782755, 524288, by decide⟩ ⟨55305, 2048, by decide⟩ (zdBox2 sa344_5 sb344_5 t344_5 zd344_5) = true := by decide +kernel

theorem qb344_6 {x : R} (h1 : R.Le (R.ofQ sa344_6) x) (h2 : R.Le x (R.ofQ sb344_6)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (344 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (344 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (344 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (344 : Q)⟩ hs hS a) (zdBox2 sa344_6 sb344_6 t344_6 zd344_6) :=
  zseg_box zd344_6 (by have h := zc344_6; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs344_6 h1 h2 hs hS a
theorem ea344_6 : R.Le (R.exp (R.ofQ ⟨79, 64, by decide⟩)) (R.ofQ ⟨3668833, 1048576, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb344_6 : R.Le (R.ofQ ⟨6779067, 262144, by decide⟩) (R.exp (R.ofQ ⟨105, 32, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk344_6 : pcChk sa344_6 sb344_6 ⟨35, 128, by decide⟩ ⟨71, 256, by decide⟩ ⟨3819049, 1048576, by decide⟩ ⟨3668833, 1048576, by decide⟩ ⟨6779067, 262144, by decide⟩ (zdBox2 sa344_6 sb344_6 t344_6 zd344_6) = true := by decide +kernel

theorem qb344_7 {x : R} (h1 : R.Le (R.ofQ sa344_7) x) (h2 : R.Le x (R.ofQ sb344_7)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (344 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (344 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (344 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (344 : Q)⟩ hs hS a) (zdBox2 sa344_7 sb344_7 t344_7 zd344_7) :=
  zseg_box zd344_7 (by have h := zc344_7; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs344_7 h1 h2 hs hS a
theorem ea344_7 : R.Le (R.exp (R.ofQ ⟨5, 4, by decide⟩)) (R.ofQ ⟨58855, 16384, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb344_7 : R.Le (R.ofQ ⟨12991819, 524288, by decide⟩) (R.exp (R.ofQ ⟨207, 64, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk344_7 : pcChk sa344_7 sb344_7 ⟨71, 256, by decide⟩ ⟨9, 32, by decide⟩ ⟨3711265, 1048576, by decide⟩ ⟨58855, 16384, by decide⟩ ⟨12991819, 524288, by decide⟩ (zdBox2 sa344_7 sb344_7 t344_7 zd344_7) = true := by decide +kernel

theorem qb344_8 {x : R} (h1 : R.Le (R.ofQ sa344_8) x) (h2 : R.Le x (R.ofQ sb344_8)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (344 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (344 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (344 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (344 : Q)⟩ hs hS a) (zdBox2 sa344_8 sb344_8 t344_8 zd344_8) :=
  zseg_box zd344_8 (by have h := zc344_8; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs344_8 h1 h2 hs hS a
theorem ea344_8 : R.Le (R.exp (R.ofQ ⟨41, 32, by decide⟩)) (R.ofQ ⟨1929619, 524288, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb344_8 : R.Le (R.ofQ ⟨24914061, 1048576, by decide⟩) (R.exp (R.ofQ ⟨51, 16, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk344_8 : pcChk sa344_8 sb344_8 ⟨9, 32, by decide⟩ ⟨73, 256, by decide⟩ ⟨1803477, 524288, by decide⟩ ⟨1929619, 524288, by decide⟩ ⟨24914061, 1048576, by decide⟩ (zdBox2 sa344_8 sb344_8 t344_8 zd344_8) = true := by decide +kernel

theorem qb344_9 {x : R} (h1 : R.Le (R.ofQ sa344_9) x) (h2 : R.Le x (R.ofQ sb344_9)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (344 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (344 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (344 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (344 : Q)⟩ hs hS a) (zdBox2 sa344_9 sb344_9 t344_9 zd344_9) :=
  zseg_box zd344_9 (by have h := zc344_9; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs344_9 h1 h2 hs hS a
theorem ea344_9 : R.Le (R.exp (R.ofQ ⟨83, 64, by decide⟩)) (R.ofQ ⟨3946473, 1048576, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb344_9 : R.Le (R.ofQ ⟨11951795, 524288, by decide⟩) (R.exp (R.ofQ ⟨101, 32, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk344_9 : pcChk sa344_9 sb344_9 ⟨73, 256, by decide⟩ ⟨37, 128, by decide⟩ ⟨876497, 262144, by decide⟩ ⟨3946473, 1048576, by decide⟩ ⟨11951795, 524288, by decide⟩ (zdBox2 sa344_9 sb344_9 t344_9 zd344_9) = true := by decide +kernel

theorem qb344_10 {x : R} (h1 : R.Le (R.ofQ sa344_10) x) (h2 : R.Le x (R.ofQ sb344_10)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (344 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (344 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (344 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (344 : Q)⟩ hs hS a) (zdBox2 sa344_10 sb344_10 t344_10 zd344_10) :=
  zseg_box zd344_10 (by have h := zc344_10; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs344_10 h1 h2 hs hS a
theorem ea344_10 : R.Le (R.exp (R.ofQ ⟨85, 64, by decide⟩)) (R.ofQ ⟨2014263, 524288, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb344_10 : R.Le (R.ofQ ⟨5737143, 262144, by decide⟩) (R.exp (R.ofQ ⟨199, 64, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk344_10 : pcChk sa344_10 sb344_10 ⟨37, 128, by decide⟩ ⟨75, 256, by decide⟩ ⟨426031, 131072, by decide⟩ ⟨2014263, 524288, by decide⟩ ⟨5737143, 262144, by decide⟩ (zdBox2 sa344_10 sb344_10 t344_10 zd344_10) = true := by decide +kernel

theorem qb344_11 {x : R} (h1 : R.Le (R.ofQ sa344_11) x) (h2 : R.Le x (R.ofQ sb344_11)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (344 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (344 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (344 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (344 : Q)⟩ hs hS a) (zdBox2 sa344_11 sb344_11 t344_11 zd344_11) :=
  zseg_box zd344_11 (by have h := zc344_11; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs344_11 h1 h2 hs hS a
theorem ea344_11 : R.Le (R.exp (R.ofQ ⟨43, 32, by decide⟩)) (R.ofQ ⟨4105509, 1048576, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb344_11 : R.Le (R.ofQ ⟨11022785, 524288, by decide⟩) (R.exp (R.ofQ ⟨49, 16, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk344_11 : pcChk sa344_11 sb344_11 ⟨75, 256, by decide⟩ ⟨19, 64, by decide⟩ ⟨207101, 65536, by decide⟩ ⟨4105509, 1048576, by decide⟩ ⟨11022785, 524288, by decide⟩ (zdBox2 sa344_11 sb344_11 t344_11 zd344_11) = true := by decide +kernel

theorem qb344_12 {x : R} (h1 : R.Le (R.ofQ sa344_12) x) (h2 : R.Le x (R.ofQ sb344_12)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (344 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (344 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (344 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (344 : Q)⟩ hs hS a) (zdBox2 sa344_12 sb344_12 t344_12 zd344_12) :=
  zseg_box zd344_12 (by have h := zc344_12; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs344_12 h1 h2 hs hS a
theorem ea344_12 : R.Le (R.exp (R.ofQ ⟨87, 64, by decide⟩)) (R.ofQ ⟨4177547, 1048576, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb344_12 : R.Le (R.ofQ ⟨10595697, 524288, by decide⟩) (R.exp (R.ofQ ⟨97, 32, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk344_12 : pcChk sa344_12 sb344_12 ⟨19, 64, by decide⟩ ⟨77, 256, by decide⟩ ⟨3221981, 1048576, by decide⟩ ⟨4177547, 1048576, by decide⟩ ⟨10595697, 524288, by decide⟩ (zdBox2 sa344_12 sb344_12 t344_12 zd344_12) = true := by decide +kernel

theorem qb344_13 {x : R} (h1 : R.Le (R.ofQ sa344_13) x) (h2 : R.Le x (R.ofQ sb344_13)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (344 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (344 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (344 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (344 : Q)⟩ hs hS a) (zdBox2 sa344_13 sb344_13 t344_13 zd344_13) :=
  zseg_box zd344_13 (by have h := zc344_13; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs344_13 h1 h2 hs hS a
theorem ea344_13 : R.Le (R.exp (R.ofQ ⟨11, 8, by decide⟩)) (R.ofQ ⟨4244773, 1048576, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb344_13 : R.Le (R.ofQ ⟨20383063, 1048576, by decide⟩) (R.exp (R.ofQ ⟨191, 64, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk344_13 : pcChk sa344_13 sb344_13 ⟨77, 256, by decide⟩ ⟨39, 128, by decide⟩ ⟨783309, 262144, by decide⟩ ⟨4244773, 1048576, by decide⟩ ⟨20383063, 1048576, by decide⟩ (zdBox2 sa344_13 sb344_13 t344_13 zd344_13) = true := by decide +kernel

theorem qb344_14 {x : R} (h1 : R.Le (R.ofQ sa344_14) x) (h2 : R.Le x (R.ofQ sb344_14)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (344 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (344 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (344 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (344 : Q)⟩ hs hS a) (zdBox2 sa344_14 sb344_14 t344_14 zd344_14) :=
  zseg_box zd344_14 (by have h := zc344_14; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs344_14 h1 h2 hs hS a
theorem ea344_14 : R.Le (R.exp (R.ofQ ⟨89, 64, by decide⟩)) (R.ofQ ⟨4307323, 1048576, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb344_14 : R.Le (R.ofQ ⟨9808895, 524288, by decide⟩) (R.exp (R.ofQ ⟨189, 64, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk344_14 : pcChk sa344_14 sb344_14 ⟨39, 128, by decide⟩ ⟨79, 256, by decide⟩ ⟨1523639, 524288, by decide⟩ ⟨4307323, 1048576, by decide⟩ ⟨9808895, 524288, by decide⟩ (zdBox2 sa344_14 sb344_14 t344_14 zd344_14) = true := by decide +kernel

theorem qb344_15 {x : R} (h1 : R.Le (R.ofQ sa344_15) x) (h2 : R.Le x (R.ofQ sb344_15)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (344 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (344 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (344 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (344 : Q)⟩ hs hS a) (zdBox2 sa344_15 sb344_15 t344_15 zd344_15) :=
  zseg_box zd344_15 (by have h := zc344_15; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs344_15 h1 h2 hs hS a
theorem ea344_15 : R.Le (R.exp (R.ofQ ⟨45, 32, by decide⟩)) (R.ofQ ⟨4365343, 1048576, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb344_15 : R.Le (R.ofQ ⟨18892971, 1048576, by decide⟩) (R.exp (R.ofQ ⟨187, 64, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk344_15 : pcChk sa344_15 sb344_15 ⟨79, 256, by decide⟩ ⟨5, 16, by decide⟩ ⟨370501, 131072, by decide⟩ ⟨4365343, 1048576, by decide⟩ ⟨18892971, 1048576, by decide⟩ (zdBox2 sa344_15 sb344_15 t344_15 zd344_15) = true := by decide +kernel

theorem qb344_16 {x : R} (h1 : R.Le (R.ofQ sa344_16) x) (h2 : R.Le x (R.ofQ sb344_16)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (344 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (344 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (344 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (344 : Q)⟩ hs hS a) (zdBox2 sa344_16 sb344_16 t344_16 zd344_16) :=
  zseg_box zd344_16 (by have h := zc344_16; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs344_16 h1 h2 hs hS a
theorem ea344_16 : R.Le (R.exp (R.ofQ ⟨91, 64, by decide⟩)) (R.ofQ ⟨4418979, 1048576, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb344_16 : R.Le (R.ofQ ⟨18206173, 1048576, by decide⟩) (R.exp (R.ofQ ⟨23, 8, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk344_16 : pcChk sa344_16 sb344_16 ⟨5, 16, by decide⟩ ⟨81, 256, by decide⟩ ⟨2883331, 1048576, by decide⟩ ⟨4418979, 1048576, by decide⟩ ⟨18206173, 1048576, by decide⟩ (zdBox2 sa344_16 sb344_16 t344_16 zd344_16) = true := by decide +kernel

theorem qb344_17 {x : R} (h1 : R.Le (R.ofQ sa344_17) x) (h2 : R.Le x (R.ofQ sb344_17)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (344 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (344 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (344 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (344 : Q)⟩ hs hS a) (zdBox2 sa344_17 sb344_17 t344_17 zd344_17) :=
  zseg_box zd344_17 (by have h := zc344_17; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs344_17 h1 h2 hs hS a
theorem ea344_17 : R.Le (R.exp (R.ofQ ⟨91, 64, by decide⟩)) (R.ofQ ⟨2234191, 524288, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb344_17 : R.Le (R.ofQ ⟨8777563, 524288, by decide⟩) (R.exp (R.ofQ ⟨91, 32, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk344_17 : pcChk sa344_17 sb344_17 ⟨81, 256, by decide⟩ ⟨41, 128, by decide⟩ ⟨701289, 262144, by decide⟩ ⟨2234191, 524288, by decide⟩ ⟨8777563, 524288, by decide⟩ (zdBox2 sa344_17 sb344_17 t344_17 zd344_17) = true := by decide +kernel

theorem qb344_18 {x : R} (h1 : R.Le (R.ofQ sa344_18) x) (h2 : R.Le x (R.ofQ sb344_18)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (344 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (344 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (344 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (344 : Q)⟩ hs hS a) (zdBox2 sa344_18 sb344_18 t344_18 zd344_18) :=
  zseg_box zd344_18 (by have h := zc344_18; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs344_18 h1 h2 hs hS a
theorem ea344_18 : R.Le (R.exp (R.ofQ ⟨31, 32, by decide⟩)) (R.ofQ ⟨1420213, 524288, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb344_18 : R.Le (R.ofQ ⟨22212557, 1048576, by decide⟩) (R.exp (R.ofQ ⟨197, 64, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk344_18 : pcChk sa344_18 sb344_18 ⟨41, 128, by decide⟩ ⟨21, 64, by decide⟩ ⟨789733, 262144, by decide⟩ ⟨1420213, 524288, by decide⟩ ⟨22212557, 1048576, by decide⟩ (zdBox2 sa344_18 sb344_18 t344_18 zd344_18) = true := by decide +kernel

theorem qb344_19 {x : R} (h1 : R.Le (R.ofQ sa344_19) x) (h2 : R.Le x (R.ofQ sb344_19)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (344 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (344 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (344 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (344 : Q)⟩ hs hS a) (zdBox2 sa344_19 sb344_19 t344_19 zd344_19) :=
  zseg_box zd344_19 (by have h := zc344_19; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs344_19 h1 h2 hs hS a
theorem ea344_19 : R.Le (R.exp (R.ofQ ⟨33, 32, by decide⟩)) (R.ofQ ⟨3027767, 1048576, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb344_19 : R.Le (R.ofQ ⟨5108923, 262144, by decide⟩) (R.exp (R.ofQ (3 : Q))) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk344_19 : pcChk sa344_19 sb344_19 ⟨21, 64, by decide⟩ ⟨43, 128, by decide⟩ ⟨2977733, 1048576, by decide⟩ ⟨3027767, 1048576, by decide⟩ ⟨5108923, 262144, by decide⟩ (zdBox2 sa344_19 sb344_19 t344_19 zd344_19) = true := by decide +kernel

theorem qb344_20 {x : R} (h1 : R.Le (R.ofQ sa344_20) x) (h2 : R.Le x (R.ofQ sb344_20)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (344 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (344 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (344 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (344 : Q)⟩ hs hS a) (zdBox2 sa344_20 sb344_20 t344_20 zd344_20) :=
  zseg_box zd344_20 (by have h := zc344_20; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs344_20 h1 h2 hs hS a
theorem ea344_20 : R.Le (R.exp (R.ofQ ⟨35, 32, by decide⟩)) (R.ofQ ⟨3197183, 1048576, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb344_20 : R.Le (R.ofQ ⟨294579, 16384, by decide⟩) (R.exp (R.ofQ ⟨93, 32, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk344_20 : pcChk sa344_20 sb344_20 ⟨43, 128, by decide⟩ ⟨11, 32, by decide⟩ ⟨1404221, 524288, by decide⟩ ⟨3197183, 1048576, by decide⟩ ⟨294579, 16384, by decide⟩ (zdBox2 sa344_20 sb344_20 t344_20 zd344_20) = true := by decide +kernel

theorem qb344_21 {x : R} (h1 : R.Le (R.ofQ sa344_21) x) (h2 : R.Le x (R.ofQ sb344_21)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (344 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (344 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (344 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (344 : Q)⟩ hs hS a) (zdBox2 sa344_21 sb344_21 t344_21 zd344_21) :=
  zseg_box zd344_21 (by have h := zc344_21; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs344_21 h1 h2 hs hS a
theorem ea344_21 : R.Le (R.exp (R.ofQ ⟨73, 64, by decide⟩)) (R.ofQ ⟨3349047, 1048576, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb344_21 : R.Le (R.ofQ ⟨8720371, 524288, by decide⟩) (R.exp (R.ofQ ⟨181, 64, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk344_21 : pcChk sa344_21 sb344_21 ⟨11, 32, by decide⟩ ⟨45, 128, by decide⟩ ⟨1325089, 524288, by decide⟩ ⟨3349047, 1048576, by decide⟩ ⟨8720371, 524288, by decide⟩ (zdBox2 sa344_21 sb344_21 t344_21 zd344_21) = true := by decide +kernel

theorem qb344_22 {x : R} (h1 : R.Le (R.ofQ sa344_22) x) (h2 : R.Le x (R.ofQ sb344_22)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (344 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (344 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (344 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (344 : Q)⟩ hs hS a) (zdBox2 sa344_22 sb344_22 t344_22 zd344_22) :=
  zseg_box zd344_22 (by have h := zc344_22; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs344_22 h1 h2 hs hS a
theorem ea344_22 : R.Le (R.exp (R.ofQ ⟨75, 64, by decide⟩)) (R.ofQ ⟨3483963, 1048576, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb344_22 : R.Le (R.ofQ ⟨8089015, 524288, by decide⟩) (R.exp (R.ofQ ⟨177, 64, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk344_22 : pcChk sa344_22 sb344_22 ⟨45, 128, by decide⟩ ⟨23, 64, by decide⟩ ⟨2502135, 1048576, by decide⟩ ⟨3483963, 1048576, by decide⟩ ⟨8089015, 524288, by decide⟩ (zdBox2 sa344_22 sb344_22 t344_22 zd344_22) = true := by decide +kernel

theorem qb344_23 {x : R} (h1 : R.Le (R.ofQ sa344_23) x) (h2 : R.Le x (R.ofQ sb344_23)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (344 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (344 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (344 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (344 : Q)⟩ hs hS a) (zdBox2 sa344_23 sb344_23 t344_23 zd344_23) :=
  zseg_box zd344_23 (by have h := zc344_23; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs344_23 h1 h2 hs hS a
theorem ea344_23 : R.Le (R.exp (R.ofQ ⟨77, 64, by decide⟩)) (R.ofQ ⟨900675, 262144, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb344_23 : R.Le (R.ofQ ⟨7523453, 524288, by decide⟩) (R.exp (R.ofQ ⟨43, 16, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk344_23 : pcChk sa344_23 sb344_23 ⟨23, 64, by decide⟩ ⟨47, 128, by decide⟩ ⟨147723, 65536, by decide⟩ ⟨900675, 262144, by decide⟩ ⟨7523453, 524288, by decide⟩ (zdBox2 sa344_23 sb344_23 t344_23 zd344_23) = true := by decide +kernel

theorem qb344_24 {x : R} (h1 : R.Le (R.ofQ sa344_24) x) (h2 : R.Le x (R.ofQ sb344_24)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (344 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (344 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (344 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (344 : Q)⟩ hs hS a) (zdBox2 sa344_24 sb344_24 t344_24 zd344_24) :=
  zseg_box zd344_24 (by have h := zc344_24; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs344_24 h1 h2 hs hS a
theorem ea344_24 : R.Le (R.exp (R.ofQ ⟨79, 64, by decide⟩)) (R.ofQ ⟨1853065, 524288, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb344_24 : R.Le (R.ofQ ⟨7015857, 524288, by decide⟩) (R.exp (R.ofQ ⟨21, 8, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk344_24 : pcChk sa344_24 sb344_24 ⟨47, 128, by decide⟩ ⟨3, 8, by decide⟩ ⟨1116897, 524288, by decide⟩ ⟨1853065, 524288, by decide⟩ ⟨7015857, 524288, by decide⟩ (zdBox2 sa344_24 sb344_24 t344_24 zd344_24) = true := by decide +kernel

theorem qb344_25 {x : R} (h1 : R.Le (R.ofQ sa344_25) x) (h2 : R.Le x (R.ofQ sb344_25)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (344 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (344 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (344 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (344 : Q)⟩ hs hS a) (zdBox2 sa344_25 sb344_25 t344_25 zd344_25) :=
  zseg_box zd344_25 (by have h := zc344_25; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs344_25 h1 h2 hs hS a
theorem ea344_25 : R.Le (R.exp (R.ofQ ⟨81, 64, by decide⟩)) (R.ofQ ⟨1897597, 524288, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb344_25 : R.Le (R.ofQ ⟨13118801, 1048576, by decide⟩) (R.exp (R.ofQ ⟨163, 64, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk344_25 : pcChk sa344_25 sb344_25 ⟨3, 8, by decide⟩ ⟨49, 128, by decide⟩ ⟨2112181, 1048576, by decide⟩ ⟨1897597, 524288, by decide⟩ ⟨13118801, 1048576, by decide⟩ (zdBox2 sa344_25 sb344_25 t344_25 zd344_25) = true := by decide +kernel

theorem qb344_26 {x : R} (h1 : R.Le (R.ofQ sa344_26) x) (h2 : R.Le x (R.ofQ sb344_26)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (344 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (344 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (344 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (344 : Q)⟩ hs hS a) (zdBox2 sa344_26 sb344_26 t344_26 zd344_26) :=
  zseg_box zd344_26 (by have h := zc344_26; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs344_26 h1 h2 hs hS a
theorem ea344_26 : R.Le (R.exp (R.ofQ ⟨41, 32, by decide⟩)) (R.ofQ ⟨1935431, 524288, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb344_26 : R.Le (R.ofQ ⟨768517, 65536, by decide⟩) (R.exp (R.ofQ ⟨159, 64, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk344_26 : pcChk sa344_26 sb344_26 ⟨49, 128, by decide⟩ ⟨25, 64, by decide⟩ ⟨999075, 524288, by decide⟩ ⟨1935431, 524288, by decide⟩ ⟨768517, 65536, by decide⟩ (zdBox2 sa344_26 sb344_26 t344_26 zd344_26) = true := by decide +kernel

theorem qb344_27 {x : R} (h1 : R.Le (R.ofQ sa344_27) x) (h2 : R.Le x (R.ofQ sb344_27)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (344 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (344 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (344 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (344 : Q)⟩ hs hS a) (zdBox2 sa344_27 sb344_27 t344_27 zd344_27) :=
  zseg_box zd344_27 (by have h := zc344_27; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs344_27 h1 h2 hs hS a
theorem ea344_27 : R.Le (R.exp (R.ofQ ⟨83, 64, by decide⟩)) (R.ofQ ⟨1967055, 524288, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb344_27 : R.Le (R.ofQ ⟨2888433, 262144, by decide⟩) (R.exp (R.ofQ ⟨155, 64, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk344_27 : pcChk sa344_27 sb344_27 ⟨25, 64, by decide⟩ ⟨51, 128, by decide⟩ ⟨945583, 524288, by decide⟩ ⟨1967055, 524288, by decide⟩ ⟨2888433, 262144, by decide⟩ (zdBox2 sa344_27 sb344_27 t344_27 zd344_27) = true := by decide +kernel

theorem qb344_28 {x : R} (h1 : R.Le (R.ofQ sa344_28) x) (h2 : R.Le x (R.ofQ sb344_28)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (344 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (344 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (344 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (344 : Q)⟩ hs hS a) (zdBox2 sa344_28 sb344_28 t344_28 zd344_28) :=
  zseg_box zd344_28 (by have h := zc344_28; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs344_28 h1 h2 hs hS a
theorem ea344_28 : R.Le (R.exp (R.ofQ ⟨21, 16, by decide⟩)) (R.ofQ ⟨249119, 65536, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb344_28 : R.Le (R.ofQ ⟨10882079, 1048576, by decide⟩) (R.exp (R.ofQ ⟨151, 64, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk344_28 : pcChk sa344_28 sb344_28 ⟨51, 128, by decide⟩ ⟨13, 32, by decide⟩ ⟨1790733, 1048576, by decide⟩ ⟨249119, 65536, by decide⟩ ⟨10882079, 1048576, by decide⟩ (zdBox2 sa344_28 sb344_28 t344_28 zd344_28) = true := by decide +kernel

theorem qb344_29 {x : R} (h1 : R.Le (R.ofQ sa344_29) x) (h2 : R.Le x (R.ofQ sb344_29)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (344 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (344 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (344 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (344 : Q)⟩ hs hS a) (zdBox2 sa344_29 sb344_29 t344_29 zd344_29) :=
  zseg_box zd344_29 (by have h := zc344_29; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs344_29 h1 h2 hs hS a
theorem ea344_29 : R.Le (R.exp (R.ofQ ⟨61, 64, by decide⟩)) (R.ofQ ⟨2784527, 1048576, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb344_29 : R.Le (R.ofQ ⟨13231129, 1048576, by decide⟩) (R.exp (R.ofQ ⟨41, 16, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk344_29 : pcChk sa344_29 sb344_29 ⟨13, 32, by decide⟩ ⟨27, 64, by decide⟩ ⟨2012345, 1048576, by decide⟩ ⟨2784527, 1048576, by decide⟩ ⟨13231129, 1048576, by decide⟩ (zdBox2 sa344_29 sb344_29 t344_29 zd344_29) = true := by decide +kernel

theorem qb344_30 {x : R} (h1 : R.Le (R.ofQ sa344_30) x) (h2 : R.Le x (R.ofQ sb344_30)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (344 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (344 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (344 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (344 : Q)⟩ hs hS a) (zdBox2 sa344_30 sb344_30 t344_30 zd344_30) :=
  zseg_box zd344_30 (by have h := zc344_30; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs344_30 h1 h2 hs hS a
theorem ea344_30 : R.Le (R.exp (R.ofQ ⟨33, 32, by decide⟩)) (R.ofQ ⟨2999853, 1048576, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb344_30 : R.Le (R.ofQ ⟨11549069, 1048576, by decide⟩) (R.exp (R.ofQ ⟨155, 64, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk344_30 : pcChk sa344_30 sb344_30 ⟨27, 64, by decide⟩ ⟨7, 16, by decide⟩ ⟨223857, 131072, by decide⟩ ⟨2999853, 1048576, by decide⟩ ⟨11549069, 1048576, by decide⟩ (zdBox2 sa344_30 sb344_30 t344_30 zd344_30) = true := by decide +kernel

theorem qb344_31 {x : R} (h1 : R.Le (R.ofQ sa344_31) x) (h2 : R.Le x (R.ofQ sb344_31)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (344 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (344 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (344 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (344 : Q)⟩ hs hS a) (zdBox2 sa344_31 sb344_31 t344_31 zd344_31) :=
  zseg_box zd344_31 (by have h := zc344_31; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs344_31 h1 h2 hs hS a
theorem ea344_31 : R.Le (R.exp (R.ofQ ⟨69, 64, by decide⟩)) (R.ofQ ⟨791567, 262144, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb344_31 : R.Le (R.ofQ ⟨636771, 65536, by decide⟩) (R.exp (R.ofQ ⟨147, 64, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk344_31 : pcChk sa344_31 sb344_31 ⟨7, 16, by decide⟩ ⟨29, 64, by decide⟩ ⟨1597231, 1048576, by decide⟩ ⟨791567, 262144, by decide⟩ ⟨636771, 65536, by decide⟩ (zdBox2 sa344_31 sb344_31 t344_31 zd344_31) = true := by decide +kernel

theorem qb344_32 {x : R} (h1 : R.Le (R.ofQ sa344_32) x) (h2 : R.Le x (R.ofQ sb344_32)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (344 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (344 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (344 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (344 : Q)⟩ hs hS a) (zdBox2 sa344_32 sb344_32 t344_32 zd344_32) :=
  zseg_box zd344_32 (by have h := zc344_32; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs344_32 h1 h2 hs hS a
theorem ea344_32 : R.Le (R.exp (R.ofQ ⟨9, 8, by decide⟩)) (R.ofQ ⟨822407, 262144, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb344_32 : R.Le (R.ofQ ⟨4539115, 524288, by decide⟩) (R.exp (R.ofQ ⟨35, 16, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk344_32 : pcChk sa344_32 sb344_32 ⟨29, 64, by decide⟩ ⟨15, 32, by decide⟩ ⟨1427537, 1048576, by decide⟩ ⟨822407, 262144, by decide⟩ ⟨4539115, 524288, by decide⟩ (zdBox2 sa344_32 sb344_32 t344_32 zd344_32) = true := by decide +kernel

theorem qb344_33 {x : R} (h1 : R.Le (R.ofQ sa344_33) x) (h2 : R.Le x (R.ofQ sb344_33)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (344 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (344 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (344 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (344 : Q)⟩ hs hS a) (zdBox2 sa344_33 sb344_33 t344_33 zd344_33) :=
  zseg_box zd344_33 (by have h := zc344_33; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs344_33 h1 h2 hs hS a
theorem ea344_33 : R.Le (R.exp (R.ofQ ⟨73, 64, by decide⟩)) (R.ofQ ⟨3375947, 1048576, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb344_33 : R.Le (R.ofQ ⟨4082449, 524288, by decide⟩) (R.exp (R.ofQ ⟨133, 64, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk344_33 : pcChk sa344_33 sb344_33 ⟨15, 32, by decide⟩ ⟨31, 64, by decide⟩ ⟨639223, 524288, by decide⟩ ⟨3375947, 1048576, by decide⟩ ⟨4082449, 524288, by decide⟩ (zdBox2 sa344_33 sb344_33 t344_33 zd344_33) = true := by decide +kernel

theorem qb344_34 {x : R} (h1 : R.Le (R.ofQ sa344_34) x) (h2 : R.Le x (R.ofQ sb344_34)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (344 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (344 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (344 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (344 : Q)⟩ hs hS a) (zdBox2 sa344_34 sb344_34 t344_34 zd344_34) :=
  zseg_box zd344_34 (by have h := zc344_34; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs344_34 h1 h2 hs hS a
theorem ea344_34 : R.Le (R.exp (R.ofQ ⟨37, 32, by decide⟩)) (R.ofQ ⟨3430967, 1048576, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb344_34 : R.Le (R.ofQ ⟨7407073, 1048576, by decide⟩) (R.exp (R.ofQ ⟨127, 64, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk344_34 : pcChk sa344_34 sb344_34 ⟨31, 64, by decide⟩ ⟨1, 2, by decide⟩ ⟨1147131, 1048576, by decide⟩ ⟨3430967, 1048576, by decide⟩ ⟨7407073, 1048576, by decide⟩ (zdBox2 sa344_34 sb344_34 t344_34 zd344_34) = true := by decide +kernel

theorem qb344_35 {x : R} (h1 : R.Le (R.ofQ sa344_35) x) (h2 : R.Le x (R.ofQ sb344_35)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (344 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (344 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (344 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (344 : Q)⟩ hs hS a) (zdBox2 sa344_35 sb344_35 t344_35 zd344_35) :=
  zseg_box zd344_35 (by have h := zc344_35; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs344_35 h1 h2 hs hS a
theorem ea344_35 : R.Le (R.exp (R.ofQ ⟨7, 8, by decide⟩)) (R.ofQ ⟨2581987, 1048576, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb344_35 : R.Le (R.ofQ ⟨4169991, 524288, by decide⟩) (R.exp (R.ofQ ⟨67, 32, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk344_35 : pcChk sa344_35 sb344_35 ⟨1, 2, by decide⟩ ⟨17, 32, by decide⟩ ⟨623853, 524288, by decide⟩ ⟨2581987, 1048576, by decide⟩ ⟨4169991, 524288, by decide⟩ (zdBox2 sa344_35 sb344_35 t344_35 zd344_35) = true := by decide +kernel

theorem qb344_36 {x : R} (h1 : R.Le (R.ofQ sa344_36) x) (h2 : R.Le x (R.ofQ sb344_36)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (344 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (344 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (344 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (344 : Q)⟩ hs hS a) (zdBox2 sa344_36 sb344_36 t344_36 zd344_36) :=
  zseg_box zd344_36 (by have h := zc344_36; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs344_36 h1 h2 hs hS a
theorem ea344_36 : R.Le (R.exp (R.ofQ ⟨61, 64, by decide⟩)) (R.ofQ ⟨173769, 65536, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb344_36 : R.Le (R.ofQ ⟨3402917, 524288, by decide⟩) (R.exp (R.ofQ ⟨121, 64, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk344_36 : pcChk sa344_36 sb344_36 ⟨17, 32, by decide⟩ ⟨9, 16, by decide⟩ ⟨497811, 524288, by decide⟩ ⟨173769, 65536, by decide⟩ ⟨3402917, 524288, by decide⟩ (zdBox2 sa344_36 sb344_36 t344_36 zd344_36) = true := by decide +kernel

theorem qb344_37 {x : R} (h1 : R.Le (R.ofQ sa344_37) x) (h2 : R.Le x (R.ofQ sb344_37)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (344 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (344 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (344 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (344 : Q)⟩ hs hS a) (zdBox2 sa344_37 sb344_37 t344_37 zd344_37) :=
  zseg_box zd344_37 (by have h := zc344_37; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs344_37 h1 h2 hs hS a
theorem ea344_37 : R.Le (R.exp (R.ofQ ⟨63, 64, by decide⟩)) (R.ofQ ⟨1438039, 524288, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb344_37 : R.Le (R.ofQ ⟨5737707, 1048576, by decide⟩) (R.exp (R.ofQ ⟨55, 32, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk344_37 : pcChk sa344_37 sb344_37 ⟨9, 16, by decide⟩ ⟨19, 32, by decide⟩ ⟨801075, 1048576, by decide⟩ ⟨1438039, 524288, by decide⟩ ⟨5737707, 1048576, by decide⟩ (zdBox2 sa344_37 sb344_37 t344_37 zd344_37) = true := by decide +kernel

theorem qb344_38 {x : R} (h1 : R.Le (R.ofQ sa344_38) x) (h2 : R.Le x (R.ofQ sb344_38)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (344 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (344 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (344 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (344 : Q)⟩ hs hS a) (zdBox2 sa344_38 sb344_38 t344_38 zd344_38) :=
  zseg_box zd344_38 (by have h := zc344_38; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs344_38 h1 h2 hs hS a
theorem ea344_38 : R.Le (R.exp (R.ofQ (1 : Q))) (R.ofQ ⟨1449925, 524288, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb344_38 : R.Le (R.ofQ ⟨4968171, 1048576, by decide⟩) (R.exp (R.ofQ ⟨101, 64, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk344_38 : pcChk sa344_38 sb344_38 ⟨19, 32, by decide⟩ ⟨5, 8, by decide⟩ ⟨649395, 1048576, by decide⟩ ⟨1449925, 524288, by decide⟩ ⟨4968171, 1048576, by decide⟩ (zdBox2 sa344_38 sb344_38 t344_38 zd344_38) = true := by decide +kernel

theorem qb344_39 {x : R} (h1 : R.Le (R.ofQ sa344_39) x) (h2 : R.Le x (R.ofQ sb344_39)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (344 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (344 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (344 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (344 : Q)⟩ hs hS a) (zdBox2 sa344_39 sb344_39 t344_39 zd344_39) :=
  zseg_box zd344_39 (by have h := zc344_39; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs344_39 h1 h2 hs hS a
theorem ea344_39 : R.Le (R.exp (R.ofQ ⟨63, 64, by decide⟩)) (R.ofQ ⟨2875405, 1048576, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb344_39 : R.Le (R.ofQ ⟨274709, 65536, by decide⟩) (R.exp (R.ofQ ⟨93, 64, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk344_39 : pcChk sa344_39 sb344_39 ⟨5, 8, by decide⟩ ⟨21, 32, by decide⟩ ⟨132491, 262144, by decide⟩ ⟨2875405, 1048576, by decide⟩ ⟨274709, 65536, by decide⟩ (zdBox2 sa344_39 sb344_39 t344_39 zd344_39) = true := by decide +kernel

theorem qb344_40 {x : R} (h1 : R.Le (R.ofQ sa344_40) x) (h2 : R.Le x (R.ofQ sb344_40)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (344 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (344 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (344 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (344 : Q)⟩ hs hS a) (zdBox2 sa344_40 sb344_40 t344_40 zd344_40) :=
  zseg_box zd344_40 (by have h := zc344_40; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs344_40 h1 h2 hs hS a
theorem ea344_40 : R.Le (R.exp (R.ofQ ⟨31, 32, by decide⟩)) (R.ofQ ⟨2820177, 1048576, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb344_40 : R.Le (R.ofQ ⟨1977871, 524288, by decide⟩) (R.exp (R.ofQ ⟨43, 32, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk344_40 : pcChk sa344_40 sb344_40 ⟨21, 32, by decide⟩ ⟨11, 16, by decide⟩ ⟨435035, 1048576, by decide⟩ ⟨2820177, 1048576, by decide⟩ ⟨1977871, 524288, by decide⟩ (zdBox2 sa344_40 sb344_40 t344_40 zd344_40) = true := by decide +kernel

theorem qb344_41 {x : R} (h1 : R.Le (R.ofQ sa344_41) x) (h2 : R.Le x (R.ofQ sb344_41)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (344 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (344 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (344 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (344 : Q)⟩ hs hS a) (zdBox2 sa344_41 sb344_41 t344_41 zd344_41) :=
  zseg_box zd344_41 (by have h := zc344_41; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs344_41 h1 h2 hs hS a
theorem ea344_41 : R.Le (R.exp (R.ofQ ⟨15, 16, by decide⟩)) (R.ofQ ⟨2746469, 1048576, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb344_41 : R.Le (R.ofQ ⟨3608875, 1048576, by decide⟩) (R.exp (R.ofQ ⟨81, 64, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk344_41 : pcChk sa344_41 sb344_41 ⟨11, 16, by decide⟩ ⟨23, 32, by decide⟩ ⟨358907, 1048576, by decide⟩ ⟨2746469, 1048576, by decide⟩ ⟨3608875, 1048576, by decide⟩ (zdBox2 sa344_41 sb344_41 t344_41 zd344_41) = true := by decide +kernel

theorem qb344_42 {x : R} (h1 : R.Le (R.ofQ sa344_42) x) (h2 : R.Le x (R.ofQ sb344_42)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (344 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (344 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (344 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (344 : Q)⟩ hs hS a) (zdBox2 sa344_42 sb344_42 t344_42 zd344_42) :=
  zseg_box zd344_42 (by have h := zc344_42; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs344_42 h1 h2 hs hS a
theorem ea344_42 : R.Le (R.exp (R.ofQ ⟨29, 32, by decide⟩)) (R.ofQ ⟨166421, 65536, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb344_42 : R.Le (R.ofQ ⟨3328325, 1048576, by decide⟩) (R.exp (R.ofQ ⟨75, 64, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk344_42 : pcChk sa344_42 sb344_42 ⟨23, 32, by decide⟩ ⟨3, 4, by decide⟩ ⟨148673, 524288, by decide⟩ ⟨166421, 65536, by decide⟩ ⟨3328325, 1048576, by decide⟩ (zdBox2 sa344_42 sb344_42 t344_42 zd344_42) = true := by decide +kernel

theorem qb344_43 {x : R} (h1 : R.Le (R.ofQ sa344_43) x) (h2 : R.Le x (R.ofQ sb344_43)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (344 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (344 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (344 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (344 : Q)⟩ hs hS a) (zdBox2 sa344_43 sb344_43 t344_43 zd344_43) :=
  zseg_box zd344_43 (by have h := zc344_43; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs344_43 h1 h2 hs hS a
theorem ea344_43 : R.Le (R.exp (R.ofQ ⟨7, 8, by decide⟩)) (R.ofQ ⟨2574653, 1048576, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb344_43 : R.Le (R.ofQ ⟨193529, 65536, by decide⟩) (R.exp (R.ofQ ⟨71, 64, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk344_43 : pcChk sa344_43 sb344_43 ⟨3, 4, by decide⟩ ⟨25, 32, by decide⟩ ⟨247181, 1048576, by decide⟩ ⟨2574653, 1048576, by decide⟩ ⟨193529, 65536, by decide⟩ (zdBox2 sa344_43 sb344_43 t344_43 zd344_43) = true := by decide +kernel

theorem qb344_44 {x : R} (h1 : R.Le (R.ofQ sa344_44) x) (h2 : R.Le x (R.ofQ sb344_44)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (344 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (344 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (344 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (344 : Q)⟩ hs hS a) (zdBox2 sa344_44 sb344_44 t344_44 zd344_44) :=
  zseg_box zd344_44 (by have h := zc344_44; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs344_44 h1 h2 hs hS a
theorem ea344_44 : R.Le (R.exp (R.ofQ ⟨27, 32, by decide⟩)) (R.ofQ ⟨2485943, 1048576, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb344_44 : R.Le (R.ofQ ⟨1450633, 524288, by decide⟩) (R.exp (R.ofQ ⟨67, 64, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk344_44 : pcChk sa344_44 sb344_44 ⟨25, 32, by decide⟩ ⟨13, 16, by decide⟩ ⟨206013, 1048576, by decide⟩ ⟨2485943, 1048576, by decide⟩ ⟨1450633, 524288, by decide⟩ (zdBox2 sa344_44 sb344_44 t344_44 zd344_44) = true := by decide +kernel

theorem qb344_45 {x : R} (h1 : R.Le (R.ofQ sa344_45) x) (h2 : R.Le x (R.ofQ sb344_45)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (344 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (344 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (344 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (344 : Q)⟩ hs hS a) (zdBox2 sa344_45 sb344_45 t344_45 zd344_45) :=
  zseg_box zd344_45 (by have h := zc344_45; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs344_45 h1 h2 hs hS a
theorem ea344_45 : R.Le (R.exp (R.ofQ ⟨51, 64, by decide⟩)) (R.ofQ ⟨599745, 262144, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb344_45 : R.Le (R.ofQ ⟨2734343, 1048576, by decide⟩) (R.exp (R.ofQ ⟨63, 64, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk344_45 : pcChk sa344_45 sb344_45 ⟨13, 16, by decide⟩ ⟨27, 32, by decide⟩ ⟨172009, 1048576, by decide⟩ ⟨599745, 262144, by decide⟩ ⟨2734343, 1048576, by decide⟩ (zdBox2 sa344_45 sb344_45 t344_45 zd344_45) = true := by decide +kernel

theorem qb344_46 {x : R} (h1 : R.Le (R.ofQ sa344_46) x) (h2 : R.Le x (R.ofQ sb344_46)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (344 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (344 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (344 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (344 : Q)⟩ hs hS a) (zdBox2 sa344_46 sb344_46 t344_46 zd344_46) :=
  zseg_box zd344_46 (by have h := zc344_46; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs344_46 h1 h2 hs hS a
theorem ea344_46 : R.Le (R.exp (R.ofQ ⟨49, 64, by decide⟩)) (R.ofQ ⟨2315213, 1048576, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb344_46 : R.Le (R.ofQ ⟨1294859, 524288, by decide⟩) (R.exp (R.ofQ ⟨59, 64, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk344_46 : pcChk sa344_46 sb344_46 ⟨27, 32, by decide⟩ ⟨17, 20, by decide⟩ ⟨8985, 65536, by decide⟩ ⟨2315213, 1048576, by decide⟩ ⟨1294859, 524288, by decide⟩ (zdBox2 sa344_46 sb344_46 t344_46 zd344_46) = true := by decide +kernel

/-- The pieces `(q, α/2, β/2)` over `t ∈ [1/4, 17/20]`. -/
def pl344 : List (Q × Q × Q) := [
  (⟨33, 128, by decide⟩, qhalf * ⟨17, 16, by decide⟩, qhalf * ⟨7, 2, by decide⟩),
  (⟨67, 256, by decide⟩, qhalf * ⟨35, 32, by decide⟩, qhalf * ⟨221, 64, by decide⟩),
  (⟨17, 64, by decide⟩, qhalf * ⟨73, 64, by decide⟩, qhalf * ⟨109, 32, by decide⟩),
  (⟨69, 256, by decide⟩, qhalf * ⟨75, 64, by decide⟩, qhalf * ⟨215, 64, by decide⟩),
  (⟨35, 128, by decide⟩, qhalf * ⟨77, 64, by decide⟩, qhalf * ⟨53, 16, by decide⟩),
  (⟨71, 256, by decide⟩, qhalf * ⟨79, 64, by decide⟩, qhalf * ⟨105, 32, by decide⟩),
  (⟨9, 32, by decide⟩, qhalf * ⟨5, 4, by decide⟩, qhalf * ⟨207, 64, by decide⟩),
  (⟨73, 256, by decide⟩, qhalf * ⟨41, 32, by decide⟩, qhalf * ⟨51, 16, by decide⟩),
  (⟨37, 128, by decide⟩, qhalf * ⟨83, 64, by decide⟩, qhalf * ⟨101, 32, by decide⟩),
  (⟨75, 256, by decide⟩, qhalf * ⟨85, 64, by decide⟩, qhalf * ⟨199, 64, by decide⟩),
  (⟨19, 64, by decide⟩, qhalf * ⟨43, 32, by decide⟩, qhalf * ⟨49, 16, by decide⟩),
  (⟨77, 256, by decide⟩, qhalf * ⟨87, 64, by decide⟩, qhalf * ⟨97, 32, by decide⟩),
  (⟨39, 128, by decide⟩, qhalf * ⟨11, 8, by decide⟩, qhalf * ⟨191, 64, by decide⟩),
  (⟨79, 256, by decide⟩, qhalf * ⟨89, 64, by decide⟩, qhalf * ⟨189, 64, by decide⟩),
  (⟨5, 16, by decide⟩, qhalf * ⟨45, 32, by decide⟩, qhalf * ⟨187, 64, by decide⟩),
  (⟨81, 256, by decide⟩, qhalf * ⟨91, 64, by decide⟩, qhalf * ⟨23, 8, by decide⟩),
  (⟨41, 128, by decide⟩, qhalf * ⟨91, 64, by decide⟩, qhalf * ⟨91, 32, by decide⟩),
  (⟨21, 64, by decide⟩, qhalf * ⟨31, 32, by decide⟩, qhalf * ⟨197, 64, by decide⟩),
  (⟨43, 128, by decide⟩, qhalf * ⟨33, 32, by decide⟩, qhalf * (3 : Q)),
  (⟨11, 32, by decide⟩, qhalf * ⟨35, 32, by decide⟩, qhalf * ⟨93, 32, by decide⟩),
  (⟨45, 128, by decide⟩, qhalf * ⟨73, 64, by decide⟩, qhalf * ⟨181, 64, by decide⟩),
  (⟨23, 64, by decide⟩, qhalf * ⟨75, 64, by decide⟩, qhalf * ⟨177, 64, by decide⟩),
  (⟨47, 128, by decide⟩, qhalf * ⟨77, 64, by decide⟩, qhalf * ⟨43, 16, by decide⟩),
  (⟨3, 8, by decide⟩, qhalf * ⟨79, 64, by decide⟩, qhalf * ⟨21, 8, by decide⟩),
  (⟨49, 128, by decide⟩, qhalf * ⟨81, 64, by decide⟩, qhalf * ⟨163, 64, by decide⟩),
  (⟨25, 64, by decide⟩, qhalf * ⟨41, 32, by decide⟩, qhalf * ⟨159, 64, by decide⟩),
  (⟨51, 128, by decide⟩, qhalf * ⟨83, 64, by decide⟩, qhalf * ⟨155, 64, by decide⟩),
  (⟨13, 32, by decide⟩, qhalf * ⟨21, 16, by decide⟩, qhalf * ⟨151, 64, by decide⟩),
  (⟨27, 64, by decide⟩, qhalf * ⟨61, 64, by decide⟩, qhalf * ⟨41, 16, by decide⟩),
  (⟨7, 16, by decide⟩, qhalf * ⟨33, 32, by decide⟩, qhalf * ⟨155, 64, by decide⟩),
  (⟨29, 64, by decide⟩, qhalf * ⟨69, 64, by decide⟩, qhalf * ⟨147, 64, by decide⟩),
  (⟨15, 32, by decide⟩, qhalf * ⟨9, 8, by decide⟩, qhalf * ⟨35, 16, by decide⟩),
  (⟨31, 64, by decide⟩, qhalf * ⟨73, 64, by decide⟩, qhalf * ⟨133, 64, by decide⟩),
  (⟨1, 2, by decide⟩, qhalf * ⟨37, 32, by decide⟩, qhalf * ⟨127, 64, by decide⟩),
  (⟨17, 32, by decide⟩, qhalf * ⟨7, 8, by decide⟩, qhalf * ⟨67, 32, by decide⟩),
  (⟨9, 16, by decide⟩, qhalf * ⟨61, 64, by decide⟩, qhalf * ⟨121, 64, by decide⟩),
  (⟨19, 32, by decide⟩, qhalf * ⟨63, 64, by decide⟩, qhalf * ⟨55, 32, by decide⟩),
  (⟨5, 8, by decide⟩, qhalf * (1 : Q), qhalf * ⟨101, 64, by decide⟩),
  (⟨21, 32, by decide⟩, qhalf * ⟨63, 64, by decide⟩, qhalf * ⟨93, 64, by decide⟩),
  (⟨11, 16, by decide⟩, qhalf * ⟨31, 32, by decide⟩, qhalf * ⟨43, 32, by decide⟩),
  (⟨23, 32, by decide⟩, qhalf * ⟨15, 16, by decide⟩, qhalf * ⟨81, 64, by decide⟩),
  (⟨3, 4, by decide⟩, qhalf * ⟨29, 32, by decide⟩, qhalf * ⟨75, 64, by decide⟩),
  (⟨25, 32, by decide⟩, qhalf * ⟨7, 8, by decide⟩, qhalf * ⟨71, 64, by decide⟩),
  (⟨13, 16, by decide⟩, qhalf * ⟨27, 32, by decide⟩, qhalf * ⟨67, 64, by decide⟩),
  (⟨27, 32, by decide⟩, qhalf * ⟨51, 64, by decide⟩, qhalf * ⟨63, 64, by decide⟩),
  (qr 17 19, qhalf * ⟨49, 64, by decide⟩, qhalf * ⟨59, 64, by decide⟩)]

abbrev px344 : Q × Q × Q := (⟨65, 256, by decide⟩, qhalf * ⟨37, 32, by decide⟩, qhalf * ⟨223, 64, by decide⟩)

theorem pcok344 : PcOK (fun t => logAbsU (zseg (344 : Q) 344 hh1_344 hhH_344) 1 (R.ofQ (qr 2 0) * t)) 1 (invSucc 3) (px344 :: pl344) :=
  ⟨by decide, by decide, piece_logbox hh1_344 hhH_344 qb344_0 pk344_0 ea344_0 eb344_0,
    ⟨by decide, by decide, piece_logbox hh1_344 hhH_344 qb344_1 pk344_1 ea344_1 eb344_1,
    ⟨by decide, by decide, piece_logbox hh1_344 hhH_344 qb344_2 pk344_2 ea344_2 eb344_2,
    ⟨by decide, by decide, piece_logbox hh1_344 hhH_344 qb344_3 pk344_3 ea344_3 eb344_3,
    ⟨by decide, by decide, piece_logbox hh1_344 hhH_344 qb344_4 pk344_4 ea344_4 eb344_4,
    ⟨by decide, by decide, piece_logbox hh1_344 hhH_344 qb344_5 pk344_5 ea344_5 eb344_5,
    ⟨by decide, by decide, piece_logbox hh1_344 hhH_344 qb344_6 pk344_6 ea344_6 eb344_6,
    ⟨by decide, by decide, piece_logbox hh1_344 hhH_344 qb344_7 pk344_7 ea344_7 eb344_7,
    ⟨by decide, by decide, piece_logbox hh1_344 hhH_344 qb344_8 pk344_8 ea344_8 eb344_8,
    ⟨by decide, by decide, piece_logbox hh1_344 hhH_344 qb344_9 pk344_9 ea344_9 eb344_9,
    ⟨by decide, by decide, piece_logbox hh1_344 hhH_344 qb344_10 pk344_10 ea344_10 eb344_10,
    ⟨by decide, by decide, piece_logbox hh1_344 hhH_344 qb344_11 pk344_11 ea344_11 eb344_11,
    ⟨by decide, by decide, piece_logbox hh1_344 hhH_344 qb344_12 pk344_12 ea344_12 eb344_12,
    ⟨by decide, by decide, piece_logbox hh1_344 hhH_344 qb344_13 pk344_13 ea344_13 eb344_13,
    ⟨by decide, by decide, piece_logbox hh1_344 hhH_344 qb344_14 pk344_14 ea344_14 eb344_14,
    ⟨by decide, by decide, piece_logbox hh1_344 hhH_344 qb344_15 pk344_15 ea344_15 eb344_15,
    ⟨by decide, by decide, piece_logbox hh1_344 hhH_344 qb344_16 pk344_16 ea344_16 eb344_16,
    ⟨by decide, by decide, piece_logbox hh1_344 hhH_344 qb344_17 pk344_17 ea344_17 eb344_17,
    ⟨by decide, by decide, piece_logbox hh1_344 hhH_344 qb344_18 pk344_18 ea344_18 eb344_18,
    ⟨by decide, by decide, piece_logbox hh1_344 hhH_344 qb344_19 pk344_19 ea344_19 eb344_19,
    ⟨by decide, by decide, piece_logbox hh1_344 hhH_344 qb344_20 pk344_20 ea344_20 eb344_20,
    ⟨by decide, by decide, piece_logbox hh1_344 hhH_344 qb344_21 pk344_21 ea344_21 eb344_21,
    ⟨by decide, by decide, piece_logbox hh1_344 hhH_344 qb344_22 pk344_22 ea344_22 eb344_22,
    ⟨by decide, by decide, piece_logbox hh1_344 hhH_344 qb344_23 pk344_23 ea344_23 eb344_23,
    ⟨by decide, by decide, piece_logbox hh1_344 hhH_344 qb344_24 pk344_24 ea344_24 eb344_24,
    ⟨by decide, by decide, piece_logbox hh1_344 hhH_344 qb344_25 pk344_25 ea344_25 eb344_25,
    ⟨by decide, by decide, piece_logbox hh1_344 hhH_344 qb344_26 pk344_26 ea344_26 eb344_26,
    ⟨by decide, by decide, piece_logbox hh1_344 hhH_344 qb344_27 pk344_27 ea344_27 eb344_27,
    ⟨by decide, by decide, piece_logbox hh1_344 hhH_344 qb344_28 pk344_28 ea344_28 eb344_28,
    ⟨by decide, by decide, piece_logbox hh1_344 hhH_344 qb344_29 pk344_29 ea344_29 eb344_29,
    ⟨by decide, by decide, piece_logbox hh1_344 hhH_344 qb344_30 pk344_30 ea344_30 eb344_30,
    ⟨by decide, by decide, piece_logbox hh1_344 hhH_344 qb344_31 pk344_31 ea344_31 eb344_31,
    ⟨by decide, by decide, piece_logbox hh1_344 hhH_344 qb344_32 pk344_32 ea344_32 eb344_32,
    ⟨by decide, by decide, piece_logbox hh1_344 hhH_344 qb344_33 pk344_33 ea344_33 eb344_33,
    ⟨by decide, by decide, piece_logbox hh1_344 hhH_344 qb344_34 pk344_34 ea344_34 eb344_34,
    ⟨by decide, by decide, piece_logbox hh1_344 hhH_344 qb344_35 pk344_35 ea344_35 eb344_35,
    ⟨by decide, by decide, piece_logbox hh1_344 hhH_344 qb344_36 pk344_36 ea344_36 eb344_36,
    ⟨by decide, by decide, piece_logbox hh1_344 hhH_344 qb344_37 pk344_37 ea344_37 eb344_37,
    ⟨by decide, by decide, piece_logbox hh1_344 hhH_344 qb344_38 pk344_38 ea344_38 eb344_38,
    ⟨by decide, by decide, piece_logbox hh1_344 hhH_344 qb344_39 pk344_39 ea344_39 eb344_39,
    ⟨by decide, by decide, piece_logbox hh1_344 hhH_344 qb344_40 pk344_40 ea344_40 eb344_40,
    ⟨by decide, by decide, piece_logbox hh1_344 hhH_344 qb344_41 pk344_41 ea344_41 eb344_41,
    ⟨by decide, by decide, piece_logbox hh1_344 hhH_344 qb344_42 pk344_42 ea344_42 eb344_42,
    ⟨by decide, by decide, piece_logbox hh1_344 hhH_344 qb344_43 pk344_43 ea344_43 eb344_43,
    ⟨by decide, by decide, piece_logbox hh1_344 hhH_344 qb344_44 pk344_44 ea344_44 eb344_44,
    ⟨by decide, by decide, piece_logbox hh1_344 hhH_344 qb344_45 pk344_45 ea344_45 eb344_45,
    ⟨by decide, by decide, piece_logbox hh1_344 hhH_344 qb344_46 pk344_46 ea344_46 eb344_46,
    trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

/-- **`|∫_{1/4}^{17/20} log |ζ(2t + 344i)| dt| ≤ 3/5`**, in the form of the side hypotheses of `turing_certify_wide`. -/
theorem side344 : ∀ {h : R → R} {M : Nat} {ωh : Nat → Nat} (hh : R.UCOn h M ωh) (h1 : Q.Le (Q.abs (invSucc 3)) (mq M))
      (h2 : Q.Le (Q.abs (qr 17 19)) (mq M)),
      (∀ q, Q.Le (invSucc 3) q → Q.Le q (qr 17 19) →
        R.Eqv (h (R.ofQ q)) (logAbsU (zseg (344 : Q) 344 hh1_344 hhH_344) 1 (R.ofQ (qr 2 0) * R.ofQ q))) →
      R.Le (R.abs (R.integral hh h1 h2)) (R.ofQ ⟨3, 5, by decide⟩) :=
  side_num_bd hh1_344 hhH_344 (zseg_low_of hh1_344 hhH_344 zseg344) pl344 px344 pcok344 rfl (by decide +kernel) (by decide +kernel)

end Cx

end TDLean.Constructive
