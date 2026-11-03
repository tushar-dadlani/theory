/-
  TDLean.Constructive.CxFar100 -- **the far part of the side at height `100` by certified quadrature** (W694):
  `|∫_{17/20}^{48} log |ζ(2t + 100i)| dt| ≤ 27/100 + 4/30 + 1/200` (`far100`), the hypothesis `hFB`/`hFT` of
  `turing_certify_wideF` for the edge `x₂ = 48`. On `t ∈ [17/20, 4]` (`σ ∈ [1.7, 8]`) the `17` certified boxes of
  `CxZetaSeg100` (`σ ≤ 2`), `CxZetaSeg100x` and `CxZetaSeg100f` give the integral in `[0.0743, 0.2544]`
  (`piece_logbox_far`); beyond, the theoretical pieces of `side_far_num`. The bound of W686 was `179/10 + 1/200`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxSideFarNum
import TDLean.Constructive.CxSide100
import TDLean.Constructive.CxZetaSeg100x
import TDLean.Constructive.CxZetaSeg100fP0
import TDLean.Constructive.CxZetaSeg100fP1
import TDLean.Constructive.CxZetaSeg100fP2
import TDLean.Constructive.CxZetaSeg100fP3
import TDLean.Constructive.CxZetaSeg100fP4
import TDLean.Constructive.CxZetaSeg100fP5
import TDLean.Constructive.CxZetaSeg100fP6
import TDLean.Constructive.CxZetaSeg100fP7
import TDLean.Constructive.CxZetaSeg100fP8
import TDLean.Constructive.CxZetaSeg100fP9

namespace TDLean.Constructive

open Q

namespace Cx

set_option Elab.async false
set_option linter.style.longLine false
set_option maxRecDepth 20000

theorem qbf100_33 {x : R} (h1 : R.Le (R.ofQ sa100_33) x) (h2 : R.Le x (R.ofQ sb100_33)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (100 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (100 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (100 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (100 : Q)⟩ hs hS a) (zdBox2 sa100_33 sb100_33 t100_33 zd100_33) :=
  zseg_box zd100_33 (by have h := zc100_33; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs100_33 h1 h2 hs hS a
theorem eaf100_33 : R.Le (R.exp (R.ofQ ⟨23, 64, by decide⟩)) (R.ofQ ⟨1530941, 1048576, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem ebf100_33 : R.Le (R.ofQ ⟨899869, 524288, by decide⟩) (R.exp (R.ofQ ⟨9, 16, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pkf100_33 : pcChkF sa100_33 sb100_33 (qr 2 0 * (48 : Q)) ⟨17, 20, by decide⟩ ⟨109, 128, by decide⟩ ⟨47757, 524288, by decide⟩ ⟨1530941, 1048576, by decide⟩ ⟨899869, 524288, by decide⟩ (zdBox2 sa100_33 sb100_33 t100_33 zd100_33) = true := by decide +kernel

theorem qbf100_34 {x : R} (h1 : R.Le (R.ofQ sa100_34) x) (h2 : R.Le x (R.ofQ sb100_34)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (100 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (100 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (100 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (100 : Q)⟩ hs hS a) (zdBox2 sa100_34 sb100_34 t100_34 zd100_34) :=
  zseg_box zd100_34 (by have h := zc100_34; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs100_34 h1 h2 hs hS a
theorem eaf100_34 : R.Le (R.exp (R.ofQ ⟨11, 32, by decide⟩)) (R.ofQ ⟨1508177, 1048576, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem ebf100_34 : R.Le (R.ofQ ⟨869211, 524288, by decide⟩) (R.exp (R.ofQ ⟨17, 32, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pkf100_34 : pcChkF sa100_34 sb100_34 (qr 2 0 * (48 : Q)) ⟨109, 128, by decide⟩ ⟨113, 128, by decide⟩ ⟨22209, 262144, by decide⟩ ⟨1508177, 1048576, by decide⟩ ⟨869211, 524288, by decide⟩ (zdBox2 sa100_34 sb100_34 t100_34 zd100_34) = true := by decide +kernel

theorem qbf100_35 {x : R} (h1 : R.Le (R.ofQ sa100_35) x) (h2 : R.Le x (R.ofQ sb100_35)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (100 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (100 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (100 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (100 : Q)⟩ hs hS a) (zdBox2 sa100_35 sb100_35 t100_35 zd100_35) :=
  zseg_box zd100_35 (by have h := zc100_35; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs100_35 h1 h2 hs hS a
theorem eaf100_35 : R.Le (R.exp (R.ofQ ⟨21, 64, by decide⟩)) (R.ofQ ⟨1486741, 1048576, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem ebf100_35 : R.Le (R.ofQ ⟨1685451, 1048576, by decide⟩) (R.exp (R.ofQ ⟨1, 2, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pkf100_35 : pcChkF sa100_35 sb100_35 (qr 2 0 * (48 : Q)) ⟨113, 128, by decide⟩ ⟨117, 128, by decide⟩ ⟨83045, 1048576, by decide⟩ ⟨1486741, 1048576, by decide⟩ ⟨1685451, 1048576, by decide⟩ (zdBox2 sa100_35 sb100_35 t100_35 zd100_35) = true := by decide +kernel

theorem qbf100_36 {x : R} (h1 : R.Le (R.ofQ sa100_36) x) (h2 : R.Le x (R.ofQ sb100_36)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (100 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (100 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (100 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (100 : Q)⟩ hs hS a) (zdBox2 sa100_36 sb100_36 t100_36 zd100_36) :=
  zseg_box zd100_36 (by have h := zc100_36; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs100_36 h1 h2 hs hS a
theorem eaf100_36 : R.Le (R.exp (R.ofQ ⟨5, 16, by decide⟩)) (R.ofQ ⟨733305, 524288, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem ebf100_36 : R.Le (R.ofQ ⟨1639303, 1048576, by decide⟩) (R.exp (R.ofQ ⟨15, 32, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pkf100_36 : pcChkF sa100_36 sb100_36 (qr 2 0 * (48 : Q)) ⟨117, 128, by decide⟩ ⟨121, 128, by decide⟩ ⟨38979, 524288, by decide⟩ ⟨733305, 524288, by decide⟩ ⟨1639303, 1048576, by decide⟩ (zdBox2 sa100_36 sb100_36 t100_36 zd100_36) = true := by decide +kernel

theorem qbf100_37 {x : R} (h1 : R.Le (R.ofQ sa100_37) x) (h2 : R.Le x (R.ofQ sb100_37)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (100 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (100 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (100 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (100 : Q)⟩ hs hS a) (zdBox2 sa100_37 sb100_37 t100_37 zd100_37) :=
  zseg_box zd100_37 (by have h := zc100_37; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs100_37 h1 h2 hs hS a
theorem eaf100_37 : R.Le (R.exp (R.ofQ ⟨19, 64, by decide⟩)) (R.ofQ ⟨1447727, 1048576, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem ebf100_37 : R.Le (R.ofQ ⟨399695, 262144, by decide⟩) (R.exp (R.ofQ ⟨7, 16, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pkf100_37 : pcChkF sa100_37 sb100_37 (qr 2 0 * (48 : Q)) ⟨121, 128, by decide⟩ ⟨125, 128, by decide⟩ ⟨73435, 1048576, by decide⟩ ⟨1447727, 1048576, by decide⟩ ⟨399695, 262144, by decide⟩ (zdBox2 sa100_37 sb100_37 t100_37 zd100_37) = true := by decide +kernel

theorem qbf100_38 {x : R} (h1 : R.Le (R.ofQ sa100_38) x) (h2 : R.Le x (R.ofQ sb100_38)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (100 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (100 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (100 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (100 : Q)⟩ hs hS a) (zdBox2 sa100_38 sb100_38 t100_38 zd100_38) :=
  zseg_box zd100_38 (by have h := zc100_38; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs100_38 h1 h2 hs hS a
theorem eaf100_38 : R.Le (R.exp (R.ofQ ⟨19, 64, by decide⟩)) (R.ofQ ⟨1447817, 1048576, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem ebf100_38 : R.Le (R.ofQ ⟨1550265, 1048576, by decide⟩) (R.exp (R.ofQ ⟨27, 64, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pkf100_38 : pcChkF sa100_38 sb100_38 (qr 2 0 * (48 : Q)) ⟨125, 128, by decide⟩ (1 : Q) ⟨66739, 1048576, by decide⟩ ⟨1447817, 1048576, by decide⟩ ⟨1550265, 1048576, by decide⟩ (zdBox2 sa100_38 sb100_38 t100_38 zd100_38) = true := by decide +kernel

theorem qbf100x_0 {x : R} (h1 : R.Le (R.ofQ sa100x_0) x) (h2 : R.Le x (R.ofQ sb100x_0)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (100 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (100 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (100 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (100 : Q)⟩ hs hS a) (zdBox2 sa100x_0 sb100x_0 t100x_0 zd100x_0) :=
  zseg_box zd100x_0 (by have h := zc100x_0; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs100x_0 h1 h2 hs hS a
theorem eaf100x_0 : R.Le (R.exp (R.ofQ ⟨9, 32, by decide⟩)) (R.ofQ ⟨354363, 262144, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem ebf100x_0 : R.Le (R.ofQ ⟨1538639, 1048576, by decide⟩) (R.exp (R.ofQ ⟨13, 32, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pkf100x_0 : pcChkF sa100x_0 sb100x_0 (qr 2 0 * (48 : Q)) (1 : Q) ⟨33, 32, by decide⟩ ⟨33285, 524288, by decide⟩ ⟨354363, 262144, by decide⟩ ⟨1538639, 1048576, by decide⟩ (zdBox2 sa100x_0 sb100x_0 t100x_0 zd100x_0) = true := by decide +kernel

theorem qbf100f_0 {x : R} (h1 : R.Le (R.ofQ sa100f_0) x) (h2 : R.Le x (R.ofQ sb100f_0)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (100 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (100 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (100 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (100 : Q)⟩ hs hS a) (zdBox2 sa100f_0 sb100f_0 t100f_0 zd100f_0) :=
  zseg_box zd100f_0 (by have h := zc100f_0; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs100f_0 h1 h2 hs hS a
theorem eaf100f_0 : R.Le (R.exp (R.ofQ ⟨5, 32, by decide⟩)) (R.ofQ ⟨628131, 524288, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem ebf100f_0 : R.Le (R.ofQ ⟨1611677, 1048576, by decide⟩) (R.exp (R.ofQ ⟨29, 64, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pkf100f_0 : pcChkF sa100f_0 sb100f_0 (qr 2 0 * (48 : Q)) ⟨33, 32, by decide⟩ ⟨37, 32, by decide⟩ ⟨10189, 131072, by decide⟩ ⟨628131, 524288, by decide⟩ ⟨1611677, 1048576, by decide⟩ (zdBox2 sa100f_0 sb100f_0 t100f_0 zd100f_0) = true := by decide +kernel

theorem qbf100f_1 {x : R} (h1 : R.Le (R.ofQ sa100f_1) x) (h2 : R.Le x (R.ofQ sb100f_1)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (100 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (100 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (100 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (100 : Q)⟩ hs hS a) (zdBox2 sa100f_1 sb100f_1 t100f_1 zd100f_1) :=
  zseg_box zd100f_1 (by have h := zc100f_1; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs100f_1 h1 h2 hs hS a
theorem eaf100f_1 : R.Le (R.exp (R.ofQ ⟨5, 32, by decide⟩)) (R.ofQ ⟨623065, 524288, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem ebf100f_1 : R.Le (R.ofQ ⟨740841, 524288, by decide⟩) (R.exp (R.ofQ ⟨3, 8, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pkf100f_1 : pcChkF sa100f_1 sb100f_1 (qr 2 0 * (48 : Q)) ⟨37, 32, by decide⟩ ⟨41, 32, by decide⟩ ⟨61781, 1048576, by decide⟩ ⟨623065, 524288, by decide⟩ ⟨740841, 524288, by decide⟩ (zdBox2 sa100f_1 sb100f_1 t100f_1 zd100f_1) = true := by decide +kernel

theorem qbf100f_2 {x : R} (h1 : R.Le (R.ofQ sa100f_2) x) (h2 : R.Le x (R.ofQ sb100f_2)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (100 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (100 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (100 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (100 : Q)⟩ hs hS a) (zdBox2 sa100f_2 sb100f_2 t100f_2 zd100f_2) :=
  zseg_box zd100f_2 (by have h := zc100f_2; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs100f_2 h1 h2 hs hS a
theorem eaf100f_2 : R.Le (R.exp (R.ofQ ⟨9, 64, by decide⟩)) (R.ofQ ⟨614879, 524288, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem ebf100f_2 : R.Le (R.ofQ ⟨1393285, 1048576, by decide⟩) (R.exp (R.ofQ ⟨5, 16, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pkf100f_2 : pcChkF sa100f_2 sb100f_2 (qr 2 0 * (48 : Q)) ⟨41, 32, by decide⟩ ⟨45, 32, by decide⟩ ⟨48505, 1048576, by decide⟩ ⟨614879, 524288, by decide⟩ ⟨1393285, 1048576, by decide⟩ (zdBox2 sa100f_2 sb100f_2 t100f_2 zd100f_2) = true := by decide +kernel

theorem qbf100f_3 {x : R} (h1 : R.Le (R.ofQ sa100f_3) x) (h2 : R.Le x (R.ofQ sb100f_3)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (100 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (100 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (100 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (100 : Q)⟩ hs hS a) (zdBox2 sa100f_3 sb100f_3 t100f_3 zd100f_3) :=
  zseg_box zd100f_3 (by have h := zc100f_3; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs100f_3 h1 h2 hs hS a
theorem eaf100f_3 : R.Le (R.exp (R.ofQ ⟨1, 8, by decide⟩)) (R.ofQ ⟨605651, 524288, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem ebf100f_3 : R.Le (R.ofQ ⟨166137, 131072, by decide⟩) (R.exp (R.ofQ ⟨17, 64, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pkf100f_3 : pcChkF sa100f_3 sb100f_3 (qr 2 0 * (48 : Q)) ⟨45, 32, by decide⟩ ⟨49, 32, by decide⟩ ⟨4861, 131072, by decide⟩ ⟨605651, 524288, by decide⟩ ⟨166137, 131072, by decide⟩ (zdBox2 sa100f_3 sb100f_3 t100f_3 zd100f_3) = true := by decide +kernel

theorem qbf100f_4 {x : R} (h1 : R.Le (R.ofQ sa100f_4) x) (h2 : R.Le x (R.ofQ sb100f_4)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (100 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (100 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (100 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (100 : Q)⟩ hs hS a) (zdBox2 sa100f_4 sb100f_4 t100f_4 zd100f_4) :=
  zseg_box zd100f_4 (by have h := zc100f_4; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs100f_4 h1 h2 hs hS a
theorem eaf100f_4 : R.Le (R.exp (R.ofQ ⟨1, 16, by decide⟩)) (R.ofQ ⟨1148257, 1048576, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem ebf100f_4 : R.Le (R.ofQ ⟨1300563, 1048576, by decide⟩) (R.exp (R.ofQ ⟨15, 64, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pkf100f_4 : pcChkF sa100f_4 sb100f_4 (qr 2 0 * (48 : Q)) ⟨49, 32, by decide⟩ ⟨57, 32, by decide⟩ ⟨1043, 32768, by decide⟩ ⟨1148257, 1048576, by decide⟩ ⟨1300563, 1048576, by decide⟩ (zdBox2 sa100f_4 sb100f_4 t100f_4 zd100f_4) = true := by decide +kernel

theorem qbf100f_5 {x : R} (h1 : R.Le (R.ofQ sa100f_5) x) (h2 : R.Le x (R.ofQ sb100f_5)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (100 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (100 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (100 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (100 : Q)⟩ hs hS a) (zdBox2 sa100f_5 sb100f_5 t100f_5 zd100f_5) :=
  zseg_box zd100f_5 (by have h := zc100f_5; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs100f_5 h1 h2 hs hS a
theorem eaf100f_5 : R.Le (R.exp (R.ofQ ⟨3, 64, by decide⟩)) (R.ofQ ⟨565285, 524288, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem ebf100f_5 : R.Le (R.ofQ ⟨38135, 32768, by decide⟩) (R.exp (R.ofQ ⟨11, 64, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pkf100f_5 : pcChkF sa100f_5 sb100f_5 (qr 2 0 * (48 : Q)) ⟨57, 32, by decide⟩ ⟨65, 32, by decide⟩ ⟨10955, 524288, by decide⟩ ⟨565285, 524288, by decide⟩ ⟨38135, 32768, by decide⟩ (zdBox2 sa100f_5 sb100f_5 t100f_5 zd100f_5) = true := by decide +kernel

theorem qbf100f_6 {x : R} (h1 : R.Le (R.ofQ sa100f_6) x) (h2 : R.Le x (R.ofQ sb100f_6)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (100 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (100 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (100 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (100 : Q)⟩ hs hS a) (zdBox2 sa100f_6 sb100f_6 t100f_6 zd100f_6) :=
  zseg_box zd100f_6 (by have h := zc100f_6; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs100f_6 h1 h2 hs hS a
theorem eaf100f_6 : R.Le (R.exp (R.ofQ ⟨1, 64, by decide⟩)) (R.ofQ ⟨271071, 262144, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem ebf100f_6 : R.Le (R.ofQ ⟨146919, 131072, by decide⟩) (R.exp (R.ofQ ⟨9, 64, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pkf100f_6 : pcChkF sa100f_6 sb100f_6 (qr 2 0 * (48 : Q)) ⟨65, 32, by decide⟩ ⟨81, 32, by decide⟩ ⟨15041, 1048576, by decide⟩ ⟨271071, 262144, by decide⟩ ⟨146919, 131072, by decide⟩ (zdBox2 sa100f_6 sb100f_6 t100f_6 zd100f_6) = true := by decide +kernel

theorem qbf100f_7 {x : R} (h1 : R.Le (R.ofQ sa100f_7) x) (h2 : R.Le x (R.ofQ sb100f_7)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (100 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (100 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (100 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (100 : Q)⟩ hs hS a) (zdBox2 sa100f_7 sb100f_7 t100f_7 zd100f_7) :=
  zseg_box zd100f_7 (by have h := zc100f_7; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs100f_7 h1 h2 hs hS a
theorem eaf100f_7 : R.Le (R.exp (R.ofQ (0 : Q))) (R.ofQ ⟨267791, 262144, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem ebf100f_7 : R.Le (R.ofQ ⟨555091, 524288, by decide⟩) (R.exp (R.ofQ ⟨5, 64, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pkf100f_7 : pcChkF sa100f_7 sb100f_7 (qr 2 0 * (48 : Q)) ⟨81, 32, by decide⟩ ⟨97, 32, by decide⟩ ⟨6953, 1048576, by decide⟩ ⟨267791, 262144, by decide⟩ ⟨555091, 524288, by decide⟩ (zdBox2 sa100f_7 sb100f_7 t100f_7 zd100f_7) = true := by decide +kernel

theorem qbf100f_8 {x : R} (h1 : R.Le (R.ofQ sa100f_8) x) (h2 : R.Le x (R.ofQ sb100f_8)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (100 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (100 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (100 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (100 : Q)⟩ hs hS a) (zdBox2 sa100f_8 sb100f_8 t100f_8 zd100f_8) :=
  zseg_box zd100f_8 (by have h := zc100f_8; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs100f_8 h1 h2 hs hS a
theorem eaf100f_8 : R.Le (R.exp (R.ofQ ⟨-1, 64, by decide⟩)) (R.ofQ ⟨1061293, 1048576, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem ebf100f_8 : R.Le (R.ofQ ⟨1079125, 1048576, by decide⟩) (R.exp (R.ofQ ⟨3, 64, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pkf100f_8 : pcChkF sa100f_8 sb100f_8 (qr 2 0 * (48 : Q)) ⟨97, 32, by decide⟩ ⟨113, 32, by decide⟩ ⟨3327, 1048576, by decide⟩ ⟨1061293, 1048576, by decide⟩ ⟨1079125, 1048576, by decide⟩ (zdBox2 sa100f_8 sb100f_8 t100f_8 zd100f_8) = true := by decide +kernel

theorem qbf100f_9 {x : R} (h1 : R.Le (R.ofQ sa100f_9) x) (h2 : R.Le x (R.ofQ sb100f_9)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (100 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (100 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (100 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (100 : Q)⟩ hs hS a) (zdBox2 sa100f_9 sb100f_9 t100f_9 zd100f_9) :=
  zseg_box zd100f_9 (by have h := zc100f_9; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs100f_9 h1 h2 hs hS a
theorem eaf100f_9 : R.Le (R.exp (R.ofQ ⟨-1, 64, by decide⟩)) (R.ofQ ⟨527693, 524288, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem ebf100f_9 : R.Le (R.ofQ ⟨132979, 131072, by decide⟩) (R.exp (R.ofQ ⟨1, 32, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pkf100f_9 : pcChkF sa100f_9 sb100f_9 (qr 2 0 * (48 : Q)) ⟨113, 32, by decide⟩ (4 : Q) ⟨1621, 1048576, by decide⟩ ⟨527693, 524288, by decide⟩ ⟨132979, 131072, by decide⟩ (zdBox2 sa100f_9 sb100f_9 t100f_9 zd100f_9) = true := by decide +kernel

def plf100 : List (Q × Q × Q) := [
  (⟨113, 128, by decide⟩, qhalf * ⟨11, 32, by decide⟩, qhalf * ⟨17, 32, by decide⟩),
  (⟨117, 128, by decide⟩, qhalf * ⟨21, 64, by decide⟩, qhalf * ⟨1, 2, by decide⟩),
  (⟨121, 128, by decide⟩, qhalf * ⟨5, 16, by decide⟩, qhalf * ⟨15, 32, by decide⟩),
  (⟨125, 128, by decide⟩, qhalf * ⟨19, 64, by decide⟩, qhalf * ⟨7, 16, by decide⟩),
  ((1 : Q), qhalf * ⟨19, 64, by decide⟩, qhalf * ⟨27, 64, by decide⟩),
  (⟨33, 32, by decide⟩, qhalf * ⟨9, 32, by decide⟩, qhalf * ⟨13, 32, by decide⟩),
  (⟨37, 32, by decide⟩, qhalf * ⟨5, 32, by decide⟩, qhalf * ⟨29, 64, by decide⟩),
  (⟨41, 32, by decide⟩, qhalf * ⟨5, 32, by decide⟩, qhalf * ⟨3, 8, by decide⟩),
  (⟨45, 32, by decide⟩, qhalf * ⟨9, 64, by decide⟩, qhalf * ⟨5, 16, by decide⟩),
  (⟨49, 32, by decide⟩, qhalf * ⟨1, 8, by decide⟩, qhalf * ⟨17, 64, by decide⟩),
  (⟨57, 32, by decide⟩, qhalf * ⟨1, 16, by decide⟩, qhalf * ⟨15, 64, by decide⟩),
  (⟨65, 32, by decide⟩, qhalf * ⟨3, 64, by decide⟩, qhalf * ⟨11, 64, by decide⟩),
  (⟨81, 32, by decide⟩, qhalf * ⟨1, 64, by decide⟩, qhalf * ⟨9, 64, by decide⟩),
  (⟨97, 32, by decide⟩, qhalf * (0 : Q), qhalf * ⟨5, 64, by decide⟩),
  (⟨113, 32, by decide⟩, qhalf * ⟨-1, 64, by decide⟩, qhalf * ⟨3, 64, by decide⟩),
  (mq 4, qhalf * ⟨-1, 64, by decide⟩, qhalf * ⟨1, 32, by decide⟩)]

abbrev pxf100 : Q × Q × Q := (⟨109, 128, by decide⟩, qhalf * ⟨23, 64, by decide⟩, qhalf * ⟨9, 16, by decide⟩)

theorem pcokf100 {Bb : Nat} (hb : Q.Le s17 (qr 2 0 * (48 : Q))) (hbB : Q.Le (Q.abs (qr 2 0 * (48 : Q))) (mq Bb)) :
    PcOK (fun t => logAbsU (zfar (100 : Q) (qr 2 0 * (48 : Q)) 100 Bb hb hbB hhH_100) 7 (R.ofQ (qr 2 0) * t)) 4 (qr 17 19) (pxf100 :: plf100) :=
  ⟨by decide, by decide, piece_logbox_far hb hbB hhH_100 qbf100_33 pkf100_33 eaf100_33 ebf100_33,
    ⟨by decide, by decide, piece_logbox_far hb hbB hhH_100 qbf100_34 pkf100_34 eaf100_34 ebf100_34,
    ⟨by decide, by decide, piece_logbox_far hb hbB hhH_100 qbf100_35 pkf100_35 eaf100_35 ebf100_35,
    ⟨by decide, by decide, piece_logbox_far hb hbB hhH_100 qbf100_36 pkf100_36 eaf100_36 ebf100_36,
    ⟨by decide, by decide, piece_logbox_far hb hbB hhH_100 qbf100_37 pkf100_37 eaf100_37 ebf100_37,
    ⟨by decide, by decide, piece_logbox_far hb hbB hhH_100 qbf100_38 pkf100_38 eaf100_38 ebf100_38,
    ⟨by decide, by decide, piece_logbox_far hb hbB hhH_100 qbf100x_0 pkf100x_0 eaf100x_0 ebf100x_0,
    ⟨by decide, by decide, piece_logbox_far hb hbB hhH_100 qbf100f_0 pkf100f_0 eaf100f_0 ebf100f_0,
    ⟨by decide, by decide, piece_logbox_far hb hbB hhH_100 qbf100f_1 pkf100f_1 eaf100f_1 ebf100f_1,
    ⟨by decide, by decide, piece_logbox_far hb hbB hhH_100 qbf100f_2 pkf100f_2 eaf100f_2 ebf100f_2,
    ⟨by decide, by decide, piece_logbox_far hb hbB hhH_100 qbf100f_3 pkf100f_3 eaf100f_3 ebf100f_3,
    ⟨by decide, by decide, piece_logbox_far hb hbB hhH_100 qbf100f_4 pkf100f_4 eaf100f_4 ebf100f_4,
    ⟨by decide, by decide, piece_logbox_far hb hbB hhH_100 qbf100f_5 pkf100f_5 eaf100f_5 ebf100f_5,
    ⟨by decide, by decide, piece_logbox_far hb hbB hhH_100 qbf100f_6 pkf100f_6 eaf100f_6 ebf100f_6,
    ⟨by decide, by decide, piece_logbox_far hb hbB hhH_100 qbf100f_7 pkf100f_7 eaf100f_7 ebf100f_7,
    ⟨by decide, by decide, piece_logbox_far hb hbB hhH_100 qbf100f_8 pkf100f_8 eaf100f_8 ebf100f_8,
    ⟨by decide, by decide, piece_logbox_far hb hbB hhH_100 qbf100f_9 pkf100f_9 eaf100f_9 ebf100f_9,
    trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

/-- **The far part at height `100`**: `|∫_{17/20}^{48} log |ζ(2t + 100i)| dt| ≤ 27/100 + 4/30 + 1/200`. -/
theorem far100 {Bb : Nat} (hb : Q.Le s17 (qr 2 0 * (48 : Q))) (hbB : Q.Le (Q.abs (qr 2 0 * (48 : Q))) (mq Bb)) :
    ∀ {h : R → R} {M : Nat} {ωh : Nat → Nat} (hh : R.UCOn h M ωh) (h1 : Q.Le (Q.abs (qr 17 19)) (mq M))
      (h2 : Q.Le (Q.abs (48 : Q)) (mq M)),
      (∀ q, Q.Le (qr 17 19) q → Q.Le q (48 : Q) →
        R.Eqv (h (R.ofQ q)) (logAbsU (zfar (100 : Q) (qr 2 0 * (48 : Q)) 100 Bb hb hbB hhH_100) 7 (R.ofQ (qr 2 0) * R.ofQ q))) →
      R.Le (R.abs (R.integral hh h1 h2)) (R.ofQ (⟨27, 100, by decide⟩ + (invSucc 29 * Q.abs (mq 8 - mq 4) + invSucc 7999 * Q.abs ((48 : Q) - mq 8)))) :=
  side_far_num hb hbB hhH_100 (by decide) plf100 pxf100 (pcokf100 hb hbB) rfl (by decide +kernel) (by decide +kernel)

end Cx

end TDLean.Constructive
