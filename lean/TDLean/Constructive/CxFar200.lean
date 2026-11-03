/-
  TDLean.Constructive.CxFar200 -- **the far part of the side at height `200` by certified quadrature** (W694):
  `|∫_{17/20}^{48} log |ζ(2t + 200i)| dt| ≤ 39/100 + 4/30 + 1/200` (`far200`), the hypothesis `hFB`/`hFT` of
  `turing_certify_wideF` for the edge `x₂ = 48`. On `t ∈ [17/20, 4]` (`σ ∈ [1.7, 8]`) the `17` certified boxes of
  `CxZetaSeg200` (`σ ≤ 2`), `CxZetaSeg200x` and `CxZetaSeg200f` give the integral in `[0.2103, 0.3789]`
  (`piece_logbox_far`); beyond, the theoretical pieces of `side_far_num`. The bound of W686 was `179/10 + 1/200`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxSideFarNum
import TDLean.Constructive.CxSide200
import TDLean.Constructive.CxZetaSeg200x
import TDLean.Constructive.CxZetaSeg200fP0
import TDLean.Constructive.CxZetaSeg200fP1
import TDLean.Constructive.CxZetaSeg200fP2
import TDLean.Constructive.CxZetaSeg200fP3
import TDLean.Constructive.CxZetaSeg200fP4
import TDLean.Constructive.CxZetaSeg200fP5
import TDLean.Constructive.CxZetaSeg200fP6
import TDLean.Constructive.CxZetaSeg200fP7
import TDLean.Constructive.CxZetaSeg200fP8
import TDLean.Constructive.CxZetaSeg200fP9

namespace TDLean.Constructive

open Q

namespace Cx

set_option Elab.async false
set_option linter.style.longLine false
set_option maxRecDepth 20000

theorem qbf200_27 {x : R} (h1 : R.Le (R.ofQ sa200_27) x) (h2 : R.Le x (R.ofQ sb200_27)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (200 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (200 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (200 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (200 : Q)⟩ hs hS a) (zdBox2 sa200_27 sb200_27 t200_27 zd200_27) :=
  zseg_box zd200_27 (by have h := zc200_27; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs200_27 h1 h2 hs hS a
theorem eaf200_27 : R.Le (R.exp (R.ofQ ⟨59, 64, by decide⟩)) (R.ofQ ⟨2719599, 1048576, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem ebf200_27 : R.Le (R.ofQ ⟨3135619, 1048576, by decide⟩) (R.exp (R.ofQ ⟨9, 8, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pkf200_27 : pcChkF sa200_27 sb200_27 (qr 2 0 * (48 : Q)) ⟨17, 20, by decide⟩ ⟨55, 64, by decide⟩ ⟨184241, 524288, by decide⟩ ⟨2719599, 1048576, by decide⟩ ⟨3135619, 1048576, by decide⟩ (zdBox2 sa200_27 sb200_27 t200_27 zd200_27) = true := by decide +kernel

theorem qbf200_28 {x : R} (h1 : R.Le (R.ofQ sa200_28) x) (h2 : R.Le x (R.ofQ sb200_28)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (200 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (200 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (200 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (200 : Q)⟩ hs hS a) (zdBox2 sa200_28 sb200_28 t200_28 zd200_28) :=
  zseg_box zd200_28 (by have h := zc200_28; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs200_28 h1 h2 hs hS a
theorem eaf200_28 : R.Le (R.exp (R.ofQ ⟨7, 8, by decide⟩)) (R.ofQ ⟨2587237, 1048576, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem ebf200_28 : R.Le (R.ofQ ⟨1466049, 524288, by decide⟩) (R.exp (R.ofQ ⟨67, 64, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pkf200_28 : pcChkF sa200_28 sb200_28 (qr 2 0 * (48 : Q)) ⟨55, 64, by decide⟩ ⟨57, 64, by decide⟩ ⟨166305, 524288, by decide⟩ ⟨2587237, 1048576, by decide⟩ ⟨1466049, 524288, by decide⟩ (zdBox2 sa200_28 sb200_28 t200_28 zd200_28) = true := by decide +kernel

theorem qbf200_29 {x : R} (h1 : R.Le (R.ofQ sa200_29) x) (h2 : R.Le x (R.ofQ sb200_29)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (200 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (200 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (200 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (200 : Q)⟩ hs hS a) (zdBox2 sa200_29 sb200_29 t200_29 zd200_29) :=
  zseg_box zd200_29 (by have h := zc200_29; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs200_29 h1 h2 hs hS a
theorem eaf200_29 : R.Le (R.exp (R.ofQ ⟨53, 64, by decide⟩)) (R.ofQ ⟨2467119, 1048576, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem ebf200_29 : R.Le (R.ofQ ⟨688929, 262144, by decide⟩) (R.exp (R.ofQ ⟨63, 64, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pkf200_29 : pcChkF sa200_29 sb200_29 (qr 2 0 * (48 : Q)) ⟨57, 64, by decide⟩ ⟨59, 64, by decide⟩ ⟨301269, 1048576, by decide⟩ ⟨2467119, 1048576, by decide⟩ ⟨688929, 262144, by decide⟩ (zdBox2 sa200_29 sb200_29 t200_29 zd200_29) = true := by decide +kernel

theorem qbf200_30 {x : R} (h1 : R.Le (R.ofQ sa200_30) x) (h2 : R.Le x (R.ofQ sb200_30)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (200 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (200 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (200 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (200 : Q)⟩ hs hS a) (zdBox2 sa200_30 sb200_30 t200_30 zd200_30) :=
  zseg_box zd200_30 (by have h := zc200_30; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs200_30 h1 h2 hs hS a
theorem eaf200_30 : R.Le (R.exp (R.ofQ ⟨25, 32, by decide⟩)) (R.ofQ ⟨73691, 32768, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem ebf200_30 : R.Le (R.ofQ ⟨325221, 131072, by decide⟩) (R.exp (R.ofQ ⟨15, 16, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pkf200_30 : pcChkF sa200_30 sb200_30 (qr 2 0 * (48 : Q)) ⟨59, 64, by decide⟩ ⟨61, 64, by decide⟩ ⟨68439, 262144, by decide⟩ ⟨73691, 32768, by decide⟩ ⟨325221, 131072, by decide⟩ (zdBox2 sa200_30 sb200_30 t200_30 zd200_30) = true := by decide +kernel

theorem qbf200_31 {x : R} (h1 : R.Le (R.ofQ sa200_31) x) (h2 : R.Le x (R.ofQ sb200_31)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (200 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (200 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (200 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (200 : Q)⟩ hs hS a) (zdBox2 sa200_31 sb200_31 t200_31 zd200_31) :=
  zseg_box zd200_31 (by have h := zc200_31; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs200_31 h1 h2 hs hS a
theorem eaf200_31 : R.Le (R.exp (R.ofQ ⟨3, 4, by decide⟩)) (R.ofQ ⟨2259135, 1048576, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem ebf200_31 : R.Le (R.ofQ ⟨1233273, 524288, by decide⟩) (R.exp (R.ofQ ⟨7, 8, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pkf200_31 : pcChkF sa200_31 sb200_31 (qr 2 0 * (48 : Q)) ⟨61, 64, by decide⟩ ⟨63, 64, by decide⟩ ⟨249499, 1048576, by decide⟩ ⟨2259135, 1048576, by decide⟩ ⟨1233273, 524288, by decide⟩ (zdBox2 sa200_31 sb200_31 t200_31 zd200_31) = true := by decide +kernel

theorem qbf200_32 {x : R} (h1 : R.Le (R.ofQ sa200_32) x) (h2 : R.Le x (R.ofQ sb200_32)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (200 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (200 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (200 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (200 : Q)⟩ hs hS a) (zdBox2 sa200_32 sb200_32 t200_32 zd200_32) :=
  zseg_box zd200_32 (by have h := zc200_32; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs200_32 h1 h2 hs hS a
theorem eaf200_32 : R.Le (R.exp (R.ofQ ⟨47, 64, by decide⟩)) (R.ofQ ⟨555629, 262144, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem ebf200_32 : R.Le (R.ofQ ⟨2337769, 1048576, by decide⟩) (R.exp (R.ofQ ⟨53, 64, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pkf200_32 : pcChkF sa200_32 sb200_32 (qr 2 0 * (48 : Q)) ⟨63, 64, by decide⟩ (1 : Q) ⟨112053, 524288, by decide⟩ ⟨555629, 262144, by decide⟩ ⟨2337769, 1048576, by decide⟩ (zdBox2 sa200_32 sb200_32 t200_32 zd200_32) = true := by decide +kernel

theorem qbf200x_0 {x : R} (h1 : R.Le (R.ofQ sa200x_0) x) (h2 : R.Le x (R.ofQ sb200x_0)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (200 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (200 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (200 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (200 : Q)⟩ hs hS a) (zdBox2 sa200x_0 sb200x_0 t200x_0 zd200x_0) :=
  zseg_box zd200x_0 (by have h := zc200x_0; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs200x_0 h1 h2 hs hS a
theorem eaf200x_0 : R.Le (R.exp (R.ofQ ⟨11, 16, by decide⟩)) (R.ofQ ⟨2127299, 1048576, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem ebf200x_0 : R.Le (R.ofQ ⟨2292513, 1048576, by decide⟩) (R.exp (R.ofQ ⟨13, 16, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pkf200x_0 : pcChkF sa200x_0 sb200x_0 (qr 2 0 * (48 : Q)) (1 : Q) ⟨33, 32, by decide⟩ ⟨54551, 262144, by decide⟩ ⟨2127299, 1048576, by decide⟩ ⟨2292513, 1048576, by decide⟩ (zdBox2 sa200x_0 sb200x_0 t200x_0 zd200x_0) = true := by decide +kernel

theorem qbf200f_0 {x : R} (h1 : R.Le (R.ofQ sa200f_0) x) (h2 : R.Le x (R.ofQ sb200f_0)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (200 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (200 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (200 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (200 : Q)⟩ hs hS a) (zdBox2 sa200f_0 sb200f_0 t200f_0 zd200f_0) :=
  zseg_box zd200f_0 (by have h := zc200f_0; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs200f_0 h1 h2 hs hS a
theorem eaf200f_0 : R.Le (R.exp (R.ofQ ⟨17, 32, by decide⟩)) (R.ofQ ⟨1827563, 1048576, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem ebf200f_0 : R.Le (R.ofQ ⟨2219047, 1048576, by decide⟩) (R.exp (R.ofQ ⟨49, 64, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pkf200f_0 : pcChkF sa200f_0 sb200f_0 (qr 2 0 * (48 : Q)) ⟨33, 32, by decide⟩ ⟨37, 32, by decide⟩ ⟨26703, 131072, by decide⟩ ⟨1827563, 1048576, by decide⟩ ⟨2219047, 1048576, by decide⟩ (zdBox2 sa200f_0 sb200f_0 t200f_0 zd200f_0) = true := by decide +kernel

theorem qbf200f_1 {x : R} (h1 : R.Le (R.ofQ sa200f_1) x) (h2 : R.Le x (R.ofQ sb200f_1)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (200 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (200 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (200 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (200 : Q)⟩ hs hS a) (zdBox2 sa200f_1 sb200f_1 t200f_1 zd200f_1) :=
  zseg_box zd200f_1 (by have h := zc200f_1; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs200f_1 h1 h2 hs hS a
theorem eaf200f_1 : R.Le (R.exp (R.ofQ ⟨7, 16, by decide⟩)) (R.ofQ ⟨825011, 524288, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem ebf200f_1 : R.Le (R.ofQ ⟨948035, 524288, by decide⟩) (R.exp (R.ofQ ⟨39, 64, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pkf200f_1 : pcChkF sa200f_1 sb200f_1 (qr 2 0 * (48 : Q)) ⟨37, 32, by decide⟩ ⟨41, 32, by decide⟩ ⟨2383, 16384, by decide⟩ ⟨825011, 524288, by decide⟩ ⟨948035, 524288, by decide⟩ (zdBox2 sa200f_1 sb200f_1 t200f_1 zd200f_1) = true := by decide +kernel

theorem qbf200f_2 {x : R} (h1 : R.Le (R.ofQ sa200f_2) x) (h2 : R.Le x (R.ofQ sb200f_2)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (200 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (200 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (200 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (200 : Q)⟩ hs hS a) (zdBox2 sa200f_2 sb200f_2 t200f_2 zd200f_2) :=
  zseg_box zd200f_2 (by have h := zc200f_2; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs200f_2 h1 h2 hs hS a
theorem eaf200f_2 : R.Le (R.exp (R.ofQ ⟨11, 32, by decide⟩)) (R.ofQ ⟨1517015, 1048576, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem ebf200f_2 : R.Le (R.ofQ ⟨210241, 131072, by decide⟩) (R.exp (R.ofQ ⟨1, 2, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pkf200f_2 : pcChkF sa200f_2 sb200f_2 (qr 2 0 * (48 : Q)) ⟨41, 32, by decide⟩ ⟨45, 32, by decide⟩ ⟨14081, 131072, by decide⟩ ⟨1517015, 1048576, by decide⟩ ⟨210241, 131072, by decide⟩ (zdBox2 sa200f_2 sb200f_2 t200f_2 zd200f_2) = true := by decide +kernel

theorem qbf200f_3 {x : R} (h1 : R.Le (R.ofQ sa200f_3) x) (h2 : R.Le x (R.ofQ sb200f_3)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (200 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (200 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (200 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (200 : Q)⟩ hs hS a) (zdBox2 sa200f_3 sb200f_3 t200f_3 zd200f_3) :=
  zseg_box zd200f_3 (by have h := zc200f_3; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs200f_3 h1 h2 hs hS a
theorem eaf200f_3 : R.Le (R.exp (R.ofQ ⟨9, 32, by decide⟩)) (R.ofQ ⟨354243, 262144, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem ebf200f_3 : R.Le (R.ofQ ⟨383251, 262144, by decide⟩) (R.exp (R.ofQ ⟨13, 32, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pkf200f_3 : pcChkF sa200f_3 sb200f_3 (qr 2 0 * (48 : Q)) ⟨45, 32, by decide⟩ ⟨49, 32, by decide⟩ ⟨85481, 1048576, by decide⟩ ⟨354243, 262144, by decide⟩ ⟨383251, 262144, by decide⟩ (zdBox2 sa200f_3 sb200f_3 t200f_3 zd200f_3) = true := by decide +kernel

theorem qbf200f_4 {x : R} (h1 : R.Le (R.ofQ sa200f_4) x) (h2 : R.Le x (R.ofQ sb200f_4)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (200 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (200 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (200 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (200 : Q)⟩ hs hS a) (zdBox2 sa200f_4 sb200f_4 t200f_4 zd200f_4) :=
  zseg_box zd200f_4 (by have h := zc200f_4; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs200f_4 h1 h2 hs hS a
theorem eaf200f_4 : R.Le (R.exp (R.ofQ ⟨11, 64, by decide⟩)) (R.ofQ ⟨320297, 262144, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem ebf200f_4 : R.Le (R.ofQ ⟨713197, 524288, by decide⟩) (R.exp (R.ofQ ⟨21, 64, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pkf200f_4 : pcChkF sa200f_4 sb200f_4 (qr 2 0 * (48 : Q)) ⟨49, 32, by decide⟩ ⟨57, 32, by decide⟩ ⟨68017, 1048576, by decide⟩ ⟨320297, 262144, by decide⟩ ⟨713197, 524288, by decide⟩ (zdBox2 sa200f_4 sb200f_4 t200f_4 zd200f_4) = true := by decide +kernel

theorem qbf200f_5 {x : R} (h1 : R.Le (R.ofQ sa200f_5) x) (h2 : R.Le x (R.ofQ sb200f_5)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (200 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (200 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (200 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (200 : Q)⟩ hs hS a) (zdBox2 sa200f_5 sb200f_5 t200f_5 zd200f_5) :=
  zseg_box zd200f_5 (by have h := zc200f_5; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs200f_5 h1 h2 hs hS a
theorem eaf200f_5 : R.Le (R.exp (R.ofQ ⟨7, 64, by decide⟩)) (R.ofQ ⟨600427, 524288, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem ebf200f_5 : R.Le (R.ofQ ⟨1285499, 1048576, by decide⟩) (R.exp (R.ofQ ⟨15, 64, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pkf200f_5 : pcChkF sa200f_5 sb200f_5 (qr 2 0 * (48 : Q)) ⟨57, 32, by decide⟩ ⟨65, 32, by decide⟩ ⟨42549, 1048576, by decide⟩ ⟨600427, 524288, by decide⟩ ⟨1285499, 1048576, by decide⟩ (zdBox2 sa200f_5 sb200f_5 t200f_5 zd200f_5) = true := by decide +kernel

theorem qbf200f_6 {x : R} (h1 : R.Le (R.ofQ sa200f_6) x) (h2 : R.Le x (R.ofQ sb200f_6)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (200 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (200 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (200 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (200 : Q)⟩ hs hS a) (zdBox2 sa200f_6 sb200f_6 t200f_6 zd200f_6) :=
  zseg_box zd200f_6 (by have h := zc200f_6; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs200f_6 h1 h2 hs hS a
theorem eaf200f_6 : R.Le (R.exp (R.ofQ ⟨3, 64, by decide⟩)) (R.ofQ ⟨1117005, 1048576, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem ebf200f_6 : R.Le (R.ofQ ⟨300599, 262144, by decide⟩) (R.exp (R.ofQ ⟨5, 32, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pkf200f_6 : pcChkF sa200f_6 sb200f_6 (qr 2 0 * (48 : Q)) ⟨65, 32, by decide⟩ ⟨81, 32, by decide⟩ ⟨14211, 524288, by decide⟩ ⟨1117005, 1048576, by decide⟩ ⟨300599, 262144, by decide⟩ (zdBox2 sa200f_6 sb200f_6 t200f_6 zd200f_6) = true := by decide +kernel

theorem qbf200f_7 {x : R} (h1 : R.Le (R.ofQ sa200f_7) x) (h2 : R.Le x (R.ofQ sb200f_7)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (200 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (200 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (200 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (200 : Q)⟩ hs hS a) (zdBox2 sa200f_7 sb200f_7 t200f_7 zd200f_7) :=
  zseg_box zd200f_7 (by have h := zc200f_7; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs200f_7 h1 h2 hs hS a
theorem eaf200f_7 : R.Le (R.exp (R.ofQ (0 : Q))) (R.ofQ ⟨1080755, 1048576, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem ebf200f_7 : R.Le (R.ofQ ⟨1117395, 1048576, by decide⟩) (R.exp (R.ofQ ⟨3, 32, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pkf200f_7 : pcChkF sa200f_7 sb200f_7 (qr 2 0 * (48 : Q)) ⟨81, 32, by decide⟩ ⟨97, 32, by decide⟩ ⟨12999, 1048576, by decide⟩ ⟨1080755, 1048576, by decide⟩ ⟨1117395, 1048576, by decide⟩ (zdBox2 sa200f_7 sb200f_7 t200f_7 zd200f_7) = true := by decide +kernel

theorem qbf200f_8 {x : R} (h1 : R.Le (R.ofQ sa200f_8) x) (h2 : R.Le x (R.ofQ sb200f_8)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (200 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (200 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (200 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (200 : Q)⟩ hs hS a) (zdBox2 sa200f_8 sb200f_8 t200f_8 zd200f_8) :=
  zseg_box zd200f_8 (by have h := zc200f_8; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs200f_8 h1 h2 hs hS a
theorem eaf200f_8 : R.Le (R.exp (R.ofQ ⟨-1, 64, by decide⟩)) (R.ofQ ⟨1064059, 1048576, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem ebf200f_8 : R.Le (R.ofQ ⟨1080831, 1048576, by decide⟩) (R.exp (R.ofQ ⟨3, 64, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pkf200f_8 : pcChkF sa200f_8 sb200f_8 (qr 2 0 * (48 : Q)) ⟨97, 32, by decide⟩ ⟨113, 32, by decide⟩ ⟨3129, 524288, by decide⟩ ⟨1064059, 1048576, by decide⟩ ⟨1080831, 1048576, by decide⟩ (zdBox2 sa200f_8 sb200f_8 t200f_8 zd200f_8) = true := by decide +kernel

theorem qbf200f_9 {x : R} (h1 : R.Le (R.ofQ sa200f_9) x) (h2 : R.Le x (R.ofQ sb200f_9)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (200 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (200 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (200 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (200 : Q)⟩ hs hS a) (zdBox2 sa200f_9 sb200f_9 t200f_9 zd200f_9) :=
  zseg_box zd200f_9 (by have h := zc200f_9; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs200f_9 h1 h2 hs hS a
theorem eaf200f_9 : R.Le (R.exp (R.ofQ ⟨-1, 64, by decide⟩)) (R.ofQ ⟨264033, 262144, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem ebf200f_9 : R.Le (R.ofQ ⟨532041, 524288, by decide⟩) (R.exp (R.ofQ ⟨1, 32, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pkf200f_9 : pcChkF sa200f_9 sb200f_9 (qr 2 0 * (48 : Q)) ⟨113, 32, by decide⟩ (4 : Q) ⟨385, 131072, by decide⟩ ⟨264033, 262144, by decide⟩ ⟨532041, 524288, by decide⟩ (zdBox2 sa200f_9 sb200f_9 t200f_9 zd200f_9) = true := by decide +kernel

def plf200 : List (Q × Q × Q) := [
  (⟨57, 64, by decide⟩, qhalf * ⟨7, 8, by decide⟩, qhalf * ⟨67, 64, by decide⟩),
  (⟨59, 64, by decide⟩, qhalf * ⟨53, 64, by decide⟩, qhalf * ⟨63, 64, by decide⟩),
  (⟨61, 64, by decide⟩, qhalf * ⟨25, 32, by decide⟩, qhalf * ⟨15, 16, by decide⟩),
  (⟨63, 64, by decide⟩, qhalf * ⟨3, 4, by decide⟩, qhalf * ⟨7, 8, by decide⟩),
  ((1 : Q), qhalf * ⟨47, 64, by decide⟩, qhalf * ⟨53, 64, by decide⟩),
  (⟨33, 32, by decide⟩, qhalf * ⟨11, 16, by decide⟩, qhalf * ⟨13, 16, by decide⟩),
  (⟨37, 32, by decide⟩, qhalf * ⟨17, 32, by decide⟩, qhalf * ⟨49, 64, by decide⟩),
  (⟨41, 32, by decide⟩, qhalf * ⟨7, 16, by decide⟩, qhalf * ⟨39, 64, by decide⟩),
  (⟨45, 32, by decide⟩, qhalf * ⟨11, 32, by decide⟩, qhalf * ⟨1, 2, by decide⟩),
  (⟨49, 32, by decide⟩, qhalf * ⟨9, 32, by decide⟩, qhalf * ⟨13, 32, by decide⟩),
  (⟨57, 32, by decide⟩, qhalf * ⟨11, 64, by decide⟩, qhalf * ⟨21, 64, by decide⟩),
  (⟨65, 32, by decide⟩, qhalf * ⟨7, 64, by decide⟩, qhalf * ⟨15, 64, by decide⟩),
  (⟨81, 32, by decide⟩, qhalf * ⟨3, 64, by decide⟩, qhalf * ⟨5, 32, by decide⟩),
  (⟨97, 32, by decide⟩, qhalf * (0 : Q), qhalf * ⟨3, 32, by decide⟩),
  (⟨113, 32, by decide⟩, qhalf * ⟨-1, 64, by decide⟩, qhalf * ⟨3, 64, by decide⟩),
  (mq 4, qhalf * ⟨-1, 64, by decide⟩, qhalf * ⟨1, 32, by decide⟩)]

abbrev pxf200 : Q × Q × Q := (⟨55, 64, by decide⟩, qhalf * ⟨59, 64, by decide⟩, qhalf * ⟨9, 8, by decide⟩)

theorem pcokf200 {Bb : Nat} (hb : Q.Le s17 (qr 2 0 * (48 : Q))) (hbB : Q.Le (Q.abs (qr 2 0 * (48 : Q))) (mq Bb)) :
    PcOK (fun t => logAbsU (zfar (200 : Q) (qr 2 0 * (48 : Q)) 200 Bb hb hbB hhH_200) 7 (R.ofQ (qr 2 0) * t)) 4 (qr 17 19) (pxf200 :: plf200) :=
  ⟨by decide, by decide, piece_logbox_far hb hbB hhH_200 qbf200_27 pkf200_27 eaf200_27 ebf200_27,
    ⟨by decide, by decide, piece_logbox_far hb hbB hhH_200 qbf200_28 pkf200_28 eaf200_28 ebf200_28,
    ⟨by decide, by decide, piece_logbox_far hb hbB hhH_200 qbf200_29 pkf200_29 eaf200_29 ebf200_29,
    ⟨by decide, by decide, piece_logbox_far hb hbB hhH_200 qbf200_30 pkf200_30 eaf200_30 ebf200_30,
    ⟨by decide, by decide, piece_logbox_far hb hbB hhH_200 qbf200_31 pkf200_31 eaf200_31 ebf200_31,
    ⟨by decide, by decide, piece_logbox_far hb hbB hhH_200 qbf200_32 pkf200_32 eaf200_32 ebf200_32,
    ⟨by decide, by decide, piece_logbox_far hb hbB hhH_200 qbf200x_0 pkf200x_0 eaf200x_0 ebf200x_0,
    ⟨by decide, by decide, piece_logbox_far hb hbB hhH_200 qbf200f_0 pkf200f_0 eaf200f_0 ebf200f_0,
    ⟨by decide, by decide, piece_logbox_far hb hbB hhH_200 qbf200f_1 pkf200f_1 eaf200f_1 ebf200f_1,
    ⟨by decide, by decide, piece_logbox_far hb hbB hhH_200 qbf200f_2 pkf200f_2 eaf200f_2 ebf200f_2,
    ⟨by decide, by decide, piece_logbox_far hb hbB hhH_200 qbf200f_3 pkf200f_3 eaf200f_3 ebf200f_3,
    ⟨by decide, by decide, piece_logbox_far hb hbB hhH_200 qbf200f_4 pkf200f_4 eaf200f_4 ebf200f_4,
    ⟨by decide, by decide, piece_logbox_far hb hbB hhH_200 qbf200f_5 pkf200f_5 eaf200f_5 ebf200f_5,
    ⟨by decide, by decide, piece_logbox_far hb hbB hhH_200 qbf200f_6 pkf200f_6 eaf200f_6 ebf200f_6,
    ⟨by decide, by decide, piece_logbox_far hb hbB hhH_200 qbf200f_7 pkf200f_7 eaf200f_7 ebf200f_7,
    ⟨by decide, by decide, piece_logbox_far hb hbB hhH_200 qbf200f_8 pkf200f_8 eaf200f_8 ebf200f_8,
    ⟨by decide, by decide, piece_logbox_far hb hbB hhH_200 qbf200f_9 pkf200f_9 eaf200f_9 ebf200f_9,
    trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

/-- **The far part at height `200`**: `|∫_{17/20}^{48} log |ζ(2t + 200i)| dt| ≤ 39/100 + 4/30 + 1/200`. -/
theorem far200 {Bb : Nat} (hb : Q.Le s17 (qr 2 0 * (48 : Q))) (hbB : Q.Le (Q.abs (qr 2 0 * (48 : Q))) (mq Bb)) :
    ∀ {h : R → R} {M : Nat} {ωh : Nat → Nat} (hh : R.UCOn h M ωh) (h1 : Q.Le (Q.abs (qr 17 19)) (mq M))
      (h2 : Q.Le (Q.abs (48 : Q)) (mq M)),
      (∀ q, Q.Le (qr 17 19) q → Q.Le q (48 : Q) →
        R.Eqv (h (R.ofQ q)) (logAbsU (zfar (200 : Q) (qr 2 0 * (48 : Q)) 200 Bb hb hbB hhH_200) 7 (R.ofQ (qr 2 0) * R.ofQ q))) →
      R.Le (R.abs (R.integral hh h1 h2)) (R.ofQ (⟨39, 100, by decide⟩ + (invSucc 29 * Q.abs (mq 8 - mq 4) + invSucc 7999 * Q.abs ((48 : Q) - mq 8)))) :=
  side_far_num hb hbB hhH_200 (by decide) plf200 pxf200 (pcokf200 hb hbB) rfl (by decide +kernel) (by decide +kernel)

end Cx

end TDLean.Constructive
