/-
  TDLean.Constructive.CxFar308 -- **the far part of the side at height `308` by certified quadrature** (W739):
  `|∫_{17/20}^{48} log |ζ(2t + 308i)| dt| ≤ 39/100 + 4/30 + 1/200` (`far308`), the hypothesis `hFT` of
  `turing_certify_wideF` for the edge `x₂ = 48`, as `far100`/`far200` (W694). On `t ∈ [17/20, 4]` (`σ ∈ [1.7, 8]`) the
  `16` certified boxes of `CxZetaSeg308` and `CxZetaSeg308f` give the integral in `[0.1998, 0.3716]`
  (`piece_logbox_far`); beyond, the theoretical pieces of `side_far_num`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxSideFarNum
import TDLean.Constructive.CxSide308
import TDLean.Constructive.CxZetaSeg308P48
import TDLean.Constructive.CxZetaSeg308P49
import TDLean.Constructive.CxZetaSeg308P50
import TDLean.Constructive.CxZetaSeg308P51
import TDLean.Constructive.CxZetaSeg308P52
import TDLean.Constructive.CxZetaSeg308P53
import TDLean.Constructive.CxZetaSeg308fP0
import TDLean.Constructive.CxZetaSeg308fP1
import TDLean.Constructive.CxZetaSeg308fP2
import TDLean.Constructive.CxZetaSeg308fP3
import TDLean.Constructive.CxZetaSeg308fP4
import TDLean.Constructive.CxZetaSeg308fP5
import TDLean.Constructive.CxZetaSeg308fP6
import TDLean.Constructive.CxZetaSeg308fP7
import TDLean.Constructive.CxZetaSeg308fP8
import TDLean.Constructive.CxZetaSeg308fP9

namespace TDLean.Constructive

open Q

namespace Cx

set_option Elab.async false
set_option linter.style.longLine false
set_option maxRecDepth 20000

theorem qbf308_48 {x : R} (h1 : R.Le (R.ofQ sa308_48) x) (h2 : R.Le x (R.ofQ sb308_48)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (308 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (308 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (308 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (308 : Q)⟩ hs hS a) (zdBox2 sa308_48 sb308_48 t308_48 zd308_48) :=
  zseg_box zd308_48 (by have h := zc308_48; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs308_48 h1 h2 hs hS a
theorem eaf308_48 : R.Le (R.exp (R.ofQ ⟨25, 32, by decide⟩)) (R.ofQ ⟨2347295, 1048576, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem ebf308_48 : R.Le (R.ofQ ⟨1373851, 524288, by decide⟩) (R.exp (R.ofQ ⟨63, 64, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pkf308_48 : pcChkF sa308_48 sb308_48 (qr 2 0 * (48 : Q)) ⟨17, 20, by decide⟩ ⟨225, 256, by decide⟩ ⟨404747, 1048576, by decide⟩ ⟨2347295, 1048576, by decide⟩ ⟨1373851, 524288, by decide⟩ (zdBox2 sa308_48 sb308_48 t308_48 zd308_48) = true := by decide +kernel

theorem qbf308_49 {x : R} (h1 : R.Le (R.ofQ sa308_49) x) (h2 : R.Le x (R.ofQ sb308_49)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (308 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (308 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (308 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (308 : Q)⟩ hs hS a) (zdBox2 sa308_49 sb308_49 t308_49 zd308_49) :=
  zseg_box zd308_49 (by have h := zc308_49; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs308_49 h1 h2 hs hS a
theorem eaf308_49 : R.Le (R.exp (R.ofQ ⟨3, 4, by decide⟩)) (R.ofQ ⟨1134307, 524288, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem ebf308_49 : R.Le (R.ofQ ⟨2600909, 1048576, by decide⟩) (R.exp (R.ofQ ⟨15, 16, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pkf308_49 : pcChkF sa308_49 sb308_49 (qr 2 0 * (48 : Q)) ⟨225, 256, by decide⟩ ⟨233, 256, by decide⟩ ⟨363861, 1048576, by decide⟩ ⟨1134307, 524288, by decide⟩ ⟨2600909, 1048576, by decide⟩ (zdBox2 sa308_49 sb308_49 t308_49 zd308_49) = true := by decide +kernel

theorem qbf308_50 {x : R} (h1 : R.Le (R.ofQ sa308_50) x) (h2 : R.Le x (R.ofQ sb308_50)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (308 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (308 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (308 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (308 : Q)⟩ hs hS a) (zdBox2 sa308_50 sb308_50 t308_50 zd308_50) :=
  zseg_box zd308_50 (by have h := zc308_50; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs308_50 h1 h2 hs hS a
theorem eaf308_50 : R.Le (R.exp (R.ofQ ⟨23, 32, by decide⟩)) (R.ofQ ⟨2193701, 1048576, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem ebf308_50 : R.Le (R.ofQ ⟨1235987, 524288, by decide⟩) (R.exp (R.ofQ ⟨7, 8, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pkf308_50 : pcChkF sa308_50 sb308_50 (qr 2 0 * (48 : Q)) ⟨233, 256, by decide⟩ ⟨241, 256, by decide⟩ ⟨328091, 1048576, by decide⟩ ⟨2193701, 1048576, by decide⟩ ⟨1235987, 524288, by decide⟩ (zdBox2 sa308_50 sb308_50 t308_50 zd308_50) = true := by decide +kernel

theorem qbf308_51 {x : R} (h1 : R.Le (R.ofQ sa308_51) x) (h2 : R.Le x (R.ofQ sb308_51)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (308 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (308 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (308 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (308 : Q)⟩ hs hS a) (zdBox2 sa308_51 sb308_51 t308_51 zd308_51) :=
  zseg_box zd308_51 (by have h := zc308_51; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs308_51 h1 h2 hs hS a
theorem eaf308_51 : R.Le (R.exp (R.ofQ ⟨11, 16, by decide⟩)) (R.ofQ ⟨2122859, 1048576, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem ebf308_51 : R.Le (R.ofQ ⟨1178931, 524288, by decide⟩) (R.exp (R.ofQ ⟨53, 64, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pkf308_51 : pcChkF sa308_51 sb308_51 (qr 2 0 * (48 : Q)) ⟨241, 256, by decide⟩ ⟨249, 256, by decide⟩ ⟨296657, 1048576, by decide⟩ ⟨2122859, 1048576, by decide⟩ ⟨1178931, 524288, by decide⟩ (zdBox2 sa308_51 sb308_51 t308_51 zd308_51) = true := by decide +kernel

theorem qbf308_52 {x : R} (h1 : R.Le (R.ofQ sa308_52) x) (h2 : R.Le x (R.ofQ sb308_52)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (308 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (308 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (308 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (308 : Q)⟩ hs hS a) (zdBox2 sa308_52 sb308_52 t308_52 zd308_52) :=
  zseg_box zd308_52 (by have h := zc308_52; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs308_52 h1 h2 hs hS a
theorem eaf308_52 : R.Le (R.exp (R.ofQ ⟨21, 32, by decide⟩)) (R.ofQ ⟨1028095, 524288, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem ebf308_52 : R.Le (R.ofQ ⟨2256207, 1048576, by decide⟩) (R.exp (R.ofQ ⟨51, 64, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pkf308_52 : pcChkF sa308_52 sb308_52 (qr 2 0 * (48 : Q)) ⟨249, 256, by decide⟩ ⟨257, 256, by decide⟩ ⟨268917, 1048576, by decide⟩ ⟨1028095, 524288, by decide⟩ ⟨2256207, 1048576, by decide⟩ (zdBox2 sa308_52 sb308_52 t308_52 zd308_52) = true := by decide +kernel

theorem qbf308_53 {x : R} (h1 : R.Le (R.ofQ sa308_53) x) (h2 : R.Le x (R.ofQ sb308_53)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (308 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (308 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (308 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (308 : Q)⟩ hs hS a) (zdBox2 sa308_53 sb308_53 t308_53 zd308_53) :=
  zseg_box zd308_53 (by have h := zc308_53; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs308_53 h1 h2 hs hS a
theorem eaf308_53 : R.Le (R.exp (R.ofQ ⟨5, 8, by decide⟩)) (R.ofQ ⟨2004359, 1048576, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem ebf308_53 : R.Le (R.ofQ ⟨2162219, 1048576, by decide⟩) (R.exp (R.ofQ ⟨3, 4, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pkf308_53 : pcChkF sa308_53 sb308_53 (qr 2 0 * (48 : Q)) ⟨257, 256, by decide⟩ ⟨33, 32, by decide⟩ ⟨30461, 131072, by decide⟩ ⟨2004359, 1048576, by decide⟩ ⟨2162219, 1048576, by decide⟩ (zdBox2 sa308_53 sb308_53 t308_53 zd308_53) = true := by decide +kernel

theorem qbf308f_0 {x : R} (h1 : R.Le (R.ofQ sa308f_0) x) (h2 : R.Le x (R.ofQ sb308f_0)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (308 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (308 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (308 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (308 : Q)⟩ hs hS a) (zdBox2 sa308f_0 sb308f_0 t308f_0 zd308f_0) :=
  zseg_box zd308f_0 (by have h := zc308f_0; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs308f_0 h1 h2 hs hS a
theorem eaf308f_0 : R.Le (R.exp (R.ofQ ⟨31, 64, by decide⟩)) (R.ofQ ⟨871527, 524288, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem ebf308f_0 : R.Le (R.ofQ ⟨2136285, 1048576, by decide⟩) (R.exp (R.ofQ ⟨47, 64, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pkf308f_0 : pcChkF sa308f_0 sb308f_0 (qr 2 0 * (48 : Q)) ⟨33, 32, by decide⟩ ⟨37, 32, by decide⟩ ⟨58675, 262144, by decide⟩ ⟨871527, 524288, by decide⟩ ⟨2136285, 1048576, by decide⟩ (zdBox2 sa308f_0 sb308f_0 t308f_0 zd308f_0) = true := by decide +kernel

theorem qbf308f_1 {x : R} (h1 : R.Le (R.ofQ sa308f_1) x) (h2 : R.Le x (R.ofQ sb308f_1)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (308 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (308 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (308 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (308 : Q)⟩ hs hS a) (zdBox2 sa308f_1 sb308f_1 t308f_1 zd308f_1) :=
  zseg_box zd308f_1 (by have h := zc308f_1; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs308f_1 h1 h2 hs hS a
theorem eaf308f_1 : R.Le (R.exp (R.ofQ ⟨13, 32, by decide⟩)) (R.ofQ ⟨1605155, 1048576, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem ebf308f_1 : R.Le (R.ofQ ⟨1851659, 1048576, by decide⟩) (R.exp (R.ofQ ⟨19, 32, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pkf308f_1 : pcChkF sa308f_1 sb308f_1 (qr 2 0 * (48 : Q)) ⟨37, 32, by decide⟩ ⟨41, 32, by decide⟩ ⟨162321, 1048576, by decide⟩ ⟨1605155, 1048576, by decide⟩ ⟨1851659, 1048576, by decide⟩ (zdBox2 sa308f_1 sb308f_1 t308f_1 zd308f_1) = true := by decide +kernel

theorem qbf308f_2 {x : R} (h1 : R.Le (R.ofQ sa308f_2) x) (h2 : R.Le x (R.ofQ sb308f_2)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (308 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (308 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (308 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (308 : Q)⟩ hs hS a) (zdBox2 sa308f_2 sb308f_2 t308f_2 zd308f_2) :=
  zseg_box zd308f_2 (by have h := zc308f_2; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs308f_2 h1 h2 hs hS a
theorem eaf308f_2 : R.Le (R.exp (R.ofQ ⟨21, 64, by decide⟩)) (R.ofQ ⟨746679, 524288, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem ebf308f_2 : R.Le (R.ofQ ⟨414539, 262144, by decide⟩) (R.exp (R.ofQ ⟨31, 64, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pkf308f_2 : pcChkF sa308f_2 sb308f_2 (qr 2 0 * (48 : Q)) ⟨41, 32, by decide⟩ ⟨45, 32, by decide⟩ ⟨57769, 524288, by decide⟩ ⟨746679, 524288, by decide⟩ ⟨414539, 262144, by decide⟩ (zdBox2 sa308f_2 sb308f_2 t308f_2 zd308f_2) = true := by decide +kernel

theorem qbf308f_3 {x : R} (h1 : R.Le (R.ofQ sa308f_3) x) (h2 : R.Le x (R.ofQ sb308f_3)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (308 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (308 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (308 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (308 : Q)⟩ hs hS a) (zdBox2 sa308f_3 sb308f_3 t308f_3 zd308f_3) :=
  zseg_box zd308f_3 (by have h := zc308f_3; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs308f_3 h1 h2 hs hS a
theorem eaf308f_3 : R.Le (R.exp (R.ofQ ⟨17, 64, by decide⟩)) (R.ofQ ⟨351229, 262144, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem ebf308f_3 : R.Le (R.ofQ ⟨1520599, 1048576, by decide⟩) (R.exp (R.ofQ ⟨25, 64, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pkf308f_3 : pcChkF sa308f_3 sb308f_3 (qr 2 0 * (48 : Q)) ⟨45, 32, by decide⟩ ⟨49, 32, by decide⟩ ⟨2629, 32768, by decide⟩ ⟨351229, 262144, by decide⟩ ⟨1520599, 1048576, by decide⟩ (zdBox2 sa308f_3 sb308f_3 t308f_3 zd308f_3) = true := by decide +kernel

theorem qbf308f_4 {x : R} (h1 : R.Le (R.ofQ sa308f_4) x) (h2 : R.Le x (R.ofQ sb308f_4)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (308 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (308 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (308 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (308 : Q)⟩ hs hS a) (zdBox2 sa308f_4 sb308f_4 t308f_4 zd308f_4) :=
  zseg_box zd308f_4 (by have h := zc308f_4; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs308f_4 h1 h2 hs hS a
theorem eaf308f_4 : R.Le (R.exp (R.ofQ ⟨11, 64, by decide⟩)) (R.ofQ ⟨319221, 262144, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem ebf308f_4 : R.Le (R.ofQ ⟨1421679, 1048576, by decide⟩) (R.exp (R.ofQ ⟨21, 64, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pkf308f_4 : pcChkF sa308f_4 sb308f_4 (qr 2 0 * (48 : Q)) ⟨49, 32, by decide⟩ ⟨57, 32, by decide⟩ ⟨62919, 1048576, by decide⟩ ⟨319221, 262144, by decide⟩ ⟨1421679, 1048576, by decide⟩ (zdBox2 sa308f_4 sb308f_4 t308f_4 zd308f_4) = true := by decide +kernel

theorem qbf308f_5 {x : R} (h1 : R.Le (R.ofQ sa308f_5) x) (h2 : R.Le x (R.ofQ sb308f_5)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (308 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (308 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (308 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (308 : Q)⟩ hs hS a) (zdBox2 sa308f_5 sb308f_5 t308f_5 zd308f_5) :=
  zseg_box zd308f_5 (by have h := zc308f_5; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs308f_5 h1 h2 hs hS a
theorem eaf308f_5 : R.Le (R.exp (R.ofQ ⟨7, 64, by decide⟩)) (R.ofQ ⟨600583, 524288, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem ebf308f_5 : R.Le (R.ofQ ⟨1285701, 1048576, by decide⟩) (R.exp (R.ofQ ⟨15, 64, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pkf308f_5 : pcChkF sa308f_5 sb308f_5 (qr 2 0 * (48 : Q)) ⟨57, 32, by decide⟩ ⟨65, 32, by decide⟩ ⟨17915, 524288, by decide⟩ ⟨600583, 524288, by decide⟩ ⟨1285701, 1048576, by decide⟩ (zdBox2 sa308f_5 sb308f_5 t308f_5 zd308f_5) = true := by decide +kernel

theorem qbf308f_6 {x : R} (h1 : R.Le (R.ofQ sa308f_6) x) (h2 : R.Le x (R.ofQ sb308f_6)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (308 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (308 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (308 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (308 : Q)⟩ hs hS a) (zdBox2 sa308f_6 sb308f_6 t308f_6 zd308f_6) :=
  zseg_box zd308f_6 (by have h := zc308f_6; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs308f_6 h1 h2 hs hS a
theorem eaf308f_6 : R.Le (R.exp (R.ofQ ⟨3, 64, by decide⟩)) (R.ofQ ⟨69897, 65536, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem ebf308f_6 : R.Le (R.ofQ ⟨602141, 524288, by decide⟩) (R.exp (R.ofQ ⟨5, 32, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pkf308f_6 : pcChkF sa308f_6 sb308f_6 (qr 2 0 * (48 : Q)) ⟨65, 32, by decide⟩ ⟨81, 32, by decide⟩ ⟨5331, 262144, by decide⟩ ⟨69897, 65536, by decide⟩ ⟨602141, 524288, by decide⟩ (zdBox2 sa308f_6 sb308f_6 t308f_6 zd308f_6) = true := by decide +kernel

theorem qbf308f_7 {x : R} (h1 : R.Le (R.ofQ sa308f_7) x) (h2 : R.Le x (R.ofQ sb308f_7)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (308 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (308 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (308 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (308 : Q)⟩ hs hS a) (zdBox2 sa308f_7 sb308f_7 t308f_7 zd308f_7) :=
  zseg_box zd308f_7 (by have h := zc308f_7; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs308f_7 h1 h2 hs hS a
theorem eaf308f_7 : R.Le (R.exp (R.ofQ ⟨1, 64, by decide⟩)) (R.ofQ ⟨541005, 524288, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem ebf308f_7 : R.Le (R.ofQ ⟨1119339, 1048576, by decide⟩) (R.exp (R.ofQ ⟨3, 32, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pkf308f_7 : pcChkF sa308f_7 sb308f_7 (qr 2 0 * (48 : Q)) ⟨81, 32, by decide⟩ ⟨97, 32, by decide⟩ ⟨4073, 524288, by decide⟩ ⟨541005, 524288, by decide⟩ ⟨1119339, 1048576, by decide⟩ (zdBox2 sa308f_7 sb308f_7 t308f_7 zd308f_7) = true := by decide +kernel

theorem qbf308f_8 {x : R} (h1 : R.Le (R.ofQ sa308f_8) x) (h2 : R.Le x (R.ofQ sb308f_8)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (308 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (308 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (308 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (308 : Q)⟩ hs hS a) (zdBox2 sa308f_8 sb308f_8 t308f_8 zd308f_8) :=
  zseg_box zd308f_8 (by have h := zc308f_8; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs308f_8 h1 h2 hs hS a
theorem eaf308f_8 : R.Le (R.exp (R.ofQ ⟨-1, 64, by decide⟩)) (R.ofQ ⟨1064841, 1048576, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem ebf308f_8 : R.Le (R.ofQ ⟨1082153, 1048576, by decide⟩) (R.exp (R.ofQ ⟨1, 16, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pkf308f_8 : pcChkF sa308f_8 sb308f_8 (qr 2 0 * (48 : Q)) ⟨97, 32, by decide⟩ ⟨113, 32, by decide⟩ ⟨421, 131072, by decide⟩ ⟨1064841, 1048576, by decide⟩ ⟨1082153, 1048576, by decide⟩ (zdBox2 sa308f_8 sb308f_8 t308f_8 zd308f_8) = true := by decide +kernel

theorem qbf308f_9 {x : R} (h1 : R.Le (R.ofQ sa308f_9) x) (h2 : R.Le x (R.ofQ sb308f_9)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (308 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (308 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (308 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (308 : Q)⟩ hs hS a) (zdBox2 sa308f_9 sb308f_9 t308f_9 zd308f_9) :=
  zseg_box zd308f_9 (by have h := zc308f_9; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs308f_9 h1 h2 hs hS a
theorem eaf308f_9 : R.Le (R.exp (R.ofQ ⟨-1, 64, by decide⟩)) (R.ofQ ⟨1056571, 1048576, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem ebf308f_9 : R.Le (R.ofQ ⟨532435, 524288, by decide⟩) (R.exp (R.ofQ ⟨1, 32, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pkf308f_9 : pcChkF sa308f_9 sb308f_9 (qr 2 0 * (48 : Q)) ⟨113, 32, by decide⟩ (4 : Q) ⟨1471, 1048576, by decide⟩ ⟨1056571, 1048576, by decide⟩ ⟨532435, 524288, by decide⟩ (zdBox2 sa308f_9 sb308f_9 t308f_9 zd308f_9) = true := by decide +kernel

def plf308 : List (Q × Q × Q) := [
  (⟨233, 256, by decide⟩, qhalf * ⟨3, 4, by decide⟩, qhalf * ⟨15, 16, by decide⟩),
  (⟨241, 256, by decide⟩, qhalf * ⟨23, 32, by decide⟩, qhalf * ⟨7, 8, by decide⟩),
  (⟨249, 256, by decide⟩, qhalf * ⟨11, 16, by decide⟩, qhalf * ⟨53, 64, by decide⟩),
  (⟨257, 256, by decide⟩, qhalf * ⟨21, 32, by decide⟩, qhalf * ⟨51, 64, by decide⟩),
  (⟨33, 32, by decide⟩, qhalf * ⟨5, 8, by decide⟩, qhalf * ⟨3, 4, by decide⟩),
  (⟨37, 32, by decide⟩, qhalf * ⟨31, 64, by decide⟩, qhalf * ⟨47, 64, by decide⟩),
  (⟨41, 32, by decide⟩, qhalf * ⟨13, 32, by decide⟩, qhalf * ⟨19, 32, by decide⟩),
  (⟨45, 32, by decide⟩, qhalf * ⟨21, 64, by decide⟩, qhalf * ⟨31, 64, by decide⟩),
  (⟨49, 32, by decide⟩, qhalf * ⟨17, 64, by decide⟩, qhalf * ⟨25, 64, by decide⟩),
  (⟨57, 32, by decide⟩, qhalf * ⟨11, 64, by decide⟩, qhalf * ⟨21, 64, by decide⟩),
  (⟨65, 32, by decide⟩, qhalf * ⟨7, 64, by decide⟩, qhalf * ⟨15, 64, by decide⟩),
  (⟨81, 32, by decide⟩, qhalf * ⟨3, 64, by decide⟩, qhalf * ⟨5, 32, by decide⟩),
  (⟨97, 32, by decide⟩, qhalf * ⟨1, 64, by decide⟩, qhalf * ⟨3, 32, by decide⟩),
  (⟨113, 32, by decide⟩, qhalf * ⟨-1, 64, by decide⟩, qhalf * ⟨1, 16, by decide⟩),
  (mq 4, qhalf * ⟨-1, 64, by decide⟩, qhalf * ⟨1, 32, by decide⟩)]

abbrev pxf308 : Q × Q × Q := (⟨225, 256, by decide⟩, qhalf * ⟨25, 32, by decide⟩, qhalf * ⟨63, 64, by decide⟩)

theorem pcokf308 {Bb : Nat} (hb : Q.Le s17 (qr 2 0 * (48 : Q))) (hbB : Q.Le (Q.abs (qr 2 0 * (48 : Q))) (mq Bb)) :
    PcOK (fun t => logAbsU (zfar (308 : Q) (qr 2 0 * (48 : Q)) 308 Bb hb hbB hhH_308) 7 (R.ofQ (qr 2 0) * t)) 4 (qr 17 19) (pxf308 :: plf308) :=
  ⟨by decide, by decide, piece_logbox_far hb hbB hhH_308 qbf308_48 pkf308_48 eaf308_48 ebf308_48,
    ⟨by decide, by decide, piece_logbox_far hb hbB hhH_308 qbf308_49 pkf308_49 eaf308_49 ebf308_49,
    ⟨by decide, by decide, piece_logbox_far hb hbB hhH_308 qbf308_50 pkf308_50 eaf308_50 ebf308_50,
    ⟨by decide, by decide, piece_logbox_far hb hbB hhH_308 qbf308_51 pkf308_51 eaf308_51 ebf308_51,
    ⟨by decide, by decide, piece_logbox_far hb hbB hhH_308 qbf308_52 pkf308_52 eaf308_52 ebf308_52,
    ⟨by decide, by decide, piece_logbox_far hb hbB hhH_308 qbf308_53 pkf308_53 eaf308_53 ebf308_53,
    ⟨by decide, by decide, piece_logbox_far hb hbB hhH_308 qbf308f_0 pkf308f_0 eaf308f_0 ebf308f_0,
    ⟨by decide, by decide, piece_logbox_far hb hbB hhH_308 qbf308f_1 pkf308f_1 eaf308f_1 ebf308f_1,
    ⟨by decide, by decide, piece_logbox_far hb hbB hhH_308 qbf308f_2 pkf308f_2 eaf308f_2 ebf308f_2,
    ⟨by decide, by decide, piece_logbox_far hb hbB hhH_308 qbf308f_3 pkf308f_3 eaf308f_3 ebf308f_3,
    ⟨by decide, by decide, piece_logbox_far hb hbB hhH_308 qbf308f_4 pkf308f_4 eaf308f_4 ebf308f_4,
    ⟨by decide, by decide, piece_logbox_far hb hbB hhH_308 qbf308f_5 pkf308f_5 eaf308f_5 ebf308f_5,
    ⟨by decide, by decide, piece_logbox_far hb hbB hhH_308 qbf308f_6 pkf308f_6 eaf308f_6 ebf308f_6,
    ⟨by decide, by decide, piece_logbox_far hb hbB hhH_308 qbf308f_7 pkf308f_7 eaf308f_7 ebf308f_7,
    ⟨by decide, by decide, piece_logbox_far hb hbB hhH_308 qbf308f_8 pkf308f_8 eaf308f_8 ebf308f_8,
    ⟨by decide, by decide, piece_logbox_far hb hbB hhH_308 qbf308f_9 pkf308f_9 eaf308f_9 ebf308f_9,
    trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

/-- **The far part at height `308`**: `|∫_{17/20}^{48} log |ζ(2t + 308i)| dt| ≤ 39/100 + 4/30 + 1/200`. -/
theorem far308 {Bb : Nat} (hb : Q.Le s17 (qr 2 0 * (48 : Q))) (hbB : Q.Le (Q.abs (qr 2 0 * (48 : Q))) (mq Bb)) :
    ∀ {h : R → R} {M : Nat} {ωh : Nat → Nat} (hh : R.UCOn h M ωh) (h1 : Q.Le (Q.abs (qr 17 19)) (mq M))
      (h2 : Q.Le (Q.abs (48 : Q)) (mq M)),
      (∀ q, Q.Le (qr 17 19) q → Q.Le q (48 : Q) →
        R.Eqv (h (R.ofQ q)) (logAbsU (zfar (308 : Q) (qr 2 0 * (48 : Q)) 308 Bb hb hbB hhH_308) 7 (R.ofQ (qr 2 0) * R.ofQ q))) →
      R.Le (R.abs (R.integral hh h1 h2)) (R.ofQ (⟨39, 100, by decide⟩ + (invSucc 29 * Q.abs (mq 8 - mq 4) + invSucc 7999 * Q.abs ((48 : Q) - mq 8)))) :=
  side_far_num hb hbB hhH_308 (by decide) plf308 pxf308 (pcokf308 hb hbB) rfl (by decide +kernel) (by decide +kernel)

end Cx

end TDLean.Constructive
