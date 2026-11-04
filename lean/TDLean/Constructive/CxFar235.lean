/-
  TDLean.Constructive.CxFar235 -- **the far part of the side at height `235` by certified quadrature** (W700):
  `|∫_{17/20}^{48} log |ζ(2t + 235i)| dt| ≤ 37/100 + 4/30 + 1/200` (`far235`), the hypothesis `hFT` of
  `turing_certify_wideF` for the edge `x₂ = 48`, as `far100`/`far200` (W694). On `t ∈ [17/20, 4]` (`σ ∈ [1.7, 8]`) the
  `17` certified boxes of `CxZetaSeg235` and `CxZetaSeg235f` give the integral in `[0.1973, 0.3571]`
  (`piece_logbox_far`); beyond, the theoretical pieces of `side_far_num`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxSideFarNum
import TDLean.Constructive.CxSide235
import TDLean.Constructive.CxZetaSeg235P27
import TDLean.Constructive.CxZetaSeg235P28
import TDLean.Constructive.CxZetaSeg235P29
import TDLean.Constructive.CxZetaSeg235P30
import TDLean.Constructive.CxZetaSeg235P31
import TDLean.Constructive.CxZetaSeg235P32
import TDLean.Constructive.CxZetaSeg235P33
import TDLean.Constructive.CxZetaSeg235fP0
import TDLean.Constructive.CxZetaSeg235fP1
import TDLean.Constructive.CxZetaSeg235fP2
import TDLean.Constructive.CxZetaSeg235fP3
import TDLean.Constructive.CxZetaSeg235fP4
import TDLean.Constructive.CxZetaSeg235fP5
import TDLean.Constructive.CxZetaSeg235fP6
import TDLean.Constructive.CxZetaSeg235fP7
import TDLean.Constructive.CxZetaSeg235fP8
import TDLean.Constructive.CxZetaSeg235fP9

namespace TDLean.Constructive

open Q

namespace Cx

set_option Elab.async false
set_option linter.style.longLine false
set_option maxRecDepth 20000

theorem qbf235_27 {x : R} (h1 : R.Le (R.ofQ sa235_27) x) (h2 : R.Le x (R.ofQ sb235_27)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (235 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (235 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (235 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (235 : Q)⟩ hs hS a) (zdBox2 sa235_27 sb235_27 t235_27 zd235_27) :=
  zseg_box zd235_27 (by have h := zc235_27; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs235_27 h1 h2 hs hS a
theorem eaf235_27 : R.Le (R.exp (R.ofQ ⟨57, 64, by decide⟩)) (R.ofQ ⟨2623849, 1048576, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem ebf235_27 : R.Le (R.ofQ ⟨91647, 32768, by decide⟩) (R.exp (R.ofQ ⟨67, 64, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pkf235_27 : pcChkF sa235_27 sb235_27 (qr 2 0 * (48 : Q)) ⟨17, 20, by decide⟩ ⟨55, 64, by decide⟩ ⟨186797, 1048576, by decide⟩ ⟨2623849, 1048576, by decide⟩ ⟨91647, 32768, by decide⟩ (zdBox2 sa235_27 sb235_27 t235_27 zd235_27) = true := by decide +kernel

theorem qbf235_28 {x : R} (h1 : R.Le (R.ofQ sa235_28) x) (h2 : R.Le x (R.ofQ sb235_28)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (235 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (235 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (235 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (235 : Q)⟩ hs hS a) (zdBox2 sa235_28 sb235_28 t235_28 zd235_28) :=
  zseg_box zd235_28 (by have h := zc235_28; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs235_28 h1 h2 hs hS a
theorem eaf235_28 : R.Le (R.exp (R.ofQ ⟨27, 32, by decide⟩)) (R.ofQ ⟨1247217, 524288, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem ebf235_28 : R.Le (R.ofQ ⟨2750199, 1048576, by decide⟩) (R.exp (R.ofQ ⟨63, 64, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pkf235_28 : pcChkF sa235_28 sb235_28 (qr 2 0 * (48 : Q)) ⟨55, 64, by decide⟩ ⟨57, 64, by decide⟩ ⟨85223, 524288, by decide⟩ ⟨1247217, 524288, by decide⟩ ⟨2750199, 1048576, by decide⟩ (zdBox2 sa235_28 sb235_28 t235_28 zd235_28) = true := by decide +kernel

theorem qbf235_29 {x : R} (h1 : R.Le (R.ofQ sa235_29) x) (h2 : R.Le x (R.ofQ sb235_29)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (235 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (235 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (235 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (235 : Q)⟩ hs hS a) (zdBox2 sa235_29 sb235_29 t235_29 zd235_29) :=
  zseg_box zd235_29 (by have h := zc235_29; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs235_29 h1 h2 hs hS a
theorem eaf235_29 : R.Le (R.exp (R.ofQ ⟨51, 64, by decide⟩)) (R.ofQ ⟨2378023, 1048576, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem ebf235_29 : R.Le (R.ofQ ⟨1296123, 524288, by decide⟩) (R.exp (R.ofQ ⟨59, 64, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pkf235_29 : pcChkF sa235_29 sb235_29 (qr 2 0 * (48 : Q)) ⟨57, 64, by decide⟩ ⟨59, 64, by decide⟩ ⟨156395, 1048576, by decide⟩ ⟨2378023, 1048576, by decide⟩ ⟨1296123, 524288, by decide⟩ (zdBox2 sa235_29 sb235_29 t235_29 zd235_29) = true := by decide +kernel

theorem qbf235_30 {x : R} (h1 : R.Le (R.ofQ sa235_30) x) (h2 : R.Le x (R.ofQ sb235_30)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (235 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (235 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (235 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (235 : Q)⟩ hs hS a) (zdBox2 sa235_30 sb235_30 t235_30 zd235_30) :=
  zseg_box zd235_30 (by have h := zc235_30; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs235_30 h1 h2 hs hS a
theorem eaf235_30 : R.Le (R.exp (R.ofQ ⟨3, 4, by decide⟩)) (R.ofQ ⟨2273197, 1048576, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem ebf235_30 : R.Le (R.ofQ ⟨2454523, 1048576, by decide⟩) (R.exp (R.ofQ ⟨7, 8, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pkf235_30 : pcChkF sa235_30 sb235_30 (qr 2 0 * (48 : Q)) ⟨59, 64, by decide⟩ ⟨61, 64, by decide⟩ ⟨72109, 524288, by decide⟩ ⟨2273197, 1048576, by decide⟩ ⟨2454523, 1048576, by decide⟩ (zdBox2 sa235_30 sb235_30 t235_30 zd235_30) = true := by decide +kernel

theorem qbf235_31 {x : R} (h1 : R.Le (R.ofQ sa235_31) x) (h2 : R.Le x (R.ofQ sb235_31)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (235 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (235 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (235 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (235 : Q)⟩ hs hS a) (zdBox2 sa235_31 sb235_31 t235_31 zd235_31) :=
  zseg_box zd235_31 (by have h := zc235_31; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs235_31 h1 h2 hs hS a
theorem eaf235_31 : R.Le (R.exp (R.ofQ ⟨45, 64, by decide⟩)) (R.ofQ ⟨2178659, 1048576, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem ebf235_31 : R.Le (R.ofQ ⟨2333635, 1048576, by decide⟩) (R.exp (R.ofQ ⟨53, 64, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pkf235_31 : pcChkF sa235_31 sb235_31 (qr 2 0 * (48 : Q)) ⟨61, 64, by decide⟩ ⟨63, 64, by decide⟩ ⟨66791, 524288, by decide⟩ ⟨2178659, 1048576, by decide⟩ ⟨2333635, 1048576, by decide⟩ (zdBox2 sa235_31 sb235_31 t235_31 zd235_31) = true := by decide +kernel

theorem qbf235_32 {x : R} (h1 : R.Le (R.ofQ sa235_32) x) (h2 : R.Le x (R.ofQ sb235_32)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (235 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (235 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (235 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (235 : Q)⟩ hs hS a) (zdBox2 sa235_32 sb235_32 t235_32 zd235_32) :=
  zseg_box zd235_32 (by have h := zc235_32; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs235_32 h1 h2 hs hS a
theorem eaf235_32 : R.Le (R.exp (R.ofQ ⟨43, 64, by decide⟩)) (R.ofQ ⟨2093249, 1048576, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem ebf235_32 : R.Le (R.ofQ ⟨556721, 262144, by decide⟩) (R.exp (R.ofQ ⟨25, 32, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pkf235_32 : pcChkF sa235_32 sb235_32 (qr 2 0 * (48 : Q)) ⟨63, 64, by decide⟩ ⟨65, 64, by decide⟩ ⟨31055, 262144, by decide⟩ ⟨2093249, 1048576, by decide⟩ ⟨556721, 262144, by decide⟩ (zdBox2 sa235_32 sb235_32 t235_32 zd235_32) = true := by decide +kernel

theorem qbf235_33 {x : R} (h1 : R.Le (R.ofQ sa235_33) x) (h2 : R.Le x (R.ofQ sb235_33)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (235 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (235 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (235 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (235 : Q)⟩ hs hS a) (zdBox2 sa235_33 sb235_33 t235_33 zd235_33) :=
  zseg_box zd235_33 (by have h := zc235_33; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs235_33 h1 h2 hs hS a
theorem eaf235_33 : R.Le (R.exp (R.ofQ ⟨21, 32, by decide⟩)) (R.ofQ ⟨2059987, 1048576, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem ebf235_33 : R.Le (R.ofQ ⟨2125545, 1048576, by decide⟩) (R.exp (R.ofQ ⟨47, 64, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pkf235_33 : pcChkF sa235_33 sb235_33 (qr 2 0 * (48 : Q)) ⟨65, 64, by decide⟩ ⟨33, 32, by decide⟩ ⟨109025, 1048576, by decide⟩ ⟨2059987, 1048576, by decide⟩ ⟨2125545, 1048576, by decide⟩ (zdBox2 sa235_33 sb235_33 t235_33 zd235_33) = true := by decide +kernel

theorem qbf235f_0 {x : R} (h1 : R.Le (R.ofQ sa235f_0) x) (h2 : R.Le x (R.ofQ sb235f_0)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (235 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (235 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (235 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (235 : Q)⟩ hs hS a) (zdBox2 sa235f_0 sb235f_0 t235f_0 zd235f_0) :=
  zseg_box zd235f_0 (by have h := zc235f_0; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs235f_0 h1 h2 hs hS a
theorem eaf235f_0 : R.Le (R.exp (R.ofQ ⟨1, 2, by decide⟩)) (R.ofQ ⟨887555, 524288, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem ebf235f_0 : R.Le (R.ofQ ⟨2113681, 1048576, by decide⟩) (R.exp (R.ofQ ⟨23, 32, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pkf235f_0 : pcChkF sa235f_0 sb235f_0 (qr 2 0 * (48 : Q)) ⟨33, 32, by decide⟩ ⟨37, 32, by decide⟩ ⟨71565, 524288, by decide⟩ ⟨887555, 524288, by decide⟩ ⟨2113681, 1048576, by decide⟩ (zdBox2 sa235f_0 sb235f_0 t235f_0 zd235f_0) = true := by decide +kernel

theorem qbf235f_1 {x : R} (h1 : R.Le (R.ofQ sa235f_1) x) (h2 : R.Le x (R.ofQ sb235f_1)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (235 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (235 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (235 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (235 : Q)⟩ hs hS a) (zdBox2 sa235f_1 sb235f_1 t235f_1 zd235f_1) :=
  zseg_box zd235f_1 (by have h := zc235f_1; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs235f_1 h1 h2 hs hS a
theorem eaf235f_1 : R.Le (R.exp (R.ofQ ⟨13, 32, by decide⟩)) (R.ofQ ⟨804757, 524288, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem ebf235f_1 : R.Le (R.ofQ ⟨912115, 524288, by decide⟩) (R.exp (R.ofQ ⟨37, 64, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pkf235f_1 : pcChkF sa235f_1 sb235f_1 (qr 2 0 * (48 : Q)) ⟨37, 32, by decide⟩ ⟨41, 32, by decide⟩ ⟨53697, 524288, by decide⟩ ⟨804757, 524288, by decide⟩ ⟨912115, 524288, by decide⟩ (zdBox2 sa235f_1 sb235f_1 t235f_1 zd235f_1) = true := by decide +kernel

theorem qbf235f_2 {x : R} (h1 : R.Le (R.ofQ sa235f_2) x) (h2 : R.Le x (R.ofQ sb235f_2)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (235 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (235 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (235 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (235 : Q)⟩ hs hS a) (zdBox2 sa235f_2 sb235f_2 t235f_2 zd235f_2) :=
  zseg_box zd235f_2 (by have h := zc235f_2; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs235f_2 h1 h2 hs hS a
theorem eaf235f_2 : R.Le (R.exp (R.ofQ ⟨21, 64, by decide⟩)) (R.ofQ ⟨1486037, 1048576, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem ebf235f_2 : R.Le (R.ofQ ⟨815843, 524288, by decide⟩) (R.exp (R.ofQ ⟨15, 32, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pkf235f_2 : pcChkF sa235f_2 sb235f_2 (qr 2 0 * (48 : Q)) ⟨41, 32, by decide⟩ ⟨45, 32, by decide⟩ ⟨1309, 16384, by decide⟩ ⟨1486037, 1048576, by decide⟩ ⟨815843, 524288, by decide⟩ (zdBox2 sa235f_2 sb235f_2 t235f_2 zd235f_2) = true := by decide +kernel

theorem qbf235f_3 {x : R} (h1 : R.Le (R.ofQ sa235f_3) x) (h2 : R.Le x (R.ofQ sb235f_3)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (235 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (235 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (235 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (235 : Q)⟩ hs hS a) (zdBox2 sa235f_3 sb235f_3 t235f_3 zd235f_3) :=
  zseg_box zd235f_3 (by have h := zc235f_3; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs235f_3 h1 h2 hs hS a
theorem eaf235f_3 : R.Le (R.exp (R.ofQ ⟨17, 64, by decide⟩)) (R.ofQ ⟨696657, 524288, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem ebf235f_3 : R.Le (R.ofQ ⟨748535, 524288, by decide⟩) (R.exp (R.ofQ ⟨3, 8, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pkf235f_3 : pcChkF sa235f_3 sb235f_3 (qr 2 0 * (48 : Q)) ⟨45, 32, by decide⟩ ⟨49, 32, by decide⟩ ⟨33563, 524288, by decide⟩ ⟨696657, 524288, by decide⟩ ⟨748535, 524288, by decide⟩ (zdBox2 sa235f_3 sb235f_3 t235f_3 zd235f_3) = true := by decide +kernel

theorem qbf235f_4 {x : R} (h1 : R.Le (R.ofQ sa235f_4) x) (h2 : R.Le x (R.ofQ sb235f_4)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (235 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (235 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (235 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (235 : Q)⟩ hs hS a) (zdBox2 sa235f_4 sb235f_4 t235f_4 zd235f_4) :=
  zseg_box zd235f_4 (by have h := zc235f_4; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs235f_4 h1 h2 hs hS a
theorem eaf235f_4 : R.Le (R.exp (R.ofQ ⟨11, 64, by decide⟩)) (R.ofQ ⟨633811, 524288, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem ebf235f_4 : R.Le (R.ofQ ⟨1400369, 1048576, by decide⟩) (R.exp (R.ofQ ⟨5, 16, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pkf235f_4 : pcChkF sa235f_4 sb235f_4 (qr 2 0 * (48 : Q)) ⟨49, 32, by decide⟩ ⟨57, 32, by decide⟩ ⟨15141, 262144, by decide⟩ ⟨633811, 524288, by decide⟩ ⟨1400369, 1048576, by decide⟩ (zdBox2 sa235f_4 sb235f_4 t235f_4 zd235f_4) = true := by decide +kernel

theorem qbf235f_5 {x : R} (h1 : R.Le (R.ofQ sa235f_5) x) (h2 : R.Le x (R.ofQ sb235f_5)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (235 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (235 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (235 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (235 : Q)⟩ hs hS a) (zdBox2 sa235f_5 sb235f_5 t235f_5 zd235f_5) :=
  zseg_box zd235f_5 (by have h := zc235f_5; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs235f_5 h1 h2 hs hS a
theorem eaf235f_5 : R.Le (R.exp (R.ofQ ⟨7, 64, by decide⟩)) (R.ofQ ⟨1192523, 1048576, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem ebf235f_5 : R.Le (R.ofQ ⟨635475, 524288, by decide⟩) (R.exp (R.ofQ ⟨7, 32, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pkf235f_5 : pcChkF sa235f_5 sb235f_5 (qr 2 0 * (48 : Q)) ⟨57, 32, by decide⟩ ⟨65, 32, by decide⟩ ⟨40553, 1048576, by decide⟩ ⟨1192523, 1048576, by decide⟩ ⟨635475, 524288, by decide⟩ (zdBox2 sa235f_5 sb235f_5 t235f_5 zd235f_5) = true := by decide +kernel

theorem qbf235f_6 {x : R} (h1 : R.Le (R.ofQ sa235f_6) x) (h2 : R.Le x (R.ofQ sb235f_6)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (235 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (235 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (235 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (235 : Q)⟩ hs hS a) (zdBox2 sa235f_6 sb235f_6 t235f_6 zd235f_6) :=
  zseg_box zd235f_6 (by have h := zc235f_6; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs235f_6 h1 h2 hs hS a
theorem eaf235f_6 : R.Le (R.exp (R.ofQ ⟨1, 32, by decide⟩)) (R.ofQ ⟨278437, 262144, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem ebf235f_6 : R.Le (R.ofQ ⟨596943, 524288, by decide⟩) (R.exp (R.ofQ ⟨5, 32, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pkf235f_6 : pcChkF sa235f_6 sb235f_6 (qr 2 0 * (48 : Q)) ⟨65, 32, by decide⟩ ⟨81, 32, by decide⟩ ⟨3743, 131072, by decide⟩ ⟨278437, 262144, by decide⟩ ⟨596943, 524288, by decide⟩ (zdBox2 sa235f_6 sb235f_6 t235f_6 zd235f_6) = true := by decide +kernel

theorem qbf235f_7 {x : R} (h1 : R.Le (R.ofQ sa235f_7) x) (h2 : R.Le x (R.ofQ sb235f_7)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (235 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (235 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (235 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (235 : Q)⟩ hs hS a) (zdBox2 sa235f_7 sb235f_7 t235f_7 zd235f_7) :=
  zseg_box zd235f_7 (by have h := zc235f_7; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs235f_7 h1 h2 hs hS a
theorem eaf235f_7 : R.Le (R.exp (R.ofQ (0 : Q))) (R.ofQ ⟨1079355, 1048576, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem ebf235f_7 : R.Le (R.ofQ ⟨557047, 524288, by decide⟩) (R.exp (R.ofQ ⟨5, 64, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pkf235f_7 : pcChkF sa235f_7 sb235f_7 (qr 2 0 * (48 : Q)) ⟨81, 32, by decide⟩ ⟨97, 32, by decide⟩ ⟨14389, 1048576, by decide⟩ ⟨1079355, 1048576, by decide⟩ ⟨557047, 524288, by decide⟩ (zdBox2 sa235f_7 sb235f_7 t235f_7 zd235f_7) = true := by decide +kernel

theorem qbf235f_8 {x : R} (h1 : R.Le (R.ofQ sa235f_8) x) (h2 : R.Le x (R.ofQ sb235f_8)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (235 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (235 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (235 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (235 : Q)⟩ hs hS a) (zdBox2 sa235f_8 sb235f_8 t235f_8 zd235f_8) :=
  zseg_box zd235f_8 (by have h := zc235f_8; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs235f_8 h1 h2 hs hS a
theorem eaf235f_8 : R.Le (R.exp (R.ofQ ⟨-1, 64, by decide⟩)) (R.ofQ ⟨531717, 524288, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem ebf235f_8 : R.Le (R.ofQ ⟨539717, 524288, by decide⟩) (R.exp (R.ofQ ⟨3, 64, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pkf235f_8 : pcChkF sa235f_8 sb235f_8 (qr 2 0 * (48 : Q)) ⟨97, 32, by decide⟩ ⟨113, 32, by decide⟩ ⟨1777, 262144, by decide⟩ ⟨531717, 524288, by decide⟩ ⟨539717, 524288, by decide⟩ (zdBox2 sa235f_8 sb235f_8 t235f_8 zd235f_8) = true := by decide +kernel

theorem qbf235f_9 {x : R} (h1 : R.Le (R.ofQ sa235f_9) x) (h2 : R.Le x (R.ofQ sb235f_9)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (235 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (235 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (235 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (235 : Q)⟩ hs hS a) (zdBox2 sa235f_9 sb235f_9 t235f_9 zd235f_9) :=
  zseg_box zd235f_9 (by have h := zc235f_9; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs235f_9 h1 h2 hs hS a
theorem eaf235f_9 : R.Le (R.exp (R.ofQ ⟨-1, 64, by decide⟩)) (R.ofQ ⟨1055843, 1048576, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem ebf235f_9 : R.Le (R.ofQ ⟨531729, 524288, by decide⟩) (R.exp (R.ofQ ⟨1, 32, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pkf235f_9 : pcChkF sa235f_9 sb235f_9 (qr 2 0 * (48 : Q)) ⟨113, 32, by decide⟩ (4 : Q) ⟨1773, 524288, by decide⟩ ⟨1055843, 1048576, by decide⟩ ⟨531729, 524288, by decide⟩ (zdBox2 sa235f_9 sb235f_9 t235f_9 zd235f_9) = true := by decide +kernel

def plf235 : List (Q × Q × Q) := [
  (⟨57, 64, by decide⟩, qhalf * ⟨27, 32, by decide⟩, qhalf * ⟨63, 64, by decide⟩),
  (⟨59, 64, by decide⟩, qhalf * ⟨51, 64, by decide⟩, qhalf * ⟨59, 64, by decide⟩),
  (⟨61, 64, by decide⟩, qhalf * ⟨3, 4, by decide⟩, qhalf * ⟨7, 8, by decide⟩),
  (⟨63, 64, by decide⟩, qhalf * ⟨45, 64, by decide⟩, qhalf * ⟨53, 64, by decide⟩),
  (⟨65, 64, by decide⟩, qhalf * ⟨43, 64, by decide⟩, qhalf * ⟨25, 32, by decide⟩),
  (⟨33, 32, by decide⟩, qhalf * ⟨21, 32, by decide⟩, qhalf * ⟨47, 64, by decide⟩),
  (⟨37, 32, by decide⟩, qhalf * ⟨1, 2, by decide⟩, qhalf * ⟨23, 32, by decide⟩),
  (⟨41, 32, by decide⟩, qhalf * ⟨13, 32, by decide⟩, qhalf * ⟨37, 64, by decide⟩),
  (⟨45, 32, by decide⟩, qhalf * ⟨21, 64, by decide⟩, qhalf * ⟨15, 32, by decide⟩),
  (⟨49, 32, by decide⟩, qhalf * ⟨17, 64, by decide⟩, qhalf * ⟨3, 8, by decide⟩),
  (⟨57, 32, by decide⟩, qhalf * ⟨11, 64, by decide⟩, qhalf * ⟨5, 16, by decide⟩),
  (⟨65, 32, by decide⟩, qhalf * ⟨7, 64, by decide⟩, qhalf * ⟨7, 32, by decide⟩),
  (⟨81, 32, by decide⟩, qhalf * ⟨1, 32, by decide⟩, qhalf * ⟨5, 32, by decide⟩),
  (⟨97, 32, by decide⟩, qhalf * (0 : Q), qhalf * ⟨5, 64, by decide⟩),
  (⟨113, 32, by decide⟩, qhalf * ⟨-1, 64, by decide⟩, qhalf * ⟨3, 64, by decide⟩),
  (mq 4, qhalf * ⟨-1, 64, by decide⟩, qhalf * ⟨1, 32, by decide⟩)]

abbrev pxf235 : Q × Q × Q := (⟨55, 64, by decide⟩, qhalf * ⟨57, 64, by decide⟩, qhalf * ⟨67, 64, by decide⟩)

theorem pcokf235 {Bb : Nat} (hb : Q.Le s17 (qr 2 0 * (48 : Q))) (hbB : Q.Le (Q.abs (qr 2 0 * (48 : Q))) (mq Bb)) :
    PcOK (fun t => logAbsU (zfar (235 : Q) (qr 2 0 * (48 : Q)) 235 Bb hb hbB hhH_235) 7 (R.ofQ (qr 2 0) * t)) 4 (qr 17 19) (pxf235 :: plf235) :=
  ⟨by decide, by decide, piece_logbox_far hb hbB hhH_235 qbf235_27 pkf235_27 eaf235_27 ebf235_27,
    ⟨by decide, by decide, piece_logbox_far hb hbB hhH_235 qbf235_28 pkf235_28 eaf235_28 ebf235_28,
    ⟨by decide, by decide, piece_logbox_far hb hbB hhH_235 qbf235_29 pkf235_29 eaf235_29 ebf235_29,
    ⟨by decide, by decide, piece_logbox_far hb hbB hhH_235 qbf235_30 pkf235_30 eaf235_30 ebf235_30,
    ⟨by decide, by decide, piece_logbox_far hb hbB hhH_235 qbf235_31 pkf235_31 eaf235_31 ebf235_31,
    ⟨by decide, by decide, piece_logbox_far hb hbB hhH_235 qbf235_32 pkf235_32 eaf235_32 ebf235_32,
    ⟨by decide, by decide, piece_logbox_far hb hbB hhH_235 qbf235_33 pkf235_33 eaf235_33 ebf235_33,
    ⟨by decide, by decide, piece_logbox_far hb hbB hhH_235 qbf235f_0 pkf235f_0 eaf235f_0 ebf235f_0,
    ⟨by decide, by decide, piece_logbox_far hb hbB hhH_235 qbf235f_1 pkf235f_1 eaf235f_1 ebf235f_1,
    ⟨by decide, by decide, piece_logbox_far hb hbB hhH_235 qbf235f_2 pkf235f_2 eaf235f_2 ebf235f_2,
    ⟨by decide, by decide, piece_logbox_far hb hbB hhH_235 qbf235f_3 pkf235f_3 eaf235f_3 ebf235f_3,
    ⟨by decide, by decide, piece_logbox_far hb hbB hhH_235 qbf235f_4 pkf235f_4 eaf235f_4 ebf235f_4,
    ⟨by decide, by decide, piece_logbox_far hb hbB hhH_235 qbf235f_5 pkf235f_5 eaf235f_5 ebf235f_5,
    ⟨by decide, by decide, piece_logbox_far hb hbB hhH_235 qbf235f_6 pkf235f_6 eaf235f_6 ebf235f_6,
    ⟨by decide, by decide, piece_logbox_far hb hbB hhH_235 qbf235f_7 pkf235f_7 eaf235f_7 ebf235f_7,
    ⟨by decide, by decide, piece_logbox_far hb hbB hhH_235 qbf235f_8 pkf235f_8 eaf235f_8 ebf235f_8,
    ⟨by decide, by decide, piece_logbox_far hb hbB hhH_235 qbf235f_9 pkf235f_9 eaf235f_9 ebf235f_9,
    trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

/-- **The far part at height `235`**: `|∫_{17/20}^{48} log |ζ(2t + 235i)| dt| ≤ 37/100 + 4/30 + 1/200`. -/
theorem far235 {Bb : Nat} (hb : Q.Le s17 (qr 2 0 * (48 : Q))) (hbB : Q.Le (Q.abs (qr 2 0 * (48 : Q))) (mq Bb)) :
    ∀ {h : R → R} {M : Nat} {ωh : Nat → Nat} (hh : R.UCOn h M ωh) (h1 : Q.Le (Q.abs (qr 17 19)) (mq M))
      (h2 : Q.Le (Q.abs (48 : Q)) (mq M)),
      (∀ q, Q.Le (qr 17 19) q → Q.Le q (48 : Q) →
        R.Eqv (h (R.ofQ q)) (logAbsU (zfar (235 : Q) (qr 2 0 * (48 : Q)) 235 Bb hb hbB hhH_235) 7 (R.ofQ (qr 2 0) * R.ofQ q))) →
      R.Le (R.abs (R.integral hh h1 h2)) (R.ofQ (⟨37, 100, by decide⟩ + (invSucc 29 * Q.abs (mq 8 - mq 4) + invSucc 7999 * Q.abs ((48 : Q) - mq 8)))) :=
  side_far_num hb hbB hhH_235 (by decide) plf235 pxf235 (pcokf235 hb hbB) rfl (by decide +kernel) (by decide +kernel)

end Cx

end TDLean.Constructive
