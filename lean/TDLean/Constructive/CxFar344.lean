/-
  TDLean.Constructive.CxFar344 -- **the far part of the side at height `344` by certified quadrature** (W739):
  `|∫_{17/20}^{48} log |ζ(2t + 344i)| dt| ≤ 37/100 + 4/30 + 1/200` (`far344`), the hypothesis `hFT` of
  `turing_certify_wideF` for the edge `x₂ = 48`, as `far100`/`far200` (W694). On `t ∈ [17/20, 4]` (`σ ∈ [1.7, 8]`) the
  `16` certified boxes of `CxZetaSeg344` and `CxZetaSeg344f` give the integral in `[0.1863, 0.3509]`
  (`piece_logbox_far`); beyond, the theoretical pieces of `side_far_num`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxSideFarNum
import TDLean.Constructive.CxSide344
import TDLean.Constructive.CxZetaSeg344P46
import TDLean.Constructive.CxZetaSeg344P47
import TDLean.Constructive.CxZetaSeg344P48
import TDLean.Constructive.CxZetaSeg344P49
import TDLean.Constructive.CxZetaSeg344P50
import TDLean.Constructive.CxZetaSeg344P51
import TDLean.Constructive.CxZetaSeg344fP0
import TDLean.Constructive.CxZetaSeg344fP1
import TDLean.Constructive.CxZetaSeg344fP2
import TDLean.Constructive.CxZetaSeg344fP3
import TDLean.Constructive.CxZetaSeg344fP4
import TDLean.Constructive.CxZetaSeg344fP5
import TDLean.Constructive.CxZetaSeg344fP6
import TDLean.Constructive.CxZetaSeg344fP7
import TDLean.Constructive.CxZetaSeg344fP8
import TDLean.Constructive.CxZetaSeg344fP9

namespace TDLean.Constructive

open Q

namespace Cx

set_option Elab.async false
set_option linter.style.longLine false
set_option maxRecDepth 20000

theorem qbf344_46 {x : R} (h1 : R.Le (R.ofQ sa344_46) x) (h2 : R.Le x (R.ofQ sb344_46)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (344 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (344 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (344 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (344 : Q)⟩ hs hS a) (zdBox2 sa344_46 sb344_46 t344_46 zd344_46) :=
  zseg_box zd344_46 (by have h := zc344_46; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs344_46 h1 h2 hs hS a
theorem eaf344_46 : R.Le (R.exp (R.ofQ ⟨49, 64, by decide⟩)) (R.ofQ ⟨2315213, 1048576, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem ebf344_46 : R.Le (R.ofQ ⟨1294859, 524288, by decide⟩) (R.exp (R.ofQ ⟨59, 64, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pkf344_46 : pcChkF sa344_46 sb344_46 (qr 2 0 * (48 : Q)) ⟨17, 20, by decide⟩ ⟨7, 8, by decide⟩ ⟨8985, 65536, by decide⟩ ⟨2315213, 1048576, by decide⟩ ⟨1294859, 524288, by decide⟩ (zdBox2 sa344_46 sb344_46 t344_46 zd344_46) = true := by decide +kernel

theorem qbf344_47 {x : R} (h1 : R.Le (R.ofQ sa344_47) x) (h2 : R.Le x (R.ofQ sb344_47)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (344 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (344 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (344 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (344 : Q)⟩ hs hS a) (zdBox2 sa344_47 sb344_47 t344_47 zd344_47) :=
  zseg_box zd344_47 (by have h := zc344_47; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs344_47 h1 h2 hs hS a
theorem eaf344_47 : R.Le (R.exp (R.ofQ ⟨47, 64, by decide⟩)) (R.ofQ ⟨139717, 65536, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem ebf344_47 : R.Le (R.ofQ ⟨2463035, 1048576, by decide⟩) (R.exp (R.ofQ ⟨7, 8, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pkf344_47 : pcChkF sa344_47 sb344_47 (qr 2 0 * (48 : Q)) ⟨7, 8, by decide⟩ ⟨29, 32, by decide⟩ ⟨15021, 131072, by decide⟩ ⟨139717, 65536, by decide⟩ ⟨2463035, 1048576, by decide⟩ (zdBox2 sa344_47 sb344_47 t344_47 zd344_47) = true := by decide +kernel

theorem qbf344_48 {x : R} (h1 : R.Le (R.ofQ sa344_48) x) (h2 : R.Le x (R.ofQ sb344_48)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (344 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (344 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (344 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (344 : Q)⟩ hs hS a) (zdBox2 sa344_48 sb344_48 t344_48 zd344_48) :=
  zseg_box zd344_48 (by have h := zc344_48; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs344_48 h1 h2 hs hS a
theorem eaf344_48 : R.Le (R.exp (R.ofQ ⟨45, 64, by decide⟩)) (R.ofQ ⟨135011, 65536, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem ebf344_48 : R.Le (R.ofQ ⟨2351055, 1048576, by decide⟩) (R.exp (R.ofQ ⟨53, 64, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pkf344_48 : pcChkF sa344_48 sb344_48 (qr 2 0 * (48 : Q)) ⟨29, 32, by decide⟩ ⟨15, 16, by decide⟩ ⟨50187, 524288, by decide⟩ ⟨135011, 65536, by decide⟩ ⟨2351055, 1048576, by decide⟩ (zdBox2 sa344_48 sb344_48 t344_48 zd344_48) = true := by decide +kernel

theorem qbf344_49 {x : R} (h1 : R.Le (R.ofQ sa344_49) x) (h2 : R.Le x (R.ofQ sb344_49)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (344 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (344 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (344 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (344 : Q)⟩ hs hS a) (zdBox2 sa344_49 sb344_49 t344_49 zd344_49) :=
  zseg_box zd344_49 (by have h := zc344_49; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs344_49 h1 h2 hs hS a
theorem eaf344_49 : R.Le (R.exp (R.ofQ ⟨43, 64, by decide⟩)) (R.ofQ ⟨2089469, 1048576, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem ebf344_49 : R.Le (R.ofQ ⟨1125659, 524288, by decide⟩) (R.exp (R.ofQ ⟨25, 32, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pkf344_49 : pcChkF sa344_49 sb344_49 (qr 2 0 * (48 : Q)) ⟨15, 16, by decide⟩ ⟨31, 32, by decide⟩ ⟨83697, 1048576, by decide⟩ ⟨2089469, 1048576, by decide⟩ ⟨1125659, 524288, by decide⟩ (zdBox2 sa344_49 sb344_49 t344_49 zd344_49) = true := by decide +kernel

theorem qbf344_50 {x : R} (h1 : R.Le (R.ofQ sa344_50) x) (h2 : R.Le x (R.ofQ sb344_50)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (344 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (344 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (344 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (344 : Q)⟩ hs hS a) (zdBox2 sa344_50 sb344_50 t344_50 zd344_50) :=
  zseg_box zd344_50 (by have h := zc344_50; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs344_50 h1 h2 hs hS a
theorem eaf344_50 : R.Le (R.exp (R.ofQ ⟨41, 64, by decide⟩)) (R.ofQ ⟨2023323, 1048576, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem ebf344_50 : R.Le (R.ofQ ⟨1080959, 524288, by decide⟩) (R.exp (R.ofQ ⟨3, 4, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pkf344_50 : pcChkF sa344_50 sb344_50 (qr 2 0 * (48 : Q)) ⟨31, 32, by decide⟩ (1 : Q) ⟨34797, 524288, by decide⟩ ⟨2023323, 1048576, by decide⟩ ⟨1080959, 524288, by decide⟩ (zdBox2 sa344_50 sb344_50 t344_50 zd344_50) = true := by decide +kernel

theorem qbf344_51 {x : R} (h1 : R.Le (R.ofQ sa344_51) x) (h2 : R.Le x (R.ofQ sb344_51)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (344 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (344 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (344 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (344 : Q)⟩ hs hS a) (zdBox2 sa344_51 sb344_51 t344_51 zd344_51) :=
  zseg_box zd344_51 (by have h := zc344_51; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs344_51 h1 h2 hs hS a
theorem eaf344_51 : R.Le (R.exp (R.ofQ ⟨39, 64, by decide⟩)) (R.ofQ ⟨1961603, 1048576, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem ebf344_51 : R.Le (R.ofQ ⟨1040677, 524288, by decide⟩) (R.exp (R.ofQ ⟨45, 64, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pkf344_51 : pcChkF sa344_51 sb344_51 (qr 2 0 * (48 : Q)) (1 : Q) ⟨33, 32, by decide⟩ ⟨28815, 524288, by decide⟩ ⟨1961603, 1048576, by decide⟩ ⟨1040677, 524288, by decide⟩ (zdBox2 sa344_51 sb344_51 t344_51 zd344_51) = true := by decide +kernel

theorem qbf344f_0 {x : R} (h1 : R.Le (R.ofQ sa344f_0) x) (h2 : R.Le x (R.ofQ sb344f_0)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (344 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (344 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (344 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (344 : Q)⟩ hs hS a) (zdBox2 sa344f_0 sb344f_0 t344f_0 zd344f_0) :=
  zseg_box zd344f_0 (by have h := zc344f_0; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs344f_0 h1 h2 hs hS a
theorem eaf344f_0 : R.Le (R.exp (R.ofQ ⟨15, 32, by decide⟩)) (R.ofQ ⟨1708329, 1048576, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem ebf344f_0 : R.Le (R.ofQ ⟨1026093, 524288, by decide⟩) (R.exp (R.ofQ ⟨11, 16, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pkf344f_0 : pcChkF sa344f_0 sb344f_0 (qr 2 0 * (48 : Q)) ⟨33, 32, by decide⟩ ⟨37, 32, by decide⟩ ⟨2317, 32768, by decide⟩ ⟨1708329, 1048576, by decide⟩ ⟨1026093, 524288, by decide⟩ (zdBox2 sa344f_0 sb344f_0 t344f_0 zd344f_0) = true := by decide +kernel

theorem qbf344f_1 {x : R} (h1 : R.Le (R.ofQ sa344f_1) x) (h2 : R.Le x (R.ofQ sb344f_1)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (344 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (344 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (344 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (344 : Q)⟩ hs hS a) (zdBox2 sa344f_1 sb344f_1 t344f_1 zd344f_1) :=
  zseg_box zd344f_1 (by have h := zc344f_1; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs344f_1 h1 h2 hs hS a
theorem eaf344f_1 : R.Le (R.exp (R.ofQ ⟨25, 64, by decide⟩)) (R.ofQ ⟨788715, 524288, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem ebf344f_1 : R.Le (R.ofQ ⟨1796483, 1048576, by decide⟩) (R.exp (R.ofQ ⟨9, 16, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pkf344f_1 : pcChkF sa344f_1 sb344f_1 (qr 2 0 * (48 : Q)) ⟨37, 32, by decide⟩ ⟨41, 32, by decide⟩ ⟨37573, 1048576, by decide⟩ ⟨788715, 524288, by decide⟩ ⟨1796483, 1048576, by decide⟩ (zdBox2 sa344f_1 sb344f_1 t344f_1 zd344f_1) = true := by decide +kernel

theorem qbf344f_2 {x : R} (h1 : R.Le (R.ofQ sa344f_2) x) (h2 : R.Le x (R.ofQ sb344f_2)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (344 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (344 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (344 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (344 : Q)⟩ hs hS a) (zdBox2 sa344f_2 sb344f_2 t344f_2 zd344f_2) :=
  zseg_box zd344f_2 (by have h := zc344f_2; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs344f_2 h1 h2 hs hS a
theorem eaf344f_2 : R.Le (R.exp (R.ofQ ⟨5, 16, by decide⟩)) (R.ofQ ⟨1471505, 1048576, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem ebf344f_2 : R.Le (R.ofQ ⟨1620455, 1048576, by decide⟩) (R.exp (R.ofQ ⟨29, 64, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pkf344f_2 : pcChkF sa344f_2 sb344f_2 (qr 2 0 * (48 : Q)) ⟨41, 32, by decide⟩ ⟨45, 32, by decide⟩ ⟨12577, 524288, by decide⟩ ⟨1471505, 1048576, by decide⟩ ⟨1620455, 1048576, by decide⟩ (zdBox2 sa344f_2 sb344f_2 t344f_2 zd344f_2) = true := by decide +kernel

theorem qbf344f_3 {x : R} (h1 : R.Le (R.ofQ sa344f_3) x) (h2 : R.Le x (R.ofQ sb344f_3)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (344 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (344 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (344 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (344 : Q)⟩ hs hS a) (zdBox2 sa344f_3 sb344f_3 t344f_3 zd344f_3) :=
  zseg_box zd344f_3 (by have h := zc344f_3; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs344f_3 h1 h2 hs hS a
theorem eaf344f_3 : R.Le (R.exp (R.ofQ ⟨1, 4, by decide⟩)) (R.ofQ ⟨1387727, 1048576, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem ebf344f_3 : R.Le (R.ofQ ⟨746951, 524288, by decide⟩) (R.exp (R.ofQ ⟨3, 8, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pkf344f_3 : pcChkF sa344f_3 sb344f_3 (qr 2 0 * (48 : Q)) ⟨45, 32, by decide⟩ ⟨49, 32, by decide⟩ ⟨23715, 1048576, by decide⟩ ⟨1387727, 1048576, by decide⟩ ⟨746951, 524288, by decide⟩ (zdBox2 sa344f_3 sb344f_3 t344f_3 zd344f_3) = true := by decide +kernel

theorem qbf344f_4 {x : R} (h1 : R.Le (R.ofQ sa344f_4) x) (h2 : R.Le x (R.ofQ sb344f_4)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (344 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (344 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (344 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (344 : Q)⟩ hs hS a) (zdBox2 sa344f_4 sb344f_4 t344f_4 zd344f_4) :=
  zseg_box zd344f_4 (by have h := zc344f_4; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs344f_4 h1 h2 hs hS a
theorem eaf344f_4 : R.Le (R.exp (R.ofQ ⟨11, 64, by decide⟩)) (R.ofQ ⟨1265803, 1048576, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem ebf344f_4 : R.Le (R.ofQ ⟨1402637, 1048576, by decide⟩) (R.exp (R.ofQ ⟨5, 16, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pkf344f_4 : pcChkF sa344f_4 sb344f_4 (qr 2 0 * (48 : Q)) ⟨49, 32, by decide⟩ ⟨57, 32, by decide⟩ ⟨29735, 1048576, by decide⟩ ⟨1265803, 1048576, by decide⟩ ⟨1402637, 1048576, by decide⟩ (zdBox2 sa344f_4 sb344f_4 t344f_4 zd344f_4) = true := by decide +kernel

theorem qbf344f_5 {x : R} (h1 : R.Le (R.ofQ sa344f_5) x) (h2 : R.Le x (R.ofQ sb344f_5)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (344 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (344 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (344 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (344 : Q)⟩ hs hS a) (zdBox2 sa344f_5 sb344f_5 t344f_5 zd344f_5) :=
  zseg_box zd344f_5 (by have h := zc344f_5; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs344f_5 h1 h2 hs hS a
theorem eaf344f_5 : R.Le (R.exp (R.ofQ ⟨7, 64, by decide⟩)) (R.ofQ ⟨298539, 262144, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem ebf344f_5 : R.Le (R.ofQ ⟨637297, 524288, by decide⟩) (R.exp (R.ofQ ⟨7, 32, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pkf344f_5 : pcChkF sa344f_5 sb344f_5 (qr 2 0 * (48 : Q)) ⟨57, 32, by decide⟩ ⟨65, 32, by decide⟩ ⟨2713, 131072, by decide⟩ ⟨298539, 262144, by decide⟩ ⟨637297, 524288, by decide⟩ (zdBox2 sa344f_5 sb344f_5 t344f_5 zd344f_5) = true := by decide +kernel

theorem qbf344f_6 {x : R} (h1 : R.Le (R.ofQ sa344f_6) x) (h2 : R.Le x (R.ofQ sb344f_6)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (344 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (344 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (344 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (344 : Q)⟩ hs hS a) (zdBox2 sa344f_6 sb344f_6 t344f_6 zd344f_6) :=
  zseg_box zd344f_6 (by have h := zc344f_6; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs344f_6 h1 h2 hs hS a
theorem eaf344f_6 : R.Le (R.exp (R.ofQ ⟨1, 32, by decide⟩)) (R.ofQ ⟨1115245, 1048576, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem ebf344f_6 : R.Le (R.ofQ ⟨598747, 524288, by decide⟩) (R.exp (R.ofQ ⟨5, 32, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pkf344f_6 : pcChkF sa344f_6 sb344f_6 (qr 2 0 * (48 : Q)) ⟨65, 32, by decide⟩ ⟨81, 32, by decide⟩ ⟨4665, 262144, by decide⟩ ⟨1115245, 1048576, by decide⟩ ⟨598747, 524288, by decide⟩ (zdBox2 sa344f_6 sb344f_6 t344f_6 zd344f_6) = true := by decide +kernel

theorem qbf344f_7 {x : R} (h1 : R.Le (R.ofQ sa344f_7) x) (h2 : R.Le x (R.ofQ sb344f_7)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (344 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (344 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (344 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (344 : Q)⟩ hs hS a) (zdBox2 sa344f_7 sb344f_7 t344f_7 zd344f_7) :=
  zseg_box zd344f_7 (by have h := zc344f_7; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs344f_7 h1 h2 hs hS a
theorem eaf344f_7 : R.Le (R.exp (R.ofQ (0 : Q))) (R.ofQ ⟨135075, 131072, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem ebf344f_7 : R.Le (R.ofQ ⟨279095, 262144, by decide⟩) (R.exp (R.ofQ ⟨3, 32, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pkf344f_7 : pcChkF sa344f_7 sb344f_7 (qr 2 0 * (48 : Q)) ⟨81, 32, by decide⟩ ⟨97, 32, by decide⟩ ⟨4647, 524288, by decide⟩ ⟨135075, 131072, by decide⟩ ⟨279095, 262144, by decide⟩ (zdBox2 sa344f_7 sb344f_7 t344f_7 zd344f_7) = true := by decide +kernel

theorem qbf344f_8 {x : R} (h1 : R.Le (R.ofQ sa344f_8) x) (h2 : R.Le x (R.ofQ sb344f_8)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (344 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (344 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (344 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (344 : Q)⟩ hs hS a) (zdBox2 sa344f_8 sb344f_8 t344f_8 zd344f_8) :=
  zseg_box zd344f_8 (by have h := zc344f_8; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs344f_8 h1 h2 hs hS a
theorem eaf344f_8 : R.Le (R.exp (R.ofQ ⟨-1, 64, by decide⟩)) (R.ofQ ⟨1064169, 1048576, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem ebf344f_8 : R.Le (R.ofQ ⟨270193, 262144, by decide⟩) (R.exp (R.ofQ ⟨3, 64, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pkf344f_8 : pcChkF sa344f_8 sb344f_8 (qr 2 0 * (48 : Q)) ⟨97, 32, by decide⟩ ⟨113, 32, by decide⟩ ⟨4691, 1048576, by decide⟩ ⟨1064169, 1048576, by decide⟩ ⟨270193, 262144, by decide⟩ (zdBox2 sa344f_8 sb344f_8 t344f_8 zd344f_8) = true := by decide +kernel

theorem qbf344f_9 {x : R} (h1 : R.Le (R.ofQ sa344f_9) x) (h2 : R.Le x (R.ofQ sb344f_9)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (344 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (344 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (344 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (344 : Q)⟩ hs hS a) (zdBox2 sa344f_9 sb344f_9 t344f_9 zd344f_9) :=
  zseg_box zd344f_9 (by have h := zc344f_9; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs344f_9 h1 h2 hs hS a
theorem eaf344f_9 : R.Le (R.exp (R.ofQ ⟨-1, 64, by decide⟩)) (R.ofQ ⟨264061, 262144, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem ebf344f_9 : R.Le (R.ofQ ⟨266051, 262144, by decide⟩) (R.exp (R.ofQ ⟨1, 32, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pkf344f_9 : pcChkF sa344f_9 sb344f_9 (qr 2 0 * (48 : Q)) ⟨113, 32, by decide⟩ (4 : Q) ⟨593, 262144, by decide⟩ ⟨264061, 262144, by decide⟩ ⟨266051, 262144, by decide⟩ (zdBox2 sa344f_9 sb344f_9 t344f_9 zd344f_9) = true := by decide +kernel

def plf344 : List (Q × Q × Q) := [
  (⟨29, 32, by decide⟩, qhalf * ⟨47, 64, by decide⟩, qhalf * ⟨7, 8, by decide⟩),
  (⟨15, 16, by decide⟩, qhalf * ⟨45, 64, by decide⟩, qhalf * ⟨53, 64, by decide⟩),
  (⟨31, 32, by decide⟩, qhalf * ⟨43, 64, by decide⟩, qhalf * ⟨25, 32, by decide⟩),
  ((1 : Q), qhalf * ⟨41, 64, by decide⟩, qhalf * ⟨3, 4, by decide⟩),
  (⟨33, 32, by decide⟩, qhalf * ⟨39, 64, by decide⟩, qhalf * ⟨45, 64, by decide⟩),
  (⟨37, 32, by decide⟩, qhalf * ⟨15, 32, by decide⟩, qhalf * ⟨11, 16, by decide⟩),
  (⟨41, 32, by decide⟩, qhalf * ⟨25, 64, by decide⟩, qhalf * ⟨9, 16, by decide⟩),
  (⟨45, 32, by decide⟩, qhalf * ⟨5, 16, by decide⟩, qhalf * ⟨29, 64, by decide⟩),
  (⟨49, 32, by decide⟩, qhalf * ⟨1, 4, by decide⟩, qhalf * ⟨3, 8, by decide⟩),
  (⟨57, 32, by decide⟩, qhalf * ⟨11, 64, by decide⟩, qhalf * ⟨5, 16, by decide⟩),
  (⟨65, 32, by decide⟩, qhalf * ⟨7, 64, by decide⟩, qhalf * ⟨7, 32, by decide⟩),
  (⟨81, 32, by decide⟩, qhalf * ⟨1, 32, by decide⟩, qhalf * ⟨5, 32, by decide⟩),
  (⟨97, 32, by decide⟩, qhalf * (0 : Q), qhalf * ⟨3, 32, by decide⟩),
  (⟨113, 32, by decide⟩, qhalf * ⟨-1, 64, by decide⟩, qhalf * ⟨3, 64, by decide⟩),
  (mq 4, qhalf * ⟨-1, 64, by decide⟩, qhalf * ⟨1, 32, by decide⟩)]

abbrev pxf344 : Q × Q × Q := (⟨7, 8, by decide⟩, qhalf * ⟨49, 64, by decide⟩, qhalf * ⟨59, 64, by decide⟩)

theorem pcokf344 {Bb : Nat} (hb : Q.Le s17 (qr 2 0 * (48 : Q))) (hbB : Q.Le (Q.abs (qr 2 0 * (48 : Q))) (mq Bb)) :
    PcOK (fun t => logAbsU (zfar (344 : Q) (qr 2 0 * (48 : Q)) 344 Bb hb hbB hhH_344) 7 (R.ofQ (qr 2 0) * t)) 4 (qr 17 19) (pxf344 :: plf344) :=
  ⟨by decide, by decide, piece_logbox_far hb hbB hhH_344 qbf344_46 pkf344_46 eaf344_46 ebf344_46,
    ⟨by decide, by decide, piece_logbox_far hb hbB hhH_344 qbf344_47 pkf344_47 eaf344_47 ebf344_47,
    ⟨by decide, by decide, piece_logbox_far hb hbB hhH_344 qbf344_48 pkf344_48 eaf344_48 ebf344_48,
    ⟨by decide, by decide, piece_logbox_far hb hbB hhH_344 qbf344_49 pkf344_49 eaf344_49 ebf344_49,
    ⟨by decide, by decide, piece_logbox_far hb hbB hhH_344 qbf344_50 pkf344_50 eaf344_50 ebf344_50,
    ⟨by decide, by decide, piece_logbox_far hb hbB hhH_344 qbf344_51 pkf344_51 eaf344_51 ebf344_51,
    ⟨by decide, by decide, piece_logbox_far hb hbB hhH_344 qbf344f_0 pkf344f_0 eaf344f_0 ebf344f_0,
    ⟨by decide, by decide, piece_logbox_far hb hbB hhH_344 qbf344f_1 pkf344f_1 eaf344f_1 ebf344f_1,
    ⟨by decide, by decide, piece_logbox_far hb hbB hhH_344 qbf344f_2 pkf344f_2 eaf344f_2 ebf344f_2,
    ⟨by decide, by decide, piece_logbox_far hb hbB hhH_344 qbf344f_3 pkf344f_3 eaf344f_3 ebf344f_3,
    ⟨by decide, by decide, piece_logbox_far hb hbB hhH_344 qbf344f_4 pkf344f_4 eaf344f_4 ebf344f_4,
    ⟨by decide, by decide, piece_logbox_far hb hbB hhH_344 qbf344f_5 pkf344f_5 eaf344f_5 ebf344f_5,
    ⟨by decide, by decide, piece_logbox_far hb hbB hhH_344 qbf344f_6 pkf344f_6 eaf344f_6 ebf344f_6,
    ⟨by decide, by decide, piece_logbox_far hb hbB hhH_344 qbf344f_7 pkf344f_7 eaf344f_7 ebf344f_7,
    ⟨by decide, by decide, piece_logbox_far hb hbB hhH_344 qbf344f_8 pkf344f_8 eaf344f_8 ebf344f_8,
    ⟨by decide, by decide, piece_logbox_far hb hbB hhH_344 qbf344f_9 pkf344f_9 eaf344f_9 ebf344f_9,
    trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

/-- **The far part at height `344`**: `|∫_{17/20}^{48} log |ζ(2t + 344i)| dt| ≤ 37/100 + 4/30 + 1/200`. -/
theorem far344 {Bb : Nat} (hb : Q.Le s17 (qr 2 0 * (48 : Q))) (hbB : Q.Le (Q.abs (qr 2 0 * (48 : Q))) (mq Bb)) :
    ∀ {h : R → R} {M : Nat} {ωh : Nat → Nat} (hh : R.UCOn h M ωh) (h1 : Q.Le (Q.abs (qr 17 19)) (mq M))
      (h2 : Q.Le (Q.abs (48 : Q)) (mq M)),
      (∀ q, Q.Le (qr 17 19) q → Q.Le q (48 : Q) →
        R.Eqv (h (R.ofQ q)) (logAbsU (zfar (344 : Q) (qr 2 0 * (48 : Q)) 344 Bb hb hbB hhH_344) 7 (R.ofQ (qr 2 0) * R.ofQ q))) →
      R.Le (R.abs (R.integral hh h1 h2)) (R.ofQ (⟨37, 100, by decide⟩ + (invSucc 29 * Q.abs (mq 8 - mq 4) + invSucc 7999 * Q.abs ((48 : Q) - mq 8)))) :=
  side_far_num hb hbB hhH_344 (by decide) plf344 pxf344 (pcokf344 hb hbB) rfl (by decide +kernel) (by decide +kernel)

end Cx

end TDLean.Constructive
