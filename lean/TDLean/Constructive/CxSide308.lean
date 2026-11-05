/-
  TDLean.Constructive.CxSide308 -- **the near side of Turing's rectangle at height `308` by certified quadrature** (W739):
  `|∫_{1/4}^{17/20} log |ζ(2t + 308i)| dt| ≤ 63/100` (`side308`), the hypothesis `hNT` of `turing_certify_wideF`, as
  `side100`/`side200` (W693). The `49` pieces of `CxZetaSeg308` that meet `σ ∈ [½, 17/10]` give boxes of `ζ`, hence
  `α/2 ≤ log |ζ| ≤ β/2` (`piece_logbox`), and the integral lies in `[0.2818, 0.6161]`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxSideQuad
import TDLean.Constructive.CxTuringZRe308

namespace TDLean.Constructive

open Q

namespace Cx

set_option Elab.async false
set_option linter.style.longLine false
set_option maxRecDepth 20000

theorem hh1_308 : Q.Le 1 (308 : Q) := by decide
theorem hhH_308 : Q.Le (Q.abs (308 : Q)) (mq 308) := by decide

theorem qb308_0 {x : R} (h1 : R.Le (R.ofQ sa308_0) x) (h2 : R.Le x (R.ofQ sb308_0)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (308 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (308 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (308 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (308 : Q)⟩ hs hS a) (zdBox2 sa308_0 sb308_0 t308_0 zd308_0) :=
  zseg_box zd308_0 (by have h := zc308_0; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs308_0 h1 h2 hs hS a
theorem ea308_0 : R.Le (R.exp (R.ofQ ⟨9, 16, by decide⟩)) (R.ofQ ⟨942559, 524288, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb308_0 : R.Le (R.ofQ ⟨18836757, 524288, by decide⟩) (R.exp (R.ofQ ⟨231, 64, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk308_0 : pcChk sa308_0 sb308_0 ⟨1, 4, by decide⟩ ⟨65, 256, by decide⟩ ⟨5397983, 1048576, by decide⟩ ⟨942559, 524288, by decide⟩ ⟨18836757, 524288, by decide⟩ (zdBox2 sa308_0 sb308_0 t308_0 zd308_0) = true := by decide +kernel

theorem qb308_1 {x : R} (h1 : R.Le (R.ofQ sa308_1) x) (h2 : R.Le x (R.ofQ sb308_1)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (308 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (308 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (308 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (308 : Q)⟩ hs hS a) (zdBox2 sa308_1 sb308_1 t308_1 zd308_1) :=
  zseg_box zd308_1 (by have h := zc308_1; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs308_1 h1 h2 hs hS a
theorem ea308_1 : R.Le (R.exp (R.ofQ ⟨15, 32, by decide⟩)) (R.ofQ ⟨1710401, 1048576, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb308_1 : R.Le (R.ofQ ⟨38077953, 1048576, by decide⟩) (R.exp (R.ofQ ⟨231, 64, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk308_1 : pcChk sa308_1 sb308_1 ⟨65, 256, by decide⟩ ⟨33, 128, by decide⟩ ⟨673879, 131072, by decide⟩ ⟨1710401, 1048576, by decide⟩ ⟨38077953, 1048576, by decide⟩ (zdBox2 sa308_1 sb308_1 t308_1 zd308_1) = true := by decide +kernel

theorem qb308_2 {x : R} (h1 : R.Le (R.ofQ sa308_2) x) (h2 : R.Le x (R.ofQ sb308_2)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (308 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (308 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (308 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (308 : Q)⟩ hs hS a) (zdBox2 sa308_2 sb308_2 t308_2 zd308_2) :=
  zseg_box zd308_2 (by have h := zc308_2; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs308_2 h1 h2 hs hS a
theorem ea308_2 : R.Le (R.exp (R.ofQ ⟨17, 32, by decide⟩)) (R.ofQ ⟨229099, 131072, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb308_2 : R.Le (R.ofQ ⟨18265829, 524288, by decide⟩) (R.exp (R.ofQ ⟨229, 64, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk308_2 : pcChk sa308_2 sb308_2 ⟨33, 128, by decide⟩ ⟨67, 256, by decide⟩ ⟨5261917, 1048576, by decide⟩ ⟨229099, 131072, by decide⟩ ⟨18265829, 524288, by decide⟩ (zdBox2 sa308_2 sb308_2 t308_2 zd308_2) = true := by decide +kernel

theorem qb308_3 {x : R} (h1 : R.Le (R.ofQ sa308_3) x) (h2 : R.Le x (R.ofQ sb308_3)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (308 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (308 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (308 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (308 : Q)⟩ hs hS a) (zdBox2 sa308_3 sb308_3 t308_3 zd308_3) :=
  zseg_box zd308_3 (by have h := zc308_3; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs308_3 h1 h2 hs hS a
theorem ea308_3 : R.Le (R.exp (R.ofQ ⟨19, 32, by decide⟩)) (R.ofQ ⟨15257, 8192, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb308_3 : R.Le (R.ofQ ⟨35065911, 1048576, by decide⟩) (R.exp (R.ofQ ⟨113, 32, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk308_3 : pcChk sa308_3 sb308_3 ⟨67, 256, by decide⟩ ⟨17, 64, by decide⟩ ⟨1284157, 262144, by decide⟩ ⟨15257, 8192, by decide⟩ ⟨35065911, 1048576, by decide⟩ (zdBox2 sa308_3 sb308_3 t308_3 zd308_3) = true := by decide +kernel

theorem qb308_4 {x : R} (h1 : R.Le (R.ofQ sa308_4) x) (h2 : R.Le x (R.ofQ sb308_4)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (308 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (308 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (308 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (308 : Q)⟩ hs hS a) (zdBox2 sa308_4 sb308_4 t308_4 zd308_4) :=
  zseg_box zd308_4 (by have h := zc308_4; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs308_4 h1 h2 hs hS a
theorem ea308_4 : R.Le (R.exp (R.ofQ ⟨21, 32, by decide⟩)) (R.ofQ ⟨517599, 262144, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb308_4 : R.Le (R.ofQ ⟨4209499, 131072, by decide⟩) (R.exp (R.ofQ ⟨7, 2, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk308_4 : pcChk sa308_4 sb308_4 ⟨17, 64, by decide⟩ ⟨69, 256, by decide⟩ ⟨626879, 131072, by decide⟩ ⟨517599, 262144, by decide⟩ ⟨4209499, 131072, by decide⟩ (zdBox2 sa308_4 sb308_4 t308_4 zd308_4) = true := by decide +kernel

theorem qb308_5 {x : R} (h1 : R.Le (R.ofQ sa308_5) x) (h2 : R.Le x (R.ofQ sb308_5)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (308 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (308 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (308 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (308 : Q)⟩ hs hS a) (zdBox2 sa308_5 sb308_5 t308_5 zd308_5) :=
  zseg_box zd308_5 (by have h := zc308_5; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs308_5 h1 h2 hs hS a
theorem ea308_5 : R.Le (R.exp (R.ofQ ⟨45, 64, by decide⟩)) (R.ofQ ⟨2185023, 1048576, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb308_5 : R.Le (R.ofQ ⟨8089367, 262144, by decide⟩) (R.exp (R.ofQ ⟨221, 64, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk308_5 : pcChk sa308_5 sb308_5 ⟨69, 256, by decide⟩ ⟨35, 128, by decide⟩ ⟨612125, 131072, by decide⟩ ⟨2185023, 1048576, by decide⟩ ⟨8089367, 262144, by decide⟩ (zdBox2 sa308_5 sb308_5 t308_5 zd308_5) = true := by decide +kernel

theorem qb308_6 {x : R} (h1 : R.Le (R.ofQ sa308_6) x) (h2 : R.Le x (R.ofQ sb308_6)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (308 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (308 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (308 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (308 : Q)⟩ hs hS a) (zdBox2 sa308_6 sb308_6 t308_6 zd308_6) :=
  zseg_box zd308_6 (by have h := zc308_6; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs308_6 h1 h2 hs hS a
theorem ea308_6 : R.Le (R.exp (R.ofQ ⟨49, 64, by decide⟩)) (R.ofQ ⟨2296559, 1048576, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb308_6 : R.Le (R.ofQ ⟨3888275, 131072, by decide⟩) (R.exp (R.ofQ ⟨109, 32, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk308_6 : pcChk sa308_6 sb308_6 ⟨35, 128, by decide⟩ ⟨71, 256, by decide⟩ ⟨4782409, 1048576, by decide⟩ ⟨2296559, 1048576, by decide⟩ ⟨3888275, 131072, by decide⟩ (zdBox2 sa308_6 sb308_6 t308_6 zd308_6) = true := by decide +kernel

theorem qb308_7 {x : R} (h1 : R.Le (R.ofQ sa308_7) x) (h2 : R.Le x (R.ofQ sb308_7)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (308 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (308 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (308 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (308 : Q)⟩ hs hS a) (zdBox2 sa308_7 sb308_7 t308_7 zd308_7) :=
  zseg_box zd308_7 (by have h := zc308_7; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs308_7 h1 h2 hs hS a
theorem ea308_7 : R.Le (R.exp (R.ofQ ⟨13, 16, by decide⟩)) (R.ofQ ⟨1202411, 524288, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb308_7 : R.Le (R.ofQ ⟨29918329, 1048576, by decide⟩) (R.exp (R.ofQ ⟨27, 8, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk308_7 : pcChk sa308_7 sb308_7 ⟨71, 256, by decide⟩ ⟨9, 32, by decide⟩ ⟨4671143, 1048576, by decide⟩ ⟨1202411, 524288, by decide⟩ ⟨29918329, 1048576, by decide⟩ (zdBox2 sa308_7 sb308_7 t308_7 zd308_7) = true := by decide +kernel

theorem qb308_8 {x : R} (h1 : R.Le (R.ofQ sa308_8) x) (h2 : R.Le x (R.ofQ sb308_8)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (308 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (308 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (308 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (308 : Q)⟩ hs hS a) (zdBox2 sa308_8 sb308_8 t308_8 zd308_8) :=
  zseg_box zd308_8 (by have h := zc308_8; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs308_8 h1 h2 hs hS a
theorem ea308_8 : R.Le (R.exp (R.ofQ ⟨27, 32, by decide⟩)) (R.ofQ ⟨2509669, 1048576, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb308_8 : R.Le (R.ofQ ⟨28790199, 1048576, by decide⟩) (R.exp (R.ofQ ⟨107, 32, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk308_8 : pcChk sa308_8 sb308_8 ⟨9, 32, by decide⟩ ⟨73, 256, by decide⟩ ⟨2281543, 524288, by decide⟩ ⟨2509669, 1048576, by decide⟩ ⟨28790199, 1048576, by decide⟩ (zdBox2 sa308_8 sb308_8 t308_8 zd308_8) = true := by decide +kernel

theorem qb308_9 {x : R} (h1 : R.Le (R.ofQ sa308_9) x) (h2 : R.Le x (R.ofQ sb308_9)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (308 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (308 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (308 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (308 : Q)⟩ hs hS a) (zdBox2 sa308_9 sb308_9 t308_9 zd308_9) :=
  zseg_box zd308_9 (by have h := zc308_9; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs308_9 h1 h2 hs hS a
theorem ea308_9 : R.Le (R.exp (R.ofQ ⟨57, 64, by decide⟩)) (R.ofQ ⟨2610989, 1048576, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb308_9 : R.Le (R.ofQ ⟨6929603, 262144, by decide⟩) (R.exp (R.ofQ ⟨211, 64, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk308_9 : pcChk sa308_9 sb308_9 ⟨73, 256, by decide⟩ ⟨37, 128, by decide⟩ ⟨2229065, 524288, by decide⟩ ⟨2610989, 1048576, by decide⟩ ⟨6929603, 262144, by decide⟩ (zdBox2 sa308_9 sb308_9 t308_9 zd308_9) = true := by decide +kernel

theorem qb308_10 {x : R} (h1 : R.Le (R.ofQ sa308_10) x) (h2 : R.Le x (R.ofQ sb308_10)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (308 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (308 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (308 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (308 : Q)⟩ hs hS a) (zdBox2 sa308_10 sb308_10 t308_10 zd308_10) :=
  zseg_box zd308_10 (by have h := zc308_10; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs308_10 h1 h2 hs hS a
theorem ea308_10 : R.Le (R.exp (R.ofQ ⟨59, 64, by decide⟩)) (R.ofQ ⟨2708699, 1048576, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb308_10 : R.Le (R.ofQ ⟨13349891, 524288, by decide⟩) (R.exp (R.ofQ ⟨209, 64, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk308_10 : pcChk sa308_10 sb308_10 ⟨37, 128, by decide⟩ ⟨75, 256, by decide⟩ ⟨4356171, 1048576, by decide⟩ ⟨2708699, 1048576, by decide⟩ ⟨13349891, 524288, by decide⟩ (zdBox2 sa308_10 sb308_10 t308_10 zd308_10) = true := by decide +kernel

theorem qb308_11 {x : R} (h1 : R.Le (R.ofQ sa308_11) x) (h2 : R.Le x (R.ofQ sb308_11)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (308 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (308 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (308 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (308 : Q)⟩ hs hS a) (zdBox2 sa308_11 sb308_11 t308_11 zd308_11) :=
  zseg_box zd308_11 (by have h := zc308_11; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs308_11 h1 h2 hs hS a
theorem ea308_11 : R.Le (R.exp (R.ofQ ⟨61, 64, by decide⟩)) (R.ofQ ⟨1401371, 524288, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb308_11 : R.Le (R.ofQ ⟨12865647, 524288, by decide⟩) (R.exp (R.ofQ ⟨103, 32, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk308_11 : pcChk sa308_11 sb308_11 ⟨75, 256, by decide⟩ ⟨19, 64, by decide⟩ ⟨2128553, 524288, by decide⟩ ⟨1401371, 524288, by decide⟩ ⟨12865647, 524288, by decide⟩ (zdBox2 sa308_11 sb308_11 t308_11 zd308_11) = true := by decide +kernel

theorem qb308_12 {x : R} (h1 : R.Le (R.ofQ sa308_12) x) (h2 : R.Le x (R.ofQ sb308_12)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (308 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (308 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (308 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (308 : Q)⟩ hs hS a) (zdBox2 sa308_12 sb308_12 t308_12 zd308_12) :=
  zseg_box zd308_12 (by have h := zc308_12; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs308_12 h1 h2 hs hS a
theorem ea308_12 : R.Le (R.exp (R.ofQ ⟨63, 64, by decide⟩)) (R.ofQ ⟨1446541, 524288, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb308_12 : R.Le (R.ofQ ⟨24810137, 1048576, by decide⟩) (R.exp (R.ofQ ⟨51, 16, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk308_12 : pcChk sa308_12 sb308_12 ⟨19, 64, by decide⟩ ⟨77, 256, by decide⟩ ⟨2080419, 524288, by decide⟩ ⟨1446541, 524288, by decide⟩ ⟨24810137, 1048576, by decide⟩ (zdBox2 sa308_12 sb308_12 t308_12 zd308_12) = true := by decide +kernel

theorem qb308_13 {x : R} (h1 : R.Le (R.ofQ sa308_13) x) (h2 : R.Le x (R.ofQ sb308_13)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (308 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (308 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (308 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (308 : Q)⟩ hs hS a) (zdBox2 sa308_13 sb308_13 t308_13 zd308_13) :=
  zseg_box zd308_13 (by have h := zc308_13; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs308_13 h1 h2 hs hS a
theorem ea308_13 : R.Le (R.exp (R.ofQ ⟨65, 64, by decide⟩)) (R.ofQ ⟨2979705, 1048576, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb308_13 : R.Le (R.ofQ ⟨11966841, 524288, by decide⟩) (R.exp (R.ofQ ⟨101, 32, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk308_13 : pcChk sa308_13 sb308_13 ⟨77, 256, by decide⟩ ⟨39, 128, by decide⟩ ⟨4067275, 1048576, by decide⟩ ⟨2979705, 1048576, by decide⟩ ⟨11966841, 524288, by decide⟩ (zdBox2 sa308_13 sb308_13 t308_13 zd308_13) = true := by decide +kernel

theorem qb308_14 {x : R} (h1 : R.Le (R.ofQ sa308_14) x) (h2 : R.Le x (R.ofQ sb308_14)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (308 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (308 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (308 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (308 : Q)⟩ hs hS a) (zdBox2 sa308_14 sb308_14 t308_14 zd308_14) :=
  zseg_box zd308_14 (by have h := zc308_14; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs308_14 h1 h2 hs hS a
theorem ea308_14 : R.Le (R.exp (R.ofQ ⟨67, 64, by decide⟩)) (R.ofQ ⟨765653, 262144, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb308_14 : R.Le (R.ofQ ⟨23099449, 1048576, by decide⟩) (R.exp (R.ofQ ⟨199, 64, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk308_14 : pcChk sa308_14 sb308_14 ⟨39, 128, by decide⟩ ⟨79, 256, by decide⟩ ⟨3976327, 1048576, by decide⟩ ⟨765653, 262144, by decide⟩ ⟨23099449, 1048576, by decide⟩ (zdBox2 sa308_14 sb308_14 t308_14 zd308_14) = true := by decide +kernel

theorem qb308_15 {x : R} (h1 : R.Le (R.ofQ sa308_15) x) (h2 : R.Le x (R.ofQ sb308_15)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (308 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (308 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (308 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (308 : Q)⟩ hs hS a) (zdBox2 sa308_15 sb308_15 t308_15 zd308_15) :=
  zseg_box zd308_15 (by have h := zc308_15; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs308_15 h1 h2 hs hS a
theorem ea308_15 : R.Le (R.exp (R.ofQ ⟨69, 64, by decide⟩)) (R.ofQ ⟨785455, 262144, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb308_15 : R.Le (R.ofQ ⟨2788137, 131072, by decide⟩) (R.exp (R.ofQ ⟨197, 64, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk308_15 : pcChk sa308_15 sb308_15 ⟨79, 256, by decide⟩ ⟨5, 16, by decide⟩ ⟨1943953, 524288, by decide⟩ ⟨785455, 262144, by decide⟩ ⟨2788137, 131072, by decide⟩ (zdBox2 sa308_15 sb308_15 t308_15 zd308_15) = true := by decide +kernel

theorem qb308_16 {x : R} (h1 : R.Le (R.ofQ sa308_16) x) (h2 : R.Le x (R.ofQ sb308_16)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (308 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (308 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (308 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (308 : Q)⟩ hs hS a) (zdBox2 sa308_16 sb308_16 t308_16 zd308_16) :=
  zseg_box zd308_16 (by have h := zc308_16; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs308_16 h1 h2 hs hS a
theorem ea308_16 : R.Le (R.exp (R.ofQ ⟨35, 32, by decide⟩)) (R.ofQ ⟨3217359, 1048576, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb308_16 : R.Le (R.ofQ ⟨21548439, 1048576, by decide⟩) (R.exp (R.ofQ ⟨195, 64, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk308_16 : pcChk sa308_16 sb308_16 ⟨5, 16, by decide⟩ ⟨81, 256, by decide⟩ ⟨3801929, 1048576, by decide⟩ ⟨3217359, 1048576, by decide⟩ ⟨21548439, 1048576, by decide⟩ (zdBox2 sa308_16 sb308_16 t308_16 zd308_16) = true := by decide +kernel

theorem qb308_17 {x : R} (h1 : R.Le (R.ofQ sa308_17) x) (h2 : R.Le x (R.ofQ sb308_17)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (308 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (308 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (308 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (308 : Q)⟩ hs hS a) (zdBox2 sa308_17 sb308_17 t308_17 zd308_17) :=
  zseg_box zd308_17 (by have h := zc308_17; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs308_17 h1 h2 hs hS a
theorem ea308_17 : R.Le (R.exp (R.ofQ ⟨9, 8, by decide⟩)) (R.ofQ ⟨1644635, 524288, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb308_17 : R.Le (R.ofQ ⟨20827429, 1048576, by decide⟩) (R.exp (R.ofQ ⟨193, 64, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk308_17 : pcChk sa308_17 sb308_17 ⟨81, 256, by decide⟩ ⟨41, 128, by decide⟩ ⟨3718317, 1048576, by decide⟩ ⟨1644635, 524288, by decide⟩ ⟨20827429, 1048576, by decide⟩ (zdBox2 sa308_17 sb308_17 t308_17 zd308_17) = true := by decide +kernel

theorem qb308_18 {x : R} (h1 : R.Le (R.ofQ sa308_18) x) (h2 : R.Le x (R.ofQ sb308_18)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (308 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (308 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (308 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (308 : Q)⟩ hs hS a) (zdBox2 sa308_18 sb308_18 t308_18 zd308_18) :=
  zseg_box zd308_18 (by have h := zc308_18; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs308_18 h1 h2 hs hS a
theorem ea308_18 : R.Le (R.exp (R.ofQ ⟨73, 64, by decide⟩)) (R.ofQ ⟨3357605, 1048576, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb308_18 : R.Le (R.ofQ ⟨10070059, 524288, by decide⟩) (R.exp (R.ofQ ⟨191, 64, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk308_18 : pcChk sa308_18 sb308_18 ⟨41, 128, by decide⟩ ⟨83, 256, by decide⟩ ⟨3636991, 1048576, by decide⟩ ⟨3357605, 1048576, by decide⟩ ⟨10070059, 524288, by decide⟩ (zdBox2 sa308_18 sb308_18 t308_18 zd308_18) = true := by decide +kernel

theorem qb308_19 {x : R} (h1 : R.Le (R.ofQ sa308_19) x) (h2 : R.Le x (R.ofQ sb308_19)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (308 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (308 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (308 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (308 : Q)⟩ hs hS a) (zdBox2 sa308_19 sb308_19 t308_19 zd308_19) :=
  zseg_box zd308_19 (by have h := zc308_19; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs308_19 h1 h2 hs hS a
theorem ea308_19 : R.Le (R.exp (R.ofQ ⟨37, 32, by decide⟩)) (R.ofQ ⟨1711211, 524288, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb308_19 : R.Le (R.ofQ ⟨19484697, 1048576, by decide⟩) (R.exp (R.ofQ ⟨189, 64, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk308_19 : pcChk sa308_19 sb308_19 ⟨83, 256, by decide⟩ ⟨21, 64, by decide⟩ ⟨1778939, 524288, by decide⟩ ⟨1711211, 524288, by decide⟩ ⟨19484697, 1048576, by decide⟩ (zdBox2 sa308_19 sb308_19 t308_19 zd308_19) = true := by decide +kernel

theorem qb308_20 {x : R} (h1 : R.Le (R.ofQ sa308_20) x) (h2 : R.Le x (R.ofQ sb308_20)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (308 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (308 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (308 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (308 : Q)⟩ hs hS a) (zdBox2 sa308_20 sb308_20 t308_20 zd308_20) :=
  zseg_box zd308_20 (by have h := zc308_20; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs308_20 h1 h2 hs hS a
theorem ea308_20 : R.Le (R.exp (R.ofQ ⟨75, 64, by decide⟩)) (R.ofQ ⟨870947, 262144, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb308_20 : R.Le (R.ofQ ⟨9429729, 524288, by decide⟩) (R.exp (R.ofQ ⟨93, 32, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk308_20 : pcChk sa308_20 sb308_20 ⟨21, 64, by decide⟩ ⟨85, 256, by decide⟩ ⟨3480907, 1048576, by decide⟩ ⟨870947, 262144, by decide⟩ ⟨9429729, 524288, by decide⟩ (zdBox2 sa308_20 sb308_20 t308_20 zd308_20) = true := by decide +kernel

theorem qb308_21 {x : R} (h1 : R.Le (R.ofQ sa308_21) x) (h2 : R.Le x (R.ofQ sb308_21)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (308 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (308 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (308 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (308 : Q)⟩ hs hS a) (zdBox2 sa308_21 sb308_21 t308_21 zd308_21) :=
  zseg_box zd308_21 (by have h := zc308_21; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs308_21 h1 h2 hs hS a
theorem ea308_21 : R.Le (R.exp (R.ofQ ⟨51, 64, by decide⟩)) (R.ofQ ⟨2364837, 1048576, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb308_21 : R.Le (R.ofQ ⟨11273977, 524288, by decide⟩) (R.exp (R.ofQ ⟨99, 32, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk308_21 : pcChk sa308_21 sb308_21 ⟨85, 256, by decide⟩ ⟨87, 256, by decide⟩ ⟨3748113, 1048576, by decide⟩ ⟨2364837, 1048576, by decide⟩ ⟨11273977, 524288, by decide⟩ (zdBox2 sa308_21 sb308_21 t308_21 zd308_21) = true := by decide +kernel

theorem qb308_22 {x : R} (h1 : R.Le (R.ofQ sa308_22) x) (h2 : R.Le x (R.ofQ sb308_22)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (308 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (308 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (308 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (308 : Q)⟩ hs hS a) (zdBox2 sa308_22 sb308_22 t308_22 zd308_22) :=
  zseg_box zd308_22 (by have h := zc308_22; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs308_22 h1 h2 hs hS a
theorem ea308_22 : R.Le (R.exp (R.ofQ ⟨55, 64, by decide⟩)) (R.ofQ ⟨2539297, 1048576, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb308_22 : R.Le (R.ofQ ⟨20951973, 1048576, by decide⟩) (R.exp (R.ofQ ⟨193, 64, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk308_22 : pcChk sa308_22 sb308_22 ⟨87, 256, by decide⟩ ⟨89, 256, by decide⟩ ⟨3575703, 1048576, by decide⟩ ⟨2539297, 1048576, by decide⟩ ⟨20951973, 1048576, by decide⟩ (zdBox2 sa308_22 sb308_22 t308_22 zd308_22) = true := by decide +kernel

theorem qb308_23 {x : R} (h1 : R.Le (R.ofQ sa308_23) x) (h2 : R.Le x (R.ofQ sb308_23)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (308 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (308 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (308 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (308 : Q)⟩ hs hS a) (zdBox2 sa308_23 sb308_23 t308_23 zd308_23) :=
  zseg_box zd308_23 (by have h := zc308_23; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs308_23 h1 h2 hs hS a
theorem ea308_23 : R.Le (R.exp (R.ofQ ⟨59, 64, by decide⟩)) (R.ofQ ⟨2700159, 1048576, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb308_23 : R.Le (R.ofQ ⟨19511325, 1048576, by decide⟩) (R.exp (R.ofQ ⟨189, 64, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk308_23 : pcChk sa308_23 sb308_23 ⟨89, 256, by decide⟩ ⟨91, 256, by decide⟩ ⟨3413273, 1048576, by decide⟩ ⟨2700159, 1048576, by decide⟩ ⟨19511325, 1048576, by decide⟩ (zdBox2 sa308_23 sb308_23 t308_23 zd308_23) = true := by decide +kernel

theorem qb308_24 {x : R} (h1 : R.Le (R.ofQ sa308_24) x) (h2 : R.Le x (R.ofQ sb308_24)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (308 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (308 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (308 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (308 : Q)⟩ hs hS a) (zdBox2 sa308_24 sb308_24 t308_24 zd308_24) :=
  zseg_box zd308_24 (by have h := zc308_24; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs308_24 h1 h2 hs hS a
theorem ea308_24 : R.Le (R.exp (R.ofQ ⟨31, 32, by decide⟩)) (R.ofQ ⟨711849, 262144, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb308_24 : R.Le (R.ofQ ⟨9104353, 524288, by decide⟩) (R.exp (R.ofQ ⟨23, 8, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk308_24 : pcChk sa308_24 sb308_24 ⟨91, 256, by decide⟩ ⟨93, 256, by decide⟩ ⟨1630071, 524288, by decide⟩ ⟨711849, 262144, by decide⟩ ⟨9104353, 524288, by decide⟩ (zdBox2 sa308_24 sb308_24 t308_24 zd308_24) = true := by decide +kernel

theorem qb308_25 {x : R} (h1 : R.Le (R.ofQ sa308_25) x) (h2 : R.Le x (R.ofQ sb308_25)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (308 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (308 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (308 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (308 : Q)⟩ hs hS a) (zdBox2 sa308_25 sb308_25 t308_25 zd308_25) :=
  zseg_box zd308_25 (by have h := zc308_25; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs308_25 h1 h2 hs hS a
theorem ea308_25 : R.Le (R.exp (R.ofQ ⟨65, 64, by decide⟩)) (R.ofQ ⟨2981201, 1048576, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb308_25 : R.Le (R.ofQ ⟨17028901, 1048576, by decide⟩) (R.exp (R.ofQ ⟨45, 16, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk308_25 : pcChk sa308_25 sb308_25 ⟨93, 256, by decide⟩ ⟨95, 256, by decide⟩ ⟨1557839, 524288, by decide⟩ ⟨2981201, 1048576, by decide⟩ ⟨17028901, 1048576, by decide⟩ (zdBox2 sa308_25 sb308_25 t308_25 zd308_25) = true := by decide +kernel

theorem qb308_26 {x : R} (h1 : R.Le (R.ofQ sa308_26) x) (h2 : R.Le x (R.ofQ sb308_26)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (308 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (308 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (308 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (308 : Q)⟩ hs hS a) (zdBox2 sa308_26 sb308_26 t308_26 zd308_26) :=
  zseg_box zd308_26 (by have h := zc308_26; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs308_26 h1 h2 hs hS a
theorem ea308_26 : R.Le (R.exp (R.ofQ ⟨17, 16, by decide⟩)) (R.ofQ ⟨1550969, 524288, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb308_26 : R.Le (R.ofQ ⟨3989635, 262144, by decide⟩) (R.exp (R.ofQ ⟨11, 4, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk308_26 : pcChk sa308_26 sb308_26 ⟨95, 256, by decide⟩ ⟨97, 256, by decide⟩ ⟨2979299, 1048576, by decide⟩ ⟨1550969, 524288, by decide⟩ ⟨3989635, 262144, by decide⟩ (zdBox2 sa308_26 sb308_26 t308_26 zd308_26) = true := by decide +kernel

theorem qb308_27 {x : R} (h1 : R.Le (R.ofQ sa308_27) x) (h2 : R.Le x (R.ofQ sb308_27)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (308 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (308 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (308 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (308 : Q)⟩ hs hS a) (zdBox2 sa308_27 sb308_27 t308_27 zd308_27) :=
  zseg_box zd308_27 (by have h := zc308_27; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs308_27 h1 h2 hs hS a
theorem ea308_27 : R.Le (R.exp (R.ofQ ⟨35, 32, by decide⟩)) (R.ofQ ⟨3210087, 1048576, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb308_27 : R.Le (R.ofQ ⟨936615, 65536, by decide⟩) (R.exp (R.ofQ ⟨43, 16, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk308_27 : pcChk sa308_27 sb308_27 ⟨97, 256, by decide⟩ ⟨99, 256, by decide⟩ ⟨1425233, 524288, by decide⟩ ⟨3210087, 1048576, by decide⟩ ⟨936615, 65536, by decide⟩ (zdBox2 sa308_27 sb308_27 t308_27 zd308_27) = true := by decide +kernel

theorem qb308_28 {x : R} (h1 : R.Le (R.ofQ sa308_28) x) (h2 : R.Le x (R.ofQ sb308_28)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (308 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (308 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (308 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (308 : Q)⟩ hs hS a) (zdBox2 sa308_28 sb308_28 t308_28 zd308_28) :=
  zseg_box zd308_28 (by have h := zc308_28; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs308_28 h1 h2 hs hS a
theorem ea308_28 : R.Le (R.exp (R.ofQ ⟨9, 8, by decide⟩)) (R.ofQ ⟨3306217, 1048576, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb308_28 : R.Le (R.ofQ ⟨14100421, 1048576, by decide⟩) (R.exp (R.ofQ ⟨21, 8, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk308_28 : pcChk sa308_28 sb308_28 ⟨99, 256, by decide⟩ ⟨101, 256, by decide⟩ ⟨1364341, 524288, by decide⟩ ⟨3306217, 1048576, by decide⟩ ⟨14100421, 1048576, by decide⟩ (zdBox2 sa308_28 sb308_28 t308_28 zd308_28) = true := by decide +kernel

theorem qb308_29 {x : R} (h1 : R.Le (R.ofQ sa308_29) x) (h2 : R.Le x (R.ofQ sb308_29)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (308 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (308 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (308 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (308 : Q)⟩ hs hS a) (zdBox2 sa308_29 sb308_29 t308_29 zd308_29) :=
  zseg_box zd308_29 (by have h := zc308_29; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs308_29 h1 h2 hs hS a
theorem ea308_29 : R.Le (R.exp (R.ofQ ⟨37, 32, by decide⟩)) (R.ofQ ⟨3390949, 1048576, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb308_29 : R.Le (R.ofQ ⟨830819, 65536, by decide⟩) (R.exp (R.ofQ ⟨41, 16, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk308_29 : pcChk sa308_29 sb308_29 ⟨101, 256, by decide⟩ ⟨103, 256, by decide⟩ ⟨2613485, 1048576, by decide⟩ ⟨3390949, 1048576, by decide⟩ ⟨830819, 65536, by decide⟩ (zdBox2 sa308_29 sb308_29 t308_29 zd308_29) = true := by decide +kernel

theorem qb308_30 {x : R} (h1 : R.Le (R.ofQ sa308_30) x) (h2 : R.Le x (R.ofQ sb308_30)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (308 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (308 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (308 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (308 : Q)⟩ hs hS a) (zdBox2 sa308_30 sb308_30 t308_30 zd308_30) :=
  zseg_box zd308_30 (by have h := zc308_30; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs308_30 h1 h2 hs hS a
theorem ea308_30 : R.Le (R.exp (R.ofQ ⟨75, 64, by decide⟩)) (R.ofQ ⟨3464941, 1048576, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb308_30 : R.Le (R.ofQ ⟨6277891, 524288, by decide⟩) (R.exp (R.ofQ ⟨5, 2, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk308_30 : pcChk sa308_30 sb308_30 ⟨103, 256, by decide⟩ ⟨105, 256, by decide⟩ ⟨2504449, 1048576, by decide⟩ ⟨3464941, 1048576, by decide⟩ ⟨6277891, 524288, by decide⟩ (zdBox2 sa308_30 sb308_30 t308_30 zd308_30) = true := by decide +kernel

theorem qb308_31 {x : R} (h1 : R.Le (R.ofQ sa308_31) x) (h2 : R.Le x (R.ofQ sb308_31)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (308 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (308 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (308 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (308 : Q)⟩ hs hS a) (zdBox2 sa308_31 sb308_31 t308_31 zd308_31) :=
  zseg_box zd308_31 (by have h := zc308_31; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs308_31 h1 h2 hs hS a
theorem ea308_31 : R.Le (R.exp (R.ofQ ⟨27, 32, by decide⟩)) (R.ofQ ⟨1256751, 524288, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb308_31 : R.Le (R.ofQ ⟨14735525, 1048576, by decide⟩) (R.exp (R.ofQ ⟨171, 64, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk308_31 : pcChk sa308_31 sb308_31 ⟨105, 256, by decide⟩ ⟨109, 256, by decide⟩ ⟨1339689, 524288, by decide⟩ ⟨1256751, 524288, by decide⟩ ⟨14735525, 1048576, by decide⟩ (zdBox2 sa308_31 sb308_31 t308_31 zd308_31) = true := by decide +kernel

theorem qb308_32 {x : R} (h1 : R.Le (R.ofQ sa308_32) x) (h2 : R.Le x (R.ofQ sb308_32)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (308 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (308 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (308 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (308 : Q)⟩ hs hS a) (zdBox2 sa308_32 sb308_32 t308_32 zd308_32) :=
  zseg_box zd308_32 (by have h := zc308_32; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs308_32 h1 h2 hs hS a
theorem ea308_32 : R.Le (R.exp (R.ofQ ⟨15, 16, by decide⟩)) (R.ofQ ⟨85521, 32768, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb308_32 : R.Le (R.ofQ ⟨12973069, 1048576, by decide⟩) (R.exp (R.ofQ ⟨81, 32, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk308_32 : pcChk sa308_32 sb308_32 ⟨109, 256, by decide⟩ ⟨113, 256, by decide⟩ ⟨2445493, 1048576, by decide⟩ ⟨85521, 32768, by decide⟩ ⟨12973069, 1048576, by decide⟩ (zdBox2 sa308_32 sb308_32 t308_32 zd308_32) = true := by decide +kernel

theorem qb308_33 {x : R} (h1 : R.Le (R.ofQ sa308_33) x) (h2 : R.Le x (R.ofQ sb308_33)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (308 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (308 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (308 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (308 : Q)⟩ hs hS a) (zdBox2 sa308_33 sb308_33 t308_33 zd308_33) :=
  zseg_box zd308_33 (by have h := zc308_33; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs308_33 h1 h2 hs hS a
theorem ea308_33 : R.Le (R.exp (R.ofQ (1 : Q))) (R.ofQ ⟨729059, 262144, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb308_33 : R.Le (R.ofQ ⟨359985, 32768, by decide⟩) (R.exp (R.ofQ ⟨155, 64, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk308_33 : pcChk sa308_33 sb308_33 ⟨113, 256, by decide⟩ ⟨117, 256, by decide⟩ ⟨2237567, 1048576, by decide⟩ ⟨729059, 262144, by decide⟩ ⟨359985, 32768, by decide⟩ (zdBox2 sa308_33 sb308_33 t308_33 zd308_33) = true := by decide +kernel

theorem qb308_34 {x : R} (h1 : R.Le (R.ofQ sa308_34) x) (h2 : R.Le x (R.ofQ sb308_34)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (308 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (308 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (308 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (308 : Q)⟩ hs hS a) (zdBox2 sa308_34 sb308_34 t308_34 zd308_34) :=
  zseg_box zd308_34 (by have h := zc308_34; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs308_34 h1 h2 hs hS a
theorem ea308_34 : R.Le (R.exp (R.ofQ ⟨67, 64, by decide⟩)) (R.ofQ ⟨3056375, 1048576, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb308_34 : R.Le (R.ofQ ⟨1289001, 131072, by decide⟩) (R.exp (R.ofQ ⟨37, 16, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk308_34 : pcChk sa308_34 sb308_34 ⟨117, 256, by decide⟩ ⟨121, 256, by decide⟩ ⟨513047, 262144, by decide⟩ ⟨3056375, 1048576, by decide⟩ ⟨1289001, 131072, by decide⟩ (zdBox2 sa308_34 sb308_34 t308_34 zd308_34) = true := by decide +kernel

theorem qb308_35 {x : R} (h1 : R.Le (R.ofQ sa308_35) x) (h2 : R.Le x (R.ofQ sb308_35)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (308 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (308 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (308 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (308 : Q)⟩ hs hS a) (zdBox2 sa308_35 sb308_35 t308_35 zd308_35) :=
  zseg_box zd308_35 (by have h := zc308_35; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs308_35 h1 h2 hs hS a
theorem ea308_35 : R.Le (R.exp (R.ofQ ⟨69, 64, by decide⟩)) (R.ofQ ⟨3161723, 1048576, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb308_35 : R.Le (R.ofQ ⟨2325413, 262144, by decide⟩) (R.exp (R.ofQ ⟨141, 64, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk308_35 : pcChk sa308_35 sb308_35 ⟨121, 256, by decide⟩ ⟨125, 256, by decide⟩ ⟨1886443, 1048576, by decide⟩ ⟨3161723, 1048576, by decide⟩ ⟨2325413, 262144, by decide⟩ (zdBox2 sa308_35 sb308_35 t308_35 zd308_35) = true := by decide +kernel

theorem qb308_36 {x : R} (h1 : R.Le (R.ofQ sa308_36) x) (h2 : R.Le x (R.ofQ sb308_36)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (308 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (308 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (308 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (308 : Q)⟩ hs hS a) (zdBox2 sa308_36 sb308_36 t308_36 zd308_36) :=
  zseg_box zd308_36 (by have h := zc308_36; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs308_36 h1 h2 hs hS a
theorem ea308_36 : R.Le (R.exp (R.ofQ ⟨71, 64, by decide⟩)) (R.ofQ ⟨3236929, 1048576, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb308_36 : R.Le (R.ofQ ⟨8450251, 1048576, by decide⟩) (R.exp (R.ofQ ⟨135, 64, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk308_36 : pcChk sa308_36 sb308_36 ⟨125, 256, by decide⟩ ⟨129, 256, by decide⟩ ⟨1737845, 1048576, by decide⟩ ⟨3236929, 1048576, by decide⟩ ⟨8450251, 1048576, by decide⟩ (zdBox2 sa308_36 sb308_36 t308_36 zd308_36) = true := by decide +kernel

theorem qb308_37 {x : R} (h1 : R.Le (R.ofQ sa308_37) x) (h2 : R.Le x (R.ofQ sb308_37)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (308 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (308 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (308 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (308 : Q)⟩ hs hS a) (zdBox2 sa308_37 sb308_37 t308_37 zd308_37) :=
  zseg_box zd308_37 (by have h := zc308_37; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs308_37 h1 h2 hs hS a
theorem ea308_37 : R.Le (R.exp (R.ofQ ⟨55, 64, by decide⟩)) (R.ofQ ⟨2524745, 1048576, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb308_37 : R.Le (R.ofQ ⟨9296677, 1048576, by decide⟩) (R.exp (R.ofQ ⟨141, 64, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk308_37 : pcChk sa308_37 sb308_37 ⟨129, 256, by decide⟩ ⟨137, 256, by decide⟩ ⟨1794537, 1048576, by decide⟩ ⟨2524745, 1048576, by decide⟩ ⟨9296677, 1048576, by decide⟩ (zdBox2 sa308_37 sb308_37 t308_37 zd308_37) = true := by decide +kernel

theorem qb308_38 {x : R} (h1 : R.Le (R.ofQ sa308_38) x) (h2 : R.Le x (R.ofQ sb308_38)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (308 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (308 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (308 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (308 : Q)⟩ hs hS a) (zdBox2 sa308_38 sb308_38 t308_38 zd308_38) :=
  zseg_box zd308_38 (by have h := zc308_38; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs308_38 h1 h2 hs hS a
theorem ea308_38 : R.Le (R.exp (R.ofQ ⟨15, 16, by decide⟩)) (R.ofQ ⟨2729647, 1048576, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb308_38 : R.Le (R.ofQ ⟨7619395, 1048576, by decide⟩) (R.exp (R.ofQ (2 : Q))) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk308_38 : pcChk sa308_38 sb308_38 ⟨137, 256, by decide⟩ ⟨145, 256, by decide⟩ ⟨1513221, 1048576, by decide⟩ ⟨2729647, 1048576, by decide⟩ ⟨7619395, 1048576, by decide⟩ (zdBox2 sa308_38 sb308_38 t308_38 zd308_38) = true := by decide +kernel

theorem qb308_39 {x : R} (h1 : R.Le (R.ofQ sa308_39) x) (h2 : R.Le x (R.ofQ sb308_39)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (308 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (308 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (308 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (308 : Q)⟩ hs hS a) (zdBox2 sa308_39 sb308_39 t308_39 zd308_39) :=
  zseg_box zd308_39 (by have h := zc308_39; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs308_39 h1 h2 hs hS a
theorem ea308_39 : R.Le (R.exp (R.ofQ ⟨31, 32, by decide⟩)) (R.ofQ ⟨2837191, 1048576, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb308_39 : R.Le (R.ofQ ⟨3210473, 524288, by decide⟩) (R.exp (R.ofQ ⟨117, 64, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk308_39 : pcChk sa308_39 sb308_39 ⟨145, 256, by decide⟩ ⟨153, 256, by decide⟩ ⟨1287973, 1048576, by decide⟩ ⟨2837191, 1048576, by decide⟩ ⟨3210473, 524288, by decide⟩ (zdBox2 sa308_39 sb308_39 t308_39 zd308_39) = true := by decide +kernel

theorem qb308_40 {x : R} (h1 : R.Le (R.ofQ sa308_40) x) (h2 : R.Le x (R.ofQ sb308_40)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (308 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (308 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (308 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (308 : Q)⟩ hs hS a) (zdBox2 sa308_40 sb308_40 t308_40 zd308_40) :=
  zseg_box zd308_40 (by have h := zc308_40; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs308_40 h1 h2 hs hS a
theorem ea308_40 : R.Le (R.exp (R.ofQ ⟨63, 64, by decide⟩)) (R.ofQ ⟨718611, 262144, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb308_40 : R.Le (R.ofQ ⟨2769831, 524288, by decide⟩) (R.exp (R.ofQ ⟨27, 16, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk308_40 : pcChk sa308_40 sb308_40 ⟨153, 256, by decide⟩ ⟨161, 256, by decide⟩ ⟨1105547, 1048576, by decide⟩ ⟨718611, 262144, by decide⟩ ⟨2769831, 524288, by decide⟩ (zdBox2 sa308_40 sb308_40 t308_40 zd308_40) = true := by decide +kernel

theorem qb308_41 {x : R} (h1 : R.Le (R.ofQ sa308_41) x) (h2 : R.Le x (R.ofQ sb308_41)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (308 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (308 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (308 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (308 : Q)⟩ hs hS a) (zdBox2 sa308_41 sb308_41 t308_41 zd308_41) :=
  zseg_box zd308_41 (by have h := zc308_41; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs308_41 h1 h2 hs hS a
theorem ea308_41 : R.Le (R.exp (R.ofQ ⟨63, 64, by decide⟩)) (R.ofQ ⟨1431551, 524288, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb308_41 : R.Le (R.ofQ ⟨2436849, 524288, by decide⟩) (R.exp (R.ofQ ⟨25, 16, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk308_41 : pcChk sa308_41 sb308_41 ⟨161, 256, by decide⟩ ⟨169, 256, by decide⟩ ⟨239049, 262144, by decide⟩ ⟨1431551, 524288, by decide⟩ ⟨2436849, 524288, by decide⟩ (zdBox2 sa308_41 sb308_41 t308_41 zd308_41) = true := by decide +kernel

theorem qb308_42 {x : R} (h1 : R.Le (R.ofQ sa308_42) x) (h2 : R.Le x (R.ofQ sb308_42)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (308 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (308 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (308 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (308 : Q)⟩ hs hS a) (zdBox2 sa308_42 sb308_42 t308_42 zd308_42) :=
  zseg_box zd308_42 (by have h := zc308_42; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs308_42 h1 h2 hs hS a
theorem ea308_42 : R.Le (R.exp (R.ofQ ⟨31, 32, by decide⟩)) (R.ofQ ⟨352439, 131072, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb308_42 : R.Le (R.ofQ ⟨1089369, 262144, by decide⟩) (R.exp (R.ofQ ⟨93, 64, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk308_42 : pcChk sa308_42 sb308_42 ⟨169, 256, by decide⟩ ⟨177, 256, by decide⟩ ⟨832675, 1048576, by decide⟩ ⟨352439, 131072, by decide⟩ ⟨1089369, 262144, by decide⟩ (zdBox2 sa308_42 sb308_42 t308_42 zd308_42) = true := by decide +kernel

theorem qb308_43 {x : R} (h1 : R.Le (R.ofQ sa308_43) x) (h2 : R.Le x (R.ofQ sb308_43)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (308 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (308 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (308 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (308 : Q)⟩ hs hS a) (zdBox2 sa308_43 sb308_43 t308_43 zd308_43) :=
  zseg_box zd308_43 (by have h := zc308_43; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs308_43 h1 h2 hs hS a
theorem ea308_43 : R.Le (R.exp (R.ofQ ⟨15, 16, by decide⟩)) (R.ofQ ⟨2755537, 1048576, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb308_43 : R.Le (R.ofQ ⟨1973941, 524288, by decide⟩) (R.exp (R.ofQ ⟨43, 32, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk308_43 : pcChk sa308_43 sb308_43 ⟨177, 256, by decide⟩ ⟨185, 256, by decide⟩ ⟨45597, 65536, by decide⟩ ⟨2755537, 1048576, by decide⟩ ⟨1973941, 524288, by decide⟩ (zdBox2 sa308_43 sb308_43 t308_43 zd308_43) = true := by decide +kernel

theorem qb308_44 {x : R} (h1 : R.Le (R.ofQ sa308_44) x) (h2 : R.Le x (R.ofQ sb308_44)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (308 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (308 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (308 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (308 : Q)⟩ hs hS a) (zdBox2 sa308_44 sb308_44 t308_44 zd308_44) :=
  zseg_box zd308_44 (by have h := zc308_44; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs308_44 h1 h2 hs hS a
theorem ea308_44 : R.Le (R.exp (R.ofQ ⟨59, 64, by decide⟩)) (R.ofQ ⟨1339787, 524288, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb308_44 : R.Le (R.ofQ ⟨1807991, 524288, by decide⟩) (R.exp (R.ofQ ⟨81, 64, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk308_44 : pcChk sa308_44 sb308_44 ⟨185, 256, by decide⟩ ⟨193, 256, by decide⟩ ⟨642707, 1048576, by decide⟩ ⟨1339787, 524288, by decide⟩ ⟨1807991, 524288, by decide⟩ (zdBox2 sa308_44 sb308_44 t308_44 zd308_44) = true := by decide +kernel

theorem qb308_45 {x : R} (h1 : R.Le (R.ofQ sa308_45) x) (h2 : R.Le x (R.ofQ sb308_45)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (308 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (308 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (308 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (308 : Q)⟩ hs hS a) (zdBox2 sa308_45 sb308_45 t308_45 zd308_45) :=
  zseg_box zd308_45 (by have h := zc308_45; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs308_45 h1 h2 hs hS a
theorem ea308_45 : R.Le (R.exp (R.ofQ ⟨57, 64, by decide⟩)) (R.ofQ ⟨1298719, 524288, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb308_45 : R.Le (R.ofQ ⟨1670987, 524288, by decide⟩) (R.exp (R.ofQ ⟨19, 16, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk308_45 : pcChk sa308_45 sb308_45 ⟨193, 256, by decide⟩ ⟨201, 256, by decide⟩ ⟨284495, 524288, by decide⟩ ⟨1298719, 524288, by decide⟩ ⟨1670987, 524288, by decide⟩ (zdBox2 sa308_45 sb308_45 t308_45 zd308_45) = true := by decide +kernel

theorem qb308_46 {x : R} (h1 : R.Le (R.ofQ sa308_46) x) (h2 : R.Le x (R.ofQ sb308_46)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (308 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (308 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (308 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (308 : Q)⟩ hs hS a) (zdBox2 sa308_46 sb308_46 t308_46 zd308_46) :=
  zseg_box zd308_46 (by have h := zc308_46; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs308_46 h1 h2 hs hS a
theorem ea308_46 : R.Le (R.exp (R.ofQ ⟨27, 32, by decide⟩)) (R.ofQ ⟨1256541, 524288, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb308_46 : R.Le (R.ofQ ⟨3112031, 1048576, by decide⟩) (R.exp (R.ofQ ⟨71, 64, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk308_46 : pcChk sa308_46 sb308_46 ⟨201, 256, by decide⟩ ⟨209, 256, by decide⟩ ⟨63245, 131072, by decide⟩ ⟨1256541, 524288, by decide⟩ ⟨3112031, 1048576, by decide⟩ (zdBox2 sa308_46 sb308_46 t308_46 zd308_46) = true := by decide +kernel

theorem qb308_47 {x : R} (h1 : R.Le (R.ofQ sa308_47) x) (h2 : R.Le x (R.ofQ sb308_47)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (308 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (308 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (308 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (308 : Q)⟩ hs hS a) (zdBox2 sa308_47 sb308_47 t308_47 zd308_47) :=
  zseg_box zd308_47 (by have h := zc308_47; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs308_47 h1 h2 hs hS a
theorem ea308_47 : R.Le (R.exp (R.ofQ ⟨13, 16, by decide⟩)) (R.ofQ ⟨2429135, 1048576, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb308_47 : R.Le (R.ofQ ⟨2916319, 1048576, by decide⟩) (R.exp (R.ofQ ⟨67, 64, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk308_47 : pcChk sa308_47 sb308_47 ⟨209, 256, by decide⟩ ⟨217, 256, by decide⟩ ⟨225857, 524288, by decide⟩ ⟨2429135, 1048576, by decide⟩ ⟨2916319, 1048576, by decide⟩ (zdBox2 sa308_47 sb308_47 t308_47 zd308_47) = true := by decide +kernel

theorem qb308_48 {x : R} (h1 : R.Le (R.ofQ sa308_48) x) (h2 : R.Le x (R.ofQ sb308_48)) {j S : Nat}
    (hs : ZStrip j ⟨x, R.ofQ (308 : Q)⟩) (hS : R.Le (norm ⟨x, R.ofQ (308 : Q)⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ (308 : Q)⟩ (ofR (R.ofQ 1))) :
    InZB (zetaC j S ⟨x, R.ofQ (308 : Q)⟩ hs hS a) (zdBox2 sa308_48 sb308_48 t308_48 zd308_48) :=
  zseg_box zd308_48 (by have h := zc308_48; simp only [zcert2, Bool.and_eq_true] at h; exact h.1) tcs308_48 h1 h2 hs hS a
theorem ea308_48 : R.Le (R.exp (R.ofQ ⟨25, 32, by decide⟩)) (R.ofQ ⟨2347295, 1048576, by decide⟩) :=
  R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))
theorem eb308_48 : R.Le (R.ofQ ⟨1373851, 524288, by decide⟩) (R.exp (R.ofQ ⟨63, 64, by decide⟩)) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge _ (K := 30) (by decide))
theorem pk308_48 : pcChk sa308_48 sb308_48 ⟨217, 256, by decide⟩ ⟨17, 20, by decide⟩ ⟨404747, 1048576, by decide⟩ ⟨2347295, 1048576, by decide⟩ ⟨1373851, 524288, by decide⟩ (zdBox2 sa308_48 sb308_48 t308_48 zd308_48) = true := by decide +kernel

/-- The pieces `(q, α/2, β/2)` over `t ∈ [1/4, 17/20]`. -/
def pl308 : List (Q × Q × Q) := [
  (⟨33, 128, by decide⟩, qhalf * ⟨15, 32, by decide⟩, qhalf * ⟨231, 64, by decide⟩),
  (⟨67, 256, by decide⟩, qhalf * ⟨17, 32, by decide⟩, qhalf * ⟨229, 64, by decide⟩),
  (⟨17, 64, by decide⟩, qhalf * ⟨19, 32, by decide⟩, qhalf * ⟨113, 32, by decide⟩),
  (⟨69, 256, by decide⟩, qhalf * ⟨21, 32, by decide⟩, qhalf * ⟨7, 2, by decide⟩),
  (⟨35, 128, by decide⟩, qhalf * ⟨45, 64, by decide⟩, qhalf * ⟨221, 64, by decide⟩),
  (⟨71, 256, by decide⟩, qhalf * ⟨49, 64, by decide⟩, qhalf * ⟨109, 32, by decide⟩),
  (⟨9, 32, by decide⟩, qhalf * ⟨13, 16, by decide⟩, qhalf * ⟨27, 8, by decide⟩),
  (⟨73, 256, by decide⟩, qhalf * ⟨27, 32, by decide⟩, qhalf * ⟨107, 32, by decide⟩),
  (⟨37, 128, by decide⟩, qhalf * ⟨57, 64, by decide⟩, qhalf * ⟨211, 64, by decide⟩),
  (⟨75, 256, by decide⟩, qhalf * ⟨59, 64, by decide⟩, qhalf * ⟨209, 64, by decide⟩),
  (⟨19, 64, by decide⟩, qhalf * ⟨61, 64, by decide⟩, qhalf * ⟨103, 32, by decide⟩),
  (⟨77, 256, by decide⟩, qhalf * ⟨63, 64, by decide⟩, qhalf * ⟨51, 16, by decide⟩),
  (⟨39, 128, by decide⟩, qhalf * ⟨65, 64, by decide⟩, qhalf * ⟨101, 32, by decide⟩),
  (⟨79, 256, by decide⟩, qhalf * ⟨67, 64, by decide⟩, qhalf * ⟨199, 64, by decide⟩),
  (⟨5, 16, by decide⟩, qhalf * ⟨69, 64, by decide⟩, qhalf * ⟨197, 64, by decide⟩),
  (⟨81, 256, by decide⟩, qhalf * ⟨35, 32, by decide⟩, qhalf * ⟨195, 64, by decide⟩),
  (⟨41, 128, by decide⟩, qhalf * ⟨9, 8, by decide⟩, qhalf * ⟨193, 64, by decide⟩),
  (⟨83, 256, by decide⟩, qhalf * ⟨73, 64, by decide⟩, qhalf * ⟨191, 64, by decide⟩),
  (⟨21, 64, by decide⟩, qhalf * ⟨37, 32, by decide⟩, qhalf * ⟨189, 64, by decide⟩),
  (⟨85, 256, by decide⟩, qhalf * ⟨75, 64, by decide⟩, qhalf * ⟨93, 32, by decide⟩),
  (⟨87, 256, by decide⟩, qhalf * ⟨51, 64, by decide⟩, qhalf * ⟨99, 32, by decide⟩),
  (⟨89, 256, by decide⟩, qhalf * ⟨55, 64, by decide⟩, qhalf * ⟨193, 64, by decide⟩),
  (⟨91, 256, by decide⟩, qhalf * ⟨59, 64, by decide⟩, qhalf * ⟨189, 64, by decide⟩),
  (⟨93, 256, by decide⟩, qhalf * ⟨31, 32, by decide⟩, qhalf * ⟨23, 8, by decide⟩),
  (⟨95, 256, by decide⟩, qhalf * ⟨65, 64, by decide⟩, qhalf * ⟨45, 16, by decide⟩),
  (⟨97, 256, by decide⟩, qhalf * ⟨17, 16, by decide⟩, qhalf * ⟨11, 4, by decide⟩),
  (⟨99, 256, by decide⟩, qhalf * ⟨35, 32, by decide⟩, qhalf * ⟨43, 16, by decide⟩),
  (⟨101, 256, by decide⟩, qhalf * ⟨9, 8, by decide⟩, qhalf * ⟨21, 8, by decide⟩),
  (⟨103, 256, by decide⟩, qhalf * ⟨37, 32, by decide⟩, qhalf * ⟨41, 16, by decide⟩),
  (⟨105, 256, by decide⟩, qhalf * ⟨75, 64, by decide⟩, qhalf * ⟨5, 2, by decide⟩),
  (⟨109, 256, by decide⟩, qhalf * ⟨27, 32, by decide⟩, qhalf * ⟨171, 64, by decide⟩),
  (⟨113, 256, by decide⟩, qhalf * ⟨15, 16, by decide⟩, qhalf * ⟨81, 32, by decide⟩),
  (⟨117, 256, by decide⟩, qhalf * (1 : Q), qhalf * ⟨155, 64, by decide⟩),
  (⟨121, 256, by decide⟩, qhalf * ⟨67, 64, by decide⟩, qhalf * ⟨37, 16, by decide⟩),
  (⟨125, 256, by decide⟩, qhalf * ⟨69, 64, by decide⟩, qhalf * ⟨141, 64, by decide⟩),
  (⟨129, 256, by decide⟩, qhalf * ⟨71, 64, by decide⟩, qhalf * ⟨135, 64, by decide⟩),
  (⟨137, 256, by decide⟩, qhalf * ⟨55, 64, by decide⟩, qhalf * ⟨141, 64, by decide⟩),
  (⟨145, 256, by decide⟩, qhalf * ⟨15, 16, by decide⟩, qhalf * (2 : Q)),
  (⟨153, 256, by decide⟩, qhalf * ⟨31, 32, by decide⟩, qhalf * ⟨117, 64, by decide⟩),
  (⟨161, 256, by decide⟩, qhalf * ⟨63, 64, by decide⟩, qhalf * ⟨27, 16, by decide⟩),
  (⟨169, 256, by decide⟩, qhalf * ⟨63, 64, by decide⟩, qhalf * ⟨25, 16, by decide⟩),
  (⟨177, 256, by decide⟩, qhalf * ⟨31, 32, by decide⟩, qhalf * ⟨93, 64, by decide⟩),
  (⟨185, 256, by decide⟩, qhalf * ⟨15, 16, by decide⟩, qhalf * ⟨43, 32, by decide⟩),
  (⟨193, 256, by decide⟩, qhalf * ⟨59, 64, by decide⟩, qhalf * ⟨81, 64, by decide⟩),
  (⟨201, 256, by decide⟩, qhalf * ⟨57, 64, by decide⟩, qhalf * ⟨19, 16, by decide⟩),
  (⟨209, 256, by decide⟩, qhalf * ⟨27, 32, by decide⟩, qhalf * ⟨71, 64, by decide⟩),
  (⟨217, 256, by decide⟩, qhalf * ⟨13, 16, by decide⟩, qhalf * ⟨67, 64, by decide⟩),
  (qr 17 19, qhalf * ⟨25, 32, by decide⟩, qhalf * ⟨63, 64, by decide⟩)]

abbrev px308 : Q × Q × Q := (⟨65, 256, by decide⟩, qhalf * ⟨9, 16, by decide⟩, qhalf * ⟨231, 64, by decide⟩)

theorem pcok308 : PcOK (fun t => logAbsU (zseg (308 : Q) 308 hh1_308 hhH_308) 1 (R.ofQ (qr 2 0) * t)) 1 (invSucc 3) (px308 :: pl308) :=
  ⟨by decide, by decide, piece_logbox hh1_308 hhH_308 qb308_0 pk308_0 ea308_0 eb308_0,
    ⟨by decide, by decide, piece_logbox hh1_308 hhH_308 qb308_1 pk308_1 ea308_1 eb308_1,
    ⟨by decide, by decide, piece_logbox hh1_308 hhH_308 qb308_2 pk308_2 ea308_2 eb308_2,
    ⟨by decide, by decide, piece_logbox hh1_308 hhH_308 qb308_3 pk308_3 ea308_3 eb308_3,
    ⟨by decide, by decide, piece_logbox hh1_308 hhH_308 qb308_4 pk308_4 ea308_4 eb308_4,
    ⟨by decide, by decide, piece_logbox hh1_308 hhH_308 qb308_5 pk308_5 ea308_5 eb308_5,
    ⟨by decide, by decide, piece_logbox hh1_308 hhH_308 qb308_6 pk308_6 ea308_6 eb308_6,
    ⟨by decide, by decide, piece_logbox hh1_308 hhH_308 qb308_7 pk308_7 ea308_7 eb308_7,
    ⟨by decide, by decide, piece_logbox hh1_308 hhH_308 qb308_8 pk308_8 ea308_8 eb308_8,
    ⟨by decide, by decide, piece_logbox hh1_308 hhH_308 qb308_9 pk308_9 ea308_9 eb308_9,
    ⟨by decide, by decide, piece_logbox hh1_308 hhH_308 qb308_10 pk308_10 ea308_10 eb308_10,
    ⟨by decide, by decide, piece_logbox hh1_308 hhH_308 qb308_11 pk308_11 ea308_11 eb308_11,
    ⟨by decide, by decide, piece_logbox hh1_308 hhH_308 qb308_12 pk308_12 ea308_12 eb308_12,
    ⟨by decide, by decide, piece_logbox hh1_308 hhH_308 qb308_13 pk308_13 ea308_13 eb308_13,
    ⟨by decide, by decide, piece_logbox hh1_308 hhH_308 qb308_14 pk308_14 ea308_14 eb308_14,
    ⟨by decide, by decide, piece_logbox hh1_308 hhH_308 qb308_15 pk308_15 ea308_15 eb308_15,
    ⟨by decide, by decide, piece_logbox hh1_308 hhH_308 qb308_16 pk308_16 ea308_16 eb308_16,
    ⟨by decide, by decide, piece_logbox hh1_308 hhH_308 qb308_17 pk308_17 ea308_17 eb308_17,
    ⟨by decide, by decide, piece_logbox hh1_308 hhH_308 qb308_18 pk308_18 ea308_18 eb308_18,
    ⟨by decide, by decide, piece_logbox hh1_308 hhH_308 qb308_19 pk308_19 ea308_19 eb308_19,
    ⟨by decide, by decide, piece_logbox hh1_308 hhH_308 qb308_20 pk308_20 ea308_20 eb308_20,
    ⟨by decide, by decide, piece_logbox hh1_308 hhH_308 qb308_21 pk308_21 ea308_21 eb308_21,
    ⟨by decide, by decide, piece_logbox hh1_308 hhH_308 qb308_22 pk308_22 ea308_22 eb308_22,
    ⟨by decide, by decide, piece_logbox hh1_308 hhH_308 qb308_23 pk308_23 ea308_23 eb308_23,
    ⟨by decide, by decide, piece_logbox hh1_308 hhH_308 qb308_24 pk308_24 ea308_24 eb308_24,
    ⟨by decide, by decide, piece_logbox hh1_308 hhH_308 qb308_25 pk308_25 ea308_25 eb308_25,
    ⟨by decide, by decide, piece_logbox hh1_308 hhH_308 qb308_26 pk308_26 ea308_26 eb308_26,
    ⟨by decide, by decide, piece_logbox hh1_308 hhH_308 qb308_27 pk308_27 ea308_27 eb308_27,
    ⟨by decide, by decide, piece_logbox hh1_308 hhH_308 qb308_28 pk308_28 ea308_28 eb308_28,
    ⟨by decide, by decide, piece_logbox hh1_308 hhH_308 qb308_29 pk308_29 ea308_29 eb308_29,
    ⟨by decide, by decide, piece_logbox hh1_308 hhH_308 qb308_30 pk308_30 ea308_30 eb308_30,
    ⟨by decide, by decide, piece_logbox hh1_308 hhH_308 qb308_31 pk308_31 ea308_31 eb308_31,
    ⟨by decide, by decide, piece_logbox hh1_308 hhH_308 qb308_32 pk308_32 ea308_32 eb308_32,
    ⟨by decide, by decide, piece_logbox hh1_308 hhH_308 qb308_33 pk308_33 ea308_33 eb308_33,
    ⟨by decide, by decide, piece_logbox hh1_308 hhH_308 qb308_34 pk308_34 ea308_34 eb308_34,
    ⟨by decide, by decide, piece_logbox hh1_308 hhH_308 qb308_35 pk308_35 ea308_35 eb308_35,
    ⟨by decide, by decide, piece_logbox hh1_308 hhH_308 qb308_36 pk308_36 ea308_36 eb308_36,
    ⟨by decide, by decide, piece_logbox hh1_308 hhH_308 qb308_37 pk308_37 ea308_37 eb308_37,
    ⟨by decide, by decide, piece_logbox hh1_308 hhH_308 qb308_38 pk308_38 ea308_38 eb308_38,
    ⟨by decide, by decide, piece_logbox hh1_308 hhH_308 qb308_39 pk308_39 ea308_39 eb308_39,
    ⟨by decide, by decide, piece_logbox hh1_308 hhH_308 qb308_40 pk308_40 ea308_40 eb308_40,
    ⟨by decide, by decide, piece_logbox hh1_308 hhH_308 qb308_41 pk308_41 ea308_41 eb308_41,
    ⟨by decide, by decide, piece_logbox hh1_308 hhH_308 qb308_42 pk308_42 ea308_42 eb308_42,
    ⟨by decide, by decide, piece_logbox hh1_308 hhH_308 qb308_43 pk308_43 ea308_43 eb308_43,
    ⟨by decide, by decide, piece_logbox hh1_308 hhH_308 qb308_44 pk308_44 ea308_44 eb308_44,
    ⟨by decide, by decide, piece_logbox hh1_308 hhH_308 qb308_45 pk308_45 ea308_45 eb308_45,
    ⟨by decide, by decide, piece_logbox hh1_308 hhH_308 qb308_46 pk308_46 ea308_46 eb308_46,
    ⟨by decide, by decide, piece_logbox hh1_308 hhH_308 qb308_47 pk308_47 ea308_47 eb308_47,
    ⟨by decide, by decide, piece_logbox hh1_308 hhH_308 qb308_48 pk308_48 ea308_48 eb308_48,
    trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

/-- **`|∫_{1/4}^{17/20} log |ζ(2t + 308i)| dt| ≤ 63/100`**, in the form of the side hypotheses of `turing_certify_wide`. -/
theorem side308 : ∀ {h : R → R} {M : Nat} {ωh : Nat → Nat} (hh : R.UCOn h M ωh) (h1 : Q.Le (Q.abs (invSucc 3)) (mq M))
      (h2 : Q.Le (Q.abs (qr 17 19)) (mq M)),
      (∀ q, Q.Le (invSucc 3) q → Q.Le q (qr 17 19) →
        R.Eqv (h (R.ofQ q)) (logAbsU (zseg (308 : Q) 308 hh1_308 hhH_308) 1 (R.ofQ (qr 2 0) * R.ofQ q))) →
      R.Le (R.abs (R.integral hh h1 h2)) (R.ofQ ⟨63, 100, by decide⟩) :=
  side_num_bd hh1_308 hhH_308 (zseg_low_of hh1_308 hhH_308 zseg308) pl308 px308 pcok308 rfl (by decide +kernel) (by decide +kernel)

end Cx

end TDLean.Constructive
