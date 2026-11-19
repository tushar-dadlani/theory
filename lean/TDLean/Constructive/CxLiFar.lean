/-
  TDLean.Constructive.CxLiFar -- **W1057: `ξ′/ξ` grows at most logarithmically right of `Re w = 5/8`**
  (move 14, L4, the far right region of the Li contour).

  For `Re w ≥ 5/8` (`Re s ≥ 5/4`), `‖w‖ ≤ S` and `|ξ(w)| ≥ 1/(c+1)`, the clamped logarithmic derivative used by all
  contour integrals satisfies (**`Cx.lf_bd`**)

      ‖ξ′·kern(ξ)(w)‖ ≤ lfB S = 1184 + ψ-bound(S),

  where the digamma bound of `Cx.psi_all` grows like `log (S + Z₀ + 3)`. The proof is the pointwise split
  `ξ′/ξ(w) = 1/w + 1/(w − 1/2) − log π + ψ(w) + 2ζ′/ζ(2w)` (`Cx.ws_xi_logd`), `ζ′/ζ = −L` (`Cx.zlogd_lam`) and
  `‖L(2w)‖ ≤ 578` (`Cx.Lam_le`, `Re 2w ≥ 5/4`).

  RH is open; nothing here bears on it. Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxLiGauss

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- `5/8`. -/
abbrev lq58 : Q := invSucc 1 + invSucc 7

/-- The digamma bound of `Cx.psi_all` at `j = 3`, `N = Z₀ + 1`. -/
abbrev lfPsi (S : Nat) : R :=
  R.ofQ (mq (2 * (1 * 2)) * mq (2 * (15 + 1)) * invSucc 0 * mq (NSt 1 + 1)) +
    (R.lnat (S + (Z0 + 1) + 2) + R.lnat (2 * 1 + 1) + R.ofQ 2 + (R.ofQ (mq 1) + R.ofQ (mq (2 * (2 * 1 + 1 + 1)))) +
      R.ofQ (mq 1)) + R.ofQ (mq (8 * (Z0 + 1))) + R.ofQ (mq (2 * (3 + 1)))

/-- **The bound of `ξ′/ξ` right of `Re w = 5/8`.** -/
abbrev lfB (S : Nat) : R := R.ofQ (mq (8 + 16)) + (R.ofQ (mq 4) + lfPsi S + R.ofQ (mq (578 * 2)))

section Dom
variable {S : Nat} {w : Cx} (hre : R.Le (R.ofQ lq58) w.re) (hS : R.Le (norm w) (R.ofQ (mq S)))

include hre in
theorem lf_re8 : R.Le (R.ofQ (invSucc 7)) (norm (w + -hf)) := by
  refine R.le_trans ?_ (R.le_trans (R.le_abs_self' _) (abs_re_le _))
  show R.Le _ (w.re + -R.ofQ (invSucc 1))
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc 7))
    (e2 := .add (.const lq58) (.neg (.const (invSucc 1)))) fun v => by simp only [RE.ev]; decide))
    (R.add_le_add hre (R.le_refl _))

include hre in
theorem lf_zs : ZStrip 3 w := R.le_trans (R.ofQ_le (by decide : Q.Le (invSucc 3) lq58)) hre

include hre hS in
theorem lf_fd : FD 3 (S + 1) 7 w :=
  ⟨lf_zs hre, R.le_trans hS (mq_cast_le (Nat.le_succ S)), lf_re8 hre⟩

theorem lf_re_sh (w : Cx) (q : Q) : R.Eqv (w + ofR (R.ofQ q)).re (w.re + R.ofQ q) := R.eqv_refl _

include hre hS in
theorem lf_sh : ∀ M, 0 ≤ M → FD 3 (S + 1) 7 (w + ofR (R.ofQ (invSucc M))) := by
  intro M _
  have h0 : R.Le (R.ofQ 0) (R.ofQ (invSucc M)) := R.ofQ_le (invSucc_nonneg M)
  have h1 : R.Le (R.ofQ lq58) (w.re + R.ofQ (invSucc M)) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const lq58) (e2 := .add (.const lq58) (.const 0))
      fun v => by simp only [RE.ev]; decide)) (R.add_le_add hre h0)
  have hre' : R.Le (R.ofQ lq58) (w + ofR (R.ofQ (invSucc M))).re :=
    R.le_trans h1 (R.le_of_eqv (R.eqv_symm (lf_re_sh w _)))
  have hn : R.Le (norm (w + ofR (R.ofQ (invSucc M)))) (R.ofQ (mq (S + 1))) :=
    bd_add hS (norm_ofQ_le1 (invSucc_nonneg M) (invSucc_le_one M))
  exact ⟨lf_zs hre', hn, lf_re8 hre'⟩

include hre in
theorem lf_zhalf : ZHalf 3 (w + w) := by
  show R.Le _ (w.re + w.re)
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.const 1) (.const (invSucc 3)))
    (e2 := .add (.const lq58) (.const lq58)) fun v => by simp only [RE.ev]; decide)) (R.add_le_add hre hre)

end Dom

theorem lf_sum_bd {A B C D E : Cx} {a b c e : Nat} {d : R} (hA : R.Le (norm A) (R.ofQ (mq a)))
    (hB : R.Le (norm B) (R.ofQ (mq b))) (hC : R.Le (norm C) (R.ofQ (mq c))) (hD : R.Le (norm D) d)
    (hE : R.Le (norm E) (R.ofQ (mq e))) :
    R.Le (norm (A + B + (C + D + E))) (R.ofQ (mq (a + b)) + (R.ofQ (mq c) + d + R.ofQ (mq e))) :=
  R.le_trans (norm_add_le _ _) (R.add_le_add (bd_add hA hB)
    (R.le_trans (norm_add_le _ _) (R.add_le_add (R.le_trans (norm_add_le _ _) (R.add_le_add hC hD)) hE)))

theorem lf_lpi : R.Le (norm (-(ofR (R.ofQ 1) * ofR R.lpi))) (R.ofQ (mq 4)) :=
  bd_neg (bd_mul one_bd1 (norm_ofR_le (R.le_of_eqv_of_le (R.abs_of_nonneg R.lpi_nonneg) R.lpi_le4)))

theorem lf_two : R.Le (norm (ofR (R.ofQ 2))) (R.ofQ (mq 2)) := norm_ofR_le (R.abs_ofQ_le (by decide))

/-- **`‖ξ′·kern(ξ)(w)‖ ≤ lfB (S+1)`** for `Re w ≥ 5/8`, `‖w‖ ≤ S`, `|ξ(w)| ≥ 1/(c+1)`, kernel index `m + 1 ≥ 4c + 4`. -/
theorem lf_bd {c m S : Nat} (hm : 2 * (2 * c + 1) + 1 ≤ m) {w : Cx} (hre : R.Le (R.ofQ lq58) w.re)
    (hS : R.Le (norm w) (R.ofQ (mq S))) (hX : R.Le (R.ofQ (invSucc c)) (norm (Xi w))) :
    R.Le (norm (wF Xi Xid (m + 1) w)) (lfB (S + 1)) := by
  have hw := lf_fd hre hS
  have e1 : Eqv (wF Xi Xid (m + 1) w) (Xid w * inv (Xi w) ⟨c, hX⟩) := mul_respects (eqv_refl _) (kern0_inv hm hX)
  have e2 := ws_xi_logd hw (M0 := 0) (lf_sh hre hS) ⟨c, hX⟩ ⟨3, FD_apart0 hw⟩ ⟨7, hw.2.2⟩
    (apart_exp (bd_neg (bd_mul hw.2.1 (norm_le_cxM _)))) (gaA (FD_gd hw).1 (FD_gd hw).2) (ws_aZ hw ⟨c, hX⟩)
  have z := zlogd_lam (lf_zhalf hre) (FD_cdom hw) (ws_aZ hw ⟨c, hX⟩)
  refine R.le_of_eqv_of_le (norm_respects (eqv_trans e1 e2)) (lf_sum_bd (norm_inv_le _ _) (norm_inv_le _ _) lf_lpi
    (psi_all (N := Z0 + 1) (Nat.le_refl _) (FD_gd hw).1 (FD_gd hw).2 _) (bd_mul ?_ lf_two))
  exact R.le_of_eqv_of_le (norm_respects z) (bd_neg (Lam_le (lf_zhalf hre)))

end Cx

end TDLean.Constructive
