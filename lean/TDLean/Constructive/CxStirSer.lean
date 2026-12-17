/-
  TDLean.Constructive.CxStirSer -- **the Stirling series** `ρ(w) = Σ_{k ≥ 0} r(w + k)`.

  For `Re w ≥ 1/(2j+2)` and `‖w‖ ≥ Z₀ = 8(K+1)`, every `w + k` has `‖w + k‖ ≥ ‖w‖` and
  `‖w + k‖ ≥ (k+1)/(2j+2)` (`Cx.norm_wk_ge`, `Cx.norm_wk_ge_k`), so `1/(w+k)` is in the regime of
  `Cx.rS_bound` and `‖r(w+k)‖ ≤ C(4j+4)²/(k+1)²` (`Cx.rk_dbound`), with `C` independent of `w`.
  `ρ(w)` is the limit (`Cx.rhoS`), bounded uniformly (`Cx.rhoS_bd`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxStirAsym
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem norm_wk_re (w : Cx) (k : Nat) : R.Le (w.re + R.ofQ (mq k)) (norm (wk w k)) := by
  change R.Le _ (R.abs (w.re + R.ofQ (mq k)) + R.abs (w.im + R.ofQ 0))
  exact R.le_trans (R.le_abs_self' _) (R.le_trans (R.le_of_eqv (RE.eqv [R.abs (w.re + R.ofQ (mq k))]
    (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by qringc)) (R.add_le_add (R.le_refl _)
      (R.abs_nonneg _)))

/-- **`‖w + k‖ ≥ ‖w‖`** for `Re w ≥ 0`. -/
theorem norm_wk_ge {j : Nat} {w : Cx} (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re) (k : Nat) :
    R.Le (norm w) (norm (wk w k)) := by
  have h0 := re_nonneg_of hd
  have hk : R.Le (R.ofQ 0) (w.re + R.ofQ (mq k)) := R.le_trans (R.le_of_eqv (RE.eqv []
    (e1 := .const 0) (e2 := .add (.const 0) (.const 0)) fun v => by qr2)) (R.add_le_add h0 (R.ofQ_le (ofInt_nonneg k)))
  change R.Le (R.abs w.re + R.abs w.im) (R.abs (w.re + R.ofQ (mq k)) + R.abs (w.im + R.ofQ 0))
  refine R.add_le_add (R.le_trans (R.le_of_eqv (R.abs_of_nonneg h0)) (R.le_trans (R.le_trans
    (R.le_of_eqv (RE.eqv [w.re] (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by qringc))
    (R.add_le_add (R.le_refl _) (R.ofQ_le (ofInt_nonneg k)))) (R.le_of_eqv (R.eqv_symm (R.abs_of_nonneg hk)))))
    (R.le_of_eqv (R.abs_respects (RE.eqv [w.im] (e1 := .var 0) (e2 := .add (.var 0) (.const 0))
      fun v => by qringc)))

/-- **`‖w + k‖ ≥ (k+1)/(2j+2)`.** -/
theorem norm_wk_ge_k {j : Nat} {w : Cx} (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re) (k : Nat) :
    R.Le (R.ofQ (mq (k + 1) * invSucc (2 * j + 1))) (norm (wk w k)) := by
  have h1 : Q.Le (invSucc (2 * j + 1)) 1 := invSucc_le_one _
  have e : Q.Eqv (mq (k + 1) * invSucc (2 * j + 1)) (invSucc (2 * j + 1) + mq k * invSucc (2 * j + 1)) := by
    unfold Q.Eqv mq ofInt invSucc; simp only [add_num, add_den, mul_num, mul_den]; first | iring | (push_cast; iring)
  have hq : Q.Le (mq (k + 1) * invSucc (2 * j + 1)) (invSucc (2 * j + 1) + mq k) :=
    Q.le_of_eqv_of_le (Q.eqv_symm e) (Q.add_le_add (Q.le_refl _) (Q.le_of_le_of_eqv (Q.mul_le_mul_left' (ofInt_nonneg k) h1)
      (qmul_one _)))
  exact R.le_trans (R.ofQ_le hq) (R.le_trans (R.le_of_eqv (R.eqv_symm R.ofQ_add)) (R.le_trans
    (R.add_le_add hd (R.le_refl _)) (norm_wk_re w k)))

/-- `Z₀ = 8(K+1) = 48` (`K = 5`, `Cx.log1p_sharp`): beyond it every `1/(w+k)` is in the regime of `Cx.rS_bound`. -/
abbrev Z0 : Nat := 8 * (l1pK + 1)

theorem inv_wk_le2 {j : Nat} {w : Cx} (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re)
    (hZ : R.Le (R.ofQ (mq Z0)) (norm w)) (k : Nat) :
    R.Le (R.ofQ (mq Z0) * norm (inv (wk w k) (apart_of_re (re_shift hd k)))) (R.ofQ (mq 2)) :=
  R.le_trans (R.mul_le_mul_nonneg (R.le_trans hZ (norm_wk_ge hd k)) (norm_nonneg _))
    (norm_mul_norm_inv _ _)

/-- **The regime**: `‖1/(w+k)‖ ≤ 1/2` and `K‖1/(w+k)‖ ≤ 1/4`. -/
theorem inv_wk_regime {j : Nat} {w : Cx} (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re)
    (hZ : R.Le (R.ofQ (mq Z0)) (norm w)) (k : Nat) :
    R.Le (norm (inv (wk w k) (apart_of_re (re_shift hd k)))) (R.ofQ (invSucc 1)) ∧
      R.Le (R.ofQ (mq (l1pK)) * norm (inv (wk w k) (apart_of_re (re_shift hd k)))) (R.ofQ (invSucc 3)) := by
  have h := inv_wk_le2 hd hZ k
  have hx := norm_nonneg (inv (wk w k) (apart_of_re (re_shift hd k)))
  generalize norm (inv (wk w k) (apart_of_re (re_shift hd k))) = x at h hx ⊢
  refine ⟨?_, ?_⟩
  · have h4 : R.Le (R.ofQ (mq 4) * x) (R.ofQ (mq 2)) :=
      R.le_trans (R.mul_le_mul_nonneg (R.ofQ_le (ofInt_le (Int.ofNat_le.2 (by unfold Z0; omega)))) hx) h
    refine R.le_trans (R.le_of_eqv (RE.eqv [x] (e1 := .var 0)
      (e2 := .mul (.const (invSucc 3)) (.mul (.const (mq 4)) (.var 0))) fun v => by qrh2))
      (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 3)) h4) (R.le_of_eqv (RE.eqv []
        (e1 := .mul (.const (invSucc 3)) (.const (mq 2))) (e2 := .const (invSucc 1)) fun v => by qrh2)))
  · have h8 : R.Le (R.ofQ (mq 8) * (R.ofQ (mq (l1pK)) * x)) (R.ofQ (mq 2)) := by
      refine R.le_trans (R.le_of_eqv (RE.eqv [x] (e1 := .mul (.const (mq 8)) (.mul (.const (mq (l1pK))) (.var 0)))
        (e2 := .mul (.const (mq (8 * l1pK))) (.var 0)) fun v => by qrh2)) (R.le_trans
          (R.mul_le_mul_nonneg (R.ofQ_le (ofInt_le (Int.ofNat_le.2 (by unfold Z0; omega)))) hx) h)
    refine R.le_trans (R.le_of_eqv (RE.eqv [R.ofQ (mq (l1pK)) * x] (e1 := .var 0)
      (e2 := .mul (.const (invSucc 7)) (.mul (.const (mq 8)) (.var 0))) fun v => by qrh2))
      (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 7)) h8) (R.le_of_eqv (RE.eqv []
        (e1 := .mul (.const (invSucc 7)) (.const (mq 2))) (e2 := .const (invSucc 3)) fun v => by qrh2)))

/-- The constant `3CK³ + 1` of `Cx.rS_bound`. -/
abbrev rCst : R :=
  R.ofQ (mq 3) * (lcK (eB 1) * (R.ofQ (mq (l1pK)) * R.ofQ (mq (l1pK)) * R.ofQ (mq (l1pK)))) +
    R.ofQ (mq 1)

theorem rk_bound {j : Nat} {w : Cx} (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re)
    (hZ : R.Le (R.ofQ (mq Z0)) (norm w)) (k : Nat) :
    R.Le (norm (rk w hd k)) ((R.ofQ (mq 3) * (lcK (eB 1) * (R.ofQ (mq (l1pK)) * R.ofQ (mq (l1pK)) *
      R.ofQ (mq (l1pK)))) + R.ofQ (mq 1)) * (norm (inv (wk w k) (apart_of_re (re_shift hd k))) *
        norm (inv (wk w k) (apart_of_re (re_shift hd k))))) :=
  R.le_of_eqv_of_le (norm_respects (rk_eqv hd k)) (rS_bound (re_shift hd k) (inv_wk_regime hd hZ k).1
    (inv_wk_regime hd hZ k).2)

/-- **`‖1/(w+k)‖ ≤ (4j+4)/(k+1)`.** -/
theorem inv_wk_k {j : Nat} {w : Cx} (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re) (k : Nat) :
    R.Le (norm (inv (wk w k) (apart_of_re (re_shift hd k)))) (R.ofQ (mq (4 * j + 4) * invSucc k)) := by
  have h := R.le_trans (R.mul_le_mul_nonneg (norm_wk_ge_k hd k) (norm_nonneg (inv (wk w k) (apart_of_re (re_shift hd k)))))
    (norm_mul_norm_inv (wk w k) (apart_of_re (re_shift hd k)))
  have hx := norm_nonneg (inv (wk w k) (apart_of_re (re_shift hd k)))
  generalize norm (inv (wk w k) (apart_of_re (re_shift hd k))) = x at h hx ⊢
  refine R.le_trans (R.le_of_eqv (RE.eqv [x] (e1 := .var 0)
    (e2 := .mul (.const (invSucc k * mq (2 * j + 2))) (.mul (.const (mq (k + 1) * invSucc (2 * j + 1))) (.var 0)))
    fun v => by qrh2)) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (Q.mul_nonneg (invSucc_nonneg _)
      (ofInt_nonneg _))) h) (R.le_of_eqv (RE.eqv []
        (e1 := .mul (.const (invSucc k * mq (2 * j + 2))) (.const (mq 2)))
        (e2 := .const (mq (4 * j + 4) * invSucc k)) fun v => by qrh2)))

/-- The `DBound` constant of the Stirling series. -/
abbrev rhoK (j : Nat) : Nat := R.bound rCst * ((4 * j + 4) * (4 * j + 4))

/-- **`‖r(w+k)‖ ≤ K/(k+1)²`**, `K` depending only on `j`. -/
theorem rk_dbound {j : Nat} {w : Cx} (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re)
    (hZ : R.Le (R.ofQ (mq Z0)) (norm w)) : DBound (rk w hd) (rhoK j) 0 := by
  intro k
  have hb := rk_bound hd hZ k
  have hx := inv_wk_k hd k
  have hx0 := norm_nonneg (inv (wk w k) (apart_of_re (re_shift hd k)))
  have hC : R.Le (R.ofQ 0) rCst := R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0)
    (e2 := .add (.const 0) (.const 0)) fun v => by qr2)) (R.add_le_add (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _))
      (R.mul_nonneg (lcK_nonneg _) (R.mul_nonneg (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _))
        (R.ofQ_le (ofInt_nonneg _))) (R.ofQ_le (ofInt_nonneg _))))) (R.ofQ_le (ofInt_nonneg 1)))
  have hCb : R.Le rCst (R.ofQ (mq (R.bound rCst))) := R.le_trans (R.le_abs_self' _) (R.abs_le_bound _)
  generalize norm (inv (wk w k) (apart_of_re (re_shift hd k))) = x at hb hx hx0
  refine R.le_trans hb (R.le_trans (rmul_le2 hCb (rmul_le2 hx hx (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _)
    (invSucc_nonneg _))) hx0) (R.ofQ_le (ofInt_nonneg _)) (R.mul_self_nonneg x)) (R.le_of_eqv ?_))
  refine R.eqv_trans ?_ (R.mul_respects (R.eqv_refl _) (inv_sq_rpow k))
  exact RE.eqv [] (e1 := .mul (.const (mq (R.bound rCst))) (.mul (.const (mq (4 * j + 4) * invSucc k))
      (.const (mq (4 * j + 4) * invSucc k))))
    (e2 := .mul (.const (mq (rhoK j))) (.const (invSucc k * invSucc k))) fun v => by
      simp only [RE.ev]; unfold rhoK; generalize R.bound rCst = B; unfold Q.Eqv mq ofInt invSucc
      simp only [mul_num, mul_den, Int.natCast_mul]; first | iring | (push_cast; iring)

/-- **The Stirling series** `ρ(w) = Σ_{k ≥ 0} r(w + k)`. -/
def rhoS {j : Nat} (w : Cx) (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re)
    (hZ : R.Le (R.ofQ (mq Z0)) (norm w)) : Cx :=
  dLim (rk w hd) (rk_dbound hd hZ)

theorem rhoS_bd {j : Nat} {w : Cx} (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re)
    (hZ : R.Le (R.ofQ (mq Z0)) (norm w)) : R.Le (norm (rhoS w hd hZ)) (R.ofQ (mq (rhoK j * 2 + 2))) :=
  dLim_bd _

end Cx

end TDLean.Constructive
