/-
  TDLean.Constructive.CxZetaHead -- **L3b (Selberg): `ζ(½+it)` is its head `Σ_{n ≤ N₀}(n+1)^{−s}` up to a small error**.

  With `N₀ + 2 = (M+1)²`, `T_l + 1 ≤ |t| ≤ T_u ≤ N₀ − 1`, the Euler–Maclaurin form of `ζ` (`Cx.zetaE_eqv_zetaC`) is the head
  plus `(N₀+2)^{1−s}/(s−1) + ½(N₀+2)^{−s} + (s/12)(N₀+2)^{−s−1}` plus the sharp tail (`Cx.emtail_sharp`), and on the line
  `(N₀+2)^{−σ} = (M+1)^{−2σ}` exactly (`Cx.rpow_sqM`). So
  **`|ζ(½+it) − Σ_{n≤N₀}(n+1)^{−s}| ≤ 4(M+1)·2/(T_l+1) + 2/(M+1) + 2(T_u+1)/(M+1)² + (tail)`** (`Cx.zhead_err`): with
  `M ≈ T/R` every term is `O(R/T)`-small after integrating against `|φ|²` over `[T, 2T]`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxEMSharp
import TDLean.Constructive.CxHardyZ
import TDLean.Core.Ring
import TDLean.Core.SetTac

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- `(N₀+2)^{−σ} = ((M+1)^{−σ})²` for `N₀ + 1 = M² + 2M`. -/
theorem rpow_sqM (σ : R) {N0 M : Nat} (hN : N0 + 1 = M * M + 2 * M) :
    R.Eqv (R.rpowNeg σ (N0 + 1)) (R.rpowNeg σ M * R.rpowNeg σ M) := by
  rw [hN, show M * M + 2 * M = M + M + M * M by iring]; exact R.eqv_symm (R.rpow_mul_nat σ M M)

theorem rpow_half_sq (M : Nat) : R.Eqv (R.rpowNeg (R.ofQ (invSucc 1)) M * R.rpowNeg (R.ofQ (invSucc 1)) M) (R.ofQ (invSucc M)) := by
  unfold R.rpowNeg
  refine R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.eqv_trans (R.exp_respects ?_) (R.exp_neg_lnat M))
  exact RE.eqv [R.lnat M] (e1 := .add (.neg (.mul (.const (invSucc 1)) (.var 0))) (.neg (.mul (.const (invSucc 1)) (.var 0))))
    (e2 := .neg (.var 0)) fun _ => by qemS

theorem rpow_nhalf_sq (M : Nat) : R.Eqv (R.rpowNeg (-R.ofQ (invSucc 1)) M * R.rpowNeg (-R.ofQ (invSucc 1)) M) (R.ofQ (mq (M + 1))) := by
  unfold R.rpowNeg
  refine R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.eqv_trans (R.exp_respects ?_) (R.exp_lnat M))
  exact RE.eqv [R.lnat M] (e1 := .add (.neg (.mul (.neg (.const (invSucc 1))) (.var 0))) (.neg (.mul (.neg (.const (invSucc 1))) (.var 0))))
    (e2 := .var 0) fun _ => by qemS

theorem rpow_resp {σ σ' : R} (h : R.Eqv σ σ') (n : Nat) : R.Eqv (R.rpowNeg σ n) (R.rpowNeg σ' n) :=
  R.exp_respects (R.neg_respects (R.mul_respects h (R.eqv_refl _)))

theorem rpow_one (n : Nat) : R.Eqv (R.rpowNeg (R.ofQ 1) n) (R.ofQ (invSucc n)) :=
  R.eqv_trans (R.exp_respects (R.neg_respects (RE.eqv [R.lnat n] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0)
    fun _ => by qringc))) (R.exp_neg_lnat n)

theorem zE_alg (Z B1 B2 B3 D : Cx) : Eqv (Z + B1 + B2 + B3 + D + -Z) (B1 + B2 + B3 + D) :=
  ⟨RE.eqv [Z.re, B1.re, B2.re, B3.re, D.re] (e1 := .add (.add (.add (.add (.add (.var 0) (.var 1)) (.var 2)) (.var 3)) (.var 4)) (.neg (.var 0)))
      (e2 := .add (.add (.add (.var 1) (.var 2)) (.var 3)) (.var 4)) fun _ => by qringc,
   RE.eqv [Z.im, B1.im, B2.im, B3.im, D.im] (e1 := .add (.add (.add (.add (.add (.var 0) (.var 1)) (.var 2)) (.var 3)) (.var 4)) (.neg (.var 0)))
      (e2 := .add (.add (.add (.var 1) (.var 2)) (.var 3)) (.var 4)) fun _ => by qringc⟩

/-- **`|ζ(½+it) − Σ_{n≤N₀}(n+1)^{−s}|` is small** (`s = 2w`, `N₀ + 2 = (M+1)²`). -/
theorem zhead_err (t : R) {Tl Tu N0 M : Nat} (hl : R.Le (R.ofQ (mq (Tl + 1))) (R.abs t)) (hu : R.Le (R.abs t) (R.ofQ (mq Tu)))
    (hN : N0 + 1 = M * M + 2 * M) (hTN : Tu + 1 ≤ N0) :
    R.Le (norm (zLine t + -zsum (wLine t + wLine t) N0))
      (R.ofQ (mq 2 * mq (M + 1) * (mq 2 * invSucc Tl)) + R.ofQ (mq 2 * invSucc M) + R.ofQ (mq (Tu + 1) * (mq 2 * invSucc (N0 + 1))) +
        R.ofQ (mq 2 * invSucc Tl) * (R.ofQ (mq (2 * emC (Tu + 1))) * (R.ofQ (invSucc M) *
          R.ofQ (invSucc (N0 + 1) * invSucc (N0 + 1) * invSucc N0)))) := by
  iset s := wLine t + wLine t with hsdef
  have es : Eqv s ⟨R.ofQ (invSucc 1), t⟩ := wLine_two t
  have hre : R.Eqv s.re (R.ofQ (invSucc 1)) := es.1
  have hS : R.Le (norm s) (R.ofQ (mq (Tu + 1))) := by
    refine R.le_of_eqv_of_le (norm_respects es) ?_
    show R.Le (R.abs (R.ofQ (invSucc 1)) + R.abs t) _
    refine R.le_trans (R.add_le_add (R.le_of_eqv_of_le (R.abs_ofQ_eqv _) (R.ofQ_le (show Q.Le (Q.abs (invSucc 1)) (mq 1) by decide))) hu)
      (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (mq 1)) (.const (mq Tu))) (e2 := .const (mq (Tu + 1))) fun _ => by qemS))
  have hT : R.Le (R.ofQ (mq (Tl + 1))) (norm (s + -ofR (R.ofQ 1))) :=
    R.le_trans hl (R.le_trans (R.le_of_eqv (R.abs_respects (RE.eqv [t, (wLine t).im] (e1 := .var 0)
      (e2 := .add (.add (.mul (.const (invSucc 1)) (.var 0)) (.mul (.const (invSucc 1)) (.var 0))) (.neg (.const 0)))
      fun _ => by qemS))) (abs_im_le _))
  have hk := (FD_cdom (wFD t)).2
  have q1 : R.Le (R.ofQ 1 + R.ofQ (invSucc 0)) (R.ofQ (invSucc 1) + R.ofQ (mq 4)) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.const 1) (.const (invSucc 0))) (e2 := .const (1 + invSucc 0)) fun _ => Q.eqv_refl _))
      (R.le_trans (R.ofQ_le (by unfold Q.Le invSucc mq ofInt; decide)) (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc 1 + mq 4))
        (e2 := .add (.const (invSucc 1)) (.const (mq 4))) fun _ => Q.eqv_refl _)))
  have hσ1 : R.Le (R.ofQ 1 + R.ofQ (invSucc 0)) (s.re + R.ofQ (mq 4)) :=
    R.le_trans q1 (R.add_le_add (R.le_of_eqv (R.eqv_symm hre)) (R.le_refl _))
  have hσ0 : R.Le (R.ofQ 0) s.re := R.le_trans (R.ofQ_le (invSucc_nonneg 1)) (R.le_of_eqv (R.eqv_symm hre))
  have hD := emtail_dbound (S := Tu + 1) (k := 3) (j := 0) (N0 := N0) hS hk (by omega) hσ1
  have ez := zetaE_eqv_zetaC (N0 := N0) (FD_cdom (wFD t)).1.1 (FD_cdom (wFD t)).1.2 ⟨3, hk⟩ hD
  have eE : Eqv (zLine t + -zsum s N0)
      (npow (s + -ofR (R.ofQ 1)) (N0 + 1) * inv (s + -ofR (R.ofQ 1)) ⟨3, hk⟩ + ofR (R.ofQ (invSucc 1)) * npow s (N0 + 1) +
        (s * ofR (R.ofQ (invSucc 11))) * npow (s + ofR (R.ofQ 1)) (N0 + 1) + dLim (fun m => emterm s (N0 + 1 + m)) hD) :=
    eqv_trans (add_respects ez (eqv_refl _)) (zE_alg _ _ _ _ _)
  refine R.le_of_eqv_of_le (norm_respects eE) (R.le_trans (norm_add_le _ _) (R.add_le_add (R.le_trans (norm_add_le _ _)
    (R.add_le_add (R.le_trans (norm_add_le _ _) (R.add_le_add ?_ ?_)) ?_)) ?_))
  · -- `(N₀+2)^{1−s}/(s−1)`
    have hr : R.Eqv (s + -ofR (R.ofQ 1)).re (-R.ofQ (invSucc 1)) :=
      R.eqv_trans (R.add_respects hre (R.eqv_refl _)) (RE.eqv [] (e1 := .add (.const (invSucc 1)) (.neg (.const 1)))
        (e2 := .neg (.const (invSucc 1))) fun _ => by qemS)
    have h1 : R.Le (norm (npow (s + -ofR (R.ofQ 1)) (N0 + 1))) (R.ofQ (mq 2 * mq (M + 1))) :=
      R.le_trans (norm_npow_le _ _) (R.le_of_eqv (R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.eqv_trans (rpow_resp hr _)
        (R.eqv_trans (rpow_sqM _ hN) (rpow_nhalf_sq M)))) (R.eqv_symm (ofQ_mulE _ _))))
    have h2 := inv_le_T (s + -ofR (R.ofQ 1)) ⟨3, hk⟩ hT
    exact R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 h1 h2 (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg 2) (ofInt_nonneg _)))
      (norm_nonneg _)) (R.le_of_eqv (R.eqv_symm (ofQ_mulE _ _))))
  · -- `½(N₀+2)^{−s}`
    have h1 : R.Le (norm (npow s (N0 + 1))) (R.ofQ (mq 2 * invSucc M)) :=
      R.le_trans (norm_npow_le _ _) (R.le_of_eqv (R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.eqv_trans (rpow_resp hre _)
        (R.eqv_trans (rpow_sqM _ hN) (rpow_half_sq M)))) (R.eqv_symm (ofQ_mulE _ _))))
    refine R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 (norm_q_le1 (by decide)) h1 (R.ofQ_le (ofInt_nonneg 1)) (norm_nonneg _))
      (R.le_of_eqv ?_))
    exact RE.eqv [] (e1 := .mul (.const (mq 1)) (.const (mq 2 * invSucc M))) (e2 := .const (mq 2 * invSucc M)) fun _ => by qemS
  · -- `(s/12)(N₀+2)^{−s−1}`
    have hr : R.Le (R.ofQ 1) (s + ofR (R.ofQ 1)).re :=
      R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 1) (e2 := .add (.const 0) (.const 1)) fun _ => by qemS))
        (R.add_le_add hσ0 (R.le_refl _))
    have h1 : R.Le (norm (npow (s + ofR (R.ofQ 1)) (N0 + 1))) (R.ofQ (mq 2 * invSucc (N0 + 1))) :=
      R.le_trans (norm_npow_le _ _) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 2)) (R.rpow_anti hr _))
        (R.le_of_eqv (R.eqv_trans (R.mul_respects (R.eqv_refl _) (rpow_one _)) (R.eqv_symm (ofQ_mulE _ _)))))
    have h2 : R.Le (norm (s * ofR (R.ofQ (invSucc 11)))) (R.ofQ (mq (Tu + 1))) :=
      R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 hS (norm_q_le1 (by decide)) (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _))
        (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq (Tu + 1))) (.const (mq 1))) (e2 := .const (mq (Tu + 1))) fun _ => by qemS)))
    exact R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 h2 h1 (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _))
      (R.le_of_eqv (R.eqv_symm (ofQ_mulE _ _))))
  · -- the tail
    refine R.le_trans (emtail_sharp hS ⟨3, hk⟩ hT hσ0 (by omega) hD) (R.le_of_eqv ?_)
    refine R.mul_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _) (R.mul_respects ?_ (R.eqv_refl _)))
    exact R.eqv_trans (rpow_resp hre _) (R.eqv_trans (rpow_sqM _ hN) (rpow_half_sq M))

end Cx

end TDLean.Constructive
