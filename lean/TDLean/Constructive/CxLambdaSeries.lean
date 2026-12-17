/-
  TDLean.Constructive.CxLambdaSeries -- `L(s) = Σ Λ(n) n^{−s}` and `L · ζ = −ζ'` by Dirichlet
  convolution (path B complete).

  * **`L(s) = Σ_n Λ(n) n^{−s}`** on `Re s ≥ 1 + 1/(j+1)` (`Cx.Lam`), with `‖Λ(n) n^{−s}‖ ≤
    ‖log n · n^{−s}‖` from `0 ≤ Λ(n) ≤ log n` (`Cx.lamT_le`, exact `‖x z‖ = |x| ‖z‖` for real `x`).
  * **`Λ ∗ 1 = log`** termwise (`Cx.conv_eq`): the inner sum over `e` collapses to
    `[d ∣ n] Λ(d) n^{−s}` (`Cx.conv_inner`, using `d^{−s} e^{−s} = (de)^{−s}`), and the sum over `d`
    is `Σ_{d ∣ n} Λ(d) = log n` (`R.vonM_divisor_sum'`).
  * **`L(s) · ζ(s) = −ζ'(s)`** (`Cx.Lam_zeta`) from `Cx.dmul_lim`: the same identity as path A's
    `G · ζ = −ζ'`, reached without the Euler product.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxDirMul
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

theorem R.fsum_shift (f : Nat → R) : ∀ n,
    R.Eqv (R.fsum f (n + 1)) (f 0 + R.fsum (fun k => f (k + 1)) n)
  | 0 => RE.eqv [f 0] (e1 := .add (.const 0) (.var 0)) (e2 := .add (.var 0) (.const 0))
      fun v => by qringc
  | n + 1 => R.eqv_trans (R.add_respects (R.fsum_shift f n) (R.eqv_refl _))
      (RE.eqv [f 0, R.fsum (fun k => f (k + 1)) n, f (n + 1)]
        (e1 := .add (.add (.var 0) (.var 1)) (.var 2))
        (e2 := .add (.var 0) (.add (.var 1) (.var 2)))
        fun v => by qring)

/-- **`Σ_{d ≤ n} [d+1 ∣ n+1] Λ(d+1) = log (n+1)`**, the divisor sum in shifted indices. -/
theorem R.vonM_divisor_sum' (n : Nat) :
    R.Eqv (R.fsum (fun d => R.ofQ (mq (ind (decide (d + 1 ∣ n + 1)))) * R.vonM (d + 1)) (n + 1))
      (R.lnat n) := by
  have h := R.vonM_divisor_sum (n := n + 1) (by omega)
  have hF0 : R.Eqv (R.ofQ (mq (ind (decide (0 ∣ n + 1)))) * R.vonM 0) (R.ofQ 0) := by
    rw [decide_eq_false (fun h' => by rw [Nat.zero_dvd] at h'; omega)]; exact R.mq_zero_mul _
  exact R.eqv_trans (R.eqv_symm (R.zero_add0 _)) (R.eqv_trans (R.add_respects (R.eqv_symm hF0)
    (R.eqv_refl _)) (R.eqv_trans (R.eqv_symm (R.fsum_shift
      (fun d => R.ofQ (mq (ind (decide (d ∣ n + 1)))) * R.vonM d) (n + 1))) h))

namespace Cx

/-- `‖x z‖ = |x| ‖z‖` for real `x`. -/
theorem norm_ofR_mul (x : R) (c : Cx) : R.Eqv (norm (ofR x * c)) (R.abs x * norm c) := by
  change R.Eqv (R.abs (x * c.re + -(R.ofQ 0 * c.im)) + R.abs (x * c.im + R.ofQ 0 * c.re))
    (R.abs x * (R.abs c.re + R.abs c.im))
  refine R.eqv_trans (R.add_respects (R.eqv_trans (R.abs_respects (RE.eqv [x, c.re, c.im]
    (e1 := .add (.mul (.var 0) (.var 1)) (.neg (.mul (.const 0) (.var 2))))
    (e2 := .mul (.var 0) (.var 1)) fun v => by qringc)) (R.abs_mul_eqv _ _))
    (R.eqv_trans (R.abs_respects (RE.eqv [x, c.im, c.re]
      (e1 := .add (.mul (.var 0) (.var 1)) (.mul (.const 0) (.var 2)))
      (e2 := .mul (.var 0) (.var 1)) fun v => by qringc)) (R.abs_mul_eqv _ _))) ?_
  exact RE.eqv [R.abs x, R.abs c.re, R.abs c.im]
    (e1 := .add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 2)))
    (e2 := .mul (.var 0) (.add (.var 1) (.var 2))) fun v => by qring

theorem dbound_mono {f : Nat → Cx} {K j j' : Nat} (hf : DBound f K j) (h : j ≤ j') :
    DBound f K j' := fun n =>
  R.le_trans (hf n) (R.mul_le_mul_ofQ (ofInt_nonneg K) (R.rpow_anti (R.add_le_add (R.le_refl _)
    (R.ofQ_le (invSucc_anti h))) n))

/-! ## The series `L(s) = Σ Λ(n) n^{−s}` -/

/-- The term `Λ(d+1) (d+1)^{−s}`. -/
def lamT (s : Cx) (d : Nat) : Cx := ofR (R.vonM (d + 1)) * npow s d

theorem lamT_le (s : Cx) (d : Nat) : R.Le (norm (lamT s d)) (norm (gterm s d)) := by
  have h : R.Le (R.abs (R.vonM (d + 1))) (R.abs (R.lnat d)) :=
    R.le_of_eqv_of_le (R.abs_of_nonneg (R.vonM_nonneg _)) (R.le_trans
      (R.vonM_le (n := d + 1) (by omega)) (R.le_abs_self' _))
  exact R.le_of_eqv_of_le (norm_ofR_mul _ _) (R.le_of_le_of_eqv (R.mul_le_mul_nonneg h
    (norm_nonneg _)) (R.eqv_trans (R.eqv_symm (norm_ofR_mul _ _)) (R.eqv_symm (norm_neg _))))

theorem lamT_bound {j : Nat} {s : Cx} (hs : ZHalf j s) :
    DBound (lamT s) (2 * (8 * j + 8)) (2 * j + 1) :=
  fun d => R.le_trans (lamT_le s d) (gterm_bound hs d)

/-- **`L(s) = Σ_n Λ(n) n^{−s}`** on `Re s ≥ 1 + 1/(j+1)`. -/
def Lam (j : Nat) (s : Cx) (hs : ZHalf j s) : Cx :=
  (dSeq (lamT s) (2 * (8 * j + 8)) (2 * j + 1) (lamT_bound hs)).lim

/-! ## `Λ ∗ 1 = log` -/

/-- `Σ_{e ≤ n} [(d+1)(e+1) = n+1] X = [d+1 ∣ n+1] X`. -/
theorem div_collapse (X : Cx) (n d : Nat) :
    Eqv (esum (fun e => cond (decide ((d + 1) * (e + 1) = n + 1)) X (ofR (R.ofQ 0))) (n + 1))
      (cond (decide (d + 1 ∣ n + 1)) X (ofR (R.ofQ 0))) := by
  by_cases hd : d + 1 ∣ n + 1
  · rw [decide_eq_true hd]
    obtain ⟨m, hm⟩ := hd
    have hm1 : 1 ≤ m := by
      cases m with
      | zero => rw [Nat.mul_zero] at hm; omega
      | succ m => omega
    have hmn : m ≤ n + 1 := by
      have : 1 * m ≤ (d + 1) * m := Nat.mul_le_mul_right _ (by omega)
      omega
    refine eqv_trans (esum_single (q := m - 1) _ (by omega) (fun e _ hne => by
      rw [decide_eq_false (fun h' => hne (by
        have := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos d) (h'.trans hm)
        omega))]
      exact eqv_refl _)) ?_
    rw [decide_eq_true (show (d + 1) * (m - 1 + 1) = n + 1 by
      rw [Nat.sub_add_cancel hm1]; exact hm.symm)]
    exact eqv_refl _
  · rw [decide_eq_false hd]
    exact esum_zero (fun e _ => by
      rw [decide_eq_false (fun h' => hd ⟨e + 1, h'.symm⟩)]; exact eqv_refl _) _ (Nat.le_refl _)

/-- On `(d+1)(e+1) = n+1`: `Λ(d+1) (d+1)^{−s} (e+1)^{−s} = Λ(d+1) (n+1)^{−s}`. -/
theorem lam_term (s : Cx) {n d e : Nat} (h : (d + 1) * (e + 1) = n + 1) :
    Eqv ((ofR (R.vonM (d + 1)) * npow s d) * npow s e) (ofR (R.vonM (d + 1)) * npow s n) := by
  have he : d + e + d * e = n := by
    have : (d + 1) * (e + 1) = d + e + d * e + 1 := by iring
    omega
  have hm := npow_mul s d e
  rw [he] at hm
  exact eqv_trans (mul_assoc _ _ _) (mul_respects (eqv_refl _) hm)

theorem cond_congr0 (b : Bool) {X Y : Cx} (h : b = true → Eqv X Y) :
    Eqv (cond b X (ofR (R.ofQ 0))) (cond b Y (ofR (R.ofQ 0))) := by
  cases b with
  | false => exact eqv_refl _
  | true => exact h rfl

theorem wz0 (s : Cx) (e : Nat) : wz (sdf 0) s e = npow s e := wz_true (sdf_zero (e + 1)) s

theorem conv_term (s : Cx) (n d e : Nat) :
    Eqv (cond (decide ((d + 1) * (e + 1) = n + 1)) (lamT s d * wz (sdf 0) s e) (ofR (R.ofQ 0)))
      (cond (decide ((d + 1) * (e + 1) = n + 1)) (ofR (R.vonM (d + 1)) * npow s n)
        (ofR (R.ofQ 0))) :=
  cond_congr0 _ (fun hb => by rw [wz0]; exact lam_term s (of_decide_eq_true hb))

/-- The inner sum over `e` of `(Λ n^{−s}) ∗ n^{−s}` collapses to `[d+1 ∣ n+1] Λ(d+1) (n+1)^{−s}`. -/
theorem conv_inner (s : Cx) (n d : Nat) :
    Eqv (esum (fun e => cond (decide ((d + 1) * (e + 1) = n + 1)) (lamT s d * wz (sdf 0) s e)
        (ofR (R.ofQ 0))) (n + 1))
      (cond (decide (d + 1 ∣ n + 1)) (ofR (R.vonM (d + 1)) * npow s n) (ofR (R.ofQ 0))) :=
  eqv_trans (esum_congr (fun e _ => conv_term s n d e) _ (Nat.le_refl _))
    (div_collapse _ n d)

theorem cond_ofR (P : Prop) [Decidable P] (x : R) (c : Cx) :
    Eqv (cond (decide P) (ofR x * c) (ofR (R.ofQ 0)))
      (ofR (R.ofQ (mq (ind (decide P))) * x) * c) := by
  by_cases h : P
  · rw [decide_eq_true h]
    exact mul_respects (ofR_respects (R.eqv_symm (R.mq_one_mul x))) (eqv_refl _)
  · rw [decide_eq_false h]
    exact eqv_symm (eqv_trans (mul_respects (ofR_respects (R.mq_zero_mul x)) (eqv_refl _))
      (zero_mul_eqv _))

theorem esum_ofR_mul (f : Nat → R) (c : Cx) : ∀ N,
    Eqv (esum (fun d => ofR (f d) * c) N) (ofR (R.fsum f N) * c)
  | 0 => eqv_symm (zero_mul_eqv c)
  | N + 1 => eqv_trans (add_respects (esum_ofR_mul f c N) (eqv_refl _))
      (eqv_symm (ofR_add_mul _ _ _))

/-- **`Λ ∗ 1 = log`**: the Dirichlet product of `Λ(n) n^{−s}` and `n^{−s}` is `log n · n^{−s}`. -/
theorem conv_eq (s : Cx) (n : Nat) : Eqv (dconv (lamT s) (wz (sdf 0) s) n) (wl (sdf 0) s n) := by
  rw [wl_true (sdf_zero (n + 1))]
  refine eqv_trans (esum_congr (fun d _ => eqv_trans (conv_inner s n d)
    (cond_ofR (d + 1 ∣ n + 1) (R.vonM (d + 1)) (npow s n))) _ (Nat.le_refl _)) ?_
  exact eqv_trans (esum_ofR_mul (fun d => R.ofQ (mq (ind (decide (d + 1 ∣ n + 1)))) *
    R.vonM (d + 1)) (npow s n) (n + 1)) (mul_respects (ofR_respects (R.vonM_divisor_sum' n))
      (eqv_refl _))

theorem conv_bound {j : Nat} {s : Cx} (hs : ZHalf j s) :
    DBound (dconv (lamT s) (wz (sdf 0) s)) (2 * (8 * j + 8)) (2 * j + 1) := fun n =>
  R.le_of_eqv_of_le (norm_respects (conv_eq s n)) (wl_bound (sdf 0) hs n)

/-- **`L(s) · ζ(s) = −ζ'(s)`** on `Re s ≥ 1 + 1/(j+1)`, by Dirichlet convolution. -/
theorem Lam_zeta {j : Nat} {s : Cx} (hs : ZHalf j s) :
    Eqv (Lam j s hs * zeta j s hs) (-zetaD j s hs) := by
  have hb := dbound_mono (wz_bound (sdf 0) hs) (show j ≤ 2 * j + 1 by omega)
  have h1 : Eqv (zeta j s hs) (dSeq (wz (sdf 0) s) 2 (2 * j + 1) hb).lim :=
    eqv_trans (Zs_zero hs) (CauchySeq.lim_eqv _ _ (fun _ => eqv_refl _))
  have h2 := dmul_lim (lamT_bound hs) hb (conv_bound hs)
  have h3 : Eqv (dSeq (dconv (lamT s) (wz (sdf 0) s)) (2 * (8 * j + 8)) (2 * j + 1)
      (conv_bound hs)).lim (Ls (sdf 0) j s hs) :=
    CauchySeq.lim_eqv _ _ (dsum_respects (conv_eq s))
  exact eqv_trans (mul_respects (eqv_refl _) h1) (eqv_trans h2 (eqv_trans h3 (Ls_zero hs)))

end Cx

end TDLean.Constructive
