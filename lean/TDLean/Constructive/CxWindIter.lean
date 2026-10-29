/-
  TDLean.Constructive.CxWindIter -- **iterating the division: `n` apart zeros give winding number `≥ n`**
  (W580).

  `Cx.wind_ge`: let `F` have a derivative on the square of half-side `4·32ⁿ(K+1)` about a rational centre
  `z₀`, let the rectangle `r` lie in the disc `‖z − z₀‖ ≤ (K+1)/4`, let `|F| ≥ 1/(c+1)` on `∂r`, and let
  `z_0, …, z_{n−1}` be zeros of `F` in `r`, pairwise at distance `≥ 1/(A+1)`, each with a rational
  approximant (`Cx.ZPt`). Then `∮_{∂r} F'/F = 2πi·m` with `m ≥ n`. Induction on `n`: `Cx.wind_div` (W579)
  takes off one zero, the quotient `G` (W578) has a derivative on the next square (half-side `4·32ⁿ⁻¹(K+1)`,
  inside the quarter disc of the current one), the other zeros are zeros of `G` because the linear factor is
  apart from zero there (`Cx.zero_of_mul_apart`), and `Cx.wind_nonneg` (W577) closes the base case.
  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxWindLin

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

set_option linter.style.longLine false

theorem cmw_alg (C X : Cx) :
    Eqv (C + C * X) (C * (X + ofR (R.ofQ 1))) :=
  ⟨RE.eqv [(C).re, (C).im, (X).re, (X).im]
      (e1 := (.add (.var 0) (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3))))))
      (e2 := (.add (.mul (.var 0) (.add (.var 2) (.const 1))) (.neg (.mul (.var 1) (.add (.var 3) (.const 0)))))) fun v => by qringc,
    RE.eqv [(C).re, (C).im, (X).re, (X).im]
      (e1 := (.add (.var 1) (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2)))))
      (e2 := (.add (.mul (.var 0) (.add (.var 3) (.const 0))) (.mul (.var 1) (.add (.var 2) (.const 1))))) fun v => by qringc⟩

/-! ## Cancelling an apart factor -/

theorem zero_of_mul_apart {a b : Cx} (ha : Apart0 a) (h : Eqv (a * b) (ofR (R.ofQ 0))) : Eqv b (ofR (R.ofQ 0)) :=
  eqv_trans (eqv_symm (one_mul_eqv' b)) (eqv_trans (mul_respects (eqv_symm (eqv_trans (mul_comm' _ _) (mul_inv a ha)))
    (eqv_refl _)) (eqv_trans (mul_assoc _ _ _) (eqv_trans (mul_respects (eqv_refl _) h) (mul_zero_eqv _))))

/-! ## The location data of a zero -/

/-- A point of `r` with a rational approximant `p = (px, py)`: `‖z − p‖ ≤ 1/(d+1)`, the margins of `p` to the
  sides are `> 1/(E₀+1)`, and `1/(d+1) + 1/(c'+1) ≤ 1/(E₀+1)` (the Rouché constant `c'`). -/
structure ZPt (r : Rct) (M : Nat) where
  z : Cx
  hz : r.In z
  px : Q
  py : Q
  E0 : Nat
  d : Nat
  c' : Nat
  hpx : Q.Le (Q.abs px) (mq M)
  hpy : Q.Le (Q.abs py) (mq M)
  hx1 : Q.Lt r.x1 (px + -invSucc E0)
  hx2 : Q.Lt (px + invSucc E0) r.x2
  hy1 : Q.Lt r.y1 (py + -invSucc E0)
  hy2 : Q.Lt (py + invSucc E0) r.y2
  hδ : R.Le (norm (z + -ctr px py)) (R.ofQ (invSucc d))
  hdc : Q.Le (invSucc d + invSucc c') (invSucc E0)

/-! ## The squares -/

theorem Q.neg_mq_lt (H : Nat) : Q.Lt (-mq (H + 1)) (mq (H + 1)) := by
  unfold Q.Lt mq ofInt; simp only [neg_num, neg_den]; omega

theorem Q.sub_lt_add_mq (x : Q) (H : Nat) : Q.Lt (x + -mq (H + 1)) (x + mq (H + 1)) :=
  Q.lt_of_le_of_lt (Q.le_of_eqv (Q.add_comm _ _)) (Q.lt_of_lt_of_le (Q.add_lt_add_of_lt_of_le (Q.neg_mq_lt H) (Q.le_refl x))
    (Q.le_of_eqv (Q.add_comm _ _)))

/-- The square `[x₀ − (H+1), x₀ + (H+1)] × [y₀ − (H+1), y₀ + (H+1)]`. -/
def bigSq (x0 y0 : Q) (H : Nat) : Rct :=
  ⟨x0 + -mq (H + 1), x0 + mq (H + 1), y0 + -mq (H + 1), y0 + mq (H + 1), Q.sub_lt_add_mq x0 H, Q.sub_lt_add_mq y0 H⟩

theorem re_sub_ctr (z : Cx) (x0 y0 : Q) : (z + -ctr x0 y0).re = z.re + -R.ofQ x0 := rfl
theorem im_sub_ctr (z : Cx) (x0 y0 : Q) : (z + -ctr x0 y0).im = z.im + -R.ofQ y0 := rfl

theorem bounds_of_abs {x : R} {c e : Q} (h : R.Le (R.abs (x + -R.ofQ c)) (R.ofQ e)) :
    R.Le (R.ofQ (c + -e)) x ∧ R.Le x (R.ofQ (c + e)) :=
  ⟨R.le_of_eqv_of_le (R.eqv_symm (R.eqv_trans (R.add_respects (R.eqv_refl _) (negq e)) R.ofQ_add))
    (R.le_of_le_of_eqv (R.add_le_add (R.le_refl (R.ofQ c)) (R.neg_le_of_abs_le h))
      (RE.eqv [R.ofQ c, x] (e1 := .add (.var 0) (.add (.var 1) (.neg (.var 0)))) (e2 := .var 1) fun v => by qringc)),
   R.le_of_le_of_eqv (R.le_of_eqv_of_le (RE.eqv [R.ofQ c, x] (e1 := .var 1) (e2 := .add (.var 0) (.add (.var 1) (.neg (.var 0))))
      fun v => by qringc) (R.add_le_add (R.le_refl (R.ofQ c)) (R.le_trans (R.le_abs_self' _) h))) R.ofQ_add⟩

/-- The disc `‖z − z₀‖ ≤ H+1` lies in the square. -/
theorem bigSq_sub {x0 y0 : Q} {H : Nat} {z : Cx} (hz : R.Le (norm (z + -ctr x0 y0)) (R.ofQ (mq (H + 1)))) :
    (bigSq x0 y0 H).In z :=
  have hr := bounds_of_abs (R.le_trans (abs_re_le (z + -ctr x0 y0)) hz)
  have hi := bounds_of_abs (R.le_trans (abs_im_le (z + -ctr x0 y0)) hz)
  ⟨⟨hr.1, hr.2⟩, ⟨hi.1, hi.2⟩⟩

/-- The square lies in the disc `‖z − z₀‖ ≤ 2(H+1)`. -/
theorem bigSq_in {x0 y0 : Q} {H : Nat} {z : Cx} (hz : (bigSq x0 y0 H).In z) :
    R.Le (norm (z + -ctr x0 y0)) (R.ofQ (mq (H + 1) + mq (H + 1))) :=
  R.le_of_le_of_eqv (R.add_le_add (abs_le_half_width hz.1.1 hz.1.2) (abs_le_half_width hz.2.1 hz.2.2)) R.ofQ_add

theorem Q.abs_mq (n : Nat) : Q.Eqv (Q.abs (mq n)) (mq n) := Q.abs_of_nonneg (ofInt_nonneg n)

theorem bigSq_bd {x0 y0 : Q} {B0 : Nat} (hx0 : Q.Le (Q.abs x0) (mq B0)) (hy0 : Q.Le (Q.abs y0) (mq B0)) (H : Nat) :
    (bigSq x0 y0 H).Bd (B0 + (H + 1)) :=
  have k : ∀ x : Q, Q.Le (Q.abs x) (mq B0) → Q.Le (Q.abs (x + -mq (H + 1))) (mq (B0 + (H + 1))) ∧
      Q.Le (Q.abs (x + mq (H + 1))) (mq (B0 + (H + 1))) := fun x hx =>
    ⟨Q.le_trans (Q.abs_add_le _ _) (Q.le_of_le_of_eqv (Q.add_le_add hx (Q.le_of_eqv (Q.eqv_trans (Q.abs_neg _) (Q.abs_mq _))))
      (mq_addQ _ _)),
     Q.le_trans (Q.abs_add_le _ _) (Q.le_of_le_of_eqv (Q.add_le_add hx (Q.le_of_eqv (Q.abs_mq _))) (mq_addQ _ _))⟩
  ⟨(k x0 hx0).1, (k x0 hx0).2, (k y0 hy0).1, (k y0 hy0).2⟩

/-! ## The shrinking radii `32ⁿ(K+1)` -/

/-- `P(n) = 32ⁿ (K+1)`. -/
def pw32 (n K : Nat) : Nat := 32 ^ n * (K + 1)

theorem pw32_pos (n K : Nat) : 1 ≤ pw32 n K := by
  unfold pw32; have : 0 < 32 ^ n * (K + 1) := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.succ_pos K)
  omega
theorem pw32_zero (K : Nat) : pw32 0 K = K + 1 := by simp [pw32]
theorem pw32_succ (n K : Nat) : pw32 (n + 1) K = 32 * pw32 n K := by unfold pw32; rw [Nat.pow_succ]; ring
theorem pw32_ge (n K : Nat) : K + 1 ≤ pw32 n K := by
  unfold pw32; have : 0 < 32 ^ n := Nat.pow_pos (by decide)
  exact Nat.le_mul_of_pos_left (K + 1) this

/-- `L' = 32ⁿ(K+1) − 1`, so that `L' + 1 = 32ⁿ(K+1)`. -/
def Lv (n K : Nat) : Nat := pw32 n K - 1
theorem Lv_succ (n K : Nat) : Lv n K + 1 = pw32 n K := by have := pw32_pos n K; unfold Lv; omega

theorem mqw_mono {a b : Nat} (h : a ≤ b) : Q.Le (mq a) (mq b) := by
  unfold Q.Le mq ofInt; push_cast; omega

/-- The disc `(K+1)/4` lies in the disc `(L'+1)/4` at every level. -/
theorem hin_lift {r : Rct} {x0 y0 : Q} {K : Nat}
    (hin : ∀ z, r.In z → R.Le (norm (z + -ctr x0 y0)) (R.ofQ (mq (K + 1) * invSucc 3))) (n : Nat) :
    ∀ z, r.In z → R.Le (norm (z + -ctr x0 y0)) (R.ofQ (mq (Lv n K + 1) * invSucc 3)) := fun z hz =>
  R.le_trans (hin z hz) (R.ofQ_le (Q.le_of_eqv_of_le (Q.mul_comm _ _) (Q.le_of_le_of_eqv
    (Q.mul_le_mul_left' (invSucc_nonneg 3) (by rw [Lv_succ]; exact mqw_mono (pw32_ge n K))) (Q.mul_comm _ _))))

/-- The disc `‖z − z₀‖ ≤ 4(L'+1)` lies in the square of half-side `4·32ⁿ(K+1)`. -/
theorem hsub_sq (x0 y0 : Q) (n K : Nat) :
    ∀ z, R.Le (norm (z + -ctr x0 y0)) (R.ofQ (mq (4 * (Lv n K + 1)))) → (bigSq x0 y0 (4 * pw32 n K - 1)).In z :=
  fun z hz => bigSq_sub (R.le_trans hz (R.ofQ_le (mqw_mono (by have := pw32_pos n K; rw [Lv_succ]; omega))))

/-- The square of half-side `4·32ⁿ(K+1)` lies in the quarter disc of radius `32ⁿ⁺¹(K+1)`. -/
theorem hin_sq (x0 y0 : Q) (n K : Nat) :
    ∀ z, (bigSq x0 y0 (4 * pw32 n K - 1)).In z → R.Le (norm (z + -ctr x0 y0)) (R.ofQ (mq (Lv (n + 1) K + 1) * invSucc 3)) :=
  fun z hz => R.le_trans (bigSq_in hz) (R.ofQ_le (Q.le_of_eqv (by
    rw [Lv_succ, pw32_succ]
    have e : 4 * pw32 n K - 1 + 1 = 4 * pw32 n K := by have := pw32_pos n K; omega
    rw [e]
    unfold Q.Eqv mq ofInt invSucc; simp only [add_num, add_den, mul_num, mul_den]; push_cast; ring)))

/-! ## The iteration -/

theorem c2pi_succ (m : Nat) : Eqv (c2pi + c2pi * ofR (R.ofQ (mq m))) (c2pi * ofR (R.ofQ (mq (m + 1)))) :=
  eqv_trans (cmw_alg _ _) (mul_respects (eqv_refl _) (eqv_trans (eqv_symm (ofR_add _ _))
    (ofR_respects (R.eqv_trans (R.add_respects (R.eqv_refl _) (R.ofQ_eqv one_mq)) (R.eqv_trans R.ofQ_add
      (R.ofQ_eqv (mq_addQ m 1)))))))

/-- **`n` apart zeros give winding number `≥ n`.** -/
theorem wind_ge {r : Rct} {M : Nat} (hM : r.Bd M) (hM1 : 1 ≤ M) {x0 y0 : Q} {K : Nat}
    (hin : ∀ z, r.In z → R.Le (norm (z + -ctr x0 y0)) (R.ofQ (mq (K + 1) * invSucc 3))) {A : Nat} :
    ∀ (n : Nat) {F F' : Cx → Cx} (hF : HoloR r F F') (_hB : HoloR (bigSq x0 y0 (4 * pw32 n K - 1)) F F')
      (zs : Nat → ZPt r M) (_h0s : ∀ i, i < n → Eqv (F (zs i).z) (ofR (R.ofQ 0)))
      (_hap : ∀ i j, i < n → j < n → i ≠ j → R.Le (R.ofQ (invSucc A)) (norm ((zs i).z + -(zs j).z)))
      {c : Nat} (hlow : BdLowF r F c),
      ∃ m : Nat, n ≤ m ∧ Eqv (windI hF (2 * (2 * c + 1) + 1 + 1) hM) (c2pi * ofR (R.ofQ (mq m)))
  | 0, F, F', hF, hB, _, _, _, c, hlow => by
    obtain ⟨m, hm⟩ := wind_nonneg hF hB (z0 := ctr x0 y0) (L' := Lv 0 K) (hin_lift hin 0) (hsub_sq x0 y0 0 K)
      (E' := 2 * (2 * (2 * c + 1) + 1) + 1) (Nat.le_refl _) hM hM1 hlow
    exact ⟨m, Nat.zero_le _, eqv_trans (windI_mod hF (Nat.le_refl _) (by omega) hM hlow) hm⟩
  | n + 1, F, F', hF, hB, zs, h0s, hap, c, hlow => by
    have hin' := hin_lift hin (n + 1)
    have hsub' := hsub_sq x0 y0 (n + 1) K
    have h00 := h0s 0 (Nat.succ_pos n)
    have e1 := wind_div hF hB hin' hsub' hM hM1 (zs 0).hz h00 (zs 0).hpx (zs 0).hpy (zs 0).hx1 (zs 0).hx2 (zs 0).hy1 (zs 0).hy2
      (zs 0).hδ (zs 0).hdc hlow
    have hG := Gq_holo hB (ctr x0 y0) (Lv (n + 1) K) hsub' (hin' _ (zs 0).hz) (hin_sq x0 y0 n K)
    have h0s' : ∀ i, i < n → Eqv (Gq hB (ctr x0 y0) (Lv (n + 1) K) hsub' (hin' _ (zs 0).hz) (zs (i + 1)).z) (ofR (R.ofQ 0)) :=
      fun i hi => zero_of_mul_apart ⟨A, hap (i + 1) 0 (by omega) (Nat.succ_pos n) (Nat.succ_ne_zero i)⟩
        (eqv_trans (eqv_symm (Gq_eq hB (ctr x0 y0) (Lv (n + 1) K) hsub' (hin' _ (zs 0).hz) h00 (hin' _ (zs (i + 1)).hz)))
          (h0s (i + 1) (by omega)))
    have hap' : ∀ i j, i < n → j < n → i ≠ j → R.Le (R.ofQ (invSucc A)) (norm ((zs (i + 1)).z + -(zs (j + 1)).z)) :=
      fun i j hi hj hij => hap (i + 1) (j + 1) (by omega) (by omega) (by omega)
    have hlow' := Gq_low hB (ctr x0 y0) (Lv (n + 1) K) hsub' (hin' _ (zs 0).hz) hin' hM (zs 0).hz h00 hM1 hlow
    obtain ⟨m, hnm, hm⟩ := wind_ge hM hM1 hin n (Gq_holo hB (ctr x0 y0) (Lv (n + 1) K) hsub' (hin' _ (zs 0).hz) hin')
      hG (fun i => zs (i + 1)) h0s' hap' hlow'
    exact ⟨m + 1, by omega, eqv_trans e1 (eqv_trans (add_respects (eqv_refl _) hm) (c2pi_succ m))⟩

end Cx

end TDLean.Constructive
