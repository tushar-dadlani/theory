/-
  TDLean.PureReal.CWindIter308 -- **H197: `n` apart zeros give winding number at least `n`, with no axioms at all**
  (the parts of `TDLean.Constructive.CxWindIter` the height-308 chain uses).

  Dividing out one zero at a time (`C.Gq`, CDivZero308) on squares of growing size `32ⁿ(K+1)` (`C.bigSq`, `C.pw32`),
  each step adds `2πi` (`C.wind_div`), and the last quotient has a natural winding number (`C.wind_nonneg`):
  **`∮ F'/F = 2πi m` with `m ≥ n`** (`C.wind_ge`). The `Nat` facts avoid `omega` (`Nat.succ_pred_eq_of_pos`,
  `C.nmul_assoc`).

  Guards: `TDLean/Audit/PureRealWave237.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CWindLin308

set_option Elab.async false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

def cmw_algL : CE := (.add (.var 0) (.mul (.var 0) (.var 1)))
def cmw_algR : CE := (.mul (.var 0) (.add (.var 1) (.ofQ 1)))

theorem cmw_alg (C_ X : C) : Eqv (C_ + C_ * X) (C_ * (X + ofR (R.ofQ 1))) := by
  have e : Eqv (cmw_algL.toC [C_, X]) (cmw_algR.toC [C_, X]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e




theorem zero_of_mul_apart {a b : C} (ha : Apart0 a) (h : Eqv (a * b) (ofR (R.ofQ 0))) : Eqv b (ofR (R.ofQ 0)) :=
  eqv_trans (eqv_symm (one_mul_eqv' b)) (eqv_trans (mul_respects (eqv_symm (eqv_trans (mul_comm' _ _) (mul_invA a ha)))
    (eqv_refl _)) (eqv_trans (mul_assoc _ _ _) (eqv_trans (mul_respects (eqv_refl _) h) (mul_zero_eqv _))))

/-! ## The location data of a zero -/

/-- A point of `r` with a rational approximant `p = (px, py)`: `‖z − p‖ ≤ δ`, the margins of `p` to the
  sides are `> 1/(E₀+1)`, and `δ + 1/(c'+1) ≤ 1/(E₀+1)` (the Rouché constant `c'`). -/
structure ZPt (r : Rct) (M : Nat) where
  z : C
  hz : r.In z
  px : Q
  py : Q
  E0 : Nat
  δ : Q
  c' : Nat
  hpx : Q.Le (Q.abs px) (qn M)
  hpy : Q.Le (Q.abs py) (qn M)
  hx1 : Q.Lt r.x1 (px + -invSucc E0)
  hx2 : Q.Lt (px + invSucc E0) r.x2
  hy1 : Q.Lt r.y1 (py + -invSucc E0)
  hy2 : Q.Lt (py + invSucc E0) r.y2
  hδ : R.Le (n1 (z + -ctr px py)) (R.ofQ δ)
  hdc : Q.Le (δ + invSucc c') (invSucc E0)

/-! ## The squares -/

theorem Q.neg_mq_lt (H : Nat) : Q.Lt (-qn (H + 1)) (qn (H + 1)) :=
  Q.lt_of_le_of_lt (Q.neg_nonpos (Q.ofNat_nonneg _)) (qn_pos_succ H)

theorem Q.sub_lt_add_mq (x : Q) (H : Nat) : Q.Lt (x + -qn (H + 1)) (x + qn (H + 1)) :=
  Q.lt_of_le_of_lt (Q.le_of_eqv (Q.add_comm _ _)) (Q.lt_of_lt_of_le (Q.add_lt_add_of_lt_of_le (Q.neg_mq_lt H) (Q.le_refl x))
    (Q.le_of_eqv (Q.add_comm _ _)))

/-- The square `[x₀ − (H+1), x₀ + (H+1)] × [y₀ − (H+1), y₀ + (H+1)]`. -/
def bigSq (x0 y0 : Q) (H : Nat) : Rct :=
  ⟨x0 + -qn (H + 1), x0 + qn (H + 1), y0 + -qn (H + 1), y0 + qn (H + 1), Q.sub_lt_add_mq x0 H, Q.sub_lt_add_mq y0 H⟩

theorem re_sub_ctr (z : C) (x0 y0 : Q) : (z + -ctr x0 y0).re = z.re + -R.ofQ x0 := rfl
theorem im_sub_ctr (z : C) (x0 y0 : Q) : (z + -ctr x0 y0).im = z.im + -R.ofQ y0 := rfl

theorem bounds_of_abs {x : R} {c e : Q} (h : R.Le (R.abs (x + -R.ofQ c)) (R.ofQ e)) :
    R.Le (R.ofQ (c + -e)) x ∧ R.Le x (R.ofQ (c + e)) :=
  ⟨R.le_of_eqv_of_le (R.eqv_symm (R.eqv_trans (R.add_respects (R.eqv_refl _) (negq e)) R.ofQ_add))
    (R.le_of_le_of_eqv (R.add_le_add (R.le_refl (R.ofQ c)) (R.neg_le_of_abs_le h))
      (RE.eqvQ [R.ofQ c, x] (e1 := .add (.var 0) (.add (.var 1) (.neg (.var 0)))) (e2 := .var 1) (by decide +kernel))),
   R.le_of_le_of_eqv (R.le_of_eqv_of_le (RE.eqvQ [R.ofQ c, x] (e1 := .var 1) (e2 := .add (.var 0) (.add (.var 1) (.neg (.var 0))))
      (by decide +kernel)) (R.add_le_add (R.le_refl (R.ofQ c)) (R.le_trans (R.le_abs_self' _) h))) R.ofQ_add⟩

/-- The disc `‖z − z₀‖ ≤ H+1` lies in the square. -/
theorem bigSq_sub {x0 y0 : Q} {H : Nat} {z : C} (hz : R.Le (n1 (z + -ctr x0 y0)) (R.ofQ (qn (H + 1)))) :
    (bigSq x0 y0 H).In z :=
  have hr := bounds_of_abs (R.le_trans (abs_re_le (z + -ctr x0 y0)) hz)
  have hi := bounds_of_abs (R.le_trans (abs_im_le (z + -ctr x0 y0)) hz)
  ⟨⟨hr.1, hr.2⟩, ⟨hi.1, hi.2⟩⟩

/-- The square lies in the disc `‖z − z₀‖ ≤ 2(H+1)`. -/
theorem bigSq_in {x0 y0 : Q} {H : Nat} {z : C} (hz : (bigSq x0 y0 H).In z) :
    R.Le (n1 (z + -ctr x0 y0)) (R.ofQ (qn (H + 1) + qn (H + 1))) :=
  R.le_of_le_of_eqv (R.add_le_add (abs_le_half_width hz.1.1 hz.1.2) (abs_le_half_width hz.2.1 hz.2.2)) R.ofQ_add

theorem Q.abs_mq (n : Nat) : Q.Eqv (Q.abs (qn n)) (qn n) := Q.abs_of_nonneg (Q.ofNat_nonneg n)

theorem bigSq_bd {x0 y0 : Q} {B0 : Nat} (hx0 : Q.Le (Q.abs x0) (qn B0)) (hy0 : Q.Le (Q.abs y0) (qn B0)) (H : Nat) :
    (bigSq x0 y0 H).Bd (B0 + (H + 1)) :=
  have k : ∀ x : Q, Q.Le (Q.abs x) (qn B0) → Q.Le (Q.abs (x + -qn (H + 1))) (qn (B0 + (H + 1))) ∧
      Q.Le (Q.abs (x + qn (H + 1))) (qn (B0 + (H + 1))) := fun x hx =>
    ⟨Q.le_trans (Q.abs_add_le _ _) (Q.le_of_le_of_eqv (Q.add_le_add hx (Q.le_of_eqv (Q.eqv_trans' (Q.abs_neg _) (Q.abs_mq _))))
      (mq_addQ _ _)),
     Q.le_trans (Q.abs_add_le _ _) (Q.le_of_le_of_eqv (Q.add_le_add hx (Q.le_of_eqv (Q.abs_mq _))) (mq_addQ _ _))⟩
  ⟨(k x0 hx0).1, (k x0 hx0).2, (k y0 hy0).1, (k y0 hy0).2⟩

/-! ## The shrinking radii `32ⁿ(K+1)` -/

/-- `P(n) = 32ⁿ (K+1)`. -/
def pw32 (n K : Nat) : Nat := 32 ^ n * (K + 1)

theorem pw32_pos (n K : Nat) : 1 ≤ pw32 n K := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.succ_pos K)
theorem pw32_zero (K : Nat) : pw32 0 K = K + 1 := show 32 ^ 0 * (K + 1) = K + 1 from Nat.one_mul _
theorem pw32_succ (n K : Nat) : pw32 (n + 1) K = 32 * pw32 n K := by
  unfold pw32; rw [Nat.pow_succ, Nat.mul_comm (32 ^ n) 32, nmul_assoc]
theorem pw32_ge (n K : Nat) : K + 1 ≤ pw32 n K := by
  unfold pw32; have : 0 < 32 ^ n := Nat.pow_pos (by decide)
  exact Nat.le_mul_of_pos_left (K + 1) this

/-- `L' = 32ⁿ(K+1) − 1`, so that `L' + 1 = 32ⁿ(K+1)`. -/
def Lv (n K : Nat) : Nat := pw32 n K - 1
theorem Lv_succ (n K : Nat) : Lv n K + 1 = pw32 n K := Nat.succ_pred_eq_of_pos (pw32_pos n K)

theorem mqw_mono {a b : Nat} (h : a ≤ b) : Q.Le (qn a) (qn b) := qn_le_of h

/-- The disc `(K+1)/4` lies in the disc `(L'+1)/4` at every level. -/
theorem hin_lift {r : Rct} {x0 y0 : Q} {K : Nat}
    (hin : ∀ z, r.In z → R.Le (n1 (z + -ctr x0 y0)) (R.ofQ (qn (K + 1) * invSucc 3))) (n : Nat) :
    ∀ z, r.In z → R.Le (n1 (z + -ctr x0 y0)) (R.ofQ (qn (Lv n K + 1) * invSucc 3)) := fun z hz =>
  R.le_trans (hin z hz) (R.ofQ_le (Q.le_of_eqv_of_le (Q.mul_comm _ _) (Q.le_of_le_of_eqv
    (Q.mul_le_mul_left' (Q.invSucc_nonneg 3) (by rw [Lv_succ]; exact mqw_mono (pw32_ge n K))) (Q.mul_comm _ _))))

/-- The disc `‖z − z₀‖ ≤ 4(L'+1)` lies in the square of half-side `4·32ⁿ(K+1)`. -/
theorem hsub_sq (x0 y0 : Q) (n K : Nat) :
    ∀ z, R.Le (n1 (z + -ctr x0 y0)) (R.ofQ (qn (4 * (Lv n K + 1)))) → (bigSq x0 y0 (4 * pw32 n K - 1)).In z :=
  fun z hz => bigSq_sub (R.le_trans hz (R.ofQ_le (mqw_mono (by rw [Lv_succ]; exact Nat.le_of_eq (Nat.succ_pred_eq_of_pos (Nat.mul_pos (by decide : 0 < 4) (pw32_pos n K))).symm))))

/-- The square of half-side `4·32ⁿ(K+1)` lies in the quarter disc of radius `32ⁿ⁺¹(K+1)`. -/
theorem hin_sq (x0 y0 : Q) (n K : Nat) :
    ∀ z, (bigSq x0 y0 (4 * pw32 n K - 1)).In z → R.Le (n1 (z + -ctr x0 y0)) (R.ofQ (qn (Lv (n + 1) K + 1) * invSucc 3)) :=
  fun z hz => R.le_trans (bigSq_in hz) (R.ofQ_le (Q.le_of_eqv (by
    rw [Lv_succ, pw32_succ]
    have e : 4 * pw32 n K - 1 + 1 = 4 * pw32 n K := Nat.succ_pred_eq_of_pos (Nat.mul_pos (by decide : 0 < 4) (pw32_pos n K))
    rw [e]
    generalize pw32 n K = P; pring)))

/-! ## The iteration -/

theorem c2pi_succ (m : Nat) : Eqv (c2pi + c2pi * ofR (R.ofQ (qn m))) (c2pi * ofR (R.ofQ (qn (m + 1)))) :=
  eqv_trans (cmw_alg _ _) (mul_respects (eqv_refl _) (eqv_trans (eqv_symm (ofR_add _ _))
    (ofR_respects (R.eqv_trans (R.add_respects (R.eqv_refl _) (R.ofQ_eqv one_mq)) (R.eqv_trans R.ofQ_add
      (R.ofQ_eqv (mq_addQ m 1)))))))

/-- **`n` apart zeros give winding number `≥ n`.** -/
theorem wind_ge {r : Rct} {M : Nat} (hM : r.Bd M) (hM1 : 1 ≤ M) {x0 y0 : Q} {K : Nat}
    (hin : ∀ z, r.In z → R.Le (n1 (z + -ctr x0 y0)) (R.ofQ (qn (K + 1) * invSucc 3))) {A : Nat} :
    ∀ (n : Nat) {F F' : C → C} (hF : HoloR r F F') (_hB : HoloR (bigSq x0 y0 (4 * pw32 n K - 1)) F F')
      (zs : Nat → ZPt r M) (_h0s : ∀ i, i < n → Eqv (F (zs i).z) (ofR (R.ofQ 0)))
      (_hap : ∀ i j, i < n → j < n → i ≠ j → R.Le (R.ofQ (invSucc A)) (n1 ((zs i).z + -(zs j).z)))
      {c : Nat} (hlow : BdLowF r F c),
      ∃ m : Nat, n ≤ m ∧ Eqv (windI hF (2 * (2 * c + 1) + 1 + 1) hM) (c2pi * ofR (R.ofQ (qn m)))
  | 0, F, F', hF, hB, _, _, _, c, hlow => by
    obtain ⟨m, hm⟩ := wind_nonneg hF hB (z0 := ctr x0 y0) (L' := Lv 0 K) (hin_lift hin 0) (hsub_sq x0 y0 0 K)
      (E' := 2 * (2 * (2 * c + 1) + 1) + 1) (Nat.le_refl _) hM hM1 hlow
    exact ⟨m, Nat.zero_le _, eqv_trans (windI_mod hF (Nat.le_refl _) (Nat.le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)) (Nat.le_succ _)) hM hlow) hm⟩
  | n + 1, F, F', hF, hB, zs, h0s, hap, c, hlow => by
    have hin' := hin_lift hin (n + 1)
    have hsub' := hsub_sq x0 y0 (n + 1) K
    have h00 := h0s 0 (Nat.succ_pos n)
    have e1 := wind_div hF hB hin' hsub' hM hM1 (zs 0).hz h00 (zs 0).hpx (zs 0).hpy (zs 0).hx1 (zs 0).hx2 (zs 0).hy1 (zs 0).hy2
      (zs 0).hδ (zs 0).hdc hlow
    have hG := Gq_holo hB (ctr x0 y0) (Lv (n + 1) K) hsub' (hin' _ (zs 0).hz) (hin_sq x0 y0 n K)
    have h0s' : ∀ i, i < n → Eqv (Gq hB (ctr x0 y0) (Lv (n + 1) K) hsub' (hin' _ (zs 0).hz) (zs (i + 1)).z) (ofR (R.ofQ 0)) :=
      fun i hi => zero_of_mul_apart ⟨A, hap (i + 1) 0 (Nat.succ_lt_succ hi) (Nat.succ_pos n) (fun e => Nat.noConfusion e)⟩
        (eqv_trans (eqv_symm (Gq_eq hB (ctr x0 y0) (Lv (n + 1) K) hsub' (hin' _ (zs 0).hz) h00 (hin' _ (zs (i + 1)).hz)))
          (h0s (i + 1) (Nat.succ_lt_succ hi)))
    have hap' : ∀ i j, i < n → j < n → i ≠ j → R.Le (R.ofQ (invSucc A)) (n1 ((zs (i + 1)).z + -(zs (j + 1)).z)) :=
      fun i j hi hj hij => hap (i + 1) (j + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj) (fun e => hij (Nat.succ.inj e))
    have hlow' := Gq_low hB (ctr x0 y0) (Lv (n + 1) K) hsub' (hin' _ (zs 0).hz) hin' hM (zs 0).hz h00 hM1 hlow
    obtain ⟨m, hnm, hm⟩ := wind_ge hM hM1 hin n (Gq_holo hB (ctr x0 y0) (Lv (n + 1) K) hsub' (hin' _ (zs 0).hz) hin')
      hG (fun i => zs (i + 1)) h0s' hap' hlow'
    exact ⟨m + 1, Nat.succ_le_succ hnm, eqv_trans e1 (eqv_trans (add_respects (eqv_refl _) hm) (c2pi_succ m))⟩

end C

end TDLean.PureReal
