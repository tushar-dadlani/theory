/-
  TDLean.Constructive.CxSelLow -- **H2a (Selberg): the main term of the race, bounded below** (W703).

  The lower bound `lowE` of `selberg_cond` is `¼κ₀(x₀y₀²(q−p) − 8Σ|x|(Σ|y|)²) − E·(q−p)`. Here `x₀ = 1` (`xH_zero`),
  `y₀ = β₀ ≥ ½` as soon as `η·log(N+1) ≥ 1` (`betaM_zero_ge`: `β₀ = 1 − (N+1)^{−η}` and `e^{−1} ≤ ½`), and the first
  moment error is at most `64√(N₀+1)(N+1)` (W701: `Σ|x| ≤ 2√(N₀+1)`, `Σ|y| ≤ 2√(N+1)`). Hence
  **`lowE ≥ ¼κ₀(¼(q−p) − 64√(N₀+1)(N+1)) − E_b(q−p)`** for any bound `E_b` of the pointwise errors (`lowE_ge`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxSelRace

namespace TDLean.Constructive

open Q

namespace Cx

/-- `x₀ = 1^{−½} = 1`. -/
theorem xH_zero : R.Eqv (xH 0) (R.ofQ 1) := by
  have e : R.Eqv (-(R.ofQ (invSucc 1) * R.lnat 0)) (R.ofQ 0) :=
    R.eqv_trans (R.neg_respects (R.mul_respects (R.eqv_refl _) R.lnat_zero))
      (RE.eqv [] (e1 := .neg (.mul (.const (invSucc 1)) (.const 0))) (e2 := .const 0) fun _ => by qringc)
  exact R.eqv_trans (R.exp_respects e) R.exp_zero

open TDLean.Factor TDLean.Factor.FactorGraph in
/-- A multiplicative function with `c i 0 = 1` is `1` at `1`. -/
theorem mulN_at_one (c : Nat → Nat → Int) (hc : ∀ i, c i 0 = 1) : mulN c 1 = 1 := by
  have h := mulN_gOf c hc (N := 0) (w := fun _ => 0) (fun _ _ => rfl)
  have e : eval (gOf 0 (fun _ => 0)) = 1 := by rfl
  rw [e] at h; rw [h]; rfl

/-- `α₁ = 1`. -/
theorem alR_one : R.Eqv (alR 1) (R.ofQ 1) := by
  refine R.ofQ_eqv ?_
  have h1 : mulN aLoc 1 = 1 := mulN_at_one aLoc (fun _ => rfl)
  have h2 : (F4 1).toNat = 1 := by rw [show F4 1 = 1 from mulN_at_one c4 (fun _ => by unfold c4; simp)]; rfl
  unfold Q.Eqv invF4; simp only [mul_num, mul_den, h2, h1]; rfl

/-- `e^{−1} ≤ ½`. -/
theorem exp_neg_one_le : R.Le (R.exp (R.ofQ (-1))) (R.ofQ (invSucc 1)) :=
  R.le_trans (R.exp_ofQ_le _ (K := 20) (by decide)) (R.ofQ_le (by decide +kernel))

/-- **`β₀ ≥ ½`** when `η·log(N+1) ≥ 1`: `β₀ = α₁·(1 − (N+1)^{−η})`, `α₁ = 1`. -/
theorem betaM_zero_ge {η : Q} {N : Nat} (hη : R.Le (R.ofQ 1) (R.ofQ η * R.lnat N)) :
    R.Le (R.ofQ (invSucc 1)) (betaM η N 0) := by
  have hP : Pmol η N 1 = R.ofQ 1 + -R.exp (-(R.ofQ η * (R.lnat N + -R.lnat (1 - 1)))) := by
    unfold Pmol; rw [if_pos (by omega)]
  have hx : R.Le (-(R.ofQ η * (R.lnat N + -R.lnat (1 - 1)))) (R.ofQ (-1)) := by
    have e : R.Eqv (R.ofQ η * (R.lnat N + -R.lnat (1 - 1))) (R.ofQ η * R.lnat N) :=
      R.mul_respects (R.eqv_refl _) (R.eqv_trans (R.add_respects (R.eqv_refl _) (R.neg_respects R.lnat_zero))
        (RE.eqv [R.lnat N] (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0) fun v => by qringc))
    exact R.le_trans (R.neg_le_neg (R.le_of_le_of_eqv hη (R.eqv_symm e))) (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const 1)) (e2 := .const (-1)) fun _ => Q.eqv_refl _))
  have hE := R.le_trans (R.exp_mono hx) exp_neg_one_le
  have h2 : R.Le (R.ofQ (invSucc 1)) (Pmol η N 1) := by
    rw [hP]
    refine R.le_trans (R.le_of_eqv ?_) (R.add_le_add (R.le_refl (R.ofQ 1)) (R.neg_le_neg hE))
    exact RE.eqv [] (e1 := .const (invSucc 1)) (e2 := .add (.const 1) (.neg (.const (invSucc 1)))) fun _ => by qfm
  show R.Le (R.ofQ (invSucc 1)) (alR (0 + 1) * Pmol η N (0 + 1))
  exact R.le_trans h2 (R.le_of_eqv (R.eqv_trans (RE.eqv [Pmol η N 1] (e1 := .var 0) (e2 := .mul (.const 1) (.var 0))
    fun v => by qringc) (R.mul_respects (R.eqv_symm alR_one) (R.eqv_refl _))))

/-- `√(N+1)·√(N+1) = N + 1` for `√ = (·)^{½}` as `rpowNeg (−½)`. -/
theorem rpowH_sq (N : Nat) :
    R.Eqv (R.rpowNeg (-R.ofQ (invSucc 1)) N * R.rpowNeg (-R.ofQ (invSucc 1)) N) (R.ofQ (mq (N + 1))) := by
  refine R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.eqv_trans (R.exp_respects ?_) (R.exp_lnat N))
  exact RE.eqv [R.lnat N] (e1 := .add (.neg (.mul (.neg (.const (invSucc 1))) (.var 0)))
    (.neg (.mul (.neg (.const (invSucc 1))) (.var 0)))) (e2 := .var 0) fun v => by qrpr

theorem alg_22 (r : R) : R.Eqv (R.ofQ (mq 2) * r * (R.ofQ (mq 2) * r)) (R.ofQ (mq 4) * (r * r)) :=
  RE.eqv [r] (e1 := .mul (.mul (.const (mq 2)) (.var 0)) (.mul (.const (mq 2)) (.var 0)))
    (e2 := .mul (.const (mq 4)) (.mul (.var 0) (.var 0))) fun v => by qringc

theorem alg_24 (r s : R) : R.Eqv (R.ofQ (mq 2) * r * (R.ofQ (mq 4) * s)) (R.ofQ (mq 8) * (r * s)) :=
  RE.eqv [r, s] (e1 := .mul (.mul (.const (mq 2)) (.var 0)) (.mul (.const (mq 4)) (.var 1)))
    (e2 := .mul (.const (mq 8)) (.mul (.var 0) (.var 1))) fun v => by qringc

/-- The algebra of `lowE`: `¼κ(x₀y₀²L − 8XY²) − E L ≥ ¼κ(¼L − 64Z) − E_b L`. -/
theorem lowE_alg {κ x0 y0 L X Y Z E Eb : R} (hκ : R.Le (R.ofQ 0) κ) (hL : R.Le (R.ofQ 0) L)
    (hxy : R.Le (R.ofQ (invSucc 3)) (x0 * (y0 * y0))) (hXY : R.Le (X * (Y * Y)) (R.ofQ (mq 8) * Z)) (hE : R.Le E Eb) :
    R.Le (R.ofQ (invSucc 3) * κ * (R.ofQ (invSucc 3) * L + -(R.ofQ (mq 64) * Z)) + -(Eb * L))
      (R.ofQ (invSucc 3) * κ * (x0 * (y0 * y0) * L + -(R.ofQ (mq 8) * (X * (Y * Y)))) + -(E * L)) := by
  have hκ4 : R.Le (R.ofQ 0) (R.ofQ (invSucc 3) * κ) := R.mul_nonneg (R.ofQ_le (invSucc_nonneg 3)) hκ
  have a1 : R.Le (R.ofQ (invSucc 3) * L) (x0 * (y0 * y0) * L) := R.mul_le_mul_nonneg hxy hL
  have a2 : R.Le (R.ofQ (mq 8) * (X * (Y * Y))) (R.ofQ (mq 64) * Z) :=
    R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 8)) hXY) (R.le_of_eqv (RE.eqv [Z]
      (e1 := .mul (.const (mq 8)) (.mul (.const (mq 8)) (.var 0))) (e2 := .mul (.const (mq 64)) (.var 0)) fun v => by qringc))
  exact R.add_le_add (R.mul_le_mul_left' hκ4 (R.add_le_add a1 (R.neg_le_neg a2))) (R.neg_le_neg (R.mul_le_mul_nonneg hE hL))

/-- **The main term of the race**: for `η·log(N+1) ≥ 1`, `p ≤ q` and pointwise errors `≤ E_b`,
  `lowE ≥ ¼κ₀(¼(q−p) − 64√(N₀+1)(N+1)) − E_b(q−p)`. -/
theorem lowE_ge (A C0 U D Rb c0 Dt T Tl N0 Mz : Nat) (yq : Q) {m N : Nat} (Bφ Em : R) {p q : Q} (hpq : Q.Le p q)
    (hη : R.Le (R.ofQ 1) (R.ofQ (invSucc m) * R.lnat N)) {Eb : R}
    (hE : R.Le (ptE1 A C0 U D Rb c0 Dt (cMol (betaM (invSucc m) N)) N + Bφ * Em * ptE2 A C0 T U yq +
      R.ofQ (invSucc 1) * kap0 T * (Bφ * zhE Tl T N0 Mz)) Eb) :
    R.Le (R.ofQ (invSucc 3) * kap0 T * (R.ofQ (invSucc 3) * (R.ofQ q + -R.ofQ p) +
        -(R.ofQ (mq 64) * (R.rpowNeg (-R.ofQ (invSucc 1)) N0 * R.ofQ (mq (N + 1))))) + -(Eb * (R.ofQ q + -R.ofQ p)))
      (lowE A C0 U D Rb c0 Dt T Tl N0 Mz yq (betaM (invSucc m) N) N Bφ Em p q) := by
  have hβ : ∀ k, R.Le (R.abs (betaM (invSucc m) N k)) (R.ofQ 1) := betaM_abs_le (invSucc_nonneg m) N
  have hL : R.Le (R.ofQ 0) (R.ofQ q + -R.ofQ p) :=
    R.le_trans (R.le_of_eqv (RE.eqv [R.ofQ p] (e1 := .const 0) (e2 := .add (.var 0) (.neg (.var 0))) fun v => by qringc))
      (R.add_le_add (R.ofQ_le hpq) (R.le_refl _))
  have hb0 := betaM_zero_ge hη
  have hy0 : R.Le (R.ofQ (invSucc 1)) (yH (betaM (invSucc m) N) 0) :=
    R.le_trans hb0 (R.le_of_eqv (R.eqv_trans (R.eqv_symm (rmul_one _)) (R.mul_respects (R.eqv_refl _) (R.eqv_symm xH_zero))))
  have hxy : R.Le (R.ofQ (invSucc 3)) (xH 0 * (yH (betaM (invSucc m) N) 0 * yH (betaM (invSucc m) N) 0)) := by
    have hh : R.Le (R.ofQ (invSucc 1) * R.ofQ (invSucc 1)) (yH (betaM (invSucc m) N) 0 * yH (betaM (invSucc m) N) 0) :=
      rmul_le2 hy0 hy0 (R.le_trans (R.ofQ_le (invSucc_nonneg 1)) hy0) (R.ofQ_le (invSucc_nonneg 1))
    refine R.le_trans (R.le_trans (R.le_of_eqv ?_) hh) (R.le_of_eqv (R.eqv_trans (RE.eqv [yH (betaM (invSucc m) N) 0 *
      yH (betaM (invSucc m) N) 0] (e1 := .var 0) (e2 := .mul (.const 1) (.var 0)) fun v => by qringc)
      (R.mul_respects (R.eqv_symm xH_zero) (R.eqv_refl _))))
    exact RE.eqv [] (e1 := .const (invSucc 3)) (e2 := .mul (.const (invSucc 1)) (.const (invSucc 1))) fun _ => by qfm
  -- `Σ|x|·(Σ|y|)² ≤ 8√(N₀+1)(N+1)`
  have hX := xH_sum_le N0
  have hY := yH_sum_le hβ N
  have hY0 : R.Le (R.ofQ 0) (R.sumR (fun a => R.abs (yH (betaM (invSucc m) N) a)) N) := R.le_trans (R.abs_nonneg _) (R.abs_sumR_le _ N)
  have hX0 : R.Le (R.ofQ 0) (R.sumR (fun n => R.abs (xH n)) N0) := R.le_trans (R.abs_nonneg _) (R.abs_sumR_le _ N0)
  have hr0 : R.Le (R.ofQ 0) (R.ofQ (mq 2) * R.rpowNeg (-R.ofQ (invSucc 1)) N) := R.le_trans hY0 hY
  have hYY := rmul_le2 hY hY hr0 hY0
  have hXYY := rmul_le2 hX hYY (R.le_trans hX0 hX) (R.mul_nonneg hY0 hY0)
  have hXY : R.Le (R.sumR (fun n => R.abs (xH n)) N0 * (R.sumR (fun a => R.abs (yH (betaM (invSucc m) N) a)) N *
      R.sumR (fun a => R.abs (yH (betaM (invSucc m) N) a)) N))
      (R.ofQ (mq 8) * (R.rpowNeg (-R.ofQ (invSucc 1)) N0 * R.ofQ (mq (N + 1)))) := by
    refine R.le_trans hXYY (R.le_of_eqv ?_)
    refine R.eqv_trans (R.mul_respects (R.eqv_refl _) (alg_22 _)) ?_
    refine R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _) (rpowH_sq N))) ?_
    exact alg_24 _ _
  exact lowE_alg (kap0_nonneg T) hL hxy hXY hE

end Cx

end TDLean.Constructive
