/-
  TDLean.Constructive.CxTwP3 -- **W1337: twisted Poisson summation for the Gaussian** (Dirichlet L-function layer,
  rung L2c).

  UNCONDITIONAL. For rational `x > 0` (the data `p', q` of `CxPoisson2`) and rational `0 < a < 1`:
  **`Cx.poissonT`**: `Σ_{n∈ℤ} e^{−πx(n+a)²} = A Σ_{m∈ℤ} e(ma) e^{−πm²/x}`, `A = ∫_ℝ e^{−πxu²} du`, i.e.
  `F_a(0) = A W_a` (`Cx.gPerS`, `Cx.twW`), by Fejér at `0` for the shifted periodization (W1336) and the twisted
  double sums (W1335); **`Cx.poissonT_sum`** states the left side as the two one-sided sums
  `Σ_{n≥0} g(n + a) + Σ_{n≥0} g(a − n − 1)`. The untwisted `Cx.poisson` is the case `a = 0`. This is the analytic
  input for the theta transformation of Dirichlet characters.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxTwP2
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

section
variable (p' q : Nat) (a : Q) (ha0 : Q.Lt 0 a) (ha1 : Q.Lt a 1)

/-- **Twisted Poisson summation**: `Σ_{n∈ℤ} e^{−πx(n+a)²} = A Σ_{m∈ℤ} e(ma) e^{−πm²/x}`. -/
theorem poissonT : Eqv (gPerS p' q a ha0 ha1 (R.ofQ 0)) (gA p' q * twW p' q (R.ofQ a)) := by
  refine eqv_of_norm_sub (R.le_of_le_add_small (c := 3) fun k => ?_)
  generalize hCf : fejC ((gKS p' q) * (0 + 2) + 2) (gPerSω p' q k + 1) = Cf
  generalize hM : (2 * Cf + 8 * gKc p' * cxM (gA p' q) + 1) * (k + 1) = M
  have b1 : ∀ t, R.Le (R.abs t) (R.ofQ (mq 1)) →
      R.Le (norm (gPerS p' q a ha0 ha1 t)) (R.ofQ (mq ((gKS p' q) * (0 + 2) + 2))) := fun t _ => gPerS_bd p' q a ha0 ha1 t
  have b2 : ∀ t, R.Le (R.abs t) (R.ofQ (mq 1)) →
      R.Le (norm (FS M t * FSc M t)) (R.ofQ (mq (M * 2 * (M * 2)))) :=
    fun t _ => bd_mul (FS_bd M t) (FSc_bd M t)
  have hG := uc_mul (gPerS_uc p' q a ha0 ha1) (FK_uc M) b1 b2
  have fj := fejer (gPerS_uc p' q a ha0 ha1) (fun t _ => gPerS_bd p' q a ha0 ha1 t) (gPerS_per p' q a ha0 ha1) k M hG
  rw [hCf] at fj
  have ik := int_FKS p' q a ha0 ha1 M hG
  have sc := twS_close' p' q (R.ofQ a) M
  have hz : R.Le (norm (ofR (R.ofQ (mq M)) * (gPerS p' q a ha0 ha1 (R.ofQ 0) + -(gA p' q * twW p' q (R.ofQ a)))))
      (R.ofQ (mq 2) * (R.ofQ (invSucc k) * R.ofQ (mq M) + R.ofQ (mq Cf)) +
        R.ofQ (mq (8 * gKc p')) * R.ofQ (mq (cxM (gA p' q)))) := by
    refine R.le_of_eqv_of_le (norm_respects (pois_alg _ _ _ (twS p' q (R.ofQ a) M) _)) (R.le_trans
      (norm_add_le _ _) (R.add_le_add (R.le_of_eqv_of_le (norm_neg _) (R.le_of_eqv_of_le
        (norm_respects (add_respects (eqv_symm ik) (eqv_refl _))) fj)) (R.le_trans (norm_mul_le _ _)
          (rmul_le2 sc (norm_le_cxM _) (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _)))))
  generalize gPerS p' q a ha0 ha1 (R.ofQ 0) + -(gA p' q * twW p' q (R.ofQ a)) = z at hz ⊢
  subst hM
  generalize hY : 8 * gKc p' * cxM (gA p' q) = Y at hz
  have hY' : 8 * gKc p' * cxM (gA p' q) = Y := hY
  -- `2 Cf + Y ≤ M/(k+1)`
  have qf : Q.Le (mq (2 * Cf + Y)) (mq ((2 * Cf + 8 * gKc p' * cxM (gA p' q) + 1) * (k + 1)) * invSucc k) := by
    rw [hY']
    refine Q.le_trans (ofInt_le (Int.ofNat_le.2 (Nat.le_succ _))) (Q.le_of_eqv ?_)
    unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den, Int.natCast_mul]; first | iring | (push_cast; iring)
  rw [hY'] at qf
  have hpos : 1 ≤ (2 * Cf + Y + 1) * (k + 1) := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero
    (by omega) (by omega))
  generalize (2 * Cf + Y + 1) * (k + 1) = M at hz qf hpos ⊢
  have hzM : R.Le (R.ofQ (mq M) * norm z) (R.ofQ (mq M) * R.ofQ (ofInt ((3 : Nat) : Int) * invSucc k)) := by
    refine R.le_of_eqv_of_le (R.eqv_symm (R.eqv_trans (norm_ofR_mul _ _) (R.mul_respects
      (R.abs_of_nonneg (R.ofQ_le (ofInt_nonneg _))) (R.eqv_refl _)))) (R.le_trans hz ?_)
    have hY0 : R.Le (R.ofQ (mq (8 * gKc p')) * R.ofQ (mq (cxM (gA p' q)))) (R.ofQ (mq Y)) :=
      R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq (8 * gKc p'))) (.const (mq (cxM (gA p' q)))))
        (e2 := .const (mq Y)) fun v => by
          simp only [RE.ev]; rw [← hY']; unfold Q.Eqv mq ofInt
          simp only [mul_num, mul_den, Int.natCast_mul]; first | iring | (push_cast; iring))
    refine R.le_trans (R.add_le_add (R.le_refl _) hY0) (R.le_trans (R.le_of_eqv (RE.eqv []
      (e1 := .add (.mul (.const (mq 2)) (.add (.mul (.const (invSucc k)) (.const (mq M)))
        (.const (mq Cf)))) (.const (mq Y)))
      (e2 := .add (.mul (.const (mq 2)) (.mul (.const (invSucc k)) (.const (mq M))))
        (.const (mq (2 * Cf + Y)))) fun v => by
          simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc
          simp only [add_num, add_den, mul_num, mul_den, Int.natCast_mul, Int.natCast_add]
          first | iring | (push_cast; iring))) (R.le_trans (R.add_le_add (R.le_refl _) (R.ofQ_le qf)) (R.le_of_eqv
            (RE.eqv [] (e1 := .add (.mul (.const (mq 2)) (.mul (.const (invSucc k)) (.const (mq M))))
              (.const (mq M * invSucc k)))
              (e2 := .mul (.const (mq M)) (.const (ofInt ((3 : Nat) : Int) * invSucc k)))
              fun v => by
                simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc
                simp only [add_num, add_den, mul_num, mul_den]; first | iring | (push_cast; iring)))))
  -- cancel `M ≥ 1`
  obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
  have e1 : Q.Eqv (invSucc M' * mq (M' + 1)) 1 := by
    unfold Q.Eqv invSucc mq ofInt; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl,
      show (1 : Q).den = 1 from rfl]; first | iring | (push_cast; iring)
  have cancel : ∀ X : R, R.Eqv (R.ofQ (invSucc M') * (R.ofQ (mq (M' + 1)) * X)) X := fun X =>
    R.eqv_trans (RE.eqv [X] (e1 := .mul (.const (invSucc M')) (.mul (.const (mq (M' + 1))) (.var 0)))
      (e2 := .mul (.const (invSucc M' * mq (M' + 1))) (.var 0)) fun v => by qring)
      (R.eqv_trans (R.mul_respects (R.ofQ_eqv e1) (R.eqv_refl X)) (RE.eqv [X]
        (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by qringc))
  refine R.le_trans (R.le_of_eqv (R.eqv_symm (cancel _))) (R.le_trans (R.mul_le_mul_left'
    (R.ofQ_le (invSucc_nonneg _)) hzM) (R.le_trans (R.le_of_eqv (cancel _)) (R.le_of_eqv ?_)))
  exact RE.eqv [] (e1 := .const (ofInt ((3 : Nat) : Int) * invSucc k))
    (e2 := .add (.const 0) (.const (ofInt ((3 : Nat) : Int) * invSucc k))) fun v => by qr2


/-- **Twisted Poisson summation, one-sided form**:
  `Σ_{n≥0} g(n + a) + Σ_{n≥0} g(a − n − 1) = A·(1 + Σ_{m≥1} (e(ma) + e(−ma)) e^{−πm²/x})`. -/
theorem poissonT_sum : Eqv (dLim _ (pdbA (gGs_tdecay p' q a ha0 ha1)) + dLim _ (pdbB1 (gGs_tdecay p' q a ha0 ha1)))
    (gA p' q * twW p' q (R.ofQ a)) :=
  eqv_trans (eqv_symm (perH_zero (gGs_locuc p' q a ha0 ha1) (gGs_tdecay p' q a ha0 ha1))) (poissonT p' q a ha0 ha1)

end

end Cx

end TDLean.Constructive
