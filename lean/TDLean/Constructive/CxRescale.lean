/-
  TDLean.Constructive.CxRescale -- power series with radius `ρ`, by rescaling.

  * `Cx.RhoCoeffs a B ρ`: `‖aₙ‖ ρⁿ ≤ B` (radius at least `ρ`, for any rational `ρ ≥ 0`).
  * On `‖z‖ ≤ ρ m/(m+1)` the terms obey `‖aₙ zⁿ‖ ≤ ‖aₙ‖ ρⁿ rⁿ ≤ B rⁿ` (`(ρ r)ⁿ = ρⁿ rⁿ`), so
    the radius-`1` modulus applies unchanged: **`Cx.psumRho`**, the same sum for every
    choice of `m` and bound (`psumT_eqv`).
  * **The rescaled geometric series**: for `‖c‖ ≤ q`, `q ρ ≤ 1`, `‖z‖ ≤ ρ m/(m+1)`:
    `(1 − c z) · Σ cⁿ zⁿ = 1` (`Cx.geom_rho`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxRadius
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

/-! ## Powers in `Q` -/

theorem qpw_mul (x y : Q) : ∀ n, Q.Eqv (qpw (x * y) n) (qpw x n * qpw y n)
  | 0 => by
    unfold Q.Eqv; simp only [qpw, mul_num, mul_den, show (1 : Q).num = 1 from rfl,
      show (1 : Q).den = 1 from rfl]; decide
  | n + 1 => Q.eqv_trans (Q.mul_respects (qpw_mul x y n) (Q.eqv_refl _)) (by
      change Q.Eqv (qpw x n * qpw y n * (x * y)) (qpw x n * x * (qpw y n * y))
      generalize qpw x n = X; generalize qpw y n = Y
      unfold Q.Eqv; simp only [mul_num, mul_den, Int.natCast_mul]; iring)

theorem qpw_le_one {q : Q} (h0 : Q.Le 0 q) (h1 : Q.Le q 1) : ∀ n, Q.Le (qpw q n) 1
  | 0 => Q.le_refl _
  | n + 1 => Q.le_trans (Q.le_of_le_of_eqv (Q.mul_le_mul_left' (Cx.qpw_nonneg' h0 n) h1)
      (qmul_one _)) (qpw_le_one h0 h1 n)

namespace Cx

/-! ## Radius `ρ` -/

/-- Coefficients for radius `ρ`: `‖aₙ‖ ρⁿ ≤ B`. -/
def RhoCoeffs (a : Nat → Cx) (B : Nat) (ρ : Q) : Prop :=
  ∀ n, R.Le (norm (a n) * R.ofQ (qpw ρ n)) (R.ofQ (mq B))

/-- **The terms**: `‖aₙ zⁿ‖ ≤ B rⁿ` on `‖z‖ ≤ ρ r`, `r = m/(m+1)`. -/
theorem term_bound_rho {a : Nat → Cx} {B : Nat} {ρ : Q} (hρ : Q.Le 0 ρ) (hA : RhoCoeffs a B ρ)
    {m : Nat} {z : Cx} (hz : R.Le (norm z) (R.ofQ (ρ * rad m))) (n : Nat) :
    R.Le (norm (a n * pow z n)) (R.ofQ (mq B * qpw (rad m) n)) := by
  have hp := pow_bound_q (mul_nonneg hρ (rad_nonneg m)) hz n
  have ha := norm_nonneg (a n)
  refine R.le_trans (norm_mul_le _ _) (R.le_of_eqv_of_le (R.mul_comm _ _) (R.le_trans
    (R.mul_le_mul_nonneg hp ha) ?_))
  have hA' := hA n
  generalize norm (a n) = x at ha hA' ⊢
  refine R.le_trans (R.le_of_eqv (RE.eqv [x] (e1 := .mul (.const (qpw (ρ * rad m) n)) (.var 0))
    (e2 := .mul (.const (qpw (rad m) n)) (.mul (.var 0) (.const (qpw ρ n)))) fun v => by
      simp only [RE.ev]
      refine Q.eqv_trans (Q.mul_respects (qpw_mul ρ (rad m) n) (Q.eqv_refl _)) ?_
      generalize qpw ρ n = P; generalize qpw (rad m) n = W; generalize v 0 = u
      unfold Q.Eqv; simp only [mul_num, mul_den, Int.natCast_mul]; iring))
    (R.le_trans (R.mul_le_mul_ofQ (qpw_nonneg m n) hA') (R.le_of_eqv (RE.eqv []
      (e1 := .mul (.const (qpw (rad m) n)) (.const (mq B))) (e2 := .const (mq B * qpw (rad m) n))
      fun v => Q.mul_comm _ _)))

/-- **`Σ aₙ zⁿ`** for `‖aₙ‖ ρⁿ ≤ B`, on `‖z‖ ≤ ρ m/(m+1)`. -/
def psumRho (a : Nat → Cx) (B : Nat) (ρ : Q) (hρ : Q.Le 0 ρ) (hA : RhoCoeffs a B ρ) (m : Nat)
    (z : Cx) (hz : R.Le (norm z) (R.ofQ (ρ * rad m))) : Cx :=
  psumT a B m z (term_bound_rho hρ hA hz)

theorem psumRho_spec {a : Nat → Cx} {B : Nat} {ρ : Q} (hρ : Q.Le 0 ρ) (hA : RhoCoeffs a B ρ)
    {m : Nat} {z : Cx} (hz : R.Le (norm z) (R.ofQ (ρ * rad m))) (k N : Nat)
    (hN : radμ B m k ≤ N) :
    R.Le (norm (psumN a z N + -psumRho a B ρ hρ hA m z hz)) (R.ofQ (invSucc k + invSucc k)) :=
  psumT_spec _ k N hN

/-- **`Σ aₙ zⁿ` respects equality, and does not depend on `m`.** -/
theorem psumRho_respects {a : Nat → Cx} {B : Nat} {ρ : Q} (hρ : Q.Le 0 ρ) (hA : RhoCoeffs a B ρ)
    {m m' : Nat} {z z' : Cx} (hz : R.Le (norm z) (R.ofQ (ρ * rad m)))
    (hz' : R.Le (norm z') (R.ofQ (ρ * rad m'))) (h : Eqv z z') :
    Eqv (psumRho a B ρ hρ hA m z hz) (psumRho a B ρ hρ hA m' z' hz') :=
  psumT_eqv _ _ h

theorem qpw_one : ∀ n, Q.Eqv (qpw 1 n) 1
  | 0 => Q.eqv_refl _
  | n + 1 => Q.eqv_trans (qmul_one _) (qpw_one n)

/-- **Radius `1` is the case `ρ = 1`.** -/
theorem rhoCoeffs_one {a : Nat → Cx} {B : Nat} (hA : RadCoeffs a B) : RhoCoeffs a B 1 :=
  fun n => R.le_of_eqv_of_le (R.eqv_trans (R.mul_respects (R.eqv_refl _)
    (R.ofQ_eqv (qpw_one n))) (RE.eqv [norm (a n)] (e1 := .mul (.var 0) (.const 1))
      (e2 := .var 0) fun v => by
        simp only [RE.ev]; exact qmul_one _)) (hA n)

/-! ## The rescaled geometric series -/

theorem pow_step (X Y c z : Cx) : Eqv ((X * Y) * (c * z)) ((X * c) * (Y * z)) :=
  ⟨RE.eqv [X.re, X.im, Y.re, Y.im, c.re, c.im, z.re, z.im]
    (e1 := (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.add (.mul
      (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7))))) (.neg (.mul (.add (.mul (.var 0) (.var
      3)) (.mul (.var 1) (.var 2))) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6)))))))
    (e2 := (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.add (.mul
      (.var 2) (.var 6)) (.neg (.mul (.var 3) (.var 7))))) (.neg (.mul (.add (.mul (.var 0) (.var
      5)) (.mul (.var 1) (.var 4))) (.add (.mul (.var 2) (.var 7)) (.mul (.var 3) (.var 6)))))))
    fun v => by qring,
  RE.eqv [X.re, X.im, Y.re, Y.im, c.re, c.im, z.re, z.im]
    (e1 := (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.add (.mul
      (.var 4) (.var 7)) (.mul (.var 5) (.var 6)))) (.mul (.add (.mul (.var 0) (.var 3)) (.mul
      (.var 1) (.var 2))) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7)))))))
    (e2 := (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.add (.mul
      (.var 2) (.var 7)) (.mul (.var 3) (.var 6)))) (.mul (.add (.mul (.var 0) (.var 5)) (.mul
      (.var 1) (.var 4))) (.add (.mul (.var 2) (.var 6)) (.neg (.mul (.var 3) (.var 7)))))))
    fun v => by qring⟩

/-- `(c z)ⁿ = cⁿ zⁿ`. -/
theorem pow_mul (c z : Cx) : ∀ n, Eqv (pow (c * z) n) (pow c n * pow z n)
  | 0 => eqv_symm (mul_one_eqv _)
  | n + 1 => eqv_trans (mul_respects (pow_mul c z n) (eqv_refl _)) (pow_step _ _ _ _)

theorem psumN_terms {a b : Nat → Cx} {z w : Cx} (h : ∀ n, Eqv (a n * pow z n) (b n * pow w n)) :
    ∀ N, Eqv (psumN a z N) (psumN b w N)
  | 0 => h 0
  | N + 1 => add_respects (psumN_terms h N) (h _)

/-- `‖cⁿ‖ ρⁿ ≤ 1` for `‖c‖ ≤ q`, `q ρ ≤ 1`. -/
theorem geoRho {c : Cx} {q ρ : Q} (hq : Q.Le 0 q) (hρ : Q.Le 0 ρ) (hc : R.Le (norm c) (R.ofQ q))
    (hqρ : Q.Le (q * ρ) 1) : RhoCoeffs (pow c) 1 ρ := fun n =>
  R.le_trans (R.mul_le_mul_nonneg (pow_bound_q hq hc n) (R.ofQ_le (qpw_nonneg' hρ n)))
    (R.le_of_eqv_of_le (RE.eqv [] (e1 := .mul (.const (qpw q n)) (.const (qpw ρ n)))
      (e2 := .const (qpw (q * ρ) n)) fun v => Q.eqv_symm (qpw_mul q ρ n))
      (R.ofQ_le (Q.le_of_le_of_eqv (qpw_le_one (mul_nonneg hq hρ) hqρ n) (by
        unfold Q.Eqv; simp only [mq, ofInt, show (1 : Q).num = 1 from rfl,
          show (1 : Q).den = 1 from rfl]; decide))))

theorem norm_cz_le {c z : Cx} {q ρ : Q} {m : Nat} (hq : Q.Le 0 q) (hρ : Q.Le 0 ρ)
    (hc : R.Le (norm c) (R.ofQ q)) (hqρ : Q.Le (q * ρ) 1)
    (hz : R.Le (norm z) (R.ofQ (ρ * rad m))) : R.Le (norm (c * z)) (R.ofQ (rad m)) :=
  R.le_trans (norm_mul_le_of hc) (R.le_trans (R.mul_le_mul_ofQ hq hz) (R.le_of_eqv_of_le (RE.eqv []
    (e1 := .mul (.const q) (.const (ρ * rad m))) (e2 := .const ((q * ρ) * rad m)) fun v => by
      simp only [RE.ev]; exact Q.eqv_symm (Q.mul_assoc _ _ _))
    (R.ofQ_le (Q.le_of_le_of_eqv (Q.mul_le_mul (mul_nonneg hq hρ) hqρ (rad_nonneg m)
      (Q.le_refl _)) (by
        unfold Q.Eqv; simp only [mul_num, mul_den, rad, show (1 : Q).num = 1 from rfl,
          show (1 : Q).den = 1 from rfl]; first | iring | (push_cast; iring))))))

/-- **Termwise equal series have equal sums.** -/
theorem psumT_terms {a b : Nat → Cx} {B B' m m' : Nat} {z w : Cx}
    (hT : ∀ n, R.Le (norm (a n * pow z n)) (R.ofQ (mq B * qpw (rad m) n)))
    (hT' : ∀ n, R.Le (norm (b n * pow w n)) (R.ofQ (mq B' * qpw (rad m') n)))
    (h : ∀ n, Eqv (a n * pow z n) (b n * pow w n)) :
    Eqv (psumT a B m z hT) (psumT b B' m' w hT') :=
  CauchySeq.lim_eqv _ _ (psumN_terms h)

/-- **The rescaled geometric series**: `(1 − c z) · Σ cⁿ zⁿ = 1` for `‖c‖ ≤ q`, `q ρ ≤ 1`,
  `‖z‖ ≤ ρ m/(m+1)`. -/
theorem geom_rho {c : Cx} {q ρ : Q} (hq : Q.Le 0 q) (hρ : Q.Le 0 ρ)
    (hc : R.Le (norm c) (R.ofQ q)) (hqρ : Q.Le (q * ρ) 1) (m : Nat) (z : Cx)
    (hz : R.Le (norm z) (R.ofQ (ρ * rad m))) :
    Eqv ((ofR (R.ofQ 1) + -(c * z)) * psumRho (pow c) 1 ρ hρ (geoRho hq hρ hc hqρ) m z hz)
      (ofR (R.ofQ 1)) := by
  have hcz := norm_cz_le hq hρ hc hqρ hz
  have E : Eqv (psumRho (pow c) 1 ρ hρ (geoRho hq hρ hc hqρ) m z hz)
      (psumR (fun _ => ofR (R.ofQ 1)) 1 m geoCoeffs (c * z) hcz) :=
    psumT_terms _ _ fun n => eqv_trans (eqv_symm (pow_mul c z n)) (eqv_symm (one_mul_eqv _))
  exact eqv_trans (mul_respects (eqv_refl _) E) (geom m (c * z) hcz)

end Cx

end TDLean.Constructive
