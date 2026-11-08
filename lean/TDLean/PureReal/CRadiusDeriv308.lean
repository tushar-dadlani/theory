/-
  TDLean.PureReal.CRadiusDeriv308 -- **H180: termwise differentiation inside the radius, with no axioms at all**
  (the parts of `TDLean.Constructive.CxRadiusDeriv` and `CxLogDerivHolo` the height-308 chain uses).

  * **The shift bound** (`C.qsum_shift`): `xₙ₊₁ = r xₙ + yₙ`, `xₙ ≥ 0`, `r = m/(m+1)` give
    `Σ_{n ≤ N} xₙ ≤ (m+1)(x₀ + Σ_{n ≤ N} yₙ)`; hence `Σ rⁿ ≤ m+1`, `Σ (n+1) rⁿ ≤ (m+1)(m+2)` and
    `Σ Tₙ(r) ≤ (m+1)²(m+2)` (`C.qT`, `C.qT_sum_le`), with `ρ Tₙ(ρ r) = ρⁿ Tₙ(r)` (`C.qT_scale`).
  * **The remainder of a power**: `n1 ((z+h)ⁿ⁺¹ − zⁿ⁺¹ − (n+1) zⁿ h) ≤ Tₙ(s) (n1 h)²` for `n1 z, n1 (z+h) ≤ s`
    (`C.powRem_bound_q`).
  * The derivative's coefficients `(n+1) aₙ₊₁` satisfy the radius bound on the same disk (`C.dCoeffs_rho`), so
    `F' = Σ (n+1) aₙ₊₁ zⁿ` is defined there (`C.psumRhoD`), and **termwise differentiation**
    (`C.psumRho_hasDeriv`) holds with the modulus `ω k = C (k+1)`, `C = B (j+1)² (m+1)²(m+2)` (`C.dC`).
  * `n1 (Σ aₙ zⁿ) ≤ B(m+1) + 2` inside the radius (`C.psumRho_norm_le`).

  Guards: `TDLean/Audit/PureRealWave220.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CRadius
import TDLean.PureReal.CSeriesDeriv

set_option Elab.async false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

/-! ### Sums in `Q` and the shift bound -/

/-- `Σ_{n ≤ N} f n`. -/
def qsum (f : Nat → Q) : Nat → Q
  | 0 => f 0
  | N + 1 => qsum f N + f (N + 1)

theorem qsum_mono {f g : Nat → Q} (h : ∀ n, Q.Le (f n) (g n)) : ∀ N, Q.Le (qsum f N) (qsum g N)
  | 0 => h 0
  | N + 1 => Q.add_le_add (qsum_mono h N) (h _)

theorem qsum_nonneg {f : Nat → Q} (h : ∀ n, Q.Le 0 (f n)) : ∀ N, Q.Le 0 (qsum f N)
  | 0 => h 0
  | N + 1 => Q.add_nonneg (qsum_nonneg h N) (h _)

theorem qsum_zero : ∀ N, Q.Eqv (qsum (fun _ => (0 : Q)) N) 0
  | 0 => Q.eqv_refl' _
  | N + 1 => Q.eqv_trans' (Q.add_respects (qsum_zero N) (Q.eqv_refl' _)) (show Q.Eqv ((0 : Q) + 0) 0 by pring)

theorem absorb_alg (m : Nat) (X : Q) : Q.Eqv (qn (m + 1) * (X + -(rad m * X))) X := by
  unfold rad; pring

theorem cancel_alg (r X W : Q) : Q.Eqv ((r * X + W) + -(r * X)) W := by pring

/-- `X ≤ r X + W` gives `X ≤ (m+1) W`, for `r = m/(m+1)`. -/
theorem absorb {m : Nat} {X W : Q} (h : Q.Le X (rad m * X + W)) : Q.Le X (qn (m + 1) * W) :=
  Q.le_of_eqv_of_le (absorb_alg m X) (Q.mul_le_mul_left' (Q.ofNat_nonneg _)
    (Q.le_of_le_of_eqv (Q.add_le_add h (Q.le_refl _)) (cancel_alg _ _ _)))

theorem shift_alg (A r B C D E : Q) : Q.Eqv ((A + (r * B + C)) + (r * D + E)) (A + (r * (B + D) + (C + E))) := by
  pring

/-- **The shift bound**: `xₙ₊₁ = r xₙ + yₙ`, `xₙ ≥ 0` give `Σ x ≤ (m+1)(x₀ + Σ y)`. -/
theorem qsum_shift {m : Nat} {x y : Nat → Q} (hx : ∀ n, Q.Le 0 (x n))
    (hrec : ∀ n, Q.Eqv (x (n + 1)) (rad m * x n + y n)) (N : Nat) :
    Q.Le (qsum x N) (qn (m + 1) * (x 0 + qsum y N)) := by
  have I : ∀ N, Q.Eqv (qsum x (N + 1)) (x 0 + (rad m * qsum x N + qsum y N)) := by
    intro N
    induction N with
    | zero => exact Q.add_respects (Q.eqv_refl' _) (hrec 0)
    | succ N ih => exact Q.eqv_trans' (Q.add_respects ih (hrec _)) (shift_alg _ _ _ _ _ _)
  refine absorb (Q.le_of_le_of_eqv (Q.le_of_le_of_eqv (Q.le_add_of_nonneg_right (hx (N + 1))) (I N)) ?_)
  generalize x 0 = a; generalize qsum x N = b; generalize qsum y N = c; generalize rad m = r; pring

/-! ### The three sums -/

theorem qpw_le_succ (m n : Nat) : Q.Le (qpw (rad m) (n + 1)) (qpw (rad m) n) :=
  Q.le_of_le_of_eqv (Q.mul_le_mul_left' (qpw_nonneg m n) (rad_le_one m)) (qmul_one _)

theorem geo_sum_le (m N : Nat) : Q.Le (qsum (qpw (rad m)) N) (qn (m + 1)) := by
  have h := qsum_shift (m := m) (y := fun _ => 0) (qpw_nonneg m) (fun n => by
    show Q.Eqv (qpw (rad m) n * rad m) (rad m * qpw (rad m) n + 0)
    generalize qpw (rad m) n = P; generalize rad m = r; pring) N
  refine Q.le_of_le_of_eqv h (Q.eqv_trans' (Q.mul_respects (Q.eqv_refl' _) (Q.add_respects (Q.eqv_refl' _) (qsum_zero N))) ?_)
  show Q.Eqv (qn (m + 1) * (1 + 0)) (qn (m + 1))
  pring

/-- `xₙ = (n+1) rⁿ`. -/
def qlin (q : Q) (n : Nat) : Q := qn (n + 1) * qpw q n

theorem lin_sum_le (m N : Nat) : Q.Le (qsum (qlin (rad m)) N) (qn ((m + 1) * (m + 2))) := by
  have h := qsum_shift (m := m) (y := fun n => qpw (rad m) (n + 1))
    (fun n => Q.mul_nonneg (Q.ofNat_nonneg _) (qpw_nonneg m n)) (fun n => by
      show Q.Eqv (qn (n + 1 + 1) * (qpw (rad m) n * rad m)) (rad m * (qn (n + 1) * qpw (rad m) n) + qpw (rad m) n * rad m)
      generalize qpw (rad m) n = P; generalize rad m = r; pring) N
  have hy := Q.le_trans (qsum_mono (g := qpw (rad m)) (fun n => qpw_le_succ m n) N) (geo_sum_le m N)
  refine Q.le_trans h (Q.le_of_le_of_eqv (Q.mul_le_mul_left' (Q.ofNat_nonneg _) (Q.add_le_add (Q.le_refl _) hy)) ?_)
  show Q.Eqv (qn (m + 1) * (qn (0 + 1) * 1 + qn (m + 1))) (qn ((m + 1) * (m + 2)))
  pring

/-- `T₀ = 0`, `Tₙ₊₁(s) = s Tₙ(s) + (n+1) sⁿ`. -/
def qT (s : Q) : Nat → Q
  | 0 => 0
  | n + 1 => s * qT s n + qlin s n

theorem qT_nonneg {s : Q} (hs : Q.Le 0 s) : ∀ n, Q.Le 0 (qT s n)
  | 0 => Q.le_refl _
  | n + 1 => Q.add_nonneg (Q.mul_nonneg hs (qT_nonneg hs n)) (Q.mul_nonneg (Q.ofNat_nonneg _) (qpw_nonneg' hs n))

/-- The constant `(m+1)²(m+2)`. -/
def Kr (m : Nat) : Nat := (m + 1) * ((m + 1) * (m + 2))

theorem qT_sum_le (m N : Nat) : Q.Le (qsum (qT (rad m)) N) (qn (Kr m)) := by
  have h := qsum_shift (m := m) (y := qlin (rad m)) (qT_nonneg (rad_nonneg m)) (fun n => Q.eqv_refl' _) N
  refine Q.le_trans h (Q.le_of_le_of_eqv (Q.mul_le_mul_left' (Q.ofNat_nonneg _) (Q.add_le_add (Q.le_refl _) (lin_sum_le m N))) ?_)
  show Q.Eqv (qn (m + 1) * (0 + qn ((m + 1) * (m + 2)))) (qn ((m + 1) * ((m + 1) * (m + 2))))
  pring

/-- **Scaling**: `ρ Tₙ(ρ r) = ρⁿ Tₙ(r)`. -/
theorem qT_scale (ρ r : Q) : ∀ n, Q.Eqv (ρ * qT (ρ * r) n) (qpw ρ n * qT r n)
  | 0 => show Q.Eqv (ρ * 0) (1 * 0) by pring
  | n + 1 => by
    have ih := qT_scale ρ r n
    have pm := qpw_mul ρ r n
    show Q.Eqv (ρ * ((ρ * r) * qT (ρ * r) n + qn (n + 1) * qpw (ρ * r) n))
      ((qpw ρ n * ρ) * (r * qT r n + qn (n + 1) * qpw r n))
    refine Q.eqv_trans' (?_ : Q.Eqv _ ((ρ * r) * (ρ * qT (ρ * r) n) + qn (n + 1) * (ρ * qpw (ρ * r) n)))
      (Q.eqv_trans' (Q.add_respects (Q.mul_respects (Q.eqv_refl' _) ih)
        (Q.mul_respects (Q.eqv_refl' _) (Q.mul_respects (Q.eqv_refl' _) pm))) ?_)
    · generalize qT (ρ * r) n = T; generalize qpw (ρ * r) n = P; pring
    · generalize qpw ρ n = A; generalize qpw r n = W; generalize qT r n = T; pring

/-! ### Rational helpers -/

theorem le_mul_of_one_le {x t : Q} (hx : Q.Le 0 x) (ht : Q.Le 1 t) : Q.Le x (x * t) :=
  Q.le_of_eqv_of_le (qmul_one x) (Q.mul_le_mul_left' hx ht)

theorem one_le_rho {ρ : Q} {j : Nat} (h : Q.Le (invSucc j) ρ) : Q.Le 1 (ρ * qn (j + 1)) :=
  Q.le_of_eqv_of_le (show Q.Eqv (invSucc j * qn (j + 1)) 1 by pring)
    (Q.mul_le_mul (Q.invSucc_nonneg j) h (Q.ofNat_nonneg _) (Q.le_refl _))

theorem one_le_sq {t : Q} (h : Q.Le 1 t) : Q.Le 1 (t * t) :=
  Q.le_of_eqv_of_le (qmul_one 1) (Q.mul_le_mul (by decide) h (by decide) h)

/-- `(2m+1)/(2m+2) · 2m/(2m+1) = m/(m+1)`. -/
theorem rad_split (m : Nat) : Q.Eqv (rad (2 * m + 1) * rad (2 * m)) (rad m) := by
  unfold rad; pring

/-! ### The remainder of a power -/

/-- **`n1 ((z+h)ⁿ⁺¹ − zⁿ⁺¹ − (n+1) zⁿ h) ≤ Tₙ(s) (n1 h)²`** for `n1 z, n1 (z+h) ≤ s`. -/
theorem powRem_bound_q {s : Q} (hs : Q.Le 0 s) {z h : C} (hz : R.Le (n1 z) (R.ofQ s))
    (hzh : R.Le (n1 (z + h)) (R.ofQ s)) : ∀ n, R.Le (n1 (powRem z h n)) (R.ofQ (qT s n) * (n1 h * n1 h))
  | 0 => R.le_of_eqv_of_le (n1_zero_eqv (powRem_zero z h)) (R.mul_nonneg (R.ofQ_le (Q.le_refl _)) (sq_nonneg_n1 h))
  | n + 1 => by
    have hn := sq_nonneg_n1 h
    have hc : R.Le (n1 (natC (n + 1) * pow z n)) (R.ofQ (qn (n + 1) * qpw s n)) :=
      n1_mul_le_of (n1_natC _) (pow_bound_q hs hz n)
    refine R.le_of_eqv_of_le (n1_respects (powRem_succ z h n)) (R.le_trans (n1_add_le _ _)
      (R.le_trans (R.add_le_add (R.le_trans (n1_mul_le_ofQ hzh) (R.mul_le_mul_ofQ hs (powRem_bound_q hs hz hzh n)))
        (R.le_trans (n1_mul_le_ofQ hc) (R.mul_le_mul_ofQ (Q.mul_nonneg (Q.ofNat_nonneg _) (qpw_nonneg' hs n))
          (n1_mul_le h h)))) ?_))
    generalize n1 h * n1 h = η at hn ⊢
    exact R.le_of_eqv (RE.eqv [η] (e1 := .add (.mul (.const s) (.mul (.const (qT s n)) (.var 0)))
      (.mul (.const (qn (n + 1) * qpw s n)) (.var 0))) (e2 := .mul (.const (qT s (n + 1))) (.var 0)) fun v => by
        show Q.Eqv (s * (qT s n * v 0) + qn (n + 1) * qpw s n * v 0) ((s * qT s n + qn (n + 1) * qpw s n) * v 0)
        generalize qT s n = T; generalize qpw s n = P; generalize v 0 = u; pring)

/-! ### Coefficient bounds -/

theorem rmr {a b c : R} (h : R.Le a b) (hc : R.Le (R.ofQ 0) c) : R.Le (a * c) (b * c) :=
  R.le_of_eqv_of_le (R.mul_comm _ _) (R.le_of_le_of_eqv (R.mul_le_mul_left hc h) (R.mul_comm _ _))

theorem R.mul_le_mul_left_ofQ {X : R} (hX : R.Le (R.ofQ 0) X) {p p' : Q} (h : Q.Le p p') :
    R.Le (X * R.ofQ p) (X * R.ofQ p') :=
  R.mul_le_mul_left hX (R.ofQ_le h)

/-- `n1 aₙ₊₁ ρⁿ ≤ B (j+1)` for `ρ ≥ 1/(j+1)`. -/
theorem rho_shift {a : Nat → C} {B : Nat} {ρ : Q} {j : Nat} (hρ : Q.Le 0 ρ) (hj : Q.Le (invSucc j) ρ)
    (hA : RhoCoeffs a B ρ) (n : Nat) : R.Le (n1 (a (n + 1)) * R.ofQ (qpw ρ n)) (R.ofQ (qn B * qn (j + 1))) := by
  have hX := n1_nonneg (a (n + 1))
  refine R.le_trans (R.mul_le_mul_left_ofQ hX (le_mul_of_one_le (qpw_nonneg' hρ n) (one_le_rho hj)))
    (R.le_of_eqv_of_le (RE.eqv [n1 (a (n + 1))] (e1 := .mul (.var 0) (.const (qpw ρ n * (ρ * qn (j + 1)))))
      (e2 := .mul (.mul (.var 0) (.const (qpw ρ (n + 1)))) (.const (qn (j + 1)))) fun v => by
        show Q.Eqv (v 0 * (qpw ρ n * (ρ * qn (j + 1)))) (v 0 * (qpw ρ n * ρ) * qn (j + 1))
        generalize qpw ρ n = P; generalize v 0 = u; pring)
      (R.le_trans (rmr (hA (n + 1)) (R.ofQ_le (Q.ofNat_nonneg _))) (R.le_of_eqv (R.ofQ_mulE _ _))))

theorem qn_le_of {a b : Nat} (h : a ≤ b) : Q.Le (qn a) (qn b) := Q.ofZ_le (Z.ofNat_le h)

/-- **The derivative's coefficients**: `n1 ((n+1) aₙ₊₁) (ρ r')ⁿ ≤ B (j+1)(2m+2)`, `r' = (2m+1)/(2m+2)`. -/
theorem dCoeffs_rho {a : Nat → C} {B : Nat} {ρ : Q} {j : Nat} (hρ : Q.Le 0 ρ) (hj : Q.Le (invSucc j) ρ)
    (hA : RhoCoeffs a B ρ) (m : Nat) : RhoCoeffs (dCoeffs a) (B * (j + 1) * (2 * m + 2)) (ρ * rad (2 * m + 1)) := fun n => by
  have hdec : Q.Le (qn (n + 1) * qpw (rad (2 * m + 1)) n) (qn (2 * m + 1 + 1)) :=
    Q.le_trans (Q.mul_le_mul (Q.ofNat_nonneg _) (qn_le_of (Nat.le_trans (Nat.le_of_eq (Nat.add_comm n 1))
      (Nat.add_le_add_right (Nat.le_add_left 1 (2 * m + 1)) n)))
      (qpw_nonneg _ n) (Q.le_refl _)) (qpw_decay (2 * m + 1) n)
  refine R.le_trans (rmr (n1_mul_le_ofQ (n1_natC _)) (R.ofQ_le (qpw_nonneg' (Q.mul_nonneg hρ (rad_nonneg _)) n)))
    (R.le_of_eqv_of_le (RE.eqv [n1 (a (n + 1))] (e1 := .mul (.mul (.const (qn (n + 1))) (.var 0)) (.const (qpw (ρ * rad (2 * m + 1)) n)))
      (e2 := .mul (.mul (.var 0) (.const (qpw ρ n))) (.const (qn (n + 1) * qpw (rad (2 * m + 1)) n))) fun v => by
        show Q.Eqv (qn (n + 1) * v 0 * qpw (ρ * rad (2 * m + 1)) n) (v 0 * qpw ρ n * (qn (n + 1) * qpw (rad (2 * m + 1)) n))
        refine Q.eqv_trans' (Q.mul_respects (Q.eqv_refl' _) (qpw_mul ρ (rad (2 * m + 1)) n)) ?_
        generalize qpw ρ n = P; generalize qpw (rad (2 * m + 1)) n = W; generalize v 0 = u; pring)
      (R.le_trans (rmr (rho_shift hρ hj hA n) (R.ofQ_le (Q.mul_nonneg (Q.ofNat_nonneg _) (qpw_nonneg _ n))))
        (R.le_trans (R.le_of_eqv (R.ofQ_mulE _ _)) (R.ofQ_le (Q.le_of_le_of_eqv (Q.mul_le_mul_left'
          (Q.mul_nonneg (Q.ofNat_nonneg _) (Q.ofNat_nonneg _)) hdec)
          (show Q.Eqv (qn B * qn (j + 1) * qn (2 * m + 1 + 1)) (qn (B * (j + 1) * (2 * m + 2))) by pring))))))

theorem rho_d_nonneg {ρ : Q} (hρ : Q.Le 0 ρ) (m : Nat) : Q.Le 0 (ρ * rad (2 * m + 1)) := Q.mul_nonneg hρ (rad_nonneg _)

theorem disk_d {ρ : Q} {m : Nat} {z : C} (hz : R.Le (n1 z) (R.ofQ (ρ * rad m))) :
    R.Le (n1 z) (R.ofQ (ρ * rad (2 * m + 1) * rad (2 * m))) :=
  R.le_of_le_of_eqv hz (R.ofQ_eqv (Q.eqv_trans' (Q.mul_respects (Q.eqv_refl' _) (Q.eqv_symm' (rad_split m)))
    (Q.eqv_symm' (Q.mul_assoc _ _ _))))

/-- **The termwise derivative** `Σ (n+1) aₙ₊₁ zⁿ`, on the same disk `n1 z ≤ ρ m/(m+1)`. -/
def psumRhoD {a : Nat → C} {B : Nat} {ρ : Q} {j : Nat} (hρ : Q.Le 0 ρ) (hj : Q.Le (invSucc j) ρ) (hA : RhoCoeffs a B ρ)
    (m : Nat) (z : C) (hz : R.Le (n1 z) (R.ofQ (ρ * rad m))) : C :=
  psumRho (dCoeffs a) (B * (j + 1) * (2 * m + 2)) (ρ * rad (2 * m + 1)) (rho_d_nonneg hρ m) (dCoeffs_rho hρ hj hA m) (2 * m) z
    (disk_d hz)

/-! ### The remainder of the partial sums -/

/-- `n1 (aₙ₊₁ Pₙ) ≤ B (j+1)² Tₙ(r) (n1 h)²` on the disk. -/
theorem rem_term_rho {a : Nat → C} {B : Nat} {ρ : Q} {j m : Nat} (hρ : Q.Le 0 ρ) (hj : Q.Le (invSucc j) ρ)
    (hA : RhoCoeffs a B ρ) {z h : C} (hz : R.Le (n1 z) (R.ofQ (ρ * rad m))) (hzh : R.Le (n1 (z + h)) (R.ofQ (ρ * rad m)))
    (n : Nat) : R.Le (n1 (a (n + 1) * powRem z h n)) (R.ofQ (qn B * (qn ((j + 1) * (j + 1)) * qT (rad m) n)) * (n1 h * n1 h)) := by
  have hs := Q.mul_nonneg hρ (rad_nonneg m)
  have hP := powRem_bound_q hs hz hzh n
  have hn := sq_nonneg_n1 h
  have hX := n1_nonneg (a (n + 1))
  have coef : R.Le (n1 (a (n + 1)) * R.ofQ (qT (ρ * rad m) n)) (R.ofQ (qn B * (qn ((j + 1) * (j + 1)) * qT (rad m) n))) :=
    R.le_trans (R.mul_le_mul_left_ofQ hX (le_mul_of_one_le (qT_nonneg hs n) (one_le_sq (one_le_rho hj))))
      (R.le_of_eqv_of_le (RE.eqv [n1 (a (n + 1))]
        (e1 := .mul (.var 0) (.const (qT (ρ * rad m) n * ((ρ * qn (j + 1)) * (ρ * qn (j + 1))))))
        (e2 := .mul (.mul (.var 0) (.const (qpw ρ (n + 1)))) (.const (qn ((j + 1) * (j + 1)) * qT (rad m) n))) fun v => by
          have sc := qT_scale ρ (rad m) n
          show Q.Eqv (v 0 * (qT (ρ * rad m) n * ((ρ * qn (j + 1)) * (ρ * qn (j + 1)))))
            (v 0 * (qpw ρ n * ρ) * (qn ((j + 1) * (j + 1)) * qT (rad m) n))
          refine Q.eqv_trans' (?_ : Q.Eqv _ (v 0 * (ρ * (ρ * qT (ρ * rad m) n) * (qn (j + 1) * qn (j + 1)))))
            (Q.eqv_trans' (Q.mul_respects (Q.eqv_refl' _) (Q.mul_respects (Q.mul_respects (Q.eqv_refl' _) sc) (Q.eqv_refl' _))) ?_)
          · generalize qT (ρ * rad m) n = T; generalize v 0 = u; pring
          · generalize qpw ρ n = P; generalize qT (rad m) n = T; generalize v 0 = u; pring)
        (R.le_trans (rmr (hA (n + 1)) (R.ofQ_le (Q.mul_nonneg (Q.ofNat_nonneg _) (qT_nonneg (rad_nonneg m) n))))
          (R.le_of_eqv (R.ofQ_mulE _ _))))
  refine R.le_trans (n1_mul_le _ _) (R.le_of_eqv_of_le (R.mul_comm _ _) (R.le_trans (rmr hP hX) ?_))
  generalize n1 (a (n + 1)) = X at coef hX ⊢
  generalize n1 h * n1 h = η at hn ⊢
  exact R.le_of_eqv_of_le (RE.eqv [X, η] (e1 := .mul (.mul (.const (qT (ρ * rad m) n)) (.var 1)) (.var 0))
    (e2 := .mul (.mul (.var 0) (.const (qT (ρ * rad m) n))) (.var 1)) fun v => by
      show Q.Eqv (qT (ρ * rad m) n * v 1 * v 0) (v 0 * qT (ρ * rad m) n * v 1)
      generalize qT (ρ * rad m) n = T; generalize v 0 = u; generalize v 1 = w; pring)
    (rmr coef hn)

/-- **The remainder of the partial sums**: `≤ B (j+1)² Σ Tₙ(r) (n1 h)²`. -/
theorem psumRem_bound_rho {a : Nat → C} {B : Nat} {ρ : Q} {j m : Nat} (hρ : Q.Le 0 ρ) (hj : Q.Le (invSucc j) ρ)
    (hA : RhoCoeffs a B ρ) {z h : C} (hz : R.Le (n1 z) (R.ofQ (ρ * rad m))) (hzh : R.Le (n1 (z + h)) (R.ofQ (ρ * rad m))) :
    ∀ N, R.Le (n1 (psumRem a z h N)) (R.ofQ (qn B * (qn ((j + 1) * (j + 1)) * qsum (qT (rad m)) N)) * (n1 h * n1 h))
  | 0 => R.le_of_eqv_of_le (n1_respects (psumRem_zero a z h)) (rem_term_rho hρ hj hA hz hzh 0)
  | N + 1 => by
    refine R.le_of_eqv_of_le (n1_respects (psumRem_succ a z h N)) (R.le_trans (n1_add_le _ _)
      (R.le_trans (R.add_le_add (psumRem_bound_rho hρ hj hA hz hzh N) (rem_term_rho hρ hj hA hz hzh (N + 1))) ?_))
    have hn := sq_nonneg_n1 h
    generalize n1 h * n1 h = η at hn ⊢
    exact R.le_of_eqv (RE.eqv [η]
      (e1 := .add (.mul (.const (qn B * (qn ((j + 1) * (j + 1)) * qsum (qT (rad m)) N))) (.var 0))
        (.mul (.const (qn B * (qn ((j + 1) * (j + 1)) * qT (rad m) (N + 1)))) (.var 0)))
      (e2 := .mul (.const (qn B * (qn ((j + 1) * (j + 1)) * qsum (qT (rad m)) (N + 1)))) (.var 0)) fun v => by
        show Q.Eqv (qn B * (qn ((j + 1) * (j + 1)) * qsum (qT (rad m)) N) * v 0 + qn B * (qn ((j + 1) * (j + 1)) * qT (rad m) (N + 1)) * v 0)
          (qn B * (qn ((j + 1) * (j + 1)) * (qsum (qT (rad m)) N + qT (rad m) (N + 1))) * v 0)
        generalize qsum (qT (rad m)) N = U; generalize qT (rad m) (N + 1) = T; generalize v 0 = u; pring)

/-- The constant `C = B (j+1)² (m+1)²(m+2)`. -/
def dC (B j m : Nat) : Nat := B * ((j + 1) * (j + 1)) * Kr m

theorem radμ_le_l (B m n B' m' : Nat) : radμ B m n ≤ radμ B m n + radμ B' m' n + 1 :=
  Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _)

theorem radμ_le_r (B m n B' m' : Nat) : radμ B' m' n ≤ radμ B m n + radμ B' m' n := Nat.le_add_left _ _

/-- **The remainder of the sum**: `n1 (F(z+h) − F z − F'(z) h) ≤ C (n1 h)²` on the disk, `n1 h ≤ 1`. -/
theorem psumRho_rem {a : Nat → C} {B : Nat} {ρ : Q} {j : Nat} (hρ : Q.Le 0 ρ) (hj : Q.Le (invSucc j) ρ)
    (hA : RhoCoeffs a B ρ) {m : Nat} {z h : C} (hz : R.Le (n1 z) (R.ofQ (ρ * rad m)))
    (hzh : R.Le (n1 (z + h)) (R.ofQ (ρ * rad m))) (hh : R.Le (n1 h) (R.ofQ (qn 1))) :
    R.Le (n1 (psumRho a B ρ hρ hA m (z + h) hzh + -psumRho a B ρ hρ hA m z hz + -(psumRhoD hρ hj hA m z hz * h)))
      (R.ofQ (qn (dC B j m)) * (n1 h * n1 h)) := by
  refine R.le_of_le_add_small (c := 6) fun n => ?_
  obtain ⟨N, hN⟩ : ∃ N, N = radμ B m n + radμ (B * (j + 1) * (2 * m + 2)) (2 * m) n := ⟨_, rfl⟩
  have e1 := psumRho_spec hρ hA hzh n (N + 1) (hN ▸ radμ_le_l _ _ _ _ _)
  have e2 := psumRho_spec hρ hA hz n (N + 1) (hN ▸ radμ_le_l _ _ _ _ _)
  have e3 := psumRho_spec (rho_d_nonneg hρ m) (dCoeffs_rho hρ hj hA m) (disk_d hz) n N (hN ▸ radμ_le_r _ _ _ _ _)
  have D := R.le_trans (psumRem_bound_rho hρ hj hA hz hzh N) (rmr
    (R.ofQ_le (Q.le_of_le_of_eqv (Q.mul_le_mul_left' (Q.ofNat_nonneg _) (Q.mul_le_mul_left' (Q.ofNat_nonneg _) (qT_sum_le m N)))
      (show Q.Eqv (qn B * (qn ((j + 1) * (j + 1)) * qn (Kr m))) (qn (dC B j m)) by unfold dC; pring))) (sq_nonneg_n1 h))
  have t3 := R.le_trans (n1_mul_le _ h) (R.le_trans (rmr (R.le_of_eqv_of_le (n1_sub_comm _ _) e3) (n1_nonneg h))
    (R.mul_le_mul_left (R.ofQ_le (Q.add_nonneg (Q.invSucc_nonneg _) (Q.invSucc_nonneg _))) hh))
  refine R.le_of_eqv_of_le (n1_respects (rem_split_alg _ _ _ _ _ _ _)) (R.le_trans (n1_add_le _ _)
    (R.le_trans (R.add_le_add (R.le_trans (n1_add_le _ _) (R.add_le_add (R.le_trans (n1_add_le _ _)
      (R.add_le_add D (R.le_of_eqv_of_le (n1_sub_comm _ _) e1)))
      (R.le_of_eqv_of_le (n1_neg _) (R.le_of_eqv_of_le (n1_sub_comm _ _) e2))))
      (R.le_of_eqv_of_le (n1_neg _) t3)) ?_))
  have hn := sq_nonneg_n1 h
  generalize n1 h * n1 h = η at hn D ⊢
  exact R.le_of_eqv (RE.eqv [η]
    (e1 := .add (.add (.add (.mul (.const (qn (dC B j m))) (.var 0)) (.const (invSucc n + invSucc n)))
      (.const (invSucc n + invSucc n))) (.mul (.const (invSucc n + invSucc n)) (.const (qn 1))))
    (e2 := .add (.mul (.const (qn (dC B j m))) (.var 0)) (.const (qn 6 * invSucc n))) fun v => by
      show Q.Eqv (qn (dC B j m) * v 0 + (invSucc n + invSucc n) + (invSucc n + invSucc n) + (invSucc n + invSucc n) * qn 1)
        (qn (dC B j m) * v 0 + qn 6 * invSucc n)
      generalize qn (dC B j m) = c; generalize invSucc n = i; generalize v 0 = u; pring)

/-! ### Termwise differentiation -/

/-- **A derivative on a closed disk** `n1 z ≤ s`, for functions defined there. -/
def HasDerivDisk (s : Q) (F G : (z : C) → R.Le (n1 z) (R.ofQ s) → C) (ω : Nat → Nat) : Prop :=
  ∀ (k : Nat) (z h : C) (hz : R.Le (n1 z) (R.ofQ s)) (hzh : R.Le (n1 (z + h)) (R.ofQ s)),
    R.Le (n1 h) (R.ofQ (invSucc (ω k))) → R.Le (n1 (F (z + h) hzh + -F z hz + -(G z hz * h))) (R.ofQ (invSucc k) * n1 h)

/-- **Termwise differentiation inside the radius**: `(Σ aₙ zⁿ)' = Σ (n+1) aₙ₊₁ zⁿ` on `n1 z ≤ ρ m/(m+1)`, with the
  modulus `ω k = C (k+1)`. -/
theorem psumRho_hasDeriv {a : Nat → C} {B : Nat} {ρ : Q} {j : Nat} (hρ : Q.Le 0 ρ) (hj : Q.Le (invSucc j) ρ)
    (hA : RhoCoeffs a B ρ) (m : Nat) :
    HasDerivDisk (ρ * rad m) (psumRho a B ρ hρ hA m) (psumRhoD hρ hj hA m) (fun k => dC B j m * (k + 1)) := by
  intro k z h hz hzh hs
  have hn := n1_nonneg h
  have hsq : R.Le (n1 h * n1 h) (R.ofQ (invSucc (dC B j m * (k + 1))) * n1 h) := rmr hs hn
  have hh : R.Le (n1 h) (R.ofQ (qn 1)) :=
    R.le_trans hs (R.ofQ_le (Q.le_of_le_of_eqv (Q.invSucc_le_one _) (show Q.Eqv 1 (qn 1) by decide)))
  refine R.le_trans (psumRho_rem hρ hj hA hz hzh hh) (R.le_trans (R.mul_le_mul_ofQ (Q.ofNat_nonneg _) hsq) ?_)
  generalize n1 h = η at hn ⊢
  refine R.le_trans (R.le_of_eqv (RE.eqv [η]
    (e1 := .mul (.const (qn (dC B j m))) (.mul (.const (invSucc (dC B j m * (k + 1)))) (.var 0)))
    (e2 := .mul (.const (qn (dC B j m) * invSucc (dC B j m * (k + 1)))) (.var 0)) fun v => by
      show Q.Eqv (qn (dC B j m) * (invSucc (dC B j m * (k + 1)) * v 0)) (qn (dC B j m) * invSucc (dC B j m * (k + 1)) * v 0)
      generalize qn (dC B j m) = c; generalize invSucc (dC B j m * (k + 1)) = i; generalize v 0 = u; pring))
    (rmr (R.ofQ_le (Q.ofNat_mul_invSucc_le (Nat.le_succ _))) hn)

/-! ### A bound on power series -/

theorem psumN_n1_le {a : Nat → C} {B m : Nat} {z : C}
    (hT : ∀ n, R.Le (n1 (a n * pow z n)) (R.ofQ (qn B * qpw (rad m) n))) : ∀ N,
    R.Le (n1 (psumN a z N)) (R.ofQ (qn B * qsum (qpw (rad m)) N))
  | 0 => hT 0
  | N + 1 => R.le_trans (n1_add_le _ _) (R.le_trans (R.add_le_add (psumN_n1_le hT N) (hT (N + 1)))
      (R.le_of_eqv (R.eqv_trans R.ofQ_add (R.ofQ_eqv (show Q.Eqv (qn B * qsum (qpw (rad m)) N + qn B * qpw (rad m) (N + 1))
        (qn B * (qsum (qpw (rad m)) N + qpw (rad m) (N + 1))) by
        generalize qsum (qpw (rad m)) N = U; generalize qpw (rad m) (N + 1) = P; generalize qn B = b; pring)))))

/-- **`n1 (Σ aₙ zⁿ) ≤ B(m+1) + 2`** inside the radius. -/
theorem psumRho_norm_le {a : Nat → C} {B : Nat} {ρ : Q} (hρ : Q.Le 0 ρ) (hA : RhoCoeffs a B ρ)
    {m : Nat} {z : C} (hz : R.Le (n1 z) (R.ofQ (ρ * rad m))) :
    R.Le (n1 (psumRho a B ρ hρ hA m z hz)) (R.ofQ (qn (B * (m + 1) + 2))) := by
  have e := psumRho_spec hρ hA hz 0 (radμ B m 0) (Nat.le_refl _)
  have p := R.le_trans (psumN_n1_le (term_bound_rho hρ hA hz) (radμ B m 0))
    (R.ofQ_le (Q.mul_le_mul_left' (Q.ofNat_nonneg _) (geo_sum_le m _)))
  generalize psumN a z (radμ B m 0) = P at e p
  generalize psumRho a B ρ hρ hA m z hz = S at e ⊢
  refine R.le_of_eqv_of_le (n1_respects (sub_back P S)) (R.le_trans (n1_add_le _ _)
    (R.le_trans (R.add_le_add p (R.le_of_eqv_of_le (n1_neg _) e)) (R.le_of_eqv (R.eqv_trans R.ofQ_add (R.ofQ_eqv ?_)))))
  show Q.Eqv (qn B * qn (m + 1) + (invSucc 0 + invSucc 0)) (qn (B * (m + 1) + 2))
  pring

end C

end TDLean.PureReal
