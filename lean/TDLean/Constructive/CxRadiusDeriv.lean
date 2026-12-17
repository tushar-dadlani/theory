/-
  TDLean.Constructive.CxRadiusDeriv -- termwise differentiation inside the radius.

  * **The shift bound** (`qsum_shift`): if `xₙ₊₁ = r xₙ + yₙ` with `xₙ ≥ 0`, `r = m/(m+1)`, then
    `Σ_{n ≤ N} xₙ ≤ (m+1)(x₀ + Σ_{n ≤ N} yₙ)`. Three uses give `Σ rⁿ ≤ m+1`,
    `Σ (n+1) rⁿ ≤ (m+1)(m+2)` and `Σ Tₙ(r) ≤ (m+1)²(m+2)`, where `T₀ = 0`,
    `Tₙ₊₁(s) = s Tₙ(s) + (n+1) sⁿ` (`qT`).
  * **The remainder of a power**: `‖(z+h)ⁿ⁺¹ − zⁿ⁺¹ − (n+1) zⁿ h‖ ≤ Tₙ(s) ‖h‖²` for
    `‖z‖, ‖z+h‖ ≤ s` (`powRem_bound_q`); and `ρ Tₙ(ρ r) = ρⁿ Tₙ(r)` (`qT_scale`).
  * For `‖aₙ‖ ρⁿ ≤ B`, `ρ ≥ 1/(j+1)`: the derivative's coefficients `(n+1) aₙ₊₁` have
    `‖·‖ (ρ r')ⁿ ≤ B (j+1)(2m+2)` with `r' = (2m+1)/(2m+2)` (`dCoeffs_rho`), and
    `r' · 2m/(2m+1) = m/(m+1)`, so `F' = Σ (n+1) aₙ₊₁ zⁿ` is defined on the same disk.
  * **Termwise differentiation** (`Cx.psumRho_hasDeriv`): on the disk `‖z‖ ≤ ρ m/(m+1)`,
    `‖F(z+h) − F z − F'(z) h‖ ≤ C ‖h‖²` with `C = B (j+1)² (m+1)²(m+2)`, so `F' = F'` with the
    modulus `ω k = C (k+1)` (`Cx.HasDerivDisk`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxRescale
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

/-! ## Sums in `Q` and the shift bound -/

/-- `Σ_{n ≤ N} f n`. -/
def qsum (f : Nat → Q) : Nat → Q
  | 0 => f 0
  | N + 1 => qsum f N + f (N + 1)

theorem qsum_mono {f g : Nat → Q} (h : ∀ n, Q.Le (f n) (g n)) : ∀ N, Q.Le (qsum f N) (qsum g N)
  | 0 => h 0
  | N + 1 => Q.add_le_add (qsum_mono h N) (h _)

theorem qsum_nonneg {f : Nat → Q} (h : ∀ n, Q.Le 0 (f n)) : ∀ N, Q.Le 0 (qsum f N)
  | 0 => h 0
  | N + 1 => add_nonneg (qsum_nonneg h N) (h _)

theorem qsum_zero : ∀ N, Q.Eqv (qsum (fun _ => (0 : Q)) N) 0
  | 0 => Q.eqv_refl _
  | N + 1 => Q.eqv_trans (Q.add_respects (qsum_zero N) (Q.eqv_refl _)) (by
      unfold Q.Eqv; simp only [add_num, add_den, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; decide)

theorem shift_alg (A r B C D E : Q) :
    Q.Eqv ((A + (r * B + C)) + (r * D + E)) (A + (r * (B + D) + (C + E))) := by
  unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, Int.natCast_mul]; iring

theorem absorb_alg (m : Nat) (X : Q) :
    Q.Eqv (ofInt ((m + 1 : Nat) : Int) * (X + -(rad m * X))) X := by
  unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, ofInt, rad,
    Int.natCast_mul]; first | iring | (push_cast; iring)

theorem cancel_alg (r X W : Q) : Q.Eqv ((r * X + W) + -(r * X)) W := by
  unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, Int.natCast_mul]
  iring

/-- `X ≤ r X + W` gives `X ≤ (m+1) W`, for `r = m/(m+1)`. -/
theorem absorb {m : Nat} {X W : Q} (h : Q.Le X (rad m * X + W)) :
    Q.Le X (ofInt ((m + 1 : Nat) : Int) * W) :=
  Q.le_of_eqv_of_le (absorb_alg m X) (Q.mul_le_mul_left' (ofInt_nonneg _)
    (Q.le_of_le_of_eqv (Q.add_le_add h (Q.le_refl _)) (cancel_alg _ _ _)))

/-- **The shift bound**: `xₙ₊₁ = r xₙ + yₙ`, `xₙ ≥ 0` give `Σ x ≤ (m+1)(x₀ + Σ y)`. -/
theorem qsum_shift {m : Nat} {x y : Nat → Q} (hx : ∀ n, Q.Le 0 (x n))
    (hrec : ∀ n, Q.Eqv (x (n + 1)) (rad m * x n + y n)) (N : Nat) :
    Q.Le (qsum x N) (ofInt ((m + 1 : Nat) : Int) * (x 0 + qsum y N)) := by
  have I : ∀ N, Q.Eqv (qsum x (N + 1)) (x 0 + (rad m * qsum x N + qsum y N)) := by
    intro N
    induction N with
    | zero => exact Q.add_respects (Q.eqv_refl _) (hrec 0)
    | succ N ih => exact Q.eqv_trans (Q.add_respects ih (hrec _)) (shift_alg _ _ _ _ _ _)
  refine absorb (Q.le_of_le_of_eqv (Q.le_of_le_of_eqv (Q.le_add_of_nonneg_right (hx (N + 1)))
    (I N)) ?_)
  unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, Int.natCast_mul]; iring

/-! ## The three sums -/

theorem geo_sum_le (m N : Nat) : Q.Le (qsum (qpw (rad m)) N) (mq (m + 1)) :=
  Q.le_of_le_of_eqv (qsum_shift (y := fun _ => 0) (qpw_nonneg m) (fun n => by
    change Q.Eqv (qpw (rad m) n * rad m) _
    generalize qpw (rad m) n = P
    unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, Int.natCast_mul,
      show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; iring) N)
    (Q.eqv_trans (Q.mul_respects (Q.eqv_refl _) (Q.add_respects (Q.eqv_refl _) (qsum_zero N)))
      (by
        unfold Q.Eqv; simp only [qpw, add_num, add_den, mul_num, mul_den, mq, ofInt,
          show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
          show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; first | iring | (push_cast; iring)))

/-- `xₙ = (n+1) rⁿ`. -/
def qlin (q : Q) (n : Nat) : Q := mq (n + 1) * qpw q n

theorem lin_sum_le (m N : Nat) : Q.Le (qsum (qlin (rad m)) N) (mq ((m + 1) * (m + 2))) := by
  have h := qsum_shift (y := fun n => qpw (rad m) (n + 1))
    (fun n => mul_nonneg (ofInt_nonneg _) (qpw_nonneg m n)) (fun n => by
      change Q.Eqv (mq (n + 1 + 1) * (qpw (rad m) n * rad m))
        (rad m * (mq (n + 1) * qpw (rad m) n) + qpw (rad m) n * rad m)
      generalize qpw (rad m) n = P
      unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt, rad,
        Int.natCast_mul]; first | iring | (push_cast; iring)) N
  have hy := Q.le_trans (qsum_mono (g := qpw (rad m)) (fun n => qpw_anti m n 1) N)
    (geo_sum_le m N)
  refine Q.le_trans h (Q.le_of_le_of_eqv (Q.mul_le_mul_left' (ofInt_nonneg _)
    (Q.add_le_add (Q.le_refl _) hy)) ?_)
  unfold Q.Eqv; simp only [qlin, qpw, add_num, add_den, mul_num, mul_den, mq, ofInt,
    show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; first | iring | (push_cast; iring)

/-- `T₀ = 0`, `Tₙ₊₁(s) = s Tₙ(s) + (n+1) sⁿ`, so `Tₙ(s) = n(n+1)/2 · sⁿ⁻¹`. -/
def qT (s : Q) : Nat → Q
  | 0 => 0
  | n + 1 => s * qT s n + qlin s n

theorem qT_nonneg {s : Q} (hs : Q.Le 0 s) : ∀ n, Q.Le 0 (qT s n)
  | 0 => Q.le_refl _
  | n + 1 => add_nonneg (mul_nonneg hs (qT_nonneg hs n))
      (mul_nonneg (ofInt_nonneg _) (Cx.qpw_nonneg' hs n))

/-- The constant `(m+1)²(m+2)`. -/
def Kr (m : Nat) : Nat := (m + 1) * ((m + 1) * (m + 2))

theorem qT_sum_le (m N : Nat) : Q.Le (qsum (qT (rad m)) N) (mq (Kr m)) := by
  have h := qsum_shift (m := m) (y := qlin (rad m)) (qT_nonneg (rad_nonneg m))
    (fun n => Q.eqv_refl _) N
  refine Q.le_trans h (Q.le_of_le_of_eqv (Q.mul_le_mul_left' (ofInt_nonneg _)
    (Q.add_le_add (Q.le_refl _) (lin_sum_le m N))) ?_)
  unfold Q.Eqv; simp only [qT, Kr, add_num, add_den, mul_num, mul_den, mq, ofInt,
    show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; first | iring | (push_cast; iring)

/-- **Scaling**: `ρ Tₙ(ρ r) = ρⁿ Tₙ(r)`. -/
theorem qT_scale (ρ r : Q) : ∀ n, Q.Eqv (ρ * qT (ρ * r) n) (qpw ρ n * qT r n)
  | 0 => by
    unfold Q.Eqv; simp only [qT, qpw, mul_num, mul_den, show (0 : Q).num = 0 from rfl,
      show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl,
      show (1 : Q).den = 1 from rfl]; simp
  | n + 1 => by
    have ih := qT_scale ρ r n
    have pm := qpw_mul ρ r n
    change Q.Eqv (ρ * ((ρ * r) * qT (ρ * r) n + mq (n + 1) * qpw (ρ * r) n))
      ((qpw ρ n * ρ) * (r * qT r n + mq (n + 1) * qpw r n))
    refine Q.eqv_trans (?_ : Q.Eqv _ ((ρ * r) * (ρ * qT (ρ * r) n) +
      mq (n + 1) * (ρ * qpw (ρ * r) n))) (Q.eqv_trans (Q.add_respects
        (Q.mul_respects (Q.eqv_refl _) ih) (Q.mul_respects (Q.eqv_refl _)
          (Q.mul_respects (Q.eqv_refl _) pm))) ?_)
    · generalize qT (ρ * r) n = T; generalize qpw (ρ * r) n = P
      unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, Int.natCast_mul]; iring
    · generalize qpw ρ n = A; generalize qpw r n = W; generalize qT r n = T
      unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, Int.natCast_mul]; iring

/-! ## Rational helpers -/

theorem le_mul_of_one_le {x t : Q} (hx : Q.Le 0 x) (ht : Q.Le 1 t) : Q.Le x (x * t) :=
  Q.le_of_eqv_of_le (qmul_one x) (Q.mul_le_mul_left' hx ht)

theorem one_le_rho {ρ : Q} {j : Nat} (h : Q.Le (invSucc j) ρ) : Q.Le 1 (ρ * mq (j + 1)) :=
  Q.le_of_eqv_of_le (by
    unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, invSucc,
      show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; first | iring | (push_cast; iring))
    (Q.mul_le_mul (invSucc_nonneg j) h (ofInt_nonneg _) (Q.le_refl _))

theorem one_le_sq {t : Q} (h : Q.Le 1 t) : Q.Le 1 (t * t) :=
  Q.le_of_eqv_of_le (qmul_one 1) (Q.mul_le_mul one_nonneg h one_nonneg h)

/-- `(2m+1)/(2m+2) · 2m/(2m+1) = m/(m+1)`. -/
theorem rad_split (m : Nat) : Q.Eqv (rad (2 * m + 1) * rad (2 * m)) (rad m) := by
  unfold Q.Eqv; simp only [mul_num, mul_den, rad, Int.natCast_mul]; first | iring | (push_cast; iring)

theorem R.mul_le_mul_left_ofQ {X : R} (hX : R.Le (R.ofQ 0) X) {p p' : Q} (h : Q.Le p p') :
    R.Le (X * R.ofQ p) (X * R.ofQ p') :=
  R.le_of_eqv_of_le (R.mul_comm _ _) (R.le_of_le_of_eqv (R.mul_le_mul_nonneg (R.ofQ_le h) hX)
    (R.mul_comm _ _))

namespace Cx

/-! ## The remainder of a power -/

/-- **`‖(z+h)ⁿ⁺¹ − zⁿ⁺¹ − (n+1) zⁿ h‖ ≤ Tₙ(s) ‖h‖²`** for `‖z‖, ‖z+h‖ ≤ s`. -/
theorem powRem_bound_q {s : Q} (hs : Q.Le 0 s) {z h : Cx} (hz : R.Le (norm z) (R.ofQ s))
    (hzh : R.Le (norm (z + h)) (R.ofQ s)) :
    ∀ n, R.Le (norm (powRem z h n)) (R.ofQ (qT s n) * (norm h * norm h))
  | 0 => R.le_of_eqv (R.eqv_trans (norm_zero_eqv (powRem_zero z h)) (RE.eqv [norm h * norm h]
      (e1 := .const 0) (e2 := .mul (.const 0) (.var 0)) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den,
          show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; simp))
  | n + 1 => by
    have hn := sq_nonneg_norm h
    have hc : R.Le (norm (natC (n + 1) * pow z n)) (R.ofQ (mq (n + 1) * qpw s n)) :=
      R.le_trans (norm_mul_le_of (norm_natC _)) (R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _)
        (pow_bound_q hs hz n)) (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq (n + 1)))
          (.const (qpw s n))) (e2 := .const (mq (n + 1) * qpw s n)) fun _ => Q.eqv_refl _)))
    refine R.le_of_eqv_of_le (norm_respects (powRem_succ z h n)) (R.le_trans (norm_add_le _ _)
      (R.le_trans (R.add_le_add (R.le_trans (norm_mul_le_of hzh) (R.mul_le_mul_ofQ hs
        (powRem_bound_q hs hz hzh n))) (R.le_trans (norm_mul_le_of hc) (R.mul_le_mul_ofQ
          (mul_nonneg (ofInt_nonneg _) (qpw_nonneg' hs n)) (norm_mul_le h h)))) ?_))
    generalize norm h * norm h = η at hn ⊢
    exact R.le_of_eqv (RE.eqv [η] (e1 := .add (.mul (.const s) (.mul (.const (qT s n)) (.var 0)))
      (.mul (.const (mq (n + 1) * qpw s n)) (.var 0)))
      (e2 := .mul (.const (qT s (n + 1))) (.var 0)) fun v => by
        simp only [RE.ev]
        change Q.Eqv _ ((s * qT s n + mq (n + 1) * qpw s n) * v 0)
        generalize qT s n = T; generalize mq (n + 1) * qpw s n = L; generalize v 0 = u
        unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, Int.natCast_mul]; iring)

/-! ## Coefficient bounds -/

/-- `‖aₙ₊₁‖ ρⁿ ≤ B (j+1)` for `ρ ≥ 1/(j+1)`. -/
theorem rho_shift {a : Nat → Cx} {B : Nat} {ρ : Q} {j : Nat} (hρ : Q.Le 0 ρ)
    (hj : Q.Le (invSucc j) ρ) (hA : RhoCoeffs a B ρ) (n : Nat) :
    R.Le (norm (a (n + 1)) * R.ofQ (qpw ρ n)) (R.ofQ (mq B * mq (j + 1))) :=
  R.le_trans (R.mul_le_mul_left_ofQ (norm_nonneg _) (le_mul_of_one_le (qpw_nonneg' hρ n)
    (one_le_rho hj))) (R.le_of_eqv_of_le (RE.eqv [norm (a (n + 1))]
      (e1 := .mul (.var 0) (.const (qpw ρ n * (ρ * mq (j + 1)))))
      (e2 := .mul (.mul (.var 0) (.const (qpw ρ (n + 1)))) (.const (mq (j + 1)))) fun v => by
        simp only [RE.ev]
        change Q.Eqv _ (v 0 * (qpw ρ n * ρ) * mq (j + 1))
        generalize qpw ρ n = P; generalize v 0 = u
        unfold Q.Eqv; simp only [mul_num, mul_den, Int.natCast_mul]; iring)
      (R.le_trans (R.mul_le_mul_nonneg (hA (n + 1)) (R.ofQ_le (ofInt_nonneg _)))
        (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq B)) (.const (mq (j + 1))))
          (e2 := .const (mq B * mq (j + 1))) fun _ => Q.eqv_refl _))))

/-- **The derivative's coefficients**: `‖(n+1) aₙ₊₁‖ (ρ r')ⁿ ≤ B (j+1)(2m+2)`,
  `r' = (2m+1)/(2m+2)`. -/
theorem dCoeffs_rho {a : Nat → Cx} {B : Nat} {ρ : Q} {j : Nat} (hρ : Q.Le 0 ρ)
    (hj : Q.Le (invSucc j) ρ) (hA : RhoCoeffs a B ρ) (m : Nat) :
    RhoCoeffs (dCoeffs a) (B * (j + 1) * (2 * m + 2)) (ρ * rad (2 * m + 1)) := fun n => by
  have hX := norm_nonneg (a (n + 1))
  have hdec : Q.Le (mq (n + 1) * qpw (rad (2 * m + 1)) n) (mq (2 * m + 1 + 1)) :=
    Q.le_trans (Q.mul_le_mul (ofInt_nonneg _) (ofInt_le (by omega)) (qpw_nonneg _ n)
      (Q.le_refl _)) (qpw_decay (2 * m + 1) n)
  refine R.le_trans (R.mul_le_mul_nonneg (norm_mul_le_of (norm_natC _)) (R.ofQ_le
    (qpw_nonneg' (mul_nonneg hρ (rad_nonneg _)) n))) (R.le_of_eqv_of_le (RE.eqv
      [norm (a (n + 1))] (e1 := .mul (.mul (.const (mq (n + 1))) (.var 0))
        (.const (qpw (ρ * rad (2 * m + 1)) n)))
      (e2 := .mul (.mul (.var 0) (.const (qpw ρ n)))
        (.const (mq (n + 1) * qpw (rad (2 * m + 1)) n))) fun v => by
        simp only [RE.ev]
        refine Q.eqv_trans (Q.mul_respects (Q.eqv_refl _) (qpw_mul ρ (rad (2 * m + 1)) n)) ?_
        generalize qpw ρ n = P; generalize qpw (rad (2 * m + 1)) n = W; generalize v 0 = u
        unfold Q.Eqv; simp only [mul_num, mul_den, Int.natCast_mul]; iring)
      (R.le_trans (R.mul_le_mul_nonneg (rho_shift hρ hj hA n) (R.ofQ_le (mul_nonneg
        (ofInt_nonneg _) (qpw_nonneg _ n)))) (R.le_trans (R.mul_le_mul_ofQ (mul_nonneg
          (ofInt_nonneg _) (ofInt_nonneg _)) (R.ofQ_le hdec)) (R.le_of_eqv (RE.eqv []
            (e1 := .mul (.const (mq B * mq (j + 1))) (.const (mq (2 * m + 1 + 1))))
            (e2 := .const (mq (B * (j + 1) * (2 * m + 2)))) fun v => by
              simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt,
                Int.natCast_mul]; first | iring | (push_cast; iring))))))

theorem rho_d_nonneg {ρ : Q} (hρ : Q.Le 0 ρ) (m : Nat) : Q.Le 0 (ρ * rad (2 * m + 1)) :=
  mul_nonneg hρ (rad_nonneg _)

theorem disk_d {ρ : Q} {m : Nat} {z : Cx} (hz : R.Le (norm z) (R.ofQ (ρ * rad m))) :
    R.Le (norm z) (R.ofQ (ρ * rad (2 * m + 1) * rad (2 * m))) :=
  R.le_of_le_of_eqv hz (R.ofQ_eqv (Q.eqv_trans (Q.mul_respects (Q.eqv_refl _)
    (Q.eqv_symm (rad_split m))) (Q.eqv_symm (Q.mul_assoc _ _ _))))

/-- **The termwise derivative** `Σ (n+1) aₙ₊₁ zⁿ`, on the same disk `‖z‖ ≤ ρ m/(m+1)`. -/
def psumRhoD {a : Nat → Cx} {B : Nat} {ρ : Q} {j : Nat} (hρ : Q.Le 0 ρ)
    (hj : Q.Le (invSucc j) ρ) (hA : RhoCoeffs a B ρ) (m : Nat) (z : Cx)
    (hz : R.Le (norm z) (R.ofQ (ρ * rad m))) : Cx :=
  psumRho (dCoeffs a) (B * (j + 1) * (2 * m + 2)) (ρ * rad (2 * m + 1)) (rho_d_nonneg hρ m)
    (dCoeffs_rho hρ hj hA m) (2 * m) z (disk_d hz)

/-! ## The remainder of the partial sums -/

/-- `‖aₙ₊₁ Pₙ‖ ≤ B (j+1)² Tₙ(r) ‖h‖²` on the disk. -/
theorem rem_term_rho {a : Nat → Cx} {B : Nat} {ρ : Q} {j m : Nat} (hρ : Q.Le 0 ρ)
    (hj : Q.Le (invSucc j) ρ) (hA : RhoCoeffs a B ρ) {z h : Cx}
    (hz : R.Le (norm z) (R.ofQ (ρ * rad m))) (hzh : R.Le (norm (z + h)) (R.ofQ (ρ * rad m)))
    (n : Nat) :
    R.Le (norm (a (n + 1) * powRem z h n))
      (R.ofQ (mq B * (mq ((j + 1) * (j + 1)) * qT (rad m) n)) * (norm h * norm h)) := by
  have hs := mul_nonneg hρ (rad_nonneg m)
  have hP := powRem_bound_q hs hz hzh n
  have hn := sq_nonneg_norm h
  have hX := norm_nonneg (a (n + 1))
  have coef : R.Le (norm (a (n + 1)) * R.ofQ (qT (ρ * rad m) n))
      (R.ofQ (mq B * (mq ((j + 1) * (j + 1)) * qT (rad m) n))) :=
    R.le_trans (R.mul_le_mul_left_ofQ hX (le_mul_of_one_le (qT_nonneg hs n)
      (one_le_sq (one_le_rho hj)))) (R.le_of_eqv_of_le (RE.eqv [norm (a (n + 1))]
        (e1 := .mul (.var 0) (.const (qT (ρ * rad m) n * ((ρ * mq (j + 1)) * (ρ * mq (j + 1))))))
        (e2 := .mul (.mul (.var 0) (.const (qpw ρ (n + 1))))
          (.const (mq ((j + 1) * (j + 1)) * qT (rad m) n))) fun v => by
          simp only [RE.ev]
          have sc := qT_scale ρ (rad m) n
          change Q.Eqv _ (v 0 * (qpw ρ n * ρ) * (mq ((j + 1) * (j + 1)) * qT (rad m) n))
          refine Q.eqv_trans (?_ : Q.Eqv _ (v 0 * (ρ * (ρ * qT (ρ * rad m) n) *
            (mq (j + 1) * mq (j + 1))))) (Q.eqv_trans (Q.mul_respects (Q.eqv_refl _)
              (Q.mul_respects (Q.mul_respects (Q.eqv_refl _) sc) (Q.eqv_refl _))) ?_)
          · generalize qT (ρ * rad m) n = T; generalize v 0 = u
            unfold Q.Eqv; simp only [mul_num, mul_den, Int.natCast_mul]; iring
          · generalize qpw ρ n = P; generalize qT (rad m) n = T; generalize v 0 = u
            unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, Int.natCast_mul]; push_cast
            iring)
        (R.le_trans (R.mul_le_mul_nonneg (hA (n + 1)) (R.ofQ_le (mul_nonneg (ofInt_nonneg _)
          (qT_nonneg (rad_nonneg m) n)))) (R.le_of_eqv (RE.eqv []
            (e1 := .mul (.const (mq B)) (.const (mq ((j + 1) * (j + 1)) * qT (rad m) n)))
            (e2 := .const (mq B * (mq ((j + 1) * (j + 1)) * qT (rad m) n)))
            fun _ => Q.eqv_refl _))))
  refine R.le_trans (norm_mul_le _ _) (R.le_of_eqv_of_le (R.mul_comm _ _) (R.le_trans
    (R.mul_le_mul_nonneg hP hX) ?_))
  generalize norm (a (n + 1)) = X at coef ⊢
  generalize norm h * norm h = η at hn ⊢
  exact R.le_of_eqv_of_le (RE.eqv [X, η] (e1 := .mul (.mul (.const (qT (ρ * rad m) n)) (.var 1))
    (.var 0)) (e2 := .mul (.mul (.var 0) (.const (qT (ρ * rad m) n))) (.var 1)) fun v => by
      simp only [RE.ev]; generalize qT (ρ * rad m) n = T; generalize v 0 = u; generalize v 1 = w
      unfold Q.Eqv; simp only [mul_num, mul_den, Int.natCast_mul]; iring)
    (R.mul_le_mul_nonneg coef hn)

/-- **The remainder of the partial sums**: `≤ B (j+1)² Σ Tₙ(r) ‖h‖²`. -/
theorem psumRem_bound_rho {a : Nat → Cx} {B : Nat} {ρ : Q} {j m : Nat} (hρ : Q.Le 0 ρ)
    (hj : Q.Le (invSucc j) ρ) (hA : RhoCoeffs a B ρ) {z h : Cx}
    (hz : R.Le (norm z) (R.ofQ (ρ * rad m))) (hzh : R.Le (norm (z + h)) (R.ofQ (ρ * rad m))) :
    ∀ N, R.Le (norm (psumRem a z h N))
      (R.ofQ (mq B * (mq ((j + 1) * (j + 1)) * qsum (qT (rad m)) N)) * (norm h * norm h))
  | 0 => R.le_of_eqv_of_le (norm_respects (psumRem_zero a z h)) (rem_term_rho hρ hj hA hz hzh 0)
  | N + 1 => by
    refine R.le_of_eqv_of_le (norm_respects (psumRem_succ a z h N)) (R.le_trans (norm_add_le _ _)
      (R.le_trans (R.add_le_add (psumRem_bound_rho hρ hj hA hz hzh N)
        (rem_term_rho hρ hj hA hz hzh (N + 1))) ?_))
    have hn := sq_nonneg_norm h
    generalize norm h * norm h = η at hn ⊢
    exact R.le_of_eqv (RE.eqv [η]
      (e1 := .add (.mul (.const (mq B * (mq ((j + 1) * (j + 1)) * qsum (qT (rad m)) N))) (.var 0))
        (.mul (.const (mq B * (mq ((j + 1) * (j + 1)) * qT (rad m) (N + 1)))) (.var 0)))
      (e2 := .mul (.const (mq B * (mq ((j + 1) * (j + 1)) * qsum (qT (rad m)) (N + 1))))
        (.var 0)) fun v => by
        simp only [RE.ev]
        change Q.Eqv _ ((mq B * (mq ((j + 1) * (j + 1)) *
          (qsum (qT (rad m)) N + qT (rad m) (N + 1)))) * v 0)
        generalize qsum (qT (rad m)) N = U; generalize qT (rad m) (N + 1) = T
        generalize v 0 = u
        unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, Int.natCast_mul]; iring)

/-- The constant `C = B (j+1)² (m+1)²(m+2)`. -/
def dC (B j m : Nat) : Nat := B * ((j + 1) * (j + 1)) * Kr m

/-- **The remainder of the sum**: `‖F(z+h) − F z − F'(z) h‖ ≤ C ‖h‖²` on the disk, `‖h‖ ≤ 1`. -/
theorem psumRho_rem {a : Nat → Cx} {B : Nat} {ρ : Q} {j : Nat} (hρ : Q.Le 0 ρ)
    (hj : Q.Le (invSucc j) ρ) (hA : RhoCoeffs a B ρ) {m : Nat} {z h : Cx}
    (hz : R.Le (norm z) (R.ofQ (ρ * rad m))) (hzh : R.Le (norm (z + h)) (R.ofQ (ρ * rad m)))
    (hh : R.Le (norm h) (R.ofQ (mq 1))) :
    R.Le (norm (psumRho a B ρ hρ hA m (z + h) hzh + -psumRho a B ρ hρ hA m z hz +
        -(psumRhoD hρ hj hA m z hz * h)))
      (R.ofQ (mq (dC B j m)) * (norm h * norm h)) := by
  refine R.le_of_le_add_small (c := 6) fun n => ?_
  obtain ⟨N, hN⟩ : ∃ N, N = radμ B m n + radμ (B * (j + 1) * (2 * m + 2)) (2 * m) n := ⟨_, rfl⟩
  have e1 := psumRho_spec hρ hA hzh n (N + 1) (by omega)
  have e2 := psumRho_spec hρ hA hz n (N + 1) (by omega)
  have e3 := psumRho_spec (rho_d_nonneg hρ m) (dCoeffs_rho hρ hj hA m) (disk_d hz) n N
    (by omega)
  have D := R.le_trans (psumRem_bound_rho hρ hj hA hz hzh N) (R.mul_le_mul_nonneg
    (R.ofQ_le (Q.le_of_le_of_eqv (Q.mul_le_mul_left' (ofInt_nonneg _) (Q.mul_le_mul_left'
      (ofInt_nonneg _) (qT_sum_le m N))) (show Q.Eqv _ (mq (dC B j m)) by
        unfold Q.Eqv dC; simp only [mul_num, mul_den, mq, ofInt, Int.natCast_mul]; push_cast
        iring))) (sq_nonneg_norm h))
  have t3 := R.le_trans (norm_mul_le _ h) (R.le_trans (R.mul_le_mul_nonneg (R.le_of_eqv_of_le
    (norm_sub_comm _ _) e3) (norm_nonneg h)) (R.mul_le_mul_ofQ (add_nonneg (invSucc_nonneg _)
      (invSucc_nonneg _)) hh))
  refine R.le_of_eqv_of_le (norm_respects (rem_split_alg _ _ _ _ _ _ _)) (R.le_trans
    (norm_add_le _ _) (R.le_trans (R.add_le_add (R.le_trans (norm_add_le _ _) (R.add_le_add
      (R.le_trans (norm_add_le _ _) (R.add_le_add D (R.le_of_eqv_of_le (norm_sub_comm _ _) e1)))
      (R.le_of_eqv_of_le (norm_neg _) (R.le_of_eqv_of_le (norm_sub_comm _ _) e2))))
      (R.le_of_eqv_of_le (norm_neg _) t3)) ?_))
  have hn := sq_nonneg_norm h
  generalize norm h * norm h = η at hn D ⊢
  exact R.le_of_eqv (RE.eqv [η]
    (e1 := .add (.add (.add (.mul (.const (mq (dC B j m))) (.var 0))
      (.const (invSucc n + invSucc n))) (.const (invSucc n + invSucc n)))
      (.mul (.const (invSucc n + invSucc n)) (.const (mq 1))))
    (e2 := .add (.mul (.const (mq (dC B j m))) (.var 0))
      (.const (ofInt ((6 : Nat) : Int) * invSucc n))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt,
        invSucc, Int.natCast_mul]; first | iring | (push_cast; iring))

/-! ## Termwise differentiation -/

/-- **A derivative on a closed disk** `‖z‖ ≤ s`, for functions defined there: from `‖h‖ ≤
  1/(ω k + 1)` on (with `z`, `z + h` in the disk), `‖F(z+h) − F z − G z h‖ ≤ ‖h‖/(k+1)`. -/
def HasDerivDisk (s : Q) (F G : (z : Cx) → R.Le (norm z) (R.ofQ s) → Cx) (ω : Nat → Nat) :
    Prop :=
  ∀ (k : Nat) (z h : Cx) (hz : R.Le (norm z) (R.ofQ s)) (hzh : R.Le (norm (z + h)) (R.ofQ s)),
    R.Le (norm h) (R.ofQ (invSucc (ω k))) →
    R.Le (norm (F (z + h) hzh + -F z hz + -(G z hz * h))) (R.ofQ (invSucc k) * norm h)

/-- **Termwise differentiation inside the radius**: `(Σ aₙ zⁿ)' = Σ (n+1) aₙ₊₁ zⁿ` on
  `‖z‖ ≤ ρ m/(m+1)`, for `‖aₙ‖ ρⁿ ≤ B`, `ρ ≥ 1/(j+1)`, with the modulus `ω k = C (k+1)`. -/
theorem psumRho_hasDeriv {a : Nat → Cx} {B : Nat} {ρ : Q} {j : Nat} (hρ : Q.Le 0 ρ)
    (hj : Q.Le (invSucc j) ρ) (hA : RhoCoeffs a B ρ) (m : Nat) :
    HasDerivDisk (ρ * rad m) (psumRho a B ρ hρ hA m) (psumRhoD hρ hj hA m)
      (fun k => dC B j m * (k + 1)) := by
  intro k z h hz hzh hs
  have hn := norm_nonneg h
  have hsq : R.Le (norm h * norm h) (R.ofQ (invSucc (dC B j m * (k + 1))) * norm h) :=
    R.mul_le_mul_nonneg hs hn
  have hh : R.Le (norm h) (R.ofQ (mq 1)) := R.le_trans hs (R.ofQ_le (Q.le_of_le_of_eqv
    (invSucc_le_one _) (by unfold Q.Eqv; simp only [mq, ofInt]; decide)))
  refine R.le_trans (psumRho_rem hρ hj hA hz hzh hh) (R.le_trans (R.mul_le_mul_ofQ
    (ofInt_nonneg _) hsq) ?_)
  generalize norm h = η at hn ⊢
  refine R.le_trans (R.le_of_eqv (RE.eqv [η]
    (e1 := .mul (.const (mq (dC B j m))) (.mul (.const (invSucc (dC B j m * (k + 1)))) (.var 0)))
    (e2 := .mul (.const (ofInt ((dC B j m : Nat) : Int) * invSucc (dC B j m * (k + 1))))
      (.var 0)) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, invSucc,
        Int.natCast_mul]; first | iring | (push_cast; iring)))
    (R.mul_le_mul_nonneg (R.ofQ_le (ofInt_mul_invSucc_le (Nat.le_succ _))) hn)

end Cx

end TDLean.Constructive
