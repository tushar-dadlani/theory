/-
  TDLean.Spectral.CListProdBound

  ORACLE: spectral-theory/CListProdBound.v

  WHAT IS PROVED. All 8 Rocq results and the definition `prodR`. `prodR f l = ∏_{x ∈ l} f x`
  (a real product over a list of complex numbers, `prodR_eq_prod`). Algebra: `prodR_mult`
  (multiplicative in `f`), `prodR_exp` (`∏ exp (g x) = exp (Σ g x)`), `prodR_nonneg`,
  `prodR_const_ge` (`q^{|l|} ≤ ∏ f` if `q ≤ f` on `l`, `q > 0`), `sumlist_scal`,
  `pow_exp` (`q^n = exp(n log q)`, `q > 0`). The bound: `prodR_le_Wlist`, factorwise lower
  bounds `0 ≤ f x ≤ |E₁(z/x)|` give `∏ f x ≤ |∏ E₁(z/x)|` for the Weierstrass list product
  `Wlist` (`XiProdFactor.Wlist`); `Wlist_filter_split` splits `Wlist` along any predicate.

  TRANSCRIPTION. `Cmod` is `‖·‖`; `Rpower`/`pow` are mathlib's `rpow`/`pow`; `ln` is
  `Real.log`; `In x l` is `x ∈ l`; `length` is `List.length`; Rocq's `filter` with
  `negb (p x)` is `List.filter (fun x => !p x)`.

  MATHLIB IDENTIFICATIONS. `prodR_eq_prod`: `prodR f l = (l.map f).prod`;
  `Wlist_eq_prod`: `Wlist l z = (l.map (Efac z)).prod` (mathlib `List.prod`);
  `pow_exp_rpow`: `pow_exp` is `Real.rpow_natCast` plus `Real.rpow_def_of_pos`.

  FINDINGS. All true as stated, none vacuous. `prodR_le_Wlist` uses `0 ≤ f x` only to
  multiply inequalities; `Wlist_filter_split` is pure commutative algebra (no property of
  `Efac`). Nothing about zeros of `ξ` is proved here.

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CDyadicSum
import TDLean.Spectral.XiProdFactor

namespace TDLean.Spectral.CListProdBound

open TDLean.Spectral.CDyadicSum (sumlist sumlist_eq)
open TDLean.Spectral.XiHadamardProd (Efac)
open TDLean.Spectral.XiProdFactor (Wlist)

/-- ORACLE (definition): spectral-theory/CListProdBound.v : prodR. `∏_{x ∈ l} f x`. -/
noncomputable def prodR (f : ℂ → ℝ) : List ℂ → ℝ
  | [] => 1
  | x :: t => f x * prodR f t

/-- `prodR f l` is mathlib's `List.prod` of `l.map f`. -/
theorem prodR_eq_prod (f : ℂ → ℝ) (l : List ℂ) : prodR f l = (l.map f).prod := by
  induction l with
  | nil => rfl
  | cons x t ih => simp [prodR, ih]

/-- `Wlist l z` is mathlib's `List.prod` of the factors `Efac z ρ`. -/
theorem Wlist_eq_prod (l : List ℂ) (z : ℂ) : Wlist l z = (l.map (Efac z)).prod := by
  induction l with
  | nil => rfl
  | cons x t ih => simp [Wlist, ih]

/-- ORACLE: spectral-theory/CListProdBound.v : prodR_mult. -/
theorem prodR_mult (f g : ℂ → ℝ) (l : List ℂ) :
    prodR (fun x => f x * g x) l = prodR f l * prodR g l := by
  induction l with
  | nil => simp [prodR]
  | cons x t ih => simp only [prodR, ih]; ring

/-- ORACLE: spectral-theory/CListProdBound.v : prodR_exp. -/
theorem prodR_exp (g : ℂ → ℝ) (l : List ℂ) :
    prodR (fun x => Real.exp (g x)) l = Real.exp (sumlist g l) := by
  induction l with
  | nil => simp [prodR, sumlist]
  | cons x t ih => simp only [prodR, sumlist, ih, Real.exp_add]

/-- ORACLE: spectral-theory/CListProdBound.v : prodR_nonneg. -/
theorem prodR_nonneg (f : ℂ → ℝ) (l : List ℂ) (H : ∀ x ∈ l, 0 ≤ f x) : 0 ≤ prodR f l := by
  induction l with
  | nil => simp [prodR]
  | cons x t ih =>
    exact mul_nonneg (H x (by simp)) (ih fun y hy => H y (by simp [hy]))

/-- ORACLE: spectral-theory/CListProdBound.v : prodR_le_Wlist.
Factorwise `0 ≤ f x ≤ ‖Efac z x‖` on `l` gives `∏ f x ≤ ‖Wlist l z‖`. -/
theorem prodR_le_Wlist (f : ℂ → ℝ) (l : List ℂ) (z : ℂ)
    (H : ∀ x ∈ l, 0 ≤ f x ∧ f x ≤ ‖Efac z x‖) : prodR f l ≤ ‖Wlist l z‖ := by
  induction l with
  | nil => simp [prodR, Wlist]
  | cons x t ih =>
    simp only [prodR, Wlist, norm_mul]
    obtain ⟨hf0, hfle⟩ := H x (by simp)
    have ht := ih fun y hy => H y (by simp [hy])
    have h0 := prodR_nonneg f t fun y hy => (H y (by simp [hy])).1
    exact mul_le_mul hfle ht h0 (norm_nonneg _)

/-- ORACLE: spectral-theory/CListProdBound.v : prodR_const_ge. -/
theorem prodR_const_ge (f : ℂ → ℝ) (l : List ℂ) (q : ℝ) (hq : 0 < q) (H : ∀ x ∈ l, q ≤ f x) :
    q ^ l.length ≤ prodR f l := by
  induction l with
  | nil => simp [prodR]
  | cons x t ih =>
    simp only [prodR, List.length_cons, pow_succ]
    have ht := ih fun y hy => H y (by simp [hy])
    have hx := H x (by simp)
    rw [mul_comm]
    exact mul_le_mul hx ht (by positivity) (hq.le.trans hx)

/-- ORACLE: spectral-theory/CListProdBound.v : sumlist_scal. -/
theorem sumlist_scal (c : ℝ) (f : ℂ → ℝ) (l : List ℂ) :
    sumlist (fun x => c * f x) l = c * sumlist f l := by
  induction l with
  | nil => simp [sumlist]
  | cons x t ih => simp only [sumlist, ih]; ring

/-- ORACLE: spectral-theory/CListProdBound.v : pow_exp. `q^n = exp(n log q)` for `q > 0`. -/
theorem pow_exp (q : ℝ) (n : ℕ) (hq : 0 < q) : q ^ n = Real.exp (n * Real.log q) := by
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos hq, mul_comm]

/-- `pow_exp` via mathlib's `rpow`: `q^n = q^(n : ℝ) = exp(log q · n)`. -/
theorem pow_exp_rpow (q : ℝ) (n : ℕ) (hq : 0 < q) :
    q ^ n = q ^ (n : ℝ) ∧ q ^ (n : ℝ) = Real.exp (Real.log q * n) :=
  ⟨(Real.rpow_natCast q n).symm, Real.rpow_def_of_pos hq _⟩

/-- ORACLE: spectral-theory/CListProdBound.v : Wlist_filter_split. -/
theorem Wlist_filter_split (P : ℂ → Bool) (l : List ℂ) (z : ℂ) :
    Wlist l z = Wlist (l.filter P) z * Wlist (l.filter fun x => !P x) z := by
  induction l with
  | nil => simp [Wlist]
  | cons x t ih =>
    cases h : P x
    · simp only [List.filter_cons, h, Bool.not_false, if_true, Bool.false_eq_true, if_false,
        Wlist, ih]
      ring
    · simp only [List.filter_cons, h, Bool.not_true, if_true, Bool.false_eq_true, if_false,
        Wlist, ih]
      ring

end TDLean.Spectral.CListProdBound
