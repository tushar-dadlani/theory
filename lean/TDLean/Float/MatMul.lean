/-
  TDLean.Float.MatMul -- rounding error of classical and fast matrix multiplication.

  NOT a cross-verification file and NOT imported by TDLean.lean.

  Two theorems in the standard model (`Float.Model`):

  * `classical_err` -- classical matmul, entrywise:
        |Ĉ_ab − C_ab| ≤ θ(u_acc, m+1) · Σ_j |A_aj|·|B_jb|.
    The error is relative to |A||B| entrywise and depends only on the accumulator.

  * `fast_err` -- ANY exact bilinear scheme (U, V, W) evaluated in floating point, one
    level, with its pre-additions Σ U·A, Σ V·B rounded in `Rin` and its products and
    output sums rounded in `Racc`:
        |Ĉ_ab − C_ab| ≤ Θ · e_ab · max|A| · max|B|,
        e_ab = Σ_t |W_tab| · ‖U_t‖₁ · ‖V_t‖₁            (the scheme's GROWTH FACTOR),
        Θ = (1+θ_W)·(1+θ_U)·(1+θ_V)·(1+u_acc) − 1,
    with θ_U, θ_V built from u_in and θ_W from u_acc. To first order Θ ≈ (|I||J| + |J||L|)·u_in
    + (|ι| + 2)·u_acc: the pre-additions pay the INPUT precision, times the growth factor.
    This is the shape measured by `scripts/matmul/fp_sim.py` (Strassen: e = 12).

  Both are UPPER bounds. They explain the measurements; showing a scheme is actually worse
  needs a matching lower-bound example, which is not here.
-/
import TDLean.Float.Model
import TDLean.Omega.Basic

namespace TDLean.Float

open Finset

/-! ## Classical matrix multiplication -/

/-- **Classical matmul, entrywise.** Each entry is a floating-point dot product. -/
theorem classical_err (R : RoundModel) {I J L : Type*} [Fintype J]
    (A : I → J → ℝ) (B : J → L → ℝ) (a : I) (b : L) :
    |fsum R univ (fun j => A a j) (fun j => B j b) - ∑ j, A a j * B j b| ≤
      theta R.u (Fintype.card J + 1) * ∑ j, |A a j| * |B j b| := by
  have := fsum_err R univ (fun j => A a j) (fun j => B j b)
  simpa [abs_mul] using this

/-! ## Fast (bilinear) matrix multiplication -/

open TDLean.Omega

variable {I J L ι : Type*} [Fintype I] [Fintype J] [Fintype L] [Fintype ι]
variable [DecidableEq I] [DecidableEq J] [DecidableEq L]

/-- The exact identity a valid scheme computes: `Σ_t W (Σ U·X)(Σ V·Y) = (X·Y)_ab`. -/
theorem _root_.TDLean.Omega.Alg.Valid.eval_eq {A : Alg ℝ I J L ι} (hA : A.Valid)
    (X : I → J → ℝ) (Y : J → L → ℝ) (a : I) (b : L) :
    ∑ t, A.W t a b * ((∑ x : I × J, A.U t x.1 x.2 * X x.1 x.2) *
      (∑ y : J × L, A.V t y.1 y.2 * Y y.1 y.2)) = ∑ j, X a j * Y j b := by
  have expand : ∀ t, A.W t a b * ((∑ x : I × J, A.U t x.1 x.2 * X x.1 x.2) *
      (∑ y : J × L, A.V t y.1 y.2 * Y y.1 y.2)) =
      ∑ x : I × J, ∑ y : J × L,
        (A.U t x.1 x.2 * A.V t y.1 y.2 * A.W t a b) * (X x.1 x.2 * Y y.1 y.2) := by
    intro t
    rw [Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  -- the Brent equations, with the delta written as "y = (x.2, b) and x.1 = a"
  have hV : ∀ (x : I × J) (y : J × L), ∑ t, A.U t x.1 x.2 * A.V t y.1 y.2 * A.W t a b =
      if y = (x.2, b) ∧ x.1 = a then 1 else 0 := by
    intro x y
    rw [hA x.1 x.2 y.1 y.2 a b]
    apply if_congr _ rfl rfl
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨Prod.ext h1.symm h3, h2⟩
    · rintro ⟨h1, h2⟩; rw [h1]; exact ⟨rfl, h2, rfl⟩
  simp only [expand]
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun x _ => Finset.sum_comm).trans ?_
  simp only [← Finset.sum_mul, hV, ite_and, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  rw [Fintype.sum_prod_type]
  simp only [one_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- A bilinear scheme evaluated in floating point: pre-additions in `Rin`, products and the
    output sums in `Racc`. -/
noncomputable def fastEval (Rin Racc : RoundModel) (A : Alg ℝ I J L ι)
    (X : I → J → ℝ) (Y : J → L → ℝ) (a : I) (b : L) : ℝ :=
  fsum Racc univ (fun t => A.W t a b) fun t =>
    Racc.fl (fsum Rin univ (fun x : I × J => A.U t x.1 x.2) (fun x => X x.1 x.2) *
      fsum Rin univ (fun y : J × L => A.V t y.1 y.2) (fun y => Y y.1 y.2))

/-- The growth factor of a scheme at output entry (a, b). -/
def growth (A : Alg ℝ I J L ι) (a : I) (b : L) : ℝ :=
  ∑ t, |A.W t a b| * (∑ x : I × J, |A.U t x.1 x.2|) * (∑ y : J × L, |A.V t y.1 y.2|)

/-- **Error of one level of a fast bilinear scheme.** -/
theorem fast_err (Rin Racc : RoundModel) {A : Alg ℝ I J L ι} (hA : A.Valid)
    (X : I → J → ℝ) (Y : J → L → ℝ) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hX : ∀ i j, |X i j| ≤ α) (hY : ∀ j l, |Y j l| ≤ β) (a : I) (b : L) :
    |fastEval Rin Racc A X Y a b - ∑ j, X a j * Y j b| ≤
      ((1 + theta Racc.u (Fintype.card ι + 1)) *
        ((1 + theta Rin.u (Fintype.card (I × J) + 1)) *
          (1 + theta Rin.u (Fintype.card (J × L) + 1)) * (1 + Racc.u)) - 1) *
        (growth A a b * α * β) := by
  set θU := theta Rin.u (Fintype.card (I × J) + 1)
  set θV := theta Rin.u (Fintype.card (J × L) + 1)
  set θW := theta Racc.u (Fintype.card ι + 1)
  set u := Racc.u
  have hu : 0 ≤ u := Racc.u_nonneg
  have hθU : 0 ≤ θU := theta_nonneg Rin.u_nonneg _
  have hθV : 0 ≤ θV := theta_nonneg Rin.u_nonneg _
  have hθW : 0 ≤ θW := theta_nonneg Racc.u_nonneg _
  -- exact and computed pre-additions, and the ℓ₁ norms of the coefficient tables
  set S : ι → ℝ := fun t => ∑ x : I × J, A.U t x.1 x.2 * X x.1 x.2
  set T : ι → ℝ := fun t => ∑ y : J × L, A.V t y.1 y.2 * Y y.1 y.2
  set Sh : ι → ℝ := fun t => fsum Rin univ (fun x : I × J => A.U t x.1 x.2) (fun x => X x.1 x.2)
  set Th : ι → ℝ := fun t => fsum Rin univ (fun y : J × L => A.V t y.1 y.2) (fun y => Y y.1 y.2)
  set nU : ι → ℝ := fun t => ∑ x : I × J, |A.U t x.1 x.2|
  set nV : ι → ℝ := fun t => ∑ y : J × L, |A.V t y.1 y.2|
  have hnU : ∀ t, 0 ≤ nU t := fun t => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hnV : ∀ t, 0 ≤ nV t := fun t => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have habsU : ∀ t, ∑ x : I × J, |A.U t x.1 x.2 * X x.1 x.2| ≤ nU t * α := fun t => by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun x _ => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hX _ _) (abs_nonneg _)
  have habsV : ∀ t, ∑ y : J × L, |A.V t y.1 y.2 * Y y.1 y.2| ≤ nV t * β := fun t => by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun y _ => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hY _ _) (abs_nonneg _)
  have hS : ∀ t, |Sh t - S t| ≤ θU * (nU t * α) := fun t => by
    have := fsum_err Rin univ (fun x : I × J => A.U t x.1 x.2) (fun x => X x.1 x.2)
    rw [Finset.card_univ] at this
    exact this.trans (mul_le_mul_of_nonneg_left (habsU t) hθU)
  have hT : ∀ t, |Th t - T t| ≤ θV * (nV t * β) := fun t => by
    have := fsum_err Rin univ (fun y : J × L => A.V t y.1 y.2) (fun y => Y y.1 y.2)
    rw [Finset.card_univ] at this
    exact this.trans (mul_le_mul_of_nonneg_left (habsV t) hθV)
  have hS0 : ∀ t, |S t| ≤ nU t * α := fun t =>
    (Finset.abs_sum_le_sum_abs _ _).trans (habsU t)
  have hT0 : ∀ t, |T t| ≤ nV t * β := fun t =>
    (Finset.abs_sum_le_sum_abs _ _).trans (habsV t)
  have hSh : ∀ t, |Sh t| ≤ (1 + θU) * (nU t * α) := fun t => by
    have := abs_sub_abs_le_abs_sub (Sh t) (S t); linarith [hS t, hS0 t]
  have hTh : ∀ t, |Th t| ≤ (1 + θV) * (nV t * β) := fun t => by
    have := abs_sub_abs_le_abs_sub (Th t) (T t); linarith [hT t, hT0 t]
  -- the product step
  set g : ι → ℝ := fun t => (nU t * α) * (nV t * β)
  have hg : ∀ t, 0 ≤ g t := fun t => mul_nonneg (mul_nonneg (hnU t) hα) (mul_nonneg (hnV t) hβ)
  set Θ1 := (1 + θU) * (1 + θV) * (1 + u) - 1
  have hM : ∀ t, |Racc.fl (Sh t * Th t) - S t * T t| ≤ Θ1 * g t := fun t => by
    have e1 := Racc.err (Sh t * Th t)
    have hprod : |Sh t * Th t - S t * T t| ≤ ((1 + θU) * (1 + θV) - 1) * g t := by
      have e : Sh t * Th t - S t * T t = (Sh t - S t) * Th t + S t * (Th t - T t) := by ring
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      have h1 : |Sh t - S t| * |Th t| ≤ θU * (nU t * α) * ((1 + θV) * (nV t * β)) :=
        mul_le_mul (hS t) (hTh t) (abs_nonneg _) (mul_nonneg hθU (mul_nonneg (hnU t) hα))
      have h2 : |S t| * |Th t - T t| ≤ (nU t * α) * (θV * (nV t * β)) :=
        mul_le_mul (hS0 t) (hT t) (abs_nonneg _) (mul_nonneg (hnU t) hα)
      have : θU * (nU t * α) * ((1 + θV) * (nV t * β)) + (nU t * α) * (θV * (nV t * β)) =
          ((1 + θU) * (1 + θV) - 1) * g t := by simp only [g]; ring
      linarith
    have hsh : |Sh t * Th t| ≤ (1 + θU) * (1 + θV) * g t := by
      rw [abs_mul]
      have := mul_le_mul (hSh t) (hTh t) (abs_nonneg _)
        (mul_nonneg (by linarith) (mul_nonneg (hnU t) hα))
      calc |Sh t| * |Th t| ≤ _ := this
        _ = (1 + θU) * (1 + θV) * g t := by simp only [g]; ring
    have e : Racc.fl (Sh t * Th t) - S t * T t =
        (Racc.fl (Sh t * Th t) - Sh t * Th t) + (Sh t * Th t - S t * T t) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have : u * ((1 + θU) * (1 + θV) * g t) + ((1 + θU) * (1 + θV) - 1) * g t = Θ1 * g t := by
      simp only [Θ1]; ring
    nlinarith [mul_le_mul_of_nonneg_left hsh hu]
  have hMabs : ∀ t, |Racc.fl (Sh t * Th t)| ≤ (1 + Θ1) * g t := fun t => by
    have hST : |S t * T t| ≤ g t := by
      rw [abs_mul]; exact mul_le_mul (hS0 t) (hT0 t) (abs_nonneg _) (mul_nonneg (hnU t) hα)
    have := abs_sub_abs_le_abs_sub (Racc.fl (Sh t * Th t)) (S t * T t)
    linarith [hM t]
  have hΘ1 : 0 ≤ Θ1 := by
    have : 1 ≤ (1 + θU) * (1 + θV) * (1 + u) := by
      have h1 : 1 ≤ (1 + θU) * (1 + θV) := by nlinarith
      nlinarith
    linarith
  -- the output sum
  have hout := fsum_err Racc univ (fun t => A.W t a b) (fun t => Racc.fl (Sh t * Th t))
  rw [Finset.card_univ] at hout
  have hex := hA.eval_eq X Y a b
  have hG : ∑ t, |A.W t a b| * g t = growth A a b * α * β := by
    simp only [growth, g, Finset.sum_mul]
    exact Finset.sum_congr rfl fun t _ => by ring
  have hWM : ∑ t, |A.W t a b * Racc.fl (Sh t * Th t)| ≤ (1 + Θ1) * ∑ t, |A.W t a b| * g t := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun t _ => by
      rw [abs_mul]
      have := mul_le_mul_of_nonneg_left (hMabs t) (abs_nonneg (A.W t a b))
      linarith
  have hdiff : |∑ t, A.W t a b * Racc.fl (Sh t * Th t) - ∑ t, A.W t a b * (S t * T t)| ≤
      Θ1 * ∑ t, |A.W t a b| * g t := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ => ?_)
    rw [← mul_sub, abs_mul]
    have := mul_le_mul_of_nonneg_left (hM t) (abs_nonneg (A.W t a b))
    linarith
  have hGnn : 0 ≤ ∑ t, |A.W t a b| * g t :=
    Finset.sum_nonneg fun t _ => mul_nonneg (abs_nonneg _) (hg t)
  -- assemble
  change |fsum Racc univ (fun t => A.W t a b) (fun t => Racc.fl (Sh t * Th t)) -
    ∑ j, X a j * Y j b| ≤ _
  rw [← hex, ← hG]
  have htri := abs_sub_le (fsum Racc univ (fun t => A.W t a b) (fun t => Racc.fl (Sh t * Th t)))
    (∑ t, A.W t a b * Racc.fl (Sh t * Th t)) (∑ t, A.W t a b * (S t * T t))
  have hfinal : θW * ((1 + Θ1) * ∑ t, |A.W t a b| * g t) + Θ1 * ∑ t, |A.W t a b| * g t =
      ((1 + θW) * ((1 + θU) * (1 + θV) * (1 + u)) - 1) * ∑ t, |A.W t a b| * g t := by
    simp only [Θ1]; ring
  nlinarith [mul_le_mul_of_nonneg_left hWM hθW]

end TDLean.Float
