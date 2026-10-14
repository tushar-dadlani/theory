/-
  TDLean.Omega.Bini -- ω ≤ 3·log₁₂ 10 ≈ 2.7799 < log₂ 7: the first improvement on Strassen.

  NOT a cross-verification file and NOT imported by TDLean.lean.

  Bini, Capovani, Lotti and Romani (1979) computed ⟨3, 2, 2⟩ approximately with 10
  products, against 11 for any exact algorithm. With `Omega.Border` (Bini's theorem) and
  symmetrisation this gives ω ≤ 3·log₁₂ 10. This file:

  * `LinApprox`: an approximate algorithm whose coefficients have degree ≤ 1 in ε, as
    integer arrays (the ε⁰ and ε¹ parts) -- the form Bini's algorithm takes once its
    output coefficients are multiplied by ε;
  * `linB` + `linB_sound`: a kernel-decidable check that implies `ApproxValid … 1` over
    `K[X]` for every field K (`ε⁰` coefficient 0, `ε¹` coefficient δ);
  * `omega_le_rect_approx`: the approximate version of symmetrisation (L3);
  * `bini322`: the algorithm, transcribed from Ballard, Demmel, Holtz, Lipshitz, Schwartz,
    "Graph expansion analysis for communication costs of fast rectangular matrix
    multiplication" (arXiv:1209.2184), Appendix A.1, with W multiplied by ε. Its
    validity is checked by `decide +kernel`; nothing about it is trusted;
  * **`omega_le_bini`**: ω ≤ 3·log₁₂ 10, and **`omega_lt_strassen`**: ω < log₂ 7.
-/
import TDLean.Omega.Border

namespace TDLean.Omega

open Finset Function Polynomial

/-- Integer coefficient arrays for an approximate algorithm with coefficients `c₀ + c₁ ε`. -/
structure LinApprox (n m p r : ℕ) where
  U0 : Fin r → Fin n → Fin m → ℤ
  U1 : Fin r → Fin n → Fin m → ℤ
  V0 : Fin r → Fin m → Fin p → ℤ
  V1 : Fin r → Fin m → Fin p → ℤ
  W0 : Fin r → Fin n → Fin p → ℤ
  W1 : Fin r → Fin n → Fin p → ℤ

namespace LinApprox

variable {n m p r : ℕ}

/-- The algorithm over `K[X]`: each coefficient is `C c₀ + C c₁ · X`. -/
noncomputable def toAlg (K : Type*) [CommRing K] (A : LinApprox n m p r) :
    Alg K[X] (Fin n) (Fin m) (Fin p) (Fin r) :=
  ⟨fun t i j => C (A.U0 t i j : K) + C (A.U1 t i j : K) * X,
   fun t j l => C (A.V0 t j l : K) + C (A.V1 t j l : K) * X,
   fun t a b => C (A.W0 t a b : K) + C (A.W1 t a b : K) * X⟩

/-- The ε⁰ and ε¹ coefficients of the Brent sum, over ℤ. -/
def s0 (A : LinApprox n m p r) (i : Fin n) (j j' : Fin m) (l : Fin p) (a : Fin n) (b : Fin p) : ℤ :=
  ∑ t, A.U0 t i j * A.V0 t j' l * A.W0 t a b

def s1 (A : LinApprox n m p r) (i : Fin n) (j j' : Fin m) (l : Fin p) (a : Fin n) (b : Fin p) : ℤ :=
  ∑ t, (A.U1 t i j * A.V0 t j' l * A.W0 t a b + A.U0 t i j * A.V1 t j' l * A.W0 t a b +
    A.U0 t i j * A.V0 t j' l * A.W1 t a b)

/-- Executable check: plain list folds, so the kernel evaluates it. -/
def linB (A : LinApprox n m p r) : Bool :=
  (List.finRange n).all fun i => (List.finRange m).all fun j =>
  (List.finRange m).all fun j' => (List.finRange p).all fun l =>
  (List.finRange n).all fun a => (List.finRange p).all fun b =>
    let terms := List.finRange r
    decide ((terms.map fun t => A.U0 t i j * A.V0 t j' l * A.W0 t a b).sum = 0) &&
    decide ((terms.map fun t => A.U1 t i j * A.V0 t j' l * A.W0 t a b +
        A.U0 t i j * A.V1 t j' l * A.W0 t a b + A.U0 t i j * A.V0 t j' l * A.W1 t a b).sum =
      if j = j' ∧ i = a ∧ l = b then 1 else 0)

theorem linB_spec {A : LinApprox n m p r} (h : A.linB = true) (i : Fin n) (j j' : Fin m)
    (l : Fin p) (a : Fin n) (b : Fin p) :
    A.s0 i j j' l a b = 0 ∧ A.s1 i j j' l a b = if j = j' ∧ i = a ∧ l = b then 1 else 0 := by
  simp only [linB, List.all_eq_true, List.mem_finRange, forall_const, Bool.and_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨h0, h1⟩ := h i j j' l a b
  exact ⟨by rw [s0, Fin.sum_univ_def]; exact h0, by rw [s1, Fin.sum_univ_def]; exact h1⟩

/-- **Soundness.** If the check passes, `A` is an approximate algorithm with error degree 1
    over `K[X]`, for every commutative ring `K`. -/
theorem linB_sound (K : Type*) [CommRing K] {A : LinApprox n m p r} (h : A.linB = true) :
    (A.toAlg K).ApproxValid 1 := by
  intro i j j' l a b
  obtain ⟨h0, h1⟩ := linB_spec h i j j' l a b
  -- Each term: (u₀ + u₁ε)(v₀ + v₁ε)(w₀ + w₁ε) = u₀v₀w₀ + ε(…) + ε²(…).
  set Q : K[X] := ∑ t : Fin r,
    (C ((A.U1 t i j * A.V1 t j' l * A.W0 t a b + A.U1 t i j * A.V0 t j' l * A.W1 t a b +
        A.U0 t i j * A.V1 t j' l * A.W1 t a b : ℤ) : K) +
      C ((A.U1 t i j * A.V1 t j' l * A.W1 t a b : ℤ) : K) * X)
  refine ⟨Q, ?_⟩
  have expand : (A.toAlg K).bsum i j j' l a b =
      C ((A.s0 i j j' l a b : ℤ) : K) + X * C ((A.s1 i j j' l a b : ℤ) : K) + X ^ 2 * Q := by
    simp only [Alg.bsum, toAlg, s0, s1, Q, Int.cast_sum, map_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [Int.cast_add, Int.cast_mul, map_add, map_mul]
    ring
  rw [expand, h0, h1]
  split_ifs <;> simp

end LinApprox

/-! ## Symmetrisation for approximate algorithms -/

/-- **ω from an approximate rectangular algorithm.** If ⟨n, m, p⟩ (nmp ≥ 2) has an
    approximate algorithm with r products, then `ω ≤ 3 · log_{nmp} r`. -/
theorem omega_le_rect_approx {K : Type*} [Field K] {n m p r h : ℕ} (hk : 2 ≤ n * m * p)
    (hr : 1 ≤ r) {A : Alg K[X] (Fin n) (Fin m) (Fin p) (Fin r)} (hA : A.ApproxValid h) :
    omega K ≤ 3 * Real.logb (n * m * p : ℕ) r := by
  have e1 : Fin (n * m * p) ≃ (Fin n × Fin m) × Fin p :=
    (Fintype.equivFinOfCardEq (by simp [Fintype.card_prod])).symm
  have e2 : Fin (n * m * p) ≃ (Fin m × Fin p) × Fin n :=
    (Fintype.equivFinOfCardEq (by simp [Fintype.card_prod]; ring)).symm
  have e3 : Fin (n * m * p) ≃ (Fin p × Fin n) × Fin m :=
    (Fintype.equivFinOfCardEq (by simp [Fintype.card_prod]; ring)).symm
  have f : (Fin r × Fin r) × Fin r ≃ Fin (r ^ 3) :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_prod]; ring)
  have hB := (((hA.kron hA.cyc).kron hA.cyc.cyc).reindex f).restrict
    e1.injective e2.injective e3.injective
  have := omega_le_logb_approx (K := K) hk (Nat.one_le_pow _ _ hr) hB
  simpa [Real.logb_pow] using this

/-! ## Bini, Capovani, Lotti, Romani (1979): ⟨3, 2, 2⟩ with 10 products -/

/-- `![…]` of 6 rows (entries in row-major order) × 10 products, read as a function of
    (product, row, column). -/
def tbl {a b : ℕ} (rows : Fin (a * b) → Fin 10 → ℤ) : Fin 10 → Fin a → Fin b → ℤ :=
  fun t i j => rows (finProdFinEquiv (i, j)) t

/-- Bini's algorithm with the output coefficients multiplied by ε (so the product appears
    at ε¹). Rows: entries of A (3×2), B (2×2), C (3×2) in row-major order; columns: the
    10 products. Source: arXiv:1209.2184, Appendix A.1, `⟨3,2,2⟩, EncA`. -/
def bini322 : LinApprox 3 2 2 10 where
  U0 := tbl ![![1, 0, 1, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
              ![0, 0, 0, 0, 0, 1, 0, 1, 0, 1], ![1, 1, 0, 1, 0, 0, 0, 0, 0, 0],
              ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 1, 0, 1, 0]]
  U1 := tbl ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 1, 0, 0, 0, 0, 0],
              ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
              ![0, 0, 0, 0, 0, 0, 0, 0, 1, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
  V0 := tbl ![![0, 0, 0, 0, 0, 1, 1, -1, 1, 0], ![0, 0, 0, 0, 0, 0, 0, -1, 0, 1],
              ![0, -1, 0, 1, 0, 0, 0, 0, 0, 0], ![1, -1, 1, 0, 1, 0, 0, 0, 0, 0]]
  V1 := tbl ![![1, 0, 0, -1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
              ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 1, 0, 0, 0, -1]]
  -- W·ε: entries ±ε⁻¹ become ±1 (in W0); entries ±1 become ±ε (in W1).
  W0 := tbl ![![1, 1, -1, 1, 0, 0, 0, 0, 0, 0], ![0, 0, -1, 0, 1, 0, 0, 0, 0, 0],
              ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
              ![0, 0, 0, 0, 0, 0, -1, 0, 1, 0], ![0, 0, 0, 0, 0, 1, -1, 1, 0, 1]]
  W1 := tbl ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
              ![0, 0, 0, 1, 0, 1, 0, 0, -1, 0], ![1, 0, 0, 0, -1, 0, 0, 0, 0, 1],
              ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

theorem bini322_check : bini322.linB = true := by decide +kernel

/-- **Bini et al. (1979): ω ≤ 3·log₁₂ 10 ≈ 2.7799**, over every field. -/
theorem omega_le_bini {K : Type*} [Field K] : omega K ≤ 3 * Real.logb 12 10 := by
  simpa using omega_le_rect_approx (K := K) (n := 3) (m := 2) (p := 2) (by norm_num)
    (by norm_num) (bini322.linB_sound K bini322_check)

/-- `3·log₁₂ 10 < 14/5 < log₂ 7`, from `12¹⁴ > 1000⁵` and `7⁵ > 2¹⁴`. -/
theorem bini_lt_strassen : 3 * Real.logb 12 10 < Real.logb 2 7 := by
  have key : ∀ (b x : ℝ), 0 < b → 0 < x →
      (b ^ (14 : ℕ) : ℝ) = ((b ^ ((14 : ℝ) / 5)) ^ (5 : ℕ)) := by
    intro b x hb _
    rw [← Real.rpow_natCast (b ^ ((14 : ℝ) / 5)), ← Real.rpow_mul hb.le, ← Real.rpow_natCast]
    norm_num
  -- 1000 < 12^(14/5)
  have h12 : (1000 : ℝ) < 12 ^ ((14 : ℝ) / 5) := by
    by_contra hc
    push_neg at hc
    have := pow_le_pow_left₀ (by positivity) hc 5
    rw [← key 12 1 (by norm_num) one_pos] at this
    norm_num at this
  -- 2^(14/5) < 7
  have h2 : (2 : ℝ) ^ ((14 : ℝ) / 5) < 7 := by
    by_contra hc
    push_neg at hc
    have := pow_le_pow_left₀ (by norm_num) hc 5
    rw [← key 2 1 (by norm_num) one_pos] at this
    norm_num at this
  have hA : 3 * Real.logb 12 10 < 14 / 5 := by
    have h3 : 3 * Real.logb 12 10 = Real.logb 12 1000 := by
      rw [show (1000 : ℝ) = 10 ^ (3 : ℕ) by norm_num, Real.logb_pow]; norm_num
    rw [h3, Real.logb_lt_iff_lt_rpow (by norm_num) (by norm_num)]
    exact h12
  have hB : (14 : ℝ) / 5 < Real.logb 2 7 := by
    rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by norm_num)]
    exact h2
  linarith

/-- **ω < log₂ 7**: Strassen's exponent is not optimal, over every field. -/
theorem omega_lt_strassen {K : Type*} [Field K] : omega K < Real.logb 2 7 :=
  omega_le_bini.trans_lt bini_lt_strassen

end TDLean.Omega
