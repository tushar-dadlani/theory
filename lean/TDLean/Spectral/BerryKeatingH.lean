/-
  TDLean.Spectral.BerryKeatingH

  ORACLE: spectral-theory/BerryKeatingH.v

  WHAT IS PROVED (exactly). In BerryKeatingFree's algebra `Elt = word → ℂ` (all coefficient
  functions on words in two letters `gq, gp`, Cauchy product over splittings, `a† w =
  conj (a (reverse w))`), the element `H = q p + p q` (`q`, `p` the indicators of the one-letter
  words) satisfies:
  * `H_selfadj`: `H† = H` (BerryKeatingFree's `symmetrised_selfadj_free`);
  * `H_qp`, `H_pq`: `H [gq, gp] = H [gp, gq] = 1`; in fact `H` is the indicator of those two
    words (`H_apply`);
  * `omega0 a = a []` (the constant coefficient) satisfies `omega0 (a†) = conj (omega0 a)`
    and `omega0 (a† a) = |a []|²`, so it is real and `≥ 0` (`omega0_positive`); `omega0 H = 0`;
  * `omegaS a = a [gq,gp] + a [gp,gq]` satisfies `omegaS (a†) = conj (omegaS a)` and
    `omegaS H = 2`;
  * `BK_H_real_vacuum`, `BK_H_real_seam`: `Im (omega0 H) = Im (omegaS H) = 0`, instances of
    BerryKeating's `selfadj_real` (a functional with `ω (a†) = conj (ω a)` is real on
    self-adjoint elements).
  All 10 Rocq results ported (and the definitions `H`, `omega0`, `omegaS`).

  MATHLIB IDENTIFICATIONS. `H` is the image of the free-algebra element
  `ι gq * ι gp + ι gp * ι gq ∈ FreeAlgebra ℂ gen` under BerryKeatingFree's injective
  `ofFree` (`H_eq_ofFree`). `omega0` is ℂ-linear and `omega0 (a† a) = Complex.normSq (a [])`
  (`omega0_dag_mul_self`).

  FINDINGS. All statements true as stated, none vacuous; every one is a finite computation
  with words of length ≤ 2 plus `z = conj z → Im z = 0`. The names describe more than is
  there. "Hamiltonian" `H` is the formal element `q p + p q` of a power-series algebra; there
  is no Hilbert space, no operator `x d/dx`, no spectrum, and nothing about ζ or its zeros.
  "Reality of the expectation of `H`" is the statement that two specific coefficient
  functionals take real values (`0` and `2`) on it. Of the two "states", only `omega0` is
  one in the C*-sense (positive, `omega0 1 = 1`); `omegaS` is Hermitian but neither
  normalised (`omegaS 1 = 0`, `omegaS_one`) nor positive: `omegaS (a† a) = −2` for
  `a = δ_[] − δ_[gq,gp]` (`omegaS_not_positive`). The Rocq header claims only that it is
  Hermitian, which is correct.
  Axioms: `[propext, Classical.choice, Quot.sound]` (Rocq: classical reals + funext).
-/
import TDLean.Spectral.BerryKeatingFree

namespace TDLean.Spectral.BerryKeatingH

open BerryKeating BerryKeatingFree BerryKeatingFree.gen ComplexConjugate

/-- ORACLE: spectral-theory/BerryKeatingH.v : H. The element `q p + p q`. -/
def H : Elt := Fadd (Fmul q p) (Fmul p q)

/-- ORACLE: spectral-theory/BerryKeatingH.v : H_selfadj. -/
theorem H_selfadj : SelfAdj Free_DagAlg H := symmetrised_selfadj_free

/-- ORACLE: spectral-theory/BerryKeatingH.v : H_qp. -/
theorem H_qp : H [gq, gp] = 1 := by
  simp [H, Fadd, Fmul, splits, Csum, q, p, List.range_succ]

/-- ORACLE: spectral-theory/BerryKeatingH.v : H_pq. -/
theorem H_pq : H [gp, gq] = 1 := by
  simp [H, Fadd, Fmul, splits, Csum, q, p, List.range_succ]

/-- `Fmul a b` at a word, as a sum over split points. -/
private theorem Fmul_apply (a b : Elt) (w : word) :
    Fmul a b w = ((List.range (w.length + 1)).map fun k => a (w.take k) * b (w.drop k)).sum := by
  simp [Fmul, splits, Csum_eq_sum, List.map_map, Function.comp_def]

/-- `q p` is the indicator of the word `[gq, gp]`. -/
theorem qp_apply (w : word) : Fmul q p w = if w = [gq, gp] then 1 else 0 := by
  rw [Fmul_apply]
  rcases w with _ | ⟨x, _ | ⟨y, _ | ⟨z, w⟩⟩⟩
  · simp [q]
  · cases x <;> simp [q, p, List.range_succ]
  · cases x <;> cases y <;> simp [q, p, List.range_succ]
  · rw [List.sum_eq_zero]
    · simp
    · intro c hc
      obtain ⟨k, -, rfl⟩ := List.mem_map.1 hc
      simp only [q, p, mul_eq_zero, ite_eq_right_iff, one_ne_zero, imp_false]
      by_cases hk : (x :: y :: z :: w).take k = [gq]
      · right
        have hk1 : k = 1 := by
          have := congrArg List.length hk
          rcases k with _ | _ | k <;> simp_all
        subst hk1; simp
      · exact Or.inl hk

/-- `p q` is the indicator of the word `[gp, gq]`. -/
theorem pq_apply (w : word) : Fmul p q w = if w = [gp, gq] then 1 else 0 := by
  rw [Fmul_apply]
  rcases w with _ | ⟨x, _ | ⟨y, _ | ⟨z, w⟩⟩⟩
  · simp [p]
  · cases x <;> simp [q, p, List.range_succ]
  · cases x <;> cases y <;> simp [q, p, List.range_succ]
  · rw [List.sum_eq_zero]
    · simp
    · intro c hc
      obtain ⟨k, -, rfl⟩ := List.mem_map.1 hc
      simp only [q, p, mul_eq_zero, ite_eq_right_iff, one_ne_zero, imp_false]
      by_cases hk : (x :: y :: z :: w).take k = [gp]
      · right
        have hk1 : k = 1 := by
          have := congrArg List.length hk
          rcases k with _ | _ | k <;> simp_all
        subst hk1; simp
      · exact Or.inl hk

/-- `H` is the indicator of the two words `[gq, gp]`, `[gp, gq]`. -/
theorem H_apply (w : word) :
    H w = if w = [gq, gp] ∨ w = [gp, gq] then 1 else 0 := by
  simp only [H, Fadd, qp_apply, pq_apply]
  by_cases h1 : w = [gq, gp]
  · subst h1; simp
  · by_cases h2 : w = [gp, gq]
    · subst h2; simp
    · simp [h1, h2]

/-- `H` is the image of `q p + p q` from the free algebra `ℂ⟨q, p⟩`. -/
theorem H_eq_ofFree :
    H = ofFree (FreeAlgebra.ι ℂ gq * FreeAlgebra.ι ℂ gp
      + FreeAlgebra.ι ℂ gp * FreeAlgebra.ι ℂ gq) := by
  have hadd : ∀ x y : FreeAlgebra ℂ gen, ofFree (x + y) = Fadd (ofFree x) (ofFree y) := by
    intro x y
    simp only [ofFree, map_add, ofMA_add]
  rw [hadd, ofFree_mul, ofFree_mul, ofFree_ι_gq, ofFree_ι_gp]; rfl

/-! ## the vacuum functional -/

/-- ORACLE: spectral-theory/BerryKeatingH.v : omega0. The constant coefficient. -/
def omega0 (a : Elt) : ℂ := a []

/-- ORACLE: spectral-theory/BerryKeatingH.v : omega0_dag. -/
theorem omega0_dag (a : Elt) : omega0 (Free_DagAlg.Odag a) = conj (omega0 a) := rfl

/-- `omega0 (a† a) = |a []|²`. -/
theorem omega0_dag_mul_self (a : Elt) :
    omega0 (Free_DagAlg.Ocomp (Free_DagAlg.Odag a) a) = (Complex.normSq (a []) : ℂ) := by
  change Fmul (Fdag a) a [] = _
  simp [Fmul, splits, Csum, Fdag, Complex.normSq_eq_conj_mul_self]

/-- ORACLE: spectral-theory/BerryKeatingH.v : omega0_positive. -/
theorem omega0_positive (a : Elt) :
    0 ≤ (omega0 (Free_DagAlg.Ocomp (Free_DagAlg.Odag a) a)).re
    ∧ (omega0 (Free_DagAlg.Ocomp (Free_DagAlg.Odag a) a)).im = 0 := by
  rw [omega0_dag_mul_self]
  exact ⟨by simpa using Complex.normSq_nonneg (a []), Complex.ofReal_im _⟩

/-- ORACLE: spectral-theory/BerryKeatingH.v : omega0_H. -/
theorem omega0_H : omega0 H = 0 := by simp [omega0, H_apply]

/-! ## the seam functional -/

/-- ORACLE: spectral-theory/BerryKeatingH.v : omegaS. -/
def omegaS (a : Elt) : ℂ := a [gq, gp] + a [gp, gq]

/-- ORACLE: spectral-theory/BerryKeatingH.v : omegaS_dag. -/
theorem omegaS_dag (a : Elt) : omegaS (Free_DagAlg.Odag a) = conj (omegaS a) := by
  change conj (a [gp, gq]) + conj (a [gq, gp]) = conj (a [gq, gp] + a [gp, gq])
  rw [map_add, add_comm]

/-- ORACLE: spectral-theory/BerryKeatingH.v : omegaS_H. -/
theorem omegaS_H : omegaS H = 2 := by
  rw [omegaS, H_qp, H_pq]; norm_num

/-- The unit of `Elt` (indicator of the empty word). -/
def one : Elt := fun w => if w = [] then 1 else 0

/-- `omegaS` is not normalised. -/
theorem omegaS_one : omegaS one = 0 := by simp [omegaS, one]

/-- `omegaS` is not positive: `omegaS (a† a) = −2` for `a = δ_[] − δ_[gq,gp]`. -/
theorem omegaS_not_positive :
    ∃ a : Elt, omegaS (Free_DagAlg.Ocomp (Free_DagAlg.Odag a) a) = -2 := by
  let a : Elt := fun w => if w = [] then 1 else if w = [gq, gp] then -1 else 0
  refine ⟨a, ?_⟩
  change Fmul (Fdag a) a [gq, gp] + Fmul (Fdag a) a [gp, gq] = -2
  simp [a, Fmul, splits, Csum, Fdag, List.range_succ]
  norm_num

/-! ## Berry–Keating reality for `H` -/

/-- ORACLE: spectral-theory/BerryKeatingH.v : BK_H_real_vacuum. -/
theorem BK_H_real_vacuum : (omega0 H).im = 0 :=
  selfadj_real Free_DagAlg omega0 omega0_dag H H_selfadj

/-- ORACLE: spectral-theory/BerryKeatingH.v : BK_H_real_seam. -/
theorem BK_H_real_seam : (omegaS H).im = 0 :=
  selfadj_real Free_DagAlg omegaS omegaS_dag H H_selfadj

end TDLean.Spectral.BerryKeatingH
