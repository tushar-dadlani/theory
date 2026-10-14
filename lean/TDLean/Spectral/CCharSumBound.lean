/-
  TDLean.Spectral.CCharSumBound

  ORACLE: spectral-theory/CCharSumBound.v

  WHAT IS PROVED. All ten Rocq results and the definition `PS`. For a prime `p`, a primitive
  root `g` (`ord p g = p − 1`) and `0 < A < p − 1`, the partial sums of the nonprincipal
  character `χ = dchar p g A`, `PS N = Σ_{n=1}^{N} χ(n)`, satisfy `‖PS N‖ ≤ p` for every `N`
  (`PS_bound`). Route as in Rocq: the triangle inequality for list sums (`Cmod_Sf_le`),
  `χ(p) = 0` (`dchar_at_p`), a full period sums to zero at offset 1 (`period_zero_1`, from
  `GaussSum.char_sum_zero`) and at every offset (`period_zero`, by `dchar_periodic`), so `PS`
  is `p`-periodic (`PS_period`) and bounded by its first period (`PS_small`).

  TRANSCRIPTION. `Sf` is `GaussSum.Sf` (`(l.map f).sum`), `seq a n` is `List.range' a n`,
  `fold_right Rplus 0 (map h l)` is `(l.map h).sum`, `Cmod` is `‖·‖`, `INR p` is `(p : ℝ)`.
  Section variables become explicit arguments, each lemma taking only what it uses.

  MATHLIB IDENTIFICATIONS (beyond Rocq).
  * `PS_eq_sum_dcharMC`: `PS N = Σ_{n ∈ Icc 1 N} dcharMC p g A n`, a sum of mathlib's
    `DirichletCharacter ℂ p` (the bridge `DirichletModP.dchar_eq_dcharMC`).
  * `norm_sum_Icc_le`: for EVERY nontrivial `χ : DirichletCharacter ℂ p`,
    `‖Σ_{n=1}^{N} χ(n)‖ ≤ p` (every such `χ` is some `dchar p g A`, `0 < A < p − 1`:
    `DirichletModP.exists_dchar_eq` and `dcharMC_zero_eq_one`).

  FINDINGS. All true as stated, none vacuous. `Hp2`, `dchar_at_p` and `PS_small` use no
  hypothesis beyond `p.Prime` (resp. none); `PS_period` and `PS_bound` genuinely need the
  character to be nonprincipal (for `A = 0`, `PS (p − 1) = p − 1` and `PS` grows linearly).
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.GaussSum
import TDLean.Spectral.CharModulus

namespace TDLean.Spectral.CCharSumBound

open Complex
open TDLean.Spectral.GaussSum (Sf Sf_cons Sf_empty char_sum_zero)
open TDLean.Spectral.DirichletModP (dchar dchar_zero dchar_periodic dcharMC dchar_eq_dcharMC
  exists_dcharMC_eq)
open TDLean.Spectral.ZmodOrder (ord)

/-- ORACLE: spectral-theory/CCharSumBound.v : Cmod_Sf_le. Triangle inequality for `Sf`. -/
theorem Cmod_Sf_le (f : ℕ → ℂ) (l : List ℕ) : ‖Sf f l‖ ≤ (l.map fun x => ‖f x‖).sum := by
  induction l with
  | nil => simp [Sf]
  | cons x l ih =>
    rw [Sf_cons, List.map_cons, List.sum_cons]
    exact (norm_add_le _ _).trans (by gcongr)

/-- ORACLE: spectral-theory/CCharSumBound.v : Sf_app. -/
theorem Sf_app (f : ℕ → ℂ) (l1 l2 : List ℕ) : Sf f (l1 ++ l2) = Sf f l1 + Sf f l2 := by
  simp [Sf]

section CharSum

variable {p g A : ℕ}

/-- ORACLE: spectral-theory/CCharSumBound.v : Hp2. -/
theorem Hp2 (Hp : p.Prime) : 2 ≤ p := Hp.two_le

/-- ORACLE: spectral-theory/CCharSumBound.v : dchar_at_p. `χ(p) = 0` (no hypothesis). -/
theorem dchar_at_p : dchar p g A p = 0 := dchar_zero p g A p dvd_rfl

/-- ORACLE: spectral-theory/CCharSumBound.v : period_zero_1. `Σ_{n=1}^{p} χ(n) = 0`. -/
theorem period_zero_1 (Hp : p.Prime) (Hg : 1 ≤ g ∧ g ≤ p - 1) (Hord : ord p g = p - 1)
    (HA : 0 < A ∧ A < p - 1) : Sf (dchar p g A) (List.range' 1 p) = 0 := by
  have h2 := Hp.two_le
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  have hc := char_sum_zero (q + 1) g A Hp Hg Hord HA
  rw [show q + 1 - 1 = q by omega] at hc
  rw [List.range'_concat, Sf_app, hc]
  simp [Sf, show 1 + q = q + 1 by omega, dchar_at_p]

/-- ORACLE: spectral-theory/CCharSumBound.v : period_zero.
A full period sums to zero at every offset: `Σ_{n=k+1}^{k+p} χ(n) = 0`. -/
theorem period_zero (Hp : p.Prime) (Hg : 1 ≤ g ∧ g ≤ p - 1) (Hord : ord p g = p - 1)
    (HA : 0 < A ∧ A < p - 1) (k : ℕ) : Sf (dchar p g A) (List.range' (k + 1) p) = 0 := by
  have h2 := Hp.two_le
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  induction k with
  | zero => exact period_zero_1 Hp Hg Hord HA
  | succ k ih =>
    rw [List.range'_succ, Sf_cons] at ih
    rw [List.range'_concat, Sf_app]
    simp only [Sf, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at ih ⊢
    rw [show k + 1 + 1 + 1 * q = (k + 1) + (q + 1) by ring, dchar_periodic]
    linear_combination ih

/-- ORACLE: spectral-theory/CCharSumBound.v : PS. `PS N = Σ_{n=1}^{N} χ(n)`. -/
noncomputable def PS (p g A N : ℕ) : ℂ := Sf (dchar p g A) (List.range' 1 N)

/-- ORACLE: spectral-theory/CCharSumBound.v : PS_period. -/
theorem PS_period (Hp : p.Prime) (Hg : 1 ≤ g ∧ g ≤ p - 1) (Hord : ord p g = p - 1)
    (HA : 0 < A ∧ A < p - 1) (N : ℕ) : PS p g A (N + p) = PS p g A N := by
  rw [PS, PS, ← List.range'_append, Sf_app, show 1 + 1 * N = N + 1 by ring,
    period_zero Hp Hg Hord HA N, add_zero]

/-- ORACLE: spectral-theory/CCharSumBound.v : PS_small. On the first period, `‖PS N‖ ≤ p`
(no hypothesis on `p`, `g`, `A`). -/
theorem PS_small (N : ℕ) (HN : N ≤ p) : ‖PS p g A N‖ ≤ p := by
  refine (Cmod_Sf_le _ _).trans ?_
  have h : ((List.range' 1 N).map fun x => ‖dchar p g A x‖).sum
      ≤ ((List.range' 1 N).map fun _ => (1 : ℝ)).sum :=
    List.sum_le_sum fun x _ => CharModulus.Cmod_dchar_le p g A x
  refine h.trans ?_
  simp only [List.map_const', List.sum_replicate, List.length_range', nsmul_eq_mul, mul_one]
  exact_mod_cast HN

/-- ORACLE: spectral-theory/CCharSumBound.v : PS_bound.
**`‖Σ_{n=1}^{N} χ(n)‖ ≤ p` for every `N`**, `χ` nonprincipal mod the prime `p`. -/
theorem PS_bound (Hp : p.Prime) (Hg : 1 ≤ g ∧ g ≤ p - 1) (Hord : ord p g = p - 1)
    (HA : 0 < A ∧ A < p - 1) (N : ℕ) : ‖PS p g A N‖ ≤ p := by
  have h2 := Hp.two_le
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    rcases le_or_gt N p with h | h
    · exact PS_small N h
    · rw [show N = (N - p) + p by omega, PS_period Hp Hg Hord HA]
      exact ih _ (by omega)

end CharSum

/-! ## mathlib: the bound for every nontrivial Dirichlet character mod `p` -/

section Mathlib

/-- `PS N` is the partial sum `Σ_{n ∈ Icc 1 N}` of mathlib's Dirichlet character `dcharMC`. -/
theorem PS_eq_sum_dcharMC (p g A : ℕ) (hp : p.Prime) (hg : 1 ≤ g ∧ g ≤ p - 1)
    (hord : ord p g = p - 1) (N : ℕ) :
    PS p g A N = ∑ n ∈ Finset.Icc 1 N, dcharMC p g hp hg hord A (n : ZMod p) := by
  rw [PS, Sf, ← List.sum_toFinset _ List.nodup_range']
  have : (List.range' 1 N).toFinset = Finset.Icc 1 N := by
    ext k; simp [List.mem_range'_1]; omega
  rw [this]
  exact Finset.sum_congr rfl fun n _ => dchar_eq_dcharMC p g hp hg hord A n

/-- The exponent `0` gives the trivial character. -/
theorem dcharMC_zero_eq_one (p g : ℕ) (hp : p.Prime) (hg : 1 ≤ g ∧ g ≤ p - 1)
    (hord : ord p g = p - 1) : dcharMC p g hp hg hord 0 = 1 := by
  haveI := Fact.mk hp
  refine MulChar.ext fun u => ?_
  rw [MulChar.one_apply_coe, ← ZMod.natCast_zmod_val (u : ZMod p),
    ← dchar_eq_dcharMC p g hp hg hord, dchar, if_neg, zero_mul, pow_zero]
  rw [Nat.mod_eq_of_lt (ZMod.val_lt _)]
  intro h
  exact u.ne_zero ((ZMod.val_eq_zero _).1 h)

/-- **For every nontrivial `χ : DirichletCharacter ℂ p`, `‖Σ_{n=1}^{N} χ(n)‖ ≤ p`.** -/
theorem norm_sum_Icc_le (p : ℕ) (hp : p.Prime) (χ : DirichletCharacter ℂ p) (hχ : χ ≠ 1)
    (N : ℕ) : ‖∑ n ∈ Finset.Icc 1 N, χ (n : ZMod p)‖ ≤ p := by
  obtain ⟨g, hg, hord⟩ := PrimitiveRoot.units_cyclic p hp
  obtain ⟨A, hA, rfl⟩ := exists_dcharMC_eq p g hp hg hord χ
  have hA0 : 0 < A := by
    rcases Nat.eq_zero_or_pos A with rfl | h
    · exact absurd (dcharMC_zero_eq_one p g hp hg hord) hχ
    · exact h
  rw [← PS_eq_sum_dcharMC p g A hp hg hord]
  exact PS_bound hp hg hord ⟨hA0, hA⟩ N

end Mathlib

end TDLean.Spectral.CCharSumBound
