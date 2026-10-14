/-
  TDLean.Spectral.BerryKeatingRep

  ORACLE: spectral-theory/BerryKeatingRep.v

  WHAT THE ROCQ FILE PROVES (exactly). In BerryKeatingFree's algebra `Elt = word → ℂ`
  (coefficient functions on words in `gq, gp`, Cauchy product `Fmul` over splittings), with
  `Fone = δ_[]` (the unit), `H = q p + p q` (BerryKeatingH), `Hpow n = H^n` (left
  multiplication by `H` applied `n` times to `Fone`) and `moment n = omega0 (Hpow n)`, the
  constant coefficient of `H^n`:
  * `Fone_nil`: `Fone [] = 1`; `Fmul_nil`: `(a b) [] = a [] · b []` (only the split
    `([], [])` of the empty word); `H_nil`: `H [] = 0`;
  * `moment_0`, `moment_Sn`, `vacuum_moments`: `moment n = 1` if `n = 0`, else `0`;
  * `moments_real`: `Im (moment n) = 0`.
  That is all: the constant coefficient is multiplicative and vanishes on `H`, so it vanishes
  on every positive power of `H`.

  MATHLIB IDENTIFICATIONS. Through BerryKeatingFree's injective `ofFree : FreeAlgebra ℂ gen →
  Elt`: `Fone = ofFree 1` (`Fone_eq_ofFree`), `Hpow n = ofFree (Hfree ^ n)` with
  `Hfree = ι gq ι gp + ι gp ι gq` (`Hpow_eq_ofFree`), and the vacuum functional `omega0`
  restricted to the free algebra is mathlib's augmentation character
  `FreeAlgebra.algebraMapInv` (`omega0_ofFree`). So `moment n = (algebraMapInv Hfree)^n =
  0^n` (`moment_eq_pow`): the moment sequence is that of the character `algebraMapInv`
  evaluated at `Hfree ∈ ker algebraMapInv`.

  FINDINGS. All stated theorems are true. The header's reading is more than is proved:
  * "H acts as 0 in this representation" is false: left multiplication by `H` sends the
    vacuum `Fone` to `H ≠ 0` (`H_acts_nonzero`). Only the vacuum expectation values vanish.
  * There is no Hilbert space, inner product, self-adjoint operator or spectral measure in
    the file: `⟨v, x⟩` is the coefficient functional `x ↦ x []`, and "spectral measure δ₀" is
    the observation that the moment sequence is `(1, 0, 0, …)`. `moments_real` holds because
    the moments are `0` or `1`, not by a self-adjointness argument.
  * The remarks on Riemann zeros, Hilbert–Pólya and 2×2 representations are comments; no
    statement of the file concerns them.

  AXIOMS: `[propext, Classical.choice, Quot.sound]` (Rocq: classical reals + funext).
-/
import TDLean.Spectral.BerryKeatingH

namespace TDLean.Spectral.BerryKeatingRep

open BerryKeating BerryKeatingFree BerryKeatingFree.gen BerryKeatingH

/-- Transcription of `Fone`: the vacuum vector `δ_[]` (the algebra unit). -/
def Fone : Elt := fun w => if w = [] then 1 else 0

/-- ORACLE: spectral-theory/BerryKeatingRep.v : Fone_nil. -/
theorem Fone_nil : Fone [] = 1 := by simp [Fone]

/-- ORACLE: spectral-theory/BerryKeatingRep.v : Fmul_nil. -/
theorem Fmul_nil (a b : Elt) : Fmul a b [] = a [] * b [] := by
  simp [Fmul, splits, Csum]

/-- ORACLE: spectral-theory/BerryKeatingRep.v : H_nil. -/
theorem H_nil : H [] = 0 := by simp [H_apply]

/-- Transcription of `Hpow`: `π(H)^n v`. -/
def Hpow : ℕ → Elt
  | 0 => Fone
  | k + 1 => Fmul H (Hpow k)

/-- Transcription of `moment`: `μ_n = omega0 (H^n)`. -/
def moment (n : ℕ) : ℂ := omega0 (Hpow n)

/-- ORACLE: spectral-theory/BerryKeatingRep.v : moment_0. -/
theorem moment_0 : moment 0 = 1 := Fone_nil

/-- ORACLE: spectral-theory/BerryKeatingRep.v : moment_Sn. -/
theorem moment_Sn (k : ℕ) : moment (k + 1) = 0 := by
  simp [moment, omega0, Hpow, Fmul_nil, H_nil]

/-- ORACLE: spectral-theory/BerryKeatingRep.v : vacuum_moments. -/
theorem vacuum_moments (n : ℕ) : moment n = if n = 0 then 1 else 0 := by
  cases n with
  | zero => exact moment_0
  | succ k => simp [moment_Sn]

/-- ORACLE: spectral-theory/BerryKeatingRep.v : moments_real. -/
theorem moments_real (n : ℕ) : (moment n).im = 0 := by
  rw [vacuum_moments]; split_ifs <;> simp

/-! ## The free-algebra picture -/

/-- `H` in the free algebra `ℂ⟨q, p⟩`. -/
noncomputable def Hfree : FreeAlgebra ℂ gen :=
  FreeAlgebra.ι ℂ gq * FreeAlgebra.ι ℂ gp + FreeAlgebra.ι ℂ gp * FreeAlgebra.ι ℂ gq

theorem ofFree_add (x y : FreeAlgebra ℂ gen) :
    ofFree (x + y) = Fadd (ofFree x) (ofFree y) := by
  simp only [ofFree, map_add, ofMA_add]

theorem ofFree_algebraMap (r : ℂ) :
    ofFree (algebraMap ℂ (FreeAlgebra ℂ gen) r) = fun w => if w = [] then r else 0 := by
  classical
  funext w
  simp only [ofFree, AlgEquiv.commutes, ofMA, MonoidAlgebra.coe_algebraMap,
    Function.comp_apply, Algebra.algebraMap_self, RingHom.id_apply]
  change (Finsupp.single (1 : FreeMonoid gen) r) (FreeMonoid.ofList w) = _
  rw [Finsupp.single_apply]
  by_cases hw : w = []
  · subst hw; simp
  · rw [if_neg hw, if_neg]
    intro h
    exact hw (by simpa using (congrArg FreeMonoid.toList h).symm)

/-- Bridge: the vacuum `Fone` is `ofFree 1`. -/
theorem Fone_eq_ofFree : Fone = ofFree 1 := by
  rw [← map_one (algebraMap ℂ (FreeAlgebra ℂ gen)), ofFree_algebraMap]; rfl

/-- Bridge: `Hpow n = ofFree (Hfree ^ n)`. -/
theorem Hpow_eq_ofFree (n : ℕ) : Hpow n = ofFree (Hfree ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact Fone_eq_ofFree
  | succ k ih => rw [Hpow, ih, pow_succ', ofFree_mul, H_eq_ofFree]; rfl

/-- Bridge: on the free algebra, the vacuum functional `omega0` is mathlib's augmentation
character `FreeAlgebra.algebraMapInv`. -/
theorem omega0_ofFree (x : FreeAlgebra ℂ gen) :
    omega0 (ofFree x) = FreeAlgebra.algebraMapInv x := by
  induction x using FreeAlgebra.induction with
  | grade0 r => simp [omega0, ofFree_algebraMap]
  | grade1 g => simp [omega0, ofFree_ι, ofMA_single, FreeAlgebra.algebraMapInv]
  | mul a b ha hb => rw [omega0, ofFree_mul, Fmul_nil, map_mul, ← ha, ← hb]; rfl
  | add a b ha hb => rw [omega0, ofFree_add, map_add, ← ha, ← hb]; rfl

/-- `Hfree` lies in the kernel of the augmentation. -/
theorem algebraMapInv_Hfree : FreeAlgebra.algebraMapInv Hfree = 0 := by
  simp [Hfree, FreeAlgebra.algebraMapInv]

/-- The moments are the powers of the augmentation character at `Hfree`: `μ_n = 0^n`. -/
theorem moment_eq_pow (n : ℕ) : moment n = (FreeAlgebra.algebraMapInv Hfree) ^ n := by
  rw [moment, Hpow_eq_ofFree, omega0_ofFree, map_pow]

/-- "H acts as 0 in this representation" is false: `π(H) v = H ≠ 0`. -/
theorem H_acts_nonzero : Fmul H Fone = H ∧ H ≠ 0 := by
  refine ⟨?_, fun h => by simpa [h] using H_qp⟩
  rw [Fone_eq_ofFree, H_eq_ofFree, ← ofFree_mul, mul_one]

end TDLean.Spectral.BerryKeatingRep
