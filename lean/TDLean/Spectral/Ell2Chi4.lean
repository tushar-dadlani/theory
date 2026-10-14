/-
  TDLean.Spectral.Ell2Chi4

  ORACLE: spectral-theory/Ell2Chi4.v

  WHAT IS PROVED. Rocq defines the real symbol `chi4 n = 1, −1, 0` for `n ≡ 1, 3, even (mod 4)`
  and proves: `chi4 1 = 1` (`chi4_1`), `chi4 3 = −1` (`chi4_nontrivial`), `|chi4 n| ≤ 1`
  (`chi4_unimod`), complete multiplicativity (`chi4_mult`), and instantiates wave 9's
  `Ell2Symmetry.character_symmetry` (`chi4_symmetry`) and `twisted_partition_is_L`
  (`dirichlet_beta_converges`): for `b > 1` the twisted partial traces
  `Σ_{n≤N} χ₄(n) n^{−b}` converge. All 6 Rocq results are ported (and the definition).

  MATHLIB IDENTIFICATIONS.
  * `chi4_eq_χ₄`: `chi4 n = (ZMod.χ₄ (n : ZMod 4) : ℝ)` — mathlib's quadratic character mod 4,
    a `MulChar (ZMod 4) ℤ`. `chi4_mult` is then `map_mul` (`chi4_mult_via_χ₄`).
  * `chi4_tendsto_tsum`: the limit in `dirichlet_beta_converges` is
    `∑' n, χ₄(n) n^{−b}` (wave 9's `twisted_partition_tendsto_tsum`), i.e. the Dirichlet
    beta series `1 − 3^{−b} + 5^{−b} − …`, by definition of the sum, not via any L-function
    library.
  * `symL_chi4_unitary_fails`: on `ℓ²`, `U_{χ₄}` is self-adjoint with `‖U_{χ₄}‖ ≤ 1`
    and kills `e 2`.

  FINDINGS.
  * All true as stated; nothing vacuous. `chi4_symmetry` is wave 9's `character_symmetry` at
    `χ₄` (the hypothesis `chi4 1 = 1` is not needed by it).
  * The header's "a genuine element of the character group … a symmetry" and "unitary" must be
    read as in wave 9: `U_{χ₄}` vanishes on even indices (`symL_chi4_unitary_fails`), so it is
    a self-adjoint contraction, not a unitary operator.
  * "Its twisted partition function is the Dirichlet beta function": Rocq proves only that the
    partial traces converge for `b > 1`; nothing about values, continuation or zeros.
  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.Ell2Symmetry
import Mathlib.NumberTheory.LegendreSymbol.ZModChar

namespace TDLean.Spectral.Ell2Chi4

open Filter Topology TDLean.Spectral.Ell2 TDLean.Spectral.Ell2Operator
  TDLean.Spectral.Ell2Basis TDLean.Spectral.Ell2Zeta TDLean.Spectral.Ell2Fock
  TDLean.Spectral.Ell2SpectralTriple TDLean.Spectral.Ell2Symmetry

/-- ORACLE (definition): spectral-theory/Ell2Chi4.v : chi4. The mod-4 character, real
valued: `1` on `n ≡ 1`, `−1` on `n ≡ 3`, `0` on even `n`. -/
def chi4 (n : ℕ) : ℝ :=
  if n % 4 = 1 then 1 else if n % 4 = 3 then -1 else 0

/-- **`chi4` is mathlib's `ZMod.χ₄`**, cast to `ℝ`. -/
theorem chi4_eq_χ₄ (n : ℕ) : chi4 n = ((ZMod.χ₄ (n : ZMod 4) : ℤ) : ℝ) := by
  rw [ZMod.χ₄_nat_eq_if_mod_four, chi4]
  have h4 := Nat.mod_lt n (by norm_num : 4 > 0)
  have : n % 2 = 0 ↔ n % 4 = 0 ∨ n % 4 = 2 := by omega
  interval_cases h : n % 4 <;> simp_all

/-- ORACLE: spectral-theory/Ell2Chi4.v : chi4_1. -/
theorem chi4_1 : chi4 1 = 1 := by simp [chi4]

/-- ORACLE: spectral-theory/Ell2Chi4.v : chi4_nontrivial. `χ₄` takes the value `−1`. -/
theorem chi4_nontrivial : chi4 3 = -1 := by simp [chi4]

/-- ORACLE: spectral-theory/Ell2Chi4.v : chi4_unimod. -/
theorem chi4_unimod (n : ℕ) : |chi4 n| ≤ 1 := by
  unfold chi4; split_ifs <;> simp

/-- ORACLE: spectral-theory/Ell2Chi4.v : chi4_mult. `χ₄` is completely multiplicative. -/
theorem chi4_mult (m n : ℕ) : chi4 (m * n) = chi4 m * chi4 n := by
  simp only [chi4_eq_χ₄, Nat.cast_mul, map_mul, Int.cast_mul]

/-- `chi4_mult` is `map_mul` for the multiplicative character `ZMod.χ₄`. -/
theorem chi4_mult_via_χ₄ (m n : ℕ) :
    ZMod.χ₄ ((m * n : ℕ) : ZMod 4) = ZMod.χ₄ (m : ZMod 4) * ZMod.χ₄ (n : ZMod 4) := by
  rw [Nat.cast_mul, map_mul]

/-- ORACLE: spectral-theory/Ell2Chi4.v : chi4_symmetry. Wave 9's `character_symmetry` at
`χ₄`: `U_{χ₄}` commutes with `D`, is `χ₄`-equivariant for the creation operators, and the
twisted partial traces converge for `b > 1`. -/
theorem chi4_symmetry (b : ℝ) (hb : 1 < b) :
    (∀ f n, Dop (sym chi4 f) n = sym chi4 (Dop f) n) ∧
    (∀ p m n, 1 ≤ p → sym chi4 (crea p (e m)) n = chi4 p * crea p (sym chi4 (e m)) n) ∧
    ∃ L : ℝ, Tendsto (fun N => diag_trace (fun n => chi4 n * z b n) N) atTop (𝓝 L) :=
  character_symmetry chi4 chi4_mult chi4_unimod b hb

/-- ORACLE: spectral-theory/Ell2Chi4.v : dirichlet_beta_converges. For `b > 1` the partial
sums `Σ_{n≤N} χ₄(n) n^{−b}` converge (the limit: `chi4_tendsto_tsum`). -/
theorem dirichlet_beta_converges (b : ℝ) (hb : 1 < b) :
    ∃ L : ℝ, Tendsto (fun N => diag_trace (fun n => chi4 n * z b n) N) atTop (𝓝 L) :=
  twisted_partition_is_L chi4 chi4_unimod b hb

/-- The limit is the Dirichlet beta series `∑' n, χ₄(n) n^{−b}` (with `ZMod.χ₄`). -/
theorem chi4_tendsto_tsum {b : ℝ} (hb : 1 < b) :
    Tendsto (fun N => diag_trace (fun n => chi4 n * z b n) N) atTop
      (𝓝 (∑' n : ℕ, ((ZMod.χ₄ (n : ZMod 4) : ℤ) : ℝ) * z b n)) := by
  simpa only [chi4_eq_χ₄] using twisted_partition_tendsto_tsum chi4 chi4_unimod hb

/-- On `ℓ²`, `U_{χ₄}` is a self-adjoint contraction, but not unitary: it kills `e 2`. -/
theorem symL_chi4_unitary_fails :
    IsSelfAdjoint (symL chi4 chi4_unimod) ∧ ‖symL chi4 chi4_unimod‖ ≤ 1 ∧
      sym chi4 (e 2) = 0 ∧ e 2 ≠ 0 := by
  refine ⟨(symL_isSelfAdjoint _ _).1, (symL_isSelfAdjoint _ _).2, ?_, ?_⟩
  · funext n; simp only [sym, Dmul, Pi.zero_apply, e]
    split_ifs with h <;> simp [h, chi4]
  · intro h; have := congrFun h 2; simp [e] at this

end TDLean.Spectral.Ell2Chi4
