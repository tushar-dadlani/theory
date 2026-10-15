/-
  TDLean.Spectral.CTwistEuler341

  ORACLE: spectral-theory/CTwistEuler341.v

  WHAT THE ROCQ FILE PROVES. The 3-4-1 inequality for Dirichlet L-functions mod a prime `p`
  (`tfo_L`): for `χ_A = dchar p g A` (`g` a primitive root), `a > 1`, real `b`, and any limits
  `L0, L1, L2` of the Dirichlet series of `χ_0`, `χ_A`, `χ_{2A}` at `a`, `a+ib`, `a+2ib`,
  `1 ≤ |L0|³ |L1|⁴ |L2|`. Route as in Rocq: the real finite product `tEF f N = ∏_{q ≤ N+1} tQ(f q)`
  is the modulus of the finite Euler product `CTwistedEuler.LF` (`tEF_eq`), the per-prime
  `CTwist341.tper_prime` multiplies to `tfinite_ineq`, and `dirichlet_L_euler_product` passes it
  to the limit. `tQ_factor_pos`: each factor is a finite positive real. All 4 Rocq results and
  the definition `tEF` are ported.

  TRANSCRIPTION. `fold_right Rmult 1 (map f ps)` is `(ps.map f).prod`; `Cmod` is `‖·‖`;
  `prime (Z.of_nat p)` is `p.Prime`; `mkC a b` is `⟨a, b⟩`; `Un_cv` is `Tendsto`.

  MATHLIB IDENTIFICATIONS (beyond Rocq).
  * `tfo_LC`: the inequality for `CLSeries.LC` (`= Σ' χ(n)/n^s`) with no limit hypotheses.
  * **`tfo_dirichletCharacter`**: for **every** `χ : DirichletCharacter ℂ p` (`p` prime),
    `1 ≤ ‖L(a, 1)‖³ ‖L(a+ib, χ)‖⁴ ‖L(a+2ib, χ²)‖` with `L(s, ψ) = Σ' ψ(n)/n^s`, `1` the trivial
    character mod `p`; via `CTwistedEuler.euler_product_dirichletCharacter` and
    `CTwist341.three_four_one_dirichletCharacter`.

  FINDINGS. All true as stated, none vacuous. `tEF_eq` does not use `1 < Re s`
  (`‖z⁻¹‖ = ‖z‖⁻¹` also at `0`); kept as in Rocq. As the Rocq header says, this is the 3-4-1
  inequality on `Re s > 1` only: **`L(1+it, χ) ≠ 0` is not proved here** (nor is anything at
  `Re s = 1`). Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CTwist341
import TDLean.Spectral.CTwistedEuler
import TDLean.Spectral.ThreeFourOne

namespace TDLean.Spectral.CTwistEuler341

open Complex Filter Topology Finset
open TDLean.Spectral.EulerProductZeta (primes_upto)
open TDLean.Spectral.CSeries (Cseries_cv)
open TDLean.Spectral.CTwistedCoeff (Fchi)
open TDLean.Spectral.CLSeries (Lterm LC)
open TDLean.Spectral.CTwistedEuler (LF efchi)
open TDLean.Spectral.CTwist341 (tQ tz0 tz1 tz2)

/-- ORACLE (definition): spectral-theory/CTwistEuler341.v : tEF.
The finite twisted Euler product as a real number, `∏_{q ≤ N+1 prime} tQ (f q)`. -/
noncomputable def tEF (f : ℤ → ℂ) (N : ℕ) : ℝ :=
  ((primes_upto (N + 1)).map fun q => tQ (f q)).prod

/-- ORACLE: spectral-theory/CTwistEuler341.v : tEF_eq.
`tEF (Fchi …) N = ‖LF … N‖` (`1 < Re s` is not used). -/
theorem tEF_eq (p g A : ℕ) (s : ℂ) (N : ℕ) (_Hs : 1 < s.re) :
    tEF (Fchi p g A s) N = ‖LF p g A s N‖ := by
  rw [LF, CEulerProductZeta.Cmod_Cwprod, List.map_map, tEF]
  congr 1
  refine List.map_congr_left fun q _ => ?_
  simp [tQ, efchi, norm_inv]

/-- ORACLE: spectral-theory/CTwistEuler341.v : tfinite_ineq. The finite product inequality. -/
theorem tfinite_ineq (p g A : ℕ) (a b : ℝ) (N : ℕ) (Ha : 1 < a) :
    1 ≤ tEF (Fchi p g 0 ⟨a, 0⟩) N ^ 3 * tEF (Fchi p g A ⟨a, b⟩) N ^ 4
      * tEF (Fchi p g (2 * A) ⟨a, 2 * b⟩) N := by
  have Hprod : 1 ≤ ((primes_upto (N + 1)).map fun q =>
      tQ (tz0 p g a q) ^ 3 * tQ (tz1 p g A a b q) ^ 4 * tQ (tz2 p g A a b q)).prod := by
    refine (ThreeFourOne.Rprod_ones (primes_upto (N + 1))).symm.le.trans
      (CEulerProductZeta.Rprod_map_le _ _ _ fun q hq => ⟨zero_le_one, ?_⟩)
    exact CTwist341.tper_prime p g A a b Ha q (CEulerProductFull.two_le_of_mem _ q hq)
  rw [ThreeFourOne.Rprod_mult (fun q => tQ (tz0 p g a q) ^ 3 * tQ (tz1 p g A a b q) ^ 4)
      (fun q => tQ (tz2 p g A a b q)),
    ThreeFourOne.Rprod_mult (fun q => tQ (tz0 p g a q) ^ 3) (fun q => tQ (tz1 p g A a b q) ^ 4),
    ThreeFourOne.Rprod_pow (fun q => tQ (tz0 p g a q)) 3,
    ThreeFourOne.Rprod_pow (fun q => tQ (tz1 p g A a b q)) 4] at Hprod
  exact Hprod

/-- ORACLE: spectral-theory/CTwistEuler341.v : tfo_L.
**The 3-4-1 inequality for L-functions** mod a prime `p`, `a > 1`:
`1 ≤ |L(a, χ₀)|³ |L(a+ib, χ_A)|⁴ |L(a+2ib, χ_{2A})|` for any limits `L0, L1, L2`. -/
theorem tfo_L (p g A : ℕ) (a b : ℝ) (Hp : p.Prime) (Hg : 1 ≤ g ∧ g ≤ p - 1)
    (Hord : ZmodOrder.ord p g = p - 1) (Ha : 1 < a) (L0 L1 L2 : ℂ)
    (H0 : Cseries_cv (Lterm p g 0 ⟨a, 0⟩) L0) (H1 : Cseries_cv (Lterm p g A ⟨a, b⟩) L1)
    (H2 : Cseries_cv (Lterm p g (2 * A) ⟨a, 2 * b⟩) L2) :
    1 ≤ ‖L0‖ ^ 3 * ‖L1‖ ^ 4 * ‖L2‖ := by
  have Hs0 : 1 < (⟨a, 0⟩ : ℂ).re := Ha
  have Hs1 : 1 < (⟨a, b⟩ : ℂ).re := Ha
  have Hs2 : 1 < (⟨a, 2 * b⟩ : ℂ).re := Ha
  have h := (((CTwistedEuler.dirichlet_L_euler_product 0 Hp Hg Hord Hs0 L0 H0).norm.pow 3).mul
    ((CTwistedEuler.dirichlet_L_euler_product A Hp Hg Hord Hs1 L1 H1).norm.pow 4)).mul
    (CTwistedEuler.dirichlet_L_euler_product (2 * A) Hp Hg Hord Hs2 L2 H2).norm
  refine ge_of_tendsto h (Eventually.of_forall fun N => ?_)
  have := tfinite_ineq p g A a b N Ha
  rwa [tEF_eq _ _ _ _ _ Hs0, tEF_eq _ _ _ _ _ Hs1, tEF_eq _ _ _ _ _ Hs2] at this

/-- ORACLE: spectral-theory/CTwistEuler341.v : tQ_factor_pos.
Every factor `|1 − χ(q) q^{−s}|⁻¹` is a finite positive real (`Re s > 1`, `q ≥ 2`). -/
theorem tQ_factor_pos (p g A : ℕ) (s : ℂ) (q : ℤ) (Hs : 1 < s.re) (Hq : 2 ≤ (q : ℝ)) :
    0 < tQ (Fchi p g A s q) :=
  inv_pos.2 (norm_pos_iff.2 (CTwistedEuler.tden_ne0 p g A Hs q Hq))

/-! ## Beyond Rocq -/

/-- **3-4-1 for `CLSeries.LC`** (`L(s, χ) = Σ' χ(n)/n^s`), no limit hypotheses. -/
theorem tfo_LC (p g A : ℕ) (a b : ℝ) (Hp : p.Prime) (Hg : 1 ≤ g ∧ g ≤ p - 1)
    (Hord : ZmodOrder.ord p g = p - 1) (Ha : 1 < a) :
    1 ≤ ‖LC p g 0 ⟨a, 0⟩‖ ^ 3 * ‖LC p g A ⟨a, b⟩‖ ^ 4 * ‖LC p g (2 * A) ⟨a, 2 * b⟩‖ :=
  tfo_L p g A a b Hp Hg Hord Ha _ _ _ (CLSeries.L_is_series_coq _ _ _ _ Ha)
    (CLSeries.L_is_series_coq _ _ _ _ Ha) (CLSeries.L_is_series_coq _ _ _ _ Ha)

/-- The trivial character's value is the modulus of any character's value. -/
theorem one_apply_eq_norm {N : ℕ} (χ : DirichletCharacter ℂ N) (n : ℕ) :
    (1 : DirichletCharacter ℂ N) n = ((‖χ n‖ : ℝ) : ℂ) := by
  by_cases hu : IsUnit (n : ZMod N)
  · rw [MulChar.one_apply hu, ← hu.unit_spec, χ.unit_norm_eq_one]; simp
  · rw [MulChar.map_nonunit _ hu, χ.map_nonunit hu]; simp

/-- The norm of a finite Euler product is the product of the `tQ`'s. -/
theorem norm_prod_inv (S : Finset ℕ) (w : ℕ → ℂ) :
    ‖∏ q ∈ S, (1 - w q)⁻¹‖ = ∏ q ∈ S, tQ (w q) := by
  rw [norm_prod]; simp [tQ, norm_inv]

/-- **The 3-4-1 inequality for every mathlib Dirichlet character mod a prime**: for `a > 1`,
`1 ≤ ‖L(a, 1)‖³ ‖L(a+ib, χ)‖⁴ ‖L(a+2ib, χ²)‖`, with `L(s, ψ) = Σ' ψ(n)/n^s`. -/
theorem tfo_dirichletCharacter (p : ℕ) (hp : p.Prime) (χ : DirichletCharacter ℂ p)
    (a b : ℝ) (Ha : 1 < a) :
    1 ≤ ‖∑' n : ℕ, (1 : DirichletCharacter ℂ p) n / (n : ℂ) ^ (⟨a, 0⟩ : ℂ)‖ ^ 3
      * ‖∑' n : ℕ, χ n / (n : ℂ) ^ (⟨a, b⟩ : ℂ)‖ ^ 4
      * ‖∑' n : ℕ, (χ ^ 2) n / (n : ℂ) ^ (⟨a, 2 * b⟩ : ℂ)‖ := by
  have E := fun (ψ : DirichletCharacter ℂ p) (s : ℂ) (hs : 1 < s.re) =>
    CTwistedEuler.euler_product_dirichletCharacter p hp ψ hs
  have h := (((E 1 ⟨a, 0⟩ Ha).norm.pow 3).mul ((E χ ⟨a, b⟩ Ha).norm.pow 4)).mul
    (E (χ ^ 2) ⟨a, 2 * b⟩ Ha).norm
  refine ge_of_tendsto h (Eventually.of_forall fun N => ?_)
  simp only [norm_prod_inv, ← prod_pow, ← prod_mul_distrib]
  rw [← prod_const_one]
  refine prod_le_prod (fun _ _ => zero_le_one) fun q hq => ?_
  have hq2 : 2 ≤ q := (Finset.mem_filter.1 hq).2.two_le
  have key := CTwist341.three_four_one_dirichletCharacter χ q hq2 a b (by linarith)
  have h0 : (1 : DirichletCharacter ℂ p) q * (q : ℂ) ^ (-(⟨a, 0⟩ : ℂ))
      = ((‖χ q‖ * (q : ℝ) ^ (-a) : ℝ) : ℂ) := by
    rw [one_apply_eq_norm χ, ofReal_mul, ofReal_cpow (Nat.cast_nonneg q)]
    congr 2
    apply Complex.ext <;> simp
  rw [h0, MulChar.pow_apply' χ two_ne_zero]
  exact key

end TDLean.Spectral.CTwistEuler341
