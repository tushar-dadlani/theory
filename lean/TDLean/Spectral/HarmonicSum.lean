/-
  TDLean.Spectral.HarmonicSum

  ORACLE: spectral-theory/HarmonicSum.v

  WHAT IS PROVED. For the harmonic number `Harm N = ∑_{m=1}^{N} 1/m` (a list sum
  `RealMobius.Rls` over `seq 1 N`):
  * `Rls_nil'`: the empty sum is `0`; `Harm_rec`: `H(N+1) = H(N) + 1/(N+1)`;
  * `harm_step`: `1/(n+1) ≤ log(n+1) − log n ≤ 1/n` for `n ≥ 1`;
  * `Harm_lower`: `log(N+1) ≤ H(N)`; `Harm_upper`: `H(N) ≤ log N + 1` (`N ≥ 1`);
  * `Harm_bracket`: `log N ≤ H(N) ≤ log N + 1` (`N ≥ 1`).
  All 6 results ported (and the definition `Harm`).

  MATHLIB IDENTIFICATIONS. `Harm N = harmonic N` (mathlib's `ℚ`-valued harmonic numbers,
  cast to `ℝ`): `Harm_eq_harmonic`. The bounds are mathlib's `log_add_one_le_harmonic` and
  `harmonic_le_one_add_log`. Graph edge: `Harm N − log N → γ`
  (`Harm_sub_log_tendsto`, mathlib's `Real.tendsto_harmonic_sub_log`; the same γ as
  `CZetaRegular2.ellsum_eq_eulerMascheroniConstant`). Rocq's `ln` is `Real.log` on positive
  arguments (`CoqReals.ln_of_pos`); all arguments here are positive.

  FINDINGS. All true and correctly stated. The hypotheses `N ≥ 1` of `Harm_lower` and
  `Harm_upper` are not needed (at `N = 0` both read `0 ≤ 0`, `0 ≤ 1`):
  `Harm_lower_all`, `Harm_upper_all`. Axioms: L1.
-/
import TDLean.Spectral.RealMobius
import TDLean.Spectral.ChebyshevBound
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

namespace TDLean.Spectral.HarmonicSum

open Real Filter Topology TDLean.Spectral.RealMobius

/-- ORACLE (definition): spectral-theory/HarmonicSum.v : Harm. `∑_{m=1}^{N} 1/m`. -/
noncomputable def Harm (N : ℕ) : ℝ := Rls (List.range' 1 N) fun m => ((m : ℕ) : ℝ)⁻¹

/-- ORACLE: spectral-theory/HarmonicSum.v : Rls_nil'. -/
theorem Rls_nil' {A : Type*} (f : A → ℝ) : Rls ([] : List A) f = 0 := rfl

/-- ORACLE: spectral-theory/HarmonicSum.v : Harm_rec. -/
theorem Harm_rec (N : ℕ) : Harm (N + 1) = Harm N + (((N + 1 : ℕ) : ℝ))⁻¹ := by
  simp only [Harm, List.range'_concat, Rls_app, Rls_cons, Rls_nil']
  rw [one_mul, add_comm 1 N, add_zero]

/-- `Harm N` is mathlib's harmonic number. -/
theorem Harm_eq_harmonic (N : ℕ) : Harm N = (harmonic N : ℝ) := by
  induction N with
  | zero => simp [Harm, Rls]
  | succ N ih => rw [Harm_rec, ih, harmonic_succ]; push_cast; ring

/-- ORACLE: spectral-theory/HarmonicSum.v : harm_step.
`1/(n+1) ≤ log(n+1) − log n ≤ 1/n` for `n ≥ 1`. -/
theorem harm_step (n : ℕ) (hn : 1 ≤ n) :
    (((n + 1 : ℕ) : ℝ))⁻¹ ≤ Real.log ((n + 1 : ℕ) : ℝ) - Real.log n ∧
      Real.log ((n + 1 : ℕ) : ℝ) - Real.log n ≤ ((n : ℝ))⁻¹ := by
  have h0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  rw [← Real.log_div h1.ne' h0.ne']
  have hq : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) / n := div_pos h1 h0
  constructor
  · have := Real.one_sub_inv_le_log_of_pos hq
    rw [inv_div] at this
    push_cast at this ⊢
    have e : 1 - (n : ℝ) / (n + 1) = ((n : ℝ) + 1)⁻¹ := by field_simp; ring
    linarith
  · have := Real.log_le_sub_one_of_pos hq
    push_cast at this ⊢
    have e : ((n : ℝ) + 1) / n - 1 = (n : ℝ)⁻¹ := by field_simp; ring
    linarith

/-- `Harm_lower` for every `N`. -/
theorem Harm_lower_all (N : ℕ) : Real.log ((N + 1 : ℕ) : ℝ) ≤ Harm N := by
  rw [Harm_eq_harmonic]; exact log_add_one_le_harmonic N

/-- ORACLE: spectral-theory/HarmonicSum.v : Harm_lower. `log(N+1) ≤ H(N)`. -/
theorem Harm_lower (N : ℕ) (_hN : 1 ≤ N) : Real.log ((N + 1 : ℕ) : ℝ) ≤ Harm N :=
  Harm_lower_all N

/-- `Harm_upper` for every `N`. -/
theorem Harm_upper_all (N : ℕ) : Harm N ≤ Real.log N + 1 := by
  rw [Harm_eq_harmonic, add_comm]; exact harmonic_le_one_add_log N

/-- ORACLE: spectral-theory/HarmonicSum.v : Harm_upper. `H(N) ≤ log N + 1`. -/
theorem Harm_upper (N : ℕ) (_hN : 1 ≤ N) : Harm N ≤ Real.log N + 1 := Harm_upper_all N

/-- ORACLE: spectral-theory/HarmonicSum.v : Harm_bracket. `log N ≤ H(N) ≤ log N + 1`. -/
theorem Harm_bracket (N : ℕ) (hN : 1 ≤ N) :
    Real.log N ≤ Harm N ∧ Harm N ≤ Real.log N + 1 := by
  refine ⟨le_trans ?_ (Harm_lower N hN), Harm_upper N hN⟩
  exact Real.log_le_log (by exact_mod_cast hN) (by push_cast; linarith)

/-- `H(N) − log N → γ` (Euler–Mascheroni). -/
theorem Harm_sub_log_tendsto :
    Tendsto (fun N : ℕ => Harm N - Real.log N) atTop (𝓝 eulerMascheroniConstant) := by
  simp only [Harm_eq_harmonic]; exact tendsto_harmonic_sub_log

end TDLean.Spectral.HarmonicSum
