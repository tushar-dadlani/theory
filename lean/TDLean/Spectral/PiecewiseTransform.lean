/-
  TDLean.Spectral.PiecewiseTransform

  ORACLE: spectral-theory/PiecewiseTransform.v

  WHAT IS PROVED. All 4 Rocq results and the definition `cell_contrib`:
  * `Cintf_ext_ab`: two functions agreeing on the open `(a, b)` have the same integral over
    `[a, b]` (Rocq: stdlib `RiemannInt_P18`, componentwise);
  * `psiRexp_const_cell`: `ψ(e^t) = ψ(N)` for `log N < t < log (N+1)`, `N ≥ 1`;
  * `cell_contrib N K = ψ(N) · ∫_{log N}^{log (N+1)} K`;
  * `cell_reduce`: `∫ₐᵇ ψ(N) K = ψ(N) ∫ₐᵇ K`;
  * `cell_transform_inner`: if `ψ(e^u) = ψ(N)` on `(a, b)`, then
    `∫ₐᵇ ψ(e^t) K(t) dt = ψ(N) ∫ₐᵇ K`.
  Beyond Rocq, the assembly its closing note announces as "next":
  `transform_eq_sum_cell_contrib`: for `M ≥ 1` and continuous `K`,
    `∫₀^{log M} ψ(e^t) K(t) dt = Σ_{1 ≤ N < M} cell_contrib N K`.

  TRANSCRIPTION (DICTIONARY). `Cintf f Hf a b` is `∫ t in a..b, f t` (`CIntegral2.Cintf_eq`),
  `Ccont` is `Continuous`, `Cmul (RtoC r) z` is `(r : ℂ) * z`, `ln` on positive arguments is
  `Real.log`, `psiR` is `ChebyshevPsiR.psiR` (`= TDLean.PNT.psi`, `psiR_eq_PNT_psi`), `psi N`
  is `Chebyshev.psi N` (`= TDLean.PNT.psi N`).

  FINDINGS. All true as stated, not vacuous as statements. But the Lean versions drop every
  continuity witness, and this matters for `cell_transform_inner`: its Rocq hypothesis
  `Hc : Ccont (fun t => psiR (exp t) * K t)` asks for GLOBAL continuity on `ℝ`, which fails
  unless `K` vanishes at every `log n` where `ψ` jumps (every prime power `n`), so in Rocq
  the lemma applies only to such `K`. The Lean statement needs no continuity at all
  (`intervalIntegral.integral_congr_ae`), and this is what makes the assembly above
  possible. Likewise the continuity hypotheses of `Cintf_ext_ab`, `cell_reduce` and the
  `a ≤ b` of `cell_reduce` are unnecessary. "Newman A3" names an intended use.
  Axioms: Rocq closed; Lean `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CIntegral2
import TDLean.Spectral.CSegInt
import TDLean.Spectral.CLeibniz
import TDLean.Spectral.ChebyshevPsiR

namespace TDLean.Spectral.PiecewiseTransform

open Finset MeasureTheory Set TDLean.Spectral.Chebyshev TDLean.Spectral.ChebyshevPsiR

/-- ORACLE: spectral-theory/PiecewiseTransform.v : Cintf_ext_ab.
    Interval-local congruence (no continuity needed). -/
theorem Cintf_ext_ab (f g : ℝ → ℂ) (a b : ℝ) (Hab : a ≤ b)
    (Heq : ∀ u, a < u ∧ u < b → f u = g u) : ∫ t in a..b, f t = ∫ t in a..b, g t := by
  refine intervalIntegral.integral_congr_ae ?_
  have hb : ∀ᵐ u ∂(volume : Measure ℝ), u ≠ b := Measure.ae_ne volume b
  filter_upwards [hb] with u hub hu
  rw [uIoc_of_le Hab] at hu
  exact Heq u ⟨hu.1, lt_of_le_of_ne hu.2 hub⟩

/-- ORACLE: spectral-theory/PiecewiseTransform.v : psiRexp_const_cell. -/
theorem psiRexp_const_cell (N : ℕ) (t : ℝ) (HN : 1 ≤ N)
    (Ht : Real.log N < t ∧ t < Real.log ((N + 1 : ℕ) : ℝ)) : psiR (Real.exp t) = psi N := by
  have hN : (0 : ℝ) < N := by exact_mod_cast HN
  apply psiR_step
  constructor
  · rw [← Real.exp_log hN]; exact Real.exp_le_exp.mpr Ht.1.le
  · rw [← Real.exp_log (by positivity : (0 : ℝ) < ((N + 1 : ℕ) : ℝ))]
    exact Real.exp_lt_exp.mpr Ht.2

/-- ORACLE: spectral-theory/PiecewiseTransform.v : cell_contrib.
    `ψ(N) · ∫_{log N}^{log (N+1)} K`. -/
noncomputable def cell_contrib (N : ℕ) (K : ℝ → ℂ) : ℂ :=
  (psi N : ℂ) * ∫ t in Real.log N..Real.log ((N + 1 : ℕ) : ℝ), K t

/-- ORACLE: spectral-theory/PiecewiseTransform.v : cell_reduce. -/
theorem cell_reduce (N : ℕ) (K : ℝ → ℂ) (a b : ℝ) :
    ∫ t in a..b, (psi N : ℂ) * K t = (psi N : ℂ) * ∫ t in a..b, K t :=
  intervalIntegral.integral_const_mul _ _

/-- ORACLE: spectral-theory/PiecewiseTransform.v : cell_transform_inner.
    No continuity hypothesis is needed. -/
theorem cell_transform_inner (N : ℕ) (K : ℝ → ℂ) (a b : ℝ) (Hab : a ≤ b)
    (Hcell : ∀ u, a < u ∧ u < b → psiR (Real.exp u) = psi N) :
    ∫ t in a..b, (psiR (Real.exp t) : ℂ) * K t = (psi N : ℂ) * ∫ t in a..b, K t := by
  rw [Cintf_ext_ab _ (fun t => (psi N : ℂ) * K t) a b Hab
    (fun u hu => by rw [Hcell u hu]), cell_reduce]

/-- `t ↦ ψ(e^t) K(t)` is interval integrable for continuous `K` (`ψ ∘ exp` is monotone). -/
theorem intervalIntegrable_psiR_exp_mul (K : ℝ → ℂ) (hK : Continuous K) (a b : ℝ) :
    IntervalIntegrable (fun t => (psiR (Real.exp t) : ℂ) * K t) volume a b := by
  have hm : Monotone fun t => psiR (Real.exp t) :=
    psiR_monotone.comp Real.exp_monotone
  have := (hm.intervalIntegrable (μ := volume) (a := a) (b := b)).smul_continuousOn
    hK.continuousOn
  refine this.congr fun t _ => ?_
  change (psiR (Real.exp t)) • K t = (psiR (Real.exp t) : ℂ) * K t
  rw [Complex.real_smul]

/-- The transform over `[0, log M]` is the sum of the cell contributions. -/
theorem transform_eq_sum_cell_contrib (K : ℝ → ℂ) (hK : Continuous K) (M : ℕ) (hM : 1 ≤ M) :
    ∫ t in (0 : ℝ)..Real.log M, (psiR (Real.exp t) : ℂ) * K t =
      ∑ N ∈ Ico 1 M, cell_contrib N K := by
  have h := intervalIntegral.sum_integral_adjacent_intervals
    (f := fun t => (psiR (Real.exp t) : ℂ) * K t) (μ := volume)
    (a := fun k : ℕ => Real.log ((k + 1 : ℕ) : ℝ)) (n := M - 1)
    (fun k _ => intervalIntegrable_psiR_exp_mul K hK _ _)
  simp only [zero_add, Nat.cast_one, Real.log_one, Nat.sub_add_cancel hM] at h
  rw [← h, sum_Ico_eq_sum_range]
  refine sum_congr rfl fun k _ => ?_
  rw [cell_contrib, add_comm 1 k]
  exact cell_transform_inner (k + 1) K _ _
    (Real.log_le_log (by positivity) (by push_cast; linarith))
    (fun u hu => psiRexp_const_cell (k + 1) u (by omega) hu)

end TDLean.Spectral.PiecewiseTransform
