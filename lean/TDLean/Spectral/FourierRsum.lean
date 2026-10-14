/-
  TDLean.Spectral.FourierRsum

  ORACLE: spectral-theory/FourierRsum.v

  WHAT IS PROVED. All 7 Rocq results. Despite the name, the file contains no Fourier integral
  and no Riemann sum: it is a toolkit for the finite sum `Rsum f n = f 1 + ⋯ + f n`
  (`DirichletKernel.Rsum`) and for affine functions:
  * `Rsum_mult_r` (`(Σ f) · c = Σ f · c`), `Rsum_ext_from1` (only indices `≥ 1` matter),
    `Rsum_telescope` (`Σ_{k=1}^{n} (T k − T (k−1)) = T n − T 0`);
  * `Rsum_derivable`, `Rsum_cont`: a finite sum of functions is differentiated / is continuous
    termwise;
  * `lin_deriv`, `lin_cont`: `d/dt (a t + b) = a`, and `t ↦ a t + b` is continuous.

  TRANSCRIPTION. Rocq `derivable_pt_lim f y l` and `continuity f` are kept as
  `CoqReals.derivable_pt_lim`/`CoqReals.continuity` in the ORACLE statements; Rocq `pred k` is
  `k - 1` on `ℕ`.

  MATHLIB IDENTIFICATIONS. `Rsum f n = Σ_{k ∈ Icc 1 n} f k` (`DirichletKernel.Rsum_eq`);
  `derivable_pt_lim ↔ HasDerivAt` and `continuity ↔ Continuous` (`CoqReals`), so
  `Rsum_derivable`/`Rsum_cont` are `HasDerivAt.sum`/`continuous_finset_sum`
  (`Rsum_hasDerivAt`, `Rsum_continuous`), `Rsum_telescope` is `Finset.sum_range_sub`
  (`Rsum_telescope_range`), and `lin_deriv` is `HasDerivAt` of an affine map
  (`lin_hasDerivAt`).

  FINDINGS. All true as stated, none vacuous; no hypotheses are superfluous except that
  `Rsum_ext_from1` needs agreement only for `k < n` (`Rsum_ext_from1'`). Rocq: classical Reals
  axioms; Lean `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.DirichletKernel
import TDLean.Spectral.CoqReals

namespace TDLean.Spectral.FourierRsum

open Finset
open TDLean.Spectral.DirichletKernel (Rsum Rsum_eq)
open TDLean.Spectral.CoqReals (derivable_pt_lim derivable_pt_lim_iff continuity continuity_iff)

/-! ## Finite-sum algebra -/

/-- ORACLE: spectral-theory/FourierRsum.v : Rsum_mult_r. -/
theorem Rsum_mult_r (f : ℕ → ℝ) (c : ℝ) (n : ℕ) :
    Rsum f n * c = Rsum (fun k => f k * c) n := by
  rw [Rsum_eq, Rsum_eq, Finset.sum_mul]

/-- Extensionality needs only `f (k+1) = g (k+1)` for `k < n`. -/
theorem Rsum_ext_from1' (f g : ℕ → ℝ) (n : ℕ) (h : ∀ k < n, f (k + 1) = g (k + 1)) :
    Rsum f n = Rsum g n := by
  rw [Rsum_eq, Rsum_eq]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [mem_Icc] at hk
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  exact h j (by omega)

/-- ORACLE: spectral-theory/FourierRsum.v : Rsum_ext_from1.
Index `0` is never used. -/
theorem Rsum_ext_from1 (f g : ℕ → ℝ) (n : ℕ) (h : ∀ k, f (k + 1) = g (k + 1)) :
    Rsum f n = Rsum g n :=
  Rsum_ext_from1' f g n fun k _ => h k

/-- ORACLE: spectral-theory/FourierRsum.v : Rsum_telescope.
`Σ_{k=1}^{n} (T k − T (k−1)) = T n − T 0`. -/
theorem Rsum_telescope (T : ℕ → ℝ) (n : ℕ) :
    Rsum (fun k => T k - T (k - 1)) n = T n - T 0 := by
  induction n with
  | zero => simp [Rsum]
  | succ n ih => rw [Rsum, ih, Nat.add_sub_cancel]; ring

/-- `Rsum_telescope` is mathlib's `Finset.sum_range_sub`. -/
theorem Rsum_telescope_range (T : ℕ → ℝ) (n : ℕ) :
    Rsum (fun k => T k - T (k - 1)) n = ∑ i ∈ range n, (T (i + 1) - T i) := by
  rw [Rsum_telescope, Finset.sum_range_sub]

/-! ## Termwise derivative and continuity -/

/-- Mathlib form of `Rsum_derivable`. -/
theorem Rsum_hasDerivAt (F F' : ℕ → ℝ → ℝ) (n : ℕ) (y : ℝ)
    (h : ∀ k, HasDerivAt (F k) (F' k y) y) :
    HasDerivAt (fun t => Rsum (fun k => F k t) n) (Rsum (fun k => F' k y) n) y := by
  simp only [Rsum_eq]
  exact HasDerivAt.fun_sum fun k _ => h k

/-- ORACLE: spectral-theory/FourierRsum.v : Rsum_derivable. -/
theorem Rsum_derivable (F F' : ℕ → ℝ → ℝ) (n : ℕ) (y : ℝ)
    (h : ∀ k, derivable_pt_lim (F k) y (F' k y)) :
    derivable_pt_lim (fun t => Rsum (fun k => F k t) n) y (Rsum (fun k => F' k y) n) := by
  rw [derivable_pt_lim_iff]
  exact Rsum_hasDerivAt F F' n y fun k => (derivable_pt_lim_iff _ _ _).1 (h k)

/-- Mathlib form of `Rsum_cont`. -/
theorem Rsum_continuous (F' : ℕ → ℝ → ℝ) (n : ℕ) (h : ∀ k, Continuous (F' k)) :
    Continuous fun t => Rsum (fun k => F' k t) n := by
  simp only [Rsum_eq]
  exact continuous_finset_sum _ fun k _ => h k

/-- ORACLE: spectral-theory/FourierRsum.v : Rsum_cont. -/
theorem Rsum_cont (F' : ℕ → ℝ → ℝ) (n : ℕ) (h : ∀ k, continuity (F' k)) :
    continuity fun t => Rsum (fun k => F' k t) n := by
  rw [continuity_iff]
  exact Rsum_continuous F' n fun k => (continuity_iff _).1 (h k)

/-! ## Affine functions -/

theorem lin_hasDerivAt (a b y : ℝ) : HasDerivAt (fun t => a * t + b) a y := by
  simpa using ((hasDerivAt_id y).const_mul a).add_const b

/-- ORACLE: spectral-theory/FourierRsum.v : lin_deriv. `d/dt (a t + b) = a`. -/
theorem lin_deriv (a b y : ℝ) : derivable_pt_lim (fun t => a * t + b) y a :=
  (derivable_pt_lim_iff _ _ _).2 (lin_hasDerivAt a b y)

/-- ORACLE: spectral-theory/FourierRsum.v : lin_cont. -/
theorem lin_cont (a b : ℝ) : continuity fun t => a * t + b :=
  (continuity_iff _).2 (by fun_prop)

end TDLean.Spectral.FourierRsum
