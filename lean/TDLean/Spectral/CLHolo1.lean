/-
  TDLean.Spectral.CLHolo1

  ORACLE: spectral-theory/CLHolo1.v

  WHAT IS PROVED. All six Rocq results and the definitions `Ldterm`, `Lpart`, `Ldpart`, `LFun`.
  For `χ = dchar p g A`:
  * `s ↦ x^{−s}` has derivative `−log x · x^{−s}` (`gC_sderiv_loc`, `x > 0`);
  * each term `χ(k+1) (k+1)^{−s}` of the `L`-series has derivative `Ldterm` (`Lterm_sderiv`),
    so every partial sum `Lpart n s = Σ_{k ≤ n} χ(k+1) (k+1)^{−s}` is entire with derivative
    `Ldpart n s` (`Lpart_holo`, `Lpart_holo_ex`);
  * `LFun s`, the value of `L(s, χ)` on `Re s > 0` (and `0` elsewhere), is the sum of the series
    there (`LFun_series`, `χ` non-principal), and is the only such sum (`LFun_unique`).

  TRANSCRIPTION. `is_Cderiv F z d` is `HasDerivAt F d z` (`Holomorphic.is_Cderiv_iff_hasDerivAt`).
  Rocq's `Cpw (INR (S k)) (−s)` is mathlib's `((k+1 : ℕ) : ℂ) ^ (−s)` (the base is positive,
  `CexpFull.Cpw_eq_cpow`; `CLSeries.Lterm` is stated with `cpow`), `ln` of a positive real is
  `Real.log`. Rocq's `LFun` is `proj1_sig` of the convergence proof `Lterm_cv_halfplane`, so it
  depends on the section hypotheses; here `LFun p g A s := if 0 < Re s then LCont p g A s
  else 0` (`CLContinue.LCont`, the limit of the partial sums) needs none, and the hypotheses
  enter only `LFun_series`/`LFun_unique`. `Cseries_cv` is `CSeries.Cseries_cv`.

  MATHLIB IDENTIFICATIONS (beyond Rocq).
  * `Lpart_differentiable`: `Differentiable ℂ (Lpart p g A n)` (each partial sum is entire).
  * `LFun_eq_LC`: on `Re s > 1`, `LFun = CLSeries.LC = Σ' n, χ(n+1) (n+1)^{−s}` — the agreement
    the Rocq file's closing NOTE leaves unstated.
  * `gC_sderiv_all`: with Rocq's convention `ln x = 0` for `x ≤ 0`, the kernel is entire for
    every real `x` (the hypothesis `0 < x` of `gC_sderiv_loc` only serves `ln = Real.log`).

  FINDINGS. All true as stated, none vacuous. `Lterm_sderiv`, `Lpart_holo` need no hypothesis on
  `p, g, A` (as in Rocq). The file does not prove that `LFun` is holomorphic on `Re s > 0`
  (its header calls this "step one" toward that); nothing here claims it.

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CLContinue
import TDLean.Spectral.CPower
import TDLean.Spectral.CDeriv

namespace TDLean.Spectral.CLHolo1

open Filter Topology Finset
open TDLean.Spectral.CexpFull (Cpw Cpw_eq_cpow)
open TDLean.Spectral.CZetaTerm (gC)
open TDLean.Spectral.CSeries (Cpsum Cseries_cv Cseries_cv_iff)
open TDLean.Spectral.CLSeries (Lterm)
open TDLean.Spectral.DirichletModP (dchar)
open TDLean.Spectral.ZmodOrder (ord)

/-! ## 1. `s ↦ n^{−s}` is entire, with derivative `−log n · n^{−s}` -/

/-- With Rocq's `ln` (`= 0` on `x ≤ 0`), `s ↦ Cpw x (−s)` is entire for every real `x`. -/
theorem gC_sderiv_all (x : ℝ) (s : ℂ) :
    HasDerivAt (fun w => gC w x) (-1 * ((CoqReals.ln x : ℂ) * Cpw x (-s))) s := by
  have h := (CPower.Cpw_deriv_all x (-s)).comp s (hasDerivAt_id s).neg
  simpa [gC, Function.comp_def] using h

/-- ORACLE: spectral-theory/CLHolo1.v : gC_sderiv_loc. -/
theorem gC_sderiv_loc (x : ℝ) (s : ℂ) (hx : 0 < x) :
    HasDerivAt (fun w => gC w x) (-1 * ((Real.log x : ℂ) * Cpw x (-s))) s := by
  rw [← CoqReals.ln_of_pos hx]; exact gC_sderiv_all x s

/-- ORACLE: spectral-theory/CLHolo1.v : Ldterm. `χ(k+1) · (−log(k+1) · (k+1)^{−s})`. -/
noncomputable def Ldterm (p g A : ℕ) (s : ℂ) (k : ℕ) : ℂ :=
  dchar p g A (k + 1) * (-1 * ((Real.log ((k + 1 : ℕ) : ℝ) : ℂ) * ((k + 1 : ℕ) : ℂ) ^ (-s)))

/-- ORACLE: spectral-theory/CLHolo1.v : Lterm_sderiv. -/
theorem Lterm_sderiv (p g A : ℕ) (s : ℂ) (k : ℕ) :
    HasDerivAt (fun w => Lterm p g A w k) (Ldterm p g A s k) s := by
  have hc : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero k)
  have h := ((hasDerivAt_id s).neg.const_cpow (Or.inl hc)).const_mul (dchar p g A (k + 1))
  have hlog : (Real.log ((k + 1 : ℕ) : ℝ) : ℂ) = Complex.log ((k + 1 : ℕ) : ℂ) := by
    rw [Complex.ofReal_log (Nat.cast_nonneg _), Complex.ofReal_natCast]
  convert h using 1
  rw [Ldterm, hlog]; simp only [Pi.neg_apply, id_eq]; ring

/-! ## 2. the partial sums are entire -/

/-- ORACLE: spectral-theory/CLHolo1.v : Lpart. `Σ_{k ≤ n} χ(k+1) (k+1)^{−s}`. -/
noncomputable def Lpart (p g A n : ℕ) (s : ℂ) : ℂ := Cpsum (Lterm p g A s) n

/-- ORACLE: spectral-theory/CLHolo1.v : Ldpart. -/
noncomputable def Ldpart (p g A n : ℕ) (s : ℂ) : ℂ := Cpsum (Ldterm p g A s) n

/-- ORACLE: spectral-theory/CLHolo1.v : Lpart_holo. -/
theorem Lpart_holo (p g A n : ℕ) (s : ℂ) : HasDerivAt (Lpart p g A n) (Ldpart p g A n s) s := by
  induction n with
  | zero => exact Lterm_sderiv p g A s 0
  | succ n ih => exact ih.add (Lterm_sderiv p g A s (n + 1))

/-- ORACLE: spectral-theory/CLHolo1.v : Lpart_holo_ex. -/
theorem Lpart_holo_ex (p g A n : ℕ) (s : ℂ) : ∃ d, HasDerivAt (Lpart p g A n) d s :=
  ⟨_, Lpart_holo p g A n s⟩

/-- Each partial sum is entire (mathlib's `Differentiable`). -/
theorem Lpart_differentiable (p g A n : ℕ) : Differentiable ℂ (Lpart p g A n) :=
  fun s => (Lpart_holo p g A n s).differentiableAt

/-- `Lpart` is the `Finset` partial sum. -/
theorem Lpart_eq_sum (p g A n : ℕ) (s : ℂ) :
    Lpart p g A n s = ∑ k ∈ range (n + 1), Lterm p g A s k := CSeries.Cpsum_eq _ _

/-! ## 3. `L` as a total function on `Re s > 0` -/

/-- ORACLE: spectral-theory/CLHolo1.v : LFun.
The sum of `Σ χ(n) n^{−s}` for `Re s > 0`, and `0` elsewhere (no proof argument). -/
noncomputable def LFun (p g A : ℕ) (s : ℂ) : ℂ :=
  if 0 < s.re then CLContinue.LCont p g A s else 0

section Total

variable {p g A : ℕ}

/-- ORACLE: spectral-theory/CLHolo1.v : LFun_series. -/
theorem LFun_series (Hp : p.Prime) (Hg : 1 ≤ g ∧ g ≤ p - 1) (Hord : ord p g = p - 1)
    (HA : 0 < A ∧ A < p - 1) (s : ℂ) (hs : 0 < s.re) :
    Cseries_cv (Lterm p g A s) (LFun p g A s) := by
  rw [LFun, if_pos hs, Cseries_cv_iff]
  exact CLContinue.LCont_spec Hp Hg Hord HA hs

/-- ORACLE: spectral-theory/CLHolo1.v : LFun_unique.
The value does not depend on which convergence proof produced it. -/
theorem LFun_unique (Hp : p.Prime) (Hg : 1 ≤ g ∧ g ≤ p - 1) (Hord : ord p g = p - 1)
    (HA : 0 < A ∧ A < p - 1) (s L : ℂ) (hs : 0 < s.re) (HL : Cseries_cv (Lterm p g A s) L) :
    L = LFun p g A s :=
  tendsto_nhds_unique ((Cseries_cv_iff _ _).1 HL)
    ((Cseries_cv_iff _ _).1 (LFun_series Hp Hg Hord HA s hs))

/-- **`LFun` agrees with `CLSeries.LC = Σ' n, χ(n+1)(n+1)^{−s}` on `Re s > 1`.** -/
theorem LFun_eq_LC (Hp : p.Prime) (Hg : 1 ≤ g ∧ g ≤ p - 1) (Hord : ord p g = p - 1)
    (HA : 0 < A ∧ A < p - 1) (s : ℂ) (hs : 1 < s.re) : LFun p g A s = CLSeries.LC p g A s := by
  rw [LFun, if_pos (by linarith)]
  exact CLContinue.LCont_eq_LC Hp Hg Hord HA hs

/-- The partial sums `Lpart n s` tend to `LFun s` on `Re s > 0`. -/
theorem Lpart_tendsto (Hp : p.Prime) (Hg : 1 ≤ g ∧ g ≤ p - 1) (Hord : ord p g = p - 1)
    (HA : 0 < A ∧ A < p - 1) (s : ℂ) (hs : 0 < s.re) :
    Tendsto (fun n => Lpart p g A n s) atTop (𝓝 (LFun p g A s)) := by
  have h := LFun_series Hp Hg Hord HA s hs
  rw [Cseries_cv, CSeries.CUn_cv_iff] at h
  exact h

end Total

end TDLean.Spectral.CLHolo1
