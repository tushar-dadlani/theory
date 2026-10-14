/-
  TDLean.Spectral.NewmanTauber

  ORACLE: spectral-theory/NewmanTauber.v

  WHAT THE ROCQ FILE PROVES. Only the positivity of the "log-gap" constant:
  `ln x < x − 1` for `x > 0, x ≠ 1` (`ln_lt_lin`), hence `0 < λ − 1 − ln λ` for `λ > 0, λ ≠ 1`
  (`gap_pos`) and its two halves `λ > 1` (`gap_pos_gt`) and `0 < μ < 1` (`gap_pos_lt`).
  Four results, all true as stated, none vacuous.

  WHAT IS PROVED HERE.
  * All four, verbatim. `ln_lt_lin` is mathlib's `Real.log_lt_sub_one_of_pos`.
  * `gap_pos_gt` is literally the gap lemma the from-scratch Lean PNT already uses:
    `TDLean.PNT.overshoot_pos` (`PNT/Squeeze.lean`); `gap_pos_lt` is equivalent to
    `TDLean.PNT.undershoot_neg`. Both are proved here *by* those lemmas, so the oracle link
    lands on the existing modules rather than duplicating them.
  * The Rocq footer lists three steps as "remaining for the full Tauberian squeeze". All three
    exist in Lean, and are linked here:
    - the block integral `∫_a^{λa} (λa − t)/t² dt = λ − 1 − ln λ` — proved here
      (`block_integral`), by FTC on the antiderivative `−λa/t − ln t` named in the footer;
      `TDLean.PNT.integral_model` is the same computation after `t = eˢ`;
    - the monotonicity/Cauchy contradiction — `TDLean.PNT.no_overshoot`, `no_undershoot`;
    - the conclusion `ψ(x)/x → 1` — `TDLean.PNT.tendsto_psi`, restated here as
      `psi_asymp` and specialised to the Rocq `Un_cv (fun N => psi N / INR N) 1` form
      (`psi_asymp_nat`). The contour input (convergence of the Newman integral) is
      `TDLean.Newman.newman_tauberian`. These are absent from the Rocq file.

  mathlib identifications: `Real.log_lt_sub_one_of_pos`;
  `intervalIntegral.integral_eq_sub_of_hasDerivAt`.

  FINDINGS. Nothing false or vacuous. The Rocq file is a single inequality; the squeeze it
  describes as remaining is complete on the Lean side (unconditionally — the Lean PNT is
  proved from scratch, `LEDGER.md` §3.1c).

  Axioms: the Rocq file is over classical `Reals`; Lean reports the standard three
  (`propext`, `Classical.choice`, `Quot.sound`).
-/
import TDLean.PNT.Squeeze

namespace TDLean.Spectral.NewmanTauber

open Real Filter Topology

/-- ORACLE: spectral-theory/NewmanTauber.v : ln_lt_lin.
`log x < x − 1` for `x > 0`, `x ≠ 1`; mathlib's `Real.log_lt_sub_one_of_pos`. -/
theorem ln_lt_lin (x : ℝ) (hx : 0 < x) (hne : x ≠ 1) : Real.log x < x - 1 :=
  Real.log_lt_sub_one_of_pos hx hne

/-- ORACLE: spectral-theory/NewmanTauber.v : gap_pos.
`0 < λ − 1 − log λ` for `λ > 0`, `λ ≠ 1`. -/
theorem gap_pos (lam : ℝ) (hl : 0 < lam) (hne : lam ≠ 1) : 0 < lam - 1 - Real.log lam := by
  have := ln_lt_lin lam hl hne
  linarith

/-- ORACLE: spectral-theory/NewmanTauber.v : gap_pos_gt.
The overshoot half `λ > 1`; this is `TDLean.PNT.overshoot_pos`, used by the Lean PNT. -/
theorem gap_pos_gt (lam : ℝ) (hl : 1 < lam) : 0 < lam - 1 - Real.log lam :=
  TDLean.PNT.overshoot_pos hl

/-- ORACLE: spectral-theory/NewmanTauber.v : gap_pos_lt.
The undershoot half `0 < μ < 1`; equivalent to `TDLean.PNT.undershoot_neg`. -/
theorem gap_pos_lt (mu : ℝ) (h0 : 0 < mu) (h1 : mu < 1) : 0 < mu - 1 - Real.log mu := by
  have := TDLean.PNT.undershoot_neg h0 h1
  linarith

/-- The block integral named as "remaining" in the Rocq footer:
`∫_a^{λa} (λa − t)/t² dt = λ − 1 − log λ` for `a > 0`, `λ > 0`. Absent from the Rocq file. -/
theorem block_integral (a lam : ℝ) (ha : 0 < a) (hl : 0 < lam) :
    (∫ t in a..(lam * a), (lam * a - t) / t ^ 2) = lam - 1 - Real.log lam := by
  have hla : 0 < lam * a := mul_pos hl ha
  have hpos : ∀ x ∈ Set.uIcc a (lam * a), 0 < x := by
    intro x hx
    rcases Set.mem_uIcc.mp hx with h | h
    · linarith [h.1]
    · linarith [h.1]
  have hderiv : ∀ x ∈ Set.uIcc a (lam * a),
      HasDerivAt (fun t : ℝ => -(lam * a) / t - Real.log t) ((lam * a - x) / x ^ 2) x := by
    intro x hx
    have hx0 : x ≠ 0 := (hpos x hx).ne'
    have h1 : HasDerivAt (fun t : ℝ => -(lam * a) / t) (-(-(lam * a)) / x ^ 2) x := by
      simpa [div_eq_mul_inv] using (hasDerivAt_inv hx0).const_mul (-(lam * a))
    have h2 := h1.sub (Real.hasDerivAt_log hx0)
    convert h2 using 1
    field_simp
  have hcont : ContinuousOn (fun t : ℝ => (lam * a - t) / t ^ 2) (Set.uIcc a (lam * a)) := by
    refine ContinuousOn.div (by fun_prop) (by fun_prop) ?_
    intro x hx
    exact pow_ne_zero 2 (hpos x hx).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable)]
  rw [Real.log_mul hl.ne' ha.ne']
  field_simp
  ring

/-- The conclusion the Rocq footer says the squeeze should reach, `ψ(x)/x → 1` over the reals
(the Prime Number Theorem, Chebyshev form). This is `TDLean.PNT.tendsto_psi`; absent from the
Rocq file. -/
theorem psi_asymp :
    Tendsto (fun x : ℝ => TDLean.PNT.psi x / x) atTop (𝓝 1) :=
  TDLean.PNT.tendsto_psi

/-- The footer's literal target `Un_cv (fun N => psi N / INR N) 1`: the ℕ-sequence form,
obtained from `psi_asymp` along `ℕ → ℝ`. Absent from the Rocq file. -/
theorem psi_asymp_nat :
    Tendsto (fun N : ℕ => TDLean.PNT.psi N / (N : ℝ)) atTop (𝓝 1) :=
  psi_asymp.comp tendsto_natCast_atTop_atTop

end TDLean.Spectral.NewmanTauber
