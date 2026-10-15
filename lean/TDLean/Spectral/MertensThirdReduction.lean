/-
  TDLean.Spectral.MertensThirdReduction

  ORACLE: spectral-theory/MertensThirdReduction.v

  WHAT IS PROVED. All three Rocq results and the definition `mertens_deep_input`.
  With `logProd N = Σ_{p≤N} log(1 − 1/p)`, `primeRecip N = Σ_{p≤N} 1/p` and
  `P2 = lim Rrem` (`MertensThirdThm.P2`, the witness of Rocq's `proj1_sig P2_exists`):
  * `mertens_third_from_second`: if `primeRecip N − log log N → M` then
    `logProd N + log log N → −(M + P2)` (limit arithmetic on `logProd_decomp`);
  * `mertens_third_gamma`: if moreover `M + P2 = γ`, the limit is `−γ`;
  * `mertens_third_log_form`: `mertens_deep_input → logProd N + log log N → −γ`.
  `γ` is `EulerMascheroni.gamma = Real.eulerMascheroniConstant`.

  BEYOND ROCQ. Since Mertens' second theorem is proved (`MertensSecondThm`), the "deep input"
  is exactly Mertens' third theorem with the constant `e^{−γ}`; the reduction is an
  equivalence, not a reduction to something weaker:
  * `mertens_deep_input_iff`: `mertens_deep_input ↔ ∀ M, (primeRecip − log log → M) → M + P2 = γ`;
  * `mertens_deep_input_iff_log_form`: `↔ logProd N + log log N → −γ`;
  * `mertens_deep_input_iff_product`: `↔ (∏_{p≤N} (1 − 1/p)) · log N → e^{−γ}`
    (`γ = Real.eulerMascheroniConstant`).

  FINDINGS. All true as stated, none vacuous. `mertens_deep_input` (the classical identity
  `B₁ = γ − Σ_p (−log(1 − 1/p) − 1/p)`) is true but proved neither in Rocq nor here; by the
  equivalences above it is the conclusion itself restated, so the file isolates nothing
  beyond Mertens' second theorem. Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.MertensThirdThm
import TDLean.Spectral.EulerMascheroni

namespace TDLean.Spectral.MertensThirdReduction

open Finset Filter Topology
open TDLean.Spectral.MertensPrime (primeRecip)
open TDLean.Spectral.MertensThirdThm (logProd Rrem P2 P2_tendsto logProd_decomp
  prod_eq_exp_logProd)
open TDLean.Spectral.EulerMascheroni (gamma gamma_eq_eulerMascheroniConstant)

/-- ORACLE: spectral-theory/MertensThirdReduction.v : mertens_third_from_second.
If `Σ_{p≤N} 1/p − log log N → M` then `Σ_{p≤N} log(1 − 1/p) + log log N → −(M + P2)`. -/
theorem mertens_third_from_second (M : ℝ)
    (hM : Tendsto (fun N : ℕ => primeRecip N - Real.log (Real.log N)) atTop (𝓝 M)) :
    Tendsto (fun N : ℕ => logProd N + Real.log (Real.log N)) atTop (𝓝 (-(M + P2))) := by
  rw [show -(M + P2) = -M - P2 by ring]
  refine (hM.neg.sub P2_tendsto).congr fun N => ?_
  rw [logProd_decomp]; ring

/-- ORACLE: spectral-theory/MertensThirdReduction.v : mertens_third_gamma.
Under `M + P2 = γ`, the Mertens-3 log-sum constant is `−γ`. -/
theorem mertens_third_gamma (M : ℝ)
    (hM : Tendsto (fun N : ℕ => primeRecip N - Real.log (Real.log N)) atTop (𝓝 M))
    (hid : M + P2 = gamma) :
    Tendsto (fun N : ℕ => logProd N + Real.log (Real.log N)) atTop (𝓝 (-gamma)) := by
  have := mertens_third_from_second M hM
  rwa [hid] at this

/-- ORACLE (definition): spectral-theory/MertensThirdReduction.v : mertens_deep_input.
`Σ_{p≤N} 1/p − log log N → M` for some `M` with `M + P2 = γ`. Not proved (see header). -/
def mertens_deep_input : Prop :=
  ∃ M : ℝ, Tendsto (fun N : ℕ => primeRecip N - Real.log (Real.log N)) atTop (𝓝 M) ∧
    M + P2 = gamma

/-- ORACLE: spectral-theory/MertensThirdReduction.v : mertens_third_log_form.
`mertens_deep_input → Σ_{p≤N} log(1 − 1/p) + log log N → −γ`. -/
theorem mertens_third_log_form (h : mertens_deep_input) :
    Tendsto (fun N : ℕ => logProd N + Real.log (Real.log N)) atTop (𝓝 (-gamma)) := by
  obtain ⟨M, hM, hid⟩ := h
  exact mertens_third_gamma M hM hid

/-! ## Beyond Rocq: the deep input is Mertens' third theorem with constant `e^{−γ}` -/

/-- The deep input is a statement about the (existing, unique) Mertens constant. -/
theorem mertens_deep_input_iff : mertens_deep_input ↔
    ∀ M : ℝ, Tendsto (fun N : ℕ => primeRecip N - Real.log (Real.log N)) atTop (𝓝 M) →
      M + P2 = gamma := by
  constructor
  · rintro ⟨M, hM, hid⟩ M' hM'
    rwa [tendsto_nhds_unique hM' hM]
  · intro h
    obtain ⟨M, hM⟩ := MertensSecondThm.mertens_second_converges
    exact ⟨M, hM, h M hM⟩

/-- The deep input is equivalent to its conclusion `logProd N + log log N → −γ`. -/
theorem mertens_deep_input_iff_log_form : mertens_deep_input ↔
    Tendsto (fun N : ℕ => logProd N + Real.log (Real.log N)) atTop (𝓝 (-gamma)) := by
  refine ⟨mertens_third_log_form, fun h => ?_⟩
  have hM : Tendsto (fun N : ℕ => primeRecip N - Real.log (Real.log N)) atTop
      (𝓝 (gamma - P2)) := by
    rw [show gamma - P2 = -(-gamma) - P2 by ring]
    refine (h.neg.sub P2_tendsto).congr fun N => ?_
    rw [logProd_decomp]; ring
  exact ⟨gamma - P2, hM, by ring⟩

/-- `log ((∏_{p≤N} (1 − 1/p)) · log N) = logProd N + log log N` for `N ≥ 2`. -/
theorem log_prod_mul_log (N : ℕ) (hN : 2 ≤ N) :
    Real.log ((∏ p ∈ (Icc 1 N).filter Nat.Prime, (1 - ((p : ℝ))⁻¹)) * Real.log N)
      = logProd N + Real.log (Real.log N) := by
  have hl : 0 < Real.log N := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  rw [prod_eq_exp_logProd, Real.log_mul (Real.exp_pos _).ne' hl.ne', Real.log_exp]

/-- **Mertens' third theorem with the constant `e^{−γ}`** is equivalent to the deep input:
`mertens_deep_input ↔ (∏_{p≤N} (1 − 1/p)) · log N → exp (−γ)`, γ mathlib's constant. -/
theorem mertens_deep_input_iff_product : mertens_deep_input ↔
    Tendsto (fun N : ℕ => (∏ p ∈ (Icc 1 N).filter Nat.Prime, (1 - ((p : ℝ))⁻¹)) * Real.log N)
      atTop (𝓝 (Real.exp (-Real.eulerMascheroniConstant))) := by
  rw [mertens_deep_input_iff_log_form, ← gamma_eq_eulerMascheroniConstant]
  constructor
  · intro h
    refine ((Real.continuous_exp.tendsto _).comp h).congr' ?_
    filter_upwards [eventually_ge_atTop 2] with N hN
    have hl : 0 < Real.log N := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    simp only [Function.comp_apply]
    rw [Real.exp_add, Real.exp_log hl, prod_eq_exp_logProd]
  · intro h
    have h2 := ((Real.continuousAt_log (Real.exp_pos (-gamma)).ne').tendsto).comp h
    rw [Real.log_exp] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with N hN
    simp only [Function.comp_apply]
    exact log_prod_mul_log N hN

end TDLean.Spectral.MertensThirdReduction
