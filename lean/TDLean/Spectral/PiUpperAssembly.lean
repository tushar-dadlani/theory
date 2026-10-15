/-
  TDLean.Spectral.PiUpperAssembly

  ORACLE: spectral-theory/PiUpperAssembly.v

  WHAT THE ROCQ FILE PROVES. With `D(N) = 1/ln N + (θ(N)/N)·(ln N/(ln N − 2 ln ln N))`
  (`Dseq`):
  * `Dseq_cv1`: `θ(N)/N → 1` implies `D(N) → 1`;
  * `pi_le_Dseq`: for `N ≥ 2`, `ln N > 1`, `ln ln N / ln N ≤ 1/4`,
    `π(N) ≤ D(N)·N/ln N` (split at `M = ⌊N/(ln N)²⌋`, `PiUpperSplit.pi_upper_split`);
  * `pi_upper_of_theta`: `θ(N)/N → 1` implies, for every `ε > 0`, eventually
    `π(N) ≤ (1 + ε)·N/ln N`.
  All three are ported, plus the definition `Dseq`.

  TRANSCRIPTION (`DICTIONARY.md`). `Un_cv u l` is `Tendsto u atTop (𝓝 l)`
  (`CoqReals.Un_cv_iff`); `pi_count`, `theta` are the ported `PrimePowerReindex.pi_count`,
  `ChebyshevPrime.theta`; `INR` is the cast `ℕ → ℝ`, `ln` is `Real.log`.

  BEYOND ROCQ (repository identifications). The hypothesis `θ(N)/N → 1` is a theorem in the
  repository (`TDLean.PNT.tendsto_theta`, from the from-scratch PNT); `theta_ratio_cv1`
  restates it for the Spectral `theta`, which makes the Rocq results unconditional:
  `Dseq_cv1_uncond` and `pi_upper_uncond` (`∀ ε > 0`, eventually `π(N) ≤ (1+ε) N/log N`), the
  latter also for `TDLean.PNT.piCount` (`pi_upper_uncond_PNT`).

  FINDINGS. All true as stated, not vacuous (the hypothesis holds: `theta_ratio_cv1`). The
  Rocq header calls the conclusion "limsup π/(x/ln x) ≤ 1" conditional on `ψ ~ N`; the
  repository already has the full PNT `π(x) log x / x → 1` (`TDLean.PNT.tendsto_piCount`),
  of which `pi_upper_uncond` is the upper half. Axioms: `[propext, Classical.choice,
  Quot.sound]`.
-/
import TDLean.Spectral.PiUpperSplit
import TDLean.Spectral.LnLimits
import TDLean.Spectral.LnLnLimits
import TDLean.Spectral.RatioLimit
import TDLean.PNT.Transfer

namespace TDLean.Spectral.PiUpperAssembly

open Filter Topology TDLean.Spectral.ChebyshevPrime TDLean.Spectral.PrimePowerReindex

/-- ORACLE: spectral-theory/PiUpperAssembly.v : Dseq.
`D(N) = 1/ln N + (θ(N)/N)·(ln N/(ln N − 2 ln ln N))`. -/
noncomputable def Dseq (N : ℕ) : ℝ :=
  (Real.log N)⁻¹ +
    theta N / N * (Real.log N / (Real.log N - 2 * Real.log (Real.log N)))

/-- ORACLE: spectral-theory/PiUpperAssembly.v : Dseq_cv1.
`θ(N)/N → 1` implies `D(N) → 1`. -/
theorem Dseq_cv1 (Hth : Tendsto (fun N : ℕ => theta N / N) atTop (𝓝 1)) :
    Tendsto Dseq atTop (𝓝 1) := by
  have h := LnLimits.inv_ln_cv0.add (Hth.mul RatioLimit.ratio_cv1)
  simpa [Dseq] using h

/-- ORACLE: spectral-theory/PiUpperAssembly.v : pi_le_Dseq.
For `N ≥ 2`, `ln N > 1`, `ln ln N / ln N ≤ 1/4`: `π(N) ≤ D(N)·N/ln N`. -/
theorem pi_le_Dseq (N : ℕ) (HN2 : 2 ≤ N) (Hln1 : 1 < Real.log N)
    (Hs14 : Real.log (Real.log N) / Real.log N ≤ 1 / 4) :
    pi_count N ≤ Dseq N * (N / Real.log N) := by
  set L := Real.log N with hLdef
  set LL := Real.log L with hLLdef
  have hL : 0 < L := by linarith
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hLL0 : 0 ≤ LL := Real.log_nonneg (by linarith)
  have H4 : 4 * LL ≤ L := by
    have := (div_le_iff₀ hL).1 Hs14; linarith
  have HLpos : 0 < L - 2 * LL := by linarith
  set y : ℝ := N / (L * L) with hy
  have hLL1 : 1 ≤ L * L := by nlinarith
  have hy0 : 0 < y := by positivity
  have hyN : y ≤ N := div_le_self hNpos.le hLL1
  have hlny : Real.log y = L - 2 * LL := by
    rw [hy, Real.log_div hNpos.ne' (by positivity), Real.log_mul hL.ne' hL.ne']; ring
  set M := ⌊y⌋₊ with hM
  have hMy : (M : ℝ) ≤ y := Nat.floor_le hy0.le
  have hMN : M ≤ N := by
    have : (M : ℝ) ≤ N := hMy.trans hyN
    exact_mod_cast this
  have hsplit := PiUpperSplit.pi_upper_split N M (L - 2 * LL) hMN HLpos fun n hn _ => by
    have hyn : y < n := by
      have h1 := Nat.lt_floor_add_one y
      have h2 : ((M + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
      push_cast at h2
      linarith
    rw [← hlny]
    exact (Real.log_lt_log hy0 hyn).le
  calc pi_count N ≤ M + theta N / (L - 2 * LL) := hsplit
    _ ≤ y + theta N / (L - 2 * LL) := by linarith
    _ = Dseq N * (N / L) := by
        rw [Dseq, ← hLdef, ← hLLdef, hy]
        field_simp

/-- ORACLE: spectral-theory/PiUpperAssembly.v : pi_upper_of_theta.
`θ(N)/N → 1` implies: for every `ε > 0`, eventually `π(N) ≤ (1 + ε)·N/ln N`. -/
theorem pi_upper_of_theta (Hth : Tendsto (fun N : ℕ => theta N / N) atTop (𝓝 1))
    (eps : ℝ) (Heps : 0 < eps) :
    ∃ N0 : ℕ, ∀ N, N0 ≤ N → pi_count N ≤ (1 + eps) * (N / Real.log N) := by
  have hD := (Dseq_cv1 Hth).eventually (gt_mem_nhds (by linarith : (1 : ℝ) < 1 + eps))
  have h1 := LnLimits.cv_infty_ln.eventually_gt_atTop 1
  have h2 := LnLnLimits.lnln_over_ln_cv0.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  have h3 : ∀ᶠ N : ℕ in atTop, 2 ≤ N := eventually_ge_atTop 2
  obtain ⟨N0, hN0⟩ := eventually_atTop.1 (((hD.and h1).and h2).and h3)
  refine ⟨N0, fun N hN => ?_⟩
  obtain ⟨⟨⟨hDN, hln⟩, hs⟩, hN2⟩ := hN0 N hN
  have hpos : 0 < (N : ℝ) / Real.log N := div_pos (by exact_mod_cast (by omega : 0 < N))
    (by linarith)
  calc pi_count N ≤ Dseq N * (N / Real.log N) := pi_le_Dseq N hN2 hln hs
    _ ≤ (1 + eps) * (N / Real.log N) := mul_le_mul_of_nonneg_right hDN.le hpos.le

/-- Beyond Rocq: the hypothesis holds. `θ(N)/N → 1` for the Spectral `theta`, from the
repository's PNT (`TDLean.PNT.tendsto_theta`). -/
theorem theta_ratio_cv1 : Tendsto (fun N : ℕ => theta N / N) atTop (𝓝 1) := by
  have h := TDLean.PNT.tendsto_theta.comp tendsto_natCast_atTop_atTop
  refine h.congr fun N => ?_
  simp [Function.comp, theta_eq_PNT_theta]

/-- Beyond Rocq: `D(N) → 1` unconditionally. -/
theorem Dseq_cv1_uncond : Tendsto Dseq atTop (𝓝 1) := Dseq_cv1 theta_ratio_cv1

/-- Beyond Rocq: for every `ε > 0`, eventually `π(N) ≤ (1 + ε)·N/log N`, unconditionally. -/
theorem pi_upper_uncond (eps : ℝ) (Heps : 0 < eps) :
    ∃ N0 : ℕ, ∀ N, N0 ≤ N → pi_count N ≤ (1 + eps) * (N / Real.log N) :=
  pi_upper_of_theta theta_ratio_cv1 eps Heps

/-- Beyond Rocq: `pi_upper_uncond` for the repository's `TDLean.PNT.piCount`. -/
theorem pi_upper_uncond_PNT (eps : ℝ) (Heps : 0 < eps) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → TDLean.PNT.piCount N ≤ (1 + eps) * (N / Real.log N) := by
  obtain ⟨N0, h⟩ := pi_upper_uncond eps Heps
  exact ⟨N0, fun N hN => by rw [← pi_count_eq_piCount]; exact h N hN⟩

end TDLean.Spectral.PiUpperAssembly
