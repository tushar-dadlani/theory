/-
  TDLean.Spectral.CZeroFreeGen

  ORACLE: spectral-theory/CZeroFreeGen.v

  WHAT THE ROCQ FILE PROVES. `CZeroFree.cofactor_zero_free` with the peel radius `R/4`
  replaced by `α R` for a parameter `0 < α < 1/2` (section variable `alpha`, hypothesis
  `Halpha`, here explicit arguments).
  * `PeelLenG α F R₂ R n`: some peel list `l` of length `n`, all `|ρ| < α R`, has
    `F = prodfac l · G` with `G` continuous and holomorphic on `|z| < R₂`;
  * `cofactor_zero_free_gen`: for `F` continuous, holomorphic on `|z| < R₂`, `0 < R`,
    `R + 1 < R₂`, `F 0 ≠ 0` and `|F| ≤ M` on `|z| = R`, there are `l`, `G` with
    `F = prodfac l · G`, `G` continuous and holomorphic on `|z| < R₂`, every `ρ ∈ l` of modulus
    `< α R`, and `G z ≠ 0` for `|z| < α R`. Same maximal-peel proof
    (`CPeelBoundGen.peel_length_bound_gen`, `CZeroListFactor.DivBy_cons`).

  TRANSCRIPTION (`DICTIONARY.md`). `Cmod` is `‖·‖`, `C0` is `0`, `In` is `∈`; `prodfac`,
  `ptcont`, `disk_holo` are the repository's (`ptcont_iff : ptcont G ↔ Continuous G`).

  BEYOND ROCQ. `cofactor_zero_free_gen_iff`: the zeros of `F` in `|z| < α R` are exactly the
  members of `l`. `cofactor_zero_free_gen'`: the circle bound `M` is automatic.
  `PeelLenG_quarter`: at `α = 1/4`, `PeelLenG` is `CZeroFree.PeelLen`.

  FINDINGS. True, not vacuous (`F = 1` is an instance; `F z = z − ρ` with `|ρ| < α R` gives a
  nonempty peel). As for `CZeroFree`, this is a factorisation lemma for one disc of an
  abstract `F`, not a zero-free region for `ζ`.
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CZeroFree
import TDLean.Spectral.CPeelBoundGen

namespace TDLean.Spectral.CZeroFreeGen

open Complex Metric TDLean.Spectral.CPathIntegral
open TDLean.Spectral.JensenMultiZero (prodfac)
open TDLean.Spectral.CZeroListFactor (ptcont disk_holo DivBy_cons ptcont_iff)

/-- ORACLE: spectral-theory/CZeroFreeGen.v : PeelLenG.
An achievable peel length: `F = prodfac l · G`, `G` regular on `|z| < R₂`, `|ρ| < α R` on `l`,
`length l = n`. -/
def PeelLenG (alpha : ℝ) (F : ℂ → ℂ) (R2 Rr : ℝ) (n : ℕ) : Prop :=
  ∃ (l : List ℂ) (G : ℂ → ℂ), (∀ z, F z = prodfac l z * G z) ∧ disk_holo G R2 ∧ ptcont G ∧
    (∀ w ∈ l, ‖w‖ < alpha * Rr) ∧ l.length = n

/-- At `α = 1/4`, `PeelLenG` is `CZeroFree.PeelLen`. -/
theorem PeelLenG_quarter (F : ℂ → ℂ) (R2 Rr : ℝ) (n : ℕ) :
    PeelLenG (1 / 4) F R2 Rr n ↔ CZeroFree.PeelLen F R2 Rr n := by
  have h : ∀ x : ℝ, 1 / 4 * x = x / 4 := fun x => by ring
  simp only [PeelLenG, CZeroFree.PeelLen, h]

/-- ORACLE: spectral-theory/CZeroFreeGen.v : cofactor_zero_free_gen.
A maximal peel list (zeros in `|z| < α R`, `0 < α < 1/2`) leaves a cofactor `G` with no zero
in `|z| < α R`. -/
theorem cofactor_zero_free_gen {alpha : ℝ} (Halpha : 0 < alpha ∧ alpha < 1 / 2)
    (F : ℂ → ℂ) (R2 Rr M : ℝ) (HR : 0 < Rr) (HRR2 : Rr + 1 < R2)
    (HF0 : F 0 ≠ 0) (HFptc : ptcont F) (HFhol : disk_holo F R2)
    (HM : ∀ u, ‖F (arc Rr u)‖ ≤ M) :
    ∃ (l : List ℂ) (G : ℂ → ℂ), (∀ z, F z = prodfac l z * G z) ∧ disk_holo G R2 ∧
      ptcont G ∧ (∀ w ∈ l, ‖w‖ < alpha * Rr) ∧ (∀ z, ‖z‖ < alpha * Rr → G z ≠ 0) := by
  obtain ⟨Ha0, Ha2⟩ := Halpha
  have HR2 : 1 < R2 := by linarith
  have Hsmall : ∀ w : ℂ, ‖w‖ < alpha * Rr → ‖w‖ < (R2 - 1) / 2 := by
    intro w hw; nlinarith
  obtain ⟨N, HN⟩ := CPeelBoundGen.peel_length_bound_gen ⟨Ha0, Ha2⟩ F Rr M HR HF0 HM
  have Hbd : ∀ n, PeelLenG alpha F R2 Rr n → n ≤ N := by
    rintro n ⟨l, G, Hid, Hhol, Hptc, Hsm, rfl⟩
    exact HN G l Hid Hptc (fun z hz => Hhol z (by linarith)) fun w hw => (Hsm w hw).le
  have H0 : PeelLenG alpha F R2 Rr 0 :=
    ⟨[], F, fun z => by simp [prodfac], HFhol, HFptc, by simp, rfl⟩
  obtain ⟨m, ⟨l, G, Hid, Hhol, Hptc, Hsm, Hlen⟩, Hmax⟩ :=
    CZeroFree.bounded_has_max _ N H0 Hbd
  refine ⟨l, G, Hid, Hhol, Hptc, Hsm, fun w Hw HGw => ?_⟩
  obtain ⟨H, Hid', Hhol', Hptc'⟩ :=
    DivBy_cons F G R2 l w HR2 (Hsmall w Hw) Hid Hhol Hptc HGw
  have Hlonger : PeelLenG alpha F R2 Rr (m + 1) := by
    refine ⟨w :: l, H, Hid', Hhol', Hptc', fun w' hw' => ?_, by simp [Hlen]⟩
    rcases List.mem_cons.1 hw' with rfl | hin
    · exact Hw
    · exact Hsm w' hin
  have := Hmax _ Hlonger
  omega

/-- **Beyond Rocq.** In `cofactor_zero_free_gen`, the zeros of `F` in `|z| < α R` are exactly
the members of the peel list `l`. -/
theorem cofactor_zero_free_gen_iff {alpha : ℝ} (Halpha : 0 < alpha ∧ alpha < 1 / 2)
    (F : ℂ → ℂ) (R2 Rr M : ℝ) (HR : 0 < Rr) (HRR2 : Rr + 1 < R2)
    (HF0 : F 0 ≠ 0) (HFptc : ptcont F) (HFhol : disk_holo F R2)
    (HM : ∀ u, ‖F (arc Rr u)‖ ≤ M) :
    ∃ (l : List ℂ) (G : ℂ → ℂ), (∀ z, F z = prodfac l z * G z) ∧ disk_holo G R2 ∧
      ptcont G ∧ (∀ w ∈ l, ‖w‖ < alpha * Rr) ∧ (∀ z, ‖z‖ < alpha * Rr → G z ≠ 0) ∧
      ∀ z, ‖z‖ < alpha * Rr → (F z = 0 ↔ z ∈ l) := by
  obtain ⟨l, G, Hid, Hhol, Hptc, Hsm, Hne⟩ :=
    cofactor_zero_free_gen Halpha F R2 Rr M HR HRR2 HF0 HFptc HFhol HM
  refine ⟨l, G, Hid, Hhol, Hptc, Hsm, Hne, fun z hz => ?_⟩
  rw [Hid z, mul_eq_zero, CZeroFree.prodfac_eq_zero_iff]
  exact ⟨fun h => h.resolve_right (Hne z hz), Or.inl⟩

/-- **Beyond Rocq.** The circle bound `M` is automatic (`F` continuous on a compact circle). -/
theorem cofactor_zero_free_gen' {alpha : ℝ} (Halpha : 0 < alpha ∧ alpha < 1 / 2)
    (F : ℂ → ℂ) (R2 Rr : ℝ) (HR : 0 < Rr) (HRR2 : Rr + 1 < R2)
    (HF0 : F 0 ≠ 0) (HFptc : ptcont F) (HFhol : disk_holo F R2) :
    ∃ (l : List ℂ) (G : ℂ → ℂ), (∀ z, F z = prodfac l z * G z) ∧ disk_holo G R2 ∧
      ptcont G ∧ (∀ w ∈ l, ‖w‖ < alpha * Rr) ∧ (∀ z, ‖z‖ < alpha * Rr → G z ≠ 0) := by
  have hc : Continuous F := (ptcont_iff F).1 HFptc
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) Rr).exists_bound_of_continuousOn
    hc.continuousOn
  refine cofactor_zero_free_gen Halpha F R2 Rr M HR HRR2 HF0 HFptc HFhol fun u => hM _ ?_
  rw [mem_closedBall, dist_zero_right, JensenMultiZero.norm_arc Rr u HR]

end TDLean.Spectral.CZeroFreeGen
