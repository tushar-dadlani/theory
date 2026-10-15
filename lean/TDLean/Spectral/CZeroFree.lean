/-
  TDLean.Spectral.CZeroFree

  ORACLE: spectral-theory/CZeroFree.v

  WHAT THE ROCQ FILE PROVES. Nothing about `ζ`: the "zero-free" of the name is about the
  cofactor of a finite peeling `F = prodfac l · G` of an abstract disc-holomorphic `F`.
  * `bounded_has_max`: a predicate on `ℕ` holding at `0` and bounded by `N` has a greatest
    element;
  * `PeelLen F R₂ R n`: some peel list `l` of length `n`, all `|ρ| < R/4`, has
    `F = prodfac l · G` with `G` continuous and holomorphic on `|z| < R₂`;
  * `cofactor_zero_free`: for `F` continuous, holomorphic on `|z| < R₂`, `0 < R`, `R + 1 < R₂`,
    `F 0 ≠ 0` and `|F| ≤ M` on the circle `|z| = R`, there are `l`, `G` with
    `F = prodfac l · G`, `G` continuous and holomorphic on `|z| < R₂`, every `ρ ∈ l` of modulus
    `< R/4`, and `G z ≠ 0` for `|z| < R/4`. (A maximal-length peel list, which exists by
    `CPeelBound.peel_length_bound`; a zero of its cofactor could be peeled once more,
    `CZeroListFactor.DivBy_cons`.) Both Rocq results are ported with the same statements.

  TRANSCRIPTION (`DICTIONARY.md`). `Cmod` is `‖·‖`, `C0` is `0`, `In` is `∈`; `prodfac`,
  `ptcont`, `disk_holo` are the repository's (`JensenMultiZero`, `CZeroListFactor`;
  `ptcont_iff : ptcont G ↔ Continuous G`, `disk_holo_iff : … ↔ DifferentiableOn ℂ G (ball 0 R)`).

  BEYOND ROCQ. `bounded_has_max` is `Nat.find_greatest` (`Nat.findGreatest_spec`).
  `cofactor_zero_free_iff`: in the conclusion, the zeros of `F` in `|z| < R/4` are *exactly*
  the members of `l` (so `l` lists all zeros of `F` there, with multiplicity as factored).
  `cofactor_zero_free'`: the bound `M` is automatic (`F` continuous on the compact circle).

  FINDINGS. True, not vacuous (`F = 1` and `F z = z − 1/8`, `R = 1`, `R₂ = 3` are instances).
  It is a finite-zero-count / factorisation lemma for one disc. It is not a zero-free region
  for `ζ` or any concrete function, and says nothing about where zeros of `F` lie.
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CPeelBound
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Analysis.Complex.Basic

namespace TDLean.Spectral.CZeroFree

open Complex Metric TDLean.Spectral.CPathIntegral
open TDLean.Spectral.JensenMultiZero (prodfac)
open TDLean.Spectral.CZeroListFactor (ptcont disk_holo DivBy_cons ptcont_iff)

/-- ORACLE: spectral-theory/CZeroFree.v : bounded_has_max.
A predicate on `ℕ` holding at `0` and bounded by `N` has a greatest element. -/
theorem bounded_has_max (P : ℕ → Prop) (N : ℕ) (H0 : P 0) (Hbd : ∀ n, P n → n ≤ N) :
    ∃ m, P m ∧ ∀ k, P k → k ≤ m := by
  classical
  refine ⟨Nat.findGreatest P N, Nat.findGreatest_spec (zero_le N) H0, fun k hk => ?_⟩
  exact Nat.le_findGreatest (Hbd k hk) hk

/-- ORACLE: spectral-theory/CZeroFree.v : PeelLen.
An achievable peel length: `F = prodfac l · G`, `G` regular on `|z| < R₂`, `|ρ| < R/4` on `l`,
`length l = n`. -/
def PeelLen (F : ℂ → ℂ) (R2 Rr : ℝ) (n : ℕ) : Prop :=
  ∃ (l : List ℂ) (G : ℂ → ℂ), (∀ z, F z = prodfac l z * G z) ∧ disk_holo G R2 ∧ ptcont G ∧
    (∀ w ∈ l, ‖w‖ < Rr / 4) ∧ l.length = n

/-- ORACLE: spectral-theory/CZeroFree.v : cofactor_zero_free.
A maximal peel list leaves a cofactor `G` with no zero in `|z| < R/4`. -/
theorem cofactor_zero_free (F : ℂ → ℂ) (R2 Rr M : ℝ) (HR : 0 < Rr) (HRR2 : Rr + 1 < R2)
    (HF0 : F 0 ≠ 0) (HFptc : ptcont F) (HFhol : disk_holo F R2)
    (HM : ∀ u, ‖F (arc Rr u)‖ ≤ M) :
    ∃ (l : List ℂ) (G : ℂ → ℂ), (∀ z, F z = prodfac l z * G z) ∧ disk_holo G R2 ∧
      ptcont G ∧ (∀ w ∈ l, ‖w‖ < Rr / 4) ∧ (∀ z, ‖z‖ < Rr / 4 → G z ≠ 0) := by
  have HR2 : 1 < R2 := by linarith
  obtain ⟨N, HN⟩ := CPeelBound.peel_length_bound F Rr M HR HF0 HM
  have Hbd : ∀ n, PeelLen F R2 Rr n → n ≤ N := by
    rintro n ⟨l, G, Hid, Hhol, Hptc, Hsm, rfl⟩
    exact HN G l Hid Hptc (fun z hz => Hhol z (by linarith)) fun w hw => (Hsm w hw).le
  have H0 : PeelLen F R2 Rr 0 :=
    ⟨[], F, fun z => by simp [prodfac], HFhol, HFptc, by simp, rfl⟩
  obtain ⟨m, ⟨l, G, Hid, Hhol, Hptc, Hsm, Hlen⟩, Hmax⟩ := bounded_has_max _ N H0 Hbd
  refine ⟨l, G, Hid, Hhol, Hptc, Hsm, fun w Hw HGw => ?_⟩
  obtain ⟨H, Hid', Hhol', Hptc'⟩ :=
    DivBy_cons F G R2 l w HR2 (by linarith) Hid Hhol Hptc HGw
  have Hlonger : PeelLen F R2 Rr (m + 1) := by
    refine ⟨w :: l, H, Hid', Hhol', Hptc', fun w' hw' => ?_, by simp [Hlen]⟩
    rcases List.mem_cons.1 hw' with rfl | hin
    · exact Hw
    · exact Hsm w' hin
  have := Hmax _ Hlonger
  omega

/-- `prodfac l z = 0 ↔ z ∈ l`. -/
theorem prodfac_eq_zero_iff (l : List ℂ) (z : ℂ) : prodfac l z = 0 ↔ z ∈ l := by
  induction l with
  | nil => simp [prodfac]
  | cons ρ l ih => simp [prodfac, ih, sub_eq_zero]

/-- **Beyond Rocq.** In `cofactor_zero_free`, the zeros of `F` in `|z| < R/4` are exactly the
members of the peel list `l`. -/
theorem cofactor_zero_free_iff (F : ℂ → ℂ) (R2 Rr M : ℝ) (HR : 0 < Rr) (HRR2 : Rr + 1 < R2)
    (HF0 : F 0 ≠ 0) (HFptc : ptcont F) (HFhol : disk_holo F R2)
    (HM : ∀ u, ‖F (arc Rr u)‖ ≤ M) :
    ∃ (l : List ℂ) (G : ℂ → ℂ), (∀ z, F z = prodfac l z * G z) ∧ disk_holo G R2 ∧
      ptcont G ∧ (∀ w ∈ l, ‖w‖ < Rr / 4) ∧ (∀ z, ‖z‖ < Rr / 4 → G z ≠ 0) ∧
      ∀ z, ‖z‖ < Rr / 4 → (F z = 0 ↔ z ∈ l) := by
  obtain ⟨l, G, Hid, Hhol, Hptc, Hsm, Hne⟩ :=
    cofactor_zero_free F R2 Rr M HR HRR2 HF0 HFptc HFhol HM
  refine ⟨l, G, Hid, Hhol, Hptc, Hsm, Hne, fun z hz => ?_⟩
  rw [Hid z, mul_eq_zero, prodfac_eq_zero_iff]
  exact ⟨fun h => h.resolve_right (Hne z hz), Or.inl⟩

/-- **Beyond Rocq.** The circle bound `M` is automatic: `F` is continuous on the compact
circle `|z| = R`. -/
theorem cofactor_zero_free' (F : ℂ → ℂ) (R2 Rr : ℝ) (HR : 0 < Rr) (HRR2 : Rr + 1 < R2)
    (HF0 : F 0 ≠ 0) (HFptc : ptcont F) (HFhol : disk_holo F R2) :
    ∃ (l : List ℂ) (G : ℂ → ℂ), (∀ z, F z = prodfac l z * G z) ∧ disk_holo G R2 ∧
      ptcont G ∧ (∀ w ∈ l, ‖w‖ < Rr / 4) ∧ (∀ z, ‖z‖ < Rr / 4 → G z ≠ 0) := by
  have hc : Continuous F := (ptcont_iff F).1 HFptc
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) Rr).exists_bound_of_continuousOn
    hc.continuousOn
  refine cofactor_zero_free F R2 Rr M HR HRR2 HF0 HFptc HFhol fun u => hM _ ?_
  rw [mem_closedBall, dist_zero_right, JensenMultiZero.norm_arc Rr u HR]

end TDLean.Spectral.CZeroFree
