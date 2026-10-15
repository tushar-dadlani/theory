/-
  TDLean.Spectral.CLPhiUniform

  ORACLE: spectral-theory/CLPhiUniform.v

  WHAT THE ROCQ FILE PROVES. For a prime `p` and a primitive root `g` (`ord p g = p − 1`):
  `CLPhiBounded.Phi_bounded` gives a pair `K, δ` per non-principal character `χ = dchar p g A`;
  this file takes one pair for all of them at once.
  * `Phi_bounded_upto`: for every cutoff `B ≤ p − 1` there are `K` and `δ > 0` with
    `‖Phi(σ, χ_A)‖ ≤ K` for all `0 < A < p − 1`, `A < B` and real `1 < σ < 1 + δ`
    (induction on `B`, `K = max`, `δ = min`);
  * `Phi_bounded_uniform`: the case `B = p − 1`: one `K`, one `δ` for every non-principal `χ`.
  Both Rocq results are ported with their names and statements.

  TRANSCRIPTION. As in `CLPhiBounded`: `sc σ = (σ : ℂ)`, `Cmod` is `‖·‖`, `Phichi … Hs` has no
  proof argument (the hypothesis `Hs : 1 < Re (sc σ)` is kept). The Section hypotheses are
  explicit arguments.

  BEYOND ROCQ.
  * `Phi_bounded_uniform_nhds`: the complex version: one `K` with `‖Phi(s, χ_A)‖ ≤ K` for all
    non-principal `A` and all `s` near `1` with `Re s > 1` (an `∀ᶠ` in `𝓝[Re s > 1] 1`), from
    `CLPhiBounded.Phichi_tendsto` (each `Phi(·, χ)` has a finite limit at `1`) and
    `Filter.eventually_all_finset`.

  FINDINGS. Both true as stated, none vacuous. The Rocq induction is needed only because of how
  the existentials are nested; here the finite intersection is also `eventually_all_finset`.
  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CLPhiBounded

namespace TDLean.Spectral.CLPhiUniform

open Complex Filter Topology Finset
open TDLean.Spectral.CLPhiBounded (sc Phi_bounded Phichi_tendsto)
open TDLean.Spectral.CVonMangoldtChi (Phichi)
open TDLean.Spectral.CLHolo1 (LFun)
open TDLean.Spectral.ZmodOrder (ord)

section Uniform

variable {p g : ℕ} (Hp : p.Prime) (Hg : 1 ≤ g ∧ g ≤ p - 1) (Hord : ord p g = p - 1)

include Hp Hg Hord in
/-- ORACLE: spectral-theory/CLPhiUniform.v : Phi_bounded_upto.
For a cutoff `B ≤ p − 1`: one `K`, one `δ > 0` for every `0 < A < p − 1` with `A < B`. -/
theorem Phi_bounded_upto (B : ℕ) (HB : B ≤ p - 1) :
    ∃ K del : ℝ, 0 < del ∧
      ∀ A : ℕ, (0 < A ∧ A < p - 1) → A < B →
        ∀ sig : ℝ, 1 < (sc sig).re → sig < 1 + del → ‖Phichi p g A (sc sig)‖ ≤ K := by
  induction B with
  | zero => exact ⟨0, 1, one_pos, fun A _ hA => absurd hA (Nat.not_lt_zero _)⟩
  | succ B IH =>
    obtain ⟨K1, del1, hd1, H1⟩ := IH (by omega)
    have Hcase : ∃ K2 del2 : ℝ, 0 < del2 ∧ ((0 < B ∧ B < p - 1) →
        ∀ sig : ℝ, 1 < (sc sig).re → sig < 1 + del2 → ‖Phichi p g B (sc sig)‖ ≤ K2) := by
      by_cases hB : 0 < B ∧ B < p - 1
      · obtain ⟨K2, del2, hd2, H2⟩ := Phi_bounded (A := B) Hp Hg Hord hB
        exact ⟨K2, del2, hd2, fun _ => H2⟩
      · exact ⟨0, 1, one_pos, fun h => absurd h hB⟩
    obtain ⟨K2, del2, hd2, H2⟩ := Hcase
    refine ⟨max K1 K2, min del1 del2, lt_min hd1 hd2, fun A HA Hlt sig Hs Hsig => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 Hlt with hlt | rfl
    · exact (H1 A HA hlt sig Hs (by linarith [min_le_left del1 del2])).trans (le_max_left _ _)
    · exact (H2 HA sig Hs (by linarith [min_le_right del1 del2])).trans (le_max_right _ _)

include Hp Hg Hord in
/-- ORACLE: spectral-theory/CLPhiUniform.v : Phi_bounded_uniform.
**One `K` and one `δ > 0` for all non-principal `χ` mod `p`**: `‖Phi(σ, χ_A)‖ ≤ K` for every
`0 < A < p − 1` and real `1 < σ < 1 + δ`. -/
theorem Phi_bounded_uniform :
    ∃ K del : ℝ, 0 < del ∧
      ∀ A : ℕ, (0 < A ∧ A < p - 1) →
        ∀ sig : ℝ, 1 < (sc sig).re → sig < 1 + del → ‖Phichi p g A (sc sig)‖ ≤ K := by
  obtain ⟨K, del, hd, H⟩ := Phi_bounded_upto Hp Hg Hord (p - 1) le_rfl
  exact ⟨K, del, hd, fun A HA => H A HA HA.2⟩

/-! ## Beyond Rocq: the uniform bound for complex `s` near `1` -/

include Hp Hg Hord in
/-- **Uniform bound, complex form**: one `K` with `‖Phi(s, χ_A)‖ ≤ K` for every
non-principal `A` and every `s` near `1` with `Re s > 1`. -/
theorem Phi_bounded_uniform_nhds :
    ∃ K : ℝ, ∀ᶠ s in 𝓝[{s : ℂ | 1 < s.re}] 1,
      ∀ A : ℕ, (0 < A ∧ A < p - 1) → ‖Phichi p g A s‖ ≤ K := by
  set L : ℕ → ℝ := fun A => ‖-deriv (LFun p g A) 1 / LFun p g A 1‖ + 1 with hL
  refine ⟨∑ A ∈ Ioo 0 (p - 1), L A, ?_⟩
  have hev : ∀ A ∈ Ioo 0 (p - 1), ∀ᶠ s in 𝓝[{s : ℂ | 1 < s.re}] 1, ‖Phichi p g A s‖ ≤ L A := by
    intro A hA
    have HA : 0 < A ∧ A < p - 1 := Finset.mem_Ioo.1 hA
    have ht := (Phichi_tendsto Hp Hg Hord HA).norm
    exact ht.eventually (gt_mem_nhds (lt_add_one _)) |>.mono fun s hs => hs.le
  filter_upwards [(Filter.eventually_all_finset _).2 hev] with s hs A HA
  have hA : A ∈ Ioo 0 (p - 1) := Finset.mem_Ioo.2 HA
  refine (hs A hA).trans ?_
  exact Finset.single_le_sum (f := L) (fun B _ => by positivity) hA

end Uniform

end TDLean.Spectral.CLPhiUniform
