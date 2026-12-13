/-
  TDLean.Spectral.NineZeros

  ORACLE: spectral-theory/NineZeros.v

  WHAT THE ROCQ FILE PROVES. The sample sequence `sq = 16, 22, 26, 63/2, 35, 39, 42, 45, 49`
  is increasing (`sq_mono`) and the sign of `Ξ` alternates on it, negative at even indices
  (`sq_alt`), so `ZeroCounting.alternation_zeros` gives a zero `spec Bxi t` (i.e.
  `XiC (½ + it) = 0`) in each of the 8 gaps (`eight_zeros_in_gaps`); `Ξ(10) > 0 > Ξ(16)` adds one
  in `(10, 16)` (`ninth_zero_in_10_16`); `nine_zeros` is the conjunction.

  PORT. All five theorems and the definition `sq` ported with their names; all confirmed,
  unconditional. The nine signs are kernel-checked: `FirstZeroT10.xir_10_pos`,
  `FirstZeroT16.xir_16_neg`, `SecondZeroT22.xir_22_pos`, `ThirdZeroT26.xir_26_neg`,
  `FourthZero.xir_315_pos`, `MoreZeros.xir_35_neg`, `xir_39_pos`, `xir_42_neg`, `xir_45_pos`,
  `xir_49_neg`.

  BEYOND ROCQ.
  * `nine_le_encard_zeros_10_49`: the honest count. `nine_zeros` gives nine witnesses, and they
    are distinct because the gaps are disjoint, but the Rocq file never states a count. Here:
    `9 ≤ #{t ∈ (10, 49) : ζ(½ + it) = 0}` (`Set.encard`, `ζ = TDLean.Zeta.zetaCont`).
    `MoreZeros.nine_le_encard_zeros` had the same count on `(0, 49)` with the sample point 15
    in place of 16.
  * Which object: `spec Bxi t` is `XiC (½ + it) = 0`, and `XiC = TDLean.FE.xi`; each zero is a
    zero of the repository's ζ and hence (Audit) of mathlib's `riemannZeta`. See `FirstZero`.

  FINDINGS. True as stated. The Rocq header says "ten points … the tenth zero in (10,16)":
  there are ten sample points and NINE zeros (the header's "tenth zero" is the ninth). A
  lower bound only: nothing about other zeros, multiplicities or RH. Axioms:
  `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.FourthZero

namespace TDLean.Spectral.NineZeros

open Complex
open TDLean.Spectral.CoherenceSingularity (xir)
open TDLean.Spectral.BerryKeatingDilation (spec Bxi)
open TDLean.Spectral.ZeroCounting (alt_sign)

/-- ORACLE (definition): spectral-theory/NineZeros.v : sq.
The sample sequence `16, 22, 26, 63/2, 35, 39, 42, 45, 49` (constant `49` from index 8 on). -/
noncomputable def sq : ℕ → ℝ
  | 0 => 16 | 1 => 22 | 2 => 26 | 3 => 63 / 2 | 4 => 35 | 5 => 39 | 6 => 42 | 7 => 45
  | _ => 49

/-- ORACLE: spectral-theory/NineZeros.v : sq_mono. -/
theorem sq_mono : ∀ i, i < 8 → sq i < sq (i + 1) := by
  intro i hi
  interval_cases i <;> norm_num [sq]

/-- ORACLE: spectral-theory/NineZeros.v : sq_alt.
`Ξ` is negative at even and positive at odd indices of `sq` (all nine signs kernel-checked). -/
theorem sq_alt : ∀ i, i ≤ 8 → alt_sign sq i := by
  intro i hi
  interval_cases i <;> simp only [alt_sign, sq] <;> norm_num
  · exact FirstZeroT16.xir_16_neg
  · exact SecondZeroT22.xir_22_pos
  · exact ThirdZeroT26.xir_26_neg
  · exact FourthZero.xir_315_pos
  · exact MoreZeros.xir_35_neg
  · exact MoreZeros.xir_39_pos
  · exact MoreZeros.xir_42_neg
  · exact MoreZeros.xir_45_pos
  · exact MoreZeros.xir_49_neg

/-- ORACLE: spectral-theory/NineZeros.v : eight_zeros_in_gaps.
A zero of `XiC (½ + i·)` in each gap `(sq i, sq (i+1))`, `i < 8`. -/
theorem eight_zeros_in_gaps :
    ∀ i, i < 8 → ∃ t, (sq i < t ∧ t < sq (i + 1)) ∧ spec Bxi t :=
  ZeroCounting.alternation_zeros sq 8 sq_mono sq_alt

/-- ORACLE: spectral-theory/NineZeros.v : ninth_zero_in_10_16.
A zero of `XiC (½ + i·)` in `(10, 16)`. -/
theorem ninth_zero_in_10_16 : ∃ t, (10 < t ∧ t < 16) ∧ spec Bxi t :=
  ZeroCounting.sign_change_zero_down 10 16 (by norm_num) FirstZeroT10.xir_10_pos
    FirstZeroT16.xir_16_neg

/-- ORACLE: spectral-theory/NineZeros.v : nine_zeros.
Nine zeros of `XiC` on the critical line: one in `(10, 16)` and one in each gap of `sq`. -/
theorem nine_zeros :
    (∃ t, (10 < t ∧ t < 16) ∧ spec Bxi t) ∧
      ∀ i, i < 8 → ∃ t, (sq i < t ∧ t < sq (i + 1)) ∧ spec Bxi t :=
  ⟨ninth_zero_in_10_16, eight_zeros_in_gaps⟩

/-- Beyond Rocq. **At least nine distinct `t ∈ (10, 49)` with `ζ(½ + it) = 0`**
(`ζ = TDLean.Zeta.zetaCont`), as a `Set.encard` count. A lower bound only. -/
theorem nine_le_encard_zeros_10_49 :
    9 ≤ {t : ℝ | t ∈ Set.Ioo (10 : ℝ) 49 ∧
      TDLean.Zeta.zetaCont (1 / 2 + t * I) = 0}.encard := by
  have h8 := ZeroCounting.alternation_zeros_encard sq 8 sq_mono sq_alt
  simp only [sq] at h8
  obtain ⟨t₀, m₀, z₀⟩ := ninth_zero_in_10_16
  have x₀ : xir t₀ = 0 := (BerryKeatingDilation.spec_Bxi_xir t₀).1 z₀
  set S := {t : ℝ | (16 : ℝ) < t ∧ t < 49 ∧ xir t = 0}
  have hnot : t₀ ∉ S := fun h => by
    have := h.1
    linarith [m₀.2]
  have hsub : insert t₀ S ⊆ {t : ℝ | t ∈ Set.Ioo (10 : ℝ) 49 ∧
      TDLean.Zeta.zetaCont (1 / 2 + t * I) = 0} := by
    rintro x (rfl | ⟨h1, h2, h3⟩)
    · exact ⟨⟨m₀.1, by linarith [m₀.2]⟩, SecondZeroChk22.zetaCont_zero_of_xir _ x₀⟩
    · exact ⟨⟨by linarith, h2⟩, SecondZeroChk22.zetaCont_zero_of_xir x h3⟩
  refine le_trans ?_ (Set.encard_le_encard hsub)
  rw [Set.encard_insert_of_notMem hnot]
  have : ((8 : ℕ) : ℕ∞) + 1 ≤ S.encard + 1 := by gcongr
  exact le_trans (by norm_num) this

end TDLean.Spectral.NineZeros
