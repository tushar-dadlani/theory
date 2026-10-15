/-
  TDLean.Spectral.ZeroCounting

  ORACLE: spectral-theory/ZeroCounting.v

  WHAT THE ROCQ FILE PROVES. Intermediate-value plumbing for Riemann's `Ξ(t) = xir t`
  (`CoherenceSingularity.xir`, `= Re XiC(½ + it)`): `xir` is continuous (`xir_continuity_pt`);
  if `xir a`, `xir b` have opposite strict signs, `a < b`, then `Ξ` has a zero strictly inside
  `(a, b)` (`sign_change_zero_up`, `sign_change_zero_down`, zero as `spec Bxi t`,
  `BerryKeatingDilation`); for an increasing sample `s 0 < … < s n` on which the sign of `Ξ`
  alternates by parity (`alt_sign`: negative at even, positive at odd indices), each gap
  `(s i, s (i+1))`, `i < n`, contains a zero (`alternation_zeros`); three alternating values
  give two distinct zeros (`two_zeros_from_alternation`, and the mirrored `…'`). Plus three
  complex-modulus helpers (`Cmod_Im_only`, `Re_le_Cmod`, `Re_Cminus`).
  All 9 Rocq results and the definition `alt_sign` are ported with their names.

  WHAT IS NOT PROVED. No zero of `ζ` or `Ξ` is located and nothing is counted: every theorem
  is conditional on sign hypotheses `xir a < 0`, `0 < xir b` that this file does not
  establish. The only sign of `Ξ` proved in the repository is `xir 0 > 0`
  (`CoherenceSingularity.xir_zero_pos`); the comment "the verified facts … are `xir 10 > 0`,
  `xir 16 < 0`, `xir 22 > 0`" is not a result of this file. The phrase "counting zeta zeros"
  in the header is the conditional lower bound `alternation_zeros_encard` below.

  MATHLIB / REPOSITORY IDENTIFICATIONS (beyond Rocq).
  * `xir_eq_Zline`: `xir` is the repository's `TDLean.FE.Zline` (`XirIntegralReduction`), and
    `xir t = 0 ↔ ξ(½ + it) = 0` for `ξ = TDLean.FE.xi` (`xir_zero_iff_xi`).
  * IVT is mathlib's `intermediate_value_Ioo` / `intermediate_value_Ioo'`.
  * `alternation_zeros_encard`: the honest counting statement, `n ≤ #{t ∈ (s 0, s n) : Ξ(t) = 0}`
    (`Set.encard`), under the same sign hypotheses. `sign_change_xi_zero`: a zero of `ξ` on
    the critical line from a sign change.

  FINDINGS. All true as stated, all conditional (see above). `Cmod_Im_only` etc. are
  `Complex.norm`/`re` facts. Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.ComplexField
import TDLean.Spectral.Cmodulus
import TDLean.Spectral.Holomorphic
import TDLean.Spectral.CHoloCalculus
import TDLean.Spectral.RiemannXiEntire
import TDLean.Spectral.CoherenceSingularity
import TDLean.Spectral.BerryKeatingDilation
import TDLean.Spectral.XirIntegralReduction

namespace TDLean.Spectral.ZeroCounting

open Complex Set
open TDLean.Spectral.CoherenceSingularity (xir crit continuous_xir)
open TDLean.Spectral.BerryKeatingDilation (spec Bxi spec_Bxi_xir)

/-! ## A. Continuity of `xir` -/

/-- ORACLE: spectral-theory/ZeroCounting.v : Cmod_Im_only. `|0 + y i| = |y|`. -/
theorem Cmod_Im_only (y : ℝ) : ‖(⟨0, y⟩ : ℂ)‖ = |y| := by
  rw [show (⟨0, y⟩ : ℂ) = (y : ℂ) * I by apply Complex.ext <;> simp]
  simp

/-- ORACLE: spectral-theory/ZeroCounting.v : Re_le_Cmod. -/
theorem Re_le_Cmod (w : ℂ) : |w.re| ≤ ‖w‖ := abs_re_le_norm w

/-- ORACLE: spectral-theory/ZeroCounting.v : Re_Cminus. -/
theorem Re_Cminus (a b : ℂ) : (a - b).re = a.re - b.re := sub_re a b

/-- ORACLE: spectral-theory/ZeroCounting.v : xir_continuity_pt. (`continuity_pt` is
`ContinuousAt`, DICTIONARY.) -/
theorem xir_continuity_pt (t0 : ℝ) : ContinuousAt xir t0 := continuous_xir.continuousAt

/-! ## B. A sign change forces a zero strictly inside -/

/-- ORACLE: spectral-theory/ZeroCounting.v : sign_change_zero_up. -/
theorem sign_change_zero_up (a b : ℝ) (hab : a < b) (ha : xir a < 0) (hb : 0 < xir b) :
    ∃ t, (a < t ∧ t < b) ∧ spec Bxi t := by
  obtain ⟨t, ht, hz⟩ :=
    intermediate_value_Ioo hab.le continuous_xir.continuousOn
      (show (0 : ℝ) ∈ Ioo _ _ from ⟨ha, hb⟩)
  exact ⟨t, ht, (spec_Bxi_xir t).2 hz⟩

/-- ORACLE: spectral-theory/ZeroCounting.v : sign_change_zero_down. -/
theorem sign_change_zero_down (a b : ℝ) (hab : a < b) (ha : 0 < xir a) (hb : xir b < 0) :
    ∃ t, (a < t ∧ t < b) ∧ spec Bxi t := by
  obtain ⟨t, ht, hz⟩ :=
    intermediate_value_Ioo' hab.le continuous_xir.continuousOn
      (show (0 : ℝ) ∈ Ioo _ _ from ⟨hb, ha⟩)
  exact ⟨t, ht, (spec_Bxi_xir t).2 hz⟩

/-! ## C. Alternation -/

/-- ORACLE (definition): spectral-theory/ZeroCounting.v : alt_sign.
Negative at even indices, positive at odd ones. -/
def alt_sign (s : ℕ → ℝ) (i : ℕ) : Prop :=
  if i % 2 = 0 then xir (s i) < 0 else 0 < xir (s i)

/-- ORACLE: spectral-theory/ZeroCounting.v : alternation_zeros. -/
theorem alternation_zeros (s : ℕ → ℝ) (n : ℕ) (Hmono : ∀ i, i < n → s i < s (i + 1))
    (Hsign : ∀ i, i ≤ n → alt_sign s i) :
    ∀ i, i < n → ∃ t, (s i < t ∧ t < s (i + 1)) ∧ spec Bxi t := by
  intro i hi
  have h1 := Hsign i hi.le
  have h2 := Hsign (i + 1) hi
  unfold alt_sign at h1 h2
  rcases Nat.mod_two_eq_zero_or_one i with he | ho
  · rw [if_pos he] at h1
    rw [if_neg (by omega)] at h2
    exact sign_change_zero_up _ _ (Hmono i hi) h1 h2
  · rw [if_neg (by omega)] at h1
    rw [if_pos (by omega)] at h2
    exact sign_change_zero_down _ _ (Hmono i hi) h1 h2

/-- ORACLE: spectral-theory/ZeroCounting.v : two_zeros_from_alternation. -/
theorem two_zeros_from_alternation (a b c : ℝ) (hab : a < b) (hbc : b < c) (ha : xir a < 0)
    (hb : 0 < xir b) (hc : xir c < 0) :
    ∃ t1 t2, (a < t1 ∧ t1 < b) ∧ (b < t2 ∧ t2 < c) ∧ spec Bxi t1 ∧ spec Bxi t2 ∧ t1 < t2 := by
  obtain ⟨t1, h1, s1⟩ := sign_change_zero_up a b hab ha hb
  obtain ⟨t2, h2, s2⟩ := sign_change_zero_down b c hbc hb hc
  exact ⟨t1, t2, h1, h2, s1, s2, by linarith [h1.2, h2.1]⟩

/-- ORACLE: spectral-theory/ZeroCounting.v : two_zeros_from_alternation'. -/
theorem two_zeros_from_alternation' (a b c : ℝ) (hab : a < b) (hbc : b < c) (ha : 0 < xir a)
    (hb : xir b < 0) (hc : 0 < xir c) :
    ∃ t1 t2, (a < t1 ∧ t1 < b) ∧ (b < t2 ∧ t2 < c) ∧ spec Bxi t1 ∧ spec Bxi t2 ∧ t1 < t2 := by
  obtain ⟨t1, h1, s1⟩ := sign_change_zero_down a b hab ha hb
  obtain ⟨t2, h2, s2⟩ := sign_change_zero_up b c hbc hb hc
  exact ⟨t1, t2, h1, h2, s1, s2, by linarith [h1.2, h2.1]⟩

/-! ## Beyond Rocq -/

/-- `xir` is the repository's `Z` on the critical line (`TDLean.FE.Zline`). -/
theorem xir_eq_Zline : xir = TDLean.FE.Zline := XirIntegralReduction.xir_eq_Zline

/-- `Ξ(t) = 0 ↔ ξ(½ + it) = 0` (`ξ = TDLean.FE.xi`). -/
theorem xir_zero_iff_xi (t : ℝ) : xir t = 0 ↔ TDLean.FE.xi (1 / 2 + t * I) = 0 := by
  rw [CoherenceSingularity.xir_eq_xi, Complex.ofReal_eq_zero]

/-- A sign change of `Ξ` on `[a, b]` gives a zero of `ξ` on the critical line,
`ξ(½ + it) = 0`, `a < t < b`. (Conditional: no sign of `Ξ` is established here.) -/
theorem sign_change_xi_zero (a b : ℝ) (hab : a < b) (hs : xir a * xir b < 0) :
    ∃ t ∈ Ioo a b, TDLean.FE.xi (1 / 2 + t * I) = 0 := by
  rcases lt_or_gt_of_ne (show xir a ≠ 0 by rintro h; simp [h] at hs) with ha | ha
  · have hb : 0 < xir b := by nlinarith
    obtain ⟨t, ht, hz⟩ := sign_change_zero_up a b hab ha hb
    exact ⟨t, ht, (xir_zero_iff_xi t).1 ((spec_Bxi_xir t).1 hz)⟩
  · have hb : xir b < 0 := by nlinarith
    obtain ⟨t, ht, hz⟩ := sign_change_zero_down a b hab ha hb
    exact ⟨t, ht, (xir_zero_iff_xi t).1 ((spec_Bxi_xir t).1 hz)⟩

private theorem mono_chain (s : ℕ → ℝ) (n : ℕ) (Hmono : ∀ i, i < n → s i < s (i + 1)) :
    ∀ i j, i ≤ j → j ≤ n → s i ≤ s j := by
  intro i j hij hjn
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih => exact (ih (by omega)).trans (Hmono j (by omega)).le

/-- **The honest counting statement.** Under `alternation_zeros`' hypotheses, `Ξ` has at least
`n` zeros in `(s 0, s n)`: `n ≤ #{t ∈ (s 0, s n) : Ξ(t) = 0}` (`Set.encard`). -/
theorem alternation_zeros_encard (s : ℕ → ℝ) (n : ℕ) (Hmono : ∀ i, i < n → s i < s (i + 1))
    (Hsign : ∀ i, i ≤ n → alt_sign s i) :
    (n : ℕ∞) ≤ {t : ℝ | s 0 < t ∧ t < s n ∧ xir t = 0}.encard := by
  have H := alternation_zeros s n Hmono Hsign
  choose! z hz hspec using H
  have hle := mono_chain s n Hmono
  let f : Fin n → ℝ := fun i => z i
  have hf : Function.Injective f := by
    intro i j hij
    by_contra hne
    have key : ∀ i j : Fin n, (i : ℕ) < j → f i < f j := fun i j h =>
      calc f i < s (i + 1) := (hz i i.2).2
        _ ≤ s j := hle _ _ (by omega) j.2.le
        _ < f j := (hz j j.2).1
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
    · exact (key i j h).ne hij
    · exact (key j i h).ne hij.symm
  have hsub : range f ⊆ {t : ℝ | s 0 < t ∧ t < s n ∧ xir t = 0} := by
    rintro _ ⟨i, rfl⟩
    refine ⟨?_, ?_, (spec_Bxi_xir _).1 (hspec i i.2)⟩
    · exact lt_of_le_of_lt (hle 0 i (Nat.zero_le _) i.2.le) (hz i i.2).1
    · exact lt_of_lt_of_le (hz i i.2).2 (hle (i + 1) n (by omega) le_rfl)
  calc (n : ℕ∞) = (range f).encard := by
        rw [← image_univ, hf.encard_image, encard_univ, ENat.card_eq_coe_fintype_card,
          Fintype.card_fin]
    _ ≤ _ := encard_le_encard hsub

end TDLean.Spectral.ZeroCounting
