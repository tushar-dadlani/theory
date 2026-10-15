/-
  TDLean.Spectral.CFiniteCancel

  ORACLE: spectral-theory/CFiniteCancel.v

  What the Rocq file proves. Cancelling a polynomial factor between continuous functions:
  `prodfac l · A = prodfac l · B` pointwise with `A`, `B` (ε–δ) continuous forces `A = B`
  everywhere, including at the points of `l` (`prodfac_cancel`). Route: off `l` the factor is
  nonzero (`CZeroListFactor.prodfac_ne0_notin`); around any `w` a finite list leaves a
  punctured ball free (`sep_exists`, with `Cmod_pos_ne`); two continuous functions agreeing
  off a finite list agree everywhere (`ptcont_eq_off_finite`, approaching along the real
  axis).

  Transcription. `C`, `Cmod`, `Cminus`, `In` are `ℂ`, `‖·‖`, `-`, `∈`; `ptcont` is
  `CZeroListFactor.ptcont` (`↔ Continuous`, `ptcont_iff`); `prodfac` is
  `JensenMultiZero.prodfac` (`= (l.map (z − ·)).prod`).

  mathlib identifications (beyond Rocq). `ptcont_eq_off_finite` is `Continuous.ext_on` for the
  dense set `{z | z ∉ l}` (`Set.Countable.dense_compl`); the honest generalisation
  `eq_of_eqOn_compl_countable` lets the exceptional set be any countable set, and
  `prodfac_cancel_continuous` is `prodfac_cancel` over mathlib's `Continuous`.

  Findings. All true as stated, none vacuous.

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CZeroListFactor
import Mathlib.Topology.Algebra.Module.Cardinality

namespace TDLean.Spectral.CFiniteCancel

open Set
open TDLean.Spectral.JensenMultiZero (prodfac)
open TDLean.Spectral.CZeroListFactor (ptcont ptcont_iff prodfac_ne0_notin)

/-- ORACLE: spectral-theory/CFiniteCancel.v : Cmod_pos_ne. -/
theorem Cmod_pos_ne (a b : ℂ) (h : a ≠ b) : 0 < ‖a - b‖ :=
  norm_pos_iff.2 (sub_ne_zero.2 h)

/-- ORACLE: spectral-theory/CFiniteCancel.v : sep_exists.
A finite list leaves a punctured ball round any `w` free. -/
theorem sep_exists (l : List ℂ) (w : ℂ) :
    ∃ d, 0 < d ∧ ∀ x, x ∈ l → x ≠ w → d ≤ ‖x - w‖ := by
  induction l with
  | nil => exact ⟨1, one_pos, fun _ hx => absurd hx List.not_mem_nil⟩
  | cons x l ih =>
    obtain ⟨d', hd', hb'⟩ := ih
    by_cases hxw : x = w
    · refine ⟨d', hd', fun y hy hyw => ?_⟩
      rcases List.mem_cons.1 hy with rfl | hy
      · exact absurd hxw hyw
      · exact hb' y hy hyw
    · refine ⟨min d' ‖x - w‖, lt_min hd' (Cmod_pos_ne x w hxw), fun y hy hyw => ?_⟩
      rcases List.mem_cons.1 hy with rfl | hy
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hb' y hy hyw)

/-- Beyond Rocq: continuous functions agreeing off a countable set agree everywhere. -/
theorem eq_of_eqOn_compl_countable {s : Set ℂ} (hs : s.Countable) {A B : ℂ → ℂ}
    (hA : Continuous A) (hB : Continuous B) (Hoff : ∀ z, z ∉ s → A z = B z) : A = B :=
  hA.ext_on (hs.dense_compl ℂ) hB fun z hz => Hoff z hz

/-- ORACLE: spectral-theory/CFiniteCancel.v : ptcont_eq_off_finite.
Continuous functions agreeing off a finite list agree everywhere. -/
theorem ptcont_eq_off_finite (l : List ℂ) (A B : ℂ → ℂ) (HA : ptcont A) (HB : ptcont B)
    (Hoff : ∀ z, z ∉ l → A z = B z) (w : ℂ) : A w = B w :=
  congrFun (eq_of_eqOn_compl_countable (s := {z | z ∈ l}) (List.finite_toSet l).countable
    ((ptcont_iff A).1 HA) ((ptcont_iff B).1 HB) Hoff) w

/-- ORACLE: spectral-theory/CFiniteCancel.v : prodfac_cancel.
`prodfac l · A = prodfac l · B` with `A`, `B` continuous forces `A = B` everywhere. -/
theorem prodfac_cancel (l : List ℂ) (A B : ℂ → ℂ) (HA : ptcont A) (HB : ptcont B)
    (Hid : ∀ z, prodfac l z * A z = prodfac l z * B z) (z : ℂ) : A z = B z :=
  ptcont_eq_off_finite l A B HA HB
    (fun z hz => mul_left_cancel₀ (prodfac_ne0_notin l z hz) (Hid z)) z

/-- Beyond Rocq: `prodfac_cancel` over mathlib's `Continuous`, as a function equality. -/
theorem prodfac_cancel_continuous (l : List ℂ) {A B : ℂ → ℂ} (hA : Continuous A)
    (hB : Continuous B) (Hid : ∀ z, prodfac l z * A z = prodfac l z * B z) : A = B :=
  funext (prodfac_cancel l A B ((ptcont_iff A).2 hA) ((ptcont_iff B).2 hB) Hid)

end TDLean.Spectral.CFiniteCancel
