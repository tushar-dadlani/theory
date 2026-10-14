/-
  TDLean.Spectral.CStripBound

  ORACLE: spectral-theory/CStripBound.v

  WHAT IS PROVED. All twelve Rocq results. `strip_bounded`: if `F : ℂ → ℂ` is (ε-δ)
  continuous at every point, then for every `Rb > 0` there are `δ > 0` and `M` with
  `‖F s‖ ≤ M` whenever `|Re s| < δ` and `|Im s| ≤ Rb` (a thin strip around a compact piece
  of the imaginary axis). The Rocq route is transcribed: `Sbox t z` says the box of
  half-width `z ≤ 1` at height `t` carries the bound `M0 + 1`; `dels t` is the least upper
  bound of such `z` (`dels_lub`, `dels_pos`), `dels t / 2` still works (`Sbox_half`), the
  intervals of radius `dels ts / 2` about `ts ∈ [-Rb, Rb]` form an open cover of
  `[-Rb, Rb]` (`sffam_cover_open`), and a finite subcover gives one radius
  (`strip_bounded_aux`). The base bound `M0` on the segment comes from `Ccont_vert` and
  `CContBounded.Ccont_bounded`.

  MATHLIB IDENTIFICATIONS. Rocq's `completeness`/`is_lub` is `sSup`/`IsLUB` on `ℝ`
  (`Real.sSup` via `isLUB_csSup`); Rocq's `compact_P3` (Heine–Borel for `[a, b]`) is
  `isCompact_Icc.elim_finite_subcover`; `disc ts r t` is `|t - ts| < r`. The pointwise ε-δ
  hypothesis is `Continuous F` (`CPtcontPath.ptcont_hyp_iff`), and the theorem is then an
  instance of the boundedness of a continuous function on the compact rectangle
  `[-1, 1] × [-Rb, Rb]` (`strip_bounded_of_continuous`, via
  `IsCompact.exists_bound_of_continuousOn`).

  FINDINGS. True as stated. The hypothesis `CcontC F` of `strip_bounded` is redundant: it
  follows from the ε-δ hypothesis (`strip_bounded_of_continuous` uses only continuity), and
  then any `δ`, e.g. `δ = 1`, works. Rocq's `Sbox`/`dels` are a choice-free route to a
  uniform radius; over mathlib compactness gives it directly. Axioms: the standard three.
-/
import TDLean.Spectral.CContBounded
import TDLean.Spectral.CSegInt
import TDLean.Spectral.CPtcontPath
import Mathlib.Topology.MetricSpace.ProperSpace

namespace TDLean.Spectral.CStripBound

open Complex Set TDLean.Spectral.CIntegral2 TDLean.Spectral.CSegInt

/-- ORACLE: spectral-theory/CStripBound.v : Ccont_vert. -/
theorem Ccont_vert (F : ℂ → ℂ) (Fcc : CcontC F) : Continuous fun u : ℝ => F ⟨0, u⟩ := by
  have h := Fcc (fun u : ℝ => (⟨0, u⟩ : ℂ)) ((Ccont_iff _).2 (by
    have : (fun u : ℝ => (⟨0, u⟩ : ℂ)) = fun u : ℝ => (u : ℂ) * I := by
      funext u; apply Complex.ext <;> simp
    rw [this]; fun_prop))
  exact (Ccont_iff _).1 h

section StripBound

variable (F : ℂ → ℂ) (Rb M0 : ℝ)

/-- ORACLE: spectral-theory/CStripBound.v : Sbox. The box of half-width `z` at height `t`
    carries the bound `M0 + 1`. -/
def Sbox (t z : ℝ) : Prop :=
  (0 < z ∧ z ≤ 1) ∧
    (|t| ≤ Rb → ∀ s : ℂ, |s.im - t| < z → |s.re| < z → ‖F s‖ ≤ M0 + 1)

/-- ORACLE: spectral-theory/CStripBound.v : Sbox_bound. -/
theorem Sbox_bound (t : ℝ) : BddAbove {z | Sbox F Rb M0 t z} :=
  ⟨1, fun _ hz => hz.1.2⟩

/-- ORACLE: spectral-theory/CStripBound.v : Sbox_ne. -/
theorem Sbox_ne (Fptc : ∀ (z : ℂ) (eps : ℝ), 0 < eps → ∃ del, 0 < del ∧
      ∀ w, ‖w - z‖ < del → ‖F w - F z‖ < eps)
    (HM0 : ∀ u, -Rb ≤ u ∧ u ≤ Rb → ‖F ⟨0, u⟩‖ ≤ M0) (t : ℝ) :
    ∃ z, Sbox F Rb M0 t z := by
  obtain ⟨d, hd, hc⟩ := Fptc ⟨0, t⟩ 1 one_pos
  refine ⟨min (d / 2) 1, ⟨lt_min (by linarith) one_pos, min_le_right _ _⟩, ?_⟩
  intro ht s him hre
  have hm := min_le_left (d / 2) 1
  have hs : ‖s - ⟨0, t⟩‖ < d := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    simp only [sub_re, sub_im]
    simp only [sub_zero]
    linarith
  have h1 := hc s hs
  have hbase : ‖F ⟨0, t⟩‖ ≤ M0 := HM0 t (abs_le.1 ht)
  calc ‖F s‖ = ‖F ⟨0, t⟩ + (F s - F ⟨0, t⟩)‖ := by ring_nf
    _ ≤ ‖F ⟨0, t⟩‖ + ‖F s - F ⟨0, t⟩‖ := norm_add_le _ _
    _ ≤ M0 + 1 := by linarith

/-- ORACLE: spectral-theory/CStripBound.v : dels. The least upper bound of the good radii. -/
noncomputable def dels (t : ℝ) : ℝ := sSup {z | Sbox F Rb M0 t z}

variable {F Rb M0}
variable (Fptc : ∀ (z : ℂ) (eps : ℝ), 0 < eps → ∃ del, 0 < del ∧
      ∀ w, ‖w - z‖ < del → ‖F w - F z‖ < eps)
    (HM0 : ∀ u, -Rb ≤ u ∧ u ≤ Rb → ‖F ⟨0, u⟩‖ ≤ M0)

include Fptc HM0 in
/-- ORACLE: spectral-theory/CStripBound.v : dels_lub. -/
theorem dels_lub (t : ℝ) : IsLUB {z | Sbox F Rb M0 t z} (dels F Rb M0 t) :=
  isLUB_csSup (Sbox_ne F Rb M0 Fptc HM0 t) (Sbox_bound F Rb M0 t)

include Fptc HM0 in
/-- ORACLE: spectral-theory/CStripBound.v : dels_pos. -/
theorem dels_pos (t : ℝ) : 0 < dels F Rb M0 t := by
  obtain ⟨z, hz⟩ := Sbox_ne F Rb M0 Fptc HM0 t
  exact hz.1.1.trans_le ((dels_lub Fptc HM0 t).1 hz)

include Fptc HM0 in
/-- ORACLE: spectral-theory/CStripBound.v : halfdels_pos. -/
theorem halfdels_pos (t : ℝ) : 0 < dels F Rb M0 t / 2 := by
  have := dels_pos Fptc HM0 t; linarith

omit Fptc HM0 in
/-- ORACLE: spectral-theory/CStripBound.v : Sbox_down. -/
theorem Sbox_down (t z z' : ℝ) (h : Sbox F Rb M0 t z) (hz' : 0 < z') (hle : z' ≤ z) :
    Sbox F Rb M0 t z' := by
  refine ⟨⟨hz', hle.trans h.1.2⟩, fun ht s him hre => h.2 ht s ?_ ?_⟩ <;> linarith

include Fptc HM0 in
/-- ORACLE: spectral-theory/CStripBound.v : Sbox_half. -/
theorem Sbox_half (t : ℝ) : Sbox F Rb M0 t (dels F Rb M0 t / 2) := by
  have hpos := dels_pos Fptc HM0 t
  obtain ⟨z, hz, hlt⟩ := exists_lt_of_lt_csSup (Sbox_ne F Rb M0 Fptc HM0 t)
    (show dels F Rb M0 t / 2 < dels F Rb M0 t by linarith)
  exact Sbox_down t z _ hz (by linarith) hlt.le

/-- ORACLE: spectral-theory/CStripBound.v : sfam. `t` lies within `dels ts / 2` of a centre
    `ts ∈ [-Rb, Rb]`. -/
def sfam (F : ℂ → ℂ) (Rb M0 : ℝ) (ts t : ℝ) : Prop :=
  (-Rb ≤ ts ∧ ts ≤ Rb) ∧ |t - ts| < dels F Rb M0 ts / 2

omit Fptc HM0 in
/-- ORACLE: spectral-theory/CStripBound.v : sfam_cond. -/
theorem sfam_cond (ts : ℝ) (h : ∃ t, sfam F Rb M0 ts t) : -Rb ≤ ts ∧ ts ≤ Rb :=
  let ⟨_, ht⟩ := h; ht.1

include Fptc HM0 in
/-- ORACLE: spectral-theory/CStripBound.v : sffam_cover_open.
    The family `{sfam ts}` covers `[-Rb, Rb]` and consists of open sets. -/
theorem sffam_cover_open :
    (∀ t, -Rb ≤ t ∧ t ≤ Rb → ∃ ts, sfam F Rb M0 ts t) ∧ ∀ ts, IsOpen {t | sfam F Rb M0 ts t} := by
  refine ⟨fun t ht => ⟨t, ht, by simpa using halfdels_pos Fptc HM0 t⟩, fun ts => ?_⟩
  by_cases hin : -Rb ≤ ts ∧ ts ≤ Rb
  · have : {t | sfam F Rb M0 ts t} = Metric.ball ts (dels F Rb M0 ts / 2) := by
      ext t; simp [sfam, hin, Real.dist_eq]
    rw [this]; exact Metric.isOpen_ball
  · have : {t | sfam F Rb M0 ts t} = ∅ := by
      ext t; simp only [sfam, mem_setOf_eq, mem_empty_iff_false, iff_false]
      exact fun h => hin h.1
    rw [this]; exact isOpen_empty

include Fptc HM0 in
/-- ORACLE: spectral-theory/CStripBound.v : strip_bounded_aux.
    One radius `δ` along the whole segment: `|Re s| < δ`, `|Im s| ≤ Rb ⟹ ‖F s‖ ≤ M0 + 1`. -/
theorem strip_bounded_aux : ∃ del, 0 < del ∧
    ∀ s : ℂ, |s.re| < del → |s.im| ≤ Rb → ‖F s‖ ≤ M0 + 1 := by
  obtain ⟨hcov, hopen⟩ := sffam_cover_open Fptc HM0
  obtain ⟨T, hT⟩ := isCompact_Icc.elim_finite_subcover (fun ts => {t | sfam F Rb M0 ts t})
    hopen (fun t ht => by
      obtain ⟨ts, h⟩ := hcov t ht
      exact mem_iUnion.2 ⟨ts, h⟩)
  classical
  let del : ℝ := if h : T.Nonempty then T.inf' h (fun ts => dels F Rb M0 ts / 2) else 1
  have hdpos : 0 < del := by
    by_cases h : T.Nonempty
    · simp only [del, dif_pos h]
      exact (Finset.lt_inf'_iff h).2 fun ts _ => halfdels_pos Fptc HM0 ts
    · simp only [del, dif_neg h]; exact one_pos
  have hdle : ∀ ts ∈ T, del ≤ dels F Rb M0 ts / 2 := by
    intro ts hts
    have h : T.Nonempty := ⟨ts, hts⟩
    simp only [del, dif_pos h]
    exact Finset.inf'_le _ hts
  refine ⟨del, hdpos, fun s hre him => ?_⟩
  have ht : s.im ∈ Icc (-Rb) Rb := abs_le.1 him
  obtain ⟨ts, hts, hsf⟩ := mem_iUnion₂.1 (hT ht)
  have hbox := (Sbox_half Fptc HM0 ts).2
  exact hbox (abs_le.2 hsf.1) s hsf.2 (hre.trans_le (hdle ts hts))

end StripBound

/-- ORACLE: spectral-theory/CStripBound.v : strip_bounded.
    Pointwise continuity gives one radius and one bound along `{Re z = 0, |Im z| ≤ Rb}`. -/
theorem strip_bounded (F : ℂ → ℂ)
    (Fptc : ∀ (z : ℂ) (eps : ℝ), 0 < eps → ∃ del, 0 < del ∧
      ∀ w, ‖w - z‖ < del → ‖F w - F z‖ < eps)
    (Fcc : CcontC F) (Rb : ℝ) (HRb : 0 < Rb) :
    ∃ del M, 0 < del ∧ ∀ s : ℂ, |s.re| < del → |s.im| ≤ Rb → ‖F s‖ ≤ M := by
  obtain ⟨M0, HM0⟩ := CContBounded.Ccont_bounded (Ccont_vert F Fcc) (-Rb) Rb (by linarith)
  obtain ⟨del, hdel, hb⟩ := strip_bounded_aux Fptc HM0
  exact ⟨del, M0 + 1, hdel, hb⟩

/-- mathlib form, and the finding that `CcontC F` is redundant: a continuous `F` is bounded
    on the closed rectangle `[-1, 1] × [-Rb, Rb]`, so `δ = 1` works. -/
theorem strip_bounded_of_continuous (F : ℂ → ℂ) (hF : Continuous F) (Rb : ℝ) :
    ∃ M, ∀ s : ℂ, |s.re| < 1 → |s.im| ≤ Rb → ‖F s‖ ≤ M := by
  have hK : IsCompact (Complex.re ⁻¹' Icc (-1) 1 ∩ Complex.im ⁻¹' Icc (-Rb) Rb) := by
    refine Metric.isCompact_of_isClosed_isBounded
      ((isClosed_Icc.preimage continuous_re).inter (isClosed_Icc.preimage continuous_im)) ?_
    refine isBounded_iff_forall_norm_le.2 ⟨1 + |Rb|, fun s hs => ?_⟩
    have h1 : |s.re| ≤ 1 := abs_le.2 hs.1
    have hi : -Rb ≤ s.im ∧ s.im ≤ Rb := hs.2
    have h2 : |s.im| ≤ |Rb| := abs_le.2 ⟨by linarith [le_abs_self Rb, hi.1],
      by linarith [le_abs_self Rb, hi.2]⟩
    linarith [Complex.norm_le_abs_re_add_abs_im s]
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hF.continuousOn
  exact ⟨M, fun s hre him => hM s ⟨abs_le.1 hre.le, abs_le.1 him⟩⟩

/-- `strip_bounded` from continuity alone (no `CcontC` hypothesis). -/
theorem strip_bounded' (F : ℂ → ℂ)
    (Fptc : ∀ (z : ℂ) (eps : ℝ), 0 < eps → ∃ del, 0 < del ∧
      ∀ w, ‖w - z‖ < del → ‖F w - F z‖ < eps) (Rb : ℝ) :
    ∃ del M, 0 < del ∧ ∀ s : ℂ, |s.re| < del → |s.im| ≤ Rb → ‖F s‖ ≤ M := by
  have hF : Continuous F := continuous_iff_continuousAt.2 fun z =>
    (CPtcontPath.ptcont_hyp_iff F z).1 (Fptc z)
  obtain ⟨M, hM⟩ := strip_bounded_of_continuous F hF Rb
  exact ⟨1, M, one_pos, hM⟩

end TDLean.Spectral.CStripBound
