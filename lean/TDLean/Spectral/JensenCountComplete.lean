/-
  TDLean.Spectral.JensenCountComplete

  ORACLE: spectral-theory/JensenCountComplete.v

  WHAT THE ROCQ FILE PROVES. For an abstract `F : ℂ → ℂ` (nothing about `ξ` or `ζ`):
  * `prodfac_zero_in`, `prodfac_zero_inv`: `prodfac l w = 0 ↔ w ∈ l` (the two directions);
  * `list_max_mod`: a finite list with all `|w| < b` (`b > 0`) has `r ∈ [0, b)` bounding them;
  * `jensen_count_complete`: `F` continuous, holomorphic on `|z| < R_B`, `0 < R_c`,
    `R_c + 1 < R_B`, `F 0 ≠ 0`, `|F| ≤ M` on `|z| = R_c`. Then there are a list `l` and a
    radius `R_j ∈ [R_c/8, R_c/4)` with: every `ρ ∈ l` a zero of `F`, `0 < |ρ| < R_j`; every
    zero of `F` in `|z| < R_j` in `l`; `#l ≤ ln(2M/|F 0|)/ln 3`; and for every Riemann
    witness, `#{ρ ∈ l : |ρ| ≤ R_j/2} · ln 2 ≤ (1/2π) ∫₀^{2π} ln|F(R_j e^{it})| dt − ln|F 0|`.
  All four are ported with the same statements (Rocq's `ln` is `Real.log`; all its arguments
  here are positive once `M ≥ |F|` somewhere on the circle, and the Lean statement is the
  `CPeelBound.peel_count_explicit` form already ported).

  BEYOND ROCQ.
  * `jensen_count_complete_iff`: completeness as an `↔`: for `|z| < R_j`, `F z = 0 ↔ z ∈ l`.
  * `zeros_ncard_le`: the honest counting statement with no existential radius: the set of
    zeros of `F` in `|z| < R_c/8` is finite and its `ncard` is `≤ ln(2M/|F 0|)/ln 3`.
  * `jensen_count_complete_circleAverage`: the Jensen inequality with mathlib's
    `Real.circleAverage (log ‖F‖) 0 R_j` in place of the Riemann witness.

  FINDINGS. True, not vacuous (`F = 1`: `l = []`). The header's "count" bounds the zeros of
  `F` in one small disc `|z| < R_c/8` (with multiplicity, as factored) by `ln(2M/|F 0|)/ln 3`;
  it is the classical Jensen finite-count lemma for one disc. It is not a bound on zeros of
  `ξ` or `ζ` (no such function appears). The lower bound `R_c/8 ≤ R_j` is pure bookkeeping
  (`R_j` is the midpoint of `(r_max, R_c/4)` with `r_max ≥ 0`). Axioms:
  `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.JensenCountZeros
import TDLean.Spectral.CZeroFree

namespace TDLean.Spectral.JensenCountComplete

open Complex Real Metric TDLean.Spectral.CPathIntegral TDLean.Spectral.CSegInt
  TDLean.Spectral.RiemannInt TDLean.Spectral.JensenMultiZero TDLean.Spectral.JensenCount
open TDLean.Spectral.CZeroListFactor (ptcont disk_holo ptcont_iff disk_holo_iff)

/-- ORACLE: spectral-theory/JensenCountComplete.v : prodfac_zero_in.
`prodfac l w = 0` for `w ∈ l`. -/
theorem prodfac_zero_in (l : List ℂ) (w : ℂ) (Hin : w ∈ l) : prodfac l w = 0 :=
  (CZeroFree.prodfac_eq_zero_iff l w).2 Hin

/-- ORACLE: spectral-theory/JensenCountComplete.v : prodfac_zero_inv.
`prodfac l z = 0 → z ∈ l`. -/
theorem prodfac_zero_inv (l : List ℂ) (z : ℂ) (Hz : prodfac l z = 0) : z ∈ l :=
  (CZeroFree.prodfac_eq_zero_iff l z).1 Hz

/-- ORACLE: spectral-theory/JensenCountComplete.v : list_max_mod.
All `|w| < b` on a finite list (`b > 0`): some `r ∈ [0, b)` bounds every `|w|`. -/
theorem list_max_mod (l : List ℂ) (b : ℝ) (Hb : 0 < b) (Hsm : ∀ w ∈ l, ‖w‖ < b) :
    ∃ r, (0 ≤ r ∧ r < b) ∧ ∀ w ∈ l, ‖w‖ ≤ r := by
  induction l with
  | nil => exact ⟨0, ⟨le_rfl, Hb⟩, by simp⟩
  | cons w l ih =>
    obtain ⟨r, ⟨hr0, hrb⟩, hr⟩ := ih fun x hx => Hsm x (List.mem_cons_of_mem _ hx)
    refine ⟨max ‖w‖ r, ⟨le_trans hr0 (le_max_right _ _),
      max_lt (Hsm w List.mem_cons_self) hrb⟩, fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact le_max_left _ _
    · exact le_trans (hr x hx) (le_max_right _ _)

/-- The Rocq conclusion, packaged for `F`, `M`, `R_c`, a list `l` and a radius `R_j`. -/
def CompleteCount (F : ℂ → ℂ) (Rc M : ℝ) (l : List ℂ) (Rj : ℝ) : Prop :=
  0 < Rj ∧ Rj < Rc / 4 ∧ Rc / 8 ≤ Rj ∧
    (∀ rho ∈ l, 0 < ‖rho‖ ∧ ‖rho‖ < Rj) ∧
    (∀ rho ∈ l, F rho = 0) ∧
    (∀ z, ‖z‖ < Rj → F z = 0 → z ∈ l) ∧
    (l.length : ℝ) ≤ Real.log (2 * M / ‖F 0‖) / Real.log 3 ∧
    ∀ pr : Riemann_integrable (fun t => Real.log ‖F (arc Rj t)‖) 0 (2 * π),
      (count_le (Rj / 2) l : ℝ) * Real.log 2 ≤ RiemannInt pr / (2 * π) - Real.log ‖F 0‖

/-- The core: a complete list with a zero-free cofactor on `|z| < R_c/4`. -/
theorem jensen_count_complete_core (F : ℂ → ℂ) (RB Rc M : ℝ) (HRc : 0 < Rc)
    (HRcB : Rc + 1 < RB) (HF0 : F 0 ≠ 0) (HFptc : ptcont F) (HFhol : disk_holo F RB)
    (HM : ∀ u, ‖F (arc Rc u)‖ ≤ M) :
    ∃ (l : List ℂ) (Rj : ℝ) (G : ℂ → ℂ), CompleteCount F Rc M l Rj ∧
      (∀ z, F z = prodfac l z * G z) ∧ disk_holo G RB ∧
      (∀ z, ‖z‖ < Rc / 4 → G z ≠ 0) := by
  obtain ⟨l, G, Hid, Hhol, Hptc, Hsm, Hne0⟩ :=
    CZeroFree.cofactor_zero_free F RB Rc M HRc HRcB HF0 HFptc HFhol HM
  obtain ⟨rmax, ⟨Hr0, Hrb⟩, Hr⟩ := list_max_mod l (Rc / 4) (by linarith) Hsm
  set Rj := (rmax + Rc / 4) / 2 with hRj
  have HRj0 : 0 < Rj := by rw [hRj]; linarith
  have HRjb : Rj < Rc / 4 := by rw [hRj]; linarith
  have HrRj : rmax < Rj := by rw [hRj]; linarith
  have HRjlo : Rc / 8 ≤ Rj := by rw [hRj]; linarith
  have Hzero : ∀ rho ∈ l, F rho = 0 := fun rho hin => by
    rw [Hid rho, prodfac_zero_in l rho hin, zero_mul]
  have Hin_pos : ∀ rho ∈ l, 0 < ‖rho‖ ∧ ‖rho‖ < Rj := fun rho hin => by
    refine ⟨norm_pos_iff.2 fun h => HF0 ?_, lt_of_le_of_lt (Hr rho hin) HrRj⟩
    have := Hzero rho hin; rwa [h] at this
  have Hcomplete : ∀ z, ‖z‖ < Rj → F z = 0 → z ∈ l := fun z hz hFz => by
    apply prodfac_zero_inv
    rw [Hid z] at hFz
    exact (mul_eq_zero.1 hFz).resolve_right (Hne0 z (by linarith))
  refine ⟨l, Rj, G, ⟨HRj0, HRjb, HRjlo, Hin_pos, Hzero, Hcomplete, ?_, ?_⟩, Hid, Hhol, Hne0⟩
  · exact CPeelBound.peel_count_explicit F G Rc M l HRc HF0 Hid Hptc
      (fun z hz => Hhol z (by linarith)) HM fun w hw => (Hsm w hw).le
  · intro pr
    exact JensenCountZeros.jensen_count_zeros F G (Rc / 4) Rj l HRj0 HRjb Hid Hptc
      (fun z hz => Hhol z (by linarith)) Hne0 Hin_pos pr

/-- ORACLE: spectral-theory/JensenCountComplete.v : jensen_count_complete.
`F` continuous, holomorphic on `|z| < R_B`, `0 < R_c`, `R_c + 1 < R_B`, `F 0 ≠ 0`, `|F| ≤ M` on
`|z| = R_c`: a list `l` and `R_j ∈ [R_c/8, R_c/4)` with `l` exactly listing (one direction
each) the zeros of `F` in `|z| < R_j`, all nonzero; `#l ≤ ln(2M/|F 0|)/ln 3`; and the Jensen
count `#{|ρ| ≤ R_j/2} · ln 2 ≤ RiemannInt pr/(2π) − ln|F 0|` for every witness `pr`. -/
theorem jensen_count_complete (F : ℂ → ℂ) (RB Rc M : ℝ) (HRc : 0 < Rc) (HRcB : Rc + 1 < RB)
    (HF0 : F 0 ≠ 0) (HFptc : ptcont F) (HFhol : disk_holo F RB)
    (HM : ∀ u, ‖F (arc Rc u)‖ ≤ M) :
    ∃ (l : List ℂ) (Rj : ℝ),
      0 < Rj ∧ Rj < Rc / 4 ∧ Rc / 8 ≤ Rj ∧
      (∀ rho ∈ l, 0 < ‖rho‖ ∧ ‖rho‖ < Rj) ∧
      (∀ rho ∈ l, F rho = 0) ∧
      (∀ z, ‖z‖ < Rj → F z = 0 → z ∈ l) ∧
      (l.length : ℝ) ≤ Real.log (2 * M / ‖F 0‖) / Real.log 3 ∧
      ∀ pr : Riemann_integrable (fun t => Real.log ‖F (arc Rj t)‖) 0 (2 * π),
        (count_le (Rj / 2) l : ℝ) * Real.log 2
          ≤ RiemannInt pr / (2 * π) - Real.log ‖F 0‖ := by
  obtain ⟨l, Rj, -, H, -⟩ :=
    jensen_count_complete_core F RB Rc M HRc HRcB HF0 HFptc HFhol HM
  exact ⟨l, Rj, H⟩

/-- **Beyond Rocq.** Completeness as an equivalence: for `|z| < R_j`, `F z = 0 ↔ z ∈ l`. -/
theorem jensen_count_complete_iff (F : ℂ → ℂ) (RB Rc M : ℝ) (HRc : 0 < Rc)
    (HRcB : Rc + 1 < RB) (HF0 : F 0 ≠ 0) (HFptc : ptcont F) (HFhol : disk_holo F RB)
    (HM : ∀ u, ‖F (arc Rc u)‖ ≤ M) :
    ∃ (l : List ℂ) (Rj : ℝ), CompleteCount F Rc M l Rj ∧
      ∀ z, ‖z‖ < Rj → (F z = 0 ↔ z ∈ l) := by
  obtain ⟨l, Rj, -, H, -⟩ :=
    jensen_count_complete_core F RB Rc M HRc HRcB HF0 HFptc HFhol HM
  refine ⟨l, Rj, H, fun z hz => ⟨H.2.2.2.2.2.1 z hz, H.2.2.2.2.1 z⟩⟩

/-- **Beyond Rocq: the honest count.** The zeros of `F` in `|z| < R_c/8` form a finite set
with at most `ln(2M/|F 0|)/ln 3` elements. -/
theorem zeros_ncard_le (F : ℂ → ℂ) (RB Rc M : ℝ) (HRc : 0 < Rc) (HRcB : Rc + 1 < RB)
    (HF0 : F 0 ≠ 0) (HFptc : ptcont F) (HFhol : disk_holo F RB)
    (HM : ∀ u, ‖F (arc Rc u)‖ ≤ M) :
    {z : ℂ | ‖z‖ < Rc / 8 ∧ F z = 0}.Finite ∧
      ({z : ℂ | ‖z‖ < Rc / 8 ∧ F z = 0}.ncard : ℝ)
        ≤ Real.log (2 * M / ‖F 0‖) / Real.log 3 := by
  obtain ⟨l, Rj, H⟩ := jensen_count_complete F RB Rc M HRc HRcB HF0 HFptc HFhol HM
  have hsub : {z : ℂ | ‖z‖ < Rc / 8 ∧ F z = 0} ⊆ ↑l.toFinset := fun z ⟨hz, hFz⟩ => by
    rw [Finset.mem_coe, List.mem_toFinset]
    exact H.2.2.2.2.2.1 z (lt_of_lt_of_le hz H.2.2.1) hFz
  refine ⟨l.toFinset.finite_toSet.subset hsub, le_trans ?_ H.2.2.2.2.2.2.1⟩
  have h1 := Set.ncard_le_ncard hsub l.toFinset.finite_toSet
  rw [Set.ncard_coe_finset] at h1
  exact_mod_cast h1.trans (List.toFinset_card_le l)

/-- **Beyond Rocq: mathlib's circle average.** The same list `l` and radius `R_j`, with
`#{|ρ| ≤ R_j/2} · log 2 ≤ circleAverage (log ‖F‖) 0 R_j − log ‖F 0‖`. -/
theorem jensen_count_complete_circleAverage (F : ℂ → ℂ) (RB Rc M : ℝ) (HRc : 0 < Rc)
    (HRcB : Rc + 1 < RB) (HF0 : F 0 ≠ 0) (HFptc : ptcont F) (HFhol : disk_holo F RB)
    (HM : ∀ u, ‖F (arc Rc u)‖ ≤ M) :
    ∃ (l : List ℂ) (Rj : ℝ), CompleteCount F Rc M l Rj ∧
      (count_le (Rj / 2) l : ℝ) * Real.log 2
        ≤ Real.circleAverage (fun z => Real.log ‖F z‖) 0 Rj - Real.log ‖F 0‖ := by
  obtain ⟨l, Rj, G, H, Hid, Hhol, Hne0⟩ :=
    jensen_count_complete_core F RB Rc M HRc HRcB HF0 HFptc HFhol HM
  refine ⟨l, Rj, H, JensenCountZeros.jensen_count_zeros_half l Hid ?_ ?_ H.1 H.2.1 H.2.2.2.1⟩
  · exact ((disk_holo_iff G RB).1 Hhol).mono (ball_subset_ball (by linarith))
  · intro z hz
    exact Hne0 z (by simpa using hz)

end TDLean.Spectral.JensenCountComplete
