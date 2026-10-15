/-
  TDLean.Spectral.XiPeelComplete

  ORACLE: spectral-theory/XiPeelComplete.v

  WHAT THE ROCQ FILE PROVES. `CZeroFree.cofactor_zero_free` applied to `F = XiC`
  (`= TDLean.FE.xi`, Riemann's `ξ`), its four hypotheses discharged by `XiZeroCount`:
  * `XiC_C0_ne0`: `ξ(0) ≠ 0`;
  * `xi_peel_complete_raw` (radius `R_r/4`) and `xi_peel_complete` (radius `R`, via `R_r = 4R`):
    for `R > 0` a list `l` and `G` with `ξ = prodfac l · G`, `G` continuous and holomorphic on
    `|z| < 4R + 2`, every `ρ ∈ l` with `|ρ| < R`, and `G ≠ 0` on `|z| < R`;
  * `xi_zeros_caught`: the same with: every zero of `ξ` in `|z| < R` is in `l`.
  All 4 Rocq results are ported with the same statements (`Cmul` is `*`, `C0` is `0`).

  WHAT IT SAYS ABOUT THE ZEROS OF `ξ`. Only: for each radius, the zeros in `|z| < R` are
  finitely many and are listed (with multiplicity as factored) by a list depending on `R`.
  Nothing about where they lie, how many there are, or `Re ρ = ½`. In particular the list may
  be empty for small `R` (Rocq proves no zero exists); the count bounds are `XiZeroCount`'s.

  BEYOND ROCQ.
  * `xi_zeros_caught_iff`: in `|z| < R` the zeros of `ξ` are EXACTLY the members of `l`, and
    every member of `l` is a zero of `ξ` (`xi_peel_list_zeros`), with `0 ≤ Re ρ ≤ 1`.
  * `xi_peel_entire`: the cofactor `G` is entire (`Differentiable ℂ G`): outside the disc
    `prodfac l` has no zero and `G = ξ / prodfac l` (the header's "correction" note, proved).
  * `xi_zeros_eq_list`: `{z : |z| < R, ξ z = 0} = l.toFinset`; `xi_peel_ge_six`: for `R ≥ 27`
    the list has `6 ≤ #l` (the six kernel-checked zeros of `XiZeroCount.xi_six_zeros`).

  FINDINGS. True, not vacuous, and correctly named only in the per-radius sense its header
  states: it is not the uniform enumeration `ZeroEnum`. Axioms: `[propext, Classical.choice,
  Quot.sound]` (Rocq: `classic`).
-/
import TDLean.Spectral.ComplexField
import TDLean.Spectral.Cmodulus
import TDLean.Spectral.Holomorphic
import TDLean.Spectral.CDeriv
import TDLean.Spectral.JensenMultiZero
import TDLean.Spectral.CZeroListFactor
import TDLean.Spectral.JensenCountComplete
import TDLean.Spectral.CZeroFree
import TDLean.Spectral.RiemannXiEntire
import TDLean.Spectral.XiZeroCount

namespace TDLean.Spectral.XiPeelComplete

open Complex Metric Filter Topology
open TDLean.Spectral.JensenMultiZero (prodfac)
open TDLean.Spectral.CZeroListFactor (ptcont disk_holo)
open TDLean.Spectral.RiemannXiEntire (XiC differentiable_XiC)
open TDLean.Spectral.XiZeroCount (XiM XiC_ptcont XiC_disk_holo XiC_circle_bound Cmod_XiC_C0)

/-- ORACLE: spectral-theory/XiPeelComplete.v : XiC_C0_ne0. `ξ(0) ≠ 0`. -/
theorem XiC_C0_ne0 : XiC 0 ≠ 0 := fun h => by
  have := Cmod_XiC_C0
  rw [h, norm_zero] at this
  norm_num at this

/-- ORACLE: spectral-theory/XiPeelComplete.v : xi_peel_complete_raw.
For `R_r > 0`: `ξ = prodfac l · G`, `G` regular on `|z| < R_r + 2`, `|ρ| < R_r/4` on `l`,
`G ≠ 0` on `|z| < R_r/4`. -/
theorem xi_peel_complete_raw (Rr : ℝ) (HRr : 0 < Rr) :
    ∃ (l : List ℂ) (G : ℂ → ℂ), (∀ z, XiC z = prodfac l z * G z) ∧
      disk_holo G (Rr + 2) ∧ ptcont G ∧ (∀ w ∈ l, ‖w‖ < Rr / 4) ∧
      (∀ z, ‖z‖ < Rr / 4 → G z ≠ 0) :=
  CZeroFree.cofactor_zero_free XiC (Rr + 2) Rr (XiM Rr) HRr (by linarith) XiC_C0_ne0
    XiC_ptcont (XiC_disk_holo (Rr + 2)) (XiC_circle_bound Rr HRr)

/-- ORACLE: spectral-theory/XiPeelComplete.v : xi_peel_complete.
For `R > 0`: `ξ = prodfac l · G`, `G` regular on `|z| < 4R + 2`, `|ρ| < R` on `l`,
`G ≠ 0` on `|z| < R`. -/
theorem xi_peel_complete (R : ℝ) (HR : 0 < R) :
    ∃ (l : List ℂ) (G : ℂ → ℂ), (∀ z, XiC z = prodfac l z * G z) ∧
      disk_holo G (4 * R + 2) ∧ ptcont G ∧ (∀ w ∈ l, ‖w‖ < R) ∧
      (∀ z, ‖z‖ < R → G z ≠ 0) := by
  obtain ⟨l, G, Hid, Hhol, Hptc, Hsm, Hne0⟩ := xi_peel_complete_raw (4 * R) (by linarith)
  rw [show 4 * R / 4 = R by ring] at Hsm Hne0
  exact ⟨l, G, Hid, Hhol, Hptc, Hsm, Hne0⟩

/-- ORACLE: spectral-theory/XiPeelComplete.v : xi_zeros_caught.
As `xi_peel_complete`, and every zero of `ξ` in `|z| < R` is in `l`. -/
theorem xi_zeros_caught (R : ℝ) (HR : 0 < R) :
    ∃ (l : List ℂ) (G : ℂ → ℂ), (∀ z, XiC z = prodfac l z * G z) ∧ ptcont G ∧
      (∀ w ∈ l, ‖w‖ < R) ∧ (∀ z, ‖z‖ < R → G z ≠ 0) ∧
      (∀ z, ‖z‖ < R → XiC z = 0 → z ∈ l) := by
  obtain ⟨l, G, Hid, -, Hptc, Hsm, Hne0⟩ := xi_peel_complete R HR
  refine ⟨l, G, Hid, Hptc, Hsm, Hne0, fun z Hz Hzero => ?_⟩
  rw [Hid z, mul_eq_zero] at Hzero
  exact (CZeroFree.prodfac_eq_zero_iff l z).1 (Hzero.resolve_right (Hne0 z Hz))

/-! ## Beyond Rocq -/

/-- `prodfac l` is entire. -/
theorem prodfac_differentiable (l : List ℂ) : Differentiable ℂ (prodfac l) := by
  induction l with
  | nil =>
    have : prodfac [] = fun _ => (1 : ℂ) := funext fun _ => rfl
    rw [this]; exact differentiable_const 1
  | cons ρ l ih =>
    have : prodfac (ρ :: l) = fun z => (z - ρ) * prodfac l z := funext fun _ => rfl
    rw [this]; exact (differentiable_id.sub_const ρ).mul ih

/-- Every member of a peel list of `ξ` is a zero of `ξ`. -/
theorem xi_peel_list_zeros (l : List ℂ) (G : ℂ → ℂ) (Hid : ∀ z, XiC z = prodfac l z * G z)
    (w : ℂ) (hw : w ∈ l) : XiC w = 0 ∧ 0 ≤ w.re ∧ w.re ≤ 1 := by
  have h : XiC w = 0 := by rw [Hid w, (CZeroFree.prodfac_eq_zero_iff l w).2 hw, zero_mul]
  exact ⟨h, RiemannXiEntire.XiC_zeros_in_strip h⟩

/-- **Exact zero set per radius.** `ξ = prodfac l · G` with `G` continuous and nowhere zero on
`|z| < R`, all `|ρ| < R`, and in `|z| < R`: `ξ z = 0 ↔ z ∈ l`. -/
theorem xi_zeros_caught_iff (R : ℝ) (HR : 0 < R) :
    ∃ (l : List ℂ) (G : ℂ → ℂ), (∀ z, XiC z = prodfac l z * G z) ∧ ptcont G ∧
      (∀ w ∈ l, ‖w‖ < R) ∧ (∀ z, ‖z‖ < R → G z ≠ 0) ∧
      (∀ z, ‖z‖ < R → (XiC z = 0 ↔ z ∈ l)) := by
  obtain ⟨l, G, Hid, Hptc, Hsm, Hne0, Hcaught⟩ := xi_zeros_caught R HR
  exact ⟨l, G, Hid, Hptc, Hsm, Hne0, fun z hz =>
    ⟨Hcaught z hz, fun hzl => (xi_peel_list_zeros l G Hid z hzl).1⟩⟩

/-- **The cofactor is entire.** For `R > 0`: `ξ = prodfac l · G` with `G` entire, `|ρ| < R`
on `l`, `G ≠ 0` on `|z| < R`, and the zeros of `ξ` in `|z| < R` exactly the members of `l`. -/
theorem xi_peel_entire (R : ℝ) (HR : 0 < R) :
    ∃ (l : List ℂ) (G : ℂ → ℂ), (∀ z, XiC z = prodfac l z * G z) ∧ Differentiable ℂ G ∧
      (∀ w ∈ l, ‖w‖ < R) ∧ (∀ z, ‖z‖ < R → G z ≠ 0) ∧
      (∀ z, ‖z‖ < R → (XiC z = 0 ↔ z ∈ l)) := by
  obtain ⟨l, G, Hid, Hhol, -, Hsm, Hne0⟩ := xi_peel_complete R HR
  refine ⟨l, G, Hid, fun z => ?_, Hsm, Hne0, fun z hz =>
    ⟨fun h0 => ?_, fun hzl => (xi_peel_list_zeros l G Hid z hzl).1⟩⟩
  · by_cases hz : ‖z‖ < 4 * R + 2
    · obtain ⟨d, hd⟩ := Hhol z hz
      exact hd.differentiableAt
    · have hz' : R < ‖z‖ := by push_neg at hz; linarith
      have hp : ∀ y, R < ‖y‖ → prodfac l y ≠ 0 := fun y hy h =>
        absurd (Hsm y ((CZeroFree.prodfac_eq_zero_iff l y).1 h)) (not_lt.2 hy.le)
      have hU : ∀ᶠ y in 𝓝 z, R < ‖y‖ :=
        (isOpen_lt continuous_const continuous_norm).mem_nhds hz'
      have heq : G =ᶠ[𝓝 z] fun y => XiC y / prodfac l y := hU.mono fun y hy => by
        change G y = XiC y / prodfac l y
        rw [Hid y, mul_div_cancel_left₀ _ (hp y hy)]
      exact ((differentiable_XiC z).div (prodfac_differentiable l z)
        (hp z hz')).congr_of_eventuallyEq heq
  · rw [Hid z, mul_eq_zero] at h0
    exact (CZeroFree.prodfac_eq_zero_iff l z).1 (h0.resolve_right (Hne0 z hz))

/-- The zero set of `ξ` in `|z| < R` is the (finite) set of members of the peel list. -/
theorem xi_zeros_eq_list (R : ℝ) (HR : 0 < R) :
    ∃ l : List ℂ, (∀ w ∈ l, ‖w‖ < R) ∧
      {z : ℂ | ‖z‖ < R ∧ XiC z = 0} = (l.toFinset : Set ℂ) := by
  obtain ⟨l, G, Hid, -, Hsm, -, Hiff⟩ := xi_zeros_caught_iff R HR
  refine ⟨l, Hsm, Set.ext fun z => ?_⟩
  simp only [Set.mem_setOf_eq, Finset.mem_coe, List.mem_toFinset]
  exact ⟨fun h => (Hiff z h.1).1 h.2, fun h => ⟨Hsm z h, (xi_peel_list_zeros l G Hid z h).1⟩⟩

/-- **Not empty for `R ≥ 27`.** The peel list contains the six kernel-checked zeros
`½ ± itₖ` (`XiZeroCount.xi_six_zeros`), so `6 ≤ #l`. -/
theorem xi_peel_ge_six (R : ℝ) (HR : 27 ≤ R) :
    ∃ (l : List ℂ) (G : ℂ → ℂ), (∀ z, XiC z = prodfac l z * G z) ∧ Differentiable ℂ G ∧
      (∀ w ∈ l, ‖w‖ < R) ∧ (∀ z, ‖z‖ < R → G z ≠ 0) ∧ 6 ≤ l.length := by
  obtain ⟨l, G, Hid, Hent, Hsm, Hne0, Hiff⟩ := xi_peel_entire R (by linarith)
  obtain ⟨l6, hlen, hnd, h6⟩ := XiZeroCount.xi_six_zeros
  refine ⟨l, G, Hid, Hent, Hsm, Hne0, ?_⟩
  have hsub : l6 ⊆ l := fun z hz =>
    (Hiff z (by linarith [(h6 z hz).1])).1 (h6 z hz).2
  rw [← hlen]
  exact (hnd.subperm hsub).length_le

end TDLean.Spectral.XiPeelComplete
