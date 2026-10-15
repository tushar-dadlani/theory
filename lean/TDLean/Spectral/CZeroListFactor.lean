/-
  TDLean.Spectral.CZeroListFactor

  ORACLE: spectral-theory/CZeroListFactor.v

  WHAT THE ROCQ FILE PROVES. Iterating the one-zero factorisation
  (`CZeroFactorDisk.zero_factor_disk`) over a list. `DivBy F R₂ l` says
  `F = prodfac l · G` with `G` holomorphic on `|z| < R₂` (`disk_holo`) and pointwise continuous
  (`ptcont`). `prodfac_ne0_notin`: `prodfac l z ≠ 0` for `z ∉ l`; `DivBy_nil`; `DivBy_cons`
  (one more peel needs the *current cofactor* to vanish at `w`); `DivBy_distinct`: a duplicate-
  free list of zeros of `F`, each with `|w| < (R₂ − 1)/2`, divides `F`. All 4 Rocq results and
  the 3 definitions are ported.

  TRANSCRIPTION (`DICTIONARY.md`). `is_Cderiv` is `HasDerivAt`, `Cmod` the norm, `In`/`NoDup`
  are `∈`/`List.Nodup`, `prodfac` is `JensenMultiZero.prodfac`
  (`= (l.map (z − ·)).prod`, `prodfac_eq_prod`).

  MATHLIB IDENTIFICATIONS. `disk_holo G R ↔ DifferentiableOn ℂ G (ball 0 R)`
  (`disk_holo_iff`), `ptcont G ↔ Continuous G` (`ptcont_iff`). Each peel's cofactor is
  `dslope` (`CZeroFactorDisk.zero_factor_open`, mathlib's removable singularity theorem).

  FINDINGS. All true as stated, none vacuous. The location condition `|w| < (R₂ − 1)/2` (and
  `1 < R₂`) is inherited from `zero_factor_disk` and is an artifact: `DivBy_distinct_open`
  divides `F` by any duplicate-free list of zeros lying anywhere in an open set `U` on which
  `F` is holomorphic, with the cofactor holomorphic on all of `U` and continuous. The Rocq
  remark that repeated zeros need the cofactor's vanishing is correct: `DivBy_cons` asks for
  `G w = 0`, not `F w = 0`. Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.JensenMultiZero
import TDLean.Spectral.CZeroFactorDisk

namespace TDLean.Spectral.CZeroListFactor

open Complex Set Filter Topology Metric
open TDLean.Spectral.JensenMultiZero (prodfac)
open TDLean.Spectral.CZeroFactorDisk (zero_factor_disk zero_factor_open continuous_dslope_of_zero)

/-- ORACLE: spectral-theory/CZeroListFactor.v : disk_holo. Holomorphic on `|z| < R₂`. -/
def disk_holo (G : ℂ → ℂ) (R2 : ℝ) : Prop := ∀ z, ‖z‖ < R2 → ∃ d, HasDerivAt G d z

/-- ORACLE: spectral-theory/CZeroListFactor.v : ptcont. Pointwise ε–δ continuity. -/
def ptcont (G : ℂ → ℂ) : Prop :=
  ∀ z eps, 0 < eps → ∃ del, 0 < del ∧ ∀ z', ‖z' - z‖ < del → ‖G z' - G z‖ < eps

/-- ORACLE: spectral-theory/CZeroListFactor.v : DivBy.
`F = prodfac l · G` with the cofactor `G` still disc-holomorphic and continuous. -/
def DivBy (F : ℂ → ℂ) (R2 : ℝ) (l : List ℂ) : Prop :=
  ∃ G : ℂ → ℂ, (∀ z, F z = prodfac l z * G z) ∧ disk_holo G R2 ∧ ptcont G

/-- `disk_holo` is `DifferentiableOn ℂ · (ball 0 R)`. -/
theorem disk_holo_iff (G : ℂ → ℂ) (R2 : ℝ) :
    disk_holo G R2 ↔ DifferentiableOn ℂ G (ball 0 R2) := by
  constructor
  · intro h z hz
    exact (h z (by simpa using hz)).choose_spec.differentiableAt.differentiableWithinAt
  · intro h z hz
    have hzb : z ∈ ball (0 : ℂ) R2 := by simpa using hz
    exact ⟨_, ((h z hzb).differentiableAt (isOpen_ball.mem_nhds hzb)).hasDerivAt⟩

/-- `ptcont` is `Continuous`. -/
theorem ptcont_iff (G : ℂ → ℂ) : ptcont G ↔ Continuous G := by
  rw [Metric.continuous_iff]
  simp only [ptcont, dist_eq_norm]

/-- ORACLE: spectral-theory/CZeroListFactor.v : prodfac_ne0_notin. -/
theorem prodfac_ne0_notin (l : List ℂ) (z : ℂ) (Hnin : z ∉ l) : prodfac l z ≠ 0 := by
  induction l with
  | nil => exact one_ne_zero
  | cons rho l ih =>
    simp only [List.mem_cons, not_or] at Hnin
    exact mul_ne_zero (sub_ne_zero.2 Hnin.1) (ih Hnin.2)

/-- ORACLE: spectral-theory/CZeroListFactor.v : DivBy_nil. -/
theorem DivBy_nil (F : ℂ → ℂ) (R2 : ℝ) (Hhol : disk_holo F R2) (Hptc : ptcont F) :
    DivBy F R2 [] :=
  ⟨F, fun z => by simp [prodfac], Hhol, Hptc⟩

/-- ORACLE: spectral-theory/CZeroListFactor.v : DivBy_cons.
One more peel: the current cofactor `G` (not `F`) must vanish at `w`. -/
theorem DivBy_cons (F G : ℂ → ℂ) (R2 : ℝ) (l : List ℂ) (w : ℂ) (HR2 : 1 < R2)
    (Hw : ‖w‖ < (R2 - 1) / 2) (HFG : ∀ z, F z = prodfac l z * G z) (HGhol : disk_holo G R2)
    (HGptc : ptcont G) (HGw : G w = 0) : DivBy F R2 (w :: l) := by
  obtain ⟨H, hid, hhol, hptc⟩ := zero_factor_disk G R2 w HR2 Hw HGptc HGhol HGw
  refine ⟨H, fun z => ?_, hhol, hptc⟩
  rw [HFG z, hid z, prodfac]; ring

/-- ORACLE: spectral-theory/CZeroListFactor.v : DivBy_distinct.
A duplicate-free list of zeros of `F` (each `|w| < (R₂ − 1)/2`) divides `F`. -/
theorem DivBy_distinct (F : ℂ → ℂ) (R2 : ℝ) (l : List ℂ) (HR2 : 1 < R2) (Hnd : l.Nodup)
    (Hin : ∀ w ∈ l, ‖w‖ < (R2 - 1) / 2) (Hzero : ∀ w ∈ l, F w = 0)
    (HFhol : disk_holo F R2) (HFptc : ptcont F) : DivBy F R2 l := by
  induction l with
  | nil => exact DivBy_nil F R2 HFhol HFptc
  | cons w l ih =>
    rw [List.nodup_cons] at Hnd
    obtain ⟨G, hid, hhol, hptc⟩ := ih Hnd.2 (fun r hr => Hin r (by simp [hr]))
      (fun r hr => Hzero r (by simp [hr]))
    refine DivBy_cons F G R2 l w HR2 (Hin w (by simp)) hid hhol hptc ?_
    have hp := prodfac_ne0_notin l w Hnd.1
    have h := hid w
    rw [Hzero w (by simp)] at h
    exact (mul_eq_zero.1 h.symm).resolve_left hp

/-- **Honest form.** On any open `U` where `F` is holomorphic (and `F` continuous), a
duplicate-free list of zeros of `F` in `U` divides `F`, with a cofactor holomorphic on all of
`U` and continuous. No location condition. -/
theorem DivBy_distinct_open (F : ℂ → ℂ) (U : Set ℂ) (hU : IsOpen U)
    (hF : DifferentiableOn ℂ F U) (hc : Continuous F) (l : List ℂ) (Hnd : l.Nodup)
    (Hin : ∀ w ∈ l, w ∈ U) (Hzero : ∀ w ∈ l, F w = 0) :
    ∃ G : ℂ → ℂ, (∀ z, F z = prodfac l z * G z) ∧ DifferentiableOn ℂ G U ∧ Continuous G := by
  induction l with
  | nil => exact ⟨F, fun z => by simp [prodfac], hF, hc⟩
  | cons w l ih =>
    rw [List.nodup_cons] at Hnd
    obtain ⟨G, hid, hhol, hcont⟩ := ih Hnd.2 (fun r hr => Hin r (by simp [hr]))
      (fun r hr => Hzero r (by simp [hr]))
    have hwU := Hin w (by simp)
    have hGw : G w = 0 := by
      have h := hid w
      rw [Hzero w (by simp)] at h
      exact (mul_eq_zero.1 h.symm).resolve_left (prodfac_ne0_notin l w Hnd.1)
    obtain ⟨hfac, hH⟩ := zero_factor_open hU hhol hwU hGw
    refine ⟨dslope G w, fun z => ?_, hH,
      continuous_dslope_of_zero hcont ((hhol w hwU).differentiableAt (hU.mem_nhds hwU))⟩
    rw [hid z, hfac z, prodfac]; ring

end TDLean.Spectral.CZeroListFactor
