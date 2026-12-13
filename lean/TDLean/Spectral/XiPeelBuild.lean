/-
  TDLean.Spectral.XiPeelBuild

  ORACLE: spectral-theory/XiPeelBuild.v

  WHAT THE ROCQ FILE PROVES.
  * `Peels F l`: `F = prodfac l · G` with `G` continuous and holomorphic on every disc
    (`XiPeel` with the base function freed from `ξ`); `XiPeel_Peels`;
  * `cof_entire_gen`: a cofactor holomorphic on a disc containing the peeled points is entire;
  * `Peels_app`;
  * `peel_one_more`: `XiPeel l`, `ξ w = 0`, `w ∉ l` ⟹ `XiPeel (l ++ [w])`;
  * `prodfac_perm`, `XiPeel_perm`, `distinct_zeros_peel` (every duplicate-free list of zeros is
    a peel list);
  * `MultTransfers` (definition: the full multiplicity of `w ∉ l` survives in the cofactor of
    `l`), and `MultTransfers_at_one` (its multiplicity-one case).
  All 9 results and the 2 definitions are ported with their names. `MultTransfers` is PROVED
  in `XiMultTransfer.MultTransfers_holds`.

  FINDINGS. All true as stated, none vacuous. Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.XiMultiplicity

namespace TDLean.Spectral.XiPeelBuild

open Classical Filter Topology
open TDLean.Spectral.CZeroListFactor (ptcont disk_holo ptcont_iff prodfac_ne0_notin)
open TDLean.Spectral.JensenMultiZero (prodfac)
open TDLean.Spectral.RiemannXiEntire (XiC differentiable_XiC)
open TDLean.Spectral.XiZeroDensity (XiPeel XiPeel_iff differentiable_prodfac)
open TDLean.Spectral.XiCountData (XiPeel_nil)
open TDLean.Spectral.XiMultiplicity (Mult peel_one_entire)

/-! ## A. Peeling, for an arbitrary entire base function -/

/-- ORACLE (definition): spectral-theory/XiPeelBuild.v : Peels. -/
def Peels (F : ℂ → ℂ) (l : List ℂ) : Prop :=
  ∃ G : ℂ → ℂ, (∀ z, F z = prodfac l z * G z) ∧ ptcont G ∧ ∀ R2, disk_holo G R2

/-- ORACLE: spectral-theory/XiPeelBuild.v : XiPeel_Peels. -/
theorem XiPeel_Peels (l : List ℂ) : XiPeel l ↔ Peels XiC l := Iff.rfl

/-- `Peels F l ↔ F = prodfac l · G` for an entire `G`. -/
theorem Peels_iff (F : ℂ → ℂ) (l : List ℂ) :
    Peels F l ↔ ∃ G : ℂ → ℂ, Differentiable ℂ G ∧ ∀ z, F z = prodfac l z * G z := by
  constructor
  · rintro ⟨G, hid, -, hhol⟩
    exact ⟨G, fun z => (hhol (‖z‖ + 1) z (by linarith)).choose_spec.differentiableAt, hid⟩
  · rintro ⟨G, hG, hid⟩
    exact ⟨G, hid, (ptcont_iff G).2 hG.continuous, fun _ z _ => ⟨_, (hG z).hasDerivAt⟩⟩

/-- ORACLE: spectral-theory/XiPeelBuild.v : cof_entire_gen. -/
theorem cof_entire_gen (F : ℂ → ℂ) (l : List ℂ) (G : ℂ → ℂ) (R Rh : ℝ) (_HR : 0 < R)
    (HRh : R < Rh) (Fent : ∀ z, ∃ d, HasDerivAt F d z) (Hid : ∀ z, F z = prodfac l z * G z)
    (Hhol : ∀ z, ‖z‖ < Rh → ∃ d, HasDerivAt G d z) (Hsm : ∀ w ∈ l, ‖w‖ < R) (z : ℂ) :
    ∃ d, HasDerivAt G d z := by
  by_cases hz : ‖z‖ < Rh
  · exact Hhol z hz
  · have hz' : R < ‖z‖ := by push_neg at hz; linarith
    have hp : ∀ y, R < ‖y‖ → prodfac l y ≠ 0 := fun y hy =>
      prodfac_ne0_notin l y fun hin => absurd (Hsm y hin) (not_lt.2 hy.le)
    have hU : ∀ᶠ y in 𝓝 z, R < ‖y‖ :=
      (isOpen_lt continuous_const continuous_norm).mem_nhds hz'
    have heq : G =ᶠ[𝓝 z] fun y => F y / prodfac l y := hU.mono fun y hy => by
      change G y = F y / prodfac l y
      rw [Hid y, mul_div_cancel_left₀ _ (hp y hy)]
    obtain ⟨dF, hdF⟩ := Fent z
    exact ⟨_, ((hdF.differentiableAt.div (differentiable_prodfac l z)
      (hp z hz')).congr_of_eventuallyEq heq).hasDerivAt⟩

/-- ORACLE: spectral-theory/XiPeelBuild.v : Peels_app. -/
theorem Peels_app (F : ℂ → ℂ) (l1 l2 : List ℂ) (G1 : ℂ → ℂ)
    (Hid1 : ∀ z, F z = prodfac l1 z * G1 z) (H2 : Peels G1 l2) : Peels F (l1 ++ l2) := by
  obtain ⟨G2, hid2, hp2, hh2⟩ := H2
  refine ⟨G2, fun z => ?_, hp2, hh2⟩
  rw [Hid1 z, hid2 z, XiZeroEnum.prodfac_append]; ring

/-! ## B. One more zero can always be peeled -/

/-- ORACLE: spectral-theory/XiPeelBuild.v : peel_one_more. -/
theorem peel_one_more (l : List ℂ) (w : ℂ) (hl : XiPeel l) (hw : XiC w = 0) (hnin : w ∉ l) :
    XiPeel (l ++ [w]) := by
  obtain ⟨G, hG, hid⟩ := (XiPeel_iff l).1 hl
  have hpw : prodfac l w ≠ 0 := prodfac_ne0_notin l w hnin
  have hGw : G w = 0 := by
    have := hid w
    rw [hw] at this
    exact (mul_eq_zero.1 this.symm).resolve_left hpw
  obtain ⟨H, hH, hidH⟩ := peel_one_entire G hG w hGw
  refine (XiPeel_iff _).2 ⟨H, hH, fun z => ?_⟩
  rw [hid z, hidH z, XiZeroEnum.prodfac_append]; simp [prodfac]; ring

/-! ## C. Any finite set of distinct zeros is a peel list -/

/-- ORACLE: spectral-theory/XiPeelBuild.v : prodfac_perm. -/
theorem prodfac_perm (l1 l2 : List ℂ) (h : l1.Perm l2) (z : ℂ) : prodfac l1 z = prodfac l2 z :=
  XiZeroEnum.prodfac_perm h z

/-- ORACLE: spectral-theory/XiPeelBuild.v : XiPeel_perm. -/
theorem XiPeel_perm (l1 l2 : List ℂ) (h : l1.Perm l2) (hp : XiPeel l1) : XiPeel l2 := by
  obtain ⟨G, hid, hpc, hh⟩ := hp
  exact ⟨G, fun z => by rw [hid z, prodfac_perm l1 l2 h z], hpc, hh⟩

/-- ORACLE: spectral-theory/XiPeelBuild.v : distinct_zeros_peel. -/
theorem distinct_zeros_peel (s : List ℂ) (hnd : s.Nodup) (hz : ∀ w ∈ s, XiC w = 0) :
    XiPeel s := by
  induction s with
  | nil => exact XiPeel_nil
  | cons a s ih =>
    obtain ⟨hnin, hnd'⟩ := List.nodup_cons.1 hnd
    have hs' := ih hnd' fun w hw => hz w (List.mem_cons_of_mem a hw)
    exact XiPeel_perm _ _ (List.perm_append_singleton a s)
      (peel_one_more s a hs' (hz a (List.mem_cons_self ..)) hnin)

/-! ## D. The remaining item of Gap A, named -/

/-- ORACLE (definition): spectral-theory/XiPeelBuild.v : MultTransfers.
If `l` peels `ξ` with cofactor `G` and `w ∉ l`, the full multiplicity of `w` peels from `G`.
PROVED: `XiMultTransfer.MultTransfers_holds`. -/
def MultTransfers : Prop :=
  ∀ (l : List ℂ) (G : ℂ → ℂ) (w : ℂ), (∀ z, XiC z = prodfac l z * G z) → ptcont G →
    (∀ R2, disk_holo G R2) → w ∉ l → Peels G (List.replicate (Mult w) w)

/-- ORACLE: spectral-theory/XiPeelBuild.v : MultTransfers_at_one. -/
theorem MultTransfers_at_one (l : List ℂ) (G : ℂ → ℂ) (w : ℂ)
    (Hid : ∀ z, XiC z = prodfac l z * G z) (_Hptc : ptcont G) (Hhol : ∀ R2, disk_holo G R2)
    (hnin : w ∉ l) (hw : XiC w = 0) : Peels G (List.replicate 1 w) := by
  have hG : Differentiable ℂ G := fun z =>
    (Hhol (‖z‖ + 1) z (by linarith)).choose_spec.differentiableAt
  have hGw : G w = 0 := by
    have := Hid w
    rw [hw] at this
    exact (mul_eq_zero.1 this.symm).resolve_left (prodfac_ne0_notin l w hnin)
  obtain ⟨H, hH, hidH⟩ := peel_one_entire G hG w hGw
  exact (Peels_iff _ _).2 ⟨H, hH, fun z => by rw [hidH z]; simp [prodfac]⟩

end TDLean.Spectral.XiPeelBuild
