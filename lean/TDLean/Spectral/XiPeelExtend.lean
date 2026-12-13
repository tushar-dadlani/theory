/-
  TDLean.Spectral.XiPeelExtend

  ORACLE: spectral-theory/XiPeelExtend.v

  WHAT THE ROCQ FILE PROVES.
  * `filter_partition_perm`, `notin_filter_neg` (splitting a list on a value);
  * `peel_add_one`: `XiPeel l`, `count w l < Mult w` ⟹ `XiPeel (l ++ [w])`;
  * `sub_mult_peel`: every list of zeros with `count w s ≤ Mult w` for all `w` is a peel list;
  * `peel_iff_sub_mult`: for lists of zeros, `XiPeel s ↔ ∀ w, count w s ≤ Mult w`;
  * `ZeroEnum_of_spec`: `ZeroEnum ρ` follows from four combinatorial conditions (every term a
    zero; no zero over-counted; moduli escape; each disc eventually exhausted to full
    multiplicity).
  All 6 results are ported with their names.

  FINDINGS. All true as stated, none vacuous (`XiGreedyEnum.xi_zero_enum` meets the four
  conditions). Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.XiMultTransfer

namespace TDLean.Spectral.XiPeelExtend

open Classical Filter Topology
open TDLean.Spectral.CZeroListFactor (ptcont disk_holo ptcont_iff prodfac_ne0_notin)
open TDLean.Spectral.JensenMultiZero (prodfac)
open TDLean.Spectral.RiemannXiEntire (XiC differentiable_XiC)
open TDLean.Spectral.XiZeroDensity (XiPeel XiPeel_iff differentiable_prodfac XiPeel_zero)
open TDLean.Spectral.XiCountData (XiPeel_nil)
open TDLean.Spectral.XiMultiplicity (Mult Mult_count beqC peel_one_entire)
open TDLean.Spectral.XiPeelBuild (Peels Peels_iff XiPeel_perm)
open TDLean.Spectral.XiMultTransfer (peel_step_vanishes peel_one_gen)
open TDLean.Spectral.XiPeelEntire (prodfac_replicate prodfac_count_split)
open TDLean.Spectral.XiZeroEnum (ZeroEnum takeN prodfac_append)

/-! ## A. Splitting a list on a value -/

/-- ORACLE: spectral-theory/XiPeelExtend.v : filter_partition_perm. -/
theorem filter_partition_perm (p : ℂ → Bool) (l : List ℂ) :
    l.Perm (l.filter (fun x => !p x) ++ l.filter p) :=
  (List.filter_append_perm p l).symm.trans (List.perm_append_comm)

/-- ORACLE: spectral-theory/XiPeelExtend.v : notin_filter_neg. -/
theorem notin_filter_neg (w : ℂ) (l : List ℂ) : w ∉ l.filter (fun x => !beqC w x) := by
  simp [beqC]

/-! ## B. The incremental extension -/

/-- ORACLE: spectral-theory/XiPeelExtend.v : peel_add_one. -/
theorem peel_add_one (l : List ℂ) (w : ℂ) (hl : XiPeel l) (hcnt : l.count w < Mult w) :
    XiPeel (l ++ [w]) := by
  obtain ⟨G, hG, hid⟩ := (XiPeel_iff l).1 hl
  set rest := l.filter fun x => !(x == w)
  have hnin : w ∉ rest := by simp [rest]
  have hfull : ∀ z, XiC z = prodfac rest z * (prodfac (List.replicate (l.count w) w) z * G z) :=
    fun z => by rw [hid z, prodfac_count_split l w z, prodfac_replicate]; ring
  have hGw := peel_step_vanishes rest w _ G hfull ((ptcont_iff G).2 hG.continuous)
    (fun z => ⟨_, (hG z).hasDerivAt⟩) hnin hcnt
  obtain ⟨H, hH, hidH⟩ := peel_one_entire G hG w hGw
  refine (XiPeel_iff _).2 ⟨H, hH, fun z => ?_⟩
  rw [hid z, hidH z, prodfac_append]; simp [prodfac]; ring

/-! ## C. Peel lists are the multisets of zeros bounded by `Mult` -/

/-- ORACLE: spectral-theory/XiPeelExtend.v : sub_mult_peel. -/
theorem sub_mult_peel (s : List ℂ) (_hz : ∀ w ∈ s, XiC w = 0)
    (hc : ∀ w, s.count w ≤ Mult w) : XiPeel s := by
  induction s with
  | nil => exact XiPeel_nil
  | cons a s ih =>
    have hs' : XiPeel s := ih (fun w hw => _hz w (List.mem_cons_of_mem a hw)) fun w =>
      (List.count_le_count_cons ..).trans (hc w)
    have hlt : s.count a < Mult a := by
      have := hc a
      rw [List.count_cons_self] at this
      omega
    exact XiPeel_perm _ _ (List.perm_append_singleton a s) (peel_add_one s a hs' hlt)

/-- ORACLE: spectral-theory/XiPeelExtend.v : peel_iff_sub_mult. -/
theorem peel_iff_sub_mult (s : List ℂ) (hz : ∀ w ∈ s, XiC w = 0) :
    XiPeel s ↔ ∀ w, s.count w ≤ Mult w :=
  ⟨fun hp w => Mult_count s w hp, sub_mult_peel s hz⟩

/-! ## D. `ZeroEnum` from four combinatorial conditions -/

/-- ORACLE: spectral-theory/XiPeelExtend.v : ZeroEnum_of_spec. -/
theorem ZeroEnum_of_spec (rho : ℕ → ℂ) (Hz : ∀ n, XiC (rho n) = 0)
    (Hcnt : ∀ N w, (takeN rho N).count w ≤ Mult w)
    (Hesc : ∀ B : ℝ, ∃ N, ∀ n, N ≤ n → B ≤ ‖rho n‖)
    (Hexh : ∀ R : ℝ, 0 < R → ∃ N, ∀ z, ‖z‖ < R → XiC z = 0 → (takeN rho N).count z = Mult z) :
    ZeroEnum rho := by
  have Hpeel : ∀ N, XiPeel (takeN rho N) := fun N =>
    sub_mult_peel _ (fun w hw => by
      obtain ⟨n, -, rfl⟩ := List.mem_map.1 hw
      exact Hz n) (Hcnt N)
  refine ⟨fun n hc => XiPeelComplete.XiC_C0_ne0 (hc ▸ Hz n), Hesc, Hpeel, fun R HR => ?_⟩
  obtain ⟨N, HN⟩ := Hexh R HR
  obtain ⟨G, HidG, HpG, HhG⟩ := Hpeel N
  refine ⟨N, G, HidG, HpG, HhG, fun z0 hz0 hc => ?_⟩
  have hzero : XiC z0 = 0 := by rw [HidG z0, hc, mul_zero]
  have heq := HN z0 hz0 hzero
  obtain ⟨H, hidH, hpH, hhH⟩ := peel_one_gen G z0 HpG HhG hc
  have hbig : XiPeel (takeN rho N ++ [z0]) :=
    XiPeelBuild.Peels_app XiC _ [z0] G HidG ⟨H, hidH, hpH, hhH⟩
  have hle := Mult_count _ z0 hbig
  rw [List.count_append, List.count_singleton_self, heq] at hle
  omega

end TDLean.Spectral.XiPeelExtend
