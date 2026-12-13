/-
  TDLean.Spectral.XiMultTransfer

  ORACLE: spectral-theory/XiMultTransfer.v

  WHAT THE ROCQ FILE PROVES. Multiplicity survives an earlier peel:
  * `peel_one_gen`: an entire `F` with `F w = 0` peels `[w]`;
  * `repeat_split`, `prodfac_repeat_ne0`;
  * `peel_step_vanishes`: if `ξ = prodfac l · (z − w)^k · G_k`, `w ∉ l`, `k < Mult w`, then
    `G_k w = 0` (compare with `ξ = (z − w)^{Mult w} H`, cancel off `w`, extend by continuity);
  * `peel_mult_upto`, `MultTransfers_holds : XiPeelBuild.MultTransfers`;
  * `xi_peel_full_mult`, `peel_block` (`XiPeel l`, `w ∉ l` ⟹ `XiPeel (l ++ replicate (Mult w) w)`).
  All 9 results are ported with their names. Rocq's `CFiniteCancel.ptcont_eq_off_finite` is
  mathlib's `Continuous.ext_on` on the dense set `{w}ᶜ`; Rocq's `DivBy_distinct` +
  `cof_entire_gen` is `dslope` (`XiMultiplicity.peel_one_entire`).

  FINDINGS. All true as stated, none vacuous. Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.XiPeelBuild

namespace TDLean.Spectral.XiMultTransfer

open Classical Filter Topology
open TDLean.Spectral.CZeroListFactor (ptcont disk_holo ptcont_iff prodfac_ne0_notin)
open TDLean.Spectral.JensenMultiZero (prodfac)
open TDLean.Spectral.RiemannXiEntire (XiC differentiable_XiC)
open TDLean.Spectral.XiZeroDensity (XiPeel XiPeel_iff differentiable_prodfac)
open TDLean.Spectral.XiMultiplicity (Mult Mult_spec MultLen peel_one_entire repeat_in)
open TDLean.Spectral.XiPeelBuild (Peels Peels_iff Peels_app MultTransfers XiPeel_Peels)
open TDLean.Spectral.XiPeelEntire (prodfac_replicate)

/-! ## A. Peeling one zero out of an arbitrary entire function -/

/-- ORACLE: spectral-theory/XiMultTransfer.v : peel_one_gen. -/
theorem peel_one_gen (F : ℂ → ℂ) (w : ℂ) (_Hptc : ptcont F) (Hhol : ∀ R2, disk_holo F R2)
    (Hw : F w = 0) : Peels F [w] := by
  have hF : Differentiable ℂ F := fun z =>
    (Hhol (‖z‖ + 1) z (by linarith)).choose_spec.differentiableAt
  obtain ⟨H, hH, hid⟩ := peel_one_entire F hF w Hw
  exact (Peels_iff _ _).2 ⟨H, hH, fun z => by rw [hid z]; simp [prodfac]⟩

/-! ## B. The comparison step -/

/-- ORACLE: spectral-theory/XiMultTransfer.v : repeat_split. -/
theorem repeat_split (w : ℂ) (k m : ℕ) (h : k ≤ m) :
    List.replicate m w = List.replicate k w ++ List.replicate (m - k) w := by
  rw [List.replicate_append_replicate, Nat.add_sub_cancel' h]

/-- ORACLE: spectral-theory/XiMultTransfer.v : prodfac_repeat_ne0. -/
theorem prodfac_repeat_ne0 (w z : ℂ) (k : ℕ) (hne : z ≠ w) :
    prodfac (List.replicate k w) z ≠ 0 :=
  prodfac_ne0_notin _ z fun hin => hne (repeat_in w z k hin)

/-- ORACLE: spectral-theory/XiMultTransfer.v : peel_step_vanishes.
If `ξ = prodfac l · ((z − w)^k · G_k)`, `w ∉ l` and `k < Mult w`, then `G_k w = 0`. -/
theorem peel_step_vanishes (l : List ℂ) (w : ℂ) (k : ℕ) (Gk : ℂ → ℂ)
    (Hid : ∀ z, XiC z = prodfac l z * (prodfac (List.replicate k w) z * Gk z))
    (_Hptc : ptcont Gk) (Hent : ∀ z, ∃ d, HasDerivAt Gk d z) (Hnin : w ∉ l)
    (Hk : k < Mult w) : Gk w = 0 := by
  obtain ⟨H, hH, hidH⟩ := (XiPeel_iff _).1 (Mult_spec w)
  have hGk : Continuous Gk := continuous_iff_continuousAt.2 fun z =>
    (Hent z).choose_spec.continuousAt
  set m := Mult w
  have hA : Continuous fun z => prodfac l z * Gk z := (differentiable_prodfac l).continuous.mul hGk
  have hB : Continuous fun z => (z - w) ^ (m - k) * H z :=
    ((continuous_id.sub continuous_const).pow _).mul hH.continuous
  have hoff : Set.EqOn (fun z => prodfac l z * Gk z) (fun z => (z - w) ^ (m - k) * H z) {w}ᶜ := by
    intro z hz
    have hne : z ≠ w := hz
    have hp : (z - w) ^ k ≠ 0 := pow_ne_zero _ (sub_ne_zero.2 hne)
    apply mul_left_cancel₀ hp
    have e1 := Hid z
    have e2 := hidH z
    rw [prodfac_replicate] at e1 e2
    calc (z - w) ^ k * (prodfac l z * Gk z) = XiC z := by rw [e1]; ring
      _ = (z - w) ^ k * ((z - w) ^ (m - k) * H z) := by
        rw [e2, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' Hk.le]
  have heq := congrFun (hA.ext_on (dense_compl_singleton w) hB hoff) w
  simp only [sub_self, zero_pow (Nat.sub_ne_zero_of_lt Hk), zero_mul] at heq
  exact (mul_eq_zero.1 heq).resolve_left (prodfac_ne0_notin l w Hnin)

/-! ## C. The full transfer -/

/-- ORACLE: spectral-theory/XiMultTransfer.v : peel_mult_upto. -/
theorem peel_mult_upto (k : ℕ) (l : List ℂ) (G : ℂ → ℂ) (w : ℂ)
    (Hid : ∀ z, XiC z = prodfac l z * G z) (Hptc : ptcont G) (Hhol : ∀ R2, disk_holo G R2)
    (Hnin : w ∉ l) (Hk : k ≤ Mult w) : Peels G (List.replicate k w) := by
  induction k with
  | zero => exact ⟨G, fun z => by simp [prodfac], Hptc, Hhol⟩
  | succ k ih =>
    obtain ⟨Gk, hidGk, hpGk, hhGk⟩ := ih (by omega)
    have hentGk : ∀ z, ∃ d, HasDerivAt Gk d z := fun z => hhGk (‖z‖ + 1) z (by linarith)
    have hfull : ∀ z, XiC z = prodfac l z * (prodfac (List.replicate k w) z * Gk z) :=
      fun z => by rw [Hid z, hidGk z]
    have hGkw := peel_step_vanishes l w k Gk hfull hpGk hentGk Hnin (by omega)
    obtain ⟨Gs, hidGs, hpGs, hhGs⟩ := peel_one_gen Gk w hpGk hhGk hGkw
    refine ⟨Gs, fun z => ?_, hpGs, hhGs⟩
    rw [hidGk z, hidGs z, List.replicate_succ', XiZeroEnum.prodfac_append]; ring

/-- ORACLE: spectral-theory/XiMultTransfer.v : MultTransfers_holds. -/
theorem MultTransfers_holds : MultTransfers := fun l G w Hid Hptc Hhol Hnin =>
  peel_mult_upto (Mult w) l G w Hid Hptc Hhol Hnin le_rfl

/-! ## D. Consequences -/

/-- ORACLE: spectral-theory/XiMultTransfer.v : xi_peel_full_mult. -/
theorem xi_peel_full_mult (w : ℂ) : XiPeel (List.replicate (Mult w) w) := Mult_spec w

/-- ORACLE: spectral-theory/XiMultTransfer.v : peel_block. -/
theorem peel_block (l : List ℂ) (w : ℂ) (hl : XiPeel l) (hnin : w ∉ l) :
    XiPeel (l ++ List.replicate (Mult w) w) := by
  obtain ⟨G, hid, hptc, hhol⟩ := hl
  exact Peels_app XiC l _ G hid (MultTransfers_holds l G w hid hptc hhol hnin)

end TDLean.Spectral.XiMultTransfer
