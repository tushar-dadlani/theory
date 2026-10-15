/-
  TDLean.Spectral.XiPeelEntire

  ORACLE: spectral-theory/XiPeelEntire.v

  WHAT THE ROCQ FILE PROVES (for `ξ = XiC`, `prodfac l z = ∏_{ρ ∈ l} (z − ρ)`):
  * `peel_cofactor_entire`: if `ξ = prodfac l · G` GLOBALLY, `G` is holomorphic on
    `‖z‖ < Rh` and every `ρ ∈ l` has `‖ρ‖ < R < Rh`, then `G` is entire (off the disc,
    `G = ξ / prodfac l`);
  * **`xi_XiPeel`**: for every `R > 0` a list `l` with `XiPeel l` (`ξ = prodfac l · G`,
    `G` entire), `‖ρ‖ < R` and `ξ ρ = 0` on `l`, and every zero of `ξ` in `‖z‖ < R` in `l`;
  * `xi_disk_count`: such a list with `#l ≤ Bxi R`; `xi_disk_invsq`: given that every zero has
    `‖z‖ ≥ 1`, such a list with `Σ 1/‖ρ‖² ≤ 4 agrow`;
  * `peel_incl` (set containment of the lists at radii `R1 ≤ R2`) and `xi_peel_directed`.
  All 6 results are ported with the same statements (`is_Cderiv` is `HasDerivAt`, `incl` is
  `⊆`, `In` is `∈`, `C0` is `0`).

  CONSISTENCY. The file does NOT assume `XiFiniteFactor`'s false `Hall` ("all zeros of `ξ` in
  one disc", refuted by `XiFiniteFactor.not_Hall` / `xi_zeros_infinite`): every statement is
  per radius `R`, and its only hypotheses (`0 < R`, `R ≤ R2`, a global factorisation) are
  satisfiable. `xi_disk_invsq`'s extra hypothesis `∀ z, ξ z = 0 → 1 ≤ ‖z‖` is TRUE
  (`XiHlow.xi_zero_mod_ge1`); `xi_disk_invsq_uncond` drops it. Nothing is vacuous.

  BEYOND ROCQ.
  * `xi_disk_invsq_uncond` (above); `xi_XiPeel_iff`: in `‖z‖ < R`, `ξ z = 0 ↔ z ∈ l`.
  * MULTISET containment, which the header says "cannot be had from this machinery" (it would
    need an order-of-vanishing theory): `order_unique` — if `(z − w)^a g₁ = (z − w)^b g₂`
    with `g₁, g₂` continuous at `w` and nonzero there, then `a = b` — gives `peel_subperm`:
    two peel lists at radii `R1 ≤ R2` (cofactors continuous, nonzero on their discs) satisfy
    `l1 <+~ l2` (`List.Subperm`), and `xi_peel_directed_mult`. Only continuity of the
    cofactors is used; the multiplicity of `w` in any such list is the same.

  FINDINGS. True, not vacuous. The header's "No file … had ever proved XiPeel of anything" is
  outdated for the Lean port: `XiPeelComplete.xi_peel_entire` with `XiZeroDensity.XiPeel_iff`
  already gives `xi_XiPeel`. The "honest residue of blocker 3" (multiset containment) is
  resolved here (`peel_subperm`). Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.ComplexField
import TDLean.Spectral.Cmodulus
import TDLean.Spectral.Holomorphic
import TDLean.Spectral.CDeriv
import TDLean.Spectral.CHoloCalculus
import TDLean.Spectral.CCutoff
import TDLean.Spectral.JensenMultiZero
import TDLean.Spectral.JensenCountComplete
import TDLean.Spectral.CZeroListFactor
import TDLean.Spectral.CDyadicSum
import TDLean.Spectral.RiemannXiEntire
import TDLean.Spectral.XiZeroCount
import TDLean.Spectral.XiZeroDensity
import TDLean.Spectral.XiHgrow
import TDLean.Spectral.XiPeelComplete
import TDLean.Spectral.XiHlow

namespace TDLean.Spectral.XiPeelEntire

open Complex Metric Filter Topology
open TDLean.Spectral.JensenMultiZero (prodfac)
open TDLean.Spectral.RiemannXiEntire (XiC differentiable_XiC)
open TDLean.Spectral.XiZeroDensity (XiPeel XiPeel_iff Bxi)
open TDLean.Spectral.XiHgrow (agrow)
open TDLean.Spectral.CDyadicSum (sumlist invsq)

/-! ## Part A — a disc-local cofactor of a GLOBAL factorisation is entire -/

/-- ORACLE: spectral-theory/XiPeelEntire.v : peel_cofactor_entire.
`ξ = prodfac l · G` everywhere, `G` holomorphic on `‖z‖ < Rh`, `‖ρ‖ < R < Rh` on `l`:
`G` is entire. -/
theorem peel_cofactor_entire (l : List ℂ) (G : ℂ → ℂ) (R Rh : ℝ) (_HR : 0 < R)
    (HRh : R < Rh) (Hid : ∀ z, XiC z = prodfac l z * G z)
    (Hhol : ∀ z, ‖z‖ < Rh → ∃ d, HasDerivAt G d z) (Hsm : ∀ w ∈ l, ‖w‖ < R) :
    ∀ z, ∃ d, HasDerivAt G d z := by
  intro z
  by_cases hz : ‖z‖ < Rh
  · exact Hhol z hz
  · have hz' : R < ‖z‖ := by push_neg at hz; linarith
    have hp : ∀ y, R < ‖y‖ → prodfac l y ≠ 0 := fun y hy h =>
      absurd (Hsm y ((CZeroFree.prodfac_eq_zero_iff l y).1 h)) (not_lt.2 hy.le)
    have hU : ∀ᶠ y in 𝓝 z, R < ‖y‖ :=
      (isOpen_lt continuous_const continuous_norm).mem_nhds hz'
    have heq : G =ᶠ[𝓝 z] fun y => XiC y / prodfac l y := hU.mono fun y hy => by
      change G y = XiC y / prodfac l y
      rw [Hid y, mul_div_cancel_left₀ _ (hp y hy)]
    exact ⟨_, (((differentiable_XiC z).div
      (XiPeelComplete.prodfac_differentiable l z) (hp z hz')).congr_of_eventuallyEq
        heq).hasDerivAt⟩

/-! ## Part B — `XiPeel` for the complete list at each radius -/

/-- ORACLE: spectral-theory/XiPeelEntire.v : xi_XiPeel.
For `R > 0`: a list `l` with `XiPeel l`, `‖ρ‖ < R` and `ξ ρ = 0` on `l`, and every zero of `ξ`
in `‖z‖ < R` in `l`. -/
theorem xi_XiPeel (R : ℝ) (HR : 0 < R) :
    ∃ l : List ℂ, XiPeel l ∧ (∀ w ∈ l, ‖w‖ < R) ∧ (∀ w ∈ l, XiC w = 0) ∧
      (∀ z, ‖z‖ < R → XiC z = 0 → z ∈ l) := by
  obtain ⟨l, G, Hid, Hent, Hsm, -, Hiff⟩ := XiPeelComplete.xi_peel_entire R HR
  exact ⟨l, (XiPeel_iff l).2 ⟨G, Hent, Hid⟩, Hsm,
    fun w hw => (Hiff w (Hsm w hw)).2 hw, fun z hz h0 => (Hiff z hz).1 h0⟩

/-- `xi_XiPeel` with the zero set in the disc exactly the members of `l`. -/
theorem xi_XiPeel_iff (R : ℝ) (HR : 0 < R) :
    ∃ l : List ℂ, XiPeel l ∧ (∀ w ∈ l, ‖w‖ < R) ∧ (∀ z, ‖z‖ < R → (XiC z = 0 ↔ z ∈ l)) := by
  obtain ⟨l, G, Hid, Hent, Hsm, -, Hiff⟩ := XiPeelComplete.xi_peel_entire R HR
  exact ⟨l, (XiPeel_iff l).2 ⟨G, Hent, Hid⟩, Hsm, Hiff⟩

/-! ## Part C — what `XiPeel` buys -/

/-- ORACLE: spectral-theory/XiPeelEntire.v : xi_disk_count.
A complete list of the zeros in `‖z‖ < R`, with multiplicity, of length `≤ Bxi R`. -/
theorem xi_disk_count (R : ℝ) (HR : 0 < R) :
    ∃ l : List ℂ, (∀ z, ‖z‖ < R → XiC z = 0 → z ∈ l) ∧ (∀ w ∈ l, ‖w‖ < R) ∧
      (l.length : ℝ) ≤ Bxi R := by
  obtain ⟨l, Hpeel, Hsm, -, Hcomp⟩ := xi_XiPeel R HR
  exact ⟨l, Hcomp, Hsm, XiZeroDensity.xi_count_peel R l HR Hpeel Hsm⟩

/-- ORACLE: spectral-theory/XiPeelEntire.v : xi_disk_invsq.
Given `‖z‖ ≥ 1` at every zero (true: `xi_disk_invsq_uncond`), a complete list of the zeros in
`‖z‖ < R` with `Σ 1/‖ρ‖² ≤ 4 agrow`. -/
theorem xi_disk_invsq (R : ℝ) (HR : 0 < R) (Hlow : ∀ z, XiC z = 0 → 1 ≤ ‖z‖) :
    ∃ l : List ℂ, (∀ z, ‖z‖ < R → XiC z = 0 → z ∈ l) ∧ (∀ w ∈ l, ‖w‖ < R) ∧
      sumlist invsq l ≤ 4 * agrow := by
  obtain ⟨l, Hpeel, Hsm, Hzero, Hcomp⟩ := xi_XiPeel R HR
  exact ⟨l, Hcomp, Hsm, XiHgrow.xi_sum_inv_sq_mult_uncond l Hpeel Hzero
    fun x hx => Hlow x (Hzero x hx)⟩

/-- `xi_disk_invsq` unconditionally (`XiHlow.xi_zero_mod_ge1`). -/
theorem xi_disk_invsq_uncond (R : ℝ) (HR : 0 < R) :
    ∃ l : List ℂ, (∀ z, ‖z‖ < R → XiC z = 0 → z ∈ l) ∧ (∀ w ∈ l, ‖w‖ < R) ∧
      sumlist invsq l ≤ 4 * agrow :=
  xi_disk_invsq R HR XiHlow.xi_zero_mod_ge1

/-! ## Part D — directedness -/

/-- ORACLE: spectral-theory/XiPeelEntire.v : peel_incl. Set containment of the lists. -/
theorem peel_incl (l1 l2 : List ℂ) (R1 R2 : ℝ) (H12 : R1 ≤ R2)
    (Hsm1 : ∀ w ∈ l1, ‖w‖ < R1) (Hz1 : ∀ w ∈ l1, XiC w = 0)
    (Hcomp2 : ∀ z, ‖z‖ < R2 → XiC z = 0 → z ∈ l2) : l1 ⊆ l2 := fun w hw =>
  Hcomp2 w (by linarith [Hsm1 w hw]) (Hz1 w hw)

/-- ORACLE: spectral-theory/XiPeelEntire.v : xi_peel_directed. -/
theorem xi_peel_directed (R1 R2 : ℝ) (HR1 : 0 < R1) (H12 : R1 ≤ R2) :
    ∃ l1 l2 : List ℂ, XiPeel l1 ∧ XiPeel l2 ∧ (∀ w ∈ l1, ‖w‖ < R1) ∧
      (∀ w ∈ l2, ‖w‖ < R2) ∧ (∀ z, ‖z‖ < R2 → XiC z = 0 → z ∈ l2) ∧ l1 ⊆ l2 := by
  obtain ⟨l1, Hp1, Hsm1, Hz1, -⟩ := xi_XiPeel R1 HR1
  obtain ⟨l2, Hp2, Hsm2, -, Hcomp2⟩ := xi_XiPeel R2 (by linarith)
  exact ⟨l1, l2, Hp1, Hp2, Hsm1, Hsm2, Hcomp2, peel_incl l1 l2 R1 R2 H12 Hsm1 Hz1 Hcomp2⟩

/-! ## Beyond Rocq: multiset containment, by continuity alone -/

theorem prodfac_replicate (n : ℕ) (w z : ℂ) : prodfac (List.replicate n w) z = (z - w) ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, show prodfac (w :: List.replicate n w) z
      = (z - w) * prodfac (List.replicate n w) z from rfl, ih, pow_succ]; ring

/-- `prodfac l z = (z − w)^{count w l} · prodfac (l without w) z`. -/
theorem prodfac_count_split (l : List ℂ) (w z : ℂ) :
    prodfac l z = (z - w) ^ l.count w * prodfac (l.filter fun x => !(x == w)) z := by
  rw [XiZeroDensity.prodfac_filter_split (fun x => x == w) l z, List.filter_beq,
    prodfac_replicate]

theorem prodfac_filter_ne (l : List ℂ) (w : ℂ) :
    prodfac (l.filter fun x => !(x == w)) w ≠ 0 := by
  refine CZeroListFactor.prodfac_ne0_notin _ _ fun h => ?_
  simp at h

/-- **Uniqueness of the order of vanishing**: `(z − w)^a g₁ = (z − w)^b g₂` with `g₁, g₂`
continuous at `w`, `g₁ w ≠ 0`, `g₂ w ≠ 0` forces `a = b`. -/
theorem order_unique (w : ℂ) (a b : ℕ) (g1 g2 : ℂ → ℂ) (h1 : ContinuousAt g1 w)
    (h2 : ContinuousAt g2 w) (n1 : g1 w ≠ 0) (n2 : g2 w ≠ 0)
    (H : ∀ z, (z - w) ^ a * g1 z = (z - w) ^ b * g2 z) : a = b := by
  have key : ∀ (a b : ℕ) (g1 g2 : ℂ → ℂ), ContinuousAt g1 w → ContinuousAt g2 w →
      g1 w ≠ 0 → (∀ z, (z - w) ^ a * g1 z = (z - w) ^ b * g2 z) → ¬ a < b := by
    intro a b g1 g2 h1 h2 n1 H hab
    have hev : g1 =ᶠ[𝓝[≠] w] fun z => (z - w) ^ (b - a) * g2 z := by
      filter_upwards [self_mem_nhdsWithin] with z hz
      have hz0 : (z - w) ^ a ≠ 0 := pow_ne_zero _ (sub_ne_zero.2 hz)
      apply mul_left_cancel₀ hz0
      rw [H z, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hab.le]
    have hc : ContinuousAt (fun z => (z - w) ^ (b - a) * g2 z) w :=
      ((continuousAt_id.sub continuousAt_const).pow _).mul h2
    have t1 := h1.tendsto.mono_left (nhdsWithin_le_nhds (s := {w}ᶜ))
    have t2 := (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := {w}ᶜ))).congr' hev.symm
    have := tendsto_nhds_unique t1 t2
    rw [sub_self, zero_pow (by omega), zero_mul] at this
    exact n1 this
  rcases lt_trichotomy a b with h | h | h
  · exact absurd h (key a b g1 g2 h1 h2 n1 H)
  · exact h
  · exact absurd h (key b a g2 g1 h2 h1 n2 fun z => (H z).symm)

/-- **Multiset containment of peel lists.** If `F = prodfac lᵢ · Gᵢ` with `Gᵢ` continuous and
nonzero on `‖z‖ < Rᵢ`, `‖ρ‖ < R1` on `l1`, and `R1 ≤ R2`, then `l1 <+~ l2`. -/
theorem peel_subperm (F : ℂ → ℂ) (l1 l2 : List ℂ) (G1 G2 : ℂ → ℂ) (R1 R2 : ℝ) (H12 : R1 ≤ R2)
    (Hid1 : ∀ z, F z = prodfac l1 z * G1 z) (Hc1 : Continuous G1)
    (Hsm1 : ∀ w ∈ l1, ‖w‖ < R1) (Hne1 : ∀ z, ‖z‖ < R1 → G1 z ≠ 0)
    (Hid2 : ∀ z, F z = prodfac l2 z * G2 z) (Hc2 : Continuous G2)
    (Hne2 : ∀ z, ‖z‖ < R2 → G2 z ≠ 0) : l1.Subperm l2 := by
  refine List.subperm_ext_iff.2 fun w hw => le_of_eq ?_
  have hw1 := Hsm1 w hw
  set q1 := fun z => prodfac (l1.filter fun x => !(x == w)) z
  set q2 := fun z => prodfac (l2.filter fun x => !(x == w)) z
  refine order_unique w _ _ (fun z => q1 z * G1 z) (fun z => q2 z * G2 z)
    (((XiPeelComplete.prodfac_differentiable _).continuous.mul Hc1).continuousAt)
    (((XiPeelComplete.prodfac_differentiable _).continuous.mul Hc2).continuousAt)
    (mul_ne_zero (prodfac_filter_ne l1 w) (Hne1 w hw1))
    (mul_ne_zero (prodfac_filter_ne l2 w) (Hne2 w (by linarith))) fun z => ?_
  have e1 := Hid1 z
  have e2 := Hid2 z
  rw [prodfac_count_split l1 w z] at e1
  rw [prodfac_count_split l2 w z] at e2
  simp only [q1, q2, ← mul_assoc]
  rw [← e1, ← e2]

/-- **Directedness with multiplicity**: peel lists of `ξ` at `R1 ≤ R2` with `l1 <+~ l2`. -/
theorem xi_peel_directed_mult (R1 R2 : ℝ) (HR1 : 0 < R1) (H12 : R1 ≤ R2) :
    ∃ l1 l2 : List ℂ, XiPeel l1 ∧ XiPeel l2 ∧ (∀ w ∈ l1, ‖w‖ < R1) ∧
      (∀ w ∈ l2, ‖w‖ < R2) ∧ (∀ z, ‖z‖ < R2 → XiC z = 0 → z ∈ l2) ∧ l1.Subperm l2 := by
  obtain ⟨l1, G1, Hid1, Hent1, Hsm1, Hne1, -⟩ := XiPeelComplete.xi_peel_entire R1 HR1
  obtain ⟨l2, G2, Hid2, Hent2, Hsm2, Hne2, Hiff2⟩ :=
    XiPeelComplete.xi_peel_entire R2 (by linarith)
  exact ⟨l1, l2, (XiPeel_iff l1).2 ⟨G1, Hent1, Hid1⟩, (XiPeel_iff l2).2 ⟨G2, Hent2, Hid2⟩,
    Hsm1, Hsm2, fun z hz h0 => (Hiff2 z hz).1 h0,
    peel_subperm XiC l1 l2 G1 G2 R1 R2 H12 Hid1 Hent1.continuous Hsm1 Hne1 Hid2
      Hent2.continuous Hne2⟩

end TDLean.Spectral.XiPeelEntire
