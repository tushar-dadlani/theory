/-
  TDLean.Spectral.CTurnLock

  ORACLE: spectral-theory/CTurnLock.v

  WHAT IS PROVED. All nine Rocq results. With `CArgPath`'s hypotheses on `[a, b]` and
  `Re F(γ u) > 0` there, the constructed phase `phfun` (a continuous lift of the argument of
  `F ∘ γ`) is continuous on `[a, b]` (`ph_cont`), has positive cosine (`cos_ph_pos`, from
  `Re F(γ u) = e^{Lgfun u} cos (phfun u)`), starts in `(−π/2, π/2)` (`ph_a_bound`), and by the
  intermediate value theorem never reaches `±π/2` (`ph_lt_PI2`, `ph_gt_mPI2`, `arg_locked`).
  Hence it equals the principal branch `argseed (F(γ u))` at every `u` (`arg_is_seed`), the
  turning is `argseed (F(γ b)) − argseed (F(γ a))` (`turn_is_seed_diff`), and
  `|phfun b − phfun a| < π` (`turn_lt_PI`).

  TRANSCRIPTION. As in `CArgPath`/`CArgPathInt`: `HgR`/`HgI` are `HasDerivAt γ (γ' u) u` on
  `[a, b]`, `is_Cderiv ↔ HasDerivAt`, `continuity_pt ↔ ContinuousAt`; Rocq's `IVT_interv`
  is mathlib's `intermediate_value_Icc`/`intermediate_value_Icc'` (continuity on `[a, u]`).
  `ph_a_bound`'s and `arg_is_seed`'s Rocq proofs go through `atan`; here `arg_is_seed` uses
  that `phfun` lifts `Complex.arg` (`CArgPath.arg_eq_toIocMod_phfun`) and `toIocMod` is the
  identity on `(−π, π]`.

  MATHLIB IDENTIFICATIONS. `argseed = Complex.arg` off `0` (`CArgSeed.argseed_eq_arg`), so
  `arg_is_seed` reads `phfun u = Complex.arg (F(γ u))` (`phfun_eq_arg`) and the turning is
  `arg (F(γ b)) − arg (F(γ a))` (`turn_eq_arg_diff`). The lock `|phfun u| < π/2` is then
  mathlib's `Complex.abs_arg_lt_pi_div_two_iff` for points of the right half-plane
  (`arg_locked_via_mathlib`).

  FINDINGS. All true as stated, none vacuous. `Hne` is implied by `Hpos` (kept, as in Rocq).
  Axioms: the standard three.
-/
import TDLean.Spectral.CArgPath
import Mathlib.Topology.Order.IntermediateValue

namespace TDLean.Spectral.CTurnLock

open Complex Set Real TDLean.Spectral.CPathLift TDLean.Spectral.CArgSeed
  TDLean.Spectral.CArgPath

section Lock

variable (F Fd : ℂ → ℂ) (gam gam' : ℝ → ℂ) {a b : ℝ} (Hab : a ≤ b)
  (Hg : ∀ u ∈ Icc a b, HasDerivAt gam (gam' u) u)
  (HF : ∀ u ∈ Icc a b, HasDerivAt F (Fd (gam u)) (gam u))
  (Hne : ∀ u ∈ Icc a b, F (gam u) ≠ 0)
  (Hq1 : ∀ u ∈ Icc a b, ContinuousAt (q1 F Fd gam gam') u)
  (Hq2 : ∀ u ∈ Icc a b, ContinuousAt (q2 F Fd gam gam') u)
  (Hpos : ∀ u ∈ Icc a b, 0 < (F (gam u)).re)

include Hq2 in
/-- ORACLE: spectral-theory/CTurnLock.v : ph_cont. -/
theorem ph_cont (u : ℝ) (hu : u ∈ Icc a b) : ContinuousAt (phfun F Fd gam gam' Hab) u :=
  (Hpd F Fd gam gam' Hab Hq2 u hu).continuousAt

include Hg HF Hne Hq1 Hq2 Hpos in
/-- ORACLE: spectral-theory/CTurnLock.v : cos_ph_pos. -/
theorem cos_ph_pos (u : ℝ) (hu : u ∈ Icc a b) : 0 < Real.cos (phfun F Fd gam gam' Hab u) := by
  have HR := (path_arg F Fd gam gam' Hab Hq1 Hq2 Hne Hg HF u hu).1
  have hp := Hpos u hu
  rw [HR] at hp
  exact pos_of_mul_pos_right hp (Real.exp_pos _).le

include Hpos in
/-- ORACLE: spectral-theory/CTurnLock.v : ph_a_bound. -/
theorem ph_a_bound :
    -(π / 2) < phfun F Fd gam gam' Hab a ∧ phfun F Fd gam gam' Hab a < π / 2 := by
  rw [phfun_a]
  have h := Hpos a ⟨le_rfl, Hab⟩
  simp only [argseed, if_pos h]
  exact ⟨neg_pi_div_two_lt_arctan _, arctan_lt_pi_div_two _⟩

include Hg HF Hne Hq1 Hq2 Hpos in
/-- ORACLE: spectral-theory/CTurnLock.v : ph_lt_PI2. The phase never reaches `π/2`. -/
theorem ph_lt_PI2 (u : ℝ) (hu : u ∈ Icc a b) : phfun F Fd gam gam' Hab u < π / 2 := by
  by_contra hge
  push_neg at hge
  have hcont : ContinuousOn (phfun F Fd gam gam' Hab) (Icc a u) := fun s hs =>
    (ph_cont F Fd gam gam' Hab Hq2 s ⟨hs.1, hs.2.trans hu.2⟩).continuousWithinAt
  have h0 := (ph_a_bound F Fd gam gam' Hab Hpos).2
  obtain ⟨u2, hu2, hv⟩ := intermediate_value_Icc hu.1 hcont ⟨h0.le, hge⟩
  have hc := cos_ph_pos F Fd gam gam' Hab Hg HF Hne Hq1 Hq2 Hpos u2 ⟨hu2.1, hu2.2.trans hu.2⟩
  rw [hv, Real.cos_pi_div_two] at hc
  exact lt_irrefl _ hc

include Hg HF Hne Hq1 Hq2 Hpos in
/-- ORACLE: spectral-theory/CTurnLock.v : ph_gt_mPI2. The phase never reaches `−π/2`. -/
theorem ph_gt_mPI2 (u : ℝ) (hu : u ∈ Icc a b) : -(π / 2) < phfun F Fd gam gam' Hab u := by
  by_contra hle
  push_neg at hle
  have hcont : ContinuousOn (phfun F Fd gam gam' Hab) (Icc a u) := fun s hs =>
    (ph_cont F Fd gam gam' Hab Hq2 s ⟨hs.1, hs.2.trans hu.2⟩).continuousWithinAt
  have h0 := (ph_a_bound F Fd gam gam' Hab Hpos).1
  obtain ⟨u2, hu2, hv⟩ := intermediate_value_Icc' hu.1 hcont ⟨hle, h0.le⟩
  have hc := cos_ph_pos F Fd gam gam' Hab Hg HF Hne Hq1 Hq2 Hpos u2 ⟨hu2.1, hu2.2.trans hu.2⟩
  rw [hv, Real.cos_neg, Real.cos_pi_div_two] at hc
  exact lt_irrefl _ hc

include Hg HF Hne Hq1 Hq2 Hpos in
/-- ORACLE: spectral-theory/CTurnLock.v : arg_locked. `phfun u ∈ (−π/2, π/2)` on `[a, b]`. -/
theorem arg_locked (u : ℝ) (hu : u ∈ Icc a b) :
    -(π / 2) < phfun F Fd gam gam' Hab u ∧ phfun F Fd gam gam' Hab u < π / 2 :=
  ⟨ph_gt_mPI2 F Fd gam gam' Hab Hg HF Hne Hq1 Hq2 Hpos u hu,
    ph_lt_PI2 F Fd gam gam' Hab Hg HF Hne Hq1 Hq2 Hpos u hu⟩

include Hg HF Hne Hq1 Hq2 Hpos in
/-- `phfun u` is mathlib's principal argument of `F(γ u)` on `[a, b]`. -/
theorem phfun_eq_arg (u : ℝ) (hu : u ∈ Icc a b) :
    phfun F Fd gam gam' Hab u = arg (F (gam u)) := by
  rw [arg_eq_toIocMod_phfun F Fd gam gam' Hab Hq1 Hq2 Hne Hg HF u hu, eq_comm,
    toIocMod_eq_self]
  have h := arg_locked F Fd gam gam' Hab Hg HF Hne Hq1 Hq2 Hpos u hu
  have := Real.pi_pos
  constructor <;> linarith [h.1, h.2]

include Hg HF Hne Hq1 Hq2 Hpos in
/-- ORACLE: spectral-theory/CTurnLock.v : arg_is_seed.
    Locked means the phase is the principal argument: `phfun u = argseed (F(γ u))`. -/
theorem arg_is_seed (u : ℝ) (hu : u ∈ Icc a b) :
    phfun F Fd gam gam' Hab u = argseed (F (gam u)) := by
  rw [argseed_eq_arg _ (Hne u hu)]
  exact phfun_eq_arg F Fd gam gam' Hab Hg HF Hne Hq1 Hq2 Hpos u hu

include Hpos in
/-- The lock, from mathlib alone: points of the right half-plane have `|arg| < π/2`. -/
theorem arg_locked_via_mathlib (u : ℝ) (hu : u ∈ Icc a b) : |arg (F (gam u))| < π / 2 :=
  Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (Hpos u hu))

include Hg HF Hne Hq1 Hq2 Hpos in
/-- ORACLE: spectral-theory/CTurnLock.v : turn_is_seed_diff. -/
theorem turn_is_seed_diff :
    phfun F Fd gam gam' Hab b - phfun F Fd gam gam' Hab a
      = argseed (F (gam b)) - argseed (F (gam a)) := by
  rw [arg_is_seed F Fd gam gam' Hab Hg HF Hne Hq1 Hq2 Hpos b ⟨Hab, le_rfl⟩,
    arg_is_seed F Fd gam gam' Hab Hg HF Hne Hq1 Hq2 Hpos a ⟨le_rfl, Hab⟩]

include Hg HF Hne Hq1 Hq2 Hpos in
/-- The turning is the difference of mathlib's principal arguments. -/
theorem turn_eq_arg_diff :
    phfun F Fd gam gam' Hab b - phfun F Fd gam gam' Hab a
      = arg (F (gam b)) - arg (F (gam a)) := by
  rw [phfun_eq_arg F Fd gam gam' Hab Hg HF Hne Hq1 Hq2 Hpos b ⟨Hab, le_rfl⟩,
    phfun_eq_arg F Fd gam gam' Hab Hg HF Hne Hq1 Hq2 Hpos a ⟨le_rfl, Hab⟩]

include Hg HF Hne Hq1 Hq2 Hpos in
/-- ORACLE: spectral-theory/CTurnLock.v : turn_lt_PI. `|phfun b − phfun a| < π`. -/
theorem turn_lt_PI : |phfun F Fd gam gam' Hab b - phfun F Fd gam gam' Hab a| < π := by
  have hb := arg_locked F Fd gam gam' Hab Hg HF Hne Hq1 Hq2 Hpos b ⟨Hab, le_rfl⟩
  have ha := arg_locked F Fd gam gam' Hab Hg HF Hne Hq1 Hq2 Hpos a ⟨le_rfl, Hab⟩
  rw [abs_lt]
  constructor <;> linarith [hb.1, hb.2, ha.1, ha.2]

end Lock

end TDLean.Spectral.CTurnLock
