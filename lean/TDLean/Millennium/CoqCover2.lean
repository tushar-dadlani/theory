/-
  TDLean.Millennium.CoqCover2 -- unnamed results of `millennium-problems/` about real numbers
  (phase 2 of the Coq migration).

  Files: `BSD.v`, `Riemann.v`, `NavierStokes.v`, `YangMills.v`, `Hodge.v`,
  `RiemannHypothesisSpectral.v`, `poincare_godel_space.v`.

  **None of these results is progress on a Millennium problem.** What they are:

  * the fixed point of `s ↦ 1 − s` or `s ↦ 2 − s` (named "BSD is shifted RH", "Kolmogorov
    midpoint", "Hodge classes at midpoint");
  * statements about uninterpreted `Parameter`s that hold for *every* interpretation (ported here
    with the parameters as variables, and the file's `Axiom`s as explicit hypotheses);
  * order/arithmetic facts on ℕ about "spectral regions", which are arbitrary predicates on ℕ;
  * comparisons of literal decimals that `poincare_godel_space.v` *asserts* as the "coordinates" of
    the Millennium problems (`Axiom RH_coord : position_RH = 0.500`, …).

  The headline "theorems" `RH_in_framework`, `YangMills_MassGap`, `RH_from_spectral_convergence`
  and `poincare_is_solved` are `Axiom`s restated; the Admitted `NS_no_blowup_from_sobolev` is
  refuted below as a statement about the file's parameters (`NS_no_blowup_from_sobolev_false`).
  For the `Axiom`-restating ones this module records that the axiom is not a consequence of the
  file's interface (`rh_in_framework_independent`, `ym_massgap_independent`). The faithful
  statements are `TDLean.Millennium.{RH, BSD, Hodge, NavierStokes, YangMills, Poincare}`.

  Tier L1 or below (`propext`, `Classical.choice`, `Quot.sound`), as the rest of `Millennium`.
-/
import TDLean.Spectral.KappaInvariant
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace TDLean.Millennium.CoqCover2

open TDLean.Spectral.KappaInvariant

/-! ### The self-dual maps `s ↦ 1 − s`, `s ↦ 2 − s` (`BSD.v`, `NavierStokes.v`, `Hodge.v`) -/

/-- **Not BSD, not Navier–Stokes, not Hodge.** Arithmetic of the maps `s ↦ 1 − s` and `s ↦ 2 − s`
  and the shift `s ↦ s + ½`. `BSD_fixed_point`: `2 − 1 = 1`; `BSD_is_shifted_RH`: `2 − s = s`
  iff `1 − (s − ½) = s − ½`; `RH_line_maps_to_BSD_point`: `½ + ½ = 1`; `RH_dual_maps_to_BSD_dual`:
  the shift conjugates one map into the other; `kolmogorov_is_midpoint` and
  `hodge_classes_at_midpoint`: `1 − ½ = ½`. No elliptic curve, L-function, velocity field or
  cohomology class occurs (`BSD.v`'s `Rank`, `LFunction`, `VanishingOrder` are unrelated
  `Parameter`s).
  ORACLE: millennium-problems/BSD.v : BSD_fixed_point BSD_is_shifted_RH RH_line_maps_to_BSD_point RH_dual_maps_to_BSD_dual
  ORACLE: millennium-problems/NavierStokes.v : kolmogorov_is_midpoint
  ORACLE: millennium-problems/Hodge.v : hodge_classes_at_midpoint -/
theorem selfDual_facts :
    (2 - 1 : ℝ) = 1 ∧
    (∀ s : ℝ, 2 - s = s ↔ 1 - (s - 1 / 2) = s - 1 / 2) ∧
    (1 / 2 + 1 / 2 : ℝ) = 1 ∧
    (∀ s : ℝ, (1 - s) + 1 / 2 = 2 - (s + 1 / 2)) ∧
    (1 - 1 / 2 : ℝ) = 1 / 2 := by
  refine ⟨by norm_num, fun s => ⟨fun h => by linarith, fun h => by linarith⟩, by norm_num,
    fun s => by ring, by norm_num⟩

/-! ### `Riemann.v` -/

/-- `Riemann.v : RiemannHypothesis` for an arbitrary `zeta : C_type → C_type`, `C_type := ℝ × ℝ`. -/
def RiemannHypothesisFor (zeta : ℝ × ℝ → ℝ × ℝ) : Prop :=
  ∀ s : ℝ × ℝ, zeta s = (0, 0) ∧ 0 < s.1 ∧ s.1 < 1 → s.1 = 1 / 2

/-- `Riemann.v : zeta_cs` (geometry 1, `N = 2`). -/
def zetaCS : ClosedSystem := ⟨ℝ × ℝ, 1, 2, 1, one_pos, two_pos, one_pos⟩

/-- **Not about ζ.** `C_mk_re`, `C_mk_im`: projections of a pair; `H_self_adjoint_spectrum`: the
  imaginary part of a pair is a real number (the file says "the weakened statement is trivially
  true"); `two_pos`: `2 > 0`; `zeta_kappa_half`: `1 / 2 = ½` for the hand-picked `zeta_cs`, whose
  `N := 2` "encodes the critical line" by choice.
  ORACLE: millennium-problems/Riemann.v : C_mk_re C_mk_im H_self_adjoint_spectrum two_pos zeta_kappa_half -/
theorem riemann_facts :
    (∀ x y : ℝ, (x, y).1 = x) ∧ (∀ x y : ℝ, (x, y).2 = y) ∧
    (∀ s : ℝ × ℝ, ∃ t : ℝ, s.2 = t) ∧ (2 : ℝ) > 0 ∧ kappa zetaCS = 1 / 2 :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun s => ⟨s.2, rfl⟩, two_pos, rfl⟩

/-- `Riemann.v : RH_in_framework` is `Axiom RH_from_kappa` applied to the arithmetic fact
  `zeta_kappa_half`, i.e. the axiom *is* "RH" for the uninterpreted `Parameter zeta`. It is not a
  consequence of the file's interface: some `zeta : ℝ × ℝ → ℝ × ℝ` has a "nontrivial zero" at
  `Re s = ¼`, another satisfies it (no zeros). Nothing about the Riemann zeta function.
  ORACLE: millennium-problems/Riemann.v : RH_in_framework -/
theorem rh_in_framework_independent :
    (∃ zeta, ¬ RiemannHypothesisFor zeta) ∧ (∃ zeta, RiemannHypothesisFor zeta) := by
  refine ⟨⟨fun _ => (0, 0), fun h => ?_⟩, ⟨fun _ => (1, 0), fun s ⟨h, _⟩ => ?_⟩⟩
  · have := h (1 / 4, 0) ⟨rfl, by norm_num, by norm_num⟩
    norm_num at this
  · simp at h

/-! ### `NavierStokes.v` -/

/-- `NavierStokes.v : KolmogorovFixedPoint` for an arbitrary `EnergyCascade`. -/
def KolmogorovFixedPoint (energyCascade : ℝ → ℝ) : Prop :=
  ∃ η : ℝ, η = 1 / 2 ∧ 1 - η = η ∧ energyCascade η = energyCascade (1 - η)

/-- **Not about fluids.** Holds for every function `ℝ → ℝ` (take `η = ½`); `EnergyCascade` is an
  uninterpreted `Parameter`.
  ORACLE: millennium-problems/NavierStokes.v : kolmogorov_fixed_point_exists -/
theorem kolmogorov_fixed_point_exists (energyCascade : ℝ → ℝ) :
    KolmogorovFixedPoint energyCascade :=
  ⟨1 / 2, rfl, by norm_num, by norm_num⟩

/-- `NavierStokes.v : NS_no_blowup_from_sobolev` (Admitted), over the file's `Parameter`s
  (`VelocityField`, `Divergence`, `Energy`, `Norm_W14`, `EnergyCascade`, `NSTrajectory`). -/
def NSNoBlowupFromSobolev : Prop :=
  ∀ (VF : Type) (div energy normW14 : VF → ℝ) (energyCascade nsTrajectory : ℝ → ℝ),
    (∀ u, div u = 0 → normW14 u ≤ Real.sqrt (energy u)) →
    (∀ t, energyCascade t ≤ energyCascade 0) →
    ∀ T, T > 0 → nsTrajectory T < 1

/-- **False** (the Admitted lemma): its hypotheses do not mention `NSTrajectory`, so
  `NSTrajectory ≡ 1` (with everything else `0`) is a countermodel. Navier–Stokes regularity is
  `TDLean.Millennium.NavierStokes`; no PDE occurs in the file.
  ORACLE: millennium-problems/NavierStokes.v : NS_no_blowup_from_sobolev -/
theorem NS_no_blowup_from_sobolev_false : ¬ NSNoBlowupFromSobolev := by
  intro h
  have := h Unit (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 1)
    (fun _ _ => by simp) (fun _ => le_refl _) 1 one_pos
  exact lt_irrefl _ this

/-! ### `YangMills.v` -/

/-- **Not the mass gap.** With `Axiom self_dual_action` (action `= 8π²|k|` on self-dual fields) as
  an explicit hypothesis, a self-dual field of nonzero charge has positive action:
  `8π²|k| > 0` for `k ≠ 0`. `GaugeField`, `YangMillsAction`, `TopologicalCharge`, `IsSelfDual`
  are uninterpreted. `classical_gap_is_positive` is `8π² > 0`.
  ORACLE: millennium-problems/YangMills.v : self_dual_positive_action classical_gap_is_positive -/
theorem yangMills_facts :
    (∀ (G : Type) (action : G → ℝ) (charge : G → ℤ) (selfDual : G → Prop),
      (∀ A, selfDual A → action A = 8 * Real.pi * Real.pi * ((charge A).natAbs : ℝ)) →
      ∀ A, selfDual A → charge A ≠ 0 → action A > 0) ∧
    (8 * Real.pi * Real.pi : ℝ) > 0 := by
  have hpi := Real.pi_pos
  have h8 : (8 * Real.pi * Real.pi : ℝ) > 0 := by positivity
  refine ⟨fun G action charge selfDual hax A hA hk => ?_, h8⟩
  rw [hax A hA]
  have : (0 : ℝ) < ((charge A).natAbs : ℝ) := by
    exact_mod_cast Int.natAbs_pos.2 hk
  positivity

/-- `YangMills.v : QuantumMassGap` over the file's `Parameter`s. -/
def QuantumMassGap (Q : Type) (energy : Q → ℝ) (isVacuum : Q → Prop) : Prop :=
  ∃ Δ : ℝ, Δ > 0 ∧ ∀ ψ, ¬ isVacuum ψ → energy ψ ≥ Δ

/-- `YangMills.v : YangMills_MassGap` is `Axiom YangMills_quantum_bridge` restated. It is not a
  consequence of the interface: with a self-dual field of charge `1` and every quantum state a
  non-vacuum of energy `0`, the premise holds and `QuantumMassGap` fails. The Yang–Mills
  existence-and-mass-gap problem is `TDLean.Millennium.YangMills`.
  ORACLE: millennium-problems/YangMills.v : YangMills_MassGap -/
theorem ym_massgap_independent :
    ∃ (G : Type) (charge : G → ℤ) (selfDual : G → Prop) (Q : Type) (energy : Q → ℝ)
      (isVacuum : Q → Prop),
      (∃ A, selfDual A ∧ charge A ≠ 0) ∧ ¬ QuantumMassGap Q energy isVacuum := by
  refine ⟨Unit, fun _ => 1, fun _ => True, Unit, fun _ => 0, fun _ => False,
    ⟨(), trivial, one_ne_zero⟩, fun ⟨Δ, hΔ, h⟩ => ?_⟩
  have := h () id
  linarith

/-! ### `RiemannHypothesisSpectral.v`: "spectral regions" (predicates on ℕ) -/

/-- `RiemannHypothesisSpectral.v : well_structured`. -/
def WellStructured (S : ℕ → Prop) : Prop := (∃ n, ¬ S n) ∧ (∃ n, S n ∧ ∀ m, S m → n ≤ m)

/-- `RiemannHypothesisSpectral.v : verified_step`. -/
def VerifiedStep (S : ℕ → Prop) (n m : ℕ) : Prop := S n ∧ S m ∧ n < m

/-- `RiemannHypothesisSpectral.v : analytic_level`: `{x | x < n + 1}`. -/
def analyticLevel (n : ℕ) : ℕ → Prop := fun x => x < n + 1

/-- **Not about ζ.** A "spectral region" is any predicate on ℕ; a "critical point" is the least
  element of a nonempty, non-total predicate, which is unique (`critical_point_exists_unique`,
  `spectral_triple_unique`), splits the region (`critical_point_factorizes`,
  `critical_point_is_boundary`), and `in_open` / `in_verified` are `¬ S n` / `S n`
  (`verified_open_exclusive`, `zones_exclusive`, `spectral_triple_irreducible`,
  `all_verified_no_structure`, `all_open_no_structure`).
  ORACLE: millennium-problems/RiemannHypothesisSpectral.v : critical_point_exists_unique critical_point_factorizes critical_point_is_boundary spectral_triple_unique verified_open_exclusive zones_exclusive spectral_triple_irreducible all_verified_no_structure all_open_no_structure -/
theorem spectralRegion_facts :
    (∀ S, WellStructured S → ∃! cp, S cp ∧ ∀ m, S m → cp ≤ m) ∧
    (∀ (S : ℕ → Prop) cp, S cp → (∀ m, S m → cp ≤ m) → ∀ n, S n → VerifiedStep S cp n ∨ cp = n) ∧
    (∀ (S : ℕ → Prop) cp, S cp → (∀ m, S m → cp ≤ m) →
      (∀ n, n < cp → ¬ S n) ∧ S cp ∧ ∀ m, S m → m ≥ cp) ∧
    (∀ (S : ℕ → Prop) c₁ c₂, (S c₁ ∧ ∀ m, S m → c₁ ≤ m) → (S c₂ ∧ ∀ m, S m → c₂ ≤ m) → c₁ = c₂) ∧
    (∀ (S : ℕ → Prop) n, ¬ S n → ¬ S n) ∧ (∀ (S : ℕ → Prop) n, ¬ (S n ∧ ¬ S n)) ∧
    (∀ S, WellStructured S → (∃ n, ¬ S n) ∧ (∃ n, S n) ∧ ∃! cp, S cp ∧ ∀ m, S m → cp ≤ m) ∧
    (∀ S : ℕ → Prop, (∀ n, S n) → ¬ WellStructured S) ∧
    (∀ S : ℕ → Prop, (∀ n, ¬ S n) → ¬ WellStructured S) := by
  have uniq : ∀ (S : ℕ → Prop) c₁ c₂, (S c₁ ∧ ∀ m, S m → c₁ ≤ m) →
      (S c₂ ∧ ∀ m, S m → c₂ ≤ m) → c₁ = c₂ :=
    fun _ _ _ ⟨h1, m1⟩ ⟨h2, m2⟩ => Nat.le_antisymm (m1 _ h2) (m2 _ h1)
  have exu : ∀ S, WellStructured S → ∃! cp, S cp ∧ ∀ m, S m → cp ≤ m :=
    fun S ⟨_, cp, h⟩ => ⟨cp, h, fun y hy => uniq S y cp hy h⟩
  refine ⟨exu, fun S cp hcp hmin n hn => ?_, fun S cp hcp hmin =>
    ⟨fun n hlt hn => absurd (hmin n hn) (Nat.not_le.2 hlt), hcp, hmin⟩, uniq,
    fun _ _ h => h, fun _ _ ⟨a, b⟩ => b a,
    fun S hS => ⟨hS.1, (match hS.2 with | ⟨cp, h⟩ => ⟨cp, h.1⟩), exu S hS⟩,
    fun S hall ⟨⟨n, hn⟩, _⟩ => hn (hall n), fun S hnone ⟨_, n, hn, _⟩ => hnone n hn⟩
  rcases Nat.eq_or_lt_of_le (hmin n hn) with h | h
  · exact Or.inr h
  · exact Or.inl ⟨hcp, hn, h⟩

/-- The `analytic_level n = {x | x < n + 1}` facts: an initial segment of ℕ is well-structured with
  least element `0`, its complement is `{x | x ≥ n + 1}`, and the segments increase.
  `analytic_tower_unbounded` is `∀ n, ∃ m, m > n`.
  ORACLE: millennium-problems/RiemannHypothesisSpectral.v : analytic_level_well_structured analytic_boundary_open analytic_boundary_promoted analytic_verified_monotone analytic_open_stable analytic_level_decidable analytic_tower_unbounded analytic_critical_at_zero analytic_open_characterization analytic_level_coherence -/
theorem analyticLevel_facts :
    (∀ n, WellStructured (analyticLevel n)) ∧
    (∀ n, ¬ analyticLevel n (n + 1)) ∧ (∀ n, analyticLevel (n + 1) (n + 1)) ∧
    (∀ n x, analyticLevel n x → analyticLevel (n + 1) x) ∧
    (∀ n x, ¬ analyticLevel n x → x ≠ n + 1 → ¬ analyticLevel (n + 1) x) ∧
    (∀ n x, analyticLevel n x ∨ ¬ analyticLevel n x) ∧
    (∀ n : ℕ, ∃ m, m > n) ∧
    (∀ n, analyticLevel n 0 ∧ ∀ m, analyticLevel n m → 0 ≤ m) ∧
    (∀ n x, ¬ analyticLevel n x ↔ x ≥ n + 1) ∧
    (∀ n, WellStructured (analyticLevel (n + 1)) ∧ (∃ x, ¬ analyticLevel (n + 1) x) ∧
      (∀ x, analyticLevel (n + 1) x ∨ ¬ analyticLevel (n + 1) x) ∧
      ¬ analyticLevel (n + 1) (n + 2) ∧ analyticLevel (n + 2) (n + 2) ∧
      ∀ x, analyticLevel (n + 1) x → analyticLevel (n + 2) x) := by
  have ws : ∀ n, WellStructured (analyticLevel n) := fun n =>
    ⟨⟨n + 1, by unfold analyticLevel; omega⟩, ⟨0, by unfold analyticLevel; omega,
      fun m _ => Nat.zero_le m⟩⟩
  unfold analyticLevel at *
  refine ⟨ws, fun n => by omega, fun n => by omega, fun n x h => by omega,
    fun n x h1 h2 => by omega, fun n x => Nat.lt_or_ge x (n + 1) |>.imp id (fun h => by omega),
    fun n => ⟨n + 1, Nat.lt_succ_self n⟩, fun n => ⟨by omega, fun m _ => Nat.zero_le m⟩,
    fun n x => ⟨fun h => by omega, fun h => by omega⟩, fun n => ⟨ws (n + 1), ⟨n + 2, by omega⟩,
      fun x => Nat.lt_or_ge x (n + 1 + 1) |>.imp id (fun h => by omega), by omega, by omega,
      fun x h => by omega⟩⟩

/-- `RiemannHypothesisSpectral.v : AnalyticSystem`: the `FormalSystem` tower again. -/
structure AnalyticSystem where
  resolved : ℕ → Prop
  unresolved : ℕ → Prop
  unresolved_in_resolved : ∀ p, unresolved p → resolved p

/-- `RiemannHypothesisSpectral.v : analytic_step`. -/
def analyticStep (F : AnalyticSystem) : AnalyticSystem where
  resolved p := F.resolved p ∨ F.unresolved p
  unresolved p := F.unresolved p ∧ ¬ F.resolved p
  unresolved_in_resolved _ h := Or.inr h.1

/-- `RiemannHypothesisSpectral.v : analytic_tower`. -/
def analyticTower (F₀ : AnalyticSystem) : ℕ → AnalyticSystem
  | 0 => F₀
  | n + 1 => analyticStep (analyticTower F₀ n)

/-- The tower step's two `∨`-introductions.
  ORACLE: millennium-problems/RiemannHypothesisSpectral.v : resolved_monotone unresolved_vanishes -/
theorem analyticTower_facts :
    (∀ F₀ n p, (analyticTower F₀ n).resolved p → (analyticTower F₀ (n + 1)).resolved p) ∧
    (∀ F₀ n p, (analyticTower F₀ n).unresolved p → (analyticTower F₀ (n + 1)).resolved p) :=
  ⟨fun _ _ _ h => Or.inl h, fun _ _ _ h => Or.inr h⟩

/-! ### `RiemannHypothesisSpectral.v`: the involution `s ↦ 1 − s` on ℝ -/

/-- `RiemannHypothesisSpectral.v : spectral_involution`. -/
def spectralInvolution (s : ℝ) : ℝ := 1 - s

/-- `s ↦ 1 − s` is an involution of ℝ preserving `[0, 1]`, with unique fixed point `½`, swapping
  the two halves.
  ORACLE: millennium-problems/RiemannHypothesisSpectral.v : spectral_involution_is_involution spectral_involution_fixed_point spectral_involution_preserves_strip half_is_fixed involution_swaps_halves involution_swaps_halves_rev fixed_point_unique -/
theorem spectralInvolution_facts :
    (∀ s, spectralInvolution (spectralInvolution s) = s) ∧
    (∀ s, spectralInvolution s = s ↔ s = 1 / 2) ∧
    (∀ s, 0 ≤ s ∧ s ≤ 1 → 0 ≤ spectralInvolution s ∧ spectralInvolution s ≤ 1) ∧
    spectralInvolution (1 / 2) = 1 / 2 ∧
    (∀ s, s < 1 / 2 → spectralInvolution s > 1 / 2) ∧
    (∀ s, s > 1 / 2 → spectralInvolution s < 1 / 2) := by
  unfold spectralInvolution
  refine ⟨fun s => by ring, fun s => ⟨fun h => by linarith, fun h => by rw [h]; norm_num⟩,
    fun s ⟨h0, h1⟩ => ⟨by linarith, by linarith⟩, by norm_num, fun s h => by linarith,
    fun s h => by linarith⟩

/-- `RiemannHypothesisSpectral.v : SpectralZero` for an arbitrary `SpectralDeterminant : ℝ → ℝ`. -/
def SpectralZero (sd : ℝ → ℝ) (re : ℝ) : Prop := sd re = 0 ∧ 0 ≤ re ∧ re ≤ 1

/-- `RiemannHypothesisSpectral.v : RH` for an arbitrary `SpectralDeterminant`: a statement about
  zeros of a real function of a real variable in `[0, 1]`, not about `ζ` (whose nontrivial zeros
  are non-real, and which has no zeros in `(0, 1)`). -/
def SpectralRH (sd : ℝ → ℝ) : Prop := ∀ re, SpectralZero sd re → re = 1 / 2

/-- **Not RH.** With the `Parameter FunctionalEquationSymmetry` (`SD s = SD (1 − s)`) as a
  hypothesis, zeros come in pairs `re, 1 − re` (`spectral_zero_symmetric`, `spectral_zero_pair`).
  `RH_from_spectral_convergence` is `Axiom spectral_flow_converges` (zeros are fixed by
  `s ↦ 1 − s`) followed by the fixed-point lemma: with that axiom as hypothesis it is the
  implication below, which is the file's own `RH_from_fixed_point_condition`. The axiom is the
  conclusion restated (circular; see `Millennium.CriticalLine`). `spectral_master_theorem` is the
  conjunction of the facts above with this conditional "RH".
  ORACLE: millennium-problems/RiemannHypothesisSpectral.v : spectral_zero_symmetric spectral_zero_pair RH_from_spectral_convergence spectral_master_theorem -/
theorem spectralRH_facts (sd : ℝ → ℝ) :
    ((∀ s, sd s = sd (1 - s)) → ∀ re, SpectralZero sd re → sd (1 - re) = 0) ∧
    ((∀ s, sd s = sd (1 - s)) → ∀ re, SpectralZero sd re → SpectralZero sd (1 - re)) ∧
    ((∀ re, SpectralZero sd re → spectralInvolution re = re) → SpectralRH sd) := by
  refine ⟨fun fe re ⟨h, _⟩ => (fe re) ▸ h, fun fe re ⟨h, h0, h1⟩ =>
    ⟨(fe re) ▸ h, by linarith, by linarith⟩, fun hc re hz => ?_⟩
  exact (spectralInvolution_facts.2.1 re).1 (hc re hz)

/-- …and the axiom-free content of the file's "RH" is genuinely conditional: for `SD x = x`
  (zero at `0`) it fails, for `SD x = (x − ½)²` it holds. -/
theorem spectralRH_independent :
    ¬ SpectralRH (fun x => x) ∧ SpectralRH (fun x => (x - 1 / 2) ^ 2) := by
  refine ⟨fun h => ?_, fun re ⟨h, _⟩ => ?_⟩
  · have := h 0 ⟨rfl, le_refl 0, zero_le_one⟩
    norm_num at this
  · have : re - 1 / 2 = 0 := pow_eq_zero_iff (two_ne_zero) |>.1 h
    linarith

/-! ### `poincare_godel_space.v` -/

/-- **Not about the Millennium problems.** `poincare_godel_space.v` *asserts* `Axiom RH_coord :
  position_RH = 0.500`, `NS_coord : … = 0.178`, `YM_coord : … = 0.333`, `BSD_coord : … = 0.500`,
  `Hodge_coord : … = 0.618`, `PNP_coord : … = 1.000`, and `poincare_structure`'s position is the
  literal `0`. The "theorems" `all_unsolved_positive_distance`, `poincare_uniquely_solved`,
  `six_problems_form_space`, `RH_BSD_equidistant_from_poincare` and `PNP_farthest_from_poincare`
  are comparisons of these literals, checked here directly (the file is inconsistent:
  `Millennium.PoincareGodel.perelman_and_unprovability_inconsistent`; these comparisons do not
  use the inconsistent pair).
  ORACLE: millennium-problems/poincare_godel_space.v : all_unsolved_positive_distance poincare_uniquely_solved six_problems_form_space RH_BSD_equidistant_from_poincare PNP_farthest_from_poincare -/
theorem poincareGodel_coordinates :
    (0 : ℝ) - 0 = 0 ∧
    (0 : ℝ) < 0.178 ∧ (0 : ℝ) < 0.333 ∧ (0 : ℝ) < 0.500 ∧ (0 : ℝ) < 0.618 ∧ (0 : ℝ) < 1.000 ∧
    (0.500 : ℝ) = 0.500 ∧
    (0.178 : ℝ) < 1.000 ∧ (0.333 : ℝ) < 1.000 ∧ (0.500 : ℝ) < 1.000 ∧ (0.618 : ℝ) < 1.000 := by
  norm_num

/-- `poincare_godel_space.v : path_starts_at_target` (`p (1 − e^{−0}) = 0`, hypothesis `p > 0`
  unused) and `problem_coordinates_from_poincare`, **strengthened**: `−ln(1 − x)` is `0` at `0`
  and positive on all of `(0, 1)` (the file checks four literals).
  ORACLE: millennium-problems/poincare_godel_space.v : path_starts_at_target problem_coordinates_from_poincare -/
theorem poincareGodel_paths :
    (∀ p : ℝ, p * (1 - Real.exp (-0)) = 0) ∧
    -Real.log (1 - 0) = 0 ∧ (∀ x : ℝ, 0 < x → x < 1 → -Real.log (1 - x) > 0) := by
  refine ⟨fun p => by simp, by simp, fun x h0 h1 => ?_⟩
  have : Real.log (1 - x) < 0 := Real.log_neg (by linarith) (by linarith)
  linarith

end TDLean.Millennium.CoqCover2
