/-
  TDLean.Cascade.Observable -- `cascade/Observable.v` and `cascade/Example.v`: what survives
  normalisation by a global scale factor (support and within-sample order), what does not
  ("% depleted"), and the healthy/cancer worked example decided by computation.

  ORACLE: cascade/Observable.v, cascade/Example.v

  FINDINGS.
  * All results **confirmed**: `scale_invisible`, `P2_not_observable`,
    `depletion_not_obs_invariant`, `absence_observable`, `support_is_observable`,
    `order_observable`, `confinement_observable`, `broken_generator_absent_observably`, and
    every `Example` of `Example.v` (by `decide`/`rfl`, as in Rocq).
  * **Absent in Coq**: `obs_eq` is an equivalence relation (Rocq proves reflexivity and
    symmetry only); transitivity holds because positive scale factors multiply
    (`obsEq_trans`), so "observationally equal" really is a quotient.
  * **Strengthened**: `confinement_observable` needs neither `bounded n x` nor the redundant
    `bounded n (scaled c x)` over finitely supported vectors (`confinement_observable`).
-/
import TDLean.Cascade.Tower

namespace TDLean.Cascade

/-! ## The observable quotient -/

/-- `Observable.v:44 Profile`. -/
abbrev Profile := ℕ → ℕ

/-- `Observable.v:46 scaled`. -/
def scaled (c : ℕ) (x : Profile) : Profile := fun i => c * x i

/-- `Observable.v:53 obs_eq`: equal up to positive global factors. -/
def ObsEq (x y : Profile) : Prop := ∃ c d, 0 < c ∧ 0 < d ∧ ∀ i, c * x i = d * y i

/-- **Scaling is invisible** (confirmed); `obs_eq` is reflexive and symmetric (confirmed).
  ORACLE: cascade/Observable.v : scale_invisible, obs_eq_refl, obs_eq_sym -/
theorem scale_invisible (c : ℕ) (x : Profile) (hc : 0 < c) : ObsEq x (scaled c x) :=
  ⟨c, 1, hc, Nat.one_pos, fun i => by simp [scaled]⟩

/-- **Transitivity of `obs_eq`** (absent in Coq): positive factors multiply.
  ORACLE: cascade/Observable.v : obs_eq_sym -/
theorem obsEq_trans {x y z : Profile} (h₁ : ObsEq x y) (h₂ : ObsEq y z) : ObsEq x z := by
  obtain ⟨c, d, hc, hd, h⟩ := h₁
  obtain ⟨c', d', hc', hd', h'⟩ := h₂
  refine ⟨c' * c, d * d', Nat.mul_pos hc' hc, Nat.mul_pos hd hd', fun i => ?_⟩
  calc c' * c * x i = c' * (c * x i) := Nat.mul_assoc _ _ _
    _ = c' * (d * y i) := by rw [h i]
    _ = d * (c' * y i) := Nat.mul_left_comm _ _ _
    _ = d * (d' * z i) := by rw [h' i]
    _ = d * d' * z i := (Nat.mul_assoc _ _ _).symm

/-- **`obs_eq` is an equivalence relation** (Rocq proves reflexivity and symmetry only).
  ORACLE: cascade/Observable.v : obs_eq_refl, obs_eq_sym -/
theorem obsEq_equivalence : Equivalence ObsEq where
  refl _ := ⟨1, 1, Nat.one_pos, Nat.one_pos, fun _ => rfl⟩
  symm := fun ⟨c, d, hc, hd, h⟩ => ⟨d, c, hd, hc, fun i => (h i).symm⟩
  trans := obsEq_trans

/-- `Observable.v:83 n_lower`: how many of the first `n` metabolites are lower in `x`. -/
def nLower : ℕ → Profile → Profile → ℕ
  | 0, _, _ => 0
  | k + 1, x, y => (if x k < y k then 1 else 0) + nLower k x y

/-- **P2 is not observable** (confirmed): two observationally equal references against which
  the same sample scores 0% and 100% depleted.
  ORACLE: cascade/Observable.v : P2_not_observable, n_lower_all, n_lower_none -/
theorem P2_not_observable :
    ∃ (x y y' : Profile) (n : ℕ), 0 < n ∧ ObsEq y y' ∧ nLower n x y = 0 ∧ nLower n x y' = n :=
  ⟨fun _ => 1, fun _ => 1, fun _ => 2, 3, by decide,
    ⟨2, 1, by decide, by decide, fun _ => rfl⟩, by decide, by decide⟩

/-- **The depletion count is not invariant under observational equality** (confirmed).
  ORACLE: cascade/Observable.v : depletion_not_obs_invariant -/
theorem depletion_not_obs_invariant :
    ¬ ∀ n x y y', ObsEq y y' → nLower n x y = nLower n x y' := by
  intro h
  obtain ⟨x, y, y', n, hn, he, h0, h1⟩ := P2_not_observable
  have := h n x y y' he
  omega

/-- **Absence, support and within-sample order survive positive scaling** (confirmed).
  ORACLE: cascade/Observable.v : absence_observable, support_is_observable, order_observable -/
theorem scaling_preserves (c : ℕ) (x : Profile) (i j : ℕ) (hc : 0 < c) :
    (x i = 0 ↔ scaled c x i = 0) ∧ (supp x i ↔ supp (scaled c x) i) ∧
    (x i < x j ↔ scaled c x i < scaled c x j) := by
  simp only [scaled, supp]
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro h; simp [h]
    · intro h; rcases Nat.mul_eq_zero.mp h with h | h <;> omega
  · exact ⟨fun h => Nat.mul_pos hc h, fun h => Nat.pos_of_mul_pos_left h⟩
  · exact ⟨fun h => Nat.mul_lt_mul_of_pos_left h hc,
      fun h => Nat.lt_of_not_le fun h' => Nat.not_le_of_lt h (Nat.mul_le_mul_left c h')⟩

/-- Positive scaling of a finitely supported vector. -/
noncomputable def scaledF (c : ℕ) (x : ℕ →₀ ℕ) : ℕ →₀ ℕ :=
  Finsupp.mapRange (c * ·) (Nat.mul_zero c) x

theorem support_scaledF (c : ℕ) (x : ℕ →₀ ℕ) (hc : 0 < c) : (scaledF c x).support = x.support := by
  ext i
  simp only [scaledF, Finsupp.mem_support_iff, Finsupp.mapRange_apply, ne_eq, Nat.mul_eq_zero,
    not_or]
  exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩

/-- **The confinement claim is observable**: reachability is invariant under positive scaling
  (strengthened: no boundedness hypotheses).
  ORACLE: cascade/Observable.v : confinement_observable -/
theorem confinement_observable (T : Tower) (lvl c : ℕ) (x : ℕ →₀ ℕ) (hc : 0 < c) :
    x ∈ reach T lvl ↔ scaledF c x ∈ reach T lvl := by
  rw [mem_reach_iff, mem_reach_iff, support_scaledF c x hc]

/-- **A broken generator is absent observably** (confirmed).
  ORACLE: cascade/Observable.v : broken_generator_absent_observably -/
theorem broken_generator_absent_observably {T : Tower} (hwf : WF T) {lvl g m h c : ℕ}
    (x : ℕ →₀ ℕ) (hc : 0 < c) (hd : Descends T lvl g (m + 1) h) (ho : Orphan T (m + 1) h)
    (hs : g ∈ x.support) : scaledF c x ∉ reach T lvl := fun hx =>
  orphan_confines hwf x hd ho hs ((confinement_observable T lvl c x hc).mpr hx)

/-! ## `Example.v`: the healthy and the cancer cell -/

namespace Example

/-- `Example.v:46 vec3`. -/
def vec3 (a b c : ℕ) : Vec := fun i => match i with | 0 => a | 1 => b | 2 => c | _ => 0

/-- `Example.v:49 levels`. -/
def levels : ℕ → ℕ
  | 0 => 3 | 1 => 3 | 2 => 2 | _ => 0

/-- `Example.v:53 bridge1`: elemental compositions of pyruvate, acetyl-CoA, lactate. -/
def bridge1 : ℕ → Option Vec
  | 0 => some (vec3 3 4 3) | 1 => some (vec3 2 3 1) | 2 => some (vec3 3 6 3) | _ => none

/-- `Example.v:62 br_healthy`. -/
def brHealthy : ℕ → ℕ → Option Vec
  | 1, g => bridge1 g
  | 2, 0 => some (vec3 1 1 0)
  | 2, 1 => some (vec3 1 0 1)
  | _, _ => none

/-- `Example.v:75 br_cancer`: acetyl-CoA (level 1, generator 1) is orphaned. -/
def brCancer : ℕ → ℕ → Option Vec
  | 1, 1 => none
  | 1, g => bridge1 g
  | 2, 0 => some (vec3 1 1 0)
  | 2, 1 => some (vec3 1 0 1)
  | _, _ => none

def Healthy : Tower := ⟨levels, brHealthy⟩
def Cancer : Tower := ⟨levels, brCancer⟩

theorem vec3_bounded (a b c : ℕ) : Bounded 3 (vec3 a b c) := by
  intro i hi
  match i, hi with
  | _ + 3, _ => rfl

theorem wf_healthy : WF Healthy := by
  intro lvl g v h
  match lvl, g, h with
  | 0, 0, h | 0, 1, h | 0, 2, h => cases h; exact vec3_bounded _ _ _
  | 1, 0, h | 1, 1, h => cases h; exact vec3_bounded _ _ _
  | 0, _ + 3, h => cases h
  | 1, _ + 2, h => cases h
  | _ + 2, _, h => cases h

theorem wf_cancer : WF Cancer := by
  intro lvl g v h
  match lvl, g, h with
  | 0, 0, h | 0, 2, h => cases h; exact vec3_bounded _ _ _
  | 1, 0, h | 1, 1, h => cases h; exact vec3_bounded _ _ _
  | 0, 1, h => cases h
  | 0, _ + 3, h => cases h
  | 1, _ + 2, h => cases h
  | _ + 2, _, h => cases h

/-- **The worked example, decided by computation** (confirmed): in the healthy cell all three
  molecules and both pathways are coherent; in the cancer cell acetyl-CoA is orphaned and
  broken, pyruvate and lactate are untouched, TCA is broken and fermentation survives.
  ORACLE: cascade/Example.v : healthy_pyruvate, healthy_acetylCoA, healthy_lactate,
  healthy_TCA, healthy_fermentation, cancer_orphan, cancer_acetylCoA_broken, cancer_pyruvate,
  cancer_lactate, cancer_TCA_broken, cancer_fermentation_ok -/
theorem example_decided :
    (Coh Healthy 1 0 ∧ Coh Healthy 1 1 ∧ Coh Healthy 1 2 ∧ Coh Healthy 2 0 ∧ Coh Healthy 2 1) ∧
    (Orphan Cancer 1 1 ∧ Broken Cancer 1 1 ∧ Coh Cancer 1 0 ∧ Coh Cancer 1 2 ∧
      Broken Cancer 2 0 ∧ Coh Cancer 2 1) := by
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem tca_descends : Descends Cancer 2 0 (0 + 1) 1 :=
  .step (vec3 1 1 0) rfl (show 0 < vec3 1 1 0 1 by decide) (.refl _ _)

/-- **TCA is broken via the general theorem; nothing built on TCA is reachable, even after
  any positive rescaling** (confirmed).
  ORACLE: cascade/Example.v : cancer_TCA_via_cascade, cancer_cannot_reach_TCA,
  cancer_TCA_absent_observably -/
theorem cancer_TCA :
    Broken Cancer 2 0 ∧ Finsupp.single 0 1 ∉ reach Cancer 2 ∧
    ∀ c, 0 < c → scaledF c (Finsupp.single 0 1) ∉ reach Cancer 2 := by
  have hs : (0 : ℕ) ∈ (Finsupp.single 0 1 : ℕ →₀ ℕ).support := by simp
  refine ⟨(broken_iff_orphan wf_cancer 2 0).mpr ⟨0, 1, tca_descends, rfl⟩,
    orphan_confines wf_cancer _ tca_descends rfl hs, fun c hc => ?_⟩
  exact broken_generator_absent_observably wf_cancer _ hc tca_descends rfl hs

end Example

end TDLean.Cascade
