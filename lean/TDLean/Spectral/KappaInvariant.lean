/-
  TDLean.Spectral.KappaInvariant

  ORACLE: spectral-theory/KappaInvariant.v

  The Rocq file imports `ClosedSystems.v` (in `00-foundations/`), so the parts of it that
  `KappaInvariant.v` uses — the record `ClosedSystem`, `CSMorphism`, `cs_id`, `cs_compose` and
  `TerminalCS` — are transcribed here first.

  WHAT THE ROCQ FILE PROVES. `kappa C := geometry/N` is positive (`kappa_pos`); a
  `CSKappaMorphism` is a bare state map plus the equation `kappa C1 = kappa C2`, closed under
  identity and composition (`csk_id`, `csk_compose`, which are `Lemma`s producing data);
  `Lambda := 1` is positive (`Lambda_pos`); `cs_Delta C := kappa C · Lambda` is positive
  (`cs_Delta_pos`). Five results, all transcribed and proved below. It also *states*, as a
  `Definition … : Prop` (not an axiom, not a theorem), the "central conjecture"
  `kappa_eq_kappa_star`: for every family `F` and parameter `t`,
  `kappa (csf_system F t) = deriv (csf_logZ F) t / deriv (csf_logN F) t`, with `deriv` a
  section variable (an arbitrary operator `(ℝ → ℝ) → ℝ → ℝ`).

  mathlib identifications.
  * `ClosedSystem` with `CSMorphism` is a category (`instCategory`): identity and composition
    are `cs_id`, `cs_compose`, and the laws hold definitionally. The state functor
    `stateFunctor : ClosedSystem ⥤ Type` is faithful on the nose: `homEquiv` identifies
    `CSMorphism C1 C2 ≃ (C1.cs_state → C2.cs_state)`.
  * `csk_id`/`csk_compose` are identity/composition of the wide subcategory cut out by the
    equivalence relation `kappa C1 = kappa C2`; `nonempty_CSKappaMorphism_iff` says exactly
    that kappa morphisms exist iff a bare one exists and the kappas agree.

  FINDINGS.
  * **`kappa_eq_kappa_star` is FALSE for every choice of `deriv`** (`not_kappa_eq_kappa_star`).
    `kappa_star_at F t` depends only on the fields `csf_logZ`, `csf_logN`, while
    `csf_system` is an independent field of `CSFamily`; two constant families with the same
    `logZ`, `logN` but systems of kappa `1` and `2` force `1 = 2`. So the "central
    conjecture" is refuted by the record's own design, not open.
  * `Lambda` is `1`, so `cs_Delta C = kappa C` (`cs_Delta_eq_kappa`); `cs_Delta_pos` is
    `kappa_pos` restated.
  * (Dependency, recorded for completeness.) `ClosedSystems.v` declares
    `Axiom terminal_universal : ∀ C, CSMorphism C TerminalCS`; it is provable — the constant
    map to `unit` (`terminal_universal`). `KappaInvariant.v` does not use it.

  Axioms: the standard three (`propext`, `Classical.choice`, `Quot.sound`), entering through
  `ℝ`; Rocq's file is over classical `Reals` too.
-/
import Mathlib.CategoryTheory.Types.Basic
import Mathlib.Data.Real.Basic

namespace TDLean.Spectral.KappaInvariant

/-! ### Transcribed dependency: `00-foundations/ClosedSystems.v` -/

/-- Transcription of `ClosedSystems.v : ClosedSystem` (dependency of KappaInvariant.v). -/
structure ClosedSystem : Type 1 where
  cs_state : Type
  cs_Z : ℝ
  cs_N : ℝ
  cs_geometry : ℝ
  cs_Z_pos : 0 < cs_Z
  cs_N_pos : 0 < cs_N
  cs_geo_pos : 0 < cs_geometry

/-- Transcription of `ClosedSystems.v : CSMorphism`. -/
structure CSMorphism (C1 C2 : ClosedSystem) : Type where
  csm_map : C1.cs_state → C2.cs_state

/-- Transcription of `ClosedSystems.v : cs_id`. -/
def cs_id (C : ClosedSystem) : CSMorphism C C := ⟨fun x => x⟩

/-- Transcription of `ClosedSystems.v : cs_compose`. -/
def cs_compose (C1 C2 C3 : ClosedSystem) (f : CSMorphism C1 C2) (g : CSMorphism C2 C3) :
    CSMorphism C1 C3 :=
  ⟨fun x => g.csm_map (f.csm_map x)⟩

/-- Transcription of `ClosedSystems.v : TerminalCS`. -/
def TerminalCS : ClosedSystem := ⟨Unit, 1, 1, 1, one_pos, one_pos, one_pos⟩

/-- `ClosedSystems.v` has `Axiom terminal_universal`; it is provable (constant map). -/
def terminal_universal (C : ClosedSystem) : CSMorphism C TerminalCS := ⟨fun _ => ()⟩

open CategoryTheory

/-- `ClosedSystem` with bare morphisms is a category; the laws are definitional. -/
instance instCategory : Category ClosedSystem where
  Hom := CSMorphism
  id := cs_id
  comp f g := cs_compose _ _ _ f g

/-- The forgetful (state) functor to `Type`. -/
def stateFunctor : ClosedSystem ⥤ Type where
  obj C := C.cs_state
  map f := f.csm_map

/-- Bare morphisms are exactly state maps. -/
def homEquiv (C1 C2 : ClosedSystem) : CSMorphism C1 C2 ≃ (C1.cs_state → C2.cs_state) where
  toFun f := f.csm_map
  invFun g := ⟨g⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : stateFunctor.Faithful where
  map_injective {C1 C2} _ _ h := (homEquiv C1 C2).injective h

/-! ### The kappa invariant -/

/-- ORACLE (definition): spectral-theory/KappaInvariant.v : kappa. `geometry / N`. -/
noncomputable def kappa (C : ClosedSystem) : ℝ := C.cs_geometry / C.cs_N

/-- ORACLE: spectral-theory/KappaInvariant.v : kappa_pos. -/
theorem kappa_pos (C : ClosedSystem) : kappa C > 0 :=
  div_pos C.cs_geo_pos C.cs_N_pos

/-- ORACLE (definition): spectral-theory/KappaInvariant.v : CSKappaMorphism. -/
structure CSKappaMorphism (C1 C2 : ClosedSystem) : Type where
  cskm_base : CSMorphism C1 C2
  cskm_preserve : kappa C1 = kappa C2

/-- ORACLE: spectral-theory/KappaInvariant.v : csk_id. (A Rocq `Lemma` producing data.) -/
def csk_id (C : ClosedSystem) : CSKappaMorphism C C := ⟨cs_id C, rfl⟩

/-- ORACLE: spectral-theory/KappaInvariant.v : csk_compose. (A Rocq `Lemma` producing data.) -/
def csk_compose (C1 C2 C3 : ClosedSystem) (f : CSKappaMorphism C1 C2)
    (g : CSKappaMorphism C2 C3) : CSKappaMorphism C1 C3 :=
  ⟨cs_compose C1 C2 C3 f.cskm_base g.cskm_base, f.cskm_preserve.trans g.cskm_preserve⟩

/-- Kappa morphisms exist iff a bare one exists and the kappas agree. -/
theorem nonempty_CSKappaMorphism_iff (C1 C2 : ClosedSystem) :
    Nonempty (CSKappaMorphism C1 C2) ↔ Nonempty (CSMorphism C1 C2) ∧ kappa C1 = kappa C2 :=
  ⟨fun ⟨f⟩ => ⟨⟨f.cskm_base⟩, f.cskm_preserve⟩, fun ⟨⟨f⟩, h⟩ => ⟨⟨f, h⟩⟩⟩

/-! ### Families and `kappa_star` -/

/-- ORACLE (definition): spectral-theory/KappaInvariant.v : CSFamily. -/
structure CSFamily : Type 1 where
  csf_system : ℝ → ClosedSystem
  csf_logZ : ℝ → ℝ
  csf_logN : ℝ → ℝ

/-- ORACLE (definition): spectral-theory/KappaInvariant.v : kappa_star_at. `deriv` is the
Rocq section variable, an arbitrary operator. -/
noncomputable def kappa_star_at (deriv : (ℝ → ℝ) → ℝ → ℝ) (F : CSFamily) (t : ℝ) : ℝ :=
  deriv F.csf_logZ t / deriv F.csf_logN t

/-- ORACLE (definition): spectral-theory/KappaInvariant.v : kappa_eq_kappa_star.
The Rocq "central conjecture", a `Prop`-valued definition parametrised by `deriv`. -/
def kappa_eq_kappa_star (deriv : (ℝ → ℝ) → ℝ → ℝ) : Prop :=
  ∀ (F : CSFamily) (t : ℝ), kappa (F.csf_system t) = kappa_star_at deriv F t

/-- A closed system with kappa `2`. -/
def twoCS : ClosedSystem := ⟨Unit, 1, 1, 2, one_pos, one_pos, two_pos⟩

/-- ORACLE: spectral-theory/KappaInvariant.v : kappa_eq_kappa_star.
**FALSE for every operator `deriv`.** `kappa_star_at` reads only `csf_logZ`, `csf_logN`, so
the constant families at `TerminalCS` (kappa `1`) and `twoCS` (kappa `2`) with the same
log-data would force `1 = 2`. -/
theorem not_kappa_eq_kappa_star (deriv : (ℝ → ℝ) → ℝ → ℝ) : ¬ kappa_eq_kappa_star deriv := by
  intro h
  have h1 := h ⟨fun _ => TerminalCS, fun _ => 0, fun _ => 0⟩ 0
  have h2 := h ⟨fun _ => twoCS, fun _ => 0, fun _ => 0⟩ 0
  simp only [kappa_star_at] at h1 h2
  rw [← h2] at h1
  norm_num [kappa, TerminalCS, twoCS] at h1

/-! ### `Lambda` and `Delta` -/

/-- ORACLE (definition): spectral-theory/KappaInvariant.v : Lambda. -/
def Lambda : ℝ := 1

/-- ORACLE: spectral-theory/KappaInvariant.v : Lambda_pos. -/
theorem Lambda_pos : Lambda > 0 := one_pos

/-- ORACLE (definition): spectral-theory/KappaInvariant.v : cs_Delta. -/
noncomputable def cs_Delta (C : ClosedSystem) : ℝ := kappa C * Lambda

/-- Since `Lambda = 1`, `cs_Delta` is `kappa`. -/
theorem cs_Delta_eq_kappa (C : ClosedSystem) : cs_Delta C = kappa C := by
  simp [cs_Delta, Lambda]

/-- ORACLE: spectral-theory/KappaInvariant.v : cs_Delta_pos. (Equal to `kappa_pos`, by
`cs_Delta_eq_kappa`.) -/
theorem cs_Delta_pos (C : ClosedSystem) : cs_Delta C > 0 :=
  mul_pos (kappa_pos C) Lambda_pos

end TDLean.Spectral.KappaInvariant
