/-
  TDLean.Audit.RVZGal4 -- **route T, T3: `T_p³ ∈ ℚ`** (Classical, Audit only).

  `AQ = algebraicClosure ℚ ℂ` (the algebraic numbers in `ℂ`, Galois over `ℚ` by Mathlib's infinite Galois
  theory).  The complex `p`-torsion `QC hu p x` (`RVZGal3`) has algebraic coordinates (`X` is a root of
  `preΨ_p ≠ 0`, and `Y² = X³ − 432`), so it lifts to `QA : ℤ × ℤ →+ E₁(AQ)` with the same kernel and
  `QA(ωx) = [ω] QA(x)`.  The generic `Tgen_cube_fixed` (`RVZGal2`) over `AQ` then gives

    `Tgen_cube_rat : ∃ q : ℚ, (Σ_{x ≠ 0 mod p} χ(x)/(X(QC x) − 12))³ = q`

  for every `χ : ℤ × ℤ → ℂ` with `IsChi p χ` and every odd `p`.
-/
import TDLean.Audit.RVZGal3
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.AlgebraicClosure

open Polynomial WeierstrassCurve

noncomputable section

set_option linter.unusedSectionVars false

namespace TDLean.Audit.RVZGal

open TDLean.Audit.RVZEdsBridge PeriodPair

/-- The algebraic numbers inside `ℂ`. -/
abbrev AQ : IntermediateField ℚ ℂ := algebraicClosure ℚ ℂ

/-- The inclusion `AQ → ℂ`. -/
abbrev ιA : AQ →+* ℂ := algebraMap AQ ℂ

lemma ιA_injective : Function.Injective ιA := Subtype.val_injective

lemma ιA_apply (z : AQ) : ιA z = (z : ℂ) := rfl

noncomputable instance : DecidableEq AQ := Classical.decEq _

lemma charZero_of_field {F : Type*} [Field F] (f : F →+* ℂ) : CharZero F := f.charZero

/-- `CharZero AQ`, stated through the `Field` structure (the path the generic lemmas use). -/
@[reducible] def aqCharZero := charZero_of_field (F := AQ) (algebraMap AQ ℂ)

attribute [instance] aqCharZero

open Classical in
/-- Lift an algebraic complex number to `AQ` (junk `0` otherwise). -/
def algLift (z : ℂ) : AQ := if h : IsIntegral ℚ z then ⟨z, h⟩ else 0

lemma ιA_algLift {z : ℂ} (h : IsIntegral ℚ z) : ιA (algLift z) = z := by
  simp [algLift, dif_pos h, ιA_apply]

/-! ### Lifting points with algebraic coordinates -/

/-- Nonsingularity on `E₁` over a field (elaborated generically, so that the `ℤ`-algebra structure is the
one coming from the field structure). -/
abbrev NS (F : Type*) [Field F] (x y : F) : Prop := (E1.baseChange F).toAffine.Nonsingular x y

open Classical in
/-- Lift a point of `E₁(ℂ)` to `E₁(AQ)` (junk `0` if the coordinates are not algebraic). -/
def liftPt : Pt ℂ → Pt AQ
  | .zero => 0
  | .some x y _ =>
    if h : NS AQ (algLift x) (algLift y) then .some _ _ h else 0

lemma pmap_liftPt {x y : ℂ} (h : (E1.baseChange ℂ).toAffine.Nonsingular x y) (hx : IsIntegral ℚ x)
    (hy : IsIntegral ℚ y) : pmap ιA (liftPt (.some x y h)) = .some x y h := by
  have hn : NS AQ (algLift x) (algLift y) := by
    rw [E1F_nonsingular_iff] at h
    rw [NS, E1F_nonsingular_iff]
    apply ιA_injective
    rw [map_pow, ιA_algLift hy, h]
    refine Eq.trans ?_ (map_sub ιA _ _).symm
    rw [map_pow, ιA_algLift hx, map_ofNat]
  simp only [liftPt, dif_pos hn]
  obtain ⟨h', e⟩ := pmap_some ιA hn
  rw [e]
  exact some_eq_some (ιA_algLift hx) (ιA_algLift hy)

/-- The `X`- and `Y`-coordinates of an odd-order torsion point of `E₁(ℂ)` are algebraic. -/
lemma isIntegral_of_torsion (m : ℕ) {x y : ℂ} (h : (E1.baseChange ℂ).toAffine.Nonsingular x y)
    (ht : ((2 * m + 1 : ℕ) : ℤ) • (Affine.Point.some x y h : Pt ℂ) = 0) :
    IsIntegral ℚ x ∧ IsIntegral ℚ y := by
  have h0 := ((E1.baseChange ℂ).zsmul_some_eq_zero_iff_preΨ_odd h m).1 ht
  set g := (E1.baseChange ℚ).preΨ ((2 * m + 1 : ℕ) : ℤ)
  have hg0 : g ≠ 0 := WeierstrassCurve.preΨ_ne_zero _ (by norm_cast)
  have hmap : g.map (algebraMap ℚ ℂ) = (E1.baseChange ℂ).preΨ ((2 * m + 1 : ℕ) : ℤ) := by
    rw [← map_preΨ]
    congr 1
  have hx : IsIntegral ℚ x := by
    refine IsAlgebraic.isIntegral ⟨g, hg0, ?_⟩
    rw [aeval_def, eval₂_eq_eval_map, hmap, h0]
  refine ⟨hx, ?_⟩
  have hy2 : y ^ 2 = x ^ 3 - 432 := (E1F_nonsingular_iff.1 h)
  refine IsIntegral.of_pow (n := 2) two_pos ?_
  rw [hy2]
  have h432 : IsIntegral ℚ (432 : ℂ) := by
    have := isIntegral_algebraMap (R := ℚ) (A := ℂ) (x := 432)
    rwa [map_ofNat] at this
  exact (hx.pow 3).sub h432

/-! ### The lifted torsion map -/

variable {u : ℂ} (hu : u ^ 6 * hexPair.g₃ = 1728) {p : ℕ} (m : ℕ) (hpm : p = 2 * m + 1)

include hpm in
lemma pmap_liftPt_QC (x : ℤ × ℤ) : pmap ιA (liftPt (QC hu p x)) = QC hu p x := by
  have hp : p ≠ 0 := by omega
  have ht : ((2 * m + 1 : ℕ) : ℤ) • QC hu p x = 0 := by rw [← hpm]; exact psmul_Q _ (QC_ker hu hp) x
  generalize QC hu p x = R at ht ⊢
  rcases R with _ | ⟨X, Y, h⟩
  · rfl
  · obtain ⟨hX, hY⟩ := isIntegral_of_torsion m h ht
    exact pmap_liftPt h hX hY

omit hpm in
/-- `QC` lifted to the algebraic numbers. -/
def QA (m' : ℕ) (hpm' : p = 2 * m' + 1) : ℤ × ℤ →+ Pt AQ where
  toFun x := liftPt (QC hu p x)
  map_zero' := by rw [map_zero]; rfl
  map_add' x y := by
    apply pmap_injective ιA
    show pmap ιA (liftPt (QC hu p (x + y))) = pmap ιA (liftPt (QC hu p x) + liftPt (QC hu p y))
    rw [map_add (pmap ιA), pmap_liftPt_QC hu m' hpm', pmap_liftPt_QC hu m' hpm',
      pmap_liftPt_QC hu m' hpm', map_add]

include hpm in
lemma pmap_QA (x : ℤ × ℤ) : pmap ιA (QA hu m hpm x) = QC hu p x :=
  pmap_liftPt_QC hu m hpm x

include hpm in
lemma QA_ker (x : ℤ × ℤ) : QA hu m hpm x = 0 ↔ (p : ℤ) ∣ x.1 ∧ (p : ℤ) ∣ x.2 := by
  rw [← QC_ker hu (p := p) (by omega), ← pmap_QA hu m hpm, ← map_zero (pmap ιA),
    (pmap_injective ιA).eq_iff]

lemma isIntegral_omegaHex : IsIntegral ℚ omegaHex :=
  ⟨X ^ 2 + X + 1, by monicity!, by
    simp only [eval₂_add, eval₂_pow, eval₂_X, eval₂_one]
    linear_combination omegaHex_sq⟩

/-- `ω ∈ AQ`. -/
def ωA : AQ := algLift omegaHex

lemma ιA_ωA : ιA ωA = omegaHex := ιA_algLift isIntegral_omegaHex

lemma ωA_eq : ωA ^ 2 + ωA + 1 = 0 := by
  apply ιA_injective
  rw [map_add, map_add, map_pow, ιA_ωA, map_one, map_zero]
  linear_combination omegaHex_sq

include hpm in
lemma QA_omega (x : ℤ × ℤ) : QA hu m hpm (omulω x) = omegaPt ωA (QA hu m hpm x) := by
  apply pmap_injective ιA
  rw [pmap_omegaPt _ (cube_of_w ωA_eq), pmap_QA hu m hpm, pmap_QA hu m hpm, ιA_ωA,
    QC_omega hu (by omega)]

/-! ### The character, lifted -/

lemma isIntegral_of_chi {c : ℂ} (h : c = 0 ∨ c ^ 3 = 1) (R : Type*) [CommRing R] [Algebra R ℂ] :
    IsIntegral R c := by
  refine ⟨X ^ 4 - X, by monicity!, ?_⟩
  simp only [eval₂_sub, eval₂_pow, eval₂_X]
  rcases h with h | h
  · rw [h]; ring
  · linear_combination c * h

lemma IsChi.zero_or_cube {c : ℤ × ℤ → ℂ} (hc : IsChi p c) (x : ℤ × ℤ) :
    c x = 0 ∨ c x ^ 3 = 1 := by
  by_cases h : (p : ℤ) ∣ onrm x
  · exact Or.inl (hc.zero x h)
  · exact Or.inr (hc.cube x h)

/-- The character with values in `AQ`. -/
def chiA (c : ℤ × ℤ → ℂ) (x : ℤ × ℤ) : AQ := algLift (c x)

lemma ιA_chiA {c : ℤ × ℤ → ℂ} (hc : IsChi p c) (x : ℤ × ℤ) : ιA (chiA c x) = c x :=
  ιA_algLift (isIntegral_of_chi (hc.zero_or_cube x) ℚ)

lemma IsChi.lift {c : ℤ × ℤ → ℂ} (hc : IsChi p c) : IsChi p (chiA c) where
  per x y h1 h2 := ιA_injective (by rw [ιA_chiA hc, ιA_chiA hc, hc.per x y h1 h2])
  mul x y := ιA_injective (by rw [map_mul, ιA_chiA hc, ιA_chiA hc, ιA_chiA hc, hc.mul])
  triv t ht := ιA_injective (by rw [ιA_chiA hc, hc.triv t ht, map_one])
  zero x hx := ιA_injective (by rw [ιA_chiA hc, hc.zero x hx, map_zero])
  cube x hx := ιA_injective (by rw [map_pow, ιA_chiA hc, hc.cube x hx, map_one])

/-! ### `T³ ∈ ℚ` -/

include hpm in
lemma ιA_Tgen {c : ℤ × ℤ → ℂ} (hc : IsChi p c) :
    ιA (Tgen p (QA hu m hpm) (chiA c)) = Tgen p (QC hu p) c := by
  rw [Tgen, Tgen, map_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [map_div₀]
  congr 1
  · exact ιA_chiA hc x
  · rw [← pmap_QA hu m hpm, xc_pmap]
    exact (map_sub ιA _ _).trans (congrArg _ (map_ofNat ιA 12))

include hpm in
/-- **T3.** `T³` is rational. -/
theorem Tgen_cube_rat {c : ℤ × ℤ → ℂ} (hc : IsChi p c) :
    ∃ q : ℚ, Tgen p (QC hu p) c ^ 3 = q := by
  set t := Tgen p (QA hu m hpm) (chiA c)
  have hfix : ∀ σ : Gal(AQ/ℚ), σ (t ^ 3) = t ^ 3 := fun σ ↦
    Tgen_cube_fixed (QA hu m hpm) m hpm (QA_ker hu m hpm) ωA_eq (QA_omega hu m hpm) hc.lift
      σ.toRingEquiv
  obtain ⟨q, hq⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (t ^ 3)).2 hfix
  refine ⟨q, ?_⟩
  rw [← ιA_Tgen hu m hpm hc, ← map_pow, ← hq]
  rfl

end TDLean.Audit.RVZGal

/-! Axioms. -/
#print axioms TDLean.Audit.RVZGal.Tgen_cube_rat
