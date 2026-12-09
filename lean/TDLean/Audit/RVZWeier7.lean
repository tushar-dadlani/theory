/-
  TDLean.Audit.RVZWeier7 -- **route T, M2: scaled models and the cube curve `Y² = X³ - 432`**
  (Classical, Audit only).

  * `shortW a b : y² = x³ + a x + b` (Mathlib `WeierstrassCurve ℂ` with `a₁ = a₂ = a₃ = 0`);
  * `scaleHom`: for `u ≠ 0`, `(x, y) ↦ (u² x, u³ y)` is an injective group hom
    `shortW a b → shortW (u⁴ a) (u⁶ b)` (`scaleHom_injective`);
  * `uniformizationScaled L u : ℂ ⧸ L →+ (y² = x³ - u⁴ (g₂/4) x - u⁶ g₃/4)`, `z ↦ (u² ℘ z, u³ ℘' z / 2)`,
    injective;
  * hexagonal lattice: `hex_g₂ : g₂(O) = 0`, `hex_g₃_ne_zero : g₃(O) ≠ 0`, and for any `u` with
    `u⁶ g₃(O) = 1728` (`exists_hex_scale`), `cubeUniformization : ℂ ⧸ O →+ (Y² = X³ - 432)(ℂ)`,
    `z ↦ (u² ℘_O z, u³ ℘'_O z / 2)`, injective (`cubeUniformization_injective`).
    (For the lattice `ΩO` with `g₃(O) = 27 Ω¹²` this is the repo's `X = 4℘/Ω²`, `Y = 4℘'/Ω³`.)
-/
import TDLean.Audit.RVZWeier5
import TDLean.Audit.RVZWeier6
import Mathlib.Analysis.Complex.Polynomial.Basic

open WeierstrassCurve

noncomputable section

namespace PeriodPair

/-- `y² = x³ + a x + b`. -/
def shortW (a b : ℂ) : WeierstrassCurve ℂ where
  a₁ := 0
  a₂ := 0
  a₃ := 0
  a₄ := a
  a₆ := b

section Scale

variable {a b a' b' u : ℂ}

@[simp] lemma shortW_a₁ : (shortW a b).a₁ = 0 := rfl
@[simp] lemma shortW_a₂ : (shortW a b).a₂ = 0 := rfl
@[simp] lemma shortW_a₃ : (shortW a b).a₃ = 0 := rfl
@[simp] lemma shortW_a₄ : (shortW a b).a₄ = a := rfl
@[simp] lemma shortW_a₆ : (shortW a b).a₆ = b := rfl

lemma scale_nonsingular (hu : u ≠ 0) (ha : a' = u ^ 4 * a) (hb : b' = u ^ 6 * b) {x y : ℂ}
    (h : (shortW a b).toAffine.Nonsingular x y) :
    (shortW a' b').toAffine.Nonsingular (u ^ 2 * x) (u ^ 3 * y) := by
  rw [Affine.nonsingular_iff'] at h ⊢
  obtain ⟨he, hn⟩ := h
  rw [Affine.equation_iff'] at he ⊢
  simp only [shortW_a₁, shortW_a₂, shortW_a₃, shortW_a₄, shortW_a₆, zero_mul, add_zero,
    zero_sub, ne_eq, neg_eq_zero, mul_eq_zero, OfNat.ofNat_ne_zero, false_or] at he hn ⊢
  subst ha hb
  refine ⟨by linear_combination u ^ 6 * he, ?_⟩
  rcases hn with hn | hn
  · left
    intro h; apply hn
    have : u ^ 4 * (3 * x ^ 2 + a) = 0 := by linear_combination h
    have h' := (mul_eq_zero.1 this).resolve_left (pow_ne_zero 4 hu)
    linear_combination h'
  · right
    intro h
    rcases h with h | h
    · exact hu (pow_eq_zero_iff (by norm_num) |>.1 h)
    · exact hn h

/-- `(x, y) ↦ (u² x, u³ y)` on points. -/
def scalePt (hu : u ≠ 0) (ha : a' = u ^ 4 * a) (hb : b' = u ^ 6 * b) :
    (shortW a b).toAffine.Point → (shortW a' b').toAffine.Point
  | .zero => 0
  | .some x y h => .some _ _ (scale_nonsingular hu ha hb h)

lemma slope_scale (hu : u ≠ 0) (ha : a' = u ^ 4 * a) (x₁ x₂ y₁ y₂ : ℂ) :
    (shortW a' b').toAffine.slope (u ^ 2 * x₁) (u ^ 2 * x₂) (u ^ 3 * y₁) (u ^ 3 * y₂) =
      u * (shortW a b).toAffine.slope x₁ x₂ y₁ y₂ := by
  subst ha
  have h2 := pow_ne_zero 2 hu
  have h3 := pow_ne_zero 3 hu
  have e1 : (u ^ 2 * x₁ = u ^ 2 * x₂) ↔ (x₁ = x₂) := mul_right_inj' h2
  have e2 : (u ^ 3 * y₁ = -(u ^ 3 * y₂) - 0 * (u ^ 2 * x₂) - 0) ↔ (y₁ = -y₂ - 0 * x₂ - 0) := by
    constructor
    · intro h; apply mul_left_cancel₀ h3; linear_combination h
    · intro h; linear_combination u ^ 3 * h
  simp only [Affine.slope, Affine.negY, shortW_a₁, shortW_a₂, shortW_a₃, shortW_a₄, e1, e2]
  split_ifs with hx hy
  · simp
  · by_cases hy1 : y₁ = 0
    · simp [hy1]
    · have : (2 : ℂ) * y₁ ≠ 0 := mul_ne_zero two_ne_zero hy1
      have hu3 : u ^ 3 * u⁻¹ ^ 3 = 1 := by rw [← mul_pow, mul_inv_cancel₀ hu, one_pow]
      field_simp
      linear_combination (x₁ ^ 2 * y₁⁻¹ * (3 / 2) + a * y₁⁻¹ * (1 / 2)) * hu3
  · have : x₁ - x₂ ≠ 0 := sub_ne_zero.2 hx
    field_simp

lemma scalePt_add (hu : u ≠ 0) (ha : a' = u ^ 4 * a) (hb : b' = u ^ 6 * b)
    (P Q : (shortW a b).toAffine.Point) :
    scalePt hu ha hb (P + Q) = scalePt hu ha hb P + scalePt hu ha hb Q := by
  classical
  rcases P with _ | ⟨x₁, y₁, h₁⟩ <;> rcases Q with _ | ⟨x₂, y₂, h₂⟩
  · rfl
  · rw [← Affine.Point.zero_def, zero_add]; exact (zero_add _).symm
  · rw [← Affine.Point.zero_def, add_zero]; exact (add_zero _).symm
  · by_cases hxy : x₁ = x₂ ∧ y₁ = (shortW a b).toAffine.negY x₂ y₂
    · rw [Affine.Point.add_of_Y_eq hxy.1 hxy.2]
      simp only [scalePt]
      refine (Affine.Point.add_of_Y_eq (by rw [hxy.1]) ?_).symm
      have := hxy.2
      simp only [Affine.negY, shortW_a₁, shortW_a₃, zero_mul, sub_zero] at this ⊢
      rw [this]; ring
    · rw [Affine.Point.add_some hxy]
      have hxy' : ¬(u ^ 2 * x₁ = u ^ 2 * x₂ ∧
          u ^ 3 * y₁ = (shortW a' b').toAffine.negY (u ^ 2 * x₂) (u ^ 3 * y₂)) := by
        rintro ⟨h1, h2⟩
        apply hxy
        refine ⟨mul_left_cancel₀ (pow_ne_zero 2 hu) h1, ?_⟩
        simp only [Affine.negY, shortW_a₁, shortW_a₃, zero_mul, sub_zero] at h2 ⊢
        apply mul_left_cancel₀ (pow_ne_zero 3 hu); linear_combination h2
      simp only [scalePt]
      rw [Affine.Point.add_some hxy']
      have hs := slope_scale (b := b) (b' := b') hu ha x₁ x₂ y₁ y₂
      congr 1
      · simp only [Affine.addX, hs, shortW_a₁, shortW_a₂]; ring
      · simp only [Affine.addY, Affine.negAddY, Affine.addX, Affine.negY, hs, shortW_a₁,
          shortW_a₂, shortW_a₃]
        ring

/-- The scaling isomorphism onto its image, as an additive map. -/
def scaleHom (hu : u ≠ 0) (ha : a' = u ^ 4 * a) (hb : b' = u ^ 6 * b) :
    (shortW a b).toAffine.Point →+ (shortW a' b').toAffine.Point where
  toFun := scalePt hu ha hb
  map_zero' := rfl
  map_add' := scalePt_add hu ha hb

lemma scaleHom_injective (hu : u ≠ 0) (ha : a' = u ^ 4 * a) (hb : b' = u ^ 6 * b) :
    Function.Injective (scaleHom hu ha hb) := by
  rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩) h
  · rfl
  · exact absurd h.symm (Affine.Point.some_ne_zero _)
  · exact absurd h (Affine.Point.some_ne_zero _)
  · change Affine.Point.some _ _ _ = Affine.Point.some _ _ _ at h
    simp only [Affine.Point.some.injEq] at h
    obtain ⟨hx, hy⟩ := h
    have hx' := mul_left_cancel₀ (pow_ne_zero 2 hu) hx
    have hy' := mul_left_cancel₀ (pow_ne_zero 3 hu) hy
    subst hx' hy'
    rfl

end Scale

variable (L : PeriodPair)

/-- **Scaled T2**: `z ↦ (u² ℘ z, u³ ℘' z / 2)`, `ℂ ⧸ L → (y² = x³ + a' x + b')` with `a' = -u⁴ g₂/4`,
`b' = -u⁶ g₃/4`. -/
def uniformizationScaled {u a' b' : ℂ} (hu : u ≠ 0) (ha : a' = u ^ 4 * (-L.g₂ / 4))
    (hb : b' = u ^ 6 * (-L.g₃ / 4)) :
    ℂ ⧸ L.lattice.toAddSubgroup →+ (shortW a' b').toAffine.Point :=
  (scaleHom hu ha hb).comp L.uniformization

lemma uniformizationScaled_injective {u a' b' : ℂ} (hu : u ≠ 0) (ha : a' = u ^ 4 * (-L.g₂ / 4))
    (hb : b' = u ^ 6 * (-L.g₃ / 4)) :
    Function.Injective (L.uniformizationScaled hu ha hb) :=
  (scaleHom_injective hu ha hb).comp L.uniformization_injective

lemma uniformizationScaled_mk {u a' b' : ℂ} (hu : u ≠ 0) (ha : a' = u ^ 4 * (-L.g₂ / 4))
    (hb : b' = u ^ 6 * (-L.g₃ / 4)) {z : ℂ} (hz : z ∉ L.lattice) :
    L.uniformizationScaled hu ha hb (z : ℂ ⧸ L.lattice.toAddSubgroup) =
      .some (u ^ 2 * L.weierstrassP z) (u ^ 3 * (L.derivWeierstrassP z / 2))
        (scale_nonsingular hu ha hb (L.nonsingular_pt hz)) := by
  change scaleHom hu ha hb (L.pt z) = _
  rw [L.pt_of_notMem hz]
  rfl

/-! ### The hexagonal lattice -/

lemma omegaHex_cube : omegaHex ^ 3 = 1 := by
  rw [pow_succ, omegaHex_sq]; linear_combination -omegaHex_sq

/-- `g₂(ℤ[ω]) = 0`. -/
theorem hex_g₂ : hexPair.g₂ = 0 := by
  have hG : hexPair.G 4 = (omegaHex ^ 4)⁻¹ * hexPair.G 4 := by
    simp only [G]
    conv_lhs => rw [← omegaEquiv.tsum_eq]
    rw [← tsum_mul_left]
    congr 1
    funext l
    simp only [omegaEquiv, Equiv.coe_fn_mk, mul_pow, mul_inv]
  have h4 : omegaHex ^ 4 = omegaHex := by
    rw [show omegaHex ^ 4 = omegaHex ^ 3 * omegaHex by ring, omegaHex_cube, one_mul]
  rw [h4, omegaHex_inv] at hG
  have hne : (2 : ℂ) + omegaHex ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp [omegaHex] at this
    norm_num at this
  have : (2 + omegaHex) * hexPair.G 4 = 0 := by linear_combination hG
  simp [g₂, (mul_eq_zero.1 this).resolve_left hne]

lemma hex_derivWeierstrassP_half : hexPair.derivWeierstrassP (1 / 2) = 0 := by
  have h := hexPair.derivWeierstrassP_add_coe (-(1 / 2)) hexOne
  simp only [hexOne, derivWeierstrassP_neg] at h
  rw [show -(1 / 2 : ℂ) + 1 = 1 / 2 by ring] at h
  linear_combination h / 2

/-- `g₃(ℤ[ω]) ≠ 0`. -/
theorem hex_g₃_ne_zero : hexPair.g₃ ≠ 0 := by
  intro h3
  have hz : (1 / 2 : ℂ) ∉ hexPair.lattice := by simpa using hexPair.ω₁_div_two_notMem_lattice
  have hd := hex_derivWeierstrassP_half
  have hsq := hexPair.derivWeierstrassP_sq (1 / 2) hz
  rw [hd, hex_g₂, h3] at hsq
  have he : hexPair.weierstrassP (1 / 2) = 0 := by
    have : hexPair.weierstrassP (1 / 2) ^ 3 = 0 := by linear_combination -hsq / 4
    exact pow_eq_zero_iff (by norm_num) |>.1 this
  exact hexPair.twelve_mul_sq_ne_g₂ hz hd (by rw [he, hex_g₂]; ring)

lemma exists_hex_scale : ∃ u : ℂ, u ^ 6 * hexPair.g₃ = 1728 := by
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (1728 / hexPair.g₃) (by norm_num : 0 < 6)
  exact ⟨u, by rw [hu]; field_simp [hex_g₃_ne_zero]⟩

lemma hex_scale_ne_zero {u : ℂ} (hu : u ^ 6 * hexPair.g₃ = 1728) : u ≠ 0 := by
  rintro rfl; norm_num at hu

/-- **T2 for the cube curve**: `ℂ ⧸ ℤ[ω] → (Y² = X³ - 432)(ℂ)`, `z ↦ (u² ℘ z, u³ ℘' z / 2)` for any `u` with
`u⁶ g₃(ℤ[ω]) = 1728`: an injective group hom. -/
def cubeUniformization {u : ℂ} (hu : u ^ 6 * hexPair.g₃ = 1728) :
    ℂ ⧸ hexPair.lattice.toAddSubgroup →+ (shortW 0 (-432)).toAffine.Point :=
  hexPair.uniformizationScaled (hex_scale_ne_zero hu) (by rw [hex_g₂]; ring)
    (by linear_combination hu / 4)

theorem cubeUniformization_injective {u : ℂ} (hu : u ^ 6 * hexPair.g₃ = 1728) :
    Function.Injective (cubeUniformization hu) :=
  hexPair.uniformizationScaled_injective _ _ _

end PeriodPair
