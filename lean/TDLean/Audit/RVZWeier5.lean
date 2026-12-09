/-
  TDLean.Audit.RVZWeier5 -- **route T, M2, piece 4b: T2 uniformisation** (Classical, Audit only).

  For a `PeriodPair L` let `E_L : y² = x³ - (g₂/4) x - g₃/4` (`PeriodPair.curve`, Mathlib's
  `WeierstrassCurve ℂ` with `a₁ = a₂ = a₃ = 0`). Then

  * `pt z = (℘ z, ℘' z / 2)` for `z ∉ L` and `pt z = 0` for `z ∈ L` (`PeriodPair.pt`);
  * `pt_add : pt (z + w) = pt z + pt w` (the group law of `E_L(ℂ)`, all cases: generic chord via the
    `ζ`-addition theorem, tangent via the doubling identity, inverse points via `℘` even / `℘'` odd);
  * `ptHom : ℂ →+ E_L(ℂ)` and `uniformization : ℂ ⧸ L →+ E_L(ℂ)`;
  * `pt_eq_zero_iff : pt z = 0 ↔ z ∈ L`, `pt_injective_mod : pt z = pt w → z - w ∈ L`,
    `uniformization_injective`.

  Scaling (for the cube curve): with `u ≠ 0`, `(X, Y) = (u² ℘, u³ ℘'/2)` maps `E_L` onto
  `Y² = X³ - u⁴ (g₂/4) X - u⁶ g₃/4`; for `g₂ = 0` and `u⁶ g₃ = 1728` this is `Y² = X³ - 432`, and
  `u = 2/Ω` gives the repo's `X = 4℘/Ω²`, `Y = 4℘'/Ω³` when `g₃(L) = 27 Ω⁶`.
-/
import TDLean.Audit.RVZWeier4
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point

open Filter Topology Set WeierstrassCurve

noncomputable section

namespace PeriodPair

variable (L : PeriodPair)

/-- The curve `y² = x³ - (g₂/4) x - g₃/4`. -/
def curve : WeierstrassCurve ℂ where
  a₁ := 0
  a₂ := 0
  a₃ := 0
  a₄ := -L.g₂ / 4
  a₆ := -L.g₃ / 4

@[simp] lemma curve_a₁ : L.curve.a₁ = 0 := rfl
@[simp] lemma curve_a₂ : L.curve.a₂ = 0 := rfl
@[simp] lemma curve_a₃ : L.curve.a₃ = 0 := rfl
@[simp] lemma curve_a₄ : L.curve.a₄ = -L.g₂ / 4 := rfl
@[simp] lemma curve_a₆ : L.curve.a₆ = -L.g₃ / 4 := rfl

lemma nonsingular_pt {z : ℂ} (hz : z ∉ L.lattice) :
    L.curve.toAffine.Nonsingular (L.weierstrassP z) (L.derivWeierstrassP z / 2) := by
  rw [Affine.nonsingular_iff']
  refine ⟨?_, ?_⟩
  · rw [Affine.equation_iff']
    simp only [curve_a₁, curve_a₂, curve_a₃, curve_a₄, curve_a₆]
    have := L.derivWeierstrassP_sq z hz
    linear_combination this / 4
  · simp only [curve_a₁, curve_a₂, curve_a₃, curve_a₄, zero_mul, add_zero, zero_sub]
    by_cases hd : L.derivWeierstrassP z = 0
    · left
      have := L.twelve_mul_sq_ne_g₂ hz hd
      intro h
      apply this
      linear_combination -4 * h
    · right
      intro h
      apply hd
      linear_combination h

/-- The uniformisation map `z ↦ (℘ z, ℘' z / 2)` (and `L ↦ 0`). -/
def pt (z : ℂ) : L.curve.toAffine.Point := by
  classical
  exact if hz : z ∈ L.lattice then 0 else .some _ _ (L.nonsingular_pt hz)

lemma pt_of_mem {z : ℂ} (hz : z ∈ L.lattice) : L.pt z = 0 := by
  simp [pt, hz]

lemma pt_of_notMem {z : ℂ} (hz : z ∉ L.lattice) : L.pt z = .some _ _ (L.nonsingular_pt hz) := by
  simp [pt, hz]

lemma some_congr {x y x' y' : ℂ} {h : L.curve.toAffine.Nonsingular x y}
    {h' : L.curve.toAffine.Nonsingular x' y'} (hx : x = x') (hy : y = y') :
    (Affine.Point.some x y h : L.curve.toAffine.Point) = .some x' y' h' := by
  subst hx hy; rfl

lemma pt_add_mem (z : ℂ) {l : ℂ} (hl : l ∈ L.lattice) : L.pt (z + l) = L.pt z := by
  by_cases hz : z ∈ L.lattice
  · rw [L.pt_of_mem hz, L.pt_of_mem (add_mem hz hl)]
  · have hzl : z + l ∉ L.lattice := L.add_coe_notMem hz ⟨l, hl⟩
    rw [L.pt_of_notMem hz, L.pt_of_notMem hzl]
    exact L.some_congr (L.weierstrassP_add_coe z ⟨l, hl⟩)
      (by rw [show l = ((⟨l, hl⟩ : L.lattice) : ℂ) from rfl, L.derivWeierstrassP_add_coe z ⟨l, hl⟩])

lemma weierstrassP_neg_add_mem (z : ℂ) {l : ℂ} (hl : l ∈ L.lattice) :
    L.weierstrassP (-z + l) = L.weierstrassP z := by
  rw [show l = ((⟨l, hl⟩ : L.lattice) : ℂ) from rfl, L.weierstrassP_add_coe, weierstrassP_neg]

lemma derivWeierstrassP_neg_add_mem (z : ℂ) {l : ℂ} (hl : l ∈ L.lattice) :
    L.derivWeierstrassP (-z + l) = -L.derivWeierstrassP z := by
  rw [show l = ((⟨l, hl⟩ : L.lattice) : ℂ) from rfl, L.derivWeierstrassP_add_coe,
    derivWeierstrassP_neg]

/-- The chord/tangent step: once the slope is `A(z,w)`, the sum is `pt (z + w)`. -/
lemma some_add_eq {z w : ℂ} (hz : z ∉ L.lattice) (hw : w ∉ L.lattice) (hzw : z + w ∉ L.lattice)
    {s : ℂ} (hs : s = L.zetaAdd z w) {h : L.curve.toAffine.Nonsingular
      (L.curve.toAffine.addX (L.weierstrassP z) (L.weierstrassP w) s)
      (L.curve.toAffine.addY (L.weierstrassP z) (L.weierstrassP w) (L.derivWeierstrassP z / 2) s)} :
    L.pt (z + w) = .some _ _ h := by
  rw [L.pt_of_notMem hzw]
  have h2 := L.weierstrassP_add_eq hz hw hzw
  have h3 := L.derivWeierstrassP_add_eq hz hw hzw
  refine L.some_congr ?_ ?_
  · simp only [Affine.addX, curve_a₁, curve_a₂, zero_mul, add_zero, sub_zero, hs]
    exact h2
  · simp only [Affine.addY, Affine.negAddY, Affine.negY, Affine.addX, curve_a₁, curve_a₂,
      curve_a₃, zero_mul, add_zero, sub_zero, hs]
    rw [← h2, h3]; ring

/-- **The group law.** -/
theorem pt_add (z w : ℂ) : L.pt (z + w) = L.pt z + L.pt w := by
  classical
  by_cases hz : z ∈ L.lattice
  · rw [L.pt_of_mem hz, zero_add, add_comm, L.pt_add_mem w hz]
  by_cases hw : w ∈ L.lattice
  · rw [L.pt_of_mem hw, add_zero, L.pt_add_mem z hw]
  rw [L.pt_of_notMem hz, L.pt_of_notMem hw]
  by_cases hzw : z + w ∈ L.lattice
  · rw [L.pt_of_mem hzw]
    have hw' : w = -z + (z + w) := by ring
    refine (Affine.Point.add_of_Y_eq ?_ ?_).symm
    · rw [hw', L.weierstrassP_neg_add_mem z hzw]
    · simp only [Affine.negY, curve_a₁, curve_a₃, zero_mul, sub_zero]
      rw [hw', L.derivWeierstrassP_neg_add_mem z hzw]; ring
  by_cases hx : L.weierstrassP z = L.weierstrassP w
  · -- `w ≡ z`
    have hzw' : z - w ∈ L.lattice := (L.weierstrassP_eq_imp hz hw hx).resolve_right hzw
    have hwz : w = z + -(z - w) := by ring
    have hy' : L.derivWeierstrassP w = L.derivWeierstrassP z := by
      rw [hwz, show -(z - w) = ((⟨-(z - w), neg_mem hzw'⟩ : L.lattice) : ℂ) from rfl,
        L.derivWeierstrassP_add_coe]
    have h2z : z + z ∉ L.lattice := fun h ↦ hzw (by
      rw [show z + w = (z + z) - (z - w) by ring]; exact sub_mem h hzw')
    by_cases hd : L.derivWeierstrassP z = 0
    · exact absurd (L.add_self_mem_of_derivWeierstrassP_eq_zero hz hd) h2z
    have hyne : L.derivWeierstrassP z / 2 ≠
        L.curve.toAffine.negY (L.weierstrassP w) (L.derivWeierstrassP w / 2) := by
      simp only [Affine.negY, curve_a₁, curve_a₃, zero_mul, sub_zero, hy']
      intro h; apply hd; linear_combination h
    rw [Affine.Point.add_of_Y_ne hyne]
    refine L.some_add_eq hz hw (by simpa using hzw) ?_
    rw [Affine.slope_of_Y_ne hx hyne]
    have hA : L.zetaAdd z w = L.zetaAdd z z := by
      rw [L.zetaAdd_comm, hwz,
        show -(z - w) = ((⟨-(z - w), neg_mem hzw'⟩ : L.lattice) : ℂ) from rfl,
        L.zetaAdd_add_coe hz h2z]
    have hdbl := L.two_mul_zetaAdd_self hz h2z
    rw [L.deriv_derivWeierstrassP hz hd] at hdbl
    rw [hA]
    simp only [Affine.negY, curve_a₁, curve_a₂, curve_a₃, curve_a₄, zero_mul, sub_zero, add_zero,
      mul_zero]
    field_simp
    linear_combination -4 * hdbl
  · rw [Affine.Point.add_of_X_ne hx]
    refine L.some_add_eq hz hw (by simpa using hzw) ?_
    rw [Affine.slope_of_X_ne hx]
    have h1 := L.two_mul_zetaAdd_mul hz hw (by simpa using hzw)
    have hne : L.weierstrassP z - L.weierstrassP w ≠ 0 := sub_ne_zero.2 hx
    field_simp
    linear_combination -h1

lemma pt_zero : L.pt 0 = 0 := L.pt_of_mem (zero_mem _)

/-- The uniformisation as an additive map `ℂ → E_L(ℂ)`. -/
def ptHom : ℂ →+ L.curve.toAffine.Point where
  toFun := L.pt
  map_zero' := L.pt_zero
  map_add' := L.pt_add

lemma ptHom_apply (z : ℂ) : L.ptHom z = L.pt z := rfl

lemma pt_eq_zero_iff {z : ℂ} : L.pt z = 0 ↔ z ∈ L.lattice := by
  refine ⟨fun h ↦ ?_, L.pt_of_mem⟩
  by_contra hz
  rw [L.pt_of_notMem hz] at h
  exact Affine.Point.some_ne_zero _ h

/-- **T2**: `ℂ / L → E_L(ℂ)`, `z ↦ (℘ z, ℘' z / 2)`. -/
def uniformization : ℂ ⧸ L.lattice.toAddSubgroup →+ L.curve.toAffine.Point :=
  QuotientAddGroup.lift L.lattice.toAddSubgroup L.ptHom fun z hz ↦ by
    simpa [ptHom_apply] using L.pt_of_mem hz

@[simp] lemma uniformization_mk (z : ℂ) :
    L.uniformization (z : ℂ ⧸ L.lattice.toAddSubgroup) = L.pt z := rfl

/-- `pt z = pt w → z ≡ w (mod L)`. -/
theorem pt_injective_mod {z w : ℂ} (h : L.pt z = L.pt w) : z - w ∈ L.lattice := by
  have := L.pt_add z (-w)
  have hneg : L.pt (-w) = -L.pt w := by
    have h' := L.pt_add w (-w)
    rw [add_neg_cancel, L.pt_zero] at h'
    exact (neg_eq_of_add_eq_zero_right h'.symm).symm
  rw [hneg, h, add_neg_cancel, ← sub_eq_add_neg] at this
  exact L.pt_eq_zero_iff.1 this

theorem uniformization_injective : Function.Injective L.uniformization := by
  intro a b hab
  induction a using QuotientAddGroup.induction_on with | H z => ?_
  induction b using QuotientAddGroup.induction_on with | H w => ?_
  rw [uniformization_mk, uniformization_mk] at hab
  rw [QuotientAddGroup.eq]
  have := L.pt_injective_mod hab
  simpa [neg_add_eq_sub] using neg_mem this

end PeriodPair
