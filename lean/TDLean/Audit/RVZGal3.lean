/-
  TDLean.Audit.RVZGal3 -- **route T, T3: the complex `p`-torsion of `Y² = X³ − 432`** (Classical, Audit only).

  For `u` with `u⁶ g₃(ℤ[ω]) = 1728` and `p ≠ 0`:

  * `weierstrassP_hex_mul_omega : ℘_O(ωz) = ω ℘_O(z)`, `derivWeierstrassP_hex_mul_omega : ℘'_O(ωz) = ℘'_O(z)`;
  * `QC hu p : ℤ × ℤ →+ E₁(ℂ)`, `(a, b) ↦ cubeUniformization ((a + bω)/p)` (transported to Mathlib's
    `E1.baseChange ℂ`), with
    - `QC_ker : QC x = 0 ↔ p ∣ a ∧ p ∣ b`,
    - `QC_some : QC x = (u² ℘_O(z), u³ ℘'_O(z)/2)` for `x ≢ 0`, `z = (a + bω)/p`,
    - `QC_omega : QC (ω x) = [ω] (QC x)`, `[ω](X, Y) = (ωX, Y)`.
-/
import TDLean.Audit.RVZGal2
import TDLean.Audit.RVZWeier7

open Polynomial WeierstrassCurve

noncomputable section

set_option linter.unusedSectionVars false

namespace TDLean.Audit.RVZGal

open TDLean.Audit.RVZEdsBridge PeriodPair

/-! ### `ω`-symmetry of `℘_O` -/

lemma omegaHex_sq_inv : (omegaHex ^ 2)⁻¹ = omegaHex :=
  inv_eq_of_mul_eq_one_right (by rw [← pow_succ, omegaHex_cube])

lemma one_div_sq_omega (a : ℂ) : 1 / (omegaHex * a) ^ 2 = omegaHex * (1 / a ^ 2) := by
  rw [mul_pow, one_div, mul_inv, omegaHex_sq_inv, one_div]

lemma two_div_cube_omega (a : ℂ) : 2 / (omegaHex * a) ^ 3 = 2 / a ^ 3 := by
  rw [mul_pow, omegaHex_cube, one_mul]

/-- `℘_O(ωz) = ω ℘_O(z)`. -/
theorem weierstrassP_hex_mul_omega (z : ℂ) :
    hexPair.weierstrassP (omegaHex * z) = omegaHex * hexPair.weierstrassP z := by
  simp only [weierstrassP]
  rw [← omegaEquiv.tsum_eq, ← tsum_mul_left]
  congr 1
  funext l
  simp only [omegaEquiv, Equiv.coe_fn_mk]
  rw [← mul_sub, one_div_sq_omega, one_div_sq_omega]
  ring

/-- `℘'_O(ωz) = ℘'_O(z)`. -/
theorem derivWeierstrassP_hex_mul_omega (z : ℂ) :
    hexPair.derivWeierstrassP (omegaHex * z) = hexPair.derivWeierstrassP z := by
  simp only [derivWeierstrassP]
  rw [← omegaEquiv.tsum_eq]
  congr 2
  funext l
  simp only [omegaEquiv, Equiv.coe_fn_mk]
  rw [← mul_sub, two_div_cube_omega]

/-! ### Transport to `E1.baseChange ℂ` -/

lemma E1_baseChange_C : E1.baseChange ℂ = shortW 0 (-432) := by
  ext <;> simp [E1, shortW]

/-- Transport of points along an equality of curves. -/
def castHom {W W' : WeierstrassCurve ℂ} (h : W = W') : W.toAffine.Point →+ W'.toAffine.Point :=
  h ▸ AddMonoidHom.id _

lemma castHom_some {W W' : WeierstrassCurve ℂ} (h : W = W') {x y : ℂ}
    (hxy : W.toAffine.Nonsingular x y) :
    castHom h (.some x y hxy) = .some x y (h ▸ hxy) := by
  subst h; rfl

lemma castHom_injective {W W' : WeierstrassCurve ℂ} (h : W = W') :
    Function.Injective (castHom h) := by
  subst h; exact fun _ _ e ↦ e

/-! ### The torsion map -/

/-- `(a, b) ↦ (a + bω)/p`. -/
def zHom (p : ℕ) : ℤ × ℤ →+ ℂ where
  toFun x := (x.1 + x.2 * omegaHex) / p
  map_zero' := by simp
  map_add' x y := by simp only [Prod.fst_add, Prod.snd_add, Int.cast_add]; ring

lemma zHom_apply (p : ℕ) (x : ℤ × ℤ) : zHom p x = (x.1 + x.2 * omegaHex) / p := rfl

/-- `Q(a, b) = cubeUniformization ((a + bω)/p)`, as a point of `E1.baseChange ℂ`. -/
def QC {u : ℂ} (hu : u ^ 6 * hexPair.g₃ = 1728) (p : ℕ) : ℤ × ℤ →+ Pt ℂ :=
  (castHom E1_baseChange_C.symm).comp
    ((cubeUniformization hu).comp ((QuotientAddGroup.mk' _).comp (zHom p)))

lemma zHom_mem_iff {p : ℕ} (hp : p ≠ 0) (x : ℤ × ℤ) :
    zHom p x ∈ hexPair.lattice ↔ (p : ℤ) ∣ x.1 ∧ (p : ℤ) ∣ x.2 := by
  have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast hp
  constructor
  · intro h
    obtain ⟨m, n, hmn⟩ := mem_lattice.1 h
    simp only [hexPair_ω₁, hexPair_ω₂, zHom_apply, mul_one] at hmn
    have e : ((p * m - x.1 : ℤ) : ℂ) + ((p * n - x.2 : ℤ) : ℂ) * omegaHex = 0 := by
      push_cast
      field_simp at hmn
      linear_combination hmn
    have hli := LinearIndependent.pair_iff.1 hexPair.indep (p * m - x.1 : ℤ) (p * n - x.2 : ℤ)
    have e' : ((p * m - x.1 : ℤ) : ℝ) • hexPair.ω₁ + ((p * n - x.2 : ℤ) : ℝ) • hexPair.ω₂ = 0 := by
      simp only [hexPair_ω₁, hexPair_ω₂, Complex.real_smul]
      rw [← e]; push_cast; ring
    obtain ⟨h1, h2⟩ := hli e'
    have h1' : (p : ℤ) * m - x.1 = 0 := by exact_mod_cast h1
    have h2' : (p : ℤ) * n - x.2 = 0 := by exact_mod_cast h2
    exact ⟨⟨m, by linarith⟩, ⟨n, by linarith⟩⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    refine mem_lattice.2 ⟨a, b, ?_⟩
    simp only [hexPair_ω₁, hexPair_ω₂, zHom_apply, ha, hb]
    push_cast
    field_simp

variable {u : ℂ} (hu : u ^ 6 * hexPair.g₃ = 1728) {p : ℕ}

lemma QC_apply (x : ℤ × ℤ) :
    QC hu p x = castHom E1_baseChange_C.symm
      (cubeUniformization hu ((zHom p x : ℂ) : ℂ ⧸ hexPair.lattice.toAddSubgroup)) := rfl

theorem QC_ker (hp : p ≠ 0) (x : ℤ × ℤ) : QC hu p x = 0 ↔ (p : ℤ) ∣ x.1 ∧ (p : ℤ) ∣ x.2 := by
  rw [← zHom_mem_iff hp, QC_apply, ← map_zero (castHom E1_baseChange_C.symm),
    (castHom_injective _).eq_iff, ← map_zero (cubeUniformization hu),
    (cubeUniformization_injective hu).eq_iff, QuotientAddGroup.eq_zero_iff]
  rfl

theorem QC_some (hp : p ≠ 0) {x : ℤ × ℤ} (hx : ¬ ((p : ℤ) ∣ x.1 ∧ (p : ℤ) ∣ x.2)) :
    ∃ h, QC hu p x = .some (u ^ 2 * hexPair.weierstrassP (zHom p x))
      (u ^ 3 * (hexPair.derivWeierstrassP (zHom p x) / 2)) h := by
  have hz : zHom p x ∉ hexPair.lattice := fun h ↦ hx ((zHom_mem_iff hp x).1 h)
  rw [QC_apply]
  unfold cubeUniformization
  rw [uniformizationScaled_mk _ _ _ _ hz, castHom_some]
  exact ⟨_, rfl⟩

lemma zHom_omulω (x : ℤ × ℤ) : zHom p (omulω x) = omegaHex * zHom p x := by
  simp only [zHom_apply, omulω]
  push_cast
  rw [mul_div_assoc']
  congr 1
  linear_combination (-(x.2 : ℂ)) * omegaHex_sq

theorem QC_omega (hp : p ≠ 0) (x : ℤ × ℤ) : QC hu p (omulω x) = omegaPt omegaHex (QC hu p x) := by
  by_cases hx : (p : ℤ) ∣ x.1 ∧ (p : ℤ) ∣ x.2
  · have h0 : QC hu p x = 0 := (QC_ker hu hp x).2 hx
    have h1 : QC hu p (omulω x) = 0 := by
      rw [QC_ker hu hp]
      obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hx
      exact ⟨⟨-b, by simp [omulω, hb]⟩, ⟨a - b, by simp [omulω, ha, hb]; ring⟩⟩
    rw [h0, h1]; rfl
  · have hx' : ¬ ((p : ℤ) ∣ (omulω x).1 ∧ (p : ℤ) ∣ (omulω x).2) := by
      rintro ⟨h1, h2⟩
      apply hx
      simp only [omulω] at h1 h2
      have hb : (p : ℤ) ∣ x.2 := by simpa using h1
      exact ⟨by simpa using dvd_add h2 hb, hb⟩
    obtain ⟨h1, e1⟩ := QC_some hu hp hx
    obtain ⟨h2, e2⟩ := QC_some hu hp hx'
    rw [e1, e2, omegaPt_some omegaHex_cube]
    apply some_eq_some
    · rw [zHom_omulω, weierstrassP_hex_mul_omega]; ring
    · rw [zHom_omulω, derivWeierstrassP_hex_mul_omega]

end TDLean.Audit.RVZGal

/-! Axioms. -/
#print axioms TDLean.Audit.RVZGal.QC_ker
#print axioms TDLean.Audit.RVZGal.QC_some
#print axioms TDLean.Audit.RVZGal.QC_omega
