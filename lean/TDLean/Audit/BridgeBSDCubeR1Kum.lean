import TDLean.Audit.BridgeBSDCubeR1Low
import Mathlib.Algebra.QuadraticAlgebra.Defs

/-!
# `x³ + y³ = p`: the descent map `E(ℚ) → K^×/K^×³` is a homomorphism (classical)

`K = ℚ(√−3)` as mathlib's `QuadraticAlgebra ℚ (−3) 0` (`⟨u, v⟩ = u + v√−3`), `δ = 12p√−3`
(`δ² = −432p²`), `ω = (−1 + √−3)/2`. For an affine point `(X, Y)` of `Ecs p : Y² = X³ − 432p²`,
`κ(Y) = Y + δ`, and **`ClsX ξ p Y k`**: `κ(Y) = ξᵏ γ³` for some `γ ∈ K` (`Cls p Y k` for
`ξ = ω`, the case of an inert `p ≡ 2 (mod 3)`).

* `prod_id`: on a line `y = ℓx + n` through three points of `y² = x³ + D` (with `d² = D`),
  `(y₁ + d)(y₂ + d)(y₃ + d) = (n + d)³` (the function `y + δ` has divisor `3(T) − 3(O)`);
* `line_rel`: the third intersection of the chord / tangent with mathlib's `addX`;
* **`cls_neg`**: `Cls p Y k → Cls p (−Y) (2k)`;
* **`cls_add`**: `R₁ + R₂ = R₃` (affine) and `ClsX ξ p y₁ k₁`, `ClsX ξ p y₂ k₂` give
  `ClsX ξ p y₃ (k₁ + k₂)`.

No uniqueness of the class is needed: the class is carried by representatives.

Classical tier.
-/

namespace TDLean.Audit.BridgeBSDCubeR1Alg

open WeierstrassCurve WeierstrassCurve.Affine TDLean.Audit.BSDSMinimal
open TDLean.Audit.BridgeBSDCubeRank (Ecs)

abbrev KQ := QuadraticAlgebra ℚ (-3) 0

/-- The rationals inside `K`. -/
def cK (r : ℚ) : KQ := ⟨r, 0⟩

/-- `ω = (−1 + √−3)/2`. -/
def omK : KQ := ⟨-1 / 2, 1 / 2⟩

/-- `κ(Y) = Y + 12p√−3`. -/
def kap (p : ℕ) (Y : ℚ) : KQ := ⟨Y, 12 * p⟩

def dK (p : ℕ) : KQ := ⟨0, 12 * p⟩

/-- The conjugate. -/
def cjK (g : KQ) : KQ := ⟨g.re, -g.im⟩

/-- The norm `u² + 3v²`. -/
def nK (g : KQ) : ℚ := g.re ^ 2 + 3 * g.im ^ 2

/-- The class with respect to a base `ξ ∈ K`: `Y + δ = ξᵏ γ³`. -/
def ClsX (xi : KQ) (p : ℕ) (Y : ℚ) (k : ℕ) : Prop := ∃ g : KQ, kap p Y = xi ^ k * g ^ 3

/-- **The class**: `Y + δ = ωᵏ γ³`. -/
def Cls (p : ℕ) (Y : ℚ) (k : ℕ) : Prop := ClsX omK p Y k

theorem cK_add (r s : ℚ) : cK (r + s) = cK r + cK s := by ext <;> simp [cK]
theorem cK_mul (r s : ℚ) : cK (r * s) = cK r * cK s := by ext <;> simp [cK]
theorem cK_neg (r : ℚ) : cK (-r) = -cK r := by ext <;> simp [cK]
theorem one_eqK : (1 : KQ) = ⟨1, 0⟩ := rfl
theorem cK_one : cK 1 = 1 := rfl
theorem cK_pow (r : ℚ) (n : ℕ) : cK (r ^ n) = cK r ^ n := by
  induction n with
  | zero => simp [cK_one]
  | succ n ih => rw [pow_succ, cK_mul, ih, pow_succ]

theorem kap_eq (p : ℕ) (Y : ℚ) : kap p Y = cK Y + dK p := by ext <;> simp [kap, cK, dK]

theorem dK_sq (p : ℕ) : dK p ^ 2 = cK (-(432 * (p : ℚ) ^ 2)) := by
  ext <;> simp [dK, cK, pow_two] <;> ring

theorem om_cube : omK ^ 3 = 1 := by
  rw [one_eqK]; ext <;> simp [omK, pow_succ] <;> norm_num

theorem mul_cjK (g : KQ) : g * cjK g = cK (nK g) := by
  ext <;> simp [cjK, nK, cK] <;> ring

theorem cjK_mul (g h : KQ) : cjK (g * h) = cjK g * cjK h := by
  ext <;> simp [cjK] <;> ring

theorem cK_inv {q : ℚ} (hq : q ≠ 0) : cK q * cK q⁻¹ = 1 := by
  rw [← cK_mul, mul_inv_cancel₀ hq, cK_one]

theorem om_pow_mul (k : ℕ) : omK ^ k * omK ^ (2 * k) = 1 := by
  rw [← pow_add, show k + 2 * k = 3 * k by ring, pow_mul, om_cube, one_pow]

/-- `κ(−Y) κ(Y) = −X³` on the curve. -/
theorem kap_neg_mul {p : ℕ} {X Y : ℚ} (h : Y ^ 2 = X ^ 3 - 432 * (p : ℚ) ^ 2) :
    kap p (-Y) * kap p Y = cK (-X ^ 3) := by
  ext
  · simp [kap, cK]; linear_combination -h
  · simp [kap, cK]; ring

theorem nK_ne {g : KQ} (hg : g ≠ 0) : nK g ≠ 0 := by
  intro h0
  apply hg
  have h1 : g.re ^ 2 + 3 * g.im ^ 2 = 0 := h0
  have hr : g.re = 0 := by nlinarith [sq_nonneg g.re, sq_nonneg g.im]
  have hi : g.im = 0 := by nlinarith [sq_nonneg g.re, sq_nonneg g.im]
  ext <;> simp [hr, hi]

theorem kap_ne (p : ℕ) (hp : p ≠ 0) (Y : ℚ) : kap p Y ≠ 0 := by
  intro h
  have := congrArg QuadraticAlgebra.im h
  simp [kap] at this
  exact hp this

/-- **Negation**: `Cls p Y k → Cls p (−Y) (2k)`. -/
theorem cls_neg {p : ℕ} (hp : p ≠ 0) {X Y : ℚ} (h : Y ^ 2 = X ^ 3 - 432 * (p : ℚ) ^ 2) {k : ℕ}
    (hc : Cls p Y k) : Cls p (-Y) (2 * k) := by
  obtain ⟨g, hg⟩ := hc
  have hg0 : g ≠ 0 := by
    intro e; apply kap_ne p hp Y; rw [hg, e]; ring
  have hn := nK_ne hg0
  refine ⟨cK (-X / nK g) * cjK g, ?_⟩
  have e1 := kap_neg_mul h
  rw [hg] at e1
  -- multiply out by ω^{2k} (cj g)³
  have key : kap p (-Y) * (omK ^ k * omK ^ (2 * k)) * (g * cjK g) ^ 3 =
      cK (-X ^ 3) * omK ^ (2 * k) * cjK g ^ 3 := by
    rw [← e1]; ring
  rw [om_pow_mul, mul_cjK, mul_one] at key
  have hinv := cK_inv hn
  calc kap p (-Y) = kap p (-Y) * (cK (nK g) * cK (nK g)⁻¹) ^ 3 := by rw [hinv]; ring
    _ = (kap p (-Y) * cK (nK g) ^ 3) * cK (nK g)⁻¹ ^ 3 := by ring
    _ = cK (-X ^ 3) * omK ^ (2 * k) * cjK g ^ 3 * cK (nK g)⁻¹ ^ 3 := by rw [key]
    _ = omK ^ (2 * k) * (cK (-X / nK g) * cjK g) ^ 3 := by
      rw [div_eq_mul_inv, cK_mul, cK_neg, cK_neg, cK_pow]; ring

/-- **The line identity.** -/
theorem prod_id {R : Type*} [CommRing R] (l n d D x1 x2 x3 : R) (hd : d ^ 2 = D)
    (h1 : x1 + x2 + x3 = l ^ 2) (h2 : x1 * x2 + x1 * x3 + x2 * x3 = -2 * l * n)
    (h3 : x1 * x2 * x3 = n ^ 2 - D) :
    (l * x1 + n + d) * (l * x2 + n + d) * (l * x3 + n + d) = (n + d) ^ 3 := by
  linear_combination l ^ 3 * h3 + l ^ 2 * (n + d) * h2 + l * (n + d) ^ 2 * h1 + l ^ 3 * hd

/-- The symmetric functions of the three intersection points of the line `y = ℓx + n` with
`y² = x³ + D`, for a chord (`x₁ ≠ x₂`) or a tangent (`x₁ = x₂`, `2y₁ℓ = 3x₁²`). -/
theorem line_rel {l n D x1 x2 x3 : ℚ} (e1 : (l * x1 + n) ^ 2 = x1 ^ 3 + D)
    (e2 : (l * x2 + n) ^ 2 = x2 ^ 3 + D) (hx3 : x3 = l ^ 2 - x1 - x2)
    (ht : x1 ≠ x2 ∨ (x1 = x2 ∧ 2 * (l * x1 + n) * l = 3 * x1 ^ 2)) :
    x1 * x2 + x1 * x3 + x2 * x3 = -2 * l * n ∧ x1 * x2 * x3 = n ^ 2 - D := by
  subst hx3
  have E1 : (-2 * l * n - (x1 * x2 + x1 * (l ^ 2 - x1 - x2) + x2 * (l ^ 2 - x1 - x2))) * x1 +
      (D - n ^ 2 + x1 * x2 * (l ^ 2 - x1 - x2)) = 0 := by linear_combination -e1
  have E2 : (-2 * l * n - (x1 * x2 + x1 * (l ^ 2 - x1 - x2) + x2 * (l ^ 2 - x1 - x2))) * x2 +
      (D - n ^ 2 + x1 * x2 * (l ^ 2 - x1 - x2)) = 0 := by linear_combination -e2
  have hc1 : -2 * l * n - (x1 * x2 + x1 * (l ^ 2 - x1 - x2) + x2 * (l ^ 2 - x1 - x2)) = 0 := by
    rcases ht with hne | ⟨heq, htan⟩
    · have : (-2 * l * n - (x1 * x2 + x1 * (l ^ 2 - x1 - x2) + x2 * (l ^ 2 - x1 - x2))) *
          (x1 - x2) = 0 := by linear_combination E1 - E2
      exact (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr hne)
    · subst heq; linear_combination -htan
  refine ⟨by linear_combination -hc1, ?_⟩
  rw [hc1, zero_mul, zero_add] at E1
  linear_combination E1

/-- The class of the third point. -/
theorem cls_core {xi : KQ} {p : ℕ} (hp : p ≠ 0) {l n x1 x2 x3 y1 y2 y3 : ℚ} (hy1 : y1 = l * x1 + n)
    (hy2 : y2 = l * x2 + n) (hy3 : -y3 = l * x3 + n) (h1 : x1 + x2 + x3 = l ^ 2)
    (h2 : x1 * x2 + x1 * x3 + x2 * x3 = -2 * l * n)
    (h3 : x1 * x2 * x3 = n ^ 2 - -(432 * (p : ℚ) ^ 2))
    (hc3 : y3 ^ 2 = x3 ^ 3 - 432 * (p : ℚ) ^ 2) {k1 k2 : ℕ} (c1 : ClsX xi p y1 k1)
    (c2 : ClsX xi p y2 k2) : ClsX xi p y3 (k1 + k2) := by
  obtain ⟨g1, e1⟩ := c1
  obtain ⟨g2, e2⟩ := c2
  have P := prod_id (cK l) (cK n) (dK p) (cK (-(432 * (p : ℚ) ^ 2))) (cK x1) (cK x2) (cK x3)
    (dK_sq p) (by ext <;> simp [cK, pow_two] <;> linear_combination h1)
    (by ext <;> simp [cK, QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat] <;>
      linear_combination h2)
    (by ext <;> simp [cK, pow_two] <;> linear_combination h3)
  have k1' : cK l * cK x1 + cK n + dK p = kap p y1 := by rw [kap_eq, hy1, cK_add, cK_mul]
  have k2' : cK l * cK x2 + cK n + dK p = kap p y2 := by rw [kap_eq, hy2, cK_add, cK_mul]
  have k3' : cK l * cK x3 + cK n + dK p = kap p (-y3) := by rw [kap_eq, hy3, cK_add, cK_mul]
  rw [k1', k2', k3'] at P
  set q : ℚ := n ^ 2 + 432 * (p : ℚ) ^ 2
  have hq : q ≠ 0 := by
    have : (0 : ℚ) < (p : ℚ) := by exact_mod_cast Nat.pos_of_ne_zero hp
    have : 0 < q := by simp only [q]; positivity
    exact this.ne'
  have hm : (cK n + dK p) * (cK n - dK p) = cK q := by
    ext <;> simp [cK, dK, q] <;> ring
  have hN := kap_neg_mul hc3
  refine ⟨cK (-x3 / q) * g1 * g2 * (cK n - dK p), ?_⟩
  -- κ(y3) (n+δ)³ = κ(y3) κ(−y3) κ(y1) κ(y2) = −x3³ ω^{k1+k2} (g1 g2)³
  have key : kap p y3 * cK q ^ 3 =
      cK (-x3 ^ 3) * xi ^ (k1 + k2) * (g1 * g2 * (cK n - dK p)) ^ 3 := by
    rw [← hm]
    calc kap p y3 * ((cK n + dK p) * (cK n - dK p)) ^ 3
        = kap p y3 * (cK n + dK p) ^ 3 * (cK n - dK p) ^ 3 := by ring
      _ = kap p y3 * (kap p y1 * kap p y2 * kap p (-y3)) * (cK n - dK p) ^ 3 := by rw [P]
      _ = (kap p (-y3) * kap p y3) * kap p y1 * kap p y2 * (cK n - dK p) ^ 3 := by ring
      _ = cK (-x3 ^ 3) * xi ^ (k1 + k2) * (g1 * g2 * (cK n - dK p)) ^ 3 := by
        rw [hN, e1, e2]; ring
  have hinv := cK_inv hq
  calc kap p y3 = kap p y3 * (cK q * cK q⁻¹) ^ 3 := by rw [hinv]; ring
    _ = (kap p y3 * cK q ^ 3) * cK q⁻¹ ^ 3 := by ring
    _ = cK (-x3 ^ 3) * xi ^ (k1 + k2) * (g1 * g2 * (cK n - dK p)) ^ 3 * cK q⁻¹ ^ 3 := by
      rw [key]
    _ = xi ^ (k1 + k2) * (cK (-x3 / q) * g1 * g2 * (cK n - dK p)) ^ 3 := by
      rw [div_eq_mul_inv, cK_mul, cK_neg, cK_neg, cK_pow]; ring

/-- **The class is additive** on affine sums. -/
theorem cls_add {xi : KQ} {p : ℕ} (hp : p ≠ 0) {x1 y1 x2 y2 x3 y3 : ℚ}
    {h1 : (Ecs p).toAffine.Nonsingular x1 y1} {h2 : (Ecs p).toAffine.Nonsingular x2 y2}
    {h3 : (Ecs p).toAffine.Nonsingular x3 y3}
    (e : Point.some x1 y1 h1 + Point.some x2 y2 h2 = Point.some x3 y3 h3) {k1 k2 : ℕ}
    (c1 : ClsX xi p y1 k1) (c2 : ClsX xi p y2 k2) : ClsX xi p y3 (k1 + k2) := by
  have q1 := eqn_of_nsC h1
  have q2 := eqn_of_nsC h2
  have q3 := eqn_of_nsC h3
  have hxy : ¬(x1 = x2 ∧ y1 = (Ecs p).toAffine.negY x2 y2) := by
    intro hh
    rw [Point.add_of_Y_eq hh.1 hh.2] at e
    exact Point.some_ne_zero _ e.symm
  rw [Point.add_some hxy] at e
  simp only [Point.some.injEq] at e
  obtain ⟨ex, ey⟩ := e
  set l := (Ecs p).toAffine.slope x1 x2 y1 y2 with hl
  have hx3 : x3 = l ^ 2 - x1 - x2 := by rw [← ex]; simp only [addX, Ecs, EQ]; ring
  have hy3 : -y3 = l * x3 + (y1 - l * x1) := by
    rw [← ey, ← ex]; simp only [addY, negY, negAddY, addX, Ecs, EQ]; ring
  -- `y₂ = ℓ x₂ + n` and the chord / tangent condition
  have hlines : y2 = l * x2 + (y1 - l * x1) ∧
      (x1 ≠ x2 ∨ (x1 = x2 ∧ 2 * (l * x1 + (y1 - l * x1)) * l = 3 * x1 ^ 2)) := by
    by_cases hx : x1 = x2
    · have hy : y1 ≠ (Ecs p).toAffine.negY x2 y2 := fun hy => hxy ⟨hx, hy⟩
      have hyy := Y_eq_of_Y_ne h1.1 h2.1 hx hy
      have hs := slope_of_Y_ne hx hy (W := (Ecs p).toAffine)
      have hne : y1 - (Ecs p).toAffine.negY x1 y1 ≠ 0 := by
        rw [sub_ne_zero]; rw [← hx] at hy; rwa [← hyy] at hy
      rw [← hl] at hs
      simp only [negY, Ecs, EQ] at hs hne
      have hy0 : y1 ≠ 0 := by intro h0; apply hne; rw [h0]; ring
      refine ⟨by rw [← hyy, ← hx]; ring, Or.inr ⟨hx, ?_⟩⟩
      rw [hs, show y1 - (-y1 - 0 * x1 - 0) = 2 * y1 by ring]
      field_simp
      ring
    · have hs := slope_of_X_ne hx (W := (Ecs p).toAffine) (y₁ := y1) (y₂ := y2)
      rw [← hl] at hs
      have hd : x1 - x2 ≠ 0 := sub_ne_zero.mpr hx
      refine ⟨?_, Or.inl hx⟩
      rw [hs]; field_simp; ring
  obtain ⟨hy2, ht⟩ := hlines
  have e1 : (l * x1 + (y1 - l * x1)) ^ 2 = x1 ^ 3 + -(432 * (p : ℚ) ^ 2) := by
    rw [show l * x1 + (y1 - l * x1) = y1 by ring, q1]; ring
  have e2 : (l * x2 + (y1 - l * x1)) ^ 2 = x2 ^ 3 + -(432 * (p : ℚ) ^ 2) := by
    rw [← hy2, q2]; ring
  obtain ⟨r2, r3⟩ := line_rel e1 e2 hx3 ht
  exact cls_core hp (by ring) hy2 hy3 (by rw [hx3]; ring) r2 r3 q3 c1 c2

end TDLean.Audit.BridgeBSDCubeR1Alg

/-- info: 'TDLean.Audit.BridgeBSDCubeR1Alg.cls_add' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDCubeR1Alg.cls_add
