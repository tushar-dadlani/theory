import TDLean.Audit.BridgeBSDCubeR2Img
import TDLean.Audit.BridgeBSDCubeR2Grp
import TDLean.Audit.BridgeBSDCubeMW

/-!
# `x³ + y³ = p`: the descent homomorphism `E(ℚ) → (ℤ/3)²` and rank two (classical)

For `Ecs p : Y² = X³ − 432p²` and `ξ ∈ K = ℚ(√−3)` such that every affine point has
`κ(Y) = Y + 12p√−3 ∈ ξ^{k₁} ω^{k₂} K^×³` (`BridgeBSDCubeR2Img.img_split2`) and the eight elements
`ξ^{e₁} ω^{e₂}`, `(e₁, e₂) ∈ {0,1,2}² ∖ {0}`, are not cubes in `K`:

* `clsG_add`, `clsG_neg`: the class is additive (the line identity of `BridgeBSDCubeR1Kum`, for an
  arbitrary class `c`) and `κ(−Y) ∈ c⁻¹ K^×³`;
* `not_cube_of`: a certificate that `c ∈ K` is not a cube: `N(c) = N₀³`, `2 Re c = C ∈ ℤ`, and the
  monic cubic `t³ − 3N₀t − C` (satisfied by `t = 2 Re γ` if `γ³ = c`) has no root modulo some `ℓ`
  (a rational root of a monic integer polynomial is an integer, `int_root`);
* `cls_uniq`: the exponents `(k₁, k₂)` are unique mod `3`;
* **`clHom`**: the class as a homomorphism `E(ℚ) →+ (ℤ/3)²`, with kernel in `3E(ℚ)` (`clHom_ker`,
  from `BridgeBSDCubeR1Trip.cls_zero_trip`);
* `no_three_tors`: `E(ℚ)` has no `3`-torsion (`ψ₃ ≠ 0` at rational points, `BridgeBSDCubeMW`);
* **`rank_two_of`**: two points `P₁, P₂` with independent classes give `rank E(ℚ) = 2`
  (`rank ≥ 2` from `rank_ge_two_of_hom`; Mordell–Weil from `fg_of_descent` with the `9`-element
  cover `{aP₁ + bP₂}`; `rank ≤ 2` from `rank_le_two_of_hom`).

Classical tier.
-/

namespace TDLean.Audit.BridgeBSDCubeR2

open WeierstrassCurve WeierstrassCurve.Affine TDLean.Audit.BSDSMinimal
open TDLean.Audit.BridgeBSDCubeRank (Ecs)
open TDLean.Audit.BridgeBSDCubeR1Alg TDLean.Audit.BridgeBSDCubeMW

/-! ## Additivity -/

theorem clsG_core {c1 c2 : KQ} {p : ℕ} (hp : p ≠ 0) {l n x1 x2 x3 y1 y2 y3 : ℚ}
    (hy1 : y1 = l * x1 + n) (hy2 : y2 = l * x2 + n) (hy3 : -y3 = l * x3 + n)
    (h1 : x1 + x2 + x3 = l ^ 2) (h2 : x1 * x2 + x1 * x3 + x2 * x3 = -2 * l * n)
    (h3 : x1 * x2 * x3 = n ^ 2 - -(432 * (p : ℚ) ^ 2))
    (hc3 : y3 ^ 2 = x3 ^ 3 - 432 * (p : ℚ) ^ 2) (cl1 : ClsG c1 p y1) (cl2 : ClsG c2 p y2) :
    ClsG (c1 * c2) p y3 := by
  obtain ⟨g1, e1⟩ := cl1
  obtain ⟨g2, e2⟩ := cl2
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
  have key : kap p y3 * cK q ^ 3 =
      cK (-x3 ^ 3) * (c1 * c2) * (g1 * g2 * (cK n - dK p)) ^ 3 := by
    rw [← hm]
    calc kap p y3 * ((cK n + dK p) * (cK n - dK p)) ^ 3
        = kap p y3 * (cK n + dK p) ^ 3 * (cK n - dK p) ^ 3 := by ring
      _ = kap p y3 * (kap p y1 * kap p y2 * kap p (-y3)) * (cK n - dK p) ^ 3 := by rw [P]
      _ = (kap p (-y3) * kap p y3) * kap p y1 * kap p y2 * (cK n - dK p) ^ 3 := by ring
      _ = cK (-x3 ^ 3) * (c1 * c2) * (g1 * g2 * (cK n - dK p)) ^ 3 := by
        rw [hN, e1, e2]; ring
  have hinv := cK_inv hq
  calc kap p y3 = kap p y3 * (cK q * cK q⁻¹) ^ 3 := by rw [hinv]; ring
    _ = (kap p y3 * cK q ^ 3) * cK q⁻¹ ^ 3 := by ring
    _ = cK (-x3 ^ 3) * (c1 * c2) * (g1 * g2 * (cK n - dK p)) ^ 3 * cK q⁻¹ ^ 3 := by
      rw [key]
    _ = (c1 * c2) * (cK (-x3 / q) * g1 * g2 * (cK n - dK p)) ^ 3 := by
      rw [div_eq_mul_inv, cK_mul, cK_neg, cK_neg, cK_pow]; ring

/-- **The class is additive** on affine sums (arbitrary classes `c₁`, `c₂`). -/
theorem clsG_add {c1 c2 : KQ} {p : ℕ} (hp : p ≠ 0) {x1 y1 x2 y2 x3 y3 : ℚ}
    {h1 : (Ecs p).toAffine.Nonsingular x1 y1} {h2 : (Ecs p).toAffine.Nonsingular x2 y2}
    {h3 : (Ecs p).toAffine.Nonsingular x3 y3}
    (e : Point.some x1 y1 h1 + Point.some x2 y2 h2 = Point.some x3 y3 h3)
    (cl1 : ClsG c1 p y1) (cl2 : ClsG c2 p y2) : ClsG (c1 * c2) p y3 := by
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
  exact clsG_core hp (by ring) hy2 hy3 (by rw [hx3]; ring) r2 r3 q3 cl1 cl2

/-! ## Division by a nonzero element -/

theorem nK_zero : nK 0 = 0 := by simp [nK]

theorem mulK_ne {a b : KQ} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro h
  have h0 : nK (a * b) = 0 := by rw [h, nK_zero]
  rw [nK_mul] at h0
  exact mul_ne_zero (nK_ne ha) (nK_ne hb) h0

theorem powK_ne {a : KQ} (ha : a ≠ 0) (n : ℕ) : a ^ n ≠ 0 := by
  intro h
  have h0 : nK (a ^ n) = 0 := by rw [h, nK_zero]
  rw [nK_pow] at h0
  exact pow_ne_zero n (nK_ne ha) h0

theorem omK_ne : omK ≠ 0 := by
  intro h
  have := nK_om
  rw [h, nK_zero] at this
  norm_num at this

/-- `G⁻¹ = Ḡ / N(G)`. -/
theorem div_cube {a b G H : KQ} (hG : G ≠ 0) (h : a * G ^ 3 = b * H ^ 3) :
    a = b * (H * cjK G * cK (nK G)⁻¹) ^ 3 := by
  have hn := nK_ne hG
  have hinv := cK_inv hn
  calc a = a * (cK (nK G) * cK (nK G)⁻¹) ^ 3 := by rw [hinv]; ring
    _ = a * (G * cjK G) ^ 3 * cK (nK G)⁻¹ ^ 3 := by rw [mul_cjK]; ring
    _ = (a * G ^ 3) * cjK G ^ 3 * cK (nK G)⁻¹ ^ 3 := by ring
    _ = b * (H * cjK G * cK (nK G)⁻¹) ^ 3 := by rw [h]; ring

theorem kapG_ne {c : KQ} {p : ℕ} (hp : p ≠ 0) {Y : ℚ} {g : KQ} (h : kap p Y = c * g ^ 3) :
    g ≠ 0 := by
  rintro rfl; apply kap_ne p hp Y; rw [h]; ring

/-- **Negation**: `κ(−Y) ∈ ξ^{2k₁} ω^{2k₂} K^×³`. -/
theorem clsG_neg {xi : KQ} (hxi : xi ≠ 0) {p : ℕ} (hp : p ≠ 0) {X Y : ℚ}
    (h : Y ^ 2 = X ^ 3 - 432 * (p : ℚ) ^ 2) {k1 k2 : ℕ} (hc : ClsG (xi ^ k1 * omK ^ k2) p Y) :
    ClsG (xi ^ (2 * k1) * omK ^ (2 * k2)) p (-Y) := by
  obtain ⟨g, hg⟩ := hc
  have hg0 := kapG_ne hp hg
  have e1 := kap_neg_mul h
  rw [hg] at e1
  have hG : xi ^ k1 * g ≠ 0 := mulK_ne (powK_ne hxi _) hg0
  have key : kap p (-Y) * (xi ^ k1 * g) ^ 3 = (xi ^ (2 * k1) * omK ^ (2 * k2)) * cK (-X) ^ 3 := by
    have hω : omK ^ k2 * omK ^ (2 * k2) = 1 := om_pow_mul k2
    calc kap p (-Y) * (xi ^ k1 * g) ^ 3
        = kap p (-Y) * (xi ^ k1 * g) ^ 3 * (omK ^ k2 * omK ^ (2 * k2)) := by rw [hω, mul_one]
      _ = (kap p (-Y) * (xi ^ k1 * omK ^ k2 * g ^ 3)) * (xi ^ (2 * k1) * omK ^ (2 * k2)) := by ring
      _ = _ := by rw [e1, show -X ^ 3 = (-X) ^ 3 by ring, cK_pow]; ring
  exact ⟨_, div_cube hG key⟩

/-! ## Non-cubes -/

/-- A rational root of a monic integer cubic is an integer. -/
theorem int_root {t : ℚ} {A B : ℤ} (h : t ^ 3 + A * t + B = 0) : ∃ m : ℤ, (m : ℚ) = t := by
  have hd0 : (t.den : ℚ) ≠ 0 := by exact_mod_cast t.den_nz
  have ht : t = t.num / t.den := (Rat.num_div_den t).symm
  have e : (t.num : ℚ) ^ 3 = (t.den : ℚ) * (-(A * t.num * t.den + B * t.den ^ 2)) := by
    have h' := h
    rw [ht] at h'
    field_simp at h'
    linear_combination h'
  have hd : (t.den : ℤ) ∣ t.num ^ 3 :=
    ⟨-(A * t.num * t.den + B * t.den ^ 2), by exact_mod_cast e⟩
  have hc : IsCoprime (t.den : ℤ) (t.num ^ 3) := by
    apply IsCoprime.pow_right
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]
    exact t.reduced
  have h1 : (t.den : ℤ) ∣ 1 := hc.dvd_of_dvd_mul_right (by rw [one_mul]; exact hd)
  have : t.den = 1 := by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) h1
  exact ⟨t.num, Rat.coe_int_num_of_den_eq_one this⟩

/-- **A certificate that `c` is not a cube in `K`**: `N(c) = N₀³`, `2 Re c = C`, and
`t³ − 3N₀t − C` has no root modulo `ℓ`. -/
theorem not_cube_of {c : KQ} {N0 : ℕ} {C : ℤ} (hN : nK c = (N0 : ℚ) ^ 3) (hC : 2 * c.re = C)
    (l : ℕ) (hl : ∀ t : ZMod l, t ^ 3 - 3 * (N0 : ZMod l) * t - (C : ZMod l) ≠ 0) :
    ∀ γ : KQ, γ ^ 3 ≠ c := by
  intro γ hγ
  have hn : nK γ = N0 := by
    have h1 : nK γ ^ 3 = (N0 : ℚ) ^ 3 := by rw [← nK_pow, hγ, hN]
    exact (Odd.pow_inj (by decide)).mp h1
  have hn' : γ.re ^ 2 + 3 * γ.im ^ 2 = N0 := hn
  have hre : γ.re ^ 3 - 9 * γ.re * γ.im ^ 2 = c.re := by
    have := congrArg QuadraticAlgebra.re hγ
    simp only [pow_succ, pow_zero, one_mul, QuadraticAlgebra.re_mul,
      QuadraticAlgebra.im_mul] at this
    linear_combination this
  obtain ⟨m, hm⟩ := int_root (t := 2 * γ.re) (A := -3 * N0) (B := -C) (by
    push_cast; rw [← hC, ← hre, ← hn']; ring)
  have hz : m ^ 3 - 3 * (N0 : ℤ) * m - C = 0 := by
    have : ((m ^ 3 - 3 * (N0 : ℤ) * m - C : ℤ) : ℚ) = 0 := by
      push_cast; rw [hm, ← hC, ← hre, ← hn']; ring
    exact_mod_cast this
  apply hl (m : ZMod l)
  have := congrArg (fun z : ℤ => (z : ZMod l)) hz
  push_cast at this
  exact this

/-- **The exponents of the class are unique mod `3`.** -/
theorem cls_uniq {xi : KQ} (hxi : xi ≠ 0) {p : ℕ} (hp : p ≠ 0)
    (hnc : ∀ e1 e2 : ℕ, e1 < 3 → e2 < 3 → (e1 ≠ 0 ∨ e2 ≠ 0) → ∀ γ : KQ, γ ^ 3 ≠ xi ^ e1 * omK ^ e2)
    {Y : ℚ} {k1 k2 l1 l2 : ℕ} (hk : ClsG (xi ^ k1 * omK ^ k2) p Y)
    (hl : ClsG (xi ^ l1 * omK ^ l2) p Y) : k1 % 3 = l1 % 3 ∧ k2 % 3 = l2 % 3 := by
  obtain ⟨g, hg⟩ := hk
  obtain ⟨h, hh⟩ := hl
  have hg0 := kapG_ne hp hg
  have E1 : xi ^ (k1 + 2 * l1) = xi ^ ((k1 + 2 * l1) % 3) * (xi ^ ((k1 + 2 * l1) / 3)) ^ 3 := by
    rw [← pow_mul, ← pow_add]; congr 1; omega
  have E2 : omK ^ (k2 + 2 * l2) =
      omK ^ ((k2 + 2 * l2) % 3) * (omK ^ ((k2 + 2 * l2) / 3)) ^ 3 := by
    rw [← pow_mul, ← pow_add]; congr 1; omega
  have hω : omK ^ (3 * l2) = 1 := by rw [pow_mul, om_cube, one_pow]
  have key : (xi ^ ((k1 + 2 * l1) % 3) * omK ^ ((k2 + 2 * l2) % 3)) *
      (xi ^ ((k1 + 2 * l1) / 3) * omK ^ ((k2 + 2 * l2) / 3) * g) ^ 3 = 1 * (xi ^ l1 * h) ^ 3 := by
    calc (xi ^ ((k1 + 2 * l1) % 3) * omK ^ ((k2 + 2 * l2) % 3)) *
          (xi ^ ((k1 + 2 * l1) / 3) * omK ^ ((k2 + 2 * l2) / 3) * g) ^ 3
        = xi ^ (k1 + 2 * l1) * omK ^ (k2 + 2 * l2) * g ^ 3 := by rw [E1, E2]; ring
      _ = (xi ^ k1 * omK ^ k2 * g ^ 3) * (xi ^ (2 * l1) * omK ^ (2 * l2)) := by ring
      _ = (xi ^ l1 * omK ^ l2 * h ^ 3) * (xi ^ (2 * l1) * omK ^ (2 * l2)) := by rw [← hg, ← hh]
      _ = 1 * (xi ^ l1 * h) ^ 3 * omK ^ (3 * l2) := by ring
      _ = 1 * (xi ^ l1 * h) ^ 3 := by rw [hω, mul_one]
  have hG : xi ^ ((k1 + 2 * l1) / 3) * omK ^ ((k2 + 2 * l2) / 3) * g ≠ 0 :=
    mulK_ne (mulK_ne (powK_ne hxi _) (powK_ne omK_ne _)) hg0
  have hcube := div_cube hG key
  by_cases h0 : (k1 + 2 * l1) % 3 = 0 ∧ (k2 + 2 * l2) % 3 = 0
  · constructor <;> omega
  · exfalso
    refine hnc _ _ (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num)) ?_ _
      (by rw [hcube, one_mul])
    by_contra hc
    push_neg at hc
    exact h0 hc

/-! ## The descent homomorphism -/

/-- The data of the rank-two descent: a generator `ξ` with `κ(E(ℚ)) ⊆ ⟨ξ, ω⟩ K^×³` and
`⟨ξ, ω⟩ ∩ K^×³ = 1` (eight non-cube conditions). -/
structure R2Data (p : ℕ) where
  xi : KQ
  xi0 : xi ≠ 0
  img : ∀ X Y : ℚ, (Ecs p).toAffine.Nonsingular X Y → ∃ k1 k2 : ℕ, ClsG (xi ^ k1 * omK ^ k2) p Y
  nc : ∀ e1 e2 : ℕ, e1 < 3 → e2 < 3 → (e1 ≠ 0 ∨ e2 ≠ 0) → ∀ γ : KQ, γ ^ 3 ≠ xi ^ e1 * omK ^ e2

variable {p : ℕ}

/-- The class `(k₁, k₂) mod 3` of a point. -/
noncomputable def cl (D : R2Data p) : PtC p → ZMod 3 × ZMod 3
  | .zero => 0
  | .some X Y h => (((D.img X Y h).choose : ℕ), (((D.img X Y h).choose_spec).choose : ℕ))

theorem cl_spec (hp : p ≠ 0) (D : R2Data p) {X Y : ℚ} (h : (Ecs p).toAffine.Nonsingular X Y)
    {k1 k2 : ℕ} (hk : ClsG (D.xi ^ k1 * omK ^ k2) p Y) :
    cl D (Point.some X Y h) = ((k1 : ZMod 3), (k2 : ZMod 3)) := by
  have hs := ((D.img X Y h).choose_spec).choose_spec
  obtain ⟨u1, u2⟩ := cls_uniq D.xi0 hp D.nc hs hk
  simp only [cl]
  exact Prod.ext ((ZMod.natCast_eq_natCast_iff' _ _ _).2 u1)
    ((ZMod.natCast_eq_natCast_iff' _ _ _).2 u2)

theorem cl_add (hp : p ≠ 0) (D : R2Data p) (R S : PtC p) : cl D (R + S) = cl D R + cl D S := by
  cases R with
  | zero => show cl D (0 + S) = 0 + cl D S; rw [zero_add, zero_add]
  | some X1 Y1 h1 =>
    cases S with
    | zero => show cl D (Point.some X1 Y1 h1 + 0) = cl D _ + 0; rw [add_zero, add_zero]
    | some X2 Y2 h2 =>
      obtain ⟨k1, k2, hk⟩ := D.img X1 Y1 h1
      obtain ⟨l1, l2, hl⟩ := D.img X2 Y2 h2
      rw [cl_spec hp D h1 hk, cl_spec hp D h2 hl]
      rcases hs : Point.some X1 Y1 h1 + Point.some X2 Y2 h2 with _ | ⟨X3, Y3, h3⟩
      · have hneg : Point.some X2 Y2 h2 = -Point.some X1 Y1 h1 :=
          (neg_eq_of_add_eq_zero_right hs).symm
        rw [Point.neg_some] at hneg
        simp only [Point.some.injEq] at hneg
        obtain ⟨-, hy⟩ := hneg
        have hy' : Y2 = -Y1 := by rw [hy]; simp only [negY, Ecs, EQ]; ring
        have hn := clsG_neg D.xi0 hp (eqn_of_nsC h1) hk
        rw [← hy'] at hn
        obtain ⟨u1, u2⟩ := cls_uniq D.xi0 hp D.nc hl hn
        show (0 : ZMod 3 × ZMod 3) = _
        refine Prod.ext ?_ ?_
        · show (0 : ZMod 3) = (k1 : ZMod 3) + (l1 : ZMod 3)
          rw [← Nat.cast_add]
          exact ((ZMod.natCast_eq_zero_iff _ _).2 (by omega)).symm
        · show (0 : ZMod 3) = (k2 : ZMod 3) + (l2 : ZMod 3)
          rw [← Nat.cast_add]
          exact ((ZMod.natCast_eq_zero_iff _ _).2 (by omega)).symm
      · have h3c := clsG_add hp hs hk hl
        rw [show D.xi ^ k1 * omK ^ k2 * (D.xi ^ l1 * omK ^ l2) =
          D.xi ^ (k1 + l1) * omK ^ (k2 + l2) by ring] at h3c
        rw [cl_spec hp D h3 h3c]
        push_cast
        rfl

/-- **The descent homomorphism** `E(ℚ) →+ (ℤ/3)²`. -/
noncomputable def clHom (hp : p ≠ 0) (D : R2Data p) : PtC p →+ ZMod 3 × ZMod 3 :=
  AddMonoidHom.mk' (cl D) (cl_add hp D)

/-- **The kernel lies in `3E(ℚ)`.** -/
theorem clHom_ker (hp : p.Prime) (hp2 : p ≠ 2) (D : R2Data p) (R : PtC p)
    (h0 : clHom hp.ne_zero D R = 0) : ∃ Q : PtC p, R = Q + Q + Q := by
  cases R with
  | zero => exact ⟨0, by simp; rfl⟩
  | some X Y h =>
    obtain ⟨k1, k2, hk⟩ := D.img X Y h
    have h0' : cl D (Point.some X Y h) = 0 := h0
    rw [cl_spec hp.ne_zero D h hk] at h0'
    obtain ⟨a, rfl⟩ := (ZMod.natCast_eq_zero_iff k1 3).1 (congrArg Prod.fst h0')
    obtain ⟨b, rfl⟩ := (ZMod.natCast_eq_zero_iff k2 3).1 (congrArg Prod.snd h0')
    obtain ⟨g, hg⟩ := hk
    have hz : ClsX D.xi p Y 0 := ⟨D.xi ^ a * g, by
      rw [hg, pow_mul omK 3 b, om_cube, one_pow, mul_one, pow_zero, one_mul]; ring⟩
    obtain ⟨Q, hQ⟩ := cls_zero_trip hp hp2 h hz
    exact ⟨Q, hQ.symm⟩

/-- **No `3`-torsion**: `x(2T) = x(−T)` would force `ψ₃(x) = 0`. -/
theorem no_three_tors (hp : p.Prime) (h2 : p ≠ 2) (h3 : p ≠ 3) (T : PtC p) (hT : T + T + T = 0) :
    T = 0 := by
  cases T with
  | zero => rfl
  | some x y h =>
    exfalso
    have e := eqn_of_nsC h
    have hy := y_ne_zero hp h2 h3 e
    obtain ⟨h₂, e₂⟩ := dblE h hy
    have hneg : Point.some x y h + Point.some x y h = -Point.some x y h :=
      eq_neg_of_add_eq_zero_left hT
    rw [e₂, Point.neg_some] at hneg
    simp only [Point.some.injEq] at hneg
    have hx := hneg.1
    have hL : 3 * x ^ 2 / (2 * y) * (2 * y) = 3 * x ^ 2 := by field_simp
    have hL2 : (3 * x ^ 2 / (2 * y)) ^ 2 = 3 * x := by linear_combination hx
    have h9 : 9 * x ^ 4 = 12 * x * y ^ 2 := by
      calc 9 * x ^ 4 = (3 * x ^ 2) ^ 2 := by ring
        _ = (3 * x ^ 2 / (2 * y) * (2 * y)) ^ 2 := by rw [hL]
        _ = 4 * y ^ 2 * (3 * x ^ 2 / (2 * y)) ^ 2 := by ring
        _ = 12 * x * y ^ 2 := by rw [hL2]; ring
    apply psi3_ne hp h2 h3 e
    linear_combination (-1 : ℚ) * h9 - 12 * x * e

/-! ## Rank two -/

/-- **`rank E(ℚ) = 2`** from the descent data and two points with independent classes. -/
theorem rank_two_of (hp : p.Prime) (h2 : p ≠ 2) (h3 : p ≠ 3) (D : R2Data p)
    {X1 Y1 X2 Y2 : ℚ} (hP1 : (Ecs p).toAffine.Nonsingular X1 Y1)
    (hP2 : (Ecs p).toAffine.Nonsingular X2 Y2) {k1 k2 l1 l2 : ℕ}
    (c1 : ClsG (D.xi ^ k1 * omK ^ k2) p Y1) (c2 : ClsG (D.xi ^ l1 * omK ^ l2) p Y2)
    (hind : ∀ a b : ZMod 3, a • ((k1 : ZMod 3), (k2 : ZMod 3)) +
      b • ((l1 : ZMod 3), (l2 : ZMod 3)) = 0 → a = 0 ∧ b = 0)
    (hspan : ∀ w : ZMod 3 × ZMod 3, ∃ a b : Fin 3,
      w + (a : ℕ) • ((k1 : ZMod 3), (k2 : ZMod 3)) + (b : ℕ) • ((l1 : ZMod 3), (l2 : ZMod 3)) = 0) :
    Module.rank ℤ (PtC p) = 2 := by
  set f := clHom hp.ne_zero D
  set P1 := Point.some X1 Y1 hP1
  set P2 := Point.some X2 Y2 hP2
  have f1 : f P1 = ((k1 : ZMod 3), (k2 : ZMod 3)) := cl_spec hp.ne_zero D hP1 c1
  have f2 : f P2 = ((l1 : ZMod 3), (l2 : ZMod 3)) := cl_spec hp.ne_zero D hP2 c2
  have hge := rank_ge_two_of_hom f (no_three_tors hp h2 h3) P1 P2 (by rw [f1, f2]; exact hind)
  have hcov : ∀ P : PtC p, ∃ R ∈ Set.range (fun ab : Fin 3 × Fin 3 =>
      (ab.1 : ℕ) • P1 + (ab.2 : ℕ) • P2), ∃ Q : PtC p, P + R = Q + Q + Q := by
    intro P
    obtain ⟨a, b, hab⟩ := hspan (f P)
    refine ⟨_, ⟨(a, b), rfl⟩, ?_⟩
    obtain ⟨Q, hQ⟩ := clHom_ker hp h2 D (P + ((a : ℕ) • P1 + (b : ℕ) • P2)) (by
      rw [map_add, map_add, map_nsmul, map_nsmul, f1, f2, ← add_assoc]; exact hab)
    exact ⟨Q, hQ⟩
  haveI : AddGroup.FG (PtC p) := fg_of_descent ht _ (Set.finite_range _) hcov ht_finite
    (fun R _ => ht_add_le hp.ne_zero R) (ht_trip hp h2 h3)
  exact le_antisymm (rank_le_two_of_hom f (clHom_ker hp h2 D)) hge

end TDLean.Audit.BridgeBSDCubeR2

/-- info: 'TDLean.Audit.BridgeBSDCubeR2.rank_two_of' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDCubeR2.rank_two_of
