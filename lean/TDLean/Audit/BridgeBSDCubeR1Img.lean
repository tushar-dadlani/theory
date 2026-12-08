import TDLean.Audit.BridgeBSDCubeR1Alg

/-!
# `x³ + y³ = p`, `p ≡ 2 (mod 3)`: the image of `κ` lies in `⟨ω⟩` (classical)

For a prime `p ≡ 2 (mod 3)` (inert in `ℤ[ω]`) and every affine point `(X, Y)` of `Ecs p`,
**`img_inert`**: `Y + 12p√−3 = ωᵏ γ³` for some `k` and `γ ∈ K` (`Cls p Y k`).

* `beta_class`: a coprime solution of `x³ + y³ = p z³` has `x + yω = ωʲ δ³` or
  `x + yω = (1 − ω) ωʲ δ³` in `ℤ[ω]` (`p ∤ N(x + yω)`, so `p ∣ x + y`; the norm, or the norm
  divided by `3`, is a cube; `zw_cube` on the coprime conjugates);
* `coprime_model`: a rational point gives a coprime integer solution `(x, y, s)` with
  `(36p + Y : 36p − Y : 6X) = (x : y : s)`;
* the rational factor `θ` (`6X/s` or `(2X/s)(1 − ω²)`) is a unit times a cube because its norm is
  a cube and `θ² ∈ ⟨ω⟩ N(θ)` (`θ = θ³/θ²`).

With `BridgeBSDCubeR1Alg.rank_one_of_img`: **`rank_one_E17'`, …, `rank_one_E89'`**: for
`p = 17, 53, 71, 89`, `rank E(ℚ) = 1` given only Mordell–Weil (`AddGroup.FG E(ℚ)`).

Classical tier.
-/

namespace TDLean.Audit.BridgeBSDCubeR1Alg

open WeierstrassCurve WeierstrassCurve.Affine TDLean.Audit.BSDSMinimal
open TDLean.Audit.BridgeBSDCubeRank (Ecs)
open TDLean.Millennium.BSD.CS
open TDLean.Millennium.BSD.SX TDLean.Millennium.BSD.SX.ZW
open TDLean.Factor.EuclidLoop (IsPrime)

/-! ## The class of `x + yω` for a coprime solution -/

theorem beta_class {p : ℕ} (hp : IsPrime p) (hp3 : p % 3 = 2) {x y z : ℤ} (hc : Cop x y)
    (h : x ^ 3 + y ^ 3 = (p : ℤ) * z ^ 3) :
    ∃ j, j < 3 ∧ ∃ δ : ZW, ((⟨x, y⟩ : ZW) = omW ^ j * δ ^ 3 ∨
      (⟨x, y⟩ : ZW) = (1 - omW) * (omW ^ j * δ ^ 3)) := by
  obtain ⟨m, hm, hmX⟩ := pre_CS hp hp3 hc h
  have hne : (⟨x, y⟩ : ZW) ≠ 0 := by
    intro e
    have hx : x = 0 := congrArg ZW.re e
    have hy : y = 0 := congrArg ZW.im e
    obtain ⟨s, t, e'⟩ := hc
    rw [hx, hy] at e'; simp at e'
  by_cases h3 : (x + y) % 3 = 0
  · obtain ⟨S1, hS1⟩ : ∃ S1, x + y = 3 * S1 := ⟨(x + y) / 3, by omega⟩
    have hx3 : x % 3 ≠ 0 := by
      intro e
      exact not_cop_dvd hc (by decide : (2 : ℤ) ≤ 3) (Int.dvd_of_emod_eq_zero e)
        ⟨S1 - x / 3, by omega⟩
    have hy3 : y % 3 ≠ 0 := by
      intro e
      exact not_cop_dvd hc (by decide : (2 : ℤ) ≤ 3) ⟨S1 - y / 3, by omega⟩
        (Int.dvd_of_emod_eq_zero e)
    have hXX : x ^ 2 - x * y + y ^ 2 = 3 * (3 * S1 ^ 2 - x * y) := by
      linear_combination (x + y + 3 * S1) * hS1
    have cX13 : Cop (3 * S1 ^ 2 - x * y) 3 :=
      cop_congr (((cop3CS hx3).symm.mul_right (cop3CS hy3).symm).neg_right.add_mul (S1 ^ 2)).symm
        (by ring) rfl
    have cSX1 : Cop (x + y) (3 * S1 ^ 2 - x * y) :=
      cop_congr (((cop_sum_left hc).mul_right (cop_sum_right hc)).neg_right.add_mul S1) rfl
        (by rw [hS1]; ring)
    rw [hXX] at hmX
    generalize hX1 : 3 * S1 ^ 2 - x * y = X1 at hmX cX13 cSX1
    have cXm : Cop X1 m := cSX1.symm.dvd_right ⟨p, by rw [hm]; ring⟩
    obtain ⟨c, hc3⟩ := int_cube (show X1 * (3 * m) = z ^ 3 by rw [← hmX]; ring)
      (cX13.mul_right cXm)
    have hnβ : nW ⟨x - S1, S1⟩ = X1 := by
      rw [nW_mk, ← hX1]; linear_combination x * hS1
    have cβc : Cop (x - S1) S1 := by
      have h1 : Cop S1 x := ((cop_sum_left hc).dvd_left ⟨3, by rw [hS1]; ring⟩)
      exact cop_congr (h1.add_mul (-1)).symm (by ring) rfl
    have cβ := cop_conj cβc (cop_congr cX13 hnβ.symm rfl)
    have hβ : (⟨x - S1, S1⟩ : ZW) * cjW ⟨x - S1, S1⟩ = (c : ZW) ^ 3 := by
      rw [mul_cjW, ← zw_intPow, ← hc3, hnβ]
    have hfac : (⟨x, y⟩ : ZW) = (1 - omW) * ⟨x - S1, S1⟩ := by
      apply ZW.ext
      · simp only [re_mul, re_sub, im_sub, omW, re_one, im_one]; ring
      · simp only [im_mul, re_sub, im_sub, omW, re_one, im_one]; linear_combination hS1
    have hβ0 : (⟨x - S1, S1⟩ : ZW) ≠ 0 := by
      intro e; apply hne; rw [hfac, e, mul_zero]
    obtain ⟨k, hk, d, hd⟩ := zw_cube hβ cβ hβ0
    obtain ⟨j, hj, δ, hδ⟩ := unit_cube_red k hk d
    exact ⟨j, hj, δ, Or.inr (by rw [hfac, hd, hδ])⟩
  · have cS3 : Cop (x + y) 3 := cop3CS h3
    have cSX : Cop (x + y) (x ^ 2 - x * y + y ^ 2) :=
      cop_congr ((cS3.mul_right ((cop_sum_left hc).mul_right (cop_sum_right hc))).neg_right.add_mul
        (x + y)) rfl (by ring)
    have cX3 : Cop (x ^ 2 - x * y + y ^ 2) 3 :=
      cop_congr ((cS3.symm.mul_right cS3.symm).add_mul (-(x * y))).symm (by ring) rfl
    generalize hX : x ^ 2 - x * y + y ^ 2 = X at hmX cSX cX3
    have cXm : Cop X m := cSX.symm.dvd_right ⟨p, by rw [hm]; ring⟩
    obtain ⟨c, hc3⟩ := int_cube hmX cXm
    have hα : (⟨x, y⟩ : ZW) * cjW ⟨x, y⟩ = (c : ZW) ^ 3 := by
      rw [mul_cjW, ← zw_intPow, ← hc3, nW_mk, hX]
    have cα := cop_conj hc (cop_congr cX3 (by rw [nW_mk, hX]) rfl)
    obtain ⟨k, hk, d, hd⟩ := zw_cube hα cα hne
    obtain ⟨j, hj, δ, hδ⟩ := unit_cube_red k hk d
    exact ⟨j, hj, δ, Or.inl (by rw [hd, hδ])⟩

/-! ## `ℤ[ω] → K` -/

/-- `a + bω ↦ (a − b/2) + (b/2)√−3`. -/
def iota (z : ZW) : KQ := ⟨(z.re : ℚ) - (z.im : ℚ) / 2, (z.im : ℚ) / 2⟩

theorem iota_mul (z w : ZW) : iota (z * w) = iota z * iota w := by
  ext
  · simp only [iota, re_mul, im_mul, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
    push_cast; ring
  · simp only [iota, re_mul, im_mul, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
    push_cast; ring

theorem iota_one : iota 1 = 1 := by
  rw [one_eqK]; ext <;> simp [iota, re_one, im_one]

theorem iota_pow (z : ZW) (n : ℕ) : iota (z ^ n) = iota z ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, iota_one]
  | succ n ih => rw [pow_succ, iota_mul, ih, pow_succ]

theorem iota_om : iota omW = omK := by
  ext <;> simp [iota, omW, omK] <;> norm_num

theorem iota_sub (z w : ZW) : iota (z - w) = iota z - iota w := by
  ext <;> simp [iota, re_sub, im_sub] <;> ring

theorem iota_mk (x y : ℤ) : iota ⟨x, y⟩ = cK x + cK y * omK := by
  ext <;> simp [iota, cK, omK] <;> ring

theorem iota_ne {z : ZW} (hz : z ≠ 0) : iota z ≠ 0 := by
  intro h
  apply hz
  have h1 : (z.re : ℚ) - (z.im : ℚ) / 2 = 0 := congrArg QuadraticAlgebra.re h
  have h2 : (z.im : ℚ) / 2 = 0 := congrArg QuadraticAlgebra.im h
  have hi : (z.im : ℚ) = 0 := by linarith
  have hr : (z.re : ℚ) = 0 := by linarith
  apply ZW.ext
  · rw [re_zero]; exact_mod_cast hr
  · rw [im_zero]; exact_mod_cast hi

/-! ## A coprime integral model of a rational point -/

/-- If `q s³` is an integer (`q` prime) then `s` is an integer. -/
theorem int_of_prime_cube {q : ℕ} (hq : q.Prime) {s : ℚ} {N : ℤ} (h : (q : ℚ) * s ^ 3 = N) :
    (s.den : ℤ) = 1 := by
  set a := s.num
  set b : ℤ := (s.den : ℤ)
  have hb : (0 : ℤ) < b := by simp only [b]; exact_mod_cast s.den_pos
  have hs : s = (a : ℚ) / b := (Rat.num_div_den s).symm
  have hab : IsCoprime a b := by
    rw [Int.isCoprime_iff_gcd_eq_one]; simpa [Int.gcd, a, b] using s.reduced
  have key : (q : ℤ) * a ^ 3 = N * b ^ 3 := by
    have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
    have : ((q * a ^ 3 : ℤ) : ℚ) = ((N * b ^ 3 : ℤ) : ℚ) := by
      push_cast; rw [← h, hs]; field_simp
    exact_mod_cast this
  have hdvd : b ^ 3 ∣ (q : ℤ) := by
    have : b ^ 3 ∣ (q : ℤ) * a ^ 3 := ⟨N, by rw [key]; ring⟩
    exact (hab.symm.pow).dvd_of_dvd_mul_right this
  have hb1 : b ∣ (q : ℤ) := dvd_trans (dvd_pow_self b (by norm_num)) hdvd
  have hbn : b.natAbs ∣ q := by
    have := Int.natAbs_dvd_natAbs.mpr hb1; simpa using this
  rcases (Nat.dvd_prime hq).mp hbn with h1 | h1
  · omega
  · exfalso
    have : (b.natAbs) ^ 3 ∣ q := by
      have := Int.natAbs_dvd_natAbs.mpr hdvd; simpa [Int.natAbs_pow] using this
    rw [h1] at this
    have h3 := Nat.le_of_dvd hq.pos this
    have h2 := hq.two_le
    have h4 : q * 4 ≤ q ^ 3 := by
      rw [show q ^ 3 = q * (q * q) by ring]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul h2 h2)
    omega

theorem coprime_model {p : ℕ} (hp : p.Prime) {u v : ℚ} (huv : u ^ 3 + v ^ 3 = p) (hv : v ≠ 0) :
    ∃ x y s : ℤ, Cop x y ∧ x ^ 3 + y ^ 3 = (p : ℤ) * s ^ 3 ∧ (s : ℚ) ≠ 0 ∧
      (x : ℚ) = s * u ∧ (y : ℚ) = s * v := by
  set t : ℚ := u / v
  set x : ℤ := t.num
  set y : ℤ := (t.den : ℤ)
  have hy : (0 : ℤ) < y := by simp only [y]; exact_mod_cast t.den_pos
  have hy' : (y : ℚ) ≠ 0 := by exact_mod_cast hy.ne'
  have htxy : t = (x : ℚ) / y := (Rat.num_div_den t).symm
  have hcop : IsCoprime x y := by
    rw [Int.isCoprime_iff_gcd_eq_one]; simpa [Int.gcd, x, y] using t.reduced
  set sq : ℚ := y / v
  have hsq0 : sq ≠ 0 := div_ne_zero hy' hv
  have hu : (x : ℚ) = sq * u := by
    have : u = t * v := by simp only [t]; field_simp
    rw [this, htxy]; simp only [sq]; field_simp
  have hyv : (y : ℚ) = sq * v := by simp only [sq]; field_simp
  have hN : (p : ℚ) * sq ^ 3 = ((x ^ 3 + y ^ 3 : ℤ) : ℚ) := by
    push_cast; rw [hu, hyv, ← huv]; ring
  have hden := int_of_prime_cube hp hN
  set s : ℤ := sq.num
  have hss : (s : ℚ) = sq := by
    have := Rat.num_div_den sq
    rw [← this]; simp only [s]
    have : (sq.den : ℚ) = 1 := by exact_mod_cast hden
    rw [this, div_one]
  refine ⟨x, y, s, cop_of_isCop hcop, ?_, by rw [hss]; exact hsq0, by rw [hss]; exact hu,
    by rw [hss]; exact hyv⟩
  have : ((x ^ 3 + y ^ 3 : ℤ) : ℚ) = (((p : ℤ) * s ^ 3 : ℤ) : ℚ) := by
    rw [← hN]; push_cast; rw [hss]
  exact_mod_cast this

/-! ## The image -/

theorem one_sub_om_mul : (1 - omK) * (1 - omK ^ 2) = cK 3 := by
  rw [one_eqK]; ext <;> simp [omK, cK, pow_two] <;> norm_num

theorem sq_one_sub_om2 : (1 - omK ^ 2) ^ 2 = cK (-3) * omK ^ 2 := by
  rw [one_eqK]; ext <;> simp [omK, cK, pow_two] <;> norm_num

theorem nK_mul (g h : KQ) : nK (g * h) = nK g * nK h := by
  simp only [nK, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]; ring

theorem nK_om : nK omK = 1 := by simp [nK, omK]; norm_num

theorem nK_pow (g : KQ) (n : ℕ) : nK (g ^ n) = nK g ^ n := by
  induction n with
  | zero => simp [nK, one_eqK]
  | succ n ih => rw [pow_succ, nK_mul, ih, pow_succ]

theorem nK_cK (r : ℚ) : nK (cK r) = r ^ 2 := by simp [nK, cK]

theorem nK_kap {p : ℕ} {X Y : ℚ} (h : Y ^ 2 = X ^ 3 - 432 * (p : ℚ) ^ 2) : nK (kap p Y) = X ^ 3 := by
  simp only [nK, kap]; linear_combination h

theorem nK_one_sub_om2 : nK (1 - omK ^ 2) = 3 := by
  simp [nK, omK, one_eqK, pow_two]; norm_num

/-- A factor whose square is `ωⁱ` times its (cube) norm is a unit times a cube. -/
theorem unit_cube_of_sq {θ : KQ} {c : ℚ} (hc : c ≠ 0) {i : ℕ}
    (hsq : θ ^ 2 = omK ^ i * cK (c ^ 3)) : θ = omK ^ (2 * i) * (cK c⁻¹ * θ) ^ 3 := by
  have hinv := cK_inv hc
  have e1 : θ * (cK c * cK c⁻¹) ^ 3 = θ := by rw [hinv]; ring
  calc θ = θ * (cK c * cK c⁻¹) ^ 3 := e1.symm
    _ = θ * cK (c ^ 3) * cK c⁻¹ ^ 3 := by rw [cK_pow]; ring
    _ = θ * (omK ^ i * omK ^ (2 * i)) * cK (c ^ 3) * cK c⁻¹ ^ 3 := by rw [om_pow_mul]; ring
    _ = omK ^ (2 * i) * θ * (omK ^ i * cK (c ^ 3)) * cK c⁻¹ ^ 3 := by ring
    _ = omK ^ (2 * i) * (cK c⁻¹ * θ) ^ 3 := by rw [← hsq]; ring

/-- **The image of `κ` for inert `p`.** -/
theorem img_inert {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 2) {X Y : ℚ}
    (h : (Ecs p).toAffine.Nonsingular X Y) : ∃ k, Cls p Y k := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hp0 : p ≠ 0 := hp.ne_zero
  have hpI : IsPrime p := Nat.prime_def.mp hp
  have e := eqn_of_nsC h
  have hX := x_ne_zeroC hp0 e
  set u := (36 * p + Y) / (6 * X)
  set v := (36 * p - Y) / (6 * X)
  have huv : u ^ 3 + v ^ 3 = p := by
    simp only [u, v]; field_simp; linear_combination (216 * (p : ℚ)) * e
  have hv : v ≠ 0 := by
    intro h0
    rw [h0] at huv
    exact not_cube_kp 1 (by
      intro hd; exact hp.one_lt.ne' (Nat.dvd_one.mp hd)) u
      (by rw [← huv]; push_cast; ring)
  obtain ⟨x, y, s, hcop, hsol, hs0, hxu, hyv⟩ := coprime_model hp huv hv
  obtain ⟨j, -, δ, hδ⟩ := beta_class hpI hp3 hcop hsol
  have hxy0 : (⟨x, y⟩ : ZW) ≠ 0 := by
    intro e0
    have : x = 0 := congrArg ZW.re e0
    have : y = 0 := congrArg ZW.im e0
    obtain ⟨a, b, eab⟩ := hcop
    simp_all
  have hδ0 : δ ≠ 0 := by
    rintro rfl
    rcases hδ with hd | hd <;> (apply hxy0; rw [hd]; ring)
  have hiδ := iota_ne hδ0
  have hn := nK_ne hiδ
  -- `Y + δ = (2X/s) (x + yω) (1 − ω²)`
  have hkey : kap p Y = cK (2 * X / s) * iota ⟨x, y⟩ * (1 - omK ^ 2) := by
    rw [iota_mk, hxu, hyv]
    have : cK (s * u) + cK (s * v) * omK = cK s * (cK u + cK v * omK) := by
      rw [cK_mul, cK_mul]; ring
    rw [this]
    rw [one_eqK]
    ext
    · simp [kap, cK, omK, u, v, pow_two]; field_simp; ring
    · simp [kap, cK, omK, u, v, pow_two]; field_simp; ring
  have hN := nK_kap (p := p) e
  rcases hδ with hd | hd
  · -- `θ = (2X/s)(1 − ω²)`
    rw [hd, iota_mul, iota_pow, iota_pow, iota_om] at hkey
    set θ := cK (2 * X / s) * (1 - omK ^ 2)
    have hk2 : kap p Y = omK ^ j * θ * iota δ ^ 3 := by rw [hkey]; ring
    have hnθ : nK θ = (X / nK (iota δ)) ^ 3 := by
      have := congrArg nK hk2
      rw [nK_mul, nK_mul, nK_pow, nK_om, nK_pow, one_pow, one_mul, hN] at this
      rw [div_pow, this]; field_simp
    have hc : -(X / nK (iota δ)) ≠ 0 := neg_ne_zero.mpr (div_ne_zero hX hn)
    have hsq : θ ^ 2 = omK ^ 2 * cK ((-(X / nK (iota δ))) ^ 3) := by
      rw [show (-(X / nK (iota δ))) ^ 3 = -((X / nK (iota δ)) ^ 3) by ring, ← hnθ]
      simp only [θ]
      rw [mul_pow, sq_one_sub_om2, nK_mul, nK_cK, nK_one_sub_om2, ← cK_pow]
      simp only [cK_neg, cK_mul]; ring
    have hθ := unit_cube_of_sq hc hsq
    refine ⟨j + 2 * 2, cK (-(X / nK (iota δ)))⁻¹ * θ * iota δ, ?_⟩
    rw [hk2]; nth_rw 1 [hθ]; ring
  · -- `θ = 6X/s`
    rw [hd, iota_mul, iota_mul, iota_pow, iota_pow, iota_sub, iota_one, iota_om] at hkey
    have hk2 : kap p Y = omK ^ j * cK (6 * X / s) * iota δ ^ 3 := by
      rw [hkey]
      have : (1 - omK) * (1 - omK ^ 2) = cK 3 := one_sub_om_mul
      calc cK (2 * X / s) * ((1 - omK) * (omK ^ j * iota δ ^ 3)) * (1 - omK ^ 2)
          = cK (2 * X / s) * ((1 - omK) * (1 - omK ^ 2)) * omK ^ j * iota δ ^ 3 := by ring
        _ = omK ^ j * cK (6 * X / s) * iota δ ^ 3 := by
          rw [this, ← cK_mul]; ring_nf
    set θ := cK (6 * X / s)
    have hnθ : nK θ = (X / nK (iota δ)) ^ 3 := by
      have := congrArg nK hk2
      rw [nK_mul, nK_mul, nK_pow, nK_om, nK_pow, one_pow, one_mul, hN] at this
      rw [div_pow, this]; field_simp
    have hc : X / nK (iota δ) ≠ 0 := div_ne_zero hX hn
    have hsq : θ ^ 2 = omK ^ 0 * cK ((X / nK (iota δ)) ^ 3) := by
      rw [← hnθ]; simp only [θ]; rw [nK_cK, ← cK_pow]; ring
    have hθ := unit_cube_of_sq hc hsq
    refine ⟨j, cK (X / nK (iota δ))⁻¹ * θ * iota δ, ?_⟩
    rw [hk2]; nth_rw 1 [hθ]; ring

/-! ## `rank = 1` given Mordell–Weil -/

theorem rank_one_E17' (hFG : AddGroup.FG (PtC 17)) : Module.rank ℤ (PtC 17) = 1 :=
  rank_one_E17 hFG fun _ _ h => img_inert (by norm_num) (by norm_num) h

theorem rank_one_E53' (hFG : AddGroup.FG (PtC 53)) : Module.rank ℤ (PtC 53) = 1 :=
  rank_one_E53 hFG fun _ _ h => img_inert (by norm_num) (by norm_num) h

theorem rank_one_E71' (hFG : AddGroup.FG (PtC 71)) : Module.rank ℤ (PtC 71) = 1 :=
  rank_one_E71 hFG fun _ _ h => img_inert (by norm_num) (by norm_num) h

theorem rank_one_E89' (hFG : AddGroup.FG (PtC 89)) : Module.rank ℤ (PtC 89) = 1 :=
  rank_one_E89 hFG fun _ _ h => img_inert (by norm_num) (by norm_num) h

end TDLean.Audit.BridgeBSDCubeR1Alg

/-- info: 'TDLean.Audit.BridgeBSDCubeR1Alg.img_inert' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDCubeR1Alg.img_inert

/-- info: 'TDLean.Audit.BridgeBSDCubeR1Alg.rank_one_E17'' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDCubeR1Alg.rank_one_E17'
