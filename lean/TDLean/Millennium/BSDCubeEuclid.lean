import TDLean.Millennium.BSDSRing
import TDLean.Millennium.BSDCount
import TDLean.Millennium.BSDGauss

/-!
# Cube sums `x³ + y³ = p z³`: Euclid in `ℤ[ω]` and cubes from coprime factors, choice-free

Infrastructure for the Sylvester–Pépin–Lucas descent (`BSDCubeSPL`), on the ring
`SX.ZW = ℤ[ω]` of `BSDSRing`:

* `Cop a b` (`∃ s t, s a + t b = 1`, any commutative ring) and its closure lemmas;
* **`cube_assoc_gen`**: in any commutative ring, `αβ = γ³`, `(α, β) = 1` and `d ∈ (α, γ)` dividing
  `α` and `γ` give `α ∣ d³` and `d³ ∣ α`;
* **`int_cube`**: coprime `X Y = Z³` in `ℤ` forces `X = g³`;
* **`zw_div`**, **`zw_bezout`**: `ℤ[ω]` is norm-Euclidean, so every pair has a gcd in the ideal it
  generates;
* **`zw_cube`**: coprime `α β = c³` in `ℤ[ω]` (`c ∈ ℤ`) forces `α = ε δ³`, `ε` one of the six
  units, and **`unit_cube_red`**: `ε δ³ = ωʲ δ'³` with `j < 3`;
* **`cop_conj`**: `a + bω` and its conjugate are coprime when `(a, b) = 1` and `3 ∤ a² − ab + b²`;
* **`not_dvd_normCS`**: a prime `p ≡ 2 (mod 3)` never divides `x² − xy + y²` for coprime `x, y`
  (Fermat's little theorem).

Tier `[propext, Quot.sound]`.
-/

namespace TDLean.Millennium.BSD.CS

open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Millennium.BSD.SX
open TDLean.Millennium.BSD.SX.ZW
open TDLean.Millennium.BSD.CF (zdvd_mul flt)

set_option linter.unusedSectionVars false

/-! ## 1. Bezout coprimality -/

/-- `a` and `b` generate the unit ideal. -/
def Cop {R : Type*} [CommRing R] (a b : R) : Prop := ∃ s t : R, s * a + t * b = 1

section CopRing

variable {R : Type*} [CommRing R]

theorem Cop.symm {a b : R} (h : Cop a b) : Cop b a := by
  obtain ⟨s, t, e⟩ := h
  exact ⟨t, s, by rw [← e]; ring⟩

theorem Cop.mul_right {a b c : R} (h1 : Cop a b) (h2 : Cop a c) : Cop a (b * c) := by
  obtain ⟨s, t, e⟩ := h1
  obtain ⟨s', t', e'⟩ := h2
  exact ⟨s * s' * a + s * t' * c + t * b * s', t * t', by
    linear_combination (s * a + t * b) * e' + e⟩

theorem Cop.dvd_right {a b b' : R} (h : Cop a b) (hb : b' ∣ b) : Cop a b' := by
  obtain ⟨s, t, e⟩ := h
  obtain ⟨k, rfl⟩ := hb
  exact ⟨s, t * k, by rw [← e]; ring⟩

theorem Cop.dvd_left {a a' b : R} (h : Cop a b) (ha : a' ∣ a) : Cop a' b :=
  (h.symm.dvd_right ha).symm

theorem Cop.add_mul {a b : R} (k : R) (h : Cop a b) : Cop a (b + k * a) := by
  obtain ⟨s, t, e⟩ := h
  exact ⟨s - t * k, t, by rw [← e]; ring⟩

theorem Cop.neg_right {a b : R} (h : Cop a b) : Cop a (-b) := by
  obtain ⟨s, t, e⟩ := h
  exact ⟨s, -t, by rw [← e]; ring⟩

theorem Cop.neg_left {a b : R} (h : Cop a b) : Cop (-a) b := h.symm.neg_right.symm

theorem Cop.dvd_one {a b d : R} (h : Cop a b) (ha : d ∣ a) (hb : d ∣ b) : d ∣ 1 := by
  obtain ⟨s, t, e⟩ := h
  rw [← e]
  exact dvd_add (dvd_mul_of_dvd_right ha s) (dvd_mul_of_dvd_right hb t)

theorem Cop.of_eq {a b b' : R} (h : Cop a b) (e : b = b') : Cop a b' := e ▸ h

/-! ## 2. Cubes from coprime factors -/

/-- **Associates of a cube**: `αβ = γ³`, `(α, β) = 1`, `d = s'α + t'γ` dividing `α` and `γ`
give `α ∣ d³` and `d³ ∣ α`. -/
theorem cube_assoc_gen {α β γ d s t s' t' : R} (h : α * β = γ ^ 3) (hc : s * α + t * β = 1)
    (hdα : d ∣ α) (hdγ : d ∣ γ) (hd : d = s' * α + t' * γ) : α ∣ d ^ 3 ∧ d ^ 3 ∣ α := by
  refine ⟨⟨s' ^ 3 * α ^ 2 + 3 * s' ^ 2 * α * t' * γ + 3 * s' * t' ^ 2 * γ ^ 2 + t' ^ 3 * β, ?_⟩, ?_⟩
  · rw [hd]; linear_combination (-(t' ^ 3)) * h
  · obtain ⟨e, rfl⟩ := hdα
    obtain ⟨g, rfl⟩ := hdγ
    refine ⟨d * e * (s * e) ^ 3 + g ^ 3 * (t * (3 * (s * (d * e)) ^ 2 + 3 * (s * (d * e)) * (t * β)
      + (t * β) ^ 2)), ?_⟩
    linear_combination (-(d * e * (1 + (s * (d * e) + t * β) + (s * (d * e) + t * β) ^ 2))) * hc
      + (t * (3 * (s * (d * e)) ^ 2 + 3 * (s * (d * e)) * (t * β) + (t * β) ^ 2)) * h

end CopRing

theorem unit_intCS {m n : ℤ} (h : m * n = 1) : n = 1 ∨ n = -1 := by
  have h' : m.natAbs * n.natAbs = 1 := by rw [← Int.natAbs_mul, h]; rfl
  have hn : n.natAbs = 1 := by
    exact Nat.eq_one_of_mul_eq_one_left h'
  rcases Int.natAbs_eq n with e | e
  · left; rw [e, hn]; rfl
  · right; rw [e, hn]; rfl

/-- **Coprime factors of a cube in `ℤ` are cubes.** -/
theorem int_cube {X Y Z : ℤ} (h : X * Y = Z ^ 3) (hc : Cop X Y) : ∃ g : ℤ, X = g ^ 3 := by
  obtain ⟨s, t, e⟩ := hc
  have hd := Int.gcd_eq_gcd_ab X Z
  have h1 : ((Int.gcd X Z : ℕ) : ℤ) ∣ X := Int.gcd_dvd_left _ _
  have h2 : ((Int.gcd X Z : ℕ) : ℤ) ∣ Z := Int.gcd_dvd_right _ _
  generalize ((Int.gcd X Z : ℕ) : ℤ) = d at hd h1 h2
  obtain ⟨⟨m, hm⟩, ⟨n, hn⟩⟩ := cube_assoc_gen h e h1 h2
    (show d = Int.gcdA X Z * X + Int.gcdB X Z * Z by rw [hd]; ring)
  by_cases hX : X = 0
  · exact ⟨0, by rw [hX]; rfl⟩
  · have hmn : X * (m * n) = X * 1 := by
      rw [Int.mul_one]; calc X * (m * n) = (X * m) * n := by ring
        _ = X := by rw [← hm, ← hn]
    rcases unit_intCS (Int.eq_of_mul_eq_mul_left hX hmn) with h1 | h1
    · exact ⟨d, by rw [hn, h1, Int.mul_one]⟩
    · exact ⟨-d, by rw [hn, h1]; ring⟩

/-! ## 3. `ℤ[ω]` is norm-Euclidean -/

/-- Nearest-integer quotient. -/
def rndCS (A n : ℤ) : ℤ := (2 * A + n) / (2 * n)

theorem rndCS_bd (A n : ℤ) (hn : 0 < n) :
    -n ≤ 2 * (A - rndCS A n * n) ∧ 2 * (A - rndCS A n * n) ≤ n := by
  have e := Int.mul_ediv_add_emod (2 * A + n) (2 * n)
  have h0 := Int.emod_nonneg (2 * A + n) (show 2 * n ≠ 0 by omega)
  have h1 := Int.emod_lt_of_pos (2 * A + n) (show 0 < 2 * n by omega)
  unfold rndCS
  generalize (2 * A + n) / (2 * n) = q at *
  generalize (2 * A + n) % (2 * n) = r at *
  have e' : 2 * (q * n) + r = 2 * A + n := by rw [← e]; ring
  generalize q * n = M at *
  constructor <;> omega

theorem box_bdCS (f1 f2 n : ℤ) (h1 : -n ≤ f1) (h2 : f1 ≤ n) (h3 : -n ≤ f2) (h4 : f2 ≤ n) :
    f1 * f1 - f1 * f2 + f2 * f2 ≤ 3 * (n * n) := by
  have a1 := Int.mul_nonneg (show 0 ≤ n - f1 by omega) (show 0 ≤ n + f1 by omega)
  have a2 := Int.mul_nonneg (show 0 ≤ n - f2 by omega) (show 0 ≤ n + f2 by omega)
  have a3 := Int.mul_nonneg (show 0 ≤ n - f1 by omega) (show 0 ≤ n - f2 by omega)
  have a4 := Int.mul_nonneg (show 0 ≤ n + f1 by omega) (show 0 ≤ n + f2 by omega)
  have e1 : (n - f1) * (n + f1) = n * n - f1 * f1 := by ring
  have e2 : (n - f2) * (n + f2) = n * n - f2 * f2 := by ring
  have e3 : (n - f1) * (n - f2) = n * n - n * f1 - n * f2 + f1 * f2 := by ring
  have e4 : (n + f1) * (n + f2) = n * n + n * f1 + n * f2 + f1 * f2 := by ring
  rw [e1] at a1; rw [e2] at a2; rw [e3] at a3; rw [e4] at a4
  generalize n * n = N at *
  generalize f1 * f1 = P at *
  generalize f2 * f2 = P' at *
  generalize f1 * f2 = M at *
  generalize n * f1 = K at *
  generalize n * f2 = K' at *
  omega

theorem zw_intMul (a b : ℤ) : ((a * b : ℤ) : ZW) = (a : ZW) * (b : ZW) :=
  ZW.ext (by rw [re_mul, re_intCast, re_intCast, re_intCast, im_intCast, im_intCast]; ring)
    (by rw [im_mul, im_intCast, re_intCast, re_intCast, im_intCast, im_intCast]; ring)

theorem zw_intPow (a : ℤ) : ∀ n : ℕ, ((a ^ n : ℤ) : ZW) = (a : ZW) ^ n
  | 0 => by rw [pow_zero, pow_zero]; rfl
  | n + 1 => by rw [pow_succ, zw_intMul, zw_intPow a n, pow_succ]

theorem nW_pos {b : ZW} (hb : b ≠ 0) : 0 < nW b := by
  have h0 := nW_nonneg b
  rcases Int.lt_or_le 0 (nW b) with h | h
  · exact h
  · exact absurd (nW_eq_zero (by omega)) hb

/-- **Division with remainder in `ℤ[ω]`.** -/
theorem zw_div (a b : ZW) (hb : b ≠ 0) : ∃ q : ZW, nW (a - q * b) < nW b := by
  have hn := nW_pos hb
  generalize hN : nW b = n at hn
  generalize hw : a * cjW b = w
  refine ⟨⟨rndCS w.re n, rndCS w.im n⟩, ?_⟩
  generalize hq : (⟨rndCS w.re n, rndCS w.im n⟩ : ZW) = q
  have key : (a - q * b) * cjW b = ⟨w.re - q.re * n, w.im - q.im * n⟩ := by
    rw [sub_mul, hw, mul_assoc, mul_cjW, hN]
    exact ZW.ext (by simp only [re_sub, re_mul, re_intCast, im_intCast]; ring)
      (by simp only [im_sub, im_mul, re_intCast, im_intCast]; ring)
  have hn2 := congrArg nW key
  rw [nW_mul, nW_cjW, hN] at hn2
  have b1 := rndCS_bd w.re n hn
  have b2 := rndCS_bd w.im n hn
  have hqr : q.re = rndCS w.re n := by rw [← hq]
  have hqi : q.im = rndCS w.im n := by rw [← hq]
  rw [← hqr] at b1
  rw [← hqi] at b2
  have bx := box_bdCS _ _ n b1.1 b1.2 b2.1 b2.2
  have e4 : 4 * nW (⟨w.re - q.re * n, w.im - q.im * n⟩ : ZW)
      = 2 * (w.re - q.re * n) * (2 * (w.re - q.re * n))
        - 2 * (w.re - q.re * n) * (2 * (w.im - q.im * n))
        + 2 * (w.im - q.im * n) * (2 * (w.im - q.im * n)) := by simp only [nW]; ring
  rw [← hn2] at e4
  have h4 : 4 * nW (a - q * b) * n ≤ 3 * n * n := by
    rw [show 4 * nW (a - q * b) * n = 4 * (nW (a - q * b) * n) by ring, e4]
    rw [show 3 * n * n = 3 * (n * n) by ring]
    exact bx
  have h5 : 4 * nW (a - q * b) ≤ 3 * n := Int.le_of_mul_le_mul_right h4 hn
  have h6 := nW_nonneg (a - q * b)
  omega

/-- **Bezout in `ℤ[ω]`**: a common divisor in the ideal `(a, b)`. -/
theorem zw_bezout : ∀ (m : ℕ) (a b : ZW), (nW b).toNat < m →
    ∃ d s t : ZW, d ∣ a ∧ d ∣ b ∧ d = s * a + t * b
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | m + 1, a, b, h => by
    by_cases hb : b = 0
    · exact ⟨a, 1, 0, dvd_refl a, by rw [hb]; exact dvd_zero a, by ring⟩
    · obtain ⟨q, hq⟩ := zw_div a b hb
      have h0 := nW_nonneg (a - q * b)
      obtain ⟨d, s, t, h1, h2, h3⟩ := zw_bezout m b (a - q * b) (by omega)
      refine ⟨d, t, s - t * q, ?_, h1, by rw [h3]; ring⟩
      have : a = (a - q * b) + q * b := by ring
      rw [this]
      exact dvd_add h2 (dvd_mul_of_dvd_right h1 q)

theorem nW_eq_one_of_mul {m n : ZW} (h : m * n = 1) : nW n = 1 := by
  have e := congrArg nW h
  rw [nW_mul, show nW 1 = 1 from rfl] at e
  have h1 := nW_nonneg m
  have h2 := nW_nonneg n
  exact Int.eq_one_of_mul_eq_one_left h2 e

/-- **Coprime factors of a rational cube in `ℤ[ω]`**: `α = ε δ³` with `ε` a unit. -/
theorem zw_cube {α β : ZW} {c : ℤ} (h : α * β = (c : ZW) ^ 3) (hc : Cop α β) (hα : α ≠ 0) :
    ∃ k, k < 6 ∧ ∃ δ : ZW, α = uW k * δ ^ 3 := by
  obtain ⟨s, t, e⟩ := hc
  obtain ⟨d, s', t', h1, h2, h3⟩ := zw_bezout _ α (c : ZW) (Nat.lt_succ_self _)
  obtain ⟨⟨m, hm⟩, ⟨n, hn⟩⟩ := cube_assoc_gen h e h1 h2 h3
  have hmn : α * (m * n) = α * 1 := by
    rw [mul_one]; calc α * (m * n) = (α * m) * n := by ring
      _ = α := by rw [← hm, ← hn]
  obtain ⟨k, hk, hu⟩ := unit_of_norm_one (nW_eq_one_of_mul (zw_cancel hα hmn))
  exact ⟨k, hk, d, by rw [hn, hu, mul_comm]⟩

/-- **Units modulo cubes**: `ε δ³ = ωʲ δ'³`, `j < 3`. -/
theorem unit_cube_red :
    ∀ k, k < 6 → ∀ δ : ZW, ∃ j, j < 3 ∧ ∃ δ' : ZW, uW k * δ ^ 3 = omW ^ j * δ' ^ 3
  | 0, _, δ => ⟨0, by decide, δ, by rw [pow_zero]; rfl⟩
  | 1, _, δ => ⟨2, by decide, -δ, by
      rw [show uW 1 = -(omW ^ 2) by decide]; ring⟩
  | 2, _, δ => ⟨1, by decide, δ, by rw [show uW 2 = omW ^ 1 by decide]⟩
  | 3, _, δ => ⟨0, by decide, -δ, by rw [show uW 3 = -(omW ^ 0) by decide]; ring⟩
  | 4, _, δ => ⟨2, by decide, δ, by rw [show uW 4 = omW ^ 2 by decide]⟩
  | 5, _, δ => ⟨1, by decide, -δ, by rw [show uW 5 = -(omW ^ 1) by decide]; ring⟩
  | k + 6, hk, _ => absurd hk (by omega)

/-! ## 4. Explicit formulas -/

theorem cube_fCS (u v : ℤ) :
    (⟨u, v⟩ : ZW) ^ 3 = ⟨u ^ 3 + v ^ 3 - 3 * u * v ^ 2, 3 * u ^ 2 * v - 3 * u * v ^ 2⟩ := by
  rw [show (⟨u, v⟩ : ZW) ^ 3 = (⟨u, v⟩ : ZW) * ⟨u, v⟩ * ⟨u, v⟩ by ring]
  exact ZW.ext (by simp only [re_mul, im_mul]; ring) (by simp only [re_mul, im_mul]; ring)

theorem om_mulCS (a b : ℤ) : omW * (⟨a, b⟩ : ZW) = ⟨-b, a - b⟩ :=
  ZW.ext (by simp only [omW, re_mul]; ring) (by simp only [omW, im_mul]; ring)

theorem om2_mulCS (a b : ℤ) : omW ^ 2 * (⟨a, b⟩ : ZW) = ⟨b - a, -a⟩ := by
  rw [pow_two, mul_assoc, om_mulCS, om_mulCS]
  congr 1 <;> ring

/-- `a + bω` and `a + bω̄` are coprime when `(a, b) = 1` and `(a² − ab + b², 3) = 1`. -/
theorem cop_conj {u v : ℤ} (h : Cop u v) (h3 : Cop (nW ⟨u, v⟩) 3) :
    Cop (⟨u, v⟩ : ZW) (cjW ⟨u, v⟩) := by
  obtain ⟨s, t, e⟩ := h
  obtain ⟨s', t', e'⟩ := h3
  unfold nW at e'
  simp only at e'
  refine ⟨(⟨s', 0⟩ : ZW) * ⟨u - v, -v⟩
      - (⟨t', 0⟩ : ZW) * ⟨1, 2⟩ * ((⟨t, 0⟩ : ZW) - ⟨s, 0⟩ * ⟨-1, -1⟩),
    -((⟨t', 0⟩ : ZW) * ⟨1, 2⟩ * ((⟨s, 0⟩ : ZW) * ⟨0, 1⟩ - ⟨t, 0⟩)), ?_⟩
  refine ZW.ext ?_ ?_
  · simp only [cjW, re_mul, im_mul, re_add, im_add, re_sub, im_sub, re_neg, im_neg, re_one]
    linear_combination e' + 3 * t' * e
  · simp only [cjW, re_mul, im_mul, re_add, im_add, re_sub, im_sub, re_neg, im_neg, im_one]
    ring

/-- A common divisor of `u, v` divides every coordinate of `w (u + vω)³`. -/
theorem cop_of_cube {x y u v : ℤ} (w : ZW) (hc : Cop x y) (h : (⟨x, y⟩ : ZW) = w * ⟨u, v⟩ ^ 3) :
    Cop u v := by
  have hd := Int.gcd_eq_gcd_ab u v
  have h1 : ((Int.gcd u v : ℕ) : ℤ) ∣ u := Int.gcd_dvd_left _ _
  have h2 : ((Int.gcd u v : ℕ) : ℤ) ∣ v := Int.gcd_dvd_right _ _
  have hw : WDvd ((Int.gcd u v : ℕ) : ℤ) (⟨x, y⟩ : ZW) := by
    obtain ⟨z, hz⟩ := (wdvd_iff (l := ((Int.gcd u v : ℕ) : ℤ)) (z := ⟨u, v⟩)).mpr ⟨h1, h2⟩
    refine ⟨z * (w * (⟨u, v⟩ : ZW) ^ 2), ?_⟩
    rw [h]
    linear_combination (w * (⟨u, v⟩ : ZW) ^ 2) * hz
  obtain ⟨hx, hy⟩ := wdvd_iff.mp hw
  have h1' := hc.dvd_one hx hy
  have hg : ((Int.gcd u v : ℕ) : ℤ) = 1 := by
    have := Int.eq_one_of_dvd_one (Int.natCast_nonneg _) h1'
    exact this
  exact ⟨Int.gcdA u v, Int.gcdB u v, by rw [← hg, hd]; ring⟩

/-! ## 5. Integer lemmas -/

theorem cop3CS {S : ℤ} (h : S % 3 ≠ 0) : Cop S 3 := by
  by_cases h1 : S % 3 = 1
  · exact ⟨1, -(S / 3), by omega⟩
  · exact ⟨-1, S / 3 + 1, by omega⟩

theorem not_cop_dvd {a b : ℤ} (h : Cop a b) {d : ℤ} (hd : 2 ≤ d) (ha : d ∣ a) (hb : d ∣ b) :
    False := by
  have := Int.le_of_dvd (by decide) (h.dvd_one ha hb)
  omega

theorem sub_dvd_powCS (a b : ℤ) : ∀ n : ℕ, a - b ∣ a ^ n - b ^ n
  | 0 => ⟨0, by ring⟩
  | n + 1 => by
    obtain ⟨k, hk⟩ := sub_dvd_powCS a b n
    exact ⟨a * k + b ^ n, by rw [pow_succ, pow_succ]; linear_combination a * hk⟩

theorem neg_one_powCS : ∀ n : ℕ, (-1 : ℤ) ^ n = 1 ∨ (-1 : ℤ) ^ n = -1
  | 0 => Or.inl rfl
  | n + 1 => by
    rcases neg_one_powCS n with h | h
    · exact Or.inr (by rw [pow_succ, h]; rfl)
    · exact Or.inl (by rw [pow_succ, h]; rfl)

theorem isPrime3 : IsPrime 3 := by
  refine ⟨by decide, fun d hd => ?_⟩
  rcases d with _ | _ | _ | _ | d
  · exact absurd (Nat.eq_zero_of_zero_dvd hd) (by decide)
  · exact Or.inl rfl
  · exact absurd hd (by decide)
  · exact Or.inr rfl
  · exact absurd (Nat.le_of_dvd (by decide) hd) (by omega)

theorem prime_dvd_cube {p : ℕ} (hp : IsPrime p) {z : ℤ} (h : (p : ℤ) ∣ z ^ 3) : (p : ℤ) ∣ z := by
  rw [show z ^ 3 = z * (z * z) by ring] at h
  rcases zdvd_mul hp _ _ h with h | h
  · exact h
  · rcases zdvd_mul hp _ _ h with h | h <;> exact h

theorem prime_not_dvd_one {p : ℕ} (hp : IsPrime p) : ¬ (p : ℤ) ∣ 1 := by
  intro h
  have := Int.le_of_dvd (by decide) h
  have := hp.1
  omega

theorem dvd_of_eqCS {p a b : ℤ} (h : p ∣ a) (e : a = b) : p ∣ b := e ▸ h

/-- **A prime `p ≡ 2 (mod 3)` does not divide `x² − xy + y²` for coprime `x, y`.** -/
theorem not_dvd_normCS {p : ℕ} (hp : IsPrime p) (h3 : p % 3 = 2) {x y : ℤ} (hc : Cop x y) :
    ¬ (p : ℤ) ∣ x ^ 2 - x * y + y ^ 2 := by
  intro h
  have hp2 := hp.1
  have hsum : (p : ℤ) ∣ x ^ 3 + y ^ 3 := dvd_trans h ⟨x + y, by ring⟩
  have hpm : p = 3 * (p / 3) + 2 := by omega
  generalize p / 3 = m at hpm
  have hcube : x ^ 3 + y ^ 3 ∣ (x ^ 3) ^ m - (-(y ^ 3)) ^ m := by
    have := sub_dvd_powCS (x ^ 3) (-(y ^ 3)) m
    rwa [show x ^ 3 - -(y ^ 3) = x ^ 3 + y ^ 3 by ring] at this
  have hfx := flt hp x
  have hfy := flt hp y
  have hkey : (p : ℤ) ∣ x * y * (y - (-1 : ℤ) ^ m * x) := by
    have d1 : (p : ℤ) ∣ x ^ 2 * y ^ 2 * ((x ^ 3) ^ m - (-(y ^ 3)) ^ m) :=
      dvd_mul_of_dvd_right (dvd_trans hsum hcube) _
    have d2 : (p : ℤ) ∣ (x ^ p - x) * y ^ 2 - (-1 : ℤ) ^ m * x ^ 2 * (y ^ p - y) :=
      dvd_sub (dvd_mul_of_dvd_left hfx _) (dvd_mul_of_dvd_right hfy _)
    have d3 := dvd_sub d1 d2
    rw [show x ^ p = x ^ 2 * (x ^ 3) ^ m by rw [hpm]; ring,
      show y ^ p = y ^ 2 * (y ^ 3) ^ m by rw [hpm]; ring,
      show (-(y ^ 3)) ^ m = (-1 : ℤ) ^ m * (y ^ 3) ^ m by rw [neg_eq_neg_one_mul, mul_pow]] at d3
    generalize (-1 : ℤ) ^ m = E at d3 ⊢
    generalize (x ^ 3) ^ m = Xm at d3
    generalize (y ^ 3) ^ m = Ym at d3
    exact dvd_of_eqCS d3 (by ring)
  have hxdv : ¬ (p : ℤ) ∣ x := fun hx => by
    have hy2 : (p : ℤ) ∣ y * y :=
      dvd_of_eqCS (dvd_sub h (dvd_sub (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hx x) 1)
        (dvd_mul_of_dvd_left hx y))) (by ring)
    have hy : (p : ℤ) ∣ y := (zdvd_mul hp _ _ hy2).elim id id
    exact prime_not_dvd_one hp (hc.dvd_one hx hy)
  have hydv : ¬ (p : ℤ) ∣ y := fun hy => by
    have hx2 : (p : ℤ) ∣ x * x :=
      dvd_of_eqCS (dvd_sub h (dvd_sub (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hy y) 1)
        (dvd_mul_of_dvd_right hy x))) (by ring)
    have hx : (p : ℤ) ∣ x := (zdvd_mul hp _ _ hx2).elim id id
    exact prime_not_dvd_one hp (hc.dvd_one hx hy)
  rcases zdvd_mul hp _ _ hkey with h1 | h1
  · rcases zdvd_mul hp _ _ h1 with h2 | h2
    · exact hxdv h2
    · exact hydv h2
  obtain ⟨k, hk⟩ := h1
  rcases neg_one_powCS m with he | he <;> rw [he] at hk
  · -- `y ≡ x`: `x² ≡ 0`
    have hy : y = x + p * k := by rw [← hk]; ring
    have hxx : (p : ℤ) ∣ x * x :=
      dvd_of_eqCS (dvd_sub h (dvd_mul_of_dvd_left (⟨k, rfl⟩ : (p : ℤ) ∣ p * k) y))
        (by rw [hy]; ring)
    exact hxdv ((zdvd_mul hp _ _ hxx).elim id id)
  · -- `y ≡ −x`: `3x² ≡ 0`
    have hy : y = -x + p * k := by rw [← hk]; ring
    have hxx : (p : ℤ) ∣ 3 * (x * x) :=
      dvd_of_eqCS (dvd_sub h (dvd_mul_of_dvd_left (⟨k, rfl⟩ : (p : ℤ) ∣ p * k) (p * k - 3 * x)))
        (by rw [hy]; ring)
    rcases zdvd_mul hp _ _ hxx with h3' | h3'
    · have h3n : p ∣ 3 := by have := Int.natAbs_dvd_natAbs.mpr h3'; exact this
      have := Nat.le_of_dvd (by decide) h3n
      have hp2' : p = 2 := by omega
      rw [hp2'] at h3n
      exact absurd h3n (by decide)
    · exact hxdv ((zdvd_mul hp _ _ h3').elim id id)

/-! ## Guards -/

/-- info: 'TDLean.Millennium.BSD.CS.int_cube' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms int_cube

/-- info: 'TDLean.Millennium.BSD.CS.zw_bezout' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms zw_bezout

/-- info: 'TDLean.Millennium.BSD.CS.zw_cube' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms zw_cube

/-- info: 'TDLean.Millennium.BSD.CS.unit_cube_red' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms unit_cube_red

/-- info: 'TDLean.Millennium.BSD.CS.cop_conj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cop_conj

/-- info: 'TDLean.Millennium.BSD.CS.cop_of_cube' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cop_of_cube

/-- info: 'TDLean.Millennium.BSD.CS.not_dvd_normCS' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms not_dvd_normCS

end TDLean.Millennium.BSD.CS
