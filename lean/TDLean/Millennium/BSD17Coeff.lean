import TDLean.Millennium.BSDThetaCoeff

/-!
# BSD (rank 2, `y² = x³ − 17x`): the Hecke character and the lattice sum, choice-free

`W17 : y² = x³ − 17x` (conductor `9248 = 2⁵·17²`, CM by `ℤ[i]`) is a quartic twist of
`y² = x³ − x`. Its `L`-series is `Σ_{α primary} ψ(α) N(α)^{−s}` with the Hecke character
`ψ(α) = χ̄(α) α`, where `α = x + iy` runs over the primary Gaussian integers (`y` even,
`x + y ≡ 1 (mod 4)`) and `χ(α) = (17/α)₄` is the quartic residue symbol. By quartic reciprocity
`χ(α)` depends only on `α mod 17`: under `ℤ[i]/17 ≅ 𝔽₁₇ × 𝔽₁₇` (`i ↦ ±4`), `α ↦ (u, v)` with
`u = x + 4y`, `v = x − 4y`, and `χ(α) ≡ (u/v)⁴ = (u v³)⁴` in `𝔽₁₇` (via `i ↦ 4`).

This file sets up, choice-free:

* `t17 x y = (x + 4y)(x − 4y)³ mod 17`, the table `cRe17`, `cIm17` of `χ̄(α) ∈ {0, ±1, ±i}`
  (from `t⁴ ∈ {1, 4, 16, 13} = 4^k`, `χ = i^k`), and `ψ = psiRe17 + i·psiIm17`;
* `t17_mul`, **`psi17_mul`**: `ψ(αβ) = ψ(α)ψ(β)`; `psi17_conj`: `ψ(ᾱ) = conj ψ(α)`;
  `psi17_int`: `ψ(k) = k` for `k ∈ ℤ`, `17 ∤ k`; `psi17_dvd`: `ψ(α) = 0` if `17 ∣ N α`;
* **`thetaCoeff17 n`** `= Σ_{x, y ∈ [−n, n], y even, x + y ≡ 1 (4), x² + y² = n} psiRe17 x y`, where
  `psiRe17 x y ∈ {x, y, −x, −y, 0}` is `Re ψ(x + iy)`, a weight periodic mod `17` times `x` or `y`.
-/

namespace TDLean.Millennium.BSD.CF

open TDLean.Factor.EuclidLoop (IsPrime)

/-- `y² = x³ − 17x` (conductor `9248 = 2⁵·17²`). -/
def W17 : WeierstrassCurve ℤ := ⟨0, 0, 0, -17, 0⟩

theorem W17_disc : W17.Δ = 314432 := by decide

theorem W17_disc_factor : (314432 : ℤ) = 2 ^ 6 * 17 ^ 3 := by decide

/-! ## 1. The quartic character mod `17` -/

/-- `t(x + iy) = (x + 4y)(x − 4y)³ mod 17`; `χ(x + iy) = i^k` where `t⁴ ≡ 4^k (mod 17)`. -/
def t17 (x y : ℤ) : ℤ := ((x + 4 * y) * (x - 4 * y) ^ 3) % 17

/-- `Re χ̄` as a function of `t`. -/
def cRe17 (t : ℤ) : ℤ := if t ^ 4 % 17 = 1 then 1 else if t ^ 4 % 17 = 16 then -1 else 0

/-- `Im χ̄` as a function of `t` (`χ = i ↔ t⁴ ≡ 4`, so `χ̄ = −i`). -/
def cIm17 (t : ℤ) : ℤ := if t ^ 4 % 17 = 4 then -1 else if t ^ 4 % 17 = 13 then 1 else 0

/-- `Re ψ(x + iy)`, `ψ(α) = χ̄(α) α`. -/
def psiRe17 (x y : ℤ) : ℤ := cRe17 (t17 x y) * x - cIm17 (t17 x y) * y

/-- `Im ψ(x + iy)`. -/
def psiIm17 (x y : ℤ) : ℤ := cRe17 (t17 x y) * y + cIm17 (t17 x y) * x

theorem t17_range (x y : ℤ) : 0 ≤ t17 x y ∧ t17 x y < 17 := by
  unfold t17; constructor <;> omega

/-- Congruence mod `17` is a ring congruence (by hand, choice-free). -/
theorem dvd17_mul {a a' b b' : ℤ} (ha : (17 : ℤ) ∣ a - a') (hb : (17 : ℤ) ∣ b - b') :
    (17 : ℤ) ∣ a * b - a' * b' := by
  obtain ⟨r, hr⟩ := ha
  obtain ⟨s, hs⟩ := hb
  exact ⟨r * b + a' * s, by linear_combination b * hr + a' * hs⟩

theorem dvd17_pow3 {a a' : ℤ} (ha : (17 : ℤ) ∣ a - a') : (17 : ℤ) ∣ a ^ 3 - a' ^ 3 := by
  have h2 := dvd17_mul ha ha
  have h3 := dvd17_mul h2 ha
  rw [show a ^ 3 = a * a * a by ring, show a' ^ 3 = a' * a' * a' by ring]
  exact h3

theorem emod17_of_dvd {a b : ℤ} (h : (17 : ℤ) ∣ a - b) : a % 17 = b % 17 := by
  obtain ⟨r, hr⟩ := h
  rw [show a = b + 17 * r by omega, Int.add_mul_emod_self_left]

/-- **`t` is multiplicative**: `t(αβ) ≡ t(α) t(β) (mod 17)`. -/
theorem t17_mul (x y u v : ℤ) :
    t17 (x * u - y * v) (x * v + y * u) = (t17 x y * t17 u v) % 17 := by
  unfold t17
  rw [← Int.mul_emod]
  apply emod17_of_dvd
  have h1 : (17 : ℤ) ∣ (x * u - y * v + 4 * (x * v + y * u)) - (x + 4 * y) * (u + 4 * v) :=
    ⟨-(y * v), by ring⟩
  have h2 : (17 : ℤ) ∣ (x * u - y * v - 4 * (x * v + y * u)) - (x - 4 * y) * (u - 4 * v) :=
    ⟨-(y * v), by ring⟩
  have h := dvd17_mul h1 (dvd17_pow3 h2)
  rw [show (x + 4 * y) * (x - 4 * y) ^ 3 * ((u + 4 * v) * (u - 4 * v) ^ 3) =
    (x + 4 * y) * (u + 4 * v) * ((x - 4 * y) * (u - 4 * v)) ^ 3 by ring]
  exact h

/-- The table is a character of `(ℤ/17)`: `χ̄(st) = χ̄(s) χ̄(t)`. -/
theorem tab17_mul : ∀ s : ℕ, s < 17 → ∀ t : ℕ, t < 17 →
    cRe17 (((s : ℤ) * t) % 17) = cRe17 s * cRe17 t - cIm17 s * cIm17 t ∧
    cIm17 (((s : ℤ) * t) % 17) = cRe17 s * cIm17 t + cIm17 s * cRe17 t := by
  decide +kernel

/-- Conjugation: `t(ᾱ) = v u³` vs `t(α) = u v³`. -/
theorem tab17_conj : ∀ u : ℕ, u < 17 → ∀ v : ℕ, v < 17 →
    cRe17 (((v : ℤ) * (u : ℤ) ^ 3) % 17) = cRe17 (((u : ℤ) * (v : ℤ) ^ 3) % 17) ∧
    cIm17 (((v : ℤ) * (u : ℤ) ^ 3) % 17) = -cIm17 (((u : ℤ) * (v : ℤ) ^ 3) % 17) := by
  decide +kernel

/-- Rational integers prime to `17` have `χ = 1`. -/
theorem tab17_int : ∀ k : ℕ, k < 17 →
    cRe17 (((k : ℤ) * (k : ℤ) ^ 3) % 17) = (if k = 0 then 0 else 1) ∧
    cIm17 (((k : ℤ) * (k : ℤ) ^ 3) % 17) = 0 := by
  decide +kernel

theorem tab17_zero : cRe17 0 = 0 ∧ cIm17 0 = 0 := by decide

theorem nat_of_range {t : ℤ} (h0 : 0 ≤ t) (h1 : t < 17) : ∃ n : ℕ, n < 17 ∧ t = n :=
  ⟨t.toNat, by omega, (Int.toNat_of_nonneg h0).symm⟩

theorem c17_emod (t : ℤ) : cRe17 (t % 17) = cRe17 t ∧ cIm17 (t % 17) = cIm17 t := by
  have e : (t % 17) ^ 4 % 17 = t ^ 4 % 17 := by
    apply emod17_of_dvd
    have h1 : (17 : ℤ) ∣ t % 17 - t := ⟨-(t / 17), by have := Int.emod_add_mul_ediv t 17; omega⟩
    have := dvd17_mul (dvd17_mul h1 h1) (dvd17_mul h1 h1)
    rw [show (t % 17) ^ 4 = t % 17 * (t % 17) * (t % 17 * (t % 17)) by ring,
      show t ^ 4 = t * t * (t * t) by ring]
    exact this
  unfold cRe17 cIm17
  rw [e]; exact ⟨rfl, rfl⟩

/-- **`ψ` is multiplicative**: `ψ(αβ) = ψ(α)ψ(β)` for `α = x + iy`, `β = u + iv`. -/
theorem psi17_mul (x y u v : ℤ) :
    psiRe17 (x * u - y * v) (x * v + y * u) =
      psiRe17 x y * psiRe17 u v - psiIm17 x y * psiIm17 u v ∧
    psiIm17 (x * u - y * v) (x * v + y * u) =
      psiRe17 x y * psiIm17 u v + psiIm17 x y * psiRe17 u v := by
  obtain ⟨s, hs, es⟩ := nat_of_range (t17_range x y).1 (t17_range x y).2
  obtain ⟨t, ht, et⟩ := nat_of_range (t17_range u v).1 (t17_range u v).2
  obtain ⟨h1, h2⟩ := tab17_mul s hs t ht
  unfold psiRe17 psiIm17
  rw [t17_mul, es, et, h1, h2]
  constructor <;> ring

/-- `ψ(ᾱ) = conj ψ(α)`. -/
theorem psi17_conj (x y : ℤ) : psiRe17 x (-y) = psiRe17 x y ∧ psiIm17 x (-y) = -psiIm17 x y := by
  obtain ⟨u, hu, eu⟩ := nat_of_range (show 0 ≤ (x + 4 * y) % 17 by omega)
    (show (x + 4 * y) % 17 < 17 by omega)
  obtain ⟨v, hv, ev⟩ := nat_of_range (show 0 ≤ (x - 4 * y) % 17 by omega)
    (show (x - 4 * y) % 17 < 17 by omega)
  have k1 : t17 x y = (((u : ℤ) * (v : ℤ) ^ 3) % 17) := by
    unfold t17
    apply emod17_of_dvd
    have a1 : (17 : ℤ) ∣ (x + 4 * y) - u := ⟨(x + 4 * y) / 17, by
      have := Int.emod_add_mul_ediv (x + 4 * y) 17; omega⟩
    have a2 : (17 : ℤ) ∣ (x - 4 * y) - v := ⟨(x - 4 * y) / 17, by
      have := Int.emod_add_mul_ediv (x - 4 * y) 17; omega⟩
    exact dvd17_mul a1 (dvd17_pow3 a2)
  have k2 : t17 x (-y) = (((v : ℤ) * (u : ℤ) ^ 3) % 17) := by
    unfold t17
    apply emod17_of_dvd
    have a1 : (17 : ℤ) ∣ (x + 4 * y) - u := ⟨(x + 4 * y) / 17, by
      have := Int.emod_add_mul_ediv (x + 4 * y) 17; omega⟩
    have a2 : (17 : ℤ) ∣ (x - 4 * y) - v := ⟨(x - 4 * y) / 17, by
      have := Int.emod_add_mul_ediv (x - 4 * y) 17; omega⟩
    rw [show x + 4 * -y = x - 4 * y by ring, show x - 4 * -y = x + 4 * y by ring]
    exact dvd17_mul a2 (dvd17_pow3 a1)
  obtain ⟨c1, c2⟩ := tab17_conj u hu v hv
  unfold psiRe17 psiIm17
  rw [k1, k2, c1, c2]
  constructor <;> ring

/-- `ψ(k) = k` for a rational integer `k` prime to `17`. -/
theorem psi17_int (k : ℤ) (hk : ¬ (17 : ℤ) ∣ k) : psiRe17 k 0 = k ∧ psiIm17 k 0 = 0 := by
  obtain ⟨n, hn, en⟩ := nat_of_range (show 0 ≤ k % 17 by omega) (show k % 17 < 17 by omega)
  have hn0 : n ≠ 0 := by
    rintro rfl; exact hk (Int.dvd_of_emod_eq_zero (by rw [en]; rfl))
  have k1 : t17 k 0 = (((n : ℤ) * (n : ℤ) ^ 3) % 17) := by
    unfold t17
    apply emod17_of_dvd
    have a1 : (17 : ℤ) ∣ (k + 4 * 0) - n := ⟨k / 17, by
      have := Int.emod_add_mul_ediv k 17; omega⟩
    have a2 : (17 : ℤ) ∣ (k - 4 * 0) - n := ⟨k / 17, by
      have := Int.emod_add_mul_ediv k 17; omega⟩
    exact dvd17_mul a1 (dvd17_pow3 a2)
  obtain ⟨c1, c2⟩ := tab17_int n hn
  rw [if_neg hn0] at c1
  unfold psiRe17 psiIm17
  rw [k1, c1, c2]
  constructor <;> ring

theorem isPrime17 : IsPrime 17 := ⟨by decide, fun d hd => by
  have hle := Nat.le_of_dvd (by decide) hd
  have key : ∀ d, d < 18 → d ∣ 17 → d = 1 ∨ d = 17 := by decide
  exact key d (by omega) hd⟩

/-- `ψ(α) = 0` when `17 ∣ N α` (then `(1 ± 4i) ∣ α`). -/
theorem psi17_dvd {x y : ℤ} (h : (17 : ℤ) ∣ x ^ 2 + y ^ 2) :
    psiRe17 x y = 0 ∧ psiIm17 x y = 0 := by
  have h17 := isPrime17
  have hp : (17 : ℤ) ∣ (x + 4 * y) * (x - 4 * y) := by
    obtain ⟨r, hr⟩ := h
    exact ⟨r - y ^ 2, by linear_combination hr⟩
  have ht : t17 x y = 0 := by
    unfold t17
    rcases zdvd_mul h17 _ _ hp with ⟨r, hr⟩ | ⟨r, hr⟩
    · rw [hr]; exact Int.emod_eq_zero_of_dvd ⟨r * (x - 4 * y) ^ 3, by ring⟩
    · rw [hr]; exact Int.emod_eq_zero_of_dvd ⟨(x + 4 * y) * r * (17 * r) ^ 2, by ring⟩
  unfold psiRe17 psiIm17
  rw [ht, tab17_zero.1, tab17_zero.2]
  constructor <;> ring

/-! ## 2. The lattice sum -/

/-- One term: `Re ψ(x + iy)` if `x + iy` is primary of norm `n`. -/
def tc17Term (n : ℕ) (x y : ℤ) : ℤ :=
  if y % 2 = 0 ∧ (x + y) % 4 = 1 ∧ x ^ 2 + y ^ 2 = (n : ℤ) then psiRe17 x y else 0

/-- **`c₁₇(n) = Σ_{α = x + iy primary, N α = n} Re(χ̄(α) α)`**, a finite sum over the box
`[−n, n]²`: the `n`-th coefficient of the CM theta series of `y² = x³ − 17x`. -/
def thetaCoeff17 (n : ℕ) : ℤ :=
  tcS (fun i => tcS (fun j => tc17Term n ((i : ℤ) - n) ((j : ℤ) - n)) (2 * n + 1)) (2 * n + 1)

theorem thetaCoeff17_eq_box (n : ℕ) : thetaCoeff17 n = tcBox n (tcQw n psiRe17) := rfl

end TDLean.Millennium.BSD.CF
