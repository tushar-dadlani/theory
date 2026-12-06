import TDLean.Millennium.HeckeC3EdsRoot
import TDLean.Millennium.HeckeC3GoodU

set_option linter.style.longLine false

/-!
# PairCong consolidation L2.1: the x-only EDS of a general Weierstrass model, twist, good model, descent to `u`

`docs/paircong_consolidation.md` §5 step 1, §8 row L2.1; `docs/paircong_edsroot_probe.md` §5.

Everything is **one** sequence, `HeckeC3EdsRoot.edsW B f₃ f₄` (doubling recursion, no division), with
the b-invariant parameters plugged in (`psiB`):
`B = 4x³ + b₂x² + 2b₄x + b₆`, `f₃ = 3x⁴ + b₂x³ + 3b₄x² + 3b₆x + b₈`,
`f₄ = 2x⁶ + b₂x⁵ + 5b₄x⁴ + 10b₆x³ + 10b₈x² + (b₂b₈ − b₄b₆)x + (b₄b₈ − b₆²)`.

* §1 `edsW_scale` (**the only induction**): `B'² = c³B²` ⟹ `edsW B' (c²f₃) (c³f₄) n = c^{wt n}·edsW B f₃ f₄ n`,
  `wt n = (n² − 1)/4` (odd `n`), `(n² − 4)/4` (even `n`). `B` enters only through `B²`, so no square root
  of `c` is needed. `edsW_map`: `edsW` commutes with ring maps.
* §2 change of variables: `psiB_scale` (`x = cX`), `psiB_trans` (`x = X + r`, needs `4b₈ = b₂b₆ − b₄²`).
* §3 instances: `psiE_eq` (`psiE` is `y² = x³ − x`), **`psiD_twist`**: `x_D² = D·x²` ⟹
  `ψ_n^{E_D}(x_D) = D^{wt n}·ψ_n^E(x)` (the twist `ψ^{E_D}(λx) = λ^{(n²−1)/2}ψ^E(x)` without `λ`);
  `psiD_good`: `ψ_n^{E_D}(2iX + 1) = (−4)^{wt n}·ψ_n^{good}(X)` (good model `(a₁..a₆) = (1−i, −i, 1−2i, 2i, 1+i)`,
  `b = (−6i, −1+i, 1, −i)`); **`psiG_refl`**: `ψ^{good}_n(i − X) = ψ^{good}_n(X)` (the `[i]`-action).
* §4 descent to `u = X² − iX`: the ring `Q2 i u = S[X]/(X² − iX − u)`, its reflection `X ↦ i − X`, and
  `psiU i u n := (ψ^{good}_n(X̂)).a`. **`psiG_eq_psiU`**: `ψ^{good}_n(t) = psiU i (t² − it) n` in any ring with
  `2` cancellable; `psiU_map` (naturality: `psiU` is a polynomial in `u`).
* §5 **`psiU_root_of`**: `4u = 1 − D x²` and `ψ_n^E(x) = 0` ⟹ `psiU i u n = 0`; **`psiU_root`**: at
  every route C transversal value, `psiU (u_O) (2P+1) = 0` with `4u_O = 1 − D·x₀(O)²` (from `edsRoot`).

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.HeckeC3EDS

open TDLean.Millennium.HeckeC3EdsRoot (edsW edsW_one edsW_two edsW_three edsW_four edsW_odd edsW_even psiE)

/-! ## 1. Scaling and naturality of `edsW` -/

section generic

variable {S : Type} [CommRing S]

/-- the half weight: `(n² − 1)/4` for odd `n`, `(n² − 4)/4` for even `n` -/
def wt (n : ℕ) : ℕ := if n % 2 = 0 then (n / 2 - 1) * (n / 2 + 1) else n / 2 * (n / 2 + 1)

theorem odd_ne (h : ℕ) : ¬ ((2 * h + 1) % 2 = 0) := fun e => by
  have e' : (2 * h + 1) % 2 = 1 := by omega
  rw [e'] at e
  exact Nat.one_ne_zero e

theorem wt_odd (h : ℕ) : wt (2 * h + 1) = h * (h + 1) := by
  have h2 : (2 * h + 1) / 2 = h := by omega
  unfold wt; rw [if_neg (odd_ne h), h2]

theorem wt_even (h : ℕ) : wt (2 * h + 2) = h * (h + 2) := by
  have h1 : (2 * h + 2) % 2 = 0 := by omega
  have h2 : (2 * h + 2) / 2 - 1 = h := by omega
  have h3 : (2 * h + 2) / 2 + 1 = h + 2 := by omega
  unfold wt; rw [if_pos h1, h2, h3]

theorem wt_one : wt 1 = 0 := by rw [show 1 = 2 * 0 + 1 from rfl, wt_odd]
theorem wt_two : wt 2 = 0 := by rw [show 2 = 2 * 0 + 2 from rfl, wt_even]
theorem wt_three : wt 3 = 2 := by rw [show 3 = 2 * 1 + 1 from rfl, wt_odd]
theorem wt_four : wt 4 = 3 := by rw [show 4 = 2 * 1 + 2 from rfl, wt_even]

/-- exponents of the odd step, `k = 2l` -/
theorem eo_ev (l : ℕ) : wt (2 * (2 * l) + 5) = 3 + wt (2 * l + 4) + 3 * wt (2 * l + 2) ∧
    wt (2 * (2 * l) + 5) = wt (2 * l + 1) + 3 * wt (2 * l + 3) := by
  rw [show 2 * (2 * l) + 5 = 2 * (2 * l + 2) + 1 by ring, show 2 * l + 4 = 2 * (l + 1) + 2 by ring,
    show 2 * l + 3 = 2 * (l + 1) + 1 by ring, wt_odd, wt_odd, wt_odd, wt_even, wt_even]
  constructor <;> ring

/-- exponents of the odd step, `k = 2l + 1` -/
theorem eo_od (l : ℕ) : wt (2 * (2 * l + 1) + 5) = wt (2 * l + 1 + 4) + 3 * wt (2 * l + 1 + 2) ∧
    wt (2 * (2 * l + 1) + 5) = 3 + wt (2 * l + 1 + 1) + 3 * wt (2 * l + 1 + 3) := by
  rw [show 2 * (2 * l + 1) + 5 = 2 * (2 * l + 3) + 1 by ring, show 2 * l + 1 + 4 = 2 * (l + 2) + 1 by ring,
    show 2 * l + 1 + 2 = 2 * (l + 1) + 1 by ring, show 2 * l + 1 + 1 = 2 * l + 2 by ring,
    show 2 * l + 1 + 3 = 2 * (l + 1) + 2 by ring, wt_odd, wt_odd, wt_odd, wt_even, wt_even]
  constructor <;> ring

/-- exponents of the even step, `k = 2l` -/
theorem ee_ev (l : ℕ) : wt (2 * (2 * l) + 6) = wt (2 * l + 3) + wt (2 * l + 5) + 2 * wt (2 * l + 2) ∧
    wt (2 * (2 * l) + 6) = wt (2 * l + 3) + wt (2 * l + 1) + 2 * wt (2 * l + 4) := by
  rw [show 2 * (2 * l) + 6 = 2 * (2 * l + 2) + 2 by ring, show 2 * l + 3 = 2 * (l + 1) + 1 by ring,
    show 2 * l + 5 = 2 * (l + 2) + 1 by ring, show 2 * l + 4 = 2 * (l + 1) + 2 by ring,
    wt_odd, wt_odd, wt_odd, wt_even, wt_even, wt_even]
  constructor <;> ring

/-- exponents of the even step, `k = 2l + 1` -/
theorem ee_od (l : ℕ) : wt (2 * (2 * l + 1) + 6) = wt (2 * l + 1 + 3) + wt (2 * l + 1 + 5) + 2 * wt (2 * l + 1 + 2) ∧
    wt (2 * (2 * l + 1) + 6) = wt (2 * l + 1 + 3) + wt (2 * l + 1 + 1) + 2 * wt (2 * l + 1 + 4) := by
  rw [show 2 * (2 * l + 1) + 6 = 2 * (2 * l + 3) + 2 by ring, show 2 * l + 1 + 3 = 2 * (l + 1) + 2 by ring,
    show 2 * l + 1 + 5 = 2 * (l + 2) + 2 by ring, show 2 * l + 1 + 2 = 2 * (l + 1) + 1 by ring,
    show 2 * l + 1 + 1 = 2 * l + 2 by ring, show 2 * l + 1 + 4 = 2 * (l + 2) + 1 by ring,
    wt_odd, wt_odd, wt_even, wt_even, wt_even, wt_even]
  constructor <;> ring

theorem pow_split (c : S) {E a b : ℕ} (h : E = a + 3 * b) : c ^ E = c ^ a * (c ^ b) ^ 3 := by
  rw [h, pow_add, pow_mul, ← pow_mul, ← pow_mul, mul_comm b 3]

theorem pow_split3 (c : S) {E a b : ℕ} (h : E = 3 + a + 3 * b) : c ^ E = c ^ 3 * c ^ a * (c ^ b) ^ 3 := by
  rw [h, pow_add, pow_add, pow_mul, ← pow_mul, ← pow_mul, mul_comm b 3]

theorem pow_split2 (c : S) {E a b d : ℕ} (h : E = a + b + 2 * d) : c ^ E = c ^ a * c ^ b * (c ^ d) ^ 2 := by
  rw [h, pow_add, pow_add, ← pow_mul, mul_comm d 2]

/-- **Scaling of the EDS** (the only induction of this file). -/
theorem edsW_scale {B B' f3 f4 c : S} (hB : B' ^ 2 = c ^ 3 * B ^ 2) :
    ∀ n, edsW B' (c ^ 2 * f3) (c ^ 3 * f4) n = c ^ wt n * edsW B f3 f4 n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ =>
      rw [show edsW B' (c ^ 2 * f3) (c ^ 3 * f4) 0 = 0 by rw [edsW], show edsW B f3 f4 0 = 0 by rw [edsW], mul_zero]
    | 1, _ => rw [edsW_one, edsW_one, wt_one, pow_zero, one_mul]
    | 2, _ => rw [edsW_two, edsW_two, wt_two, pow_zero, one_mul]
    | 3, _ => rw [edsW_three, edsW_three, wt_three]
    | 4, _ => rw [edsW_four, edsW_four, wt_four]
    | n + 5, ih =>
      have I : ∀ m, m < n + 5 → edsW B' (c ^ 2 * f3) (c ^ 3 * f4) m = c ^ wt m * edsW B f3 f4 m := ih
      rcases Nat.mod_two_eq_zero_or_one n with hn2 | hn2
      · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
        rw [edsW_odd, edsW_odd, I (k + 4) (by omega), I (k + 2) (by omega), I (k + 1) (by omega),
          I (k + 3) (by omega)]
        rcases Nat.mod_two_eq_zero_or_one k with hk | hk
        · obtain ⟨l, rfl⟩ : ∃ l, k = 2 * l := ⟨k / 2, by omega⟩
          rw [if_pos hk, if_pos hk]
          have e1 := pow_split3 c (eo_ev l).1
          have e2 := pow_split c (eo_ev l).2
          linear_combination (c ^ wt (2 * l + 4) * (c ^ wt (2 * l + 2)) ^ 3 * edsW B f3 f4 (2 * l + 4)
              * edsW B f3 f4 (2 * l + 2) ^ 3) * hB
            - (B ^ 2 * edsW B f3 f4 (2 * l + 4) * edsW B f3 f4 (2 * l + 2) ^ 3) * e1
            + (edsW B f3 f4 (2 * l + 1) * edsW B f3 f4 (2 * l + 3) ^ 3) * e2
        · obtain ⟨l, rfl⟩ : ∃ l, k = 2 * l + 1 := ⟨k / 2, by omega⟩
          have hk' : ¬ ((2 * l + 1) % 2 = 0) := odd_ne l
          rw [if_neg hk', if_neg hk']
          have e1 := pow_split c (eo_od l).1
          have e2 := pow_split3 c (eo_od l).2
          linear_combination -(edsW B f3 f4 (2 * l + 1 + 4) * edsW B f3 f4 (2 * l + 1 + 2) ^ 3) * e1
            - (c ^ wt (2 * l + 1 + 1) * (c ^ wt (2 * l + 1 + 3)) ^ 3 * edsW B f3 f4 (2 * l + 1 + 1)
              * edsW B f3 f4 (2 * l + 1 + 3) ^ 3) * hB
            + (B ^ 2 * edsW B f3 f4 (2 * l + 1 + 1) * edsW B f3 f4 (2 * l + 1 + 3) ^ 3) * e2
      · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
        rw [show 2 * k + 1 + 5 = 2 * k + 6 from rfl] at I ⊢
        rw [edsW_even, edsW_even, I (k + 3) (by omega), I (k + 5) (by omega), I (k + 2) (by omega),
          I (k + 1) (by omega), I (k + 4) (by omega)]
        rcases Nat.mod_two_eq_zero_or_one k with hk | hk
        · obtain ⟨l, rfl⟩ : ∃ l, k = 2 * l := ⟨k / 2, by omega⟩
          have e1 := pow_split2 c (ee_ev l).1
          have e2 := pow_split2 c (ee_ev l).2
          linear_combination -(edsW B f3 f4 (2 * l + 3) * edsW B f3 f4 (2 * l + 5) * edsW B f3 f4 (2 * l + 2) ^ 2) * e1
            + (edsW B f3 f4 (2 * l + 3) * edsW B f3 f4 (2 * l + 1) * edsW B f3 f4 (2 * l + 4) ^ 2) * e2
        · obtain ⟨l, rfl⟩ : ∃ l, k = 2 * l + 1 := ⟨k / 2, by omega⟩
          have e1 := pow_split2 c (ee_od l).1
          have e2 := pow_split2 c (ee_od l).2
          linear_combination -(edsW B f3 f4 (2 * l + 1 + 3) * edsW B f3 f4 (2 * l + 1 + 5)
              * edsW B f3 f4 (2 * l + 1 + 2) ^ 2) * e1
            + (edsW B f3 f4 (2 * l + 1 + 3) * edsW B f3 f4 (2 * l + 1 + 1) * edsW B f3 f4 (2 * l + 1 + 4) ^ 2) * e2

/-- `edsW` depends on `B` only through `B²` -/
theorem edsW_sq {B B' f3 f4 : S} (hB : B' ^ 2 = B ^ 2) (n : ℕ) : edsW B' f3 f4 n = edsW B f3 f4 n := by
  have h := edsW_scale (c := (1 : S)) (B := B) (B' := B') (f3 := f3) (f4 := f4)
    (by rw [one_pow, one_mul]; exact hB) n
  simp only [one_pow, one_mul] at h
  exact h

/-- **`edsW` commutes with ring maps.** -/
theorem edsW_map {T : Type} [CommRing T] (φ : S →+* T) (B f3 f4 : S) :
    ∀ n, φ (edsW B f3 f4 n) = edsW (φ B) (φ f3) (φ f4) n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ =>
      rw [show edsW B f3 f4 0 = 0 by rw [edsW], show edsW (φ B) (φ f3) (φ f4) 0 = 0 by rw [edsW], φ.map_zero]
    | 1, _ => rw [edsW_one, edsW_one, φ.map_one]
    | 2, _ => rw [edsW_two, edsW_two, φ.map_one]
    | 3, _ => rw [edsW_three, edsW_three]
    | 4, _ => rw [edsW_four, edsW_four]
    | n + 5, ih =>
      have I : ∀ m, m < n + 5 → φ (edsW B f3 f4 m) = edsW (φ B) (φ f3) (φ f4) m := ih
      rcases Nat.mod_two_eq_zero_or_one n with hn2 | hn2
      · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
        rw [edsW_odd, edsW_odd]
        rcases Nat.mod_two_eq_zero_or_one k with hk | hk
        · simp only [hk, ↓reduceIte, TDLean.TorsorAlg.rh_sub, φ.map_mul, φ.map_pow]
          rw [I (k + 4) (by omega), I (k + 2) (by omega), I (k + 1) (by omega),
            I (k + 3) (by omega)]
        · have hk' : ¬ (k % 2 = 0) := fun e => by rw [hk] at e; exact Nat.one_ne_zero e
          simp only [hk', ↓reduceIte, TDLean.TorsorAlg.rh_sub, φ.map_mul, φ.map_pow]
          rw [I (k + 4) (by omega), I (k + 2) (by omega), I (k + 1) (by omega),
            I (k + 3) (by omega)]
      · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
        rw [show 2 * k + 1 + 5 = 2 * k + 6 from rfl] at I ⊢
        rw [edsW_even, edsW_even]
        simp only [TDLean.TorsorAlg.rh_sub, φ.map_mul, φ.map_pow]
        rw [I (k + 3) (by omega), I (k + 5) (by omega), I (k + 2) (by omega), I (k + 1) (by omega),
          I (k + 4) (by omega)]

/-! ## 2. The b-invariant parameters and the change of variables -/

/-- `B = ψ₂² = 4x³ + b₂x² + 2b₄x + b₆` -/
def Bb (b2 b4 b6 x : S) : S := 4 * x ^ 3 + b2 * x ^ 2 + 2 * b4 * x + b6

/-- `f₃ = ψ₃` -/
def f3b (b2 b4 b6 b8 x : S) : S := 3 * x ^ 4 + b2 * x ^ 3 + 3 * b4 * x ^ 2 + 3 * b6 * x + b8

/-- `f₄ = ψ₄/ψ₂` -/
def f4b (b2 b4 b6 b8 x : S) : S :=
  2 * x ^ 6 + b2 * x ^ 5 + 5 * b4 * x ^ 4 + 10 * b6 * x ^ 3 + 10 * b8 * x ^ 2 + (b2 * b8 - b4 * b6) * x
    + (b4 * b8 - b6 ^ 2)

/-- **the x-only EDS of the Weierstrass model with b-invariants `b₂, b₄, b₆, b₈`** (`ψ_n` for odd `n`,
`ψ_n/ψ₂` for even `n`), defined through `edsW` -/
def psiB (b2 b4 b6 b8 x : S) (n : ℕ) : S := edsW (Bb b2 b4 b6 x) (f3b b2 b4 b6 b8 x) (f4b b2 b4 b6 b8 x) n

/-- the same from the a-invariants -/
def psiW (a1 a2 a3 a4 a6 x : S) (n : ℕ) : S :=
  psiB (a1 ^ 2 + 4 * a2) (2 * a4 + a1 * a3) (a3 ^ 2 + 4 * a6)
    (a1 ^ 2 * a6 + 4 * a2 * a6 - a1 * a3 * a4 + a2 * a3 ^ 2 - a4 ^ 2) x n

theorem brel_a (a1 a2 a3 a4 a6 : S) :
    4 * (a1 ^ 2 * a6 + 4 * a2 * a6 - a1 * a3 * a4 + a2 * a3 ^ 2 - a4 ^ 2)
      = (a1 ^ 2 + 4 * a2) * (a3 ^ 2 + 4 * a6) - (2 * a4 + a1 * a3) ^ 2 := by ring

/-- **scaling** `x = cX` -/
theorem psiB_scale {b2 b4 b6 b8 b2' b4' b6' b8' c : S} (X : S) (h2 : b2 = c * b2') (h4 : b4 = c ^ 2 * b4')
    (h6 : b6 = c ^ 3 * b6') (h8 : b8 = c ^ 4 * b8') (n : ℕ) :
    psiB b2 b4 b6 b8 (c * X) n = (c ^ 2) ^ wt n * psiB b2' b4' b6' b8' X n := by
  have hB : Bb b2 b4 b6 (c * X) ^ 2 = (c ^ 2) ^ 3 * Bb b2' b4' b6' X ^ 2 := by
    unfold Bb; rw [h2, h4, h6]; ring
  have h := edsW_scale (f3 := f3b b2' b4' b6' b8' X) (f4 := f4b b2' b4' b6' b8' X) hB n
  unfold psiB
  rw [← h]
  congr 1
  · unfold f3b; rw [h2, h4, h6, h8]; ring
  · unfold f4b; rw [h2, h4, h6, h8]; ring

/-- **translation** `x = X + r` -/
theorem psiB_trans {b2 b4 b6 b8 : S} (r X : S) (hrel : 4 * b8 = b2 * b6 - b4 ^ 2) (n : ℕ) :
    psiB b2 b4 b6 b8 (X + r) n
      = psiB (b2 + 12 * r) (b4 + r * b2 + 6 * r ^ 2) (b6 + 2 * r * b4 + r ^ 2 * b2 + 4 * r ^ 3)
          (b8 + 3 * r * b6 + 3 * r ^ 2 * b4 + r ^ 3 * b2 + 3 * r ^ 4) X n := by
  unfold psiB
  congr 1
  · unfold Bb; ring
  · unfold f3b; ring
  · unfold f4b; linear_combination (r ^ 2 + 2 * X * r) * hrel

/-! ## 3. Instances: `E`, its twist `E_D`, the good model -/

/-- `psiE` is the instance `y² = x³ − x` (`b = (0, −2, 0, −1)`) -/
theorem psiE_eq (x : S) (n : ℕ) : psiE x n = psiB 0 (-2) 0 (-1) x n := by
  unfold psiE psiB Bb f3b f4b
  congr 1 <;> ring

/-- `ψ` of the twist `E_D : y² = x³ − Dx` (`b = (0, −2D, 0, −D²)`) -/
def psiD (D x : S) (n : ℕ) : S := psiB 0 (-2 * D) 0 (-D ^ 2) x n

/-- **the twist identity**: `x_D² = D·x²` ⟹ `ψ_n^{E_D}(x_D) = D^{wt n}·ψ_n^E(x)` -/
theorem psiD_twist {D x xD : S} (h : xD ^ 2 = D * x ^ 2) (n : ℕ) : psiD D xD n = D ^ wt n * psiE x n := by
  rw [psiE_eq]
  have hB : Bb 0 (-2 * D) 0 xD ^ 2 = D ^ 3 * Bb 0 (-2) 0 x ^ 2 := by
    unfold Bb
    linear_combination (16 * ((xD ^ 2) ^ 2 + xD ^ 2 * (D * x ^ 2) + (D * x ^ 2) ^ 2)
      - 32 * D * (xD ^ 2 + D * x ^ 2) + 16 * D ^ 2) * h
  have e := edsW_scale (f3 := f3b 0 (-2) 0 (-1) x) (f4 := f4b 0 (-2) 0 (-1) x) hB n
  unfold psiD psiB
  rw [← e]
  congr 1
  · unfold f3b; linear_combination (3 * (xD ^ 2 + D * x ^ 2) - 6 * D) * h
  · unfold f4b
    linear_combination (2 * ((xD ^ 2) ^ 2 + xD ^ 2 * (D * x ^ 2) + (D * x ^ 2) ^ 2)
      - 10 * D * (xD ^ 2 + D * x ^ 2) - 10 * D ^ 2) * h

/-- `ψ` of the good model `(a₁..a₆) = (1−i, −i, 1−2i, 2i, 1+i)`, `b = (−6i, −1+i, 1, −i)` -/
def psiG (i X : S) (n : ℕ) : S := psiB (-6 * i) (-1 + i) 1 (-i) X n

theorem psiG_eq_psiW (i X : S) (hi : i * i = -1) (n : ℕ) :
    psiG i X n = psiW (1 - i) (-i) (1 - 2 * i) (2 * i) (1 + i) X n := by
  unfold psiG psiW
  have e2 : (1 - i) ^ 2 + 4 * -i = -6 * i := by linear_combination hi
  have e4 : 2 * (2 * i) + (1 - i) * (1 - 2 * i) = -1 + i := by linear_combination 2 * hi
  have e6 : (1 - 2 * i) ^ 2 + 4 * (1 + i) = 1 := by linear_combination 4 * hi
  have e8 : (1 - i) ^ 2 * (1 + i) + 4 * -i * (1 + i) - (1 - i) * (1 - 2 * i) * (2 * i) + -i * (1 - 2 * i) ^ 2
      - (2 * i) ^ 2 = -i := by
    linear_combination (1 - 7 * i) * hi
  rw [e2, e4, e6, e8]

variable {i : S} (hi : i * i = -1)

include hi in
/-- **the good model and `E_D`**: `ψ_n^{E_D}(2iX + 1) = (−4)^{wt n}·ψ_n^{good}(X)` (`D = 1 + 2i`) -/
theorem psiD_good (X : S) (n : ℕ) :
    psiD (TDLean.Constructive.EllGoodModel.Dt i) (2 * i * X + 1) n = (-4) ^ wt n * psiG i X n := by
  unfold psiD TDLean.Constructive.EllGoodModel.Dt psiG
  rw [psiB_trans 1 (2 * i * X) (by ring)]
  rw [psiB_scale (c := 2 * i) X (b2' := -6 * i) (b4' := -1 + i) (b6' := 1) (b8' := -i)
    (by linear_combination 12 * hi) (by linear_combination (4 - 4 * i) * hi)
    (by linear_combination (-8 * i) * hi) (by linear_combination (16 * i ^ 3 - 16 * i - 4) * hi)]
  rw [show (2 * i) ^ 2 = (-4 : S) by linear_combination 4 * hi]

include hi in
/-- **the `[i]`-reflection**: `ψ^{good}_n(i − X) = ψ^{good}_n(X)` for every `n` -/
theorem psiG_refl (X : S) (n : ℕ) : psiG i (i - X) n = psiG i X n := by
  unfold psiG
  rw [show i - X = -1 * X + i by ring, psiB_trans i (-1 * X) (by linear_combination hi)]
  rw [psiB_scale (c := -1) X (b2' := -6 * i) (b4' := -1 + i) (b6' := 1) (b8' := -i)
    (by ring) (by ring) (by linear_combination (2 - 2 * i) * hi) (by linear_combination (3 * i - 3 * i ^ 2) * hi)]
  rw [show ((-1 : S) ^ 2) = 1 by ring, one_pow, one_mul]

end generic

/-! ## 4. Descent to `u = X² − iX` -/

section descent

variable {S : Type} [CommRing S]

theorem psiB_map {T : Type} [CommRing T] (φ : S →+* T) (b2 b4 b6 b8 x : S) (n : ℕ) :
    φ (psiB b2 b4 b6 b8 x n) = psiB (φ b2) (φ b4) (φ b6) (φ b8) (φ x) n := by
  unfold psiB
  rw [edsW_map]
  congr 1
  · simp only [Bb, φ.map_add, φ.map_mul, φ.map_pow, map_ofNat]
  · simp only [f3b, φ.map_add, φ.map_mul, φ.map_pow, map_ofNat]
  · simp only [f4b, φ.map_add, φ.map_mul, φ.map_pow, map_ofNat, TDLean.TorsorAlg.rh_sub]

theorem psiE_map {T : Type} [CommRing T] (φ : S →+* T) (x : S) (n : ℕ) : φ (psiE x n) = psiE (φ x) n := by
  rw [psiE_eq, psiE_eq, psiB_map]
  congr 1 <;> simp only [φ.map_zero, φ.map_neg, φ.map_one, map_ofNat]

theorem psiG_map {T : Type} [CommRing T] (φ : S →+* T) (i X : S) (n : ℕ) :
    φ (psiG i X n) = psiG (φ i) (φ X) n := by
  unfold psiG
  rw [psiB_map]
  congr 1 <;> simp only [φ.map_neg, φ.map_one, φ.map_mul, φ.map_add, map_ofNat]

/-- `S[X]/(X² − iX − u)`, elements `a + bX` -/
@[ext] structure Q2 {S : Type*} (i u : S) where
  a : S
  b : S

namespace Q2

variable {i u : S}

instance : Zero (Q2 i u) := ⟨⟨0, 0⟩⟩
instance : One (Q2 i u) := ⟨⟨1, 0⟩⟩
instance : Add (Q2 i u) := ⟨fun x y => ⟨x.a + y.a, x.b + y.b⟩⟩
instance : Neg (Q2 i u) := ⟨fun x => ⟨-x.a, -x.b⟩⟩
instance : Sub (Q2 i u) := ⟨fun x y => ⟨x.a - y.a, x.b - y.b⟩⟩
instance : Mul (Q2 i u) := ⟨fun x y => ⟨x.a * y.a + u * (x.b * y.b), x.a * y.b + x.b * y.a + i * (x.b * y.b)⟩⟩

theorem zero_a : (0 : Q2 i u).a = 0 := rfl
theorem zero_b : (0 : Q2 i u).b = 0 := rfl
theorem one_a : (1 : Q2 i u).a = 1 := rfl
theorem one_b : (1 : Q2 i u).b = 0 := rfl
theorem add_a (x y : Q2 i u) : (x + y).a = x.a + y.a := rfl
theorem add_b (x y : Q2 i u) : (x + y).b = x.b + y.b := rfl
theorem neg_a (x : Q2 i u) : (-x).a = -x.a := rfl
theorem neg_b (x : Q2 i u) : (-x).b = -x.b := rfl
theorem sub_a (x y : Q2 i u) : (x - y).a = x.a - y.a := rfl
theorem sub_b (x y : Q2 i u) : (x - y).b = x.b - y.b := rfl
theorem mul_a (x y : Q2 i u) : (x * y).a = x.a * y.a + u * (x.b * y.b) := rfl
theorem mul_b (x y : Q2 i u) : (x * y).b = x.a * y.b + x.b * y.a + i * (x.b * y.b) := rfl

instance instCommRing : CommRing (Q2 i u) where
  add_assoc x y z := by ext <;> simp only [add_a, add_b] <;> ring
  zero_add x := by ext <;> simp only [add_a, add_b, zero_a, zero_b] <;> ring
  add_zero x := by ext <;> simp only [add_a, add_b, zero_a, zero_b] <;> ring
  nsmul := nsmulRec
  add_comm x y := by ext <;> simp only [add_a, add_b] <;> ring
  left_distrib x y z := by ext <;> simp only [add_a, add_b, mul_a, mul_b] <;> ring
  right_distrib x y z := by ext <;> simp only [add_a, add_b, mul_a, mul_b] <;> ring
  zero_mul x := by ext <;> simp only [mul_a, mul_b, zero_a, zero_b] <;> ring
  mul_zero x := by ext <;> simp only [mul_a, mul_b, zero_a, zero_b] <;> ring
  mul_assoc x y z := by ext <;> simp only [mul_a, mul_b] <;> ring
  one_mul x := by ext <;> simp only [mul_a, mul_b, one_a, one_b] <;> ring
  mul_one x := by ext <;> simp only [mul_a, mul_b, one_a, one_b] <;> ring
  zsmul := zsmulRec
  sub_eq_add_neg x y := by ext <;> simp only [add_a, add_b, sub_a, sub_b, neg_a, neg_b] <;> ring
  neg_add_cancel x := by ext <;> simp only [add_a, add_b, neg_a, neg_b, zero_a, zero_b] <;> ring
  mul_comm x y := by ext <;> simp only [mul_a, mul_b] <;> ring

/-- constants -/
def ofS : S →+* Q2 i u where
  toFun c := ⟨c, 0⟩
  map_one' := rfl
  map_mul' c d := by ext <;> simp only [mul_a, mul_b] <;> ring
  map_zero' := rfl
  map_add' c d := by ext <;> simp only [add_a, add_b] <;> ring

theorem ofS_a (c : S) : (ofS c : Q2 i u).a = c := rfl
theorem ofS_b (c : S) : (ofS c : Q2 i u).b = 0 := rfl

theorem ofS_mul_a (c : S) (z : Q2 i u) : (ofS c * z).a = c * z.a := by
  rw [mul_a, ofS_a, ofS_b]; ring

/-- the generator `X̂`, `X̂² = iX̂ + u` -/
def Xh : Q2 i u := ⟨0, 1⟩

theorem Xh_rel : (Xh : Q2 i u) ^ 2 - ofS i * Xh = ofS u := by
  ext <;> simp only [pow_two, sub_a, sub_b, mul_a, mul_b, ofS_a, ofS_b, Xh] <;> ring

/-- evaluation at a root `t` of `X² − iX − u` -/
def eval (t : S) (ht : t * t = i * t + u) : Q2 i u →+* S where
  toFun x := x.a + t * x.b
  map_one' := by simp only [one_a, one_b]; ring
  map_mul' x y := by simp only [mul_a, mul_b]; linear_combination (-(x.b * y.b)) * ht
  map_zero' := by simp only [zero_a, zero_b]; ring
  map_add' x y := by simp only [add_a, add_b]; ring

theorem eval_apply (t : S) (ht : t * t = i * t + u) (x : Q2 i u) : eval t ht x = x.a + t * x.b := rfl

/-- the reflection `X ↦ i − X` -/
def refl : Q2 i u →+* Q2 i u where
  toFun x := ⟨x.a + i * x.b, -x.b⟩
  map_one' := by ext <;> simp only [one_a, one_b] <;> ring
  map_mul' x y := by ext <;> simp only [mul_a, mul_b] <;> ring
  map_zero' := by ext <;> simp only [zero_a, zero_b] <;> ring
  map_add' x y := by ext <;> simp only [add_a, add_b] <;> ring

theorem refl_b (x : Q2 i u) : (refl x).b = -x.b := rfl

theorem refl_ofS (c : S) : refl (ofS c : Q2 i u) = ofS c := by
  ext
  · show c + i * 0 = c; ring
  · show -(0 : S) = 0; ring

theorem refl_Xh : refl (Xh : Q2 i u) = ofS i - Xh := by
  ext
  · show 0 + i * 1 = i - 0; ring
  · show -(1 : S) = 0 - 1; ring

/-- functoriality -/
def map {T : Type} [CommRing T] (φ : S →+* T) : Q2 i u →+* Q2 (φ i) (φ u) where
  toFun x := ⟨φ x.a, φ x.b⟩
  map_one' := by ext <;> simp only [one_a, one_b, φ.map_one, φ.map_zero]
  map_mul' x y := by ext <;> simp only [mul_a, mul_b, φ.map_add, φ.map_mul]
  map_zero' := by ext <;> simp only [zero_a, zero_b, φ.map_zero]
  map_add' x y := by ext <;> simp only [add_a, add_b, φ.map_add]

theorem map_a {T : Type} [CommRing T] (φ : S →+* T) (x : Q2 i u) : (map φ x).a = φ x.a := rfl

theorem map_ofS {T : Type} [CommRing T] (φ : S →+* T) (c : S) : map φ (ofS c : Q2 i u) = ofS (φ c) := by
  ext
  · rfl
  · show φ 0 = 0; exact φ.map_zero

theorem map_Xh {T : Type} [CommRing T] (φ : S →+* T) : map φ (Xh : Q2 i u) = Xh := by
  ext
  · show φ 0 = 0; exact φ.map_zero
  · show φ 1 = 1; exact φ.map_one

end Q2

open Q2

/-- **the descended EDS**: `ψ^{good}_n` as a polynomial in `u = X² − iX` -/
def psiU (i u : S) (n : ℕ) : S := (psiG (ofS i : Q2 i u) Xh n).a

/-- the `X`-component of `ψ^{good}_n(X̂)` vanishes (`[i]`-invariance, `2` cancellable) -/
theorem psiG_b {i u : S} (hi : i * i = -1) (h2 : ∀ z : S, 2 * z = 0 → z = 0) (n : ℕ) :
    (psiG (ofS i : Q2 i u) Xh n).b = 0 := by
  have hI : (ofS i : Q2 i u) * ofS i = -1 := by
    rw [← map_mul, hi, map_neg, map_one]
  have e : refl (psiG (ofS i : Q2 i u) Xh n) = psiG (ofS i : Q2 i u) Xh n := by
    rw [psiG_map, refl_ofS, refl_Xh, psiG_refl hI]
  have eb := congrArg Q2.b e
  rw [refl_b] at eb
  exact h2 _ (by linear_combination -eb)

/-- **descent**: `ψ^{good}_n(t) = psiU i (t² − it) n` -/
theorem psiG_eq_psiU {i : S} (hi : i * i = -1) (h2 : ∀ z : S, 2 * z = 0 → z = 0) (t : S) (n : ℕ) :
    psiG i t n = psiU i (t ^ 2 - i * t) n := by
  have ht : t * t = i * t + (t ^ 2 - i * t) := by ring
  have e := psiG_map (eval (i := i) (u := t ^ 2 - i * t) t ht) (ofS i) Xh n
  have e1 : eval (i := i) (u := t ^ 2 - i * t) t ht (ofS i) = i := by
    rw [eval_apply, ofS_a, ofS_b, mul_zero, add_zero]
  have e2 : eval (i := i) (u := t ^ 2 - i * t) t ht Xh = t := by
    rw [eval_apply]; show 0 + t * 1 = t; ring
  rw [e1, e2, eval_apply, psiG_b hi h2, mul_zero, add_zero] at e
  exact e.symm

/-- **naturality** of `psiU` (it is a polynomial in `u` over the ring generated by `i`) -/
theorem psiU_map {T : Type} [CommRing T] (φ : S →+* T) (i u : S) (n : ℕ) :
    φ (psiU i u n) = psiU (φ i) (φ u) n := by
  unfold psiU
  rw [← map_a, psiG_map, map_ofS, map_Xh]

/-! ## 5. The root transfer `ψ_n^E(x) = 0 ⟹ psiU(u) = 0`, `4u = 1 − Dx²` -/

open TDLean.Constructive.EllGoodModel (Dt)

/-- **root transfer** from `E` (coordinate `x`) to the descended good model (coordinate `u`) -/
theorem psiU_root_of {i : S} (hi : i * i = -1) {x u : S}
    (hu : 4 * u = 1 - Dt i * x ^ 2) {n : ℕ} (hx : psiE x n = 0)
    (hc : ∀ z : S, (-4) ^ wt n * z = 0 → z = 0) : psiU i u n = 0 := by
  have hI : (ofS i : Q2 i u) * ofS i = -1 := by
    rw [← map_mul, hi, map_neg, map_one]
  have hX := Xh_rel (i := i) (u := u)
  have hu' : (4 : Q2 i u) * ofS u = 1 - Dt (ofS i : Q2 i u) * ofS x ^ 2 := by
    have e := congrArg (ofS (i := i) (u := u)) hu
    unfold Dt at e ⊢
    rw [map_mul, TDLean.TorsorAlg.rh_sub, map_mul, map_add, map_mul, map_one, map_pow, map_ofNat,
      map_ofNat] at e
    exact e
  have hxD : (2 * ofS i * Xh + 1 : Q2 i u) ^ 2 = Dt (ofS i : Q2 i u) * ofS x ^ 2 := by
    rw [TDLean.Millennium.HeckeC3GoodU.xD_sq hI]
    unfold TDLean.Millennium.HeckeC3GoodU.uX
    rw [hX]
    linear_combination -hu'
  have e1 := psiD_twist hxD n
  rw [← psiE_map, hx, map_zero, mul_zero, psiD_good hI] at e1
  have e2 := congrArg Q2.a e1
  rw [show ((-4 : Q2 i u) ^ wt n) = ofS ((-4) ^ wt n) by rw [map_pow, map_neg, map_ofNat], ofS_mul_a,
    zero_a] at e2
  exact hc _ e2

end descent

/-! ## 6. Route C: `psiU` vanishes at every transversal `u_O = (1 − D·x₀(O)²)/4` -/

section label

open TDLean.Constructive
open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Millennium.HeckeC3Digit (tP)
open TDLean.Millennium.HeckeC3TorsorRoots
open TDLean.Millennium.HeckeC3EdsRoot (edsRoot)
open TDLean.Millennium.HeckeC3Cx
open TDLean.Constructive.EllGoodModel (Dt)

/-- `u = (1 − D x²)/4` in `CxQ` -/
def uO (x : CxQ) : CxQ := CxQ.invInt 4 * (1 - Dt CxQ.i * x ^ 2)

theorem four_inv : (4 : CxQ) * CxQ.invInt 4 = 1 := by
  have h := CxQ.intCast_mul_invInt (d := 4) (by decide)
  rw [Int.cast_ofNat] at h
  exact h

theorem four_uO (x : CxQ) : 4 * uO x = 1 - Dt CxQ.i * x ^ 2 := by
  unfold uO; linear_combination (1 - Dt CxQ.i * x ^ 2) * four_inv

theorem cxq_can2 (z : CxQ) (h : 2 * z = 0) : z = 0 := by
  linear_combination (2 * CxQ.invInt 4) * h - z * four_inv

theorem cxq_can4 (w : ℕ) (z : CxQ) (h : (-4) ^ w * z = 0) : z = 0 := by
  have e : (-4 : CxQ) ^ w * (-CxQ.invInt 4) ^ w = 1 := by
    rw [← mul_pow, show (-4 : CxQ) * -CxQ.invInt 4 = 4 * CxQ.invInt 4 by ring, four_inv, one_pow]
  linear_combination ((-CxQ.invInt 4) ^ w) * h - z * e

/-- **`psiU` vanishes at route C's transversal `u`-values** (`p = 2P + 1` prime). -/
theorem psiU_root {P : ℕ} (hp : IsPrime (2 * P + 1)) (r : ℕ) (hP : 1 ≤ P)
    (hm : ((2 * P + 1 : ℕ) : ℤ) = 4 * ((P / 2 : ℕ) : ℤ) + 1) (hr' : ((2 * P + 1 : ℕ) : ℤ) ∣ (r : ℤ) * r + 1)
    (h2k : Per2 P P (tP P)) (hr : r < 2 * P + 1) {g1 g2 : ℕ} (hg1 : 1 ≤ g1) (hg1P : g1 ≤ P) (hg2 : 1 ≤ g2)
    (hg2P : g2 ≤ 2 * P) :
    psiU CxQ.i (uO (xv P r hP hm hr' h2k (g1, g2))) (2 * P + 1) = 0 :=
  psiU_root_of CxQ.i_sq (four_uO _) (edsRoot hp r hP hm hr' h2k hr g1 g2 hg1 hg1P hg2 hg2P)
    (cxq_can4 _)

end label

end TDLean.Millennium.HeckeC3EDS

/-! ## Axiom guards -/

/-- info: 'TDLean.Millennium.HeckeC3EDS.edsW_scale' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3EDS.edsW_scale

/-- info: 'TDLean.Millennium.HeckeC3EDS.edsW_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3EDS.edsW_map

/-- info: 'TDLean.Millennium.HeckeC3EDS.edsW_sq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3EDS.edsW_sq

/-- info: 'TDLean.Millennium.HeckeC3EDS.psiB_scale' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3EDS.psiB_scale

/-- info: 'TDLean.Millennium.HeckeC3EDS.psiB_trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3EDS.psiB_trans

/-- info: 'TDLean.Millennium.HeckeC3EDS.psiE_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3EDS.psiE_eq

/-- info: 'TDLean.Millennium.HeckeC3EDS.psiD_twist' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3EDS.psiD_twist

/-- info: 'TDLean.Millennium.HeckeC3EDS.psiG_eq_psiW' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3EDS.psiG_eq_psiW

/-- info: 'TDLean.Millennium.HeckeC3EDS.psiD_good' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3EDS.psiD_good

/-- info: 'TDLean.Millennium.HeckeC3EDS.psiG_refl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3EDS.psiG_refl

/-- info: 'TDLean.Millennium.HeckeC3EDS.psiG_b' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3EDS.psiG_b

/-- info: 'TDLean.Millennium.HeckeC3EDS.psiG_eq_psiU' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3EDS.psiG_eq_psiU

/-- info: 'TDLean.Millennium.HeckeC3EDS.psiU_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3EDS.psiU_map

/-- info: 'TDLean.Millennium.HeckeC3EDS.psiU_root_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3EDS.psiU_root_of

/-- info: 'TDLean.Millennium.HeckeC3EDS.psiU_root' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3EDS.psiU_root
