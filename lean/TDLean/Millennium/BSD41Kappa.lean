/-
  TDLean.Millennium.BSD41Kappa -- the cusp values of the Eichler integral of `32a2` and the
  exact vanishing of Birch's sum for the `χ₄₁`-twist `E₄₁ : y² = x³ − 1681x`. Choice-free.

  Let `F(τ) = Σ aₙ/(2πin) qⁿ` be the Eichler integral of the `32a2` newform and `Φ = F(0)`.
  In `x = 4τ` the two rules `F(τ + 1/4) = i F(τ)` and `F(−1/(32τ)) = −F(τ) + Φ` give, for a
  rational `x = k + y` with `k` a nearest integer (`|y| ≤ 1/2`),

    `κ(k) = iᵏ`,   `κ(x) = iᵏ (1 − κ(−1/(2y)))`,   `F(a/n) = κ(4a/n) Φ`.

  Birch's formula then reads `L(E_n, 1) = L(32a2, 1) · S_n / √n` with
  `S_n = Σ_{a=1}^{n−1} (a/n) κ(4a/n) ∈ ℤ[i]`. Here `κ` is computed on integer pairs
  `(p, q)`, `q > 0`, with values in `ℤ[i]` as `ℤ × ℤ`; the recursion carries fuel
  (the denominator `q` goes to `2|p − kq| ≤ q`, strictly smaller except in the tie
  `|y| = 1/2`, which terminates at the next step). The two tie-breaks agree:
  `iᵏ(1 − κ(−1)) = iᵏ⁺¹(1 − κ(1)) = iᵏ(1 + i)`.

  Results: `S41_eq : S 41 = (0, 0)` (the lone zero) and `S17_eq : S 17 = (16, 0)` (sanity),
  both by `decide +kernel`.
-/

namespace TDLean.Millennium.BSD.K41

/-- Gaussian integers `a + b i` as pairs. -/
abbrev GI := Int × Int

/-- `iᵏ` for `k : ℤ`. -/
def ipow (k : Int) : GI :=
  match (k % 4).toNat with
  | 0 => (1, 0)
  | 1 => (0, 1)
  | 2 => (-1, 0)
  | _ => (0, -1)

/-- Product in `ℤ[i]`. -/
def gmul (a b : GI) : GI := (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1)

/-- The nearest integer `⌊p/q + 1/2⌋` to `p/q` (for `q > 0`). -/
def rnd (p q : Int) : Int := (2 * p + q) / (2 * q)

/-- `κ(p/q)` with fuel (`none` when the fuel runs out). `k = rnd p q`, `r = p − k q`; if `r = 0`
the value is `iᵏ`, otherwise `iᵏ (1 − κ(−q/(2r)))`, the argument normalised to a positive
denominator. -/
def kapO : Nat → Int → Int → Option GI
  | 0, _, _ => none
  | fuel + 1, p, q =>
    let k := rnd p q
    let r := p - k * q
    if r = 0 then some (ipow k)
    else
      let z := if 0 < r then kapO fuel (-q) (2 * r) else kapO fuel q (-2 * r)
      z.map fun z => gmul (ipow k) (1 - z.1, -z.2)

/-- `κ(4a/n)`, fuel `n + 2`. -/
def kappa (a n : Nat) : GI := (kapO (n + 2) (4 * a) n).getD (0, 0)

/-- The fuel suffices: every `kapO (n + 2) (4a) n`, `1 ≤ a < n`, is `some _`. -/
def allSome (n : Nat) : Bool := (List.range (n - 1)).all fun a => (kapO (n + 2) (4 * (a + 1)) n).isSome

/-- Legendre symbol by Euler's criterion. -/
def leg (a n : Nat) : Int :=
  if a % n = 0 then 0 else if a ^ ((n - 1) / 2) % n = 1 then 1 else -1

/-- Sum `Σ_{a=1}^{m} (a/n) κ(4a/n)`. -/
def Ssum (n : Nat) : Nat → GI
  | 0 => (0, 0)
  | m + 1 => let s := Ssum n m; let c := kappa (m + 1) n
    (s.1 + leg (m + 1) n * c.1, s.2 + leg (m + 1) n * c.2)

/-- Birch's sum `S_n = Σ_{a=1}^{n−1} (a/n) κ(4a/n)`. -/
def S (n : Nat) : GI := Ssum n (n - 1)

/-- Sample cusp values (cross-check with the numerics): `κ(4/3) = −1 + 2i`, `κ(8/5) = −1 + 2i`,
`κ(12/7) = −3`, `κ(20/41) = 1`. -/
theorem kappa_samples41 :
    kappa 1 3 = (-1, 2) ∧ kappa 2 5 = (-1, 2) ∧ kappa 3 7 = (-3, 0) ∧ kappa 5 41 = (1, 0) := by
  decide +kernel

/-- The forty cusp values `κ(4a/41)`, `a = 1, …, 40`. -/
theorem kappa41_list :
    (List.range 40).map (fun a => kappa (a + 1) 41) =
      [(1, 0), (1, 0), (5, 0), (1, 4), (1, 0), (1, 0), (1, 0), (1, 4), (1, 0), (1, 0),
       (1, 0), (1, 0), (1, 0), (-3, 4), (-3, 0), (1, 0), (-3, 0), (-3, 0), (1, 0), (-3, 0),
       (-3, 0), (1, 0), (-3, 0), (-3, 0), (1, 0), (-3, 0), (-3, -4), (1, 0), (1, 0), (1, 0),
       (1, 0), (1, 0), (1, -4), (1, 0), (1, 0), (1, 0), (1, -4), (5, 0), (1, 0), (1, 0)] := by
  decide +kernel

theorem allSome41 : allSome 41 = true := by decide +kernel

/-- **The lone zero (arithmetic part).** `S₄₁ = Σ_{a=1}^{40} (a/41) κ(4a/41) = 0`. -/
theorem S41_eq : S 41 = (0, 0) := by decide +kernel

/-- Sanity check: `S₁₇ = 16` (so `L(E₁₇, 1) = 16 L(32a2, 1)/√17 ≠ 0`). -/
theorem S17_eq41 : S 17 = (16, 0) := by decide +kernel

/-- Further values from the numerics: `S₇₃ = 16`, `S₁₁₃ = 64`, and the zero `S₁₃₇ = 0`. -/
theorem S_more41 : S 73 = (16, 0) ∧ S 113 = (64, 0) ∧ S 137 = (0, 0) := by decide +kernel

end TDLean.Millennium.BSD.K41
