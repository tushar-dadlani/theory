import Mathlib.Tactic.Ring

set_option linter.style.longLine false

/-!
# Route C+ (unramified half, U2a): separability of the division polynomials of `Ȳ` over `F₂`,
kernel-checked

`docs/placeat2_scoping.md` §3.2 G3: the reduction `Ȳ : Y² + Y = X³ + X²` of the good model
(`Constructive/EllGoodModel`) has `ψ₂ = 2Y + a₁X + a₃ = 1`, so every division polynomial `ψ̄ₙ` lies in
`F₂[X]`, by the recursion (characteristic 2, `ψ₂ = 1`, `b₂ = b₄ = 0`, `b₆ = b₈ = 1`)

    ψ̄₀ = 0, ψ̄₁ = ψ̄₂ = 1, ψ̄₃ = X⁴ + X + 1, ψ̄₄ = 1,
    ψ̄_{2m+1} = ψ̄_{m+2} ψ̄_m³ + ψ̄_{m−1} ψ̄_{m+1}³,
    ψ̄_{2m}   = ψ̄_m (ψ̄_{m+2} ψ̄_{m−1}² + ψ̄_{m−2} ψ̄_{m+1}²).

`F₂[X]` is encoded by bitmasks (`ℕ`, bit `k` = coefficient of `Xᵏ`): `+` is `xor`, `·` is carry-less
multiplication (`clmul`), `d/dX` keeps the odd-degree bits shifted down (`pder`). Everything is
fuel-driven structural recursion on GMP-accelerated `Nat` operations, so `decide +kernel` evaluates it.

**Checked** (`sep_small`, `sep_73`, `sep_89`): for every odd `n ≤ 41` (which contains the family prime
`17`, and `41`), and for the family primes `n = 73, 89` (route C's family: `p ≡ 1 (mod 8)`,
`p ≠ x² + 32y²`; `97` is left out only for kernel time/memory: a joint check of `73, 89, 97` ran out of
the 6 GB cap, `89` alone takes about 2 minutes), `deg ψ̄ₙ = (n² − 1)/2` and `ψ̄ₙ` is **separable**, certified by an explicit Bézout identity
`s·ψ̄ₙ + t·ψ̄ₙ' = 1` in `F₂[X]` (the cofactors are computed by the extended Euclidean algorithm and the
identity is re-checked with `clmul`/`xor`, so the certificate does not depend on the correctness of the
Euclid code).

This is a sanity anchor and fallback (per-`p` input). A **uniform** proof for all odd `n` is not given
here (see the module docstring of `HeckeC3Unram` and the report: it needs the group law of `Ȳ` and the
count `#Ȳ[n] = n²`, or injectivity of reduction on odd torsion).

No `Classical.choice`; no `native_decide`.
-/

namespace TDLean.Millennium.HeckeC3UnramSep

/-- carry-less product (fuel = bit length of `b`) -/
def clmulAux : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | f + 1, a, b, acc =>
    clmulAux f (a <<< 1) (b >>> 1) (bif Nat.beq (b &&& 1) 1 then acc ^^^ a else acc)

/-- product in `F₂[X]` -/
def clmul (a b : ℕ) : ℕ := clmulAux (Nat.log2 b + 1) a b 0

/-- degree (`deg 0 = 0` by convention) -/
def pdeg (a : ℕ) : ℕ := Nat.log2 a

/-- division with remainder in `F₂[X]` (fuel), returns `(q, r)` -/
def pdivAux : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, q, r, _ => (q, r)
  | f + 1, q, r, m =>
    bif Nat.beq r 0 || Nat.blt (pdeg r) (pdeg m) then (q, r)
    else pdivAux f (q ^^^ (1 <<< (pdeg r - pdeg m))) (r ^^^ (m <<< (pdeg r - pdeg m))) m

/-- `(a / m, a % m)` -/
def pdiv (a m : ℕ) : ℕ × ℕ := pdivAux (pdeg a + 1) 0 a m

/-- extended Euclid: from `(r₀, s₀, t₀), (r₁, s₁, t₁)` with `sⱼ a + tⱼ b = rⱼ`; returns `(g, s, t)` -/
def xgcdAux : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ × ℕ
  | 0, r0, s0, t0, _, _, _ => (r0, s0, t0)
  | f + 1, r0, s0, t0, r1, s1, t1 =>
    bif Nat.beq r1 0 then (r0, s0, t0)
    else
      let qr := pdiv r0 r1
      xgcdAux f r1 s1 t1 qr.2 (s0 ^^^ clmul qr.1 s1) (t0 ^^^ clmul qr.1 t1)

/-- extended gcd in `F₂[X]` -/
def xgcd (a b : ℕ) : ℕ × ℕ × ℕ := xgcdAux (pdeg b + 2) a 1 0 b 0 1

/-- the mask with bits at even positions `0, 2, …, 2k` -/
def evMask (k : ℕ) : ℕ := (4 ^ (k + 1) - 1) / 3

/-- formal derivative in `F₂[X]` -/
def pder (a : ℕ) : ℕ := (a >>> 1) &&& evMask (pdeg a)

/-- `ψ̄_{n}` for `n = 0, …, N`, as a list (built by the recursion, index `n`) -/
def psiStep (L : List ℕ) (n : ℕ) : ℕ :=
  let g := fun k => L.getD k 0
  let m := n / 2
  bif Nat.beq (n % 2) 1 then
    clmul (g (m + 2)) (clmul (g m) (clmul (g m) (g m))) ^^^
      clmul (g (m - 1)) (clmul (g (m + 1)) (clmul (g (m + 1)) (g (m + 1))))
  else
    clmul (g m) (clmul (g (m + 2)) (clmul (g (m - 1)) (g (m - 1))) ^^^
      clmul (g (m - 2)) (clmul (g (m + 1)) (g (m + 1))))

/-- the table `[ψ̄₀, …, ψ̄_{4+j}]` -/
def psiTab : ℕ → List ℕ
  | 0 => [0, 1, 1, 0b10011, 1]
  | j + 1 => let L := psiTab j; L ++ [psiStep L (L.length)]

/-- `ψ̄ₙ` -/
def psibar (n : ℕ) : ℕ := (psiTab (n - 4)).getD n 0

/-- the Bézout check: degree `(n²−1)/2` and `s ψ̄ + t ψ̄' = 1` for the extended-Euclid cofactors -/
def sepCheck (f : ℕ) (n : ℕ) : Bool :=
  let x := xgcd f (pder f)
  Nat.beq (pdeg f) ((n * n - 1) / 2) && Nat.beq (clmul x.2.1 f ^^^ clmul x.2.2 (pder f)) 1

/-- check all odd `n` in `3, 5, …, 2k+1` from one table -/
def sepAll (k : ℕ) : Bool :=
  let T := psiTab (2 * k + 1 - 4)
  (List.range k).all fun j => sepCheck (T.getD (2 * j + 3) 0) (2 * j + 3)

/-- `ψ̄₃ = X⁴ + X + 1`, `ψ̄₅` has degree 12 -/
example : psibar 3 = 0b10011 ∧ pdeg (psibar 5) = 12 := by decide +kernel

/-- **Separability of `ψ̄ₙ` for every odd `3 ≤ n ≤ 41`** (degree `(n²−1)/2`, Bézout certificate). -/
theorem sep_small : sepAll 20 = true := by decide +kernel

/-- **Separability of `ψ̄₇₃`** (`73` is the second family prime after `17`). -/
theorem sep_73 : sepCheck (psibar 73) 73 = true := by decide +kernel

/-- **Separability of `ψ̄₈₉`**. -/
theorem sep_89 : sepCheck (psibar 89) 89 = true := by decide +kernel

/-- the Bézout form, unpacked for one `n` -/
theorem sep_bezout_17 : ∃ s t : ℕ, clmul s (psibar 17) ^^^ clmul t (pder (psibar 17)) = 1 :=
  ⟨(xgcd (psibar 17) (pder (psibar 17))).2.1, (xgcd (psibar 17) (pder (psibar 17))).2.2, by decide +kernel⟩

end TDLean.Millennium.HeckeC3UnramSep

/-! ## Axiom guards -/
open TDLean.Millennium.HeckeC3UnramSep

/-- info: 'TDLean.Millennium.HeckeC3UnramSep.sep_small' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms sep_small

/-- info: 'TDLean.Millennium.HeckeC3UnramSep.sep_73' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms sep_73

/-- info: 'TDLean.Millennium.HeckeC3UnramSep.sep_89' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms sep_89

/-- info: 'TDLean.Millennium.HeckeC3UnramSep.sep_bezout_17' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms sep_bezout_17
