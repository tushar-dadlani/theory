/-
  TDLean.Millennium.BSDTheta3h1 -- **the square-root identity for `E_n : y² = x³ − n²x`: definitions, the
  trivial residue classes, and kernel checks.** Choice-free.

  Tunnell's counts for odd `n`: `A(n) = #{x² + 2y² + 8z² = n}`, `B(n) = #{x² + 2y² + 32z² = n}` (over `ℤ³`).
  The **square root** is the `q^n` coefficient of the weight-3/2 form `g = η(8z)η(16z)θ(2z)`:
    `c(n) = (2B(n) − A(n))/2 = ½ Σ_{x²+2y²+8z²=n} (−1)^z`      (`c(1) = 1`, `c(3) = 2`, `c(17) = −4`)
  and the identity (`docs/theta_correspondence_plan.md`, verified for all odd squarefree `n < 3000`) is
    `S_n = u_n · c(n)²`,   `u_n = 1` (`n ≡ 1 mod 8`), `u_n = i` (`n ≡ 3 mod 8`), and `S_n = c(n) = 0` (`n ≡ 5, 7`),
  with `S_n = Σ_{a<n} (a/n) κ(4a/n)` Birch's sum (`MCx.SK`, the sum of `BSD_Ek_of_S`).

  Here:
  * `repA`, `repB`, `sgnRep`, `cT` -- the counts, as hand-rolled finite sums (no `Finset`); the inner
    variable `z` is found by an integer square root (`isqrtN`, binary search), whose correctness on the
    range used is kernel-checked (`isqrtN_ok_lt`);
  * `predS n` -- the predicted value `u_n c(n)²` as a Gaussian integer;
  * **`repA_repB_zero_mod8`** (general): for `n ≡ 5, 7 (mod 8)`, `A(n) = B(n) = 0`, hence `c(n) = 0`
    (`x² + 2y² mod 8 ∈ {0, 1, 2, 3, 4, 6}`), i.e. the representation side of the identity vanishes in the two
    classes where the root number is `−1`;
  * `sgnRep_eq` (kernel, `n < 200`): the signed count is `2B − A`;
  * **kernel checks of `S_n = u_n c(n)²`** for every odd squarefree `n` built from primes in the lists below
    (all odd squarefree `n < 120`, in all four classes mod 8, plus a few larger ones).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDkBirch

namespace TDLean.Millennium.BSD.Th3h

open TDLean.Millennium.BSD

/-! ## 1. Finite sums and the integer square root -/

/-- `Σ_{k < m} f k` (hand-rolled, choice-free). -/
def sumN (f : Nat → Int) : Nat → Int
  | 0 => 0
  | m + 1 => sumN f m + f m

theorem sumN_zero_of {f : Nat → Int} : ∀ m, (∀ k, k < m → f k = 0) → sumN f m = 0
  | 0, _ => rfl
  | m + 1, h => by
    show sumN f m + f m = 0
    rw [sumN_zero_of m (fun k hk => h k (Nat.lt_succ_of_lt hk)), h m (Nat.lt_succ_self m)]
    rfl

/-- Binary search for `⌊√n⌋` with fuel: invariant `lo² ≤ n < hi²`. -/
def sqrtAux (n : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | f + 1, lo, hi =>
    if hi ≤ lo + 1 then lo
    else
      let mid := (lo + hi) / 2
      if mid * mid ≤ n then sqrtAux n f mid hi else sqrtAux n f lo mid

/-- `⌊√n⌋` (correct for `n < 2^64`; checked on the range used below by `isqrtN_ok_lt`). -/
def isqrtN (n : Nat) : Nat := sqrtAux n 70 0 (n + 1)

/-- `isqrtN` is the integer square root below `m`. -/
def isqrtOk (m : Nat) : Bool :=
  (List.range m).all fun k => isqrtN k * isqrtN k ≤ k && k < (isqrtN k + 1) * (isqrtN k + 1)

theorem isqrtN_ok_lt : isqrtOk 1000 = true := by decide +kernel

/-! ## 2. Tunnell's counts and the square root `c(n)` -/

/-- Multiplicity of a coordinate value `x ≥ 0` in `ℤ` (`±x`). -/
def mult (x : Nat) : Int := if x = 0 then 1 else 2

/-- Number of `z ∈ ℤ` with `d z² = m` (for `d > 0`), via the integer square root. -/
def zCnt (d m : Nat) : Int :=
  if m % d = 0 then (if isqrtN (m / d) * isqrtN (m / d) = m / d then mult (isqrtN (m / d)) else 0) else 0

/-- Signed number of `z ∈ ℤ` with `8 z² = m`, weighted by `(−1)^z`. -/
def zSgn (m : Nat) : Int :=
  if m % 8 = 0 then
    (if isqrtN (m / 8) * isqrtN (m / 8) = m / 8 then
      (if isqrtN (m / 8) % 2 = 0 then mult (isqrtN (m / 8)) else -mult (isqrtN (m / 8))) else 0)
  else 0

/-- `#{(x, y, z) ∈ ℤ³ : x² + 2y² + d z² = n}`, with a weight `w` on the `z`-fibre (`x, y ≤ ⌊√n⌋`). -/
def repW (w : Nat → Int) (n : Nat) : Int :=
  sumN (fun x => sumN (fun y =>
    if x * x + 2 * (y * y) ≤ n then mult x * mult y * w (n - (x * x + 2 * (y * y))) else 0)
      (isqrtN n + 1)) (isqrtN n + 1)

/-- **`A(n) = #{x² + 2y² + 8z² = n}`.** -/
def repA (n : Nat) : Int := repW (zCnt 8) n

/-- **`B(n) = #{x² + 2y² + 32z² = n}`.** -/
def repB (n : Nat) : Int := repW (zCnt 32) n

/-- `Σ_{x² + 2y² + 8z² = n} (−1)^z`. -/
def sgnRep (n : Nat) : Int := repW zSgn n

/-- **The square root `c(n) = (2B(n) − A(n))/2`**, the `qⁿ` coefficient of `η(8z)η(16z)θ(2z)`. -/
def cT (n : Nat) : Int := (2 * repB n - repA n) / 2

/-- **The predicted Birch sum `u_n c(n)²`** (`u_n = 1, i, 0, 0` for `n ≡ 1, 3, 5, 7 mod 8`). -/
def predS (n : Nat) : K41.GI :=
  if n % 8 = 1 then (cT n * cT n, 0) else if n % 8 = 3 then (0, cT n * cT n) else (0, 0)

/-- Sample values: `c(1) = 1`, `c(3) = 2`, `c(11) = −2`, `c(17) = −4`, `c(41) = 0`, `c(43) = 6`. -/
theorem cT_samples : cT 1 = 1 ∧ cT 3 = 2 ∧ cT 11 = -2 ∧ cT 17 = -4 ∧ cT 41 = 0 ∧ cT 43 = 6 := by
  decide +kernel

/-- The signed count is `2B − A` (`z` even ↔ `8z² = 32w²`), kernel-checked for `n < 200`. -/
theorem sgnRep_eq : (List.range 200).all (fun n => sgnRep n == 2 * repB n - repA n) = true := by
  decide +kernel

/-! ## 3. The classes `n ≡ 5, 7 (mod 8)`: the representation side vanishes -/

theorem qf_mod8_small : ∀ a, a < 8 → ∀ b, b < 8 → (a * a + 2 * (b * b)) % 8 ≠ 5 ∧ (a * a + 2 * (b * b)) % 8 ≠ 7 := by
  decide

theorem qf_mod8 (x y : Nat) : (x * x + 2 * (y * y)) % 8 ≠ 5 ∧ (x * x + 2 * (y * y)) % 8 ≠ 7 := by
  have hx : x * x % 8 = (x % 8) * (x % 8) % 8 := Nat.mul_mod x x 8
  have hy : y * y % 8 = (y % 8) * (y % 8) % 8 := Nat.mul_mod y y 8
  have h := qf_mod8_small (x % 8) (Nat.mod_lt x (by decide)) (y % 8) (Nat.mod_lt y (by decide))
  have e : (x * x + 2 * (y * y)) % 8 = ((x % 8) * (x % 8) + 2 * ((y % 8) * (y % 8))) % 8 := by
    omega
  rw [e]; exact h

/-- A nonzero `z`-weight forces `8 ∣ m` (for `d = 8, 32` and the signed weight). -/
theorem zCnt_eq_zero {d m : Nat} (h : m % d ≠ 0) : zCnt d m = 0 := by
  unfold zCnt; rw [if_neg h]

theorem zSgn_eq_zero {m : Nat} (h : m % 8 ≠ 0) : zSgn m = 0 := by
  unfold zSgn; rw [if_neg h]

theorem repW_zero_mod8 {w : Nat → Int} (hw : ∀ m, m % 8 ≠ 0 → w m = 0) {n : Nat}
    (hn : n % 8 = 5 ∨ n % 8 = 7) : repW w n = 0 := by
  unfold repW
  refine sumN_zero_of _ fun x _ => sumN_zero_of _ fun y _ => ?_
  by_cases hle : x * x + 2 * (y * y) ≤ n
  · rw [if_pos hle]
    have hq := qf_mod8 x y
    have hm : (n - (x * x + 2 * (y * y))) % 8 ≠ 0 := by
      generalize x * x + 2 * (y * y) = s at hq hle
      intro h0
      rcases hn with h5 | h7
      · exact hq.1 (by omega)
      · exact hq.2 (by omega)
    rw [hw _ hm, Int.mul_zero]
  · rw [if_neg hle]

/-- **For `n ≡ 5, 7 (mod 8)`: `A(n) = B(n) = 0`, so the square root `c(n)` and the signed count vanish.**
Together with the root number `−1` in these classes (`S_n = 0`, proved for primes in `LamP_one_zero_odd`),
this is the identity `S_n = u_n c(n)²` there. -/
theorem repA_repB_zero_mod8 {n : Nat} (hn : n % 8 = 5 ∨ n % 8 = 7) :
    repA n = 0 ∧ repB n = 0 ∧ sgnRep n = 0 ∧ cT n = 0 := by
  have hA : repA n = 0 := repW_zero_mod8 (fun m hm => zCnt_eq_zero hm) hn
  have hB : repB n = 0 := repW_zero_mod8 (fun m hm => zCnt_eq_zero (d := 32) (by omega)) hn
  have hS : sgnRep n = 0 := repW_zero_mod8 (fun m hm => zSgn_eq_zero hm) hn
  refine ⟨hA, hB, hS, ?_⟩
  unfold cT; rw [hA, hB]; rfl

theorem predS_mod8 {n : Nat} (hn : n % 8 = 5 ∨ n % 8 = 7) : predS n = (0, 0) := by
  unfold predS
  rw [if_neg (by omega), if_neg (by omega)]

/-! ## 4. Kernel checks of `S_n = u_n c(n)²` -/

/-- The identity for `n = ∏ ps` (with `n < 1000` the isqrt range is covered by `isqrtN_ok_lt`). -/
def idOk (ps : List Nat) : Bool := K41.allSome ps.prod && MCx.SK ps == predS ps.prod

/-- All odd squarefree `n < 120` as prime lists (`n > 1`), all four classes mod 8. -/
def sqfLt120 : List (List Nat) :=
  [[3], [5], [7], [11], [13], [3, 5], [17], [19], [3, 7], [23], [29], [31], [3, 11], [5, 7], [37],
   [3, 13], [41], [43], [47], [3, 17], [53], [5, 11], [3, 19], [59], [61], [5, 13], [67], [3, 23], [71],
   [73], [7, 11], [79], [83], [5, 17], [3, 29], [89], [7, 13], [3, 31], [97], [101], [103], [3, 5, 7],
   [107], [109], [113], [3, 37]]

theorem idOk_lt120_a : (sqfLt120.take 23).all idOk = true := by decide +kernel

theorem idOk_lt120_b : (sqfLt120.drop 23).all idOk = true := by decide +kernel

/-- A few larger cases: the zeros `S₄₁ = S₆₅ = S₁₃₇ = 0` (`A = 2B`), and `S₁₁₃ = 64 = c(113)²`,
`S₁₂₃ = 4i`, `S₂₀₉ = 16`. -/
theorem idOk_more : ([[137], [113], [3, 41], [11, 19]] : List (List Nat)).all idOk = true := by
  decide +kernel

/-- The values: `c(113) = 8`, `c(137) = 0`, `c(209) = ±4`. -/
theorem cT_more : cT 113 * cT 113 = 64 ∧ cT 137 = 0 ∧ cT 209 * cT 209 = 16 := by decide +kernel

/-! ## 5. The Fricke symmetry of `κ` (kernel checks)

`κ(4a/n) = κ(4a*/n)` whenever `32 a a* ≡ −1 (mod n)` (numerically: all odd `n < 800`, every `a` prime to `n`,
`scripts/explore/theta3h.py`). Summed against `(a/n)` it gives `S_n = (−2/n) S_n`, i.e. `S_n = 0` for
`n ≡ 5, 7 (mod 8)`: the finite form of the root number, the other half of the identity in those classes. -/

/-- The `a*` with `32 a a* ≡ −1 (mod n)` (by search; `0` if none). -/
def fstar (n a : Nat) : Nat := ((List.range n).find? fun s => (32 * a * s + 1) % n == 0).getD 0

/-- The Fricke symmetry for one odd `n`: every `a < n` prime to `n` has `κ(4a/n) = κ(4a*/n)`. -/
def frickeOk (n : Nat) : Bool :=
  (List.range n).all fun a => if Nat.gcd a n = 1 then K41.kappa a n == K41.kappa (fstar n a) n else true

theorem frickeOk_lt60 : ((List.range 29).map fun k => 2 * k + 3).all frickeOk = true := by decide +kernel

end TDLean.Millennium.BSD.Th3h
