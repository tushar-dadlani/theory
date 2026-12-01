/-
  TDLean.Constructive.CxBSDpDefs -- **BSD for the family `E_p : y² = x³ − p²x` (`p` an odd prime, the
  `χ_p`-twist of `32a2`, conductor `32p²`): the lattice data of its theta function, uniform in `p`**
  (shared definitions of the files `CxBSDp*`), choice-free.

  The Hecke character of `E_p` is `ψ(α) = χ_p(N α) α` on primary `α = a + bi`, with `χ_p = (·/p)`.
  Everything is a function of the parameter `p`; nothing is a table.
  * **`Cx.chiP p r`**: the Legendre symbol `(r/p)` by Euler's criterion, `r^{(p−1)/2} mod p`
    (`0` on multiples of `p`, `1` if the power is `1`, else `−1`);
  * `Cx.CP p v w = χ_p(v² + w²)`, the weight table **`Cx.TP p r s = P41(r, s) · χ_p(r² + s²)`** on `(ℤ/4p)²`,
    and the dual table **`Cx.TqP p k l = gq41(k, l) · χ_p(k² + l²)`** (`P41`, `gq41` the mod-4 tables of
    `CxBSD41Defs`, which do not depend on `p`);
  * **`Cx.cPL p n = Σ_{a² + b² = n} TP p (a, b)·a`**, the lattice coefficient;
  * **`Cx.LatP p U t = Σ_{r,s < 4p} U(r,s) Ocl(r) Ecl(s)`**, with the residue-class sums `Cx.Ocl41`, `Cx.Ecl41`
    of `CxBSD41Defs` (already generic in the modulus `N = P + 1`) at `P = 4p − 1`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxBSD41Defs

namespace TDLean.Constructive

open Q

namespace Cx

/-! ## The Legendre symbol mod `p` -/

/-- **The Legendre symbol `(r/p)`** by Euler's criterion. -/
def chiP (p r : Nat) : Int :=
  if r % p = 0 then 0 else if (r % p) ^ ((p - 1) / 2) % p = 1 then 1 else -1

/-- `χ_p(v² + w²)`. -/
def CP (p v w : Nat) : Int := chiP p ((v * v + w * w) % p)

/-- **The weight table** on `(ℤ/4p)²`. -/
def TP (p r s : Nat) : Int := P41 (r % 4) (s % 4) * CP p (r % p) (s % p)

/-- **The dual table** `TqP p k l ∈ {−1, 0, 1}`. -/
def TqP (p k l : Nat) : Int := gq41 (k % 4) (l % 4) * chiP p ((k * k + l * l) % p)

/-- **The lattice coefficient** `cPL p n = Σ_{a² + b² = n} TP p (a mod 4p, b mod 4p)·a` (`|a|, |b| ≤ n`). -/
def cPL (p n : Nat) : Int :=
  chIsum (fun i => chIsum (fun j =>
    if ((i : Int) - n) * ((i : Int) - n) + ((j : Int) - n) * ((j : Int) - n) = (n : Int)
    then TP p (((i : Int) - n) % (4 * p : Nat)).toNat (((j : Int) - n) % (4 * p : Nat)).toNat
      * ((i : Int) - n)
    else 0) (2 * n + 1))
    (2 * n + 1)

/-- **The lattice sum** `Σ_{r,s<4p} U(r,s) Ocl(r) Ecl(s)`
`= Σ_{(a,b)∈ℤ²} U(a,b) a e^{−π(a²+b²)eᵗ}`. -/
def LatP (p : Nat) (U : Nat → Nat → Int) (t : R) : Cx :=
  esum (fun r => esum (fun s => ofZ (U r s) * (Ocl41 (4 * p - 1) r t * Ecl41 (4 * p - 1) s t))
    (4 * p)) (4 * p)

/-! ## Sanity checks: at `p = 41` these are the tables of `CxBSD41Defs` -/

theorem chiP_41 : ∀ r, r < 41 → chiP 41 r = chi41v r := by decide +kernel

theorem cPL_small :
    cPL 41 1 = 1 ∧ cPL 41 5 = -2 ∧ cPL 41 13 = -6 ∧ cPL 3 5 = 2 ∧ cPL 3 13 = 6 ∧ cPL 3 3 = 0 := by
  decide +kernel

end Cx

end TDLean.Constructive
