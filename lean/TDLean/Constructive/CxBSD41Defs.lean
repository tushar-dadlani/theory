/-
  TDLean.Constructive.CxBSD41Defs -- **BSD rank 2, `y² = x³ − 1681x` (conductor `53792 = 2⁵·41²`, the `χ₄₁`-twist
  of `32a2`): the lattice data of its theta function** (shared definitions of the files `CxBSD41*`), choice-free.

  The Hecke character of `E₄₁` is `ψ(α) = χ₄₁(N α) α` on primary `α = a + bi` (`b` even, `a + b ≡ 1 mod 4`), with
  `χ₄₁ = (·/41)` the Legendre symbol mod 41 (`Cx.chi41v`, read off a bitmask of the quadratic residues).
  * `Cx.P41` (primary, mod 4), `Cx.C41 v w = χ₄₁(v² + w²)` (mod 41), and the weight table
    **`Cx.T41 r s = P41(r, s) · χ₄₁(r² + s²)`** on `(ℤ/164)²`, so that
    `Σ_{α primary, Nα = n} χ₄₁(n) Re α = Σ_{a² + b² = n} T41(a, b)·a` (**`Cx.c41L`**, the lattice coefficient);
  * the dual table **`Cx.Tq41 k l = gq41(k, l) · χ₄₁(k² + l²)`** (`gq41 = ±1` for `k ≡ ±1 mod 4`, `l` odd):
    `Σ_{r,s} T41(r,s) sin(2πkr/164) cos(2πls/164) = 82·Tq41(k,l)`;
  * class sums in the Mellin variable (`qt t m = e^{−π(m+1)²eᵗ}`): `Cx.Psw41`, `Cx.Pso41`, and for a class
    `c mod N = P + 1` **`Cx.Ecl41 P c t = Σ_{n ≡ c} e^{−πn²eᵗ}`**, **`Cx.Ocl41 P c t = Σ_{n ≡ c} n e^{−πn²eᵗ}`**;
  * **`Cx.Lat41 U t = Σ_{r,s < 164} U(r,s) Ocl(r) Ecl(s) = Σ_{(a,b) ∈ ℤ²} U(a,b) a e^{−π(a²+b²)eᵗ}`**.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxOddM4
import TDLean.Constructive.CxThChi4
import TDLean.Constructive.CxCE

namespace TDLean.Constructive

open Q

namespace Cx

/-! ## The Legendre symbol mod 41 and the weight tables -/

/-- **The Legendre symbol `(r/41)`**: bit `r mod 41` of `1870503675702` marks the quadratic residues. -/
def chi41v (r : Nat) : Int :=
  if r % 41 = 0 then 0 else if (1870503675702 / 2 ^ (r % 41)) % 2 = 1 then 1 else -1

/-- `u + vi` is primary (`u` odd, `v` even, `u + v ≡ 1 mod 4`). -/
def P41 (u v : Nat) : Int := if u % 2 = 1 ∧ v % 2 = 0 ∧ (u + v) % 4 = 1 then 1 else 0

/-- `χ₄₁(v² + w²)`. -/
def C41 (v w : Nat) : Int := chi41v ((v * v + w * w) % 41)

/-- **The weight table** on `(ℤ/164)²`. -/
def T41 (r s : Nat) : Int := P41 (r % 4) (s % 4) * C41 (r % 41) (s % 41)

/-- The mod-4 part of the dual table. -/
def gq41 (a b : Nat) : Int := if b % 2 = 1 then (if a = 1 then 1 else if a = 3 then -1 else 0) else 0

/-- **The dual table** `Tq41(k,l) ∈ {−1, 0, 1}`. -/
def Tq41 (k l : Nat) : Int := gq41 (k % 4) (l % 4) * chi41v ((k * k + l * l) % 41)

/-- **The lattice coefficient** `c41L(n) = Σ_{a² + b² = n} T41(a mod 164, b mod 164)·a` (`|a|, |b| ≤ n`). -/
def c41L (n : Nat) : Int :=
  chIsum (fun i => chIsum (fun j =>
    if ((i : Int) - n) * ((i : Int) - n) + ((j : Int) - n) * ((j : Int) - n) = (n : Int)
    then T41 (((i : Int) - n) % 164).toNat (((j : Int) - n) % 164).toNat * ((i : Int) - n) else 0) (2 * n + 1))
    (2 * n + 1)

/-! ## Class sums in the Mellin variable -/

/-- The indicator of the class `c mod N`, `N = P + 1`. -/
def wcl41 (P c : Nat) (m : Nat) : Int := if m % (P + 1) = c then 1 else 0

theorem wcl41_bd (P c : Nat) (i : Nat) : -1 ≤ wcl41 P c i ∧ wcl41 P c i ≤ 1 := by
  unfold wcl41
  by_cases h : i % (P + 1) = c
  · rw [if_pos h]; exact ⟨by decide, by decide⟩
  · rw [if_neg h]; exact ⟨by decide, by decide⟩

/-- `Σ_{m≥1} w(m) e^{−πm²eᵗ}`. -/
def Psw41 (w : Nat → Int) (hw : ∀ i, -1 ≤ w i ∧ w i ≤ 1) (t : R) : Cx :=
  dLim (fun m => ofZ (w (m + 1)) * qt t m)
    (dbound_ofZ_mul (z := fun i => w (i + 1)) (fun i => hw (i + 1)) (qt_dbound (R.abs_le_bound1 t)))

/-- `Σ_{m≥1} w(m) m e^{−πm²eᵗ}`. -/
def Pso41 (w : Nat → Int) (hw : ∀ i, -1 ≤ w i ∧ w i ≤ 1) (t : R) : Cx :=
  dLim (fun m => ofZ (w (m + 1)) * qto t m)
    (dbound_ofZ_mul (z := fun i => w (i + 1)) (fun i => hw (i + 1)) (qto_dbound (R.abs_le_bound1 t)))

/-- The class `−c mod N`. -/
abbrev cng41 (P c : Nat) : Nat := (P + 1 - c) % (P + 1)

/-- **`Σ_{n ∈ ℤ, n ≡ c mod N} e^{−πn²eᵗ}`**. -/
def Ecl41 (P c : Nat) (t : R) : Cx :=
  (if c = 0 then ofR (R.ofQ 1) else ofR (R.ofQ 0)) +
    (Psw41 (wcl41 P c) (wcl41_bd P c) t + Psw41 (wcl41 P (cng41 P c)) (wcl41_bd P _) t)

/-- **`Σ_{n ∈ ℤ, n ≡ c mod N} n e^{−πn²eᵗ}`**. -/
def Ocl41 (P c : Nat) (t : R) : Cx :=
  Pso41 (wcl41 P c) (wcl41_bd P c) t + -Pso41 (wcl41 P (cng41 P c)) (wcl41_bd P _) t

/-- **The lattice sum** `Σ_{r,s<164} U(r,s) Ocl(r) Ecl(s) = Σ_{(a,b)∈ℤ²} U(a,b) a e^{−π(a²+b²)eᵗ}`. -/
def Lat41 (U : Nat → Nat → Int) (t : R) : Cx :=
  esum (fun r => esum (fun s => ofZ (U r s) * (Ocl41 163 r t * Ecl41 163 s t)) 164) 164

/-! ## Sanity checks (`c41L n = χ₄₁(n) aₙ(32a2)`) -/

theorem c41L_small : c41L 1 = 1 ∧ c41L 2 = 0 ∧ c41L 5 = -2 ∧ c41L 13 = -6 ∧ c41L 29 = 10 ∧ c41L 41 = 0 := by
  decide +kernel

end Cx

end TDLean.Constructive
