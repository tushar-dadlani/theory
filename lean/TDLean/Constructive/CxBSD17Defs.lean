/-
  TDLean.Constructive.CxBSD17Defs -- **BSD rank 2, `y² = x³ − 17x` (conductor `9248 = 2⁵·17²`, CM by `ℤ[i]`):
  the lattice data of its theta function** (shared definitions of the files `CxBSD17*`), choice-free.

  The Hecke character of `E : y² = x³ − 17x` is `ψ(α) = χ̄(α) α` on primary `α` (`α = a + bi`, `b` even,
  `a + b ≡ 1 mod 4`), with `χ(α) = (17/α)₄ = Q(a + 4b) Q̄(a − 4b)` (`17 = (1+4i)(1−4i)`, `i ≡ 4 mod (1+4i)`), where
  `Q(t) = i^k` for `t⁴ ≡ 4^k (mod 17)` is the quartic character of `𝔽₁₇` (`Cx.q4e17`, `Cx.chb17`).
  * `Cx.P17` (primary, mod 4), `Cx.Rr17`, `Cx.Ri17` (`Re χ̄`, `Im χ̄`, mod 17) and the weight table
    **`Cx.T17 r s = P(r,s) Re χ̄(r + is) − P(s,r) Im χ̄(s + ir)`** on `(ℤ/68)²`, so that
    `Σ_{α primary, Nα = n} Re(χ̄(α)α) = Σ_{a² + b² = n} T17(a, b)·a` (**`Cx.c17`**, the lattice coefficient);
  * the dual table **`Cx.Tq17`** (`Σ_{r,s} T17(r,s) sin(2πkr/68) cos(2πls/68) = 34·Tq17(k,l)`), stored in base 3;
  * class sums in the Mellin variable (`qt t m = e^{−π(m+1)²eᵗ}`): `Cx.Psw17 w t = Σ_{m≥1} w(m) e^{−πm²eᵗ}`,
    `Cx.Pso17 w t = Σ_{m≥1} w(m) m e^{−πm²eᵗ}`, and for a class `c mod N = P + 1`
    **`Cx.Ecl17 P c t = Σ_{n ≡ c} e^{−πn²eᵗ}`**, **`Cx.Ocl17 P c t = Σ_{n ≡ c} n e^{−πn²eᵗ}`** (two-sided);
  * **`Cx.Lat17 U t = Σ_{r,s < 68} U(r,s) Ocl(r) Ecl(s) = Σ_{(a,b) ∈ ℤ²} U(a,b) a e^{−π(a²+b²)eᵗ}`**.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxOddM4
import TDLean.Constructive.CxThChi4
import TDLean.Constructive.CxCE

namespace TDLean.Constructive

open Q

namespace Cx

/-! ## The quartic character mod 17 and the weight tables -/

/-- The exponent `k` with `a⁴ ≡ 4^k (mod 17)`, `a = t mod 17` (meaningful for `a ≢ 0`). -/
def q4e17 (t : Nat) : Nat :=
  if (t % 17) ^ 4 % 17 = 1 then 0 else if (t % 17) ^ 4 % 17 = 4 then 1
  else if (t % 17) ^ 4 % 17 = 16 then 2 else 3

/-- The exponent `e` of `χ̄(v + iw) = i^e`, `χ(v + iw) = Q(v + 4w) Q̄(v − 4w)`. -/
def chb17 (v w : Nat) : Nat := (q4e17 (v + 13 * w) + 4 - q4e17 (v + 4 * w)) % 4

/-- `Re χ̄(v + iw)` (`0` when `17 | N(v + iw)`). -/
def Rr17 (v w : Nat) : Int :=
  if (v + 4 * w) % 17 = 0 ∨ (v + 13 * w) % 17 = 0 then 0
  else if chb17 v w = 0 then 1 else if chb17 v w = 2 then -1 else 0

/-- `Im χ̄(v + iw)`. -/
def Ri17 (v w : Nat) : Int :=
  if (v + 4 * w) % 17 = 0 ∨ (v + 13 * w) % 17 = 0 then 0
  else if chb17 v w = 1 then 1 else if chb17 v w = 3 then -1 else 0

/-- `u + vi` is primary (`u` odd, `v` even, `u + v ≡ 1 mod 4`). -/
def P17 (u v : Nat) : Int := if u % 2 = 1 ∧ v % 2 = 0 ∧ (u + v) % 4 = 1 then 1 else 0

/-- **The weight table** on `(ℤ/68)²`: `Re(w(α)α) = T17(a,b) a + (b-term)`, folded so that only `a` appears. -/
def T17 (r s : Nat) : Int :=
  P17 (r % 4) (s % 4) * Rr17 (r % 17) (s % 17) - P17 (s % 4) (r % 4) * Ri17 (s % 17) (r % 17)

/-- The rows of the dual table, digits `Tq17(k,l) + 1` in base 3. -/
def Tq17row : List Nat := [139064194721846755628642888115880,
  220213415016136887036854172950410,
  139064194721846755628642888115880,
  36193605878329731089997928003270,
  139064194721846755628642888115880,
  47356227533355242251636840838410,
  139064194721846755628642888115880,
  220214845092570976107100551732550,
  139064194721846755628642888115880,
  55651132153063104925010634743050,
  139064194721846755628642888115880,
  55523973568018075582258668069190,
  139064194721846755628642888115880,
  129764988113536948088436647721610,
  139064194721846755628642888115880,
  55636628997456375110108289621190,
  139064194721846755628642888115880,
  243362338609537859274567158751880,
  139064194721846755628642888115880,
  243348166765239436114981461959110,
  139064194721846755628642888115880,
  127758511575681369990640087946890,
  139064194721846755628642888115880,
  222629881201020358311185335929670,
  139064194721846755628642888115880,
  220213259732281754075032186172170,
  139064194721846755628642888115880,
  243078158634896144943990518377030,
  139064194721846755628642888115880,
  47614101695960198635875055403530,
  139064194721846755628642888115880,
  221333064532909518084637667034310,
  139064194721846755628642888115880,
  240790435534146312257852580892810,
  139064194721846755628642888115880,
  37337953909547198999433195338950,
  139064194721846755628642888115880,
  56795324910783993172648109197450,
  139064194721846755628642888115880,
  230514287747733312621410720828230,
  139064194721846755628642888115880,
  35050230808797366313295257854730,
  139064194721846755628642888115880,
  57915129711411757182253590059590,
  139064194721846755628642888115880,
  55498508242673152946100440302090,
  139064194721846755628642888115880,
  150369877868012141266645688284870,
  139064194721846755628642888115880,
  34780222678454075142304314272650,
  139064194721846755628642888115880,
  34766050834155651982718617479880,
  139064194721846755628642888115880,
  222491760446237136147177486610570,
  139064194721846755628642888115880,
  148363401330156563168849128510150,
  139064194721846755628642888115880,
  222604415875675435675027108162570,
  139064194721846755628642888115880,
  222477257290630406332275141488710,
  139064194721846755628642888115880,
  57913544351122535150185224499210,
  139064194721846755628642888115880,
  230772161910338269005648935393350,
  139064194721846755628642888115880,
  241934783565363780167287848228490,
  139064194721846755628642888115880,
  57914974427556624220431603281350]

/-- **The dual table** `Tq17(k,l) ∈ {−1, 0, 1}`. -/
def Tq17 (k l : Nat) : Int := (((Tq17row.getD k 0 / 3 ^ l) % 3 : Nat) : Int) - 1

/-- **The lattice coefficient** `c17(n) = Σ_{a² + b² = n} T17(a mod 68, b mod 68)·a` (`|a|, |b| ≤ n`). -/
def c17 (n : Nat) : Int :=
  chIsum (fun i => chIsum (fun j =>
    if ((i : Int) - n) * ((i : Int) - n) + ((j : Int) - n) * ((j : Int) - n) = (n : Int)
    then T17 (((i : Int) - n) % 68).toNat (((j : Int) - n) % 68).toNat * ((i : Int) - n) else 0) (2 * n + 1)) (2 * n + 1)

/-! ## Class sums in the Mellin variable -/

/-- The indicator of the class `c mod N`, `N = P + 1`. -/
def wcl17 (P c : Nat) (m : Nat) : Int := if m % (P + 1) = c then 1 else 0

theorem wcl17_bd (P c : Nat) (i : Nat) : -1 ≤ wcl17 P c i ∧ wcl17 P c i ≤ 1 := by
  unfold wcl17
  by_cases h : i % (P + 1) = c
  · rw [if_pos h]; exact ⟨by decide, by decide⟩
  · rw [if_neg h]; exact ⟨by decide, by decide⟩

/-- `Σ_{m≥1} w(m) e^{−πm²eᵗ}`. -/
def Psw17 (w : Nat → Int) (hw : ∀ i, -1 ≤ w i ∧ w i ≤ 1) (t : R) : Cx :=
  dLim (fun m => ofZ (w (m + 1)) * qt t m)
    (dbound_ofZ_mul (z := fun i => w (i + 1)) (fun i => hw (i + 1)) (qt_dbound (R.abs_le_bound1 t)))

/-- `Σ_{m≥1} w(m) m e^{−πm²eᵗ}`. -/
def Pso17 (w : Nat → Int) (hw : ∀ i, -1 ≤ w i ∧ w i ≤ 1) (t : R) : Cx :=
  dLim (fun m => ofZ (w (m + 1)) * qto t m)
    (dbound_ofZ_mul (z := fun i => w (i + 1)) (fun i => hw (i + 1)) (qto_dbound (R.abs_le_bound1 t)))

/-- The class `−c mod N`. -/
abbrev cng17 (P c : Nat) : Nat := (P + 1 - c) % (P + 1)

/-- **`Σ_{n ∈ ℤ, n ≡ c mod N} e^{−πn²eᵗ}`**. -/
def Ecl17 (P c : Nat) (t : R) : Cx :=
  (if c = 0 then ofR (R.ofQ 1) else ofR (R.ofQ 0)) +
    (Psw17 (wcl17 P c) (wcl17_bd P c) t + Psw17 (wcl17 P (cng17 P c)) (wcl17_bd P _) t)

/-- **`Σ_{n ∈ ℤ, n ≡ c mod N} n e^{−πn²eᵗ}`**. -/
def Ocl17 (P c : Nat) (t : R) : Cx :=
  Pso17 (wcl17 P c) (wcl17_bd P c) t + -Pso17 (wcl17 P (cng17 P c)) (wcl17_bd P _) t

/-- **The lattice sum** `Σ_{r,s<68} U(r,s) Ocl(r) Ecl(s) = Σ_{(a,b)∈ℤ²} U(a,b) a e^{−π(a²+b²)eᵗ}`. -/
def Lat17 (U : Nat → Nat → Int) (t : R) : Cx :=
  esum (fun r => esum (fun s => ofZ (U r s) * (Ocl17 67 r t * Ecl17 67 s t)) 68) 68

/-! ## Sanity checks -/

theorem c17_small : c17 1 = 1 ∧ c17 2 = 0 ∧ c17 5 = -4 ∧ c17 9 = -3 ∧ c17 13 = -6 ∧ c17 25 = 11 := by
  decide +kernel

end Cx

end TDLean.Constructive
