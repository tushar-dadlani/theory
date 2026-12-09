import TDLean.Millennium.BSDRVZH1
import TDLean.Millennium.BSDRVZT1
import TDLean.Millennium.BSDCubeDer2nd19

/-!
# Route T, M1 closed: **Hecke's trick at `s = 1`** (`T1aTarget`) and the cube instances, unconditional and
choice-free

* **`hecke_hJ`**: the per-class identity `π J_{ab} = √3 Re E_{ab}` of `t1aAgg_of_linesT` for every class with
  `λ(a + bω) ≠ 0`, by cases on `b` (natural numbers, no choice): `0 < b` from `BSDRVZB3.jl_hJ_of` +
  `BSDRVZI6.ie_value`; `b = 0`, `0 < a` from `BSDRVZQ4.jl_hJ_of0` + `BSDRVZH1.h_value0`; `a = b = 0` is excluded
  by `λ(0) = 0`.
* **`t1aTarget_proved : T1aTarget`**: the generic target of `BSDRVZ1` (with `hE` from `BSDRVZI7.ie_hE`).
* **`hecke_trick_cube`**: `T1aAgg (scC p) c_θ (3p) (lamX E) 3` for every prime `p ≡ 1 (mod 9)` (given
  `lamX E 0 = 0`); **`hecke_trick_cube_aN`**: the `aₙ` form `π · 6 Λ_a(1) = √3 Σ Re λ · Re 𝓔`.
* **`hecke_trick_E19`**: `x³ + y³ = 19`, with the `Λ_19 = LamPE (scC 19) 1 aₙ (a_kX_bd _)` of
  `LamD219_der2_apart` (`h19_same_lam` checks that it is the same table and bound).

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.BSD.RVZ

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Millennium.BSD.SX TDLean.Millennium.BSD.SX.CS
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false

/-- **The per-class identity `hJ`** for every class with `λ ≠ 0` (`λ(0) = 0`), given an `IsEcal` table. -/
theorem hecke_hJ (sc : ScaleE) {Q : ℕ} (hQ : 0 < Q)
    (hℓ : R.Eqv sc.ℓ (R.lnat (Q - 1) + R.ofQ (invSucc 1) * (R.lnat 2 + -R.lnat 31)))
    (lam : ZW → ZW) (h0 : lam 0 = 0) (E : Nat → Nat → Cx)
    (hE : ∀ a b, a < Q → b < Q → lam ⟨(a : ℤ), (b : ℤ)⟩ ≠ 0 → IsEcal Q a b (E a b)) :
    ∀ a b, a < Q → b < Q → lam ⟨(a : ℤ), (b : ℤ)⟩ ≠ 0 →
      Eqv (piC * JlinePE sc (clsT Q a b) (clsT_bd hQ a b)
        (clsLeft sc (scDual sc Q (ell_le_2Q hℓ)) hQ a b (R.eqv_refl _))) (ofR s3 * ofR (E a b).re) := by
  intro a b ha hb hl
  rcases Nat.eq_zero_or_pos b with hb0 | hb0
  · subst hb0
    rcases Nat.eq_zero_or_pos a with ha0 | ha0
    · subst ha0
      exact absurd h0 hl
    · exact jl_hJ_of0 sc hQ hℓ ha ha0 (E a 0) (h_value0 ha0 ha (hE a 0 ha hb hl))
  · exact jl_hJ_of sc hQ hℓ ha hb0 hb (E a b) (ie_value hb0 hb (hE a b ha hb hl))

/-- **Hecke's trick at `s = 1`, generic** (`T1aTarget` of `BSDRVZ1`): at the self-dual scale, for every weight
`λ` periodic mod `Q` with `λ(0) = 0`, every table with `K c(m) = Σ_{Nz=m} Re λ(z) Tr z` and the theta
transformation with root number `+1`: `K π Λ(1) = √3 Σ_{a,b<Q} Re λ(a + bω) · Re 𝓔(z_{ab})`. -/
theorem t1aTarget_proved : T1aTarget := by
  intro Q hQ sc hℓ lam hlam h0 K c B hc hcirc hΨ
  obtain ⟨E, hE⟩ := ie_hE (Q := Q) lam h0
  exact t1aAgg_of_linesT sc (by omega) hℓ lam hlam K c hc hcirc hΨ E hE
    (hecke_hJ sc (by omega) hℓ lam h0 E hE)

/-- **Hecke's trick for the cube sums** `x³ + y³ = p`, `p ≡ 1 (mod 9)` prime: `Q = 3p`, `λ = lamX E`,
`c = c_θ`, `K = 3`, scale `scC p`. -/
theorem hecke_trick_cube {p : ℕ} (hp : IsPrime p) (h5 : 5 ≤ p) {k : ℤ} (hk : 4 * k + 1 = Ec p)
    (h9 : p % 9 = 1) (h0 : AD.lamX (4 * k + 1) 0 = 0) :
    T1aAgg (scC p h5) (thetaG (chiX (4 * k + 1))) (SXT.tX_bd k) (p * 3) (AD.lamX (4 * k + 1)) 3 :=
  t1a_cube hp h5 hk t1aTarget_proved h9 h0

/-- **Hecke's trick for the cube sums, `aₙ` form**: `π · 6 Λ_a(1) = √3 Σ_{a,b<3p} Re λ(a + bω) · Re 𝓔(z_{ab})`. -/
theorem hecke_trick_cube_aN {p : ℕ} (hp : IsPrime p) (h5 : 5 ≤ p) {k : ℤ} (hk : 4 * k + 1 = Ec p)
    (h9 : p % 9 = 1) (h0 : AD.lamX (4 * k + 1) 0 = 0) {B : ℕ} (hb : CBd (CF.aN (SX.WXc k)) B) :
    ∃ E : ℕ → ℕ → Cx,
      (∀ a b, a < p * 3 → b < p * 3 → AD.lamX (4 * k + 1) ⟨(a : ℤ), (b : ℤ)⟩ ≠ 0 → IsEcal (p * 3) a b (E a b)) ∧
      Cx.Eqv (piC * (ofZ 6 * LamPE (scC p h5) 1 (CF.aN (SX.WXc k)) hb oneB))
        (ofR s3 * TDLean.Millennium.BSD.QG.bsum (p * 3)
          (fun (a b : ℕ) => ofZ (AD.lamX (4 * k + 1) ⟨(a : ℤ), (b : ℤ)⟩).re * ofR (E a b).re)) :=
  t1a_cube_aN hp h5 hk t1aTarget_proved h9 h0 hb

/-- The `Λ_19` here is the one of `LamD219_der2_apart` (same scale, table and bound). -/
def h19_same_lam :
    Apart0 (LamPEDD (scC 19 h5T19) 1 (CF.aN (SX.WXc (-2437))) (AD.a_kX_bd _) oneB) :=
  AD.LamD219_der2_apart

/-- **Hecke's trick for `x³ + y³ = 19`, unconditional**: `π · 6 Λ_19(1) = √3 Σ_{a,b<57} Re λ(a + bω) Re 𝓔(z_{ab})`
with `Λ_19 = LamPE (scC 19) 1 aₙ(y² + y = x³ − 2437)` (the `Λ` of `LamD219_der2_apart`), `λ = lamX (−9747)`. -/
theorem hecke_trick_E19 :
    ∃ E : ℕ → ℕ → Cx,
      (∀ a b : ℕ, a < 19 * 3 → b < 19 * 3 → AD.lamX (4 * (-2437) + 1) ⟨(a : ℤ), (b : ℤ)⟩ ≠ 0 →
        IsEcal (19 * 3) a b (E a b)) ∧
      Cx.Eqv (piC * (ofZ 6 * LamPE (scC 19 h5T19) 1 (CF.aN (SX.WXc (-2437))) (AD.a_kX_bd _) oneB))
        (ofR s3 * TDLean.Millennium.BSD.QG.bsum (19 * 3)
          (fun (a b : ℕ) => ofZ (AD.lamX (4 * (-2437) + 1) ⟨(a : ℤ), (b : ℤ)⟩).re * ofR (E a b).re)) :=
  t1a_E19 t1aTarget_proved (AD.a_kX_bd _)

end TDLean.Millennium.BSD.RVZ

-- guards --

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.hecke_hJ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hecke_hJ

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.t1aTarget_proved' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms t1aTarget_proved

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.hecke_trick_cube' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hecke_trick_cube

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.hecke_trick_cube_aN' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hecke_trick_cube_aN

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.h19_same_lam' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms h19_same_lam

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.hecke_trick_E19' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hecke_trick_E19
