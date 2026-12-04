import TDLean.Millennium.V5Assembly
import TDLean.Millennium.BSDpMod8

/-!
# V5 for Birch's sum `S_p`: `Im S_p = 0` for `p ≡ 1 (mod 4)` and the conditional `16 ∣ S_p`

Companion of `V5Assembly` (kept separate because it imports the `S_p` machinery).

* `S_im_zero`: **`Im S_p = 0`** for every prime `p ≡ 1 (mod 4)`. Reflection `a ↦ p − a`:
  `κ_{p−a} = conj κ_a` (`KM8.kappa_conj`) and `(p − a | p) = (a | p)` (`leg_refl_one`, first
  supplement `(−1 | p) = 1`), so `Im S_p = −Im S_p`. Mirror of the `Re S_p = 0` half of
  `KM8.S_p_mod8` (`p ≡ 3 mod 8`).
* `sixteen_dvd_S`: for a prime `p ≡ 1 (mod 4)`, the (C5-out) data in `CxQ` for the Gaussian
  integer `S_p` — a tower, `z ∈ B_m`, `N` odd and `N · (Re S_p + Im S_p · i) = (1 + i)⁷ · z` —
  give `16 ∣ Re S_p` (and `Im S_p = 0`, so `16 ∣ S_p` in `ℤ[i]`).

Choice-free (`[propext, Quot.sound]` or less; guards at the end).
-/

namespace TDLean.Millennium.V5Assembly

open TDLean.Millennium.LocalNakayama TDLean.Millennium.MonomialSpan
open TDLean.Millennium.BSD TDLean.Millennium.BSD.K41 TDLean.Millennium.BSD.KM8
open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Constructive

/-- First supplement, `p ≡ 1 (mod 4)`: `(−1 | p) = 1`. -/
theorem CFleg_neg_one_of_one {p : Nat} (hp : IsPrime p) (h3 : 3 ≤ p) (h4 : p % 4 = 1) :
    CF.leg p (-1) = 1 := by
  have e := TDLean.Millennium.BSD.MCx.chiP_neg_one hp h3
  rw [TDLean.Constructive.Cx.chiP_legP hp h3] at e
  have e2 : CF.leg p ((p - 1 : Nat) : Int) = CF.leg p (-1) :=
    CF.leg_congr p ⟨1, by omega⟩
  rw [← e2, e]
  unfold TDLean.Constructive.Cx.sgnP
  rw [if_pos h4]

/-- `(p − a | p) = (a | p)` for `p ≡ 1 (mod 4)`. -/
theorem leg_refl_one {q a : Nat} (hp : IsPrime (q + 1)) (h3 : 3 ≤ q + 1) (h4 : (q + 1) % 4 = 1)
    (ha0 : 0 < a) (ha : a < q + 1) : leg (q + 1 - a) (q + 1) = leg a (q + 1) := by
  rw [leg_eq_CF hp h3 ha, leg_eq_CF (a := q + 1 - a) hp h3 (by omega)]
  have e : CF.leg (q + 1) ((q + 1 - a : Nat) : Int) = CF.leg (q + 1) (-1 * (a : Int)) :=
    CF.leg_congr (q + 1) ⟨1, by omega⟩
  rw [e, CF.leg_mul hp h3, CFleg_neg_one_of_one hp h3 h4]
  ring

/-- **`Im S_p = 0`** for every prime `p ≡ 1 (mod 4)`. -/
theorem S_im_zero (p : Nat) (hp : IsPrime p) (h4 : p % 4 = 1) : (S p).2 = 0 := by
  have h3 : 3 ≤ p := by
    have := hp.1
    omega
  cases p with
  | zero => exact absurd h4 (by decide)
  | succ q =>
    rw [S_eq q]
    change CF.sumZ (fun j => leg (j + 1) (q + 1) * (kappa (j + 1) (q + 1)).2) q = 0
    have h := sumZ_rev (fun j => leg (j + 1) (q + 1) * (kappa (j + 1) (q + 1)).2) q
    rw [CF.sumZ_congr q (h := fun j => -(leg (j + 1) (q + 1) * (kappa (j + 1) (q + 1)).2))
      fun j hj => by
        dsimp only
        rw [refl_idx hj, leg_refl_one hp h3 h4 (by omega) (by omega), kappa_conj (by omega)]
        unfold gconj
        ring, sumZ_neg] at h
    generalize CF.sumZ (fun j => leg (j + 1) (q + 1) * (kappa (j + 1) (q + 1)).2) q = V at h ⊢
    omega

/-- **V5 for Birch's sum.** For a prime `p ≡ 1 (mod 4)`: if (C5-out) holds for the Gaussian
integer `S_p` in `CxQ` — a tower of integral generators, `z` in its monomial span, `N` odd and
`N · S_p = (1 + i)⁷ · z` — then `16 ∣ Re S_p` and `Im S_p = 0`. -/
theorem sixteen_dvd_S (p : Nat) (hp : IsPrime p) (h4 : p % 4 = 1) {g : ℕ → CxQ} {d : ℕ → ℕ}
    {m : ℕ} (hT : Tower cxqGaussInv g d m) {z : CxQ} (hz : InB cxqGaussInv g d m z) {N : ℤ}
    (hN : N % 2 = 1)
    (hid : (N : CxQ) * (((S p).1 : CxQ) + ((S p).2 : CxQ) * CxQ.i) = (1 + CxQ.i) ^ 7 * z) :
    16 ∣ (S p).1 ∧ (S p).2 = 0 :=
  ⟨sixteen_dvd_cxq_gauss hT hz hN (S_im_zero p hp h4) hid, S_im_zero p hp h4⟩

end TDLean.Millennium.V5Assembly

/-- info: 'TDLean.Millennium.V5Assembly.S_im_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.V5Assembly.S_im_zero
/-- info: 'TDLean.Millennium.V5Assembly.sixteen_dvd_S' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.V5Assembly.sixteen_dvd_S
