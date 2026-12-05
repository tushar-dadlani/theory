import TDLean.Millennium.BSDp1Tunnell

/-!
# Tunnell's identity in the form `K41.S p = Th3h.predS p`, for `p < 2⁶⁴` (choice-free)

`BSDTheta3h1` computes `A(n)`, `B(n)`, `c(n)` (`Th3h.repA`, `repB`, `cT`) with an integer square root
`isqrtN` (binary search with fuel 70). Here:

* `sqrtAux_ok`: the binary search is exact whenever the initial gap is at most `2^fuel`; so
  `isqrtN_ok`: `isqrtN n` is `⌊√n⌋` for every `n < 2⁶⁴` (previously only kernel-checked below 1000);
* `zCnt_eq_sum`, `repW_eq`: the square-root counts equal the exact `ℤ³` counts of `BSDp1TunnellOrbit`;
* **`cT_eq_cTT`**, `predS_eq_predST`: `Th3h.cT n = TunO.cTT n` and `Th3h.predS n = TunO.predST n` for
  `n < 2⁶⁴`; hence `Tunnell_of_predS`, and
* **`LamP_one_ne_of_predS`**: `K41.S p = Th3h.predS p` (Tunnell's identity in the original form of
  `BSDTheta3h1` / `docs/c3prime_scoping.md`) + `p ≠ x² + 32y²` ⟹ `Λ_p(1) ≠ 0`, for primes
  `p ≡ 1 (mod 8)`, `p < 2⁶⁴`. (Above `2⁶⁴` the fuel of `isqrtN` may run out, so `Th3h.predS` is not
  Tunnell's prediction there; the uniform statement uses `TunO.predST`.)

Tier `[propext, Quot.sound]`.
-/

namespace TDLean.Millennium.BSD.TunO

open TDLean.Millennium.BSD
open TDLean.Millennium.BSD.Th3h (sumN mult sqrtAux isqrtN zCnt repW)
open TDLean.Millennium.BSD.K41 TDLean.Millennium.BSD.KM8
open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Constructive TDLean.Constructive.Cx TDLean.Millennium.BSD.MCx

/-! ## 1. The binary search is exact -/

/-- `r` is `⌊√n⌋`. -/
def SqOk (n r : Nat) : Prop := r * r ≤ n ∧ n < (r + 1) * (r + 1)

theorem sqrtAux_ok (n : Nat) : ∀ f lo hi, lo * lo ≤ n → n < hi * hi → lo < hi → hi - lo ≤ 2 ^ f →
    SqOk n (sqrtAux n f lo hi)
  | 0, lo, hi, h1, h2, h3, h4 => by
    have : hi = lo + 1 := by rw [Nat.pow_zero] at h4; omega
    subst this
    exact ⟨h1, h2⟩
  | f + 1, lo, hi, h1, h2, h3, h4 => by
    unfold sqrtAux
    by_cases hh : hi ≤ lo + 1
    · rw [if_pos hh]
      have : hi = lo + 1 := by omega
      subst this
      exact ⟨h1, h2⟩
    · rw [if_neg hh]
      have hp : 2 ^ (f + 1) = 2 * 2 ^ f := by rw [Nat.pow_succ]; ring
      rw [hp] at h4
      have key : ∀ P, hi - lo ≤ 2 * P → hi - (lo + hi) / 2 ≤ P ∧ (lo + hi) / 2 - lo ≤ P := by
        intro P h; constructor <;> omega
      have k := key _ h4
      show SqOk n (if (lo + hi) / 2 * ((lo + hi) / 2) ≤ n then sqrtAux n f ((lo + hi) / 2) hi
        else sqrtAux n f lo ((lo + hi) / 2))
      by_cases hm : (lo + hi) / 2 * ((lo + hi) / 2) ≤ n
      · rw [if_pos hm]
        exact sqrtAux_ok n f _ hi hm h2 (by omega) k.1
      · rw [if_neg hm]
        exact sqrtAux_ok n f lo _ h1 (by omega) (by omega) k.2

/-- **`isqrtN n = ⌊√n⌋` for `n < 2⁶⁴`.** -/
theorem isqrtN_ok {n : Nat} (hn : n < 2 ^ 64) : SqOk n (isqrtN n) := by
  refine sqrtAux_ok n 70 0 (n + 1) (Nat.zero_le _) ?_ (by omega) ?_
  · have := Nat.le_mul_self (n + 1); omega
  · have : 2 ^ 64 ≤ 2 ^ 70 := Nat.pow_le_pow_right (by decide) (by decide)
    omega

/-- The floor square root is unique. -/
theorem sqOk_unique {n r s : Nat} (hr : SqOk n r) (hs : SqOk n s) : r = s := by
  have a : r < s + 1 := Nat.mul_self_lt_mul_self_iff.mp (Nat.lt_of_le_of_lt hr.1 hs.2)
  have b : s < r + 1 := Nat.mul_self_lt_mul_self_iff.mp (Nat.lt_of_le_of_lt hs.1 hr.2)
  omega

theorem sqOk_sq (z : Nat) : SqOk (z * z) z :=
  ⟨Nat.le_refl _, Nat.mul_self_lt_mul_self (Nat.lt_succ_self z)⟩

/-! ## 2. Square-root counts = exact counts -/

/-- A sum with exactly one nonzero term. -/
theorem sumN_oneV (f : Nat → Int) (k₀ : Nat) (h0 : ∀ k, k ≠ k₀ → f k = 0) :
    ∀ m, k₀ < m → sumN f m = f k₀ := by
  intro m hm
  have e := sumN_oneT (fun k => if k = k₀ then (1 : Int) else 0) k₀ (if_pos rfl) (fun k hk => if_neg hk) m
  rw [if_pos hm] at e
  have e2 : sumN f m = sumN (fun k => f k₀ * (if k = k₀ then (1 : Int) else 0)) m := by
    refine sumN_congrT m (fun k _ => ?_)
    by_cases hk : k = k₀
    · subst hk; rw [if_pos rfl, Int.mul_one]
    · rw [if_neg hk, Int.mul_zero, h0 k hk]
  rw [e2, sumN_mulLT, e, Int.mul_one]

/-- `zCnt d m = #{z ∈ ℤ : d z² = m}`, when `isqrtN` is exact at `m / d`. -/
theorem zCnt_eq_sum {d m K : Nat} (hd : 0 < d) (hm : m < K) (hsq : SqOk (m / d) (isqrtN (m / d))) :
    zCnt d m = sumN (fun z => mult z * (if d * (z * z) = m then 1 else 0)) K := by
  unfold zCnt
  by_cases h1 : m % d = 0
  · rw [if_pos h1]
    by_cases h2 : isqrtN (m / d) * isqrtN (m / d) = m / d
    · rw [if_pos h2]
      generalize isqrtN (m / d) = s at h2 hsq
      have hds : d * (s * s) = m := by rw [h2]; exact Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h1)
      have uniq : ∀ z, d * (z * z) = m → z = s := by
        intro z hz
        have : z * z = s * s := Nat.eq_of_mul_eq_mul_left hd (by rw [hz, hds])
        exact Nat.mul_self_inj.mp this
      have hsK : s < K := by
        rcases Nat.eq_zero_or_pos s with h0 | h0
        · omega
        · have := Nat.le_mul_self s
          have : s * s ≤ d * (s * s) := Nat.le_mul_of_pos_left _ hd
          omega
      rw [sumN_oneV _ s (fun z hz => by rw [if_neg (fun e => hz (uniq z e)), Int.mul_zero]) K hsK,
        if_pos hds, Int.mul_one]
    · rw [if_neg h2]
      refine (sumN_zeroT (fun z => ?_) K).symm
      rw [if_neg, Int.mul_zero]
      intro hz
      apply h2
      have hq : m / d = z * z := by rw [← hz]; exact Nat.mul_div_cancel_left _ hd
      rw [hq] at hsq ⊢
      rw [sqOk_unique hsq (sqOk_sq z)]
  · rw [if_neg h1]
    refine (sumN_zeroT (fun z => ?_) K).symm
    rw [if_neg, Int.mul_zero]
    intro hz
    apply h1
    rw [← hz]; exact Nat.mul_mod_right _ _

/-- **`repW (zCnt d) n = repDT d n`** for `n < 2⁶⁴`. -/
theorem repW_eq {d n : Nat} (hd : 0 < d) (hn : n < 2 ^ 64) : repW (zCnt d) n = repDT d n := by
  have hs := isqrtN_ok hn
  generalize hS : isqrtN n = s at hs
  have hsn : s + 1 ≤ n + 1 := by have := Nat.le_mul_self s; have := hs.1; omega
  let G : Nat → Nat → Int := fun x y =>
    if x * x + 2 * (y * y) ≤ n then mult x * mult y * zCnt d (n - (x * x + 2 * (y * y))) else 0
  have hG : ∀ x y, G x y = mult x * (mult y * sumN (fun z => mult z * ind3 d n x y z) (n + 1)) := by
    intro x y
    show (if x * x + 2 * (y * y) ≤ n then mult x * mult y * zCnt d (n - (x * x + 2 * (y * y))) else 0) = _
    by_cases hq : x * x + 2 * (y * y) ≤ n
    · rw [if_pos hq]
      have hm : n - (x * x + 2 * (y * y)) < n + 1 := by omega
      have hmd : (n - (x * x + 2 * (y * y))) / d < 2 ^ 64 :=
        Nat.lt_of_le_of_lt (Nat.le_trans (Nat.div_le_self _ _) (Nat.sub_le _ _)) hn
      rw [zCnt_eq_sum hd hm (isqrtN_ok hmd), Int.mul_assoc]
      congr 2
      refine sumN_congrT _ (fun z _ => ?_)
      unfold ind3
      by_cases hz : d * (z * z) = n - (x * x + 2 * (y * y))
      · rw [if_pos hz, if_pos (by omega)]
      · rw [if_neg hz, if_neg (by intro e; apply hz; omega)]
    · rw [if_neg hq]
      rw [sumN_zeroT (fun z => by
        unfold ind3; rw [if_neg (by intro e; apply hq; omega), Int.mul_zero]) (n + 1),
        Int.mul_zero, Int.mul_zero]
  have step2 : repDT d n = sumN (fun x => sumN (fun y => G x y) (n + 1)) (n + 1) := by
    unfold repDT
    refine sumN_congrT _ (fun x _ => ?_)
    rw [← sumN_mulLT]
    exact sumN_congrT _ (fun y _ => (hG x y).symm)
  have hGy : ∀ x y, s + 1 ≤ y → G x y = 0 := by
    intro x y hy
    show (if x * x + 2 * (y * y) ≤ n then mult x * mult y * zCnt d (n - (x * x + 2 * (y * y))) else 0) = 0
    rw [if_neg]
    intro h
    have := Nat.mul_self_le_mul_self hy
    have := hs.2
    omega
  have hGx : ∀ x y, s + 1 ≤ x → G x y = 0 := by
    intro x y hx
    show (if x * x + 2 * (y * y) ≤ n then mult x * mult y * zCnt d (n - (x * x + 2 * (y * y))) else 0) = 0
    rw [if_neg]
    intro h
    have := Nat.mul_self_le_mul_self hx
    have := hs.2
    omega
  obtain ⟨j, hj⟩ : ∃ j, n + 1 = s + 1 + j := ⟨n - s, by omega⟩
  rw [step2, hj]
  rw [sumN_congrT _ (fun x _ => sumN_extT _ (s + 1) (hGy x) j)]
  rw [sumN_extT _ (s + 1) (fun x hx => sumN_zeroT (fun y => hGx x y hx) _) j]
  unfold repW
  rw [hS]

/-- **`Th3h.cT n = cTT n`** for `n < 2⁶⁴`. -/
theorem cT_eq_cTT {n : Nat} (hn : n < 2 ^ 64) : Th3h.cT n = cTT n := by
  unfold Th3h.cT Th3h.repA Th3h.repB cTT AT BT
  rw [repW_eq (by decide) hn, repW_eq (by decide) hn]

theorem predS_eq_predST {n : Nat} (hn : n < 2 ^ 64) : Th3h.predS n = predST n := by
  unfold Th3h.predS predST
  rw [cT_eq_cTT hn]

/-- Tunnell's identity in the form of `BSDTheta3h1` gives `Tunnell p` (for `p < 2⁶⁴`). -/
theorem Tunnell_of_predS {p : Nat} (hlt : p < 2 ^ 64) (h : K41.S p = Th3h.predS p) : Tunnell p := by
  unfold Tunnell; rw [h, predS_eq_predST hlt]

/-- **`Λ_p(1) ≠ 0` from `K41.S p = Th3h.predS p`**, for primes `p ≡ 1 (mod 8)`, `p < 2⁶⁴`,
`p ≠ x² + 32y²`. -/
theorem LamP_one_ne_of_predS {p : Nat} (hp : IsPrime p) (h8 : p % 8 = 1) (hlt : p < 2 ^ 64)
    (h : K41.S p = Th3h.predS p) (hne : ∀ x y : Nat, p ≠ x ^ 2 + 32 * y ^ 2) :
    ¬ Eqv (LamP p (rootNP p) (cP p) (cP_bd (by omega)) oneB) (ofR (R.ofQ 0)) :=
  LamP_one_ne_of_Tunnell hp h8 (Tunnell_of_predS hlt h) hne

end TDLean.Millennium.BSD.TunO
