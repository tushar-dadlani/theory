import TDLean.Millennium.BSDpCx
import TDLean.Millennium.BSD800LOneCx1
import TDLean.Constructive.CxOddT1

/-!
# The root number of `E_p : y² = x³ − p²x` as a function of `p mod 8`, and `Λ_p(1) = 0` for `p ≡ 5, 7 (mod 8)`,
choice-free

For an odd prime `p` (`IsPrime p`, `3 ≤ p`), with `n = (p − 1)/2`:
* **the second supplement** (`chiP_two_mod8`): `χ_p(2) = 1` iff `p ≡ ±1 (mod 8)`, by Gauss's lemma for `a = 2`
  (Wilson-free): with `h = ⌊n/2⌋`, `c = n − h`,
  `2ⁿ n! = ∏_{k ≤ n} 2k = ∏_{k ≤ h} 2k · ∏_{t < c} (p − (2t + 1)) ≡ (−1)^c ∏_{k ≤ h} 2k · ∏_{t < c} (2t + 1)
  = (−1)^c n!` (`prodZP_split`, `prodZP_rev`, `prodZP_negmod`, `fact_split`), `p ∤ n!`, and Euler's criterion
  (`CF.euler_leg`) gives `χ_p(2) = (−1)^c`;
* **the first supplement** (`chiP_neg_one`): `χ_p(p − 1) = sgnP p` (`= 1` iff `p ≡ 1 mod 4`);
* **`rootNP_mod8`**: the root number `ε_p = sgnP p · χ_p(2) = χ_p(−2)` is `1` iff `p ≡ 1, 3 (mod 8)`;
* **`LamP_one_zero_odd`**: for `p ≡ 5, 7 (mod 8)`, `Λ_p(1) = 0` (the functional equation at `w = 1`);
* **`L_Wp_root_cf`**: `L_Wp_cf` with the explicit root number, and the central zero.

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q
open TDLean.Factor.EuclidLoop (IsPrime)

/-! ## 1. Finite integer products -/

/-- `∏_{i < m} g i`. -/
def prodZP (g : Nat → Int) : Nat → Int
  | 0 => 1
  | m + 1 => prodZP g m * g m

theorem prodZP_congr {g h : Nat → Int} : ∀ m, (∀ y, y < m → g y = h y) → prodZP g m = prodZP h m
  | 0, _ => rfl
  | m + 1, H => by
    show prodZP g m * g m = prodZP h m * h m
    rw [prodZP_congr m (fun y hy => H y (by omega)), H m (by omega)]

theorem prodZP_split (g : Nat → Int) (a : Nat) :
    ∀ b, prodZP g (a + b) = prodZP g a * prodZP (fun i => g (a + i)) b
  | 0 => by show prodZP g a = prodZP g a * 1; rw [Int.mul_one]
  | b + 1 => by
    show prodZP g (a + b) * g (a + b) = prodZP g a * (prodZP (fun i => g (a + i)) b * g (a + b))
    rw [prodZP_split g a b, Int.mul_assoc]

theorem prodZP_front (g : Nat → Int) : ∀ b, prodZP g (b + 1) = g 0 * prodZP (fun i => g (i + 1)) b
  | 0 => by show 1 * g 0 = g 0 * 1; rw [Int.one_mul, Int.mul_one]
  | b + 1 => by
    show prodZP g (b + 1) * g (b + 1) = g 0 * (prodZP (fun i => g (i + 1)) b * g (b + 1))
    rw [prodZP_front g b, Int.mul_assoc]

/-- **Reversal**: `∏_{t < b} g t = ∏_{t < b} g (b − 1 − t)`. -/
theorem prodZP_rev : ∀ (g : Nat → Int) (b : Nat), prodZP g b = prodZP (fun t => g (b - 1 - t)) b
  | _, 0 => rfl
  | g, b + 1 => by
    have e1 := prodZP_front (fun t => g (b + 1 - 1 - t)) b
    have e2 : prodZP (fun i => g (b + 1 - 1 - (i + 1))) b = prodZP (fun t => g (b - 1 - t)) b :=
      prodZP_congr b fun y _ => by rw [show b + 1 - 1 - (y + 1) = b - 1 - y by omega]
    have e3 : g (b + 1 - 1 - 0) = g b := by rw [show b + 1 - 1 - 0 = b by omega]
    show prodZP g b * g b = _
    rw [e1, e3, e2, ← prodZP_rev g b, Int.mul_comm]

/-- `∏_{t < c} (p − u t) ≡ (−1)^c ∏_{t < c} u t (mod p)`. -/
theorem prodZP_negmod (p : Int) (u : Nat → Int) :
    ∀ c, ∃ q : Int, prodZP (fun t => p - u t) c = (-1) ^ c * prodZP u c + p * q
  | 0 => ⟨0, by show (1 : Int) = (-1) ^ 0 * 1 + p * 0; rw [_root_.pow_zero, Int.mul_one, Int.mul_zero, Int.add_zero]⟩
  | c + 1 => by
    obtain ⟨q, hq⟩ := prodZP_negmod p u c
    refine ⟨(-1) ^ c * prodZP u c + q * (p - u c), ?_⟩
    show prodZP (fun t => p - u t) c * (p - u c) = (-1) ^ (c + 1) * (prodZP u c * u c) + _
    rw [hq, _root_.pow_succ]
    ring

theorem prodZP_not_dvd {p : Nat} (hp : IsPrime p) (g : Nat → Int) :
    ∀ m, (∀ i, i < m → ¬ (p : Int) ∣ g i) → ¬ (p : Int) ∣ prodZP g m
  | 0, _ => fun h => by
    have := hp.1
    exact CF.not_dvd_of_lt (p := p) (x := 1) (by decide) (by omega) h
  | m + 1, H => fun h => by
    rcases CF.zdvd_mul hp _ _ h with h' | h'
    · exact prodZP_not_dvd hp g m (fun i hi => H i (by omega)) h'
    · exact H m (by omega) h'

/-! ## 2. Even, odd and full factorial products -/

/-- `∏_{k ≤ m} 2k`. -/
def evP (m : Nat) : Int := prodZP (fun i => 2 * ((i : Int) + 1)) m
/-- `∏_{t < m} (2t + 1)`. -/
def odP (m : Nat) : Int := prodZP (fun i => 2 * (i : Int) + 1) m
/-- `m!`. -/
def faP (m : Nat) : Int := prodZP (fun i => (i : Int) + 1) m

theorem fact_split : ∀ m, faP (2 * m) = evP m * odP m ∧ faP (2 * m + 1) = evP m * odP (m + 1)
  | 0 => ⟨rfl, rfl⟩
  | m + 1 => by
    obtain ⟨_, h2⟩ := fact_split m
    have h3 : faP (2 * (m + 1)) = evP (m + 1) * odP (m + 1) := by
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega]
      show faP (2 * m + 1) * (((2 * m + 1 : Nat) : Int) + 1) = evP m * (2 * ((m : Int) + 1)) * odP (m + 1)
      rw [h2]; push_cast; ring
    refine ⟨h3, ?_⟩
    show faP (2 * (m + 1)) * (((2 * (m + 1) : Nat) : Int) + 1) =
      evP (m + 1) * (odP (m + 1) * (2 * ((m + 1 : Nat) : Int) + 1))
    rw [h3]; push_cast; ring

theorem evP_pow : ∀ m, evP m = 2 ^ m * faP m
  | 0 => rfl
  | m + 1 => by
    show evP m * (2 * ((m : Int) + 1)) = 2 ^ (m + 1) * (faP m * ((m : Int) + 1))
    rw [evP_pow m, _root_.pow_succ]; ring

theorem gauss2_aux (k t n : Nat) (h : k + t + 1 = n) :
    2 * (((k : Nat) : Int) + 1) = ((2 * n + 1 : Nat) : Int) - (2 * (t : Int) + 1) := by
  subst h; push_cast; ring

theorem evP_split (h0 c0 n : Nat) (hn : h0 + c0 = n) :
    evP n = evP h0 * prodZP (fun t => ((2 * n + 1 : Nat) : Int) - (2 * (t : Int) + 1)) c0 := by
  subst hn
  unfold evP
  rw [prodZP_split]
  congr 1
  refine (prodZP_rev _ c0).trans (prodZP_congr _ fun t ht => ?_)
  exact gauss2_aux (h0 + (c0 - 1 - t)) t (h0 + c0) (by omega)


/-- **Gauss's lemma for `a = 2`**: `2ⁿ n! ≡ (−1)^{n − ⌊n/2⌋} n! (mod 2n + 1)`. -/
theorem gauss2 (n : Nat) : ∃ q : Int,
    2 ^ n * faP n = (-1) ^ (n - n / 2) * faP n + ((2 * n + 1 : Nat) : Int) * q := by
  have hE := evP_split (n / 2) (n - n / 2) n (by omega)
  obtain ⟨q, hq⟩ := prodZP_negmod ((2 * n + 1 : Nat) : Int) (fun t => 2 * (t : Int) + 1) (n - n / 2)
  have hF : faP n = evP (n / 2) * odP (n - n / 2) := by
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · have := (fact_split (n / 2)).1
      rw [show 2 * (n / 2) = n by omega] at this
      rw [this, show n - n / 2 = n / 2 by omega]
    · have := (fact_split (n / 2)).2
      rw [show 2 * (n / 2) + 1 = n by omega] at this
      rw [this, show n - n / 2 = n / 2 + 1 by omega]
  refine ⟨evP (n / 2) * q, ?_⟩
  rw [← evP_pow, hE, hq, hF]
  unfold odP
  ring

/-! ## 3. The supplements -/

theorem neg_one_pow_even (r : Nat) : ((-1 : Int)) ^ (2 * r) = 1 := by
  rw [_root_.pow_mul, show ((-1 : Int)) ^ 2 = 1 by decide, _root_.one_pow]

theorem neg_one_pow_odd (r : Nat) : ((-1 : Int)) ^ (2 * r + 1) = -1 := by
  rw [_root_.pow_succ, neg_one_pow_even]; decide

/-- **The second supplement, Legendre form**: `leg p 2 = (−1)^{n − ⌊n/2⌋}`, `n = (p − 1)/2`. -/
theorem leg_two_pow {p : Nat} (hp : IsPrime p) (h3 : 3 ≤ p) :
    CF.leg p 2 = (-1) ^ ((p - 1) / 2 - (p - 1) / 2 / 2) := by
  have hodd := CF.prime_odd hp h3
  obtain ⟨q, hq⟩ := gauss2 ((p - 1) / 2)
  rw [show 2 * ((p - 1) / 2) + 1 = p by omega] at hq
  have hF : ¬ (p : Int) ∣ faP ((p - 1) / 2) :=
    prodZP_not_dvd hp _ _ fun i hi h => CF.not_dvd_of_lt (p := p) (x := i + 1) (by omega) (by omega)
      (by push_cast; exact h)
  have hd : (p : Int) ∣ (2 ^ ((p - 1) / 2) - (-1) ^ ((p - 1) / 2 - (p - 1) / 2 / 2)) * faP ((p - 1) / 2) :=
    ⟨q, by rw [Int.sub_mul, hq]; ring⟩
  rcases CF.zdvd_mul hp _ _ hd with h | h
  · obtain ⟨a, ha⟩ := h
    obtain ⟨b, hb⟩ := CF.euler_leg hp h3 2
    have hl := CF.leg_le hp h3 2
    generalize (p - 1) / 2 - (p - 1) / 2 / 2 = c at ha ⊢
    have hc : (-1 : Int) ^ c = 1 ∨ (-1 : Int) ^ c = -1 := by
      rcases Nat.mod_two_eq_zero_or_one c with h | h
      · left; rw [show c = 2 * (c / 2) by omega]; exact neg_one_pow_even _
      · right; rw [show c = 2 * (c / 2) + 1 by omega]; exact neg_one_pow_odd _
    have := CF.small_zero h3 (d := CF.leg p 2 - (-1) ^ c)
      (by rcases hc with e | e <;> rw [e] <;> omega) (by rcases hc with e | e <;> rw [e] <;> omega)
      ⟨a - b, by linear_combination ha - hb⟩
    omega
  · exact absurd h hF

/-- **The second supplement** (`(2/p) = 1` iff `p ≡ ±1 mod 8`), Legendre form. -/
theorem leg_two_mod8 {p : Nat} (hp : IsPrime p) (h3 : 3 ≤ p) :
    CF.leg p 2 = if p % 8 = 1 ∨ p % 8 = 7 then 1 else -1 := by
  have hodd := CF.prime_odd hp h3
  rw [leg_two_pow hp h3]
  by_cases h1 : p % 8 = 1
  · rw [if_pos (Or.inl h1), show (p - 1) / 2 - (p - 1) / 2 / 2 = 2 * ((p - 1) / 8) by omega]
    exact neg_one_pow_even _
  by_cases h7 : p % 8 = 7
  · rw [if_pos (Or.inr h7), show (p - 1) / 2 - (p - 1) / 2 / 2 = 2 * ((p + 1) / 8) by omega]
    exact neg_one_pow_even _
  rw [if_neg (fun h => h.elim h1 h7)]
  by_cases h3' : p % 8 = 3
  · rw [show (p - 1) / 2 - (p - 1) / 2 / 2 = 2 * ((p - 3) / 8) + 1 by omega]
    exact neg_one_pow_odd _
  · rw [show (p - 1) / 2 - (p - 1) / 2 / 2 = 2 * ((p - 5) / 8) + 1 by omega]
    exact neg_one_pow_odd _

/-- **The second supplement**: `χ_p(2) = 1` iff `p ≡ ±1 (mod 8)`, for every odd prime `p`. -/
theorem chiP_two_mod8 {p : Nat} (hp : IsPrime p) (h3 : 3 ≤ p) :
    chiP p 2 = if p % 8 = 1 ∨ p % 8 = 7 then 1 else -1 := by
  have e := CF.leg_chiP hp h3 2
  rw [Nat.mod_eq_of_lt (show 2 < p by omega)] at e
  rw [← e]
  exact leg_two_mod8 hp h3

/-- **The first supplement**: `χ_p(−1) = χ_p(p − 1) = sgnP p` (`1` iff `p ≡ 1 mod 4`). -/
theorem chiP_neg_one {p : Nat} (hp : IsPrime p) (h3 : 3 ≤ p) : chiP p (p - 1) = sgnP p := by
  have hodd := CF.prime_odd hp h3
  have e := CF.leg_chiP hp h3 (p - 1)
  rw [Nat.mod_eq_of_lt (show p - 1 < p by omega)] at e
  rw [← e]
  have hc : ((p - 1 : Nat) : Int) = (p : Int) - 1 := by omega
  have e2 : CF.leg p ((p - 1 : Nat) : Int) = CF.leg p (-1) :=
    CF.leg_congr p ⟨1, by rw [hc]; omega⟩
  rw [e2]
  obtain ⟨b, hb⟩ := CF.euler_leg hp h3 (-1)
  have hl := CF.leg_le hp h3 (-1)
  unfold sgnP
  by_cases h1 : p % 4 = 1
  · rw [if_pos h1]
    rw [show (p - 1) / 2 = 2 * ((p - 1) / 4) by omega, neg_one_pow_even] at hb
    have := CF.small_zero h3 (d := CF.leg p (-1) - 1) (by omega) (by omega) ⟨-b, by linear_combination -hb⟩
    omega
  · rw [if_neg h1]
    rw [show (p - 1) / 2 = 2 * ((p - 1) / 4) + 1 by omega, neg_one_pow_odd] at hb
    have := CF.small_zero h3 (d := CF.leg p (-1) + 1) (by omega) (by omega) ⟨-b, by linear_combination -hb⟩
    omega

/-- **The root number of `E_p` mod 8**: `ε_p = χ_p(−2) = 1` iff `p ≡ 1, 3 (mod 8)`. -/
theorem rootNP_mod8 {p : Nat} (hp : IsPrime p) (h3 : 3 ≤ p) :
    rootNP p = if p % 8 = 1 ∨ p % 8 = 3 then 1 else -1 := by
  have hodd := CF.prime_odd hp h3
  unfold rootNP sgnP
  rw [chiP_two_mod8 hp h3]
  by_cases h1 : p % 8 = 1
  · rw [if_pos (by omega : p % 4 = 1), if_pos (Or.inl h1), if_pos (Or.inl h1)]; rfl
  by_cases h3' : p % 8 = 3
  · rw [if_neg (by omega : ¬ p % 4 = 1), if_neg (by omega : ¬ (p % 8 = 1 ∨ p % 8 = 7)),
      if_pos (Or.inr h3')]; rfl
  by_cases h5 : p % 8 = 5
  · rw [if_pos (by omega : p % 4 = 1), if_neg (by omega : ¬ (p % 8 = 1 ∨ p % 8 = 7)),
      if_neg (by omega : ¬ (p % 8 = 1 ∨ p % 8 = 3))]; rfl
  · rw [if_neg (by omega : ¬ p % 4 = 1), if_pos (Or.inr (by omega : p % 8 = 7)),
      if_neg (by omega : ¬ (p % 8 = 1 ∨ p % 8 = 3))]; rfl

/-! ## 4. The central zero for `p ≡ 5, 7 (mod 8)` -/

theorem LamP_respects (p : Nat) (ε : Int) (c : Nat → Int) {B : Nat} (hc : CBd c B) {v v' : Cx}
    (e : Eqv v v') : Eqv (LamP p ε c hc v) (LamP p ε c hc v') :=
  add_respects (IvCP_respects p c hc e)
    (mul_respects (eqv_refl _) (IvCP_respects p c hc (add_respects (eqv_refl _) (neg_respects e))))

/-- **`Λ_p(1) = 0` for `p ≡ 5, 7 (mod 8)`**: there the root number is `−1`, so `Λ_p(1) = −Λ_p(1)`. -/
theorem LamP_one_zero_odd {p : Nat} (hp : IsPrime p) (h3 : 3 ≤ p) (h : p % 8 = 5 ∨ p % 8 = 7) :
    Eqv (LamP p (rootNP p) (cP p) (cP_bd (by omega)) oneB) (ofR (R.ofQ 0)) := by
  have hr : rootNP p = -1 := by
    rw [rootNP_mod8 hp h3, if_neg (by omega)]
  have hz : Eqv (ofZ (rootNP p)) (-(ofR (R.ofQ 1))) := by
    rw [hr]; exact eqv_trans (ofZ_negE 1) (neg_respects ofZ_one)
  have FE := (L_Wp_cf hp h3).2.2.1 oneB
  generalize hL : LamP p (rootNP p) (cP p) (cP_bd (by omega)) oneB = L at FE ⊢
  refine eqv_zero_of_neg (eqv_trans ?_ (eqv_trans FE (eqv_trans (mul_respects hz (eqv_refl _)) ?_)))
  · rw [← hL]; exact LamP_respects p _ _ _ (eqv_symm two_one_B)
  · exact CE.eqv [L] (e1 := .mul (.neg (.const 1)) (.var 0)) (e2 := .neg (.var 0))
      (fun v => by cering) (fun v => by cering)

/-! ## 5. The packaged statement -/

/-- **`L(y² = x³ − p²x, s)` with its explicit root number**, uniformly in the odd prime `p`: `ε_p = 1` iff
`p ≡ 1, 3 (mod 8)`; `Λ_p` is entire, `Λ_p(2 − w) = ε_p Λ_p(w)`, `Λ_p(w) = (√(32p²)/2π)^w Γ(w) L(E_p, w)` on a
right half-plane, and `Λ_p(1) = 0` when `p ≡ 5, 7 (mod 8)`. -/
theorem L_Wp_root_cf {p : Nat} (hp : IsPrime p) (h3 : 3 ≤ p) :
    (rootNP p = if p % 8 = 1 ∨ p % 8 = 3 then 1 else -1) ∧
    (∀ m, cP p (m + 1) = CF.aN (CF.Wp p) (m + 1)) ∧
    (∀ S : Nat, HoloOn (Ball S) (fun w _ => LamP p (rootNP p) (cP p) (cP_bd (by omega)) w)) ∧
    (∀ w : Cx, Eqv (LamP p (rootNP p) (cP p) (cP_bd (by omega)) (two + -w))
      (ofZ (if p % 8 = 1 ∨ p % 8 = 3 then 1 else -1) * LamP p (rootNP p) (cP p) (cP_bd (by omega)) w)) ∧
    (∀ {j S : Nat} {w : Cx} (hσ : SigB j w) (hS : R.Le (norm w) (R.ofQ (mq S))),
      Eqv (LamP p (rootNP p) (cP p) (cP_bd (by omega)) w)
        ((exp (-(w * ofR (lB + -R.lnat (p - 1)))) * Gam 1 S w (zstripB hσ) hS) *
          LB (cP p) (cP_bd (by omega)) hσ)) ∧
    ((p % 8 = 5 ∨ p % 8 = 7) →
      Eqv (LamP p (rootNP p) (cP p) (cP_bd (by omega)) oneB) (ofR (R.ofQ 0))) := by
  have H := L_Wp_cf hp h3
  have hz : Eqv (ofZ (rootNP p)) (ofZ (if p % 8 = 1 ∨ p % 8 = 3 then 1 else -1)) := by
    rw [rootNP_mod8 hp h3]; exact eqv_refl _
  exact ⟨rootNP_mod8 hp h3, H.1, H.2.1, fun w => eqv_trans (H.2.2.1 w) (mul_respects hz (eqv_refl _)),
    H.2.2.2, LamP_one_zero_odd hp h3⟩

end TDLean.Millennium.BSD.MCx
