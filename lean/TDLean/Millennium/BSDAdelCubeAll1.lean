import TDLean.Millennium.BSDAdelSextic5

/-!
# Adelic-lite layer over `ℤ[ω]`, F3 part I: the local factors of the cube sums in closed form, choice-free

Item F3 of the finite-adelic layer: the root number of `x³ + y³ = N` from the local data of
`BSDAdelSextic*` (`ε = s₃ · λ₃(t) · λ_T(f₃)`, resp. with the place-2 factor). This file has the generic
evaluations:

* **`pf_nmul`**: `n ↦ pf g n n = Π_{ℓ^e ∥ n} g(ℓ)^e` is completely multiplicative;
* **`lamTm_sq`**: `λ_T(z) = 1` whenever `|D| = u s²` with `u` a `{2,3}`-number and `z²` a rational integer
  prime to the tame primes (all tame exponents are even, so only `λ_T(z²) = 1` is needed). In particular
  `lamTm_Ec_kap`: **`tameF p (−√−3)² = 1`**, i.e. `λ_T(−√−3) = 1` for `E = −27p²` (the missing value for
  `p ≡ 2 mod 9`), with no cubic residue symbol computed: `χ_p(√−3)² = χ_p(−3) = 1`;
* **`lam3c_int`**: on a rational integer `n` prime to `3`, every place-3 class character is the
  quadratic character `χ₋₃(n) = (n/3)` (`chi3W`) — a 9 × 9 × 9 kernel table after `lam3c_congr9`;
* the tame conductor: `tcond_sq` (`tcond(n²) = tcond n`), `tcond_23` (`2` and `3` are invisible),
  `sf6_sq` (`u m²` is sixth-power free at the tame primes for `m` cube-free).

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime lf lf_spec lf_prime)
open TDLean.Millennium.BSD.CF
open ZW

set_option linter.unusedSectionVars false
set_option linter.style.show false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

/-! ## 1. `pf` is completely multiplicative -/

theorem lf_of_dvdCA {n x : ℕ} (hn : 2 ≤ n) (hx : 2 ≤ x) (hxn : x ∣ n) (hd : lf n ∣ x) : lf x = lf n :=
  lf_eq hx (lf_spec hn).1 hd (fun d hd2 hdl hdx => (lf_spec hn).2.2 d hd2 hdl (Nat.dvd_trans hdx hxn))

theorem div_mulCA {x l y : ℕ} (hl : 0 < l) (h : l ∣ x) : x * y / l = x / l * y := by
  obtain ⟨k, rfl⟩ := h
  rw [Nat.mul_div_cancel_left _ hl, Nat.mul_assoc, Nat.mul_div_cancel_left _ hl]

/-- **`pf g (xy) = pf g x · pf g y`.** -/
theorem pf_nmul {M : Type*} [CommRing M] (g : ℕ → M) : ∀ n x y : ℕ, x * y = n → 0 < x → 0 < y →
    pf g n n = pf g x x * pf g y y := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x y hxy hx hy
    subst hxy
    rcases Nat.lt_or_ge x 2 with h1 | h1
    · have e : x = 1 := by omega
      subst e
      rw [Nat.one_mul, pf_one', _root_.one_mul]
    rcases Nat.lt_or_ge y 2 with h2 | h2
    · have e : y = 1 := by omega
      subst e
      rw [Nat.mul_one, pf_one', _root_.mul_one]
    have hxy4 : 2 ≤ x * y := Nat.le_trans h1 (Nat.le_mul_of_pos_right x hy)
    have hn2 : 2 ≤ x * y := hxy4
    have hlp := lf_prime hn2
    have hl2 := (lf_spec hn2).1
    have hld : lf (x * y) ∣ x * y := (lf_spec hn2).2.1
    have hlt : x * y / lf (x * y) < x * y := Nat.div_lt_self (by omega) (by omega)
    rcases prime_dvd_mulN hlp hld with h | h
    · have hlx := lf_of_dvdCA hn2 h1 (Nat.dvd_mul_right x y) h
      have hq : 0 < x / lf (x * y) := Nat.div_pos (Nat.le_of_dvd (by omega) h) (by omega)
      rw [pf_peel g hn2 rfl, pf_peel g h1 hlx,
        ih (x * y / lf (x * y)) hlt (x / lf (x * y)) y (div_mulCA (by omega) h).symm hq hy]
      ring
    · have hly := lf_of_dvdCA hn2 h2 (Nat.dvd_mul_left y x) h
      have hq : 0 < y / lf (x * y) := Nat.div_pos (Nat.le_of_dvd (by omega) h) (by omega)
      rw [pf_peel g hn2 rfl, pf_peel g h2 hly,
        ih (x * y / lf (x * y)) hlt (y / lf (x * y)) x
          (by have := div_mulCA (y := x) (by omega) h; rw [Nat.mul_comm y x] at this; exact this.symm) hq hx]
      ring

theorem pf_small_one {M : Type*} [CommRing M] (g : ℕ → M) {u : ℕ} (hg : ∀ l, IsPrime l → l ∣ u → g l = 1) :
    pf g u u = 1 :=
  pf_prop (fun x : M => x = 1) rfl (fun a b ha hb => by
    show a * b = 1
    rw [show a = 1 from ha, show b = 1 from hb, _root_.mul_one]) g u u (le_refl _) hg

/-! ## 2. The tame factor at `f₃` -/

/-- **`λ_T(z) = 1` when all tame exponents are even and `z²` is a rational integer prime to them.** -/
theorem lamTm_sq {D : ℤ} {u s : ℕ} (hD : D.natAbs = u * (s * s)) (hu0 : 0 < u) (hs0 : 0 < s)
    (hu : ∀ l, IsPrime l → l ∣ u → l < 5) {z : ZW} {n : ℤ} (hz : z * z = (n : ZW))
    (hn : ∀ l, IsPrime l → 5 ≤ l → l ∣ s → ¬ (l : ℤ) ∣ n) : lamTm D z = 1 := by
  rw [lamTm_eqtg, hD, pf_nmul _ _ u (s * s) rfl hu0 (Nat.mul_pos hs0 hs0), pf_nmul _ _ s s rfl hs0 hs0,
    pf_small_one _ (fun l hl hd => by unfold tg; rw [if_neg (Nat.not_le.mpr (hu l hl hd))]), _root_.one_mul,
    ← pf_mul]
  rw [pf_congr (h := tg (n : ZW)) s s (le_refl _) (fun l hl _ => by
      show tg z l * tg z l = tg (n : ZW) l
      unfold tg
      by_cases h5 : 5 ≤ l
      · rw [if_pos h5, if_pos h5, ← tameF_mul hl h5, hz]
      · rw [if_neg h5, if_neg h5, _root_.one_mul])]
  exact pf_tg_int hn

theorem prime_lt5_of_dvd3 {e l : ℕ} (hl : IsPrime l) (h : l ∣ 3 ^ e) : l < 5 := by
  rw [prime_dvd_pow3 hl h]; decide

theorem not_dvd_three_pow {l e : ℕ} (hl : IsPrime l) (h5 : 5 ≤ l) : ¬ (l : ℤ) ∣ ((3 ^ e : ℕ) : ℤ) := fun h => by
  have := prime_dvd_pow3 hl (Int.ofNat_dvd.mp h); omega

theorem not_dvd_neg3 {l : ℕ} (h5 : 5 ≤ l) : ¬ (l : ℤ) ∣ -3 := fun h => by
  have h' : (l : ℤ) ∣ 3 := by
    obtain ⟨c, hc⟩ := h; exact ⟨-c, by rw [show (3 : ℤ) = -(-3) by rfl, hc]; ring⟩
  have := Int.le_of_dvd (by decide) h'; omega

theorem kap_neg_sq : (-kapW) * (-kapW) = (((-3 : ℤ)) : ZW) := by decide

theorem three_pow_sq (e : ℕ) : (((3 ^ e : ℕ) : ℤ) : ZW) * (((3 ^ e : ℕ) : ℤ) : ZW) = ((((3 ^ e * 3 ^ e : ℕ)) : ℤ) : ZW) := by
  push_cast; ring

/-- **`λ_T(−√−3) = 1` for `E = −27p²`** (`tameF p (−√−3)² = tameF p (−3) = 1`). -/
theorem lamTm_Ec_kap {p : ℕ} (h5 : 5 ≤ p) : lamTm (Ec p) (-kapW) = 1 :=
  lamTm_sq (u := 27) (s := p) (Ec_natAbs p) (by decide) (by omega)
    (fun l hl hd => prime_lt5_of_dvd3 (e := 3) hl hd) kap_neg_sq
    (fun l _ hl5 _ => not_dvd_neg3 hl5)

/-! ## 3. The place-3 class characters on rational integers -/

/-- `χ₋₃(n) = (n/3)` (for `3 ∤ n`), in `ℤ[ω]`. -/
def chi3W (n : ℤ) : ZW := if n % 3 = 1 then 1 else -1

theorem lam3c_tab : ∀ c, c < 3 → ∀ b, b < 3 → ∀ r, r < 9 → r % 3 ≠ 0 →
    lam3c c b (((r : ℕ) : ℤ) : ZW) = chi3W ((r : ℕ) : ℤ) := by decide +kernel

/-- **On `n ∈ ℤ` prime to `3`, every place-3 class character is `χ₋₃`.** -/
theorem lam3c_int {c b : ℕ} (hc : c < 3) (hb : b < 3) {n : ℤ} (hn : n % 3 ≠ 0) :
    lam3c c b (n : ZW) = chi3W n := by
  have e : (((n % 9).toNat : ℕ) : ℤ) = n % 9 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have h9 : WDvd 9 ((n : ZW) - ((((n % 9).toNat : ℕ) : ℤ) : ZW)) := by
    refine ⟨((n / 9 : ℤ) : ZW), ?_⟩
    rw [e, ← Int.cast_sub, ← Int.cast_mul]
    congr 1
    have := Int.emod_add_mul_ediv n 9
    omega
  have hr : (n % 9).toNat < 9 := by omega
  have hr3 : (n % 9).toNat % 3 ≠ 0 := fun h => hn (by omega)
  rw [lam3c_congr9 c b h9, lam3c_tab c hc b hb _ hr hr3]
  unfold chi3W
  rw [e, Int.emod_emod_of_dvd _ (by decide)]

/-- `χ₋₃` is a sign. -/
theorem chi3W_val (n : ℤ) : chi3W n = 1 ∨ chi3W n = -1 := by
  unfold chi3W
  by_cases h : n % 3 = 1
  · rw [if_pos h]; exact Or.inl rfl
  · rw [if_neg h]; exact Or.inr rfl

/-! ## 4. The tame conductor of `u m²` -/

theorem val_split {l : ℕ} (hl : 2 ≤ l) : ∀ f n : ℕ, n ≤ f → 0 < n → ∃ e m, 0 < m ∧ ¬ l ∣ m ∧ n = l ^ e * m
  | 0, _, hn, h0 => absurd h0 (by omega)
  | f + 1, n, hn, h0 => by
    by_cases h : n % l = 0
    · obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero h
      have hk0 : 0 < k := Nat.pos_of_ne_zero (fun e => by rw [e, Nat.mul_zero] at hk; omega)
      have h2k := Nat.mul_le_mul_right k hl
      obtain ⟨e, m, hm, hlm, e'⟩ := val_split hl f k (by omega) hk0
      exact ⟨e + 1, m, hm, hlm, by rw [hk, e', pow_succ]; ring⟩
    · exact ⟨0, n, h0, fun hd => h (Nat.mod_eq_zero_of_dvd hd), by rw [pow_zero, Nat.one_mul]⟩

/-- **`tcond(n²) = tcond n`.** -/
theorem tcond_sq : ∀ n, 0 < n → tcond (n * n) = tcond n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro h0
    rcases Nat.lt_or_ge n 2 with h1 | h2
    · have e : n = 1 := by omega
      subst e; rfl
    have hlp := lf_prime h2
    obtain ⟨hl2, hld, hmin⟩ := lf_spec h2
    have hnn : 2 ≤ n * n := Nat.le_trans h2 (Nat.le_mul_of_pos_right n h0)
    have hlf2 : lf (n * n) = lf n := lf_eq hnn hl2 (Nat.dvd_trans hld (Nat.dvd_mul_right n n)) (fun d hd2 hdl hdd => by
      have hq := lf_prime hd2
      obtain ⟨hq2, hqd, -⟩ := lf_spec hd2
      have hqn : lf d ∣ n := by rcases prime_dvd_mulN hq (Nat.dvd_trans hqd hdd) with h | h <;> exact h
      have := Nat.le_of_dvd (by omega) hqd
      exact hmin (lf d) hq2 (by omega) hqn)
    obtain ⟨e, m, hm, hlm, hnm⟩ := val_split hl2 n n (le_refl _) h0
    have hlm2 : ¬ lf n ∣ m * m := fun h => by rcases prime_dvd_mulN hlp h with h' | h' <;> exact hlm h'
    generalize hL : lf n = l at *
    have he : 1 ≤ e := by
      rcases Nat.eq_zero_or_pos e with h | h
      · exfalso; rw [h, pow_zero, Nat.one_mul] at hnm; exact hlm (hnm ▸ hld)
      · exact h
    have hle : 2 ≤ l ^ e := Nat.le_trans hl2 (Nat.le_self_pow (by omega) l)
    have hmn : m < n := by
      have := Nat.mul_le_mul_right m hle
      rw [hnm]; omega
    have hsq : n * n = l ^ (2 * e) * (m * m) := by rw [hnm]; ring
    rw [tcond_peel hnn hlf2 (by omega) hsq hlm2 (Nat.mul_pos hm hm), tcond_peel h2 hL he hnm hlm hm,
      ih m hmn hm]

theorem pow3_odd : ∀ k : ℕ, (3 ^ k) % 2 = 1
  | 0 => rfl
  | k + 1 => by rw [pow_succ, Nat.mul_mod, pow3_odd k]

/-- **`tcond (2^i 3^k m) = tcond m`** for `m` prime to `6`. -/
theorem tcond_23 {m : ℕ} (hm : 0 < m) (h2 : m % 2 = 1) (h3 : m % 3 ≠ 0) (i k : ℕ) :
    tcond (2 ^ i * (3 ^ k * m)) = tcond m := by
  have hk : tcond (3 ^ k * m) = tcond m := by
    rcases Nat.eq_zero_or_pos k with e | hk
    · rw [e, pow_zero, Nat.one_mul]
    have h3m : 3 ≤ 3 ^ k * m := Nat.le_trans (Nat.le_self_pow (by omega) 3) (Nat.le_mul_of_pos_right _ hm)
    have hodd : (3 ^ k * m) % 2 = 1 := by rw [Nat.mul_mod, pow3_odd, h2]
    have hlf : lf (3 ^ k * m) = 3 := lf_eq (by omega) (by decide) (Nat.dvd_trans (dvd_pow_self 3 (by omega))
      (Nat.dvd_mul_right _ _)) (fun d hd2 hd3 hdd => by
        have e : d = 2 := by omega
        subst e; omega)
    rw [tcond_peel (by omega) hlf hk rfl (fun h => h3 (Nat.mod_eq_zero_of_dvd h)) hm, if_neg (by decide), Nat.one_mul]
  rcases Nat.eq_zero_or_pos i with e | hi
  · rw [e, pow_zero, Nat.one_mul, hk]
  have h0 : 0 < 3 ^ k * m := Nat.mul_pos (Nat.pow_pos (by decide)) hm
  have h2n : 2 ≤ 2 ^ i * (3 ^ k * m) := Nat.le_trans (Nat.le_self_pow (by omega) 2) (Nat.le_mul_of_pos_right _ h0)
  have hlf : lf (2 ^ i * (3 ^ k * m)) = 2 := lf_eq h2n (by decide)
    (Nat.dvd_trans (dvd_pow_self 2 (by omega)) (Nat.dvd_mul_right _ _)) (fun d hd2 hd3 _ => absurd hd3 (by omega))
  have hodd : (3 ^ k * m) % 2 = 1 := by rw [Nat.mul_mod, pow3_odd, h2]
  rw [tcond_peel h2n hlf hi rfl (fun h => by have := Nat.mod_eq_zero_of_dvd h; omega) h0, if_neg (by decide),
    Nat.one_mul, hk]

/-- `3 ∤ tcond n`. -/
theorem tcond_mod3 (n : ℕ) : (tcond n : ℤ) % 3 ≠ 0 := fun h => by
  have h' : 3 ∣ tcond n := Int.ofNat_dvd.mp (Int.dvd_of_emod_eq_zero h)
  have := (tcond_dvd isPrime3 h').1
  omega

/-- `tcond n` is odd. -/
theorem tcond_mod2 (n : ℕ) : tcond n % 2 = 1 := by
  rcases Nat.lt_or_ge (tcond n % 2) 1 with h | h
  · exfalso
    have := (tcond_dvd (n := n) isPrime2 (Nat.dvd_of_mod_eq_zero (by omega : tcond n % 2 = 0))).1
    omega
  · have := Nat.mod_lt (tcond n) (show 2 > 0 by decide); omega

/-- **Sixth-power freeness of `u m²`** at the tame primes for `m` cube-free. -/
theorem sf6_sq {u m : ℕ} (hm : 0 < m) (hu : ∀ l, IsPrime l → l ∣ u → l < 5)
    (hcf : ∀ l, IsPrime l → ¬ l ^ 3 ∣ m) : SF6 (u * (m * m)) := by
  intro l hl hl5 hd
  obtain ⟨e, m', hm', hlm, hnm⟩ := val_split (l := l) (by omega) m m (le_refl _) hm
  have key : ∀ r, 1 ≤ r → l ^ r ∣ u * (m' * m') → False := fun r hr h => by
    have h1 : l ∣ u * (m' * m') := Nat.dvd_trans (dvd_pow_self l (by omega)) h
    rcases prime_dvd_mulN hl h1 with h2 | h2
    · have := hu l hl h2; omega
    · rcases prime_dvd_mulN hl h2 with h3 | h3 <;> exact hlm h3
  have hl0 : 0 < l := by omega
  match e, hnm with
  | 0, hnm =>
    rw [hnm, pow_zero, Nat.one_mul] at hd
    exact key 6 (by decide) hd
  | 1, hnm =>
    refine key 4 (by decide) (Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos (n := 2) hl0) ?_)
    rw [hnm] at hd
    have e1 : l ^ 2 * l ^ 4 = l ^ 6 := by ring
    have e2 : l ^ 2 * (u * (m' * m')) = u * (l ^ 1 * m' * (l ^ 1 * m')) := by ring
    rw [e1, e2]; exact hd
  | 2, hnm =>
    refine key 2 (by decide) (Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos (n := 4) hl0) ?_)
    rw [hnm] at hd
    have e1 : l ^ 4 * l ^ 2 = l ^ 6 := by ring
    have e2 : l ^ 4 * (u * (m' * m')) = u * (l ^ 2 * m' * (l ^ 2 * m')) := by ring
    rw [e1, e2]; exact hd
  | k + 3, hnm =>
    exact hcf l hl ⟨l ^ k * m', by rw [hnm]; ring⟩

end TDLean.Millennium.BSD.SX.CS.AD

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.pf_nmul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.pf_nmul

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.lamTm_sq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.lamTm_sq

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.lamTm_Ec_kap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.lamTm_Ec_kap

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.lam3c_int' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.lam3c_int

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.tcond_sq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.tcond_sq

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.tcond_23' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.tcond_23

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.tcond_mod3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.tcond_mod3

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.tcond_mod2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.tcond_mod2

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.sf6_sq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.sf6_sq

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.chi3W_val' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.chi3W_val
