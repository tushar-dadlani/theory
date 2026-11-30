import TDLean.Millennium.BSDGaussJac

/-!
# BSD-3: `a_p ≡ 3 − p (mod 8)` for `y² = x³ − x`, `p ≡ 1 (mod 4)`, choice-free

`a_p = −Σ_x g(x)`, `g(x) = leg(x³ − x)`. The group `{x, −x, 1/x, −1/x}` preserves `g`
(`leg(−1) = 1`). Its orbits on `𝔽_p^×` have size `4`, except `{±1}` (where `g = 0`) and
`{±i}` (where `g(i) = leg(−2i) = leg((i(1+i))²) = 1`). Formally, with two involutions:

* `x ↦ −x` (`neg1`): `Σ g = 2 Σ_{x ∈ H} g x`, `H = {0 < x < p/2}`;
* on `H`, `x ↦ ±1/x` normalised into `H` (`sig`): fixed points `1` and `i₀`, so
  `Σ_H g = 2 G + 1`, and `#H = (p−1)/2 = 2C + 2`;
* every term of `G` is `±1`, so `G ≡ C (mod 2)`.

Hence **`ap_mod8`**: `a_p = −(4G + 2) ≡ −(4C + 2) = 3 − p (mod 8)`.
-/

namespace TDLean.Millennium.BSD.CF

open TDLean.Factor.EuclidLoop (IsPrime)

/-- `x ↦ −x` on `[0, p)`. -/
def neg1 (p x : ℕ) : ℕ := if x = 0 then 0 else p - x

/-- The representative of `±r` in `{0} ∪ (0, p/2)`. -/
def nrm (p r : ℕ) : ℕ := if r < neg1 p r then r else neg1 p r

/-- `x ↦ ±1/x` on the half `H`, the identity elsewhere. -/
def sig (p x : ℕ) : ℕ := if x < neg1 p x then nrm p (invp p x) else x

/-- The summand `leg(x(x² − 1))`. -/
def gg (p x : ℕ) : ℤ := leg p ((x : ℤ) * ((x : ℤ) ^ 2 + -1))

section Lemmas

variable {p : ℕ}

theorem neg1_lt (hp0 : 0 < p) {x : ℕ} (hx : x < p) : neg1 p x < p := by
  unfold neg1; by_cases h : x = 0
  · rw [if_pos h]; exact hp0
  · rw [if_neg h]; omega

theorem neg1_neg1 {x : ℕ} (hx : x < p) : neg1 p (neg1 p x) = x := by
  unfold neg1
  by_cases h : x = 0
  · rw [if_pos h, if_pos rfl, h]
  · rw [if_neg h, if_neg (by omega)]; omega

theorem neg1_cg {x : ℕ} (hx : x < p) : (p : ℤ) ∣ (neg1 p x : ℤ) + x := by
  unfold neg1
  by_cases h : x = 0
  · rw [if_pos h, h]; exact ⟨0, by push_cast; ring⟩
  · rw [if_neg h]; exact ⟨1, by rw [Nat.cast_sub (by omega)]; ring⟩

theorem inH_iff {x : ℕ} (hx : x < p) : x < neg1 p x ↔ 0 < x ∧ x + x < p := by
  unfold neg1
  by_cases h : x = 0
  · rw [if_pos h]
    constructor
    · intro h'; exact absurd h' (Nat.not_lt_zero _)
    · intro h'; exact absurd h'.1 (by omega)
  · rw [if_neg h]
    constructor
    · intro h'; exact ⟨by omega, by omega⟩
    · intro h'; obtain ⟨_, b⟩ := h'; omega

theorem nrm_cases (r : ℕ) : nrm p r = r ∨ nrm p r = neg1 p r := by
  unfold nrm; by_cases h : r < neg1 p r
  · rw [if_pos h]; exact Or.inl rfl
  · rw [if_neg h]; exact Or.inr rfl

theorem nrm_lt (hp0 : 0 < p) {r : ℕ} (hr : r < p) : nrm p r < p := by
  rcases nrm_cases (p := p) r with h | h <;> rw [h]
  · exact hr
  · exact neg1_lt hp0 hr

theorem nrm_inH (hodd : p % 2 = 1) {r : ℕ} (hr0 : 0 < r) (hr : r < p) :
    nrm p r < neg1 p (nrm p r) := by
  unfold nrm
  by_cases h : r < neg1 p r
  · rw [if_pos h]; exact h
  · rw [if_neg h, neg1_neg1 hr]
    unfold neg1 at h ⊢
    rw [if_neg (by omega)] at h ⊢
    omega

theorem nrm_of_inH {x : ℕ} (h : x < neg1 p x) : nrm p x = x := by
  unfold nrm; rw [if_pos h]

theorem nrm_neg1_of_inH {x : ℕ} (hx : x < p) (h : x < neg1 p x) : nrm p (neg1 p x) = x := by
  unfold nrm
  rw [neg1_neg1 hx, if_neg (by omega)]

end Lemmas

section Main

variable {p : ℕ} (hp : IsPrime p) (h1 : p % 4 = 1)
include hp h1

theorem p5 : 5 ≤ p := by
  have := hp.1
  by_cases h : p = 1
  · omega
  · omega

theorem gg_neg1 {x : ℕ} (hx : x < p) : gg p (neg1 p x) = gg p x := by
  have h3 := p3 hp h1
  unfold gg
  obtain ⟨k, hk⟩ := neg1_cg hx
  rw [leg_congr p (v := -1 * ((x : ℤ) * ((x : ℤ) ^ 2 + -1))) ⟨k * ((neg1 p x : ℤ) ^ 2
      - (neg1 p x : ℤ) * x + (x : ℤ) ^ 2 - 1) - 0, by
      have e : (neg1 p x : ℤ) = p * k - x := by linear_combination hk
      rw [e]; ring⟩,
    leg_mul hp h3, leg_neg_one hp h1, Int.one_mul]

theorem gg_invp {x : ℕ} (hx0 : 0 < x) (hx : x < p) : gg p (invp p x) = gg p x := by
  have h3 := p3 hp h1
  have hux := not_dvd_of_lt hx0 hx
  have hyx := invp_pos hp h3 hx0 hx
  have huy := not_dvd_of_lt hyx (invp_lt (by omega) x)
  have hc := invp_mul hp x hux
  unfold gg
  generalize (invp p x : ℤ) = y at hc huy ⊢
  obtain ⟨c, hc⟩ := hc
  have huy2 : ¬ (p : ℤ) ∣ y ^ 2 := by
    intro h; rw [show y ^ 2 = y * y by ring] at h
    rcases zdvd_mul hp _ _ h with h | h <;> exact huy h
  rw [leg_congr p (v := (y ^ 2) ^ 2 * (-1 * ((x : ℤ) * ((x : ℤ) ^ 2 + -1))))
      ⟨c * (y * (((x : ℤ) * y) ^ 2 + (x : ℤ) * y + 1) - y ^ 3), by
        linear_combination (y * (((x : ℤ) * y) ^ 2 + (x : ℤ) * y + 1) - y ^ 3) * hc⟩,
    leg_sq_mul hp h3 _ _ huy2, leg_mul hp h3, leg_neg_one hp h1, Int.one_mul]

theorem invp_neg1 {r : ℕ} (hr0 : 0 < r) (hr : r < p) :
    invp p (neg1 p r) = neg1 p (invp p r) := by
  have h3 := p3 hp h1
  have hp0 : 0 < p := by omega
  have hn : neg1 p r = p - r := by unfold neg1; rw [if_neg (by omega)]
  have hn0 : 0 < neg1 p r := by omega
  have hnl := neg1_lt hp0 hr
  have a1 := invp_mul hp (neg1 p r) (not_dvd_of_lt hn0 hnl)
  obtain ⟨b, hb⟩ := invp_mul hp r (not_dvd_of_lt hr0 hr)
  obtain ⟨k1, hk1⟩ := neg1_cg (p := p) hr
  obtain ⟨k2, hk2⟩ := neg1_cg (p := p) (invp_lt hp0 r)
  have a2 : (p : ℤ) ∣ (neg1 p r : ℤ) * (neg1 p (invp p r) : ℤ) - 1 := by
    have e1 : (neg1 p r : ℤ) = p * k1 - r := by linear_combination hk1
    have e2 : (neg1 p (invp p r) : ℤ) = p * k2 - invp p r := by linear_combination hk2
    rw [e1, e2]
    exact ⟨p * k1 * k2 - k1 * invp p r - r * k2 + b, by linear_combination hb⟩
  exact eq_of_dvd_lt (invp_lt hp0 _) (neg1_lt hp0 (invp_lt hp0 r)) (inv_unique a1 a2)

theorem sig_lt {x : ℕ} (hx : x < p) : sig p x < p := by
  have hp0 : 0 < p := by have := p3 hp h1; omega
  unfold sig
  by_cases h : x < neg1 p x
  · rw [if_pos h]; exact nrm_lt hp0 (invp_lt hp0 x)
  · rw [if_neg h]; exact hx

theorem sig_inH {x : ℕ} (hx : x < p) (h : x < neg1 p x) : sig p x < neg1 p (sig p x) := by
  have h3 := p3 hp h1
  have hodd := prime_odd hp h3
  have hx0 := ((inH_iff hx).mp h).1
  unfold sig; rw [if_pos h]
  exact nrm_inH hodd (invp_pos hp h3 hx0 hx) (invp_lt (by omega) x)

omit hp h1 in
theorem sig_out {x : ℕ} (h : ¬ x < neg1 p x) : sig p x = x := by
  unfold sig; rw [if_neg h]

theorem sig_sig {x : ℕ} (hx : x < p) : sig p (sig p x) = x := by
  have h3 := p3 hp h1
  have hp0 : 0 < p := by omega
  by_cases h : x < neg1 p x
  · have hx0 := ((inH_iff hx).mp h).1
    have hm := sig_inH hp h1 hx h
    have hr0 := invp_pos hp h3 hx0 hx
    have hrl := invp_lt hp0 x
    have e0 : sig p (sig p x) = nrm p (invp p (sig p x)) := by
      change (if sig p x < neg1 p (sig p x) then nrm p (invp p (sig p x)) else sig p x) = _
      rw [if_pos hm]
    rw [e0]
    have e1 : sig p x = nrm p (invp p x) := by unfold sig; rw [if_pos h]
    rw [e1]
    rcases nrm_cases (p := p) (invp p x) with e | e <;> rw [e]
    · rw [invp_invp hp h3 hx, nrm_of_inH h]
    · rw [invp_neg1 hp h1 hr0 hrl, invp_invp hp h3 hx, nrm_neg1_of_inH hx h]
  · rw [sig_out h, sig_out h]

theorem gg_sig {x : ℕ} (hx : x < p) (h : x < neg1 p x) : gg p (sig p x) = gg p x := by
  have h3 := p3 hp h1
  have hp0 : 0 < p := by omega
  have hx0 := ((inH_iff hx).mp h).1
  unfold sig; rw [if_pos h]
  rcases nrm_cases (p := p) (invp p x) with e | e <;> rw [e]
  · exact gg_invp hp h1 hx0 hx
  · rw [gg_neg1 hp h1 (invp_lt hp0 x), gg_invp hp h1 hx0 hx]

end Main

/-! ## The sums -/

theorem sumZ_even (f : ℕ → ℤ) : ∀ n, (∀ x, x < n → (2 : ℤ) ∣ f x) → (2 : ℤ) ∣ sumZ f n
  | 0, _ => ⟨0, rfl⟩
  | n + 1, h => by
    rw [sumZ_succ]
    obtain ⟨a, ha⟩ := sumZ_even f n (fun x hx => h x (by omega))
    obtain ⟨b, hb⟩ := h n (by omega)
    exact ⟨a + b, by rw [ha, hb]; ring⟩

/-- **`a_p ≡ 3 − p (mod 8)`** for `y² = x³ − x` at every prime `p ≡ 1 (mod 4)`. -/
theorem ap_mod8 {p : ℕ} (hp : IsPrime p) (h1 : p % 4 = 1) :
    ∃ m : ℤ, apZ W32 p = 3 - p + 8 * m := by
  have h3 := p3 hp h1
  have h5 := p5 hp h1
  have hodd := prime_odd hp h3
  have hp0 : 0 < p := by omega
  -- `i₀`
  obtain ⟨i, hi, hii⟩ := exists_sqrt_neg_one hp h1
  have hi0 : 0 < i := by
    rcases Nat.eq_zero_or_pos i with h | h
    · subst h; exfalso
      exact not_dvd_small (p := p) (n := 1) h3 (by decide) (by decide)
        (by push_cast at hii; exact hii)
    · exact h
  have hi0H : nrm p i < neg1 p (nrm p i) := nrm_inH hodd hi0 hi
  have hi0l : nrm p i < p := nrm_lt hp0 hi
  generalize hI : nrm p i = i₀ at hi0H hi0l
  have hi0p : 0 < i₀ := ((inH_iff hi0l).mp hi0H).1
  have hi0h : i₀ + i₀ < p := ((inH_iff hi0l).mp hi0H).2
  have hsq : (p : ℤ) ∣ (i₀ : ℤ) ^ 2 + 1 := by
    rw [← hI]
    rcases nrm_cases (p := p) i with e | e
    · rw [e]; exact hii
    · rw [e]
      obtain ⟨k, hk⟩ := neg1_cg (p := p) hi
      obtain ⟨a, ha⟩ := hii
      have e1 : (neg1 p i : ℤ) = p * k - i := by linear_combination hk
      rw [e1]; exact ⟨p * k * k - 2 * k * i + a, by linear_combination ha⟩
  have h1H : 1 < neg1 p 1 := (inH_iff (by omega)).mpr ⟨by decide, by omega⟩
  have hi01 : i₀ ≠ 1 := by
    intro e
    rw [e] at hsq
    exact not_dvd_small (p := p) (n := 2) h3 (by decide) (by decide)
      (by push_cast at hsq; exact hsq)
  -- fixed points of `sig` in `H`
  have hfix : ∀ x, x < p → x < neg1 p x → (x = sig p x ↔ x = 1 ∨ x = i₀) := by
    intro x hx hH
    have hx0 := ((inH_iff hx).mp hH).1
    have hxh := ((inH_iff hx).mp hH).2
    have hux := not_dvd_of_lt hx0 hx
    obtain ⟨c, hc⟩ := invp_mul hp x hux
    have hs : sig p x = nrm p (invp p x) := by unfold sig; rw [if_pos hH]
    constructor
    · intro e
      rw [hs] at e
      rcases nrm_cases (p := p) (invp p x) with e' | e'
      · rw [e'] at e
        rw [← e] at hc
        have hd : (p : ℤ) ∣ ((x : ℤ) - 1) * ((x : ℤ) + 1) := ⟨c, by linear_combination hc⟩
        rcases zdvd_mul hp _ _ hd with h | h
        · left; exact eq_of_dvd_lt hx (by omega) (by push_cast; exact h)
        · exfalso
          exact not_dvd_of_lt (p := p) (x := x + 1) (by omega) (by omega)
            (by push_cast; exact h)
      · rw [e'] at e
        have hr : invp p x = neg1 p x := by
          have := congrArg (neg1 p) e
          rw [neg1_neg1 (invp_lt hp0 x)] at this
          exact this.symm
        rw [hr] at hc
        obtain ⟨k, hk⟩ := neg1_cg (p := p) hx
        have e1 : (neg1 p x : ℤ) = p * k - x := by linear_combination hk
        rw [e1] at hc
        obtain ⟨a, ha⟩ := hsq
        have hd : (p : ℤ) ∣ ((x : ℤ) - i₀) * ((x : ℤ) + i₀) :=
          ⟨x * k - c - a, by linear_combination -hc - ha⟩
        right
        rcases zdvd_mul hp _ _ hd with h | h
        · exact eq_of_dvd_lt hx hi0l h
        · exfalso
          exact not_dvd_of_lt (p := p) (x := x + i₀) (by omega) (by omega)
            (by push_cast; exact h)
    · rintro (e | e)
      · subst e
        rw [hs, show invp p 1 = 1 by
          unfold invp; rw [Nat.one_pow, Nat.mod_eq_of_lt (by omega)], nrm_of_inH h1H]
      · subst e
        rw [hs]
        have hr : invp p x = neg1 p x := by
          have a1 := invp_mul hp x (not_dvd_of_lt hi0p hi0l)
          obtain ⟨k, hk⟩ := neg1_cg (p := p) hi0l
          obtain ⟨a, ha⟩ := hsq
          have a2 : (p : ℤ) ∣ (x : ℤ) * (neg1 p x : ℤ) - 1 := by
            have e1 : (neg1 p x : ℤ) = p * k - x := by linear_combination hk
            rw [e1]; exact ⟨x * k - a, by linear_combination -ha⟩
          exact eq_of_dvd_lt (invp_lt hp0 _) (neg1_lt hp0 hi0l) (inv_unique a1 a2)
        rw [hr, nrm_neg1_of_inH hi0l hi0H]
  -- values at the fixed points
  have hg1 : gg p 1 = 0 := leg_dvd hp ⟨0, by push_cast; ring⟩
  have hgi : gg p i₀ = 1 := by
    unfold gg
    have hu : ¬ (p : ℤ) ∣ (i₀ : ℤ) * (1 + i₀) := by
      intro h
      rcases zdvd_mul hp _ _ h with h | h
      · exact not_dvd_of_lt hi0p hi0l h
      · exact not_dvd_of_lt (p := p) (x := 1 + i₀) (by omega) (by omega)
          (by push_cast; exact h)
    obtain ⟨a, ha⟩ := hsq
    rw [leg_congr p (v := ((i₀ : ℤ) * (1 + i₀)) ^ 2 * 1)
      ⟨-(a * (i₀ : ℤ) * (i₀ + 1)), by linear_combination (-((i₀ : ℤ) * (i₀ + 1))) * ha⟩,
      leg_sq_mul hp h3 _ _ hu, leg_one hp h3]
  -- the first involution
  have hneg_fix : ∀ x, x < p → x = neg1 p x → x = 0 := by
    intro x hx e
    unfold neg1 at e
    by_cases h : x = 0
    · exact h
    · rw [if_neg h] at e; omega
  have hA : sumZ (gg p) p = 2 * sumZ (fun x => if x < neg1 p x then gg p x else 0) p := by
    rw [sumZ_inv_split p (gg p) (neg1 p) (fun x hx => neg1_lt hp0 hx) (fun x hx => neg1_neg1 hx)
      (fun x hx => gg_neg1 hp h1 hx)]
    have e : sumZ (fun x => if x = neg1 p x then gg p x else 0) p = 0 := by
      rw [sumZ_congr p (h := fun _ => 0) fun x hx => by
        by_cases e : x = neg1 p x
        · rw [if_pos e, hneg_fix x hx e]; exact leg_dvd hp ⟨0, by push_cast; ring⟩
        · rw [if_neg e]]
      exact sumZ_zero p
    rw [e, Int.add_zero]
  let g1 : ℕ → ℤ := fun x => if x < neg1 p x then gg p x else 0
  -- the second involution on `g1`
  have hg1sig : ∀ x, x < p → g1 (sig p x) = g1 x := by
    intro x hx
    by_cases h : x < neg1 p x
    · change (if sig p x < neg1 p (sig p x) then gg p (sig p x) else 0)
        = if x < neg1 p x then gg p x else 0
      rw [if_pos (sig_inH hp h1 hx h), if_pos h, gg_sig hp h1 hx h]
    · rw [sig_out h]
  have hfix1 : ∀ x, x < p → (if x = sig p x then g1 x else 0) = if x = i₀ then 1 else 0 := by
    intro x hx
    by_cases h : x < neg1 p x
    · by_cases e : x = sig p x
      · rw [if_pos e]
        rcases (hfix x hx h).mp e with e' | e'
        · rw [if_neg (by rw [e']; exact Ne.symm hi01)]
          change (if x < neg1 p x then gg p x else 0) = 0
          rw [if_pos h, e', hg1]
        · rw [if_pos e']
          change (if x < neg1 p x then gg p x else 0) = 1
          rw [if_pos h, e', hgi]
      · rw [if_neg e, if_neg (fun e' => e ((hfix x hx h).mpr (Or.inr e')))]
    · rw [if_pos (sig_out h).symm, if_neg (fun e' => h (by rw [e']; exact hi0H))]
      change (if x < neg1 p x then gg p x else 0) = 0
      rw [if_neg h]
  have hB : sumZ g1 p = 2 * sumZ (fun x => if x < sig p x then g1 x else 0) p + 1 := by
    rw [sumZ_inv_split p g1 (sig p) (fun x hx => sig_lt hp h1 hx) (fun x hx => sig_sig hp h1 hx)
      hg1sig]
    congr 1
    rw [sumZ_congr p hfix1]
    exact sumZ_single (fun _ => (1 : ℤ)) i₀ p hi0l
  -- the count `#H`
  let hH : ℕ → ℤ := fun x => if x < neg1 p x then 1 else 0
  have hD : 2 * sumZ hH p = p - 1 := by
    have e := sumZ_remove (fun _ => (1 : ℤ)) 0 p hp0
    rw [sumZ_const, Int.mul_one] at e
    beta_reduce at e
    rw [sumZ_inv_split p (fun x => if x = 0 then 0 else (1 : ℤ)) (neg1 p)
      (fun x hx => neg1_lt hp0 hx) (fun x hx => neg1_neg1 hx) (fun x hx => by
        by_cases h0 : x = 0
        · rw [h0]; rfl
        · have : neg1 p x ≠ 0 := by unfold neg1; rw [if_neg h0]; omega
          beta_reduce
          rw [if_neg h0, if_neg this])] at e
    have e2 : sumZ (fun x => if x = neg1 p x then (if x = 0 then 0 else (1 : ℤ)) else 0) p
        = 0 := by
      rw [sumZ_congr p (h := fun _ => 0) fun x hx => by
        by_cases e : x = neg1 p x
        · rw [if_pos e, if_pos (hneg_fix x hx e)]
        · rw [if_neg e]]
      exact sumZ_zero p
    have e3 : sumZ (fun x => if x < neg1 p x then (if x = 0 then 0 else (1 : ℤ)) else 0) p
        = sumZ hH p := sumZ_congr p fun x hx => by
      by_cases h : x < neg1 p x
      · rw [if_pos h, if_neg (by have := ((inH_iff hx).mp h).1; omega)]
        change (1 : ℤ) = if x < neg1 p x then 1 else 0
        rw [if_pos h]
      · rw [if_neg h]; change (0 : ℤ) = if x < neg1 p x then 1 else 0; rw [if_neg h]
    rw [e2, e3] at e
    linear_combination -e
  have hhsig : ∀ x, x < p → hH (sig p x) = hH x := by
    intro x hx
    by_cases h : x < neg1 p x
    · change (if sig p x < neg1 p (sig p x) then (1 : ℤ) else 0)
        = if x < neg1 p x then 1 else 0
      rw [if_pos (sig_inH hp h1 hx h), if_pos h]
    · rw [sig_out h]
  have hfixH : ∀ x, x < p → (if x = sig p x then hH x else 0)
      = (if x = 1 then (1 : ℤ) else 0) + (if x = i₀ then 1 else 0) := by
    intro x hx
    by_cases h : x < neg1 p x
    · by_cases e : x = sig p x
      · rw [if_pos e]
        change (if x < neg1 p x then (1 : ℤ) else 0) = _
        rw [if_pos h]
        rcases (hfix x hx h).mp e with e' | e'
        · rw [if_pos e', if_neg (by rw [e']; exact Ne.symm hi01)]; rfl
        · rw [if_neg (by rw [e']; exact hi01), if_pos e']; rfl
      · rw [if_neg e, if_neg (fun e' => e ((hfix x hx h).mpr (Or.inl e'))),
          if_neg (fun e' => e ((hfix x hx h).mpr (Or.inr e')))]; rfl
    · rw [if_pos (sig_out h).symm, if_neg (fun e' => h (by rw [e']; exact h1H)),
        if_neg (fun e' => h (by rw [e']; exact hi0H))]
      change (if x < neg1 p x then (1 : ℤ) else 0) = 0 + 0
      rw [if_neg h]; rfl
  have hC : sumZ hH p = 2 * sumZ (fun x => if x < sig p x then hH x else 0) p + 2 := by
    rw [sumZ_inv_split p hH (sig p) (fun x hx => sig_lt hp h1 hx) (fun x hx => sig_sig hp h1 hx)
      hhsig]
    congr 1
    rw [sumZ_congr p hfixH, sumZ_add,
      sumZ_single (fun _ => (1 : ℤ)) 1 p (by omega), sumZ_single (fun _ => (1 : ℤ)) i₀ p hi0l]
    rfl
  -- parity
  have hpar : (2 : ℤ) ∣ sumZ (fun x => if x < sig p x then g1 x else 0) p
      - sumZ (fun x => if x < sig p x then hH x else 0) p := by
    rw [← sumZ_sub]
    apply sumZ_even
    intro x hx
    by_cases e : x < sig p x
    · rw [if_pos e, if_pos e]
      have h : x < neg1 p x := by
        by_cases hn : x < neg1 p x
        · exact hn
        · rw [sig_out hn] at e; omega
      have hx0 := ((inH_iff hx).mp h).1
      have hxh := ((inH_iff hx).mp h).2
      have hx1 : x ≠ 1 := by
        intro e1
        have := (hfix x hx h).mpr (Or.inl e1)
        omega
      change (2 : ℤ) ∣ (if x < neg1 p x then gg p x else 0) - (if x < neg1 p x then 1 else 0)
      rw [if_pos h, if_pos h]
      have hu : ¬ (p : ℤ) ∣ (x : ℤ) * ((x : ℤ) ^ 2 + -1) := by
        intro hd
        rw [show (x : ℤ) * ((x : ℤ) ^ 2 + -1) = (x : ℤ) * (((x : ℤ) - 1) * ((x : ℤ) + 1)) by
          ring] at hd
        rcases zdvd_mul hp _ _ hd with hd | hd
        · exact not_dvd_of_lt hx0 hx hd
        · rcases zdvd_mul hp _ _ hd with hd | hd
          · exact not_dvd_of_lt (p := p) (x := x - 1) (by omega) (by omega)
              (by rw [Nat.cast_sub (by omega)]; push_cast; exact hd)
          · exact not_dvd_of_lt (p := p) (x := x + 1) (by omega) (by omega)
              (by push_cast; exact hd)
      unfold gg
      rcases leg_unit hp h3 _ hu with hl | hl <;> rw [hl]
      · exact ⟨0, by decide⟩
      · exact ⟨-1, by decide⟩
    · rw [if_neg e, if_neg e]; exact ⟨0, by decide⟩
  -- assemble
  obtain ⟨m, hm⟩ := hpar
  refine ⟨-m, ?_⟩
  rw [ap_eq_phi hp]
  change -sumZ (gg p) p = _
  rw [hA]
  change -(2 * sumZ g1 p) = _
  rw [hB]
  rw [hC] at hD
  generalize sumZ (fun x => if x < sig p x then g1 x else 0) p = G at hm ⊢
  generalize sumZ (fun x => if x < sig p x then hH x else 0) p = C at hm hD
  linear_combination -4 * hm - hD

end TDLean.Millennium.BSD.CF
