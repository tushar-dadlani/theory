import TDLean.Millennium.BSDGaussLeg

/-!
# BSD-3: Jacobsthal's identity `a_p² + B² = 4p` for `y² = x³ − x`, choice-free

For a prime `p ≡ 1 (mod 4)` let `φ(c) = Σ_{x<p} leg(x(x² + c))` (a Jacobsthal sum). Then:

* `ap_eq_phi`: `a_p = −φ(−1)` for `y² = x³ − x`;
* `sum_phi_sq`: `Σ_{c<p} φ(c)² = 2p(p − 1)`, expanding the square and using
  `Σ_c leg((c + x²)(c + y²)) = p [x² ≡ y²] − 1` (`sum_leg_quad`, `sum_leg_sq`);
* `phi_scale`: `φ(c t²) = leg(t) φ(c)`, so `φ(c)²` takes the value `φ(−1)²` on the `(p−1)/2`
  residues and `φ(n)²` on the `(p−1)/2` non-residues;
* **`jacobsthal`**: `a_p² + φ(n)² = 4p` for a non-residue `n`.
-/

namespace TDLean.Millennium.BSD.CF

open TDLean.Factor.EuclidLoop (IsPrime)

/-- The Jacobsthal sum `φ(c) = Σ_{x<p} leg(x(x² + c))`. -/
def phi (p : ℕ) (c : ℤ) : ℤ := sumZ (fun x => leg p ((x : ℤ) * ((x : ℤ) ^ 2 + c))) p

theorem phi_congr (p : ℕ) {c c' : ℤ} (h : (p : ℤ) ∣ c - c') : phi p c = phi p c' :=
  sumZ_congr p fun _ _ => leg_congr p (cg_mul (cg_refl p _) (cg_add (cg_refl p _) h))

theorem sumZ_mul_sumZ (f g : ℕ → ℤ) (n m : ℕ) :
    sumZ f n * sumZ g m = sumZ (fun x => sumZ (fun y => f x * g y) m) n := by
  rw [← sumZ_mul_right]
  exact sumZ_congr n fun x _ => (sumZ_mul_left (f x) g m).symm

/-! ## 1. `a_p = −φ(−1)` -/

theorem ap_eq_phi {p : ℕ} (_hp : IsPrime p) : apZ W32 p = -phi p (-1) := by
  have hc : (cntW W32 p : ℤ) = sumZ (fun x => (sqc p ((x : ℤ) ^ 3 - x) : ℤ)) p := by
    rw [sumZ_cast (fun x => sqc p ((x : ℤ) ^ 3 - x))]
    exact congrArg _ (sumN_congr p fun x _ => cntY_W32 p x)
  have e : sumZ (fun x => (sqc p ((x : ℤ) ^ 3 - x) : ℤ)) p
      = sumZ (fun _ => (1 : ℤ)) p + phi p (-1) := by
    unfold phi
    rw [← sumZ_add]
    refine sumZ_congr p fun x _ => ?_
    unfold leg
    rw [show (x : ℤ) * ((x : ℤ) ^ 2 + -1) = (x : ℤ) ^ 3 - x by ring]
    ring
  unfold apZ
  rw [hc, e, sumZ_const, Int.mul_one]
  ring

/-! ## 2. `Σ_c φ(c)² = 2p(p − 1)` -/

section Sum

variable {p : ℕ} (hp : IsPrime p) (h1 : p % 4 = 1)
include hp h1

theorem p3 : 3 ≤ p := by have := hp.1; omega

/-- `Σ_c leg((c + x²)(c + y²)) = p · [x² ≡ y²] − 1`. -/
theorem inner_sum (x y : ℤ) :
    sumZ (fun c => leg p (((c : ℤ) + x ^ 2) * ((c : ℤ) + y ^ 2))) p
      = p * (if zmodz p (x ^ 2 - y ^ 2) then 1 else 0) - 1 := by
  have h3 := p3 hp h1
  cases hz : zmodz p (x ^ 2 - y ^ 2)
  · have hn : ¬ (p : ℤ) ∣ x ^ 2 - y ^ 2 := fun h => by
      rw [(zmodz_iff p _).mpr h] at hz; exact absurd hz (by decide)
    rw [sum_leg_quad hp h3 _ _ hn]
    change (-1 : ℤ) = p * 0 - 1; ring
  · have hd := (zmodz_iff p _).mp hz
    have hcg : ∀ c : ℕ, Cg p ((c : ℤ) + y ^ 2) ((c : ℤ) + x ^ 2) := by
      intro c
      obtain ⟨k, hk⟩ := hd
      exact ⟨-k, by linear_combination -hk⟩
    rw [sumZ_congr p (h := fun c => leg p (((c : ℤ) + x ^ 2) * ((c : ℤ) + x ^ 2))) fun c _ =>
      leg_congr p (cg_mul (cg_refl p _) (hcg c)), sum_leg_sq hp h3]
    change (p : ℤ) - 1 = p * 1 - 1; ring

/-- For `0 < x < p`: `#{y < p : y² ≡ x²}`, weighted by `leg(xy)`, is `2`. -/
theorem diag_term (x : ℕ) (hx0 : 0 < x) (hx : x < p) :
    sumZ (fun y => if zmodz p ((x : ℤ) ^ 2 - (y : ℤ) ^ 2) then leg p ((x : ℤ) * y) else 0) p
      = 2 := by
  have h3 := p3 hp h1
  have hodd := prime_odd hp h3
  have hux := not_dvd_of_lt hx0 hx
  have hne : x ≠ p - x := by omega
  rw [sumZ_congr p (h := fun y => (if y = x then (fun _ => (1 : ℤ)) y else 0)
      + (if y = p - x then (fun _ => (1 : ℤ)) y else 0)) fun y hy => ?_]
  · rw [sumZ_add, sumZ_single _ x p hx, sumZ_single _ (p - x) p (by omega)]; rfl
  · beta_reduce
    by_cases hyx : y = x
    · subst hyx
      have hz : zmodz p ((y : ℤ) ^ 2 - (y : ℤ) ^ 2) = true :=
        (zmodz_iff p _).mpr ⟨0, by ring⟩
      rw [hz, if_pos rfl, if_neg hne]
      rw [if_pos rfl, Int.add_zero, show (y : ℤ) * y = (y : ℤ) ^ 2 by ring, leg_sq hp h3 _ hux]
    · by_cases hyp : y = p - x
      · subst hyp
        have hz : zmodz p ((x : ℤ) ^ 2 - ((p - x : ℕ) : ℤ) ^ 2) = true := by
          apply (zmodz_iff p _).mpr
          refine ⟨2 * x - p, ?_⟩
          rw [Nat.cast_sub (by omega)]; ring
        rw [hz, if_neg hyx, if_pos rfl]
        rw [if_pos rfl, Int.zero_add, leg_congr p (v := -1 * (x : ℤ) ^ 2) ⟨x, by rw [Nat.cast_sub (by omega)]; ring⟩,
          leg_mul hp h3, leg_neg_one hp h1, leg_sq hp h3 _ hux]
        rfl
      · rw [if_neg hyx, if_neg hyp]
        cases hz : zmodz p ((x : ℤ) ^ 2 - (y : ℤ) ^ 2)
        · rfl
        · exfalso
          have hd := (zmodz_iff p _).mp hz
          rw [show (x : ℤ) ^ 2 - (y : ℤ) ^ 2 = ((x : ℤ) - y) * ((x : ℤ) + y) by ring] at hd
          rcases zdvd_mul hp _ _ hd with h | h
          · exact hyx (eq_of_dvd_lt hx hy h).symm
          · obtain ⟨k, hk⟩ := h
            rcases Int.lt_or_le k 1 with hk1 | hk1
            · have : k ≤ 0 := by omega
              have := Int.mul_le_mul_of_nonneg_left this (show (0 : ℤ) ≤ p by omega)
              omega
            · rcases Int.lt_or_le k 2 with hk2 | hk2
              · have : k = 1 := by omega
                subst this
                exact hyp (by omega)
              · have := Int.mul_le_mul_of_nonneg_left hk2 (show (0 : ℤ) ≤ p by omega)
                omega

/-- **`Σ_{c<p} φ(c)² = 2p(p − 1)`.** -/
theorem sum_phi_sq : sumZ (fun c => phi p c * phi p c) p = 2 * p * (p - 1) := by
  have h3 := p3 hp h1
  have hp0 : 0 < p := by omega
  -- expand
  have hA : ∀ c : ℕ, phi p c * phi p c = sumZ (fun x => sumZ (fun y =>
      leg p ((x : ℤ) * y) * leg p (((c : ℤ) + (x : ℤ) ^ 2) * ((c : ℤ) + (y : ℤ) ^ 2))) p) p := by
    intro c
    unfold phi
    rw [sumZ_mul_sumZ]
    refine sumZ_congr p fun x _ => sumZ_congr p fun y _ => ?_
    rw [← leg_mul hp h3, ← leg_mul hp h3]
    congr 1; ring
  rw [sumZ_congr p fun c _ => hA c]
  rw [sumZ_swap]
  rw [sumZ_congr p fun x _ => sumZ_swap _ p p]
  have hB : ∀ x y : ℕ, sumZ (fun c => leg p ((x : ℤ) * y)
        * leg p (((c : ℤ) + (x : ℤ) ^ 2) * ((c : ℤ) + (y : ℤ) ^ 2))) p
      = p * (if zmodz p ((x : ℤ) ^ 2 - (y : ℤ) ^ 2) then leg p ((x : ℤ) * y) else 0)
        - leg p x * leg p y := by
    intro x y
    rw [sumZ_mul_left, inner_sum hp h1, leg_mul hp h3]
    cases zmodz p ((x : ℤ) ^ 2 - (y : ℤ) ^ 2)
    · change leg p x * leg p y * (p * 0 - 1) = p * 0 - leg p x * leg p y; ring
    · change leg p x * leg p y * (p * 1 - 1) = p * (leg p x * leg p y) - leg p x * leg p y; ring
  rw [sumZ_congr p fun x _ => sumZ_congr p fun y _ => hB x y]
  rw [sumZ_congr p fun x _ => sumZ_sub _ _ p]
  rw [sumZ_sub, ← sumZ_mul_sumZ, sum_leg hp, Int.mul_zero, Int.sub_zero]
  rw [sumZ_congr p fun x _ => sumZ_mul_left _ _ p, sumZ_mul_left]
  have hT : sumZ (fun x => sumZ (fun y => if zmodz p ((x : ℤ) ^ 2 - (y : ℤ) ^ 2)
      then leg p ((x : ℤ) * y) else 0) p) p = sumZ (fun x => if x = 0 then 0 else 2) p := by
    refine sumZ_congr p fun x hx => ?_
    by_cases h0 : x = 0
    · subst h0
      rw [if_pos rfl]
      rw [sumZ_congr p (h := fun _ => 0) fun y _ => by
        cases zmodz p (((0 : ℕ) : ℤ) ^ 2 - (y : ℤ) ^ 2)
        · rfl
        · exact leg_dvd hp ⟨0, by push_cast; ring⟩]
      exact sumZ_zero p
    · rw [if_neg h0]; exact diag_term hp h1 x (by omega) hx
  rw [hT]
  have e := sumZ_remove (fun _ => (2 : ℤ)) 0 p hp0
  rw [sumZ_const] at e
  beta_reduce at e
  have e2 : sumZ (fun x => if x = 0 then 0 else (2 : ℤ)) p = 2 * ((p : ℤ) - 1) := by
    linear_combination -e
  rw [e2]; ring

end Sum

/-! ## 3. Scaling and the two classes -/

theorem phi_scale {p : ℕ} (hp : IsPrime p) (h3 : 3 ≤ p) (c t : ℤ) (ht : ¬ (p : ℤ) ∣ t) :
    phi p (c * t ^ 2) = leg p t * phi p c := by
  have hp0 : 0 < p := by omega
  obtain ⟨t', ht'⟩ := exists_inv' hp t ht
  let G : ℤ → ℤ := fun z => leg p (z * (z ^ 2 + c * t ^ 2))
  have hG : ∀ z, G z = G (z % p) := fun z =>
    leg_congr p (cg_mul (cg_emod p z) (cg_add (cg_pow (cg_emod p z) 2) (cg_refl p _)))
  have e := sumZ_affine p hp0 G hG t t' 0 ht'
  unfold phi
  rw [← e, ← sumZ_mul_left]
  refine sumZ_congr p fun x _ => ?_
  change leg p ((t * x + 0) * ((t * x + 0) ^ 2 + c * t ^ 2)) = _
  rw [show (t * x + 0) * ((t * x + 0) ^ 2 + c * t ^ 2)
      = t ^ 2 * (t * ((x : ℤ) * ((x : ℤ) ^ 2 + c))) by ring, leg_sq_mul hp h3 _ _ ht,
    leg_mul hp h3]

theorem phi_zero {p : ℕ} (hp : IsPrime p) (h3 : 3 ≤ p) : phi p 0 = 0 := by
  unfold phi
  refine Eq.trans (sumZ_congr p fun x hx => ?_) (sum_leg hp)
  rcases Nat.eq_zero_or_pos x with h0 | h0
  · subst h0
    rw [leg_dvd hp ⟨0, by push_cast; ring⟩, leg_dvd hp ⟨0, by push_cast; ring⟩]
  · rw [show (x : ℤ) * ((x : ℤ) ^ 2 + 0) = (x : ℤ) ^ 2 * x by ring,
      leg_sq_mul hp h3 _ _ (not_dvd_of_lt h0 hx)]

theorem sq_of_leg_one {p : ℕ} (_hp : IsPrime p) (u : ℤ) (h : leg p u = 1) :
    ∃ s : ℤ, (p : ℤ) ∣ s ^ 2 - u := by
  have hs : sqc p u ≠ 0 := by
    intro h0; unfold leg at h; rw [h0] at h; exact absurd h (by decide)
  obtain ⟨s, _, hz⟩ := sumN_witness _ p hs
  exact ⟨s, (zmodz_iff p _).mp hz⟩

theorem leg_ne_zero_dvd {p : ℕ} {s : ℤ} (_hp : IsPrime p) (u : ℤ) (hu : ¬ (p : ℤ) ∣ u)
    (h : (p : ℤ) ∣ s ^ 2 - u) : ¬ (p : ℤ) ∣ s := by
  intro ⟨e, he⟩; apply hu
  obtain ⟨c, hc⟩ := h
  exact ⟨p * e * e - c, by rw [he] at hc; linear_combination -hc⟩

/-- On a residue `c`: `φ(c)² = φ(−1)²`. -/
theorem phi_sq_res {p : ℕ} (hp : IsPrime p) (h1 : p % 4 = 1) (c : ℤ) (hc : ¬ (p : ℤ) ∣ c)
    (hl : leg p c = 1) : phi p c * phi p c = phi p (-1) * phi p (-1) := by
  have h3 := p3 hp h1
  -- `−c` is a residue: `−c ≡ s²`, so `c ≡ (−1) s²`
  have hl' : leg p (-c) = 1 := by
    rw [show -c = -1 * c by ring, leg_mul hp h3, leg_neg_one hp h1, hl]; rfl
  have hnc : ¬ (p : ℤ) ∣ -c := fun h => hc (by rw [← Int.dvd_neg]; exact h)
  obtain ⟨s, hs⟩ := sq_of_leg_one hp (-c) hl'
  have hs0 := leg_ne_zero_dvd hp (-c) hnc hs
  rw [phi_congr p (c' := -1 * s ^ 2) (by obtain ⟨k, hk⟩ := hs; exact ⟨k, by linear_combination hk⟩),
    phi_scale hp h3 _ _ hs0]
  rcases leg_unit hp h3 s hs0 with h | h <;> rw [h] <;> ring

/-- On a non-residue `c`: `φ(c)² = φ(n)²` for any fixed non-residue `n`. -/
theorem phi_sq_non {p : ℕ} (hp : IsPrime p) (h3 : 3 ≤ p) (n : ℕ) (hn0 : 0 < n) (hn : n < p)
    (hln : leg p n = -1) (c : ℤ) (_hc : ¬ (p : ℤ) ∣ c) (hl : leg p c = -1) :
    phi p c * phi p c = phi p n * phi p n := by
  have hp0 : 0 < p := by omega
  have hnd := not_dvd_of_lt hn0 hn
  have hinv := invp_mul hp n hnd
  have hli : leg p (invp p n) = -1 := by
    have e : leg p ((n : ℤ) * invp p n) = 1 := by
      rw [leg_congr p (v := 1) hinv, leg_one hp h3]
    rw [leg_mul hp h3, hln] at e
    omega
  have hq : leg p (c * invp p n) = 1 := by rw [leg_mul hp h3, hl, hli]; rfl
  have hqd : ¬ (p : ℤ) ∣ c * invp p n := by
    intro h; rw [leg_dvd hp h] at hq; exact absurd hq (by decide)
  obtain ⟨s, hs⟩ := sq_of_leg_one hp _ hq
  have hs0 := leg_ne_zero_dvd hp _ hqd hs
  -- `c ≡ n s²`
  have hcn : (p : ℤ) ∣ c - (n : ℤ) * s ^ 2 := by
    obtain ⟨a, ha⟩ := hs
    obtain ⟨b, hb⟩ := hinv
    exact ⟨-(c * b) - n * a, by linear_combination (-c) * hb - (n : ℤ) * ha⟩
  rw [phi_congr p hcn, phi_scale hp h3 _ _ hs0]
  rcases leg_unit hp h3 s hs0 with h | h <;> rw [h] <;> ring

theorem sumZ_witness (P : ℕ → Bool) : ∀ m, sumZ (fun c => if P c then 1 else 0) m ≠ 0 →
    ∃ c, c < m ∧ P c = true
  | 0, h => absurd rfl h
  | m + 1, h => by
    rw [sumZ_succ] at h
    cases hm : P m
    · rw [hm] at h
      obtain ⟨c, hc, hP⟩ := sumZ_witness P m (by intro h'; apply h; rw [h']; rfl)
      exact ⟨c, by omega, hP⟩
    · exact ⟨m, by omega, hm⟩

/-- **Jacobsthal's identity**: `a_p² + B² = 4p` for `y² = x³ − x`, `p ≡ 1 (mod 4)`. -/
theorem jacobsthal {p : ℕ} (hp : IsPrime p) (h1 : p % 4 = 1) :
    ∃ B : ℤ, apZ W32 p * apZ W32 p + B * B = 4 * p := by
  have h3 := p3 hp h1
  have hp0 : 0 < p := by omega
  -- class indicators
  let R : ℕ → Bool := fun c => sqc p (c : ℤ) == 2
  let Nn : ℕ → Bool := fun c => sqc p (c : ℤ) == 0
  have hcls : ∀ c, c < p → 0 < c → (R c = true ∧ Nn c = false ∧ leg p c = 1)
      ∨ (R c = false ∧ Nn c = true ∧ leg p c = -1) := by
    intro c hc h0
    rcases sqc_unit hp h3 c (not_dvd_of_lt h0 hc) with h | h
    · right
      refine ⟨?_, ?_, ?_⟩
      · change (sqc p (c : ℤ) == 2) = false; rw [h]; rfl
      · change (sqc p (c : ℤ) == 0) = true; rw [h]; rfl
      · unfold leg; rw [h]; rfl
    · left
      refine ⟨?_, ?_, ?_⟩
      · change (sqc p (c : ℤ) == 2) = true; rw [h]; rfl
      · change (sqc p (c : ℤ) == 0) = false; rw [h]; rfl
      · unfold leg; rw [h]; rfl
  have hR0 : R 0 = false := by
    change (sqc p ((0 : ℕ) : ℤ) == 2) = false
    rw [show ((0 : ℕ) : ℤ) = 0 by rfl, sqc_zero hp]; rfl
  have hN0 : Nn 0 = false := by
    change (sqc p ((0 : ℕ) : ℤ) == 0) = false
    rw [show ((0 : ℕ) : ℤ) = 0 by rfl, sqc_zero hp]; rfl
  let Q := sumZ (fun c => if R c then 1 else 0) p
  let N := sumZ (fun c => if Nn c then 1 else 0) p
  -- `p = 1 + 2Q` and `p = 1 + Q + N`
  have hQ : (p : ℤ) = 1 + 2 * Q := by
    have e := sumZ_cast (fun c => sqc p (c : ℤ)) p
    rw [sqc_sum hp0] at e
    rw [← e, sumZ_remove _ 0 p hp0]
    change _ = 1 + 2 * sumZ (fun c => if R c then 1 else 0) p
    rw [← sumZ_mul_left, show ((sqc p ((0 : ℕ) : ℤ) : ℕ) : ℤ) = 1 by
      rw [show ((0 : ℕ) : ℤ) = 0 by rfl, sqc_zero hp]; rfl]
    rw [sumZ_remove (fun c => 2 * if R c then (1 : ℤ) else 0) 0 p hp0, hR0]
    change _ = 1 + (_ + 2 * 0)
    rw [Int.mul_zero, Int.add_zero, Int.add_comm]
    congr 1
    refine sumZ_congr p fun c hc => ?_
    by_cases h0 : c = 0
    · rw [if_pos h0, if_pos h0]
    · rw [if_neg h0, if_neg h0]
      rcases hcls c hc (by omega) with ⟨hr, _, hl⟩ | ⟨hr, _, hl⟩
      · rw [hr]; unfold leg at hl; change _ = 2 * 1; omega
      · rw [hr]; unfold leg at hl; change _ = 2 * 0; omega
  have hQN : (p : ℤ) = 1 + Q + N := by
    have e := sumZ_const (1 : ℤ) p
    rw [Int.mul_one] at e
    rw [← e, sumZ_remove _ 0 p hp0]
    change _ = 1 + sumZ (fun c => if R c then 1 else 0) p + sumZ (fun c => if Nn c then 1 else 0) p
    rw [Int.add_assoc, ← sumZ_add, sumZ_remove (fun c => (if R c then (1 : ℤ) else 0) + if Nn c then 1 else 0)
      0 p hp0, hR0, hN0]
    change _ = 1 + (_ + (0 + 0))
    rw [Int.add_zero, Int.add_zero, Int.add_comm]
    congr 1
    refine sumZ_congr p fun c hc => ?_
    by_cases h0 : c = 0
    · rw [if_pos h0, if_pos h0]
    · rw [if_neg h0, if_neg h0]
      rcases hcls c hc (by omega) with ⟨hr, hnn, _⟩ | ⟨hr, hnn, _⟩
      · rw [hr, hnn]; rfl
      · rw [hr, hnn]; rfl
  -- a non-residue exists
  have hNpos : N ≠ 0 := by omega
  obtain ⟨n, hn, hNn⟩ := sumZ_witness Nn p hNpos
  have hn0 : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; rw [hN0] at hNn; exact absurd hNn (by decide)
    · exact h
  have hln : leg p n = -1 := by
    rcases hcls n hn hn0 with ⟨_, h, _⟩ | ⟨_, _, h⟩
    · rw [h] at hNn; exact absurd hNn (by decide)
    · exact h
  refine ⟨phi p n, ?_⟩
  -- `Σ φ(c)² = Q φ(−1)² + N φ(n)²`
  have hsplit : sumZ (fun c => phi p c * phi p c) p
      = Q * (phi p (-1) * phi p (-1)) + N * (phi p n * phi p n) := by
    change _ = sumZ (fun c => if R c then 1 else 0) p * _
      + sumZ (fun c => if Nn c then 1 else 0) p * _
    rw [← sumZ_mul_right, ← sumZ_mul_right, ← sumZ_add]
    refine sumZ_congr p fun c hc => ?_
    rcases Nat.eq_zero_or_pos c with h0 | h0
    · subst h0
      rw [hR0, hN0, show ((0 : ℕ) : ℤ) = 0 by rfl, phi_zero hp h3]
      simp only [Bool.false_eq_true, ↓reduceIte]; ring
    · rcases hcls c hc h0 with ⟨hr, hnn, hl⟩ | ⟨hr, hnn, hl⟩
      · rw [hr, hnn, phi_sq_res hp h1 c (not_dvd_of_lt h0 hc) hl]
        simp only [Bool.false_eq_true, ↓reduceIte]; ring
      · rw [hr, hnn, phi_sq_non hp h3 n hn0 hn hln c (not_dvd_of_lt h0 hc) hl]
        simp only [Bool.false_eq_true, ↓reduceIte]; ring
  have hsum := sum_phi_sq hp h1
  rw [hsplit] at hsum
  have hNQ : N = Q := by omega
  rw [hNQ] at hsum
  rw [ap_eq_phi hp]
  -- `Q (φ(−1)² + φ(n)²) = 2p (p − 1) = 4pQ`
  have hQ0 : Q ≠ 0 := by omega
  have e : Q * (phi p (-1) * phi p (-1) + phi p n * phi p n) = Q * (4 * p) := by
    have : 2 * (p : ℤ) * (p - 1) = Q * (4 * p) := by rw [hQ]; ring
    linear_combination hsum + this
  have := Int.eq_of_mul_eq_mul_left hQ0 e
  linear_combination this

end TDLean.Millennium.BSD.CF
