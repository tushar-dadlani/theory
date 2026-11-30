import TDLean.Millennium.BSDGauss

/-!
# BSD-3 toolkit: integer sums over `[0, n)`, bijections, involutions, inverses mod `p`

Choice-free infrastructure for the general proof of Gauss's formula (`BSDGaussMain.lean`).

* `sumZ g n = Σ_{y<n} g y` over `ℤ`, with the usual lemmas.
* `sumZ_perm`: a sum is invariant under a bijection of `[0, n)` given with its inverse.
* `sumZ_inv_split`: for an involution `ι` of `[0, n)` preserving `g`,
  `Σ g = 2 Σ_{x < ι x} g x + Σ_{x = ι x} g x` (orbits of size two and fixed points).
* `invp p x = x^{p−2} mod p`: the inverse mod a prime (`invp_mul`), an involution of `[0, p)`.
* `sumZ_affine`: `Σ_{y<p} G(cy + d) = Σ_{y<p} G(y)` for `p`-periodic `G` and `c` invertible.
-/

namespace TDLean.Millennium.BSD.CF

open TDLean.Factor.EuclidLoop (IsPrime)

/-! ## 1. Integer sums -/

/-- `Σ_{y<m} g y` over `ℤ`. -/
def sumZ (g : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | m + 1 => sumZ g m + g m

theorem sumZ_succ (g : ℕ → ℤ) (m : ℕ) : sumZ g (m + 1) = sumZ g m + g m := rfl

theorem sumZ_congr {g h : ℕ → ℤ} : ∀ m, (∀ y, y < m → g y = h y) → sumZ g m = sumZ h m
  | 0, _ => rfl
  | m + 1, H => by
    rw [sumZ_succ, sumZ_succ, sumZ_congr m (fun y hy => H y (by omega)), H m (by omega)]

theorem sumZ_add (g h : ℕ → ℤ) : ∀ m, sumZ (fun y => g y + h y) m = sumZ g m + sumZ h m
  | 0 => rfl
  | m + 1 => by rw [sumZ_succ, sumZ_succ, sumZ_succ, sumZ_add g h m]; ring

theorem sumZ_sub (g h : ℕ → ℤ) : ∀ m, sumZ (fun y => g y - h y) m = sumZ g m - sumZ h m
  | 0 => rfl
  | m + 1 => by rw [sumZ_succ, sumZ_succ, sumZ_succ, sumZ_sub g h m]; ring

theorem sumZ_mul_left (c : ℤ) (g : ℕ → ℤ) : ∀ m, sumZ (fun y => c * g y) m = c * sumZ g m
  | 0 => by change (0 : ℤ) = c * 0; rw [Int.mul_zero]
  | m + 1 => by rw [sumZ_succ, sumZ_succ, sumZ_mul_left c g m]; ring

theorem sumZ_mul_right (c : ℤ) (g : ℕ → ℤ) (m : ℕ) :
    sumZ (fun y => g y * c) m = sumZ g m * c := by
  rw [Int.mul_comm, ← sumZ_mul_left]
  exact sumZ_congr m fun y _ => Int.mul_comm _ _

theorem sumZ_const (c : ℤ) : ∀ m, sumZ (fun _ => c) m = (m : ℤ) * c
  | 0 => by change (0 : ℤ) = ((0 : ℕ) : ℤ) * c; rw [Int.natCast_zero, Int.zero_mul]
  | m + 1 => by rw [sumZ_succ, sumZ_const c m]; push_cast; ring

theorem sumZ_zero (m : ℕ) : sumZ (fun _ => 0) m = 0 := by
  rw [sumZ_const, Int.mul_zero]

theorem sumZ_swap (F : ℕ → ℕ → ℤ) (n : ℕ) : ∀ m,
    sumZ (fun y => sumZ (fun z => F y z) n) m = sumZ (fun z => sumZ (fun y => F y z) m) n
  | 0 => (sumZ_zero n).symm
  | m + 1 => by
    rw [sumZ_succ, sumZ_swap F n m, ← sumZ_add]
    rfl

theorem sumZ_single (h : ℕ → ℤ) (t : ℕ) : ∀ m, t < m →
    sumZ (fun z => if z = t then h z else 0) m = h t
  | 0, ht => absurd ht (Nat.not_lt_zero _)
  | m + 1, ht => by
    rw [sumZ_succ]
    by_cases hm : m = t
    · subst hm
      rw [if_pos rfl, sumZ_congr m (h := fun _ => 0) (fun y hy => if_neg (by omega)),
        sumZ_zero, Int.zero_add]
    · rw [if_neg hm, sumZ_single h t m (by omega), Int.add_zero]

theorem sumZ_cast (g : ℕ → ℕ) : ∀ m, sumZ (fun y => (g y : ℤ)) m = (sumN g m : ℤ)
  | 0 => rfl
  | m + 1 => by
    rw [sumZ_succ, sumZ_cast g m]
    change _ = ((sumN g m + g m : ℕ) : ℤ)
    push_cast; rfl

/-- Split off the last term range: `Σ_{y<m} = Σ_{y<m} [y ≠ t] + g t`. -/
theorem sumZ_remove (g : ℕ → ℤ) (t m : ℕ) (ht : t < m) :
    sumZ g m = sumZ (fun y => if y = t then 0 else g y) m + g t := by
  rw [← sumZ_single g t m ht, ← sumZ_add]
  refine sumZ_congr m fun y _ => ?_
  by_cases h : y = t
  · rw [if_pos h, if_pos h, Int.zero_add]
  · rw [if_neg h, if_neg h, Int.add_zero]

/-! ## 2. Bijections and involutions -/

/-- **A sum is invariant under a bijection of `[0, n)`** (given with its inverse). -/
theorem sumZ_perm (n : ℕ) (g : ℕ → ℤ) (τ σ : ℕ → ℕ) (hτ : ∀ y, y < n → τ y < n)
    (hσ : ∀ z, z < n → σ z < n) (key : ∀ y z, y < n → z < n → (τ y = z ↔ y = σ z)) :
    sumZ (fun y => g (τ y)) n = sumZ g n := by
  calc sumZ (fun y => g (τ y)) n
      = sumZ (fun y => sumZ (fun z => if z = τ y then g z else 0) n) n :=
        sumZ_congr n fun y hy => (sumZ_single g (τ y) n (hτ y hy)).symm
    _ = sumZ (fun z => sumZ (fun y => if z = τ y then g z else 0) n) n := sumZ_swap _ n n
    _ = sumZ g n := by
        refine sumZ_congr n fun z hz => ?_
        rw [sumZ_congr n (h := fun y => if y = σ z then (fun _ => g z) y else 0) fun y hy => ?_]
        · exact sumZ_single (fun _ => g z) (σ z) n (hσ z hz)
        · change (if z = τ y then g z else 0) = (if y = σ z then g z else 0)
          by_cases h : y = σ z
          · rw [if_pos h, if_pos ((key y z hy hz).mpr h).symm]
          · rw [if_neg h, if_neg (fun h' => h ((key y z hy hz).mp h'.symm))]

/-- **Orbits of an involution**: `Σ g = 2 Σ_{x < ι x} g x + Σ_{x = ι x} g x`. -/
theorem sumZ_inv_split (n : ℕ) (g : ℕ → ℤ) (ι : ℕ → ℕ) (hι : ∀ x, x < n → ι x < n)
    (hinv : ∀ x, x < n → ι (ι x) = x) (hg : ∀ x, x < n → g (ι x) = g x) :
    sumZ g n = 2 * sumZ (fun x => if x < ι x then g x else 0) n
      + sumZ (fun x => if x = ι x then g x else 0) n := by
  have hB : sumZ (fun x => if ι x < x then g x else 0) n
      = sumZ (fun x => if x < ι x then g x else 0) n := by
    rw [← sumZ_perm n (fun x => if x < ι x then g x else 0) ι ι hι hι (fun y z hy hz => by
      constructor
      · intro h; rw [← h, hinv y hy]
      · intro h; rw [h, hinv z hz])]
    refine sumZ_congr n fun x hx => ?_
    change _ = if ι x < ι (ι x) then g (ι x) else 0
    rw [hinv x hx, hg x hx]
  rw [show (2 : ℤ) * sumZ (fun x => if x < ι x then g x else 0) n
      = sumZ (fun x => if x < ι x then g x else 0) n
        + sumZ (fun x => if ι x < x then g x else 0) n by rw [hB]; ring,
    ← sumZ_add, ← sumZ_add]
  refine sumZ_congr n fun x _ => ?_
  rcases Nat.lt_trichotomy x (ι x) with h | h | h
  · rw [if_pos h, if_neg (by omega), if_neg (by omega)]; ring
  · rw [if_neg (by omega), if_neg (by omega), if_pos h]; ring
  · rw [if_neg (by omega), if_pos h, if_neg (by omega)]; ring

/-! ## 3. Residues and inverses mod `p` -/

theorem eq_of_dvd_lt {p a b : ℕ} (ha : a < p) (hb : b < p) (h : (p : ℤ) ∣ (a : ℤ) - b) :
    a = b := by
  obtain ⟨k, hk⟩ := h
  rcases Int.lt_or_le k 0 with h1 | h1
  · have : k ≤ -1 := by omega
    have := Int.mul_le_mul_of_nonneg_left this (show (0 : ℤ) ≤ p by omega)
    omega
  · rcases Int.lt_or_le k 1 with h2 | h2
    · have : k = 0 := by omega
      subst this; omega
    · have := Int.mul_le_mul_of_nonneg_left h2 (show (0 : ℤ) ≤ p by omega)
      omega

/-- The inverse mod `p`: `x^{p−2} mod p`. -/
def invp (p : ℕ) (x : ℕ) : ℕ := x ^ (p - 2) % p

theorem invp_lt {p : ℕ} (hp0 : 0 < p) (x : ℕ) : invp p x < p := Nat.mod_lt _ hp0

theorem cast_nat_mod (a p : ℕ) : ∃ q : ℤ, ((a % p : ℕ) : ℤ) = (a : ℤ) - p * q := by
  refine ⟨((a / p : ℕ) : ℤ), ?_⟩
  have h := Nat.mod_add_div a p
  have h' := congrArg (fun n : ℕ => (n : ℤ)) h
  simp only [Nat.cast_add, Nat.cast_mul] at h'
  linear_combination h'

/-- `p ∤ x ⇒ p ∣ x^{p−1} − 1`. -/
theorem flt_unit {p : ℕ} (hp : IsPrime p) (x : ℤ) (hx : ¬ (p : ℤ) ∣ x) :
    (p : ℤ) ∣ x ^ (p - 1) - 1 := by
  have h := flt hp x
  have e : x ^ p - x = x * (x ^ (p - 1) - 1) := by
    obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := hp.1; omega⟩
    rw [hq, Nat.add_sub_cancel]; ring
  rw [e] at h
  rcases zdvd_mul hp _ _ h with h | h
  · exact absurd h hx
  · exact h

/-- **`x · invp x ≡ 1 (mod p)`** for `p ∤ x`. -/
theorem invp_mul {p : ℕ} (hp : IsPrime p) (x : ℕ) (hx : ¬ (p : ℤ) ∣ (x : ℤ)) :
    (p : ℤ) ∣ (x : ℤ) * (invp p x : ℤ) - 1 := by
  obtain ⟨q, hq⟩ := cast_nat_mod (x ^ (p - 2)) p
  unfold invp
  rw [hq]
  obtain ⟨c, hc⟩ := flt_unit hp (x : ℤ) hx
  have e : (x : ℤ) ^ (p - 1) = (x : ℤ) * (x : ℤ) ^ (p - 2) := by
    obtain ⟨r, hr⟩ : ∃ r, p = r + 2 := ⟨p - 2, by have := hp.1; omega⟩
    rw [hr, show r + 2 - 1 = r + 1 by omega, Nat.add_sub_cancel]; ring
  rw [e] at hc
  push_cast
  exact ⟨c - x * q, by linear_combination hc⟩

theorem invp_zero {p : ℕ} (h3 : 3 ≤ p) : invp p 0 = 0 := by
  unfold invp
  rw [Nat.zero_pow (by omega), Nat.zero_mod]

theorem not_dvd_of_lt {p x : ℕ} (h0 : 0 < x) (hx : x < p) : ¬ (p : ℤ) ∣ (x : ℤ) := by
  intro ⟨k, hk⟩
  rcases Int.lt_or_le k 1 with h | h
  · have : k ≤ 0 := by omega
    have := Int.mul_le_mul_of_nonneg_left this (show (0 : ℤ) ≤ p by omega)
    omega
  · have := Int.mul_le_mul_of_nonneg_left h (show (0 : ℤ) ≤ p by omega)
    omega

theorem invp_pos {p : ℕ} (hp : IsPrime p) (h3 : 3 ≤ p) {x : ℕ} (h0 : 0 < x) (hx : x < p) : 0 < invp p x := by
  rcases Nat.eq_zero_or_pos (invp p x) with h | h
  · exfalso
    have := invp_mul hp x (not_dvd_of_lt h0 hx)
    rw [h] at this
    exact not_dvd_small (p := p) (n := 1) h3 (by decide) (by decide)
      (by obtain ⟨c, hc⟩ := this; exact ⟨-c, by push_cast at hc; linear_combination -hc⟩)
  · exact h

/-- Inverses are unique mod `p`. -/
theorem inv_unique {p : ℕ} {x y z : ℤ} (hy : (p : ℤ) ∣ x * y - 1)
    (hz : (p : ℤ) ∣ x * z - 1) : (p : ℤ) ∣ y - z := by
  obtain ⟨a, ha⟩ := hy
  obtain ⟨b, hb⟩ := hz
  -- y - z = y (1 - x z) - z (1 - x y)
  exact ⟨z * a - y * b, by linear_combination z * ha - y * hb⟩

/-- `invp` is an involution of `[0, p)`. -/
theorem invp_invp {p : ℕ} (hp : IsPrime p) (h3 : 3 ≤ p) {x : ℕ} (hx : x < p) :
    invp p (invp p x) = x := by
  have hp0 : 0 < p := by omega
  rcases Nat.eq_zero_or_pos x with h0 | h0
  · subst h0; rw [invp_zero h3, invp_zero h3]
  · have hi := invp_pos hp h3 h0 hx
    have h1 := invp_mul hp x (not_dvd_of_lt h0 hx)
    have h2 := invp_mul hp (invp p x) (not_dvd_of_lt hi (invp_lt hp0 x))
    -- both `x` and `invp (invp x)` invert `invp x`
    have h1' : (p : ℤ) ∣ (invp p x : ℤ) * x - 1 := by rw [Int.mul_comm]; exact h1
    exact eq_of_dvd_lt (invp_lt hp0 _) hx (inv_unique h2 h1')

/-- **Affine reindexing** of an integer sum mod `p`. -/
theorem sumZ_affine (p : ℕ) (hp : 0 < p) (G : ℤ → ℤ) (hG : ∀ z, G z = G (z % p)) (c c' d : ℤ)
    (hcc : (c * c') % p = 1) :
    sumZ (fun y => G (c * y + d)) p = sumZ (fun y => G y) p := by
  have hp' : (0 : ℤ) < p := by omega
  obtain ⟨t, ht⟩ : ∃ t : ℤ, c * c' = 1 + p * t :=
    ⟨c * c' / p, by have := Int.emod_add_mul_ediv (c * c') p; linear_combination -this + hcc⟩
  have cast_mod : ∀ u : ℤ, (((u % p).toNat : ℕ) : ℤ) = u % p :=
    fun u => Int.toNat_of_nonneg (Int.emod_nonneg u (by omega))
  have lt_mod : ∀ u : ℤ, (u % p).toNat < p := fun u => toNat_emod_lt hp u
  have e : sumZ (fun y => G (c * y + d)) p
      = sumZ (fun y => (fun z : ℕ => G z) (((c * y + d) % p).toNat)) p :=
    sumZ_congr p fun y _ => by
      change G _ = G _
      rw [cast_mod, ← hG]
  rw [e, sumZ_perm p (fun z : ℕ => G z) (fun y => ((c * y + d) % p).toNat)
    (fun z => ((c' * (z - d)) % p).toNat) (fun y _ => lt_mod _) (fun z _ => lt_mod _)]
  intro y z hy hz
  have e1 : ((c * y + d) % p).toNat = z ↔ (c * y + d) % p = (z : ℤ) := by
    constructor
    · intro h; rw [← cast_mod]; exact congrArg (fun n : ℕ => (n : ℤ)) h
    · intro h; apply Int.ofNat.inj
      change (((c * y + d) % p).toNat : ℤ) = (z : ℤ); rw [cast_mod, h]
  have e2 : y = ((c' * (z - d)) % p).toNat ↔ (c' * (z - d)) % p = (y : ℤ) := by
    constructor
    · intro h; rw [← cast_mod]; exact congrArg _ h.symm
    · intro h; apply Int.ofNat.inj
      change (y : ℤ) = ((((c' * (z - d)) % p).toNat : ℕ) : ℤ); rw [cast_mod, h]
  rw [e1, e2, emod_eq_iff p _ _ (by omega) (by omega),
    emod_eq_iff p _ _ (by omega) (by omega)]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨-(c' * k) + t * y, by linear_combination (-c') * hk + y * ht⟩
  · rintro ⟨k, hk⟩
    exact ⟨-(c * k) + t * (z - d), by linear_combination (-c) * hk + (z - d) * ht⟩

end TDLean.Millennium.BSD.CF
