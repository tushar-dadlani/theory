import TDLean.Millennium.BSDnGenocchi

/-!
# Genocchi for `2p`: `y² = x³ − (2p)²x` has rank `0` for every prime `p ≡ 5 (mod 8)`, choice-free

For a prime `p ≡ 5 (mod 8)` the only rational points of `E_{2p} : y² = x³ − (2p)²x` are the 2-torsion
points (`2p` is not a congruent number, Genocchi 1855). Projectively, on integers:

**`curve_points2P`**: `Y²Z = X³ − (2p)²XZ²` with `Z ≠ 0` forces `Y = 0` and `X ∈ {0, 2pZ, −2pZ}`.

Route (the descent of `BSDpGenocchi`, now for an even area, generic in an odd `k` with `n = 2k`):

* a point with `Y ≠ 0` gives an integer right triangle with `ab = 2·(2k)·(ZY)²` (`curve_Y_zeroE`);
* **`triE`**: given the primitive case, no integer right triangle `a² + b² = c²` has
  `ab e² = 2·(2k) r²`, `r, e > 0` (strong induction on `c`). Reducing `r/e` leaves `e² ∣ 4k`, so `e = 1`
  or `e = 2` (`sq_dvd_fourE`); `e = 2` makes both legs odd. A primitive triangle
  `(m² − n², 2mn, m² + n²)` has four pairwise coprime factors `u = m − n`, `v = m + n`, `m`, `n` with
  `uvmn = 2k r²` (`factorsE`).
* **`prim2P`** (`k = p`): exactly one of `m, n` is even.
  - `m = 2m'`: `u, v` are odd and each `□` or `p□`, so `≡ 1 (mod 4)`, but `u + v = 4m'`;
  - `n = 2n'`, `p ∣ u` or `p ∣ v`: `u + v = 2m` fails mod 8 (`1 + 5 ≢ 2`);
  - `n = 2n'`, `m = pA²`: `C² + D² = 2pA² ≡ 10 (mod 16)` forces `C² ≢ D² (mod 16)`, so
    `4n' = C² − D² ≡ 8 (mod 16)`, but `n' = B²`;
  - `n = 2pB²`: `C = D + 2t` gives the smaller triangle `(D + t)² + t² = A²` with
    `(D + t) t · 2² = 2·(2p)·B²` (`descentE`).

Tier `[propext, Quot.sound]`, on integers only.
-/

namespace TDLean.Millennium.BSD.CF

open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Factor.Pure (euclid_lemma)

/-! ## 1. Residues -/

/-- `s·A² mod 8` for odd `s`. -/
theorem smod8E (s A : ℕ) :
    s * A ^ 2 % 8 = 0 ∨ s * A ^ 2 % 8 = (s % 8) % 8 ∨ s * A ^ 2 % 8 = (s % 8 * 4) % 8 := by
  rw [Nat.mul_mod]
  rcases sq_mod8P A with h | h | h <;> rw [h]
  · exact Or.inl (by rw [Nat.mul_zero])
  · exact Or.inr (Or.inl (by rw [Nat.mul_one]))
  · exact Or.inr (Or.inr rfl)

theorem oddsq16_aux : ∀ r, r < 16 → r % 2 = 1 → r ^ 2 % 16 = 1 ∨ r ^ 2 % 16 = 9 := by decide

/-- An odd square is `1` or `9 (mod 16)`. -/
theorem osq16E {D : ℕ} (h : D % 2 = 1) : D ^ 2 % 16 = 1 ∨ D ^ 2 % 16 = 9 := by
  rw [Nat.pow_mod]
  exact oddsq16_aux (D % 16) (Nat.mod_lt _ (by decide)) (by omega)

theorem sq_odd_ofE {D : ℕ} (h : D ^ 2 % 2 = 1) : D % 2 = 1 := by
  rw [sq_parP] at h; exact h

/-- An odd number `s·D²` with `s ≡ 1 (mod 4)` is `≡ 1 (mod 4)`. -/
theorem mod4E {s D x : ℕ} (hs : s % 4 = 1) (hx : x = s * D ^ 2) (hodd : x % 2 = 1) : x % 4 = 1 := by
  have k := sq_mod8P D
  have e1 : (s * D ^ 2) % 4 = ((s % 4) * (D ^ 2 % 4)) % 4 := Nat.mul_mod _ _ _
  rw [hs, Nat.one_mul] at e1
  subst hx
  generalize D ^ 2 = Y at *
  generalize s * Y = Z at *
  omega

theorem mod4sqE {D x : ℕ} (hx : x = D ^ 2) (hodd : x % 2 = 1) : x % 4 = 1 :=
  mod4E (s := 1) rfl (by rw [hx, Nat.one_mul]) hodd

/-! ## 2. The factors of a primitive triangle with even area index -/

/-- **The four factors**: a primitive triangle `a² + (2w)² = c²` with `a · 2w = 2·(2k)·r²` has
`u = m − n` odd, `v = m + n = 2n + u`, `m = n + u`, `n > 0` pairwise coprime with `uvmn = 2k r²`. -/
theorem factorsE {k c a w r : ℕ} (hk : 0 < k) (h : a ^ 2 + (2 * w) ^ 2 = c ^ 2)
    (hcop : Nat.Coprime a (2 * w)) (hab : a * (2 * w) = 2 * (2 * k) * r ^ 2) (hr : 0 < r) :
    ∃ n u v : ℕ, 0 < n ∧ u % 2 = 1 ∧ 2 * n + u = v ∧ u * v * (n + u) * n = 2 * k * r ^ 2 ∧
      Nat.Coprime u v ∧ Nat.Coprime u (n + u) ∧ Nat.Coprime u n ∧ Nat.Coprime v (n + u) ∧
      Nat.Coprime v n ∧ Nat.Coprime (n + u) n ∧ c = (n + u) ^ 2 + n ^ 2 := by
  have hpos : 0 < 2 * (2 * k) * r ^ 2 :=
    Nat.mul_pos (Nat.mul_pos (by decide) (Nat.mul_pos (by decide) hk)) (Nat.pow_pos hr)
  have hw : 0 < w := by
    rcases Nat.eq_zero_or_pos w with h0 | h0
    · subst h0; simp only [Nat.mul_zero] at hab; omega
    · exact h0
  have ha : 0 < a := by
    rcases Nat.eq_zero_or_pos a with h0 | h0
    · subst h0; rw [Nat.zero_mul] at hab; omega
    · exact h0
  obtain ⟨m, n, hmn, han, hwmn, hc⟩ := pyth_param h hcop hw
  have hmn0 : 0 < m * n := by rw [← hwmn]; exact hw
  have hn0 : 0 < n := Nat.pos_of_mul_pos_left hmn0
  have hnm : n < m := sq_lt_sq' (by omega)
  obtain ⟨u, rfl⟩ : ∃ u, m = n + u := ⟨m - n, by omega⟩
  have hau : a = u * (2 * n + u) := by
    have e : n ^ 2 + a = n ^ 2 + u * (2 * n + u) := by
      rw [Nat.add_comm, han]; ring
    exact Nat.add_left_cancel e
  generalize hv : 2 * n + u = v at hau
  have hprod : u * v * (n + u) * n = 2 * k * r ^ 2 := by
    have e : 2 * (u * v * (n + u) * n) = 2 * (2 * k * r ^ 2) := by
      rw [show 2 * (2 * k * r ^ 2) = 2 * (2 * k) * r ^ 2 by ring, ← hab, hau, hwmn]; ring
    exact Nat.eq_of_mul_eq_mul_left (by decide) e
  have hodd_a : a % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one a with h0 | h0
    · exfalso
      have h2 : 2 ∣ Nat.gcd a (2 * w) := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h0) ⟨w, rfl⟩
      rw [Nat.Coprime.gcd_eq_one hcop] at h2; omega
    · exact h0
  have hu2 : u % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one u with h0 | h0
    · exfalso
      obtain ⟨k, hk⟩ : ∃ k, u = 2 * k := ⟨u / 2, by omega⟩
      rw [hau, ← hv, hk, show 2 * k * (2 * n + 2 * k) = 2 * (k * (2 * n + 2 * k)) by ring] at hodd_a
      omega
    · exact h0
  have hcopL : ∀ x y : ℕ, x ∣ a → y ∣ 2 * w → Nat.Coprime x y := fun x y hx hy =>
    Nat.Coprime.coprime_dvd_left hx (Nat.Coprime.coprime_dvd_right hy hcop)
  have du : u ∣ a := ⟨v, hau⟩
  have dv : v ∣ a := ⟨u, by rw [hau, Nat.mul_comm]⟩
  have dm : (n + u) ∣ 2 * w := ⟨2 * n, by rw [hwmn]; ring⟩
  have dn : n ∣ 2 * w := ⟨2 * (n + u), by rw [hwmn]; ring⟩
  have cuv : Nat.Coprime u v := by
    change Nat.gcd u v = 1
    have g1 : Nat.gcd u v ∣ u := Nat.gcd_dvd_left u v
    have g2 : Nat.gcd u v ∣ v := Nat.gcd_dvd_right u v
    generalize Nat.gcd u v = g at g1 g2 ⊢
    have g3 : g ∣ 2 * n := by
      rw [← hv, Nat.add_comm] at g2
      exact (Nat.dvd_add_right g1).mp g2
    have g4 : g ∣ 2 * w := Nat.dvd_trans g3 ⟨n + u, by rw [hwmn]; ring⟩
    have := Nat.dvd_gcd (Nat.dvd_trans g1 du) g4
    rw [Nat.Coprime.gcd_eq_one hcop] at this
    exact Nat.eq_one_of_dvd_one this
  exact ⟨n, u, v, hn0, hu2, hv, hprod, cuv, hcopL _ _ du dm, hcopL _ _ du dn, hcopL _ _ dv dm,
    hcopL _ _ dv dn, hmn, hc⟩

/-! ## 3. The descent step -/

/-- **The descent**: `n = 2kB²`, `m = n + u = A²`, `u = D²`, `v = 2n + u = C²` give the triangle
`(D + t)² + t² = A²` with `(D + t) t · 2² = 2·(2k)·B²`, and `A < c = m² + n²`. -/
theorem descentE {k c n u v A B C D : ℕ} (hc : c = (n + u) ^ 2 + n ^ 2) (hv : 2 * n + u = v)
    (hn0 : 0 < n) (hu : u = D ^ 2) (hvC : v = C ^ 2) (hm : n + u = A ^ 2) (hnB : n = 2 * (k * B ^ 2)) :
    ∃ s t : ℕ, s ^ 2 + t ^ 2 = A ^ 2 ∧ s * t * 2 ^ 2 = 2 * (2 * k) * B ^ 2 ∧ 0 < B ∧ A < c := by
  have hB : 0 < B := by
    rcases Nat.eq_zero_or_pos B with h0 | h0
    · subst h0; rw [show k * 0 ^ 2 = 0 by ring] at hnB; omega
    · exact h0
  have hCD : D ^ 2 + 2 * n = C ^ 2 := by rw [← hu, ← hvC, ← hv]; ring
  have hDC : D < C := sq_lt_sq' (by omega)
  obtain ⟨j, hj⟩ : ∃ j, C = D + j := ⟨C - D, by omega⟩
  have hj2 : j % 2 = 0 := by
    have e3 : D ^ 2 + 2 * n = D ^ 2 + 2 * (D * j) + j ^ 2 := by rw [hCD, hj]; ring
    have := sq_parP j
    generalize D ^ 2 = Y at *
    generalize D * j = Z at *
    generalize j ^ 2 = K at *
    omega
  obtain ⟨t, rfl⟩ : ∃ t, j = 2 * t := ⟨j / 2, by omega⟩
  subst hj
  refine ⟨D + t, t, ?_, ?_, hB, ?_⟩
  · have e6 : 2 * A ^ 2 = 2 * ((D + t) ^ 2 + t ^ 2) := by
      rw [← hm, show 2 * (n + u) = u + v by rw [← hv]; ring, hu, hvC]; ring
    exact (Nat.eq_of_mul_eq_mul_left (by decide) e6).symm
  · have e4 : D ^ 2 + 2 * n = D ^ 2 + 4 * ((D + t) * t) := by rw [hCD]; ring
    rw [hnB] at e4
    rw [show 2 * (2 * k) * B ^ 2 = 4 * (k * B ^ 2) by ring]
    generalize k * B ^ 2 = N at *
    generalize (D + t) * t = T at *
    omega
  · have a1 : A ≤ A ^ 2 := le_sq_self A
    have a2 : A ^ 2 ≤ (A ^ 2) ^ 2 := le_sq_self _
    have a3 : 0 < n ^ 2 := Nat.pow_pos hn0
    rw [hc, hm]; omega

/-! ## 4. The induction on the hypotenuse -/

/-- `e² ∣ 4k` with `e² ∣ 2k → e = 1` forces `e = 1` or `e = 2`. -/
theorem sq_dvd_fourE {k e : ℕ} (hsq : ∀ f : ℕ, f ^ 2 ∣ 2 * k → f = 1) (h : e ^ 2 ∣ 2 * (2 * k)) :
    e = 1 ∨ e = 2 := by
  obtain ⟨f, hf | hf⟩ := split2 e
  · subst hf
    have h' : 2 * (2 * f ^ 2) ∣ 2 * (2 * k) := by
      rw [show 2 * (2 * f ^ 2) = (2 * f) ^ 2 by ring]; exact h
    have h2 : f ^ 2 ∣ k := Nat.dvd_of_mul_dvd_mul_left (by decide)
      (Nat.dvd_of_mul_dvd_mul_left (by decide) h')
    have h3 : f ^ 2 ∣ 2 * k := Nat.dvd_trans h2 ⟨2, Nat.mul_comm _ _⟩
    rw [hsq f h3]; exact Or.inr rfl
  · subst hf
    left
    obtain ⟨t, ht⟩ := h
    have hodd : (2 * f + 1) ^ 2 % 2 = 1 := by rw [sq_parP]; omega
    have ht2 : t % 2 = 0 := by
      have e1 : ((2 * f + 1) ^ 2 * t) % 2 = (((2 * f + 1) ^ 2 % 2) * (t % 2)) % 2 := Nat.mul_mod _ _ _
      rw [hodd, Nat.one_mul, ← ht] at e1
      omega
    obtain ⟨t', rfl⟩ : ∃ t', t = 2 * t' := ⟨t / 2, by omega⟩
    have h2 : (2 * f + 1) ^ 2 ∣ 2 * k := ⟨t', Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
      (by rw [ht]; ring)⟩
    exact hsq _ h2

/-- `ab` odd forces both legs odd. -/
theorem odd_of_mul_oddE {a b : ℕ} (h : (a * b) % 2 = 1) : a % 2 = 1 ∧ b % 2 = 1 := by
  have e1 : (a * b) % 2 = ((a % 2) * (b % 2)) % 2 := Nat.mul_mod _ _ _
  rw [h] at e1
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;> rcases Nat.mod_two_eq_zero_or_one b with hb | hb
  · rw [ha, hb] at e1; exact absurd e1 (by decide)
  · rw [ha, hb] at e1; exact absurd e1 (by decide)
  · rw [ha, hb] at e1; exact absurd e1 (by decide)
  · exact ⟨ha, hb⟩

/-- The primitive-case hypothesis of `triE`. -/
def PrimE (k : ℕ) : Prop :=
  ∀ c : ℕ, (∀ c' < c, ∀ a b r e : ℕ, a ^ 2 + b ^ 2 = c' ^ 2 → a * b * e ^ 2 = 2 * (2 * k) * r ^ 2 →
      0 < r → 0 < e → False) →
    ∀ a w r : ℕ, a ^ 2 + (2 * w) ^ 2 = c ^ 2 → Nat.Coprime a (2 * w) →
      a * (2 * w) = 2 * (2 * k) * r ^ 2 → 0 < r → False

/-- **No integer right triangle with `ab e² = 2·(2k) r²`**, given the primitive case, for odd `k`
with `e² ∣ 2k → e = 1`. -/
theorem triE {k : ℕ} (hk2 : k % 2 = 1) (hsq : ∀ f : ℕ, f ^ 2 ∣ 2 * k → f = 1) (hprim : PrimE k) :
    ∀ c a b r e : ℕ, a ^ 2 + b ^ 2 = c ^ 2 → a * b * e ^ 2 = 2 * (2 * k) * r ^ 2 → 0 < r → 0 < e →
      False := by
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ih =>
  intro a b r e h hab hr he
  have hpos : 0 < 2 * (2 * k) * r ^ 2 :=
    Nat.mul_pos (Nat.mul_pos (by decide) (Nat.mul_pos (by decide) (by omega))) (Nat.pow_pos hr)
  have ha : 0 < a := by
    rcases Nat.eq_zero_or_pos a with h0 | h0
    · subst h0; rw [Nat.zero_mul, Nat.zero_mul] at hab; omega
    · exact h0
  have hb : 0 < b := by
    rcases Nat.eq_zero_or_pos b with h0 | h0
    · subst h0; rw [Nat.mul_zero, Nat.zero_mul] at hab; omega
    · exact h0
  by_cases hg : Nat.gcd a b = 1
  case neg =>
    have hg0 : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b ha
    obtain ⟨a', ha'⟩ := Nat.gcd_dvd_left a b
    obtain ⟨b', hb'⟩ := Nat.gcd_dvd_right a b
    generalize Nat.gcd a b = g at *
    have hg2 : 2 ≤ g := by omega
    subst ha' hb'
    have hgc : g ∣ c := dvd_of_sq_dvd_sq ⟨a' ^ 2 + b' ^ 2, by rw [← h]; ring⟩
    obtain ⟨c', rfl⟩ := hgc
    have hc'0 : 0 < c' := by
      rcases Nat.eq_zero_or_pos c' with h0 | h0
      · exfalso; subst h0
        have : 0 < (g * a') ^ 2 := Nat.pow_pos ha
        rw [Nat.mul_zero, show (0 : ℕ) ^ 2 = 0 by rfl] at h; omega
      · exact h0
    have hlt : c' < g * c' := by
      have := Nat.mul_le_mul_right c' hg2; omega
    have hg20 : 0 < g ^ 2 := Nat.pow_pos hg0
    refine ih c' hlt a' b' r (g * e) ?_ ?_ hr (Nat.mul_pos hg0 he)
    · exact Nat.eq_of_mul_eq_mul_left hg20 (by rw [show g ^ 2 * (a' ^ 2 + b' ^ 2)
        = (g * a') ^ 2 + (g * b') ^ 2 by ring, h]; ring)
    · rw [← hab]; ring
  case pos =>
  obtain ⟨r', e', hcop, hr', he'⟩ := Nat.exists_coprime r e
  have hd0 : 0 < Nat.gcd r e := Nat.gcd_pos_of_pos_left e hr
  generalize Nat.gcd r e = d at *
  subst hr' he'
  have hd2 : 0 < d ^ 2 := Nat.pow_pos hd0
  have hab' : a * b * e' ^ 2 = 2 * (2 * k) * r' ^ 2 :=
    Nat.eq_of_mul_eq_mul_left hd2 (by
      rw [show d ^ 2 * (a * b * e' ^ 2) = a * b * (e' * d) ^ 2 by ring, hab]; ring)
  have hr'0 : 0 < r' := by
    rcases Nat.eq_zero_or_pos r' with h0 | h0
    · subst h0; rw [Nat.zero_mul] at hr; omega
    · exact h0
  have he12 := sq_dvd_fourE hsq (Nat.Coprime.dvd_of_dvd_mul_right (Nat.Coprime.pow 2 2 hcop.symm)
      ⟨a * b, by rw [← hab']; ring⟩)
  rcases he12 with he1 | he2
  case inr =>
    -- `e = 2`: `ab = k r'²` is odd
    subst he2
    have hr2 : r' % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one r' with h0 | h0
      · exfalso
        have h2 : 2 ∣ Nat.gcd r' 2 := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h0) (Nat.dvd_refl 2)
        rw [Nat.Coprime.gcd_eq_one hcop] at h2; omega
      · exact h0
    have e1 : a * b = k * r' ^ 2 := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4)
      (by rw [show 4 * (a * b) = a * b * 2 ^ 2 by ring, hab']; ring)
    have hodd : (k * r' ^ 2) % 2 = 1 := by
      have e2 : (k * r' ^ 2) % 2 = ((k % 2) * (r' ^ 2 % 2)) % 2 := Nat.mul_mod _ _ _
      rw [hk2, sq_parP, hr2] at e2; exact e2
    rw [← e1] at hodd
    obtain ⟨h1, h2⟩ := odd_of_mul_oddE hodd
    exact legs_not_both_odd h h1 h2
  subst he1
  rw [Nat.one_pow, Nat.mul_one] at hab'
  obtain ⟨w, hw | hw⟩ := split2 b
  · subst hw
    exact hprim c ih a w r' h hg hab' hr'0
  · obtain ⟨w, hw' | hw'⟩ := split2 a
    · subst hw'
      exact hprim c ih b w r' (by rw [Nat.add_comm]; exact h) (Nat.Coprime.symm hg)
        (by rw [Nat.mul_comm]; exact hab') hr'0
    · exact legs_not_both_odd h (by omega) (by omega)

/-! ## 5. The primitive case for `2p` -/

/-- **The primitive case for `2p`, `p ≡ 5 (mod 8)`.** -/
theorem prim2P {p : ℕ} (hp : IsPrime p) (h8 : p % 8 = 5) : PrimE p := by
  intro c ih a w r h hcop hab hr
  have hp2 : 2 ≤ p := hp.1
  obtain ⟨n, u, v, hn0, hu2, hv, hprod, cuv, cum, cun, cvm, cvn, cmn, hc⟩ :=
    factorsE (by omega) h hcop hab hr
  have hv2 : v % 2 = 1 := by omega
  have hp4 : p % 4 = 1 := by omega
  obtain ⟨n', hn' | hn'⟩ := split2 n
  · -- `n = 2n'` even, `m` odd
    subst hn'
    have hm2 : (2 * n' + u) % 2 = 1 := by omega
    have hprod' : u * v * (2 * n' + u) * n' = p * r ^ 2 := Nat.eq_of_mul_eq_mul_left
      (by decide : 0 < 2) (by rw [show 2 * (p * r ^ 2) = 2 * p * r ^ 2 by ring, ← hprod]; ring)
    have dn : n' ∣ 2 * n' := ⟨2, Nat.mul_comm _ _⟩
    have cun' := Nat.Coprime.coprime_dvd_right dn cun
    have cvn' := Nat.Coprime.coprime_dvd_right dn cvn
    have cmn' := Nat.Coprime.coprime_dvd_right dn cmn
    rcases split4PQ hp hprod' with ⟨f, hf, e⟩ | ⟨f, hf, e⟩ | ⟨f, hf, e⟩ | ⟨f, hf, e⟩
    · -- `u = p D²`: mod 8
      obtain ⟨D, C, A, B, hD, hC, hA, hB⟩ :=
        sq4_dvdPQ cuv cum cun' cvm cvn' cmn' (dvd_pPQ hf) dvd_rfl dvd_rfl dvd_rfl e
      subst hD
      have k1 := smod8E p D
      have k2 := sq_mod8P C
      have k3 := sq_mod8P A
      generalize p * D ^ 2 = X at *
      generalize C ^ 2 = Y at *
      generalize A ^ 2 = Z at *
      omega
    · -- `v = p C²`: mod 8
      obtain ⟨D, C, A, B, hD, hC, hA, hB⟩ :=
        sq4_dvdPQ cuv cum cun' cvm cvn' cmn' dvd_rfl (dvd_pPQ hf) dvd_rfl dvd_rfl e
      subst hC
      have k1 := smod8E p C
      have k2 := sq_mod8P D
      have k3 := sq_mod8P A
      generalize p * C ^ 2 = X at *
      generalize D ^ 2 = Y at *
      generalize A ^ 2 = Z at *
      omega
    · -- `m = p A²`: mod 16
      obtain ⟨D, C, A, B, hD, hC, hA, hB⟩ :=
        sq4_dvdPQ cuv cum cun' cvm cvn' cmn' dvd_rfl dvd_rfl (dvd_pPQ hf) dvd_rfl e
      subst hA
      have k1 := smod8E p A
      have k2 := osq16E (sq_odd_ofE (D := D) (by rw [← hD]; exact hu2))
      have k3 := osq16E (sq_odd_ofE (D := C) (by rw [← hC]; exact hv2))
      have k4 := sq_mod8P B
      generalize p * A ^ 2 = X at *
      generalize D ^ 2 = Y at *
      generalize C ^ 2 = Z at *
      generalize B ^ 2 = W at *
      omega
    · -- `n' = p B²`: the descent
      obtain ⟨D, C, A, B, hD, hC, hA, hB⟩ :=
        sq4_dvdPQ cuv cum cun' cvm cvn' cmn' dvd_rfl dvd_rfl dvd_rfl (dvd_pPQ hf) e
      subst hB
      obtain ⟨s, t, hst, harea, hB0, hlt⟩ :=
        descentE (k := p) hc hv hn0 hD hC hA (by rw [hf])
      exact ih A hlt s t B 2 hst harea hB0 (by decide)
  · -- `n` odd, `m = n + u = 2m'` even: `u + v = 4m'` with `u ≡ v ≡ 1 (mod 4)`
    obtain ⟨m', hm'⟩ : ∃ m', n + u = 2 * m' := ⟨(n + u) / 2, by omega⟩
    have hprod' : u * v * m' * n = p * r ^ 2 := Nat.eq_of_mul_eq_mul_left
      (by decide : 0 < 2) (by rw [show 2 * (p * r ^ 2) = 2 * p * r ^ 2 by ring, ← hprod, hm']; ring)
    have dm : m' ∣ n + u := ⟨2, by rw [hm']; ring⟩
    have cum' := Nat.Coprime.coprime_dvd_right dm cum
    have cvm' := Nat.Coprime.coprime_dvd_right dm cvm
    have cmn' := Nat.Coprime.coprime_dvd_left dm cmn
    have key : u % 4 = 1 → v % 4 = 1 → False := fun h1 h2 => by omega
    rcases split4PQ hp hprod' with ⟨f, hf, e⟩ | ⟨f, hf, e⟩ | ⟨f, hf, e⟩ | ⟨f, hf, e⟩
    · obtain ⟨D, C, A, B, hD, hC, hA, hB⟩ :=
        sq4_dvdPQ cuv cum' cun cvm' cvn cmn' (dvd_pPQ hf) dvd_rfl dvd_rfl dvd_rfl e
      exact key (mod4E hp4 (by rw [hf, hD]) hu2) (mod4sqE hC hv2)
    · obtain ⟨D, C, A, B, hD, hC, hA, hB⟩ :=
        sq4_dvdPQ cuv cum' cun cvm' cvn cmn' dvd_rfl (dvd_pPQ hf) dvd_rfl dvd_rfl e
      exact key (mod4sqE hD hu2) (mod4E hp4 (by rw [hf, hC]) hv2)
    · obtain ⟨D, C, A, B, hD, hC, hA, hB⟩ :=
        sq4_dvdPQ cuv cum' cun cvm' cvn cmn' dvd_rfl dvd_rfl (dvd_pPQ hf) dvd_rfl e
      exact key (mod4sqE hD hu2) (mod4sqE hC hv2)
    · obtain ⟨D, C, A, B, hD, hC, hA, hB⟩ :=
        sq4_dvdPQ cuv cum' cun cvm' cvn cmn' dvd_rfl dvd_rfl dvd_rfl (dvd_pPQ hf) e
      exact key (mod4sqE hD hu2) (mod4sqE hC hv2)

/-! ## 6. The curve -/

/-- **A rational point of `y² = x³ − N²x` with `Y ≠ 0` gives a right triangle with
`ab = 2N(ZY)²`**; so if no such triangle exists, `Y = 0`. -/
theorem curve_Y_zeroE {N : ℕ}
    (htri : ∀ c a b r e : ℕ, a ^ 2 + b ^ 2 = c ^ 2 → a * b * e ^ 2 = 2 * N * r ^ 2 → 0 < r → 0 < e →
      False) {X Y Z : ℤ} (hZ : Z ≠ 0) (h : Y ^ 2 * Z = X ^ 3 - (N : ℤ) ^ 2 * X * Z ^ 2) : Y = 0 := by
  by_cases hY : Y = 0
  · exact hY
  exfalso
  have hABC : (X ^ 2 - (N : ℤ) ^ 2 * Z ^ 2) ^ 2 + (2 * (N : ℤ) * X * Z) ^ 2
      = (X ^ 2 + (N : ℤ) ^ 2 * Z ^ 2) ^ 2 := by ring
  have hAB : (X ^ 2 - (N : ℤ) ^ 2 * Z ^ 2) * (2 * (N : ℤ) * X * Z) = 2 * (N : ℤ) * (Z * Y) ^ 2 := by
    linear_combination (-2 * (N : ℤ) * Z) * h
  generalize X ^ 2 - (N : ℤ) ^ 2 * Z ^ 2 = A at *
  generalize 2 * (N : ℤ) * X * Z = B at *
  generalize X ^ 2 + (N : ℤ) ^ 2 * Z ^ 2 = C at *
  have hD : Z * Y ≠ 0 := Int.mul_ne_zero hZ hY
  generalize Z * Y = D at *
  refine htri C.natAbs A.natAbs B.natAbs D.natAbs 1 ?_ ?_ (Int.natAbs_pos.mpr hD) (by decide)
  · apply Int.ofNat.inj
    change ((A.natAbs ^ 2 + B.natAbs ^ 2 : ℕ) : ℤ) = ((C.natAbs ^ 2 : ℕ) : ℤ)
    rw [Int.natCast_add, Int.natCast_pow, Int.natCast_pow, Int.natCast_pow, Int.natAbs_sq,
      Int.natAbs_sq, Int.natAbs_sq]; exact hABC
  · rw [Nat.one_pow, Nat.mul_one, ← Int.natAbs_mul, hAB, Int.natAbs_mul, Int.natAbs_mul,
      Int.natAbs_pow, Int.natAbs_natCast]
    rfl

/-- If `Y = 0` on every integer point, the points are the 2-torsion ones. -/
theorem curve_pointsE {N : ℕ}
    (htri : ∀ c a b r e : ℕ, a ^ 2 + b ^ 2 = c ^ 2 → a * b * e ^ 2 = 2 * N * r ^ 2 → 0 < r → 0 < e →
      False) :
    ∀ X Y Z : ℤ, Z ≠ 0 → Y ^ 2 * Z = X ^ 3 - (N : ℤ) ^ 2 * X * Z ^ 2 →
      Y = 0 ∧ (X = 0 ∨ X = (N : ℤ) * Z ∨ X = -(N : ℤ) * Z) := by
  intro X Y Z hZ h
  have hY := curve_Y_zeroE htri hZ h
  refine ⟨hY, ?_⟩
  subst hY
  have : X * ((X - (N : ℤ) * Z) * (X + (N : ℤ) * Z)) = 0 := by linear_combination -h
  rcases Int.mul_eq_zero.mp this with h1 | h1
  · exact Or.inl h1
  rcases Int.mul_eq_zero.mp h1 with h2 | h2
  · exact Or.inr (Or.inl (by linear_combination h2))
  · exact Or.inr (Or.inr (by linear_combination h2))

/-- **No integer right triangle has area `2p` times a rational square**, `p ≡ 5 (mod 8)` prime. -/
theorem tri2P {p : ℕ} (hp : IsPrime p) (h8 : p % 8 = 5) :
    ∀ c a b r e : ℕ, a ^ 2 + b ^ 2 = c ^ 2 → a * b * e ^ 2 = 2 * (2 * p) * r ^ 2 → 0 < r → 0 < e →
      False :=
  triE (by omega) (fun _ hf => sq_dvd_twoP hp (by omega) hf) (prim2P hp h8)

/-- **Genocchi: `2p` (`p ≡ 5 mod 8` prime) is not a congruent number**: the integer projective points
of `Y²Z = X³ − (2p)²XZ²` with `Z ≠ 0` are the 2-torsion points. -/
theorem curve_points2P {p : ℕ} (hp : IsPrime p) (h8 : p % 8 = 5) :
    ∀ X Y Z : ℤ, Z ≠ 0 → Y ^ 2 * Z = X ^ 3 - ((2 * p : ℕ) : ℤ) ^ 2 * X * Z ^ 2 →
      Y = 0 ∧ (X = 0 ∨ X = ((2 * p : ℕ) : ℤ) * Z ∨ X = -((2 * p : ℕ) : ℤ) * Z) :=
  curve_pointsE (tri2P hp h8)

end TDLean.Millennium.BSD.CF
