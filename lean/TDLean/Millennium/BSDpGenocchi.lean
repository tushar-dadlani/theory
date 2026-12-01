import TDLean.Millennium.BSDRank
import TDLean.Factor.PureUnique

/-!
# Genocchi: `y² = x³ − p²x` has rank `0` for every prime `p ≡ 3 (mod 8)`, choice-free

For a prime `p ≡ 3 (mod 8)` the only rational points of `E_p : y² = x³ − p²x` are the
2-torsion points (`p` is not a congruent number, Genocchi 1855). Projectively, on integers:

**`curve_pointsP`**: `Y²Z = X³ − p²XZ²` with `Z ≠ 0` forces `Y = 0` and `X ∈ {0, pZ, −pZ}`.

Route (a descent on right triangles, uniform in `p`; only `p % 8 = 3` and Euclid's lemma):

* a point with `Y ≠ 0` gives the right triangle `(X² − p²Z², 2pXZ, X² + p²Z²)` of area `p (ZY)²`;
* **`triP`**: no integer right triangle `a² + b² = c²` has `ab e² = 2p r²` with `r, e > 0`
  (strong induction on `c`). Dividing by `gcd(a, b)` and reducing `r/e` (`e² ∣ 2p` forces `e = 1`,
  `sq_dvd_twoP`) leaves a primitive triangle `(m² − n², 2mn, m² + n²)` with
  `(m − n)(m + n) m n = p r²`, four pairwise coprime factors (`primP`). One of them is `p·□` and the
  other three are squares (`sq4P`):
  - `m = pA²`: `(m − n) + (m + n) = 2pA²`, an odd square plus an odd square is `2 (mod 8)`, but
    `2pA² ≢ 2 (mod 8)`;
  - `m − n = pD²`: `(m + n) + pD² = 2A²` is `4 (mod 8)`, but `2A² ≢ 4 (mod 8)`;
  - `m + n = pC²`: `A² + B² = pC² ≡ 3 (mod 8)`, never a sum of two squares;
  - `n = pB²`: `B = 2B'`, `m + n = C²`, `m − n = D²`, and `s = (C + D)/2`, `t = (C − D)/2` give the
    smaller triangle `s² + t² = A²` with `st = 2pB'²` (descent).

Tier `[propext, Quot.sound]`, on integers only. Mathlib's `Module.rank` statement is in
`Audit/BridgeBSDpRank.lean` (classical).
-/

namespace TDLean.Millennium.BSD.CF

open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Factor.Pure (euclid_lemma)

/-! ## 1. Squares mod 8 -/

theorem sq_mod8P (A : ℕ) : A ^ 2 % 8 = 0 ∨ A ^ 2 % 8 = 1 ∨ A ^ 2 % 8 = 4 := by
  rw [Nat.pow_mod]
  have h : A % 8 < 8 := Nat.mod_lt _ (by decide)
  generalize A % 8 = r at h
  rcases r with _ | _ | _ | _ | _ | _ | _ | _ | r
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  · exact Or.inr (Or.inl rfl)
  · exact absurd h (by omega)

theorem psq_mod8P {p : ℕ} (h8 : p % 8 = 3) (A : ℕ) :
    p * A ^ 2 % 8 = 0 ∨ p * A ^ 2 % 8 = 3 ∨ p * A ^ 2 % 8 = 4 := by
  rw [Nat.mul_mod, h8]
  rcases sq_mod8P A with h | h | h <;> rw [h]
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

theorem sq_parP (A : ℕ) : A ^ 2 % 2 = A % 2 := by
  obtain ⟨k, hk | hk⟩ := split2 A <;> subst hk
  · rw [show (2 * k) ^ 2 = 2 * (2 * k ^ 2) by ring]; omega
  · rw [show (2 * k + 1) ^ 2 = 2 * (2 * k ^ 2 + 2 * k) + 1 by ring]; omega

/-! ## 2. Coprime factors of a square -/

theorem sq2P {x y r : ℕ} (h : Nat.Coprime x y) (hxy : x * y = r ^ 2) :
    (∃ A, x = A ^ 2) ∧ ∃ B, y = B ^ 2 :=
  ⟨⟨_, sq_of_coprime h hxy⟩, ⟨_, sq_of_coprime' h hxy⟩⟩

/-- Four pairwise coprime factors of a square are squares. -/
theorem sq4P {x1 x2 x3 x4 r : ℕ} (h12 : Nat.Coprime x1 x2) (h13 : Nat.Coprime x1 x3)
    (h14 : Nat.Coprime x1 x4) (h23 : Nat.Coprime x2 x3) (h24 : Nat.Coprime x2 x4)
    (h34 : Nat.Coprime x3 x4) (h : x1 * x2 * x3 * x4 = r ^ 2) :
    ∃ A B C D, x1 = A ^ 2 ∧ x2 = B ^ 2 ∧ x3 = C ^ 2 ∧ x4 = D ^ 2 := by
  obtain ⟨⟨R, hR⟩, ⟨D, hD⟩⟩ :=
    sq2P (Nat.Coprime.mul_left (Nat.Coprime.mul_left h14 h24) h34) h
  obtain ⟨⟨R2, hR2⟩, ⟨C, hC⟩⟩ := sq2P (Nat.Coprime.mul_left h13 h23) hR
  obtain ⟨⟨A, hA⟩, ⟨B, hB⟩⟩ := sq2P h12 hR2
  exact ⟨A, B, C, D, hA, hB, hC, hD⟩

/-- `e² ∣ 2p` forces `e = 1` for an odd prime `p`. -/
theorem sq_dvd_twoP {p : ℕ} (hp : IsPrime p) (hodd : p % 2 = 1) {e : ℕ} (h : e ^ 2 ∣ 2 * p) :
    e = 1 := by
  have hp2 : 2 ≤ p := hp.1
  obtain ⟨t, ht⟩ := h
  have he : 0 < e := by
    rcases Nat.eq_zero_or_pos e with h0 | h0
    · subst h0; rw [show (0 : ℕ) ^ 2 = 0 by rfl, Nat.zero_mul] at ht; omega
    · exact h0
  have ht0 : 0 < t := by
    rcases Nat.eq_zero_or_pos t with h0 | h0
    · subst h0; rw [Nat.mul_zero] at ht; omega
    · exact h0
  have hdv : p ∣ e ^ 2 * t := ⟨2, by rw [← ht, Nat.mul_comm]⟩
  rcases euclid_lemma hp _ _ hdv with h1 | h1
  · exfalso
    rw [sq] at h1
    have hpe : p ∣ e := (euclid_lemma hp _ _ h1).elim id id
    have hle : p ≤ e := Nat.le_of_dvd he hpe
    have a1 : p * p ≤ e * e := Nat.mul_le_mul hle hle
    have a2 : 3 * p ≤ p * p := Nat.mul_le_mul_right p (by omega)
    have a3 : e ^ 2 ≤ e ^ 2 * t := Nat.le_mul_of_pos_right _ ht0
    rw [sq] at a3 ht
    generalize e * e = E at *
    generalize p * p = P at *
    generalize E * t = F at *
    omega
  · obtain ⟨t', ht'⟩ := h1
    subst ht'
    have h2 : p * 2 = p * (e ^ 2 * t') := by rw [Nat.mul_comm p 2, ht]; ring
    have h2' := Nat.eq_of_mul_eq_mul_left (by omega) h2
    have ht'0 : 0 < t' := by
      rcases Nat.eq_zero_or_pos t' with h0 | h0
      · subst h0; rw [Nat.mul_zero] at h2'; omega
      · exact h0
    have a3 : e ^ 2 ≤ e ^ 2 * t' := Nat.le_mul_of_pos_right _ ht'0
    rcases Nat.lt_or_ge e 2 with h3 | h3
    · omega
    · exfalso
      have a4 : 2 * 2 ≤ e * e := Nat.mul_le_mul h3 h3
      rw [sq] at a3 h2'
      generalize e * e = E at *
      generalize E * t' = F at *
      omega

/-! ## 3. The primitive triangle -/

/-- **The primitive case**: a primitive right triangle `a² + (2w)² = c²` with `a · 2w = 2p r²`
leads either to a contradiction mod 8 or to a triangle with smaller hypotenuse. -/
theorem primP {p : ℕ} (hp : IsPrime p) (h8 : p % 8 = 3) {c : ℕ}
    (ih : ∀ c' < c, ∀ a b r e : ℕ, a ^ 2 + b ^ 2 = c' ^ 2 → a * b * e ^ 2 = 2 * p * r ^ 2 →
      0 < r → 0 < e → False)
    {a w r : ℕ} (h : a ^ 2 + (2 * w) ^ 2 = c ^ 2) (hcop : Nat.Coprime a (2 * w))
    (hab : a * (2 * w) = 2 * p * r ^ 2) (hr : 0 < r) : False := by
  have hp2 : 2 ≤ p := hp.1
  have hpos : 0 < 2 * p * r ^ 2 := Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (Nat.pow_pos hr)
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
  have hm0 : 0 < m := Nat.pos_of_mul_pos_right hmn0
  have hn0 : 0 < n := Nat.pos_of_mul_pos_left hmn0
  have hnm : n < m := sq_lt_sq' (by omega)
  obtain ⟨u, rfl⟩ : ∃ u, m = n + u := ⟨m - n, by omega⟩
  have hau : a = u * (2 * n + u) := by
    have e : n ^ 2 + a = n ^ 2 + u * (2 * n + u) := by
      rw [Nat.add_comm, han]; ring
    exact Nat.add_left_cancel e
  generalize hv : 2 * n + u = v at hau
  have hprod : u * v * (n + u) * n = p * r ^ 2 := by
    have e : 2 * (u * v * (n + u) * n) = 2 * (p * r ^ 2) := by
      rw [show 2 * (p * r ^ 2) = 2 * p * r ^ 2 by ring, ← hab, hau, hwmn]; ring
    exact Nat.eq_of_mul_eq_mul_left (by decide) e
  -- parities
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
  have hv2 : v % 2 = 1 := by omega
  -- pairwise coprime factors `u = m − n`, `v = m + n`, `m`, `n`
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
  have cum := hcopL _ _ du dm
  have cun := hcopL _ _ du dn
  have cvm := hcopL _ _ dv dm
  have cvn := hcopL _ _ dv dn
  have hpd : p ∣ u * v * (n + u) * n := ⟨r ^ 2, hprod⟩
  have hp0 : 0 < p := by omega
  -- cancel `p` from the factor it divides
  have canc : ∀ X f : ℕ, p * f * X = p * r ^ 2 → f * X = r ^ 2 := fun X f e =>
    Nat.eq_of_mul_eq_mul_left hp0 (by rw [← e]; ring)
  rcases euclid_lemma hp _ _ hpd with h1 | hpn
  · rcases euclid_lemma hp _ _ h1 with h2 | hpm
    · rcases euclid_lemma hp _ _ h2 with hpu | hpv
      · -- `m − n = p D²`
        obtain ⟨f, hf⟩ := hpu
        have e := canc (v * (n + u) * n) f (by rw [← hprod, hf]; ring)
        have df : f ∣ u := ⟨p, by rw [hf, Nat.mul_comm]⟩
        obtain ⟨D, C, A, B, hD, hC, hA, hB⟩ :=
          sq4P (Nat.Coprime.coprime_dvd_left df cuv) (Nat.Coprime.coprime_dvd_left df cum)
            (Nat.Coprime.coprime_dvd_left df cun) cvm cvn hmn (by rw [← e]; ring)
        subst hD
        have k1 := psq_mod8P h8 D
        have k2 := sq_mod8P C
        have k3 := sq_mod8P A
        generalize p * D ^ 2 = X at *
        generalize C ^ 2 = Y at *
        generalize A ^ 2 = Z at *
        omega
      · -- `m + n = p C²`
        obtain ⟨f, hf⟩ := hpv
        have e := canc (u * (n + u) * n) f (by rw [← hprod, hf]; ring)
        have df : f ∣ v := ⟨p, by rw [hf, Nat.mul_comm]⟩
        obtain ⟨C, D, A, B, hC, hD, hA, hB⟩ :=
          sq4P (Nat.Coprime.coprime_dvd_left df (Nat.Coprime.symm cuv))
            (Nat.Coprime.coprime_dvd_left df cvm) (Nat.Coprime.coprime_dvd_left df cvn) cum cun hmn
            (by rw [← e]; ring)
        subst hC
        have k1 := psq_mod8P h8 C
        have k2 := sq_mod8P A
        have k3 := sq_mod8P B
        generalize p * C ^ 2 = X at *
        generalize A ^ 2 = Y at *
        generalize B ^ 2 = Z at *
        omega
    · -- `m = p A²`
      obtain ⟨f, hf⟩ := hpm
      have e := canc (u * v * n) f (by rw [← hprod, hf]; ring)
      have df : f ∣ n + u := ⟨p, by rw [hf, Nat.mul_comm]⟩
      obtain ⟨A, D, C, B, hA, hD, hC, hB⟩ :=
        sq4P (Nat.Coprime.coprime_dvd_left df (Nat.Coprime.symm cum))
          (Nat.Coprime.coprime_dvd_left df (Nat.Coprime.symm cvm))
          (Nat.Coprime.coprime_dvd_left df hmn) cuv cun cvn (by rw [← e]; ring)
      subst hA
      have k1 := psq_mod8P h8 A
      have k2 := sq_mod8P D
      have k3 := sq_mod8P C
      generalize p * A ^ 2 = X at *
      generalize D ^ 2 = Y at *
      generalize C ^ 2 = Z at *
      omega
  · -- `n = p B²`: the descent
    obtain ⟨f, hf⟩ := hpn
    have e := canc (u * v * (n + u)) f (by rw [← hprod, hf]; ring)
    have df : f ∣ n := ⟨p, by rw [hf, Nat.mul_comm]⟩
    obtain ⟨D, C, A, B, hD, hC, hA, hB⟩ :=
      sq4P cuv cum (Nat.Coprime.coprime_dvd_right df cun) cvm
        (Nat.Coprime.coprime_dvd_right df cvn) (Nat.Coprime.coprime_dvd_right df hmn)
        (by rw [← e]; ring)
    subst hB
    -- `m` is odd, so `n` is even and `B = 2B'`
    have hmodd : (n + u) % 2 = 1 := by
      have k1 := sq_mod8P D
      have k2 := sq_mod8P C
      have k3 := sq_mod8P A
      rw [hD] at hu2
      rw [hC] at hv2
      have e1 : D ^ 2 + C ^ 2 = 2 * A ^ 2 := by rw [← hD, ← hC, ← hA, ← hv]; ring
      rw [hA]
      generalize D ^ 2 = Y at *
      generalize C ^ 2 = Z at *
      generalize A ^ 2 = W at *
      omega
    have hB2 : B % 2 = 0 := by
      rcases Nat.mod_two_eq_zero_or_one B with h0 | h0
      · exact h0
      · exfalso
        have k := sq_parP B
        have e2 : n % 2 = 1 := by rw [hf, Nat.mul_mod, k, h0]; omega
        omega
    obtain ⟨B', rfl⟩ : ∃ B', B = 2 * B' := ⟨B / 2, by omega⟩
    have hB' : 0 < B' := by
      rcases Nat.eq_zero_or_pos B' with h0 | h0
      · subst h0; rw [hf, show p * (2 * 0) ^ 2 = 0 by ring] at hn0
        exact absurd hn0 (Nat.lt_irrefl 0)
      · exact h0
    have hn4 : n = 4 * (p * B' ^ 2) := by rw [hf]; ring
    -- `C = D + 2t`
    have hCD : D ^ 2 + 2 * n = C ^ 2 := by rw [← hD, ← hC, ← hv]; ring
    have hDC : D < C := sq_lt_sq' (by omega)
    obtain ⟨k, hk⟩ : ∃ k, C = D + k := ⟨C - D, by omega⟩
    have hk2 : k % 2 = 0 := by
      have e3 : D ^ 2 + 2 * n = D ^ 2 + 2 * (D * k) + k ^ 2 := by rw [hCD, hk]; ring
      have := sq_parP k
      generalize D ^ 2 = Y at *
      generalize D * k = Z at *
      generalize k ^ 2 = K at *
      omega
    obtain ⟨t, rfl⟩ : ∃ t, k = 2 * t := ⟨k / 2, by omega⟩
    subst hk
    have hst : (D + t) * t * 1 ^ 2 = 2 * p * B' ^ 2 := by
      have e4 : D ^ 2 + 2 * n = D ^ 2 + 4 * ((D + t) * t) := by rw [hCD]; ring
      rw [hn4] at e4
      have e5 : 8 * (p * B' ^ 2) = 4 * ((D + t) * t) := by omega
      rw [Nat.one_pow, Nat.mul_one, show 2 * p * B' ^ 2 = 2 * (p * B' ^ 2) by ring]
      generalize p * B' ^ 2 = N at *
      generalize (D + t) * t = T at *
      omega
    have hA2 : (D + t) ^ 2 + t ^ 2 = A ^ 2 := by
      have e6 : 2 * A ^ 2 = 2 * ((D + t) ^ 2 + t ^ 2) := by
        rw [← hA, show 2 * (n + u) = u + v by rw [← hv]; ring, hD, hC]; ring
      exact (Nat.eq_of_mul_eq_mul_left (by decide) e6).symm
    have hlt : A < c := by
      have a1 : A ≤ A ^ 2 := le_sq_self A
      have a2 : A ^ 2 ≤ (A ^ 2) ^ 2 := le_sq_self _
      have a3 : 0 < n ^ 2 := Nat.pow_pos hn0
      rw [hc, hA]; omega
    exact ih A hlt (D + t) t B' 1 hA2 hst hB' (by decide)

/-! ## 4. No right triangle of area `p·□` -/

/-- **No integer right triangle has area `p` times a rational square**, `p ≡ 3 (mod 8)` prime:
`a² + b² = c²`, `ab e² = 2p r²` has no solution with `r, e > 0`. -/
theorem triP {p : ℕ} (hp : IsPrime p) (h8 : p % 8 = 3) :
    ∀ c a b r e : ℕ, a ^ 2 + b ^ 2 = c ^ 2 → a * b * e ^ 2 = 2 * p * r ^ 2 → 0 < r → 0 < e →
      False := by
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ih =>
  intro a b r e h hab hr he
  have hp2 : 2 ≤ p := hp.1
  have hpos : 0 < 2 * p * r ^ 2 := Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (Nat.pow_pos hr)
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
  have hab' : a * b * e' ^ 2 = 2 * p * r' ^ 2 :=
    Nat.eq_of_mul_eq_mul_left hd2 (by
      rw [show d ^ 2 * (a * b * e' ^ 2) = a * b * (e' * d) ^ 2 by ring, hab]; ring)
  have he1 : e' = 1 := by
    refine sq_dvd_twoP hp (by omega) ?_
    exact Nat.Coprime.dvd_of_dvd_mul_right (Nat.Coprime.pow 2 2 hcop.symm)
      ⟨a * b, by rw [← hab']; ring⟩
  subst he1
  rw [Nat.one_pow, Nat.mul_one] at hab'
  have hr'0 : 0 < r' := by
    rcases Nat.eq_zero_or_pos r' with h0 | h0
    · subst h0; rw [Nat.zero_mul] at hr; omega
    · exact h0
  obtain ⟨w, hw | hw⟩ := split2 b
  · subst hw
    exact primP hp h8 ih h hg hab' hr'0
  · obtain ⟨w, hw' | hw'⟩ := split2 a
    · subst hw'
      exact primP hp h8 ih (by rw [Nat.add_comm]; exact h) (Nat.Coprime.symm hg)
        (by rw [Nat.mul_comm]; exact hab') hr'0
    · exact legs_not_both_odd h (by omega) (by omega)

/-! ## 5. The curve `y² = x³ − p²x` -/

/-- **A rational point of `y² = x³ − p²x` (`p ≡ 3 mod 8` prime) has `y = 0`**, projectively. -/
theorem curve_Y_zeroP {p : ℕ} (hp : IsPrime p) (h8 : p % 8 = 3) {X Y Z : ℤ} (hZ : Z ≠ 0)
    (h : Y ^ 2 * Z = X ^ 3 - (p : ℤ) ^ 2 * X * Z ^ 2) : Y = 0 := by
  by_cases hY : Y = 0
  · exact hY
  exfalso
  have hABC : (X ^ 2 - (p : ℤ) ^ 2 * Z ^ 2) ^ 2 + (2 * (p : ℤ) * X * Z) ^ 2
      = (X ^ 2 + (p : ℤ) ^ 2 * Z ^ 2) ^ 2 := by ring
  have hAB : (X ^ 2 - (p : ℤ) ^ 2 * Z ^ 2) * (2 * (p : ℤ) * X * Z) = 2 * (p : ℤ) * (Z * Y) ^ 2 := by
    linear_combination (-2 * (p : ℤ) * Z) * h
  generalize X ^ 2 - (p : ℤ) ^ 2 * Z ^ 2 = A at *
  generalize 2 * (p : ℤ) * X * Z = B at *
  generalize X ^ 2 + (p : ℤ) ^ 2 * Z ^ 2 = C at *
  have hD : Z * Y ≠ 0 := Int.mul_ne_zero hZ hY
  generalize Z * Y = D at *
  refine triP hp h8 C.natAbs A.natAbs B.natAbs D.natAbs 1 ?_ ?_ (Int.natAbs_pos.mpr hD) (by decide)
  · apply Int.ofNat.inj
    change ((A.natAbs ^ 2 + B.natAbs ^ 2 : ℕ) : ℤ) = ((C.natAbs ^ 2 : ℕ) : ℤ)
    rw [Int.natCast_add, Int.natCast_pow, Int.natCast_pow, Int.natCast_pow, Int.natAbs_sq,
      Int.natAbs_sq, Int.natAbs_sq]; exact hABC
  · rw [Nat.one_pow, Nat.mul_one, ← Int.natAbs_mul, hAB, Int.natAbs_mul, Int.natAbs_mul,
      Int.natAbs_pow, Int.natAbs_natCast]
    rfl

/-- **Genocchi: `p ≡ 3 (mod 8)` prime is not a congruent number**: the integer projective points of
`Y²Z = X³ − p²XZ²` with `Z ≠ 0` are `(0 : 0 : 1)`, `(±p : 0 : 1)` (up to scaling); `E_p(ℚ)` is
its 2-torsion and has rank `0`. -/
theorem curve_pointsP {p : ℕ} (hp : IsPrime p) (h8 : p % 8 = 3) :
    ∀ X Y Z : ℤ, Z ≠ 0 → Y ^ 2 * Z = X ^ 3 - (p : ℤ) ^ 2 * X * Z ^ 2 →
      Y = 0 ∧ (X = 0 ∨ X = (p : ℤ) * Z ∨ X = -(p : ℤ) * Z) := by
  intro X Y Z hZ h
  have hY := curve_Y_zeroP hp h8 hZ h
  refine ⟨hY, ?_⟩
  subst hY
  have : X * ((X - (p : ℤ) * Z) * (X + (p : ℤ) * Z)) = 0 := by linear_combination -h
  rcases Int.mul_eq_zero.mp this with h1 | h1
  · exact Or.inl h1
  rcases Int.mul_eq_zero.mp h1 with h2 | h2
  · exact Or.inr (Or.inl (by linear_combination h2))
  · exact Or.inr (Or.inr (by linear_combination h2))

end TDLean.Millennium.BSD.CF
