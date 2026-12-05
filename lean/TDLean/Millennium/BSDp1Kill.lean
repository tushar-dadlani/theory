import TDLean.Millennium.BSDp1Leg

/-!
# The three non-trivial descent classes of `E_p`, `p ≡ 1 (mod 8)`, `Zhao p`: second descent, choice-free

In Genocchi's reduction (`CF.primP`) a primitive right triangle `(m² − n², 2mn, m² + n²)` of area
`p·□` has four pairwise coprime factors `m − n, m + n, m, n` with product `p·□`; exactly one is
`p·□`. The case `n = p·□` descends (as for `p ≡ 3 mod 8`). For `p ≡ 3 (mod 8)` the other three die
mod 8; for `p ≡ 1 (mod 8)` they are everywhere locally soluble (2-Selmer rank 2) and need a second
descent. Here each one is killed by the quartic condition `Zhao p` (`BSDp1Leg`):

* **`killA`** (`m = pA²`): `pA² = B² + D²`, `C² = D² + 2B²`. Write `C = D + 2e`, `f = D + e`; then
  `ef = 2b²`, `gcd(e, f) = 1`, so `f ∈ {h², 2h²}` and `(f/p) = 1`; `pA² = e² + f²`; every odd prime
  `ℓ ∣ D` has `pA² ≡ B² (mod ℓ)`, so `(D/p) = 1` by reciprocity. But `zhao_leg_i` with
  `(x, y) = (−e, f)` gives `(f·D / p) = −1`.
* **`killB`** (`m − n = pD²`): `A² = B² + pD²`, `A² + B² = C²`. `B` is even, `A = s² − t²`,
  `B = 2st`, `C = s² + t²`; `pD² − t⁴ = s²(s² − 6t²)`, `pD² − s⁴ = t²(t² − 6s²)` give `(s/p) = (t/p) = 1`,
  so `(B/p) = 1`; but `zhao_leg_2` with `(x, y) = (C, B)` gives `(B (s + t)² / p) = −1`.
* **`killC`** (`m + n = pC²`): `A² = B² + D²`, `A² + B² = pC²`. `A + B = W²` (coprime factors of
  `D²`), every odd prime `ℓ ∣ A` has `pC² ≡ B²`, so `(A/p) = 1`; but `zhao_leg_i` with
  `(x, y) = (B, A)` gives `(A W² / p) = −1`.

Tier `[propext, Quot.sound]`.
-/

namespace TDLean.Millennium.BSD.P1

open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Factor.Pure (euclid_lemma)
open TDLean.Millennium.BSD.CF

/-! ## 1. Natural-number helpers -/

theorem natZ_dvdP1 {l n : ℕ} (h : (l : ℤ) ∣ (n : ℤ)) : l ∣ n := Int.ofNat_dvd.mp h

theorem zdvd_natP1 {l n : ℕ} (h : l ∣ n) : (l : ℤ) ∣ (n : ℤ) := Int.ofNat_dvd.mpr h

/-- A prime dividing two coprime numbers is impossible. -/
theorem not_dvd_coprimeP1 {l a b : ℕ} (hl : IsPrime l) (h : Nat.Coprime a b) (ha : l ∣ a)
    (hb : l ∣ b) : False := by
  have h1 := Nat.dvd_gcd ha hb
  rw [Nat.Coprime.gcd_eq_one h] at h1
  have := Nat.le_of_dvd (by decide) h1
  have := hl.1
  omega

theorem dvd_of_dvd_sqP1 {l a : ℕ} (hl : IsPrime l) (h : l ∣ a ^ 2) : l ∣ a := by
  rw [sq] at h; exact (euclid_lemma hl a a h).elim id id

theorem coprime_sqP1 {a b : ℕ} (h : Nat.Coprime (a ^ 2) (b ^ 2)) : Nat.Coprime a b :=
  Nat.Coprime.coprime_dvd_right ⟨b, by ring⟩ (Nat.Coprime.coprime_dvd_left ⟨a, by ring⟩ h)

/-- Coprime factors with product `2b²`: one is `2·□`, the other `□`. -/
theorem split_two_sqP1 {e f b : ℕ} (h : Nat.Coprime e f) (hef : e * f = 2 * b ^ 2) :
    (∃ g k, e = 2 * g ^ 2 ∧ f = k ^ 2) ∨ (∃ g k, e = g ^ 2 ∧ f = 2 * k ^ 2) := by
  rcases euclid_lemma TDLean.Factor.Pure.two_prime e f ⟨b ^ 2, hef⟩ with ⟨e', rfl⟩ | ⟨f', rfl⟩
  · have h2 : e' * f = b ^ 2 := Nat.eq_of_mul_eq_mul_left (show 0 < 2 by decide) (by rw [← hef]; ring)
    obtain ⟨⟨g, hg⟩, ⟨k, hk⟩⟩ := sq2P (Nat.Coprime.coprime_dvd_left ⟨2, by ring⟩ h) h2
    exact Or.inl ⟨g, k, by rw [hg], hk⟩
  · have h2 : e * f' = b ^ 2 := Nat.eq_of_mul_eq_mul_left (show 0 < 2 by decide) (by rw [← hef]; ring)
    obtain ⟨⟨g, hg⟩, ⟨k, hk⟩⟩ := sq2P (Nat.Coprime.coprime_dvd_right ⟨2, by ring⟩ h) h2
    exact Or.inr ⟨g, k, hg, by rw [hk]⟩

/-- `gcd(A + B, A − B) = 1` for coprime `A ≥ B` with `A + B` odd. -/
theorem coprime_add_subP1 {k B : ℕ} (h : Nat.Coprime (B + k) B) (hodd : (B + k + B) % 2 = 1) :
    Nat.Coprime (B + k + B) k := by
  change Nat.gcd (B + k + B) k = 1
  have g1 : Nat.gcd (B + k + B) k ∣ B + k + B := Nat.gcd_dvd_left _ _
  have g2 : Nat.gcd (B + k + B) k ∣ k := Nat.gcd_dvd_right _ _
  generalize Nat.gcd (B + k + B) k = g at g1 g2
  have gB : g ∣ 2 * B := by
    have : g ∣ B + k + B - k := Nat.dvd_sub g1 g2
    rwa [show B + k + B - k = 2 * B by omega] at this
  have gA : g ∣ 2 * (B + k) := by
    have : g ∣ B + k + B + k := Nat.dvd_add g1 g2
    rwa [show B + k + B + k = 2 * (B + k) by omega] at this
  have g3 : g ∣ 2 * Nat.gcd (B + k) B := by
    rw [← Nat.gcd_mul_left]; exact Nat.dvd_gcd gA gB
  rw [Nat.Coprime.gcd_eq_one h, Nat.mul_one] at g3
  have hg2 : g ≤ 2 := Nat.le_of_dvd (by decide) g3
  have hg0 : g ≠ 0 := by
    intro e; subst e; obtain ⟨c, hc⟩ := g1; omega
  have hgne : g ≠ 2 := by
    intro e; subst e; obtain ⟨c, hc⟩ := g1; omega
  omega

theorem cast_eqP1 {a b : ℕ} (h : a = b) : (a : ℤ) = (b : ℤ) := congrArg _ h

/-! ## 2. Class `m + n = p·□` -/

theorem killC {p : ℕ} (hp : IsPrime p) (h8 : p % 8 = 1) (hZ : Zhao p) {A B C D : ℕ}
    (hAB : A ^ 2 = B ^ 2 + D ^ 2) (hpC : A ^ 2 + B ^ 2 = p * C ^ 2) (cop : Nat.Coprime A B)
    (hD : D % 2 = 1) : False := by
  have hp3 := three_leP1 hp h8
  -- parities: `A` odd, `B` even
  have k1 := sq_mod8P A
  have k2 := sq_mod8P B
  have k3 := sq_mod8P D
  have q1 := sq_parP A
  have q2 := sq_parP B
  have q3 := sq_parP D
  have hA2 : A % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one A with h | h
    · exfalso
      rcases Nat.mod_two_eq_zero_or_one B with h' | h'
      · exact not_dvd_coprimeP1 TDLean.Factor.Pure.two_prime cop (Nat.dvd_of_mod_eq_zero h)
          (Nat.dvd_of_mod_eq_zero h')
      · generalize A ^ 2 = X at *
        generalize B ^ 2 = Y at *
        generalize D ^ 2 = Z at *
        omega
    · exact h
  have hB2 : B % 2 = 0 := by
    generalize A ^ 2 = X at *
    generalize B ^ 2 = Y at *
    generalize D ^ 2 = Z at *
    omega
  -- `A = B + k`, `(A + B) k = D²`
  have hBA : B ≤ A := by
    rcases Nat.lt_or_ge A B with h | h
    · exfalso
      have := Nat.mul_self_lt_mul_self h
      rw [sq, sq] at hAB
      generalize D ^ 2 = Z at *
      omega
    · exact h
  obtain ⟨k, rfl⟩ : ∃ k, A = B + k := ⟨A - B, by omega⟩
  have hk : (B + k + B) * k = D ^ 2 := by
    have e : B ^ 2 + (B + k + B) * k = B ^ 2 + D ^ 2 := by rw [← hAB]; ring
    exact Nat.add_left_cancel e
  have hcop2 := coprime_add_subP1 cop (by omega)
  obtain ⟨⟨W, hW⟩, -⟩ := sq2P hcop2 hk
  -- `leg p A = 1`
  have hA0 : 0 < B + k := by omega
  have hlegA : leg p ((B + k : ℕ) : ℤ) = 1 := by
    refine leg_dvd_one hp h8 _ hA0 fun l hl hl3 hlA => ?_
    have hlB : ¬ l ∣ B := fun hlB => not_dvd_coprimeP1 hl cop hlA hlB
    have hlC : ¬ l ∣ C := by
      intro hlC
      apply hlB
      apply dvd_of_dvd_sqP1 hl
      have h1 : l ∣ (B + k) ^ 2 + B ^ 2 := by
        rw [hpC]; exact Nat.dvd_trans hlC ⟨p * C, by ring⟩
      exact (Nat.dvd_add_right (Nat.dvd_trans hlA ⟨B + k, by ring⟩)).mp h1
    refine leg_of_cong hl hl3 (D := (C : ℤ)) (T := (B : ℤ)) (fun h => hlC (natZ_dvdP1 h))
      (fun h => hlB (natZ_dvdP1 h)) ?_
    obtain ⟨c, hc⟩ := hlA
    have e := cast_eqP1 hpC
    have e' := cast_eqP1 hc
    push_cast at e e'
    exact ⟨c * c * l, by linear_combination -e + ((B : ℤ) + k + l * c) * e'⟩
  have hpA := not_dvd_of_leg_oneP1 hp hlegA
  have hz := zhao_leg_i hp h8 hZ (x := (B : ℤ)) (y := ((B + k : ℕ) : ℤ)) (by
    have e := cast_eqP1 hpC
    push_cast at e ⊢
    exact ⟨C ^ 2, by rw [← e]; ring⟩) hpA
  have hW' : (B : ℤ) + ((B + k : ℕ) : ℤ) = (W : ℤ) ^ 2 := by
    have := cast_eqP1 hW; push_cast at this ⊢; rw [← this]; ring
  rw [hW', leg_mul hp hp3, hlegA, Int.one_mul] at hz
  have := leg_sq_nonnegP1 hp hp3 (W : ℤ)
  omega

/-! ## 3. Class `m − n = p·□` -/

theorem killB {p : ℕ} (hp : IsPrime p) (h8 : p % 8 = 1) (hZ : Zhao p) {A B C D : ℕ}
    (hAB : A ^ 2 = B ^ 2 + p * D ^ 2) (hC : A ^ 2 + B ^ 2 = C ^ 2) (cop : Nat.Coprime A B)
    (hD : D % 2 = 1) (hB0 : 0 < B) : False := by
  have hp3 := three_leP1 hp h8
  have k1 := sq_mod8P A
  have k2 := sq_mod8P B
  have q1 := sq_parP A
  have q2 := sq_parP B
  have hpD : p * D ^ 2 % 8 = 1 := by
    have k3 := sq_mod8P D
    have q3 := sq_parP D
    rw [Nat.mul_mod, h8]
    generalize D ^ 2 = Z at *
    omega
  have hB2 : B % 2 = 0 := by
    generalize p * D ^ 2 = Y at *
    generalize A ^ 2 = X at *
    generalize B ^ 2 = Z at *
    omega
  obtain ⟨w, rfl⟩ : ∃ w, B = 2 * w := ⟨B / 2, by omega⟩
  have hw : 0 < w := by omega
  obtain ⟨s, t, hst, hAt, hwst, hCst⟩ := pyth_param hC cop hw
  have hs0 : 0 < s := by
    rcases Nat.eq_zero_or_pos s with e | e
    · rw [e, Nat.zero_mul] at hwst; omega
    · exact e
  have ht0 : 0 < t := by
    rcases Nat.eq_zero_or_pos t with e | e
    · rw [e, Nat.mul_zero] at hwst; omega
    · exact e
  -- integer forms
  have eA : (A : ℤ) = (s : ℤ) ^ 2 - (t : ℤ) ^ 2 := by
    have := cast_eqP1 hAt; push_cast at this; linear_combination this
  have eB : ((2 * w : ℕ) : ℤ) = 2 * (s : ℤ) * t := by
    have := cast_eqP1 hwst; push_cast at this ⊢; rw [this]; ring
  have eC : (C : ℤ) = (s : ℤ) ^ 2 + (t : ℤ) ^ 2 := by
    have := cast_eqP1 hCst; push_cast at this; exact this
  have eD : (p : ℤ) * (D : ℤ) ^ 2 = (A : ℤ) ^ 2 - ((2 * w : ℕ) : ℤ) ^ 2 := by
    have := cast_eqP1 hAB; push_cast at this ⊢; linear_combination -this
  -- `(s/p) = (t/p) = 1`
  have hlegs : ∀ (s t : ℕ), 0 < s → Nat.Coprime s t →
      (p : ℤ) * (D : ℤ) ^ 2 - ((t : ℤ) ^ 2) ^ 2 = (s : ℤ) ^ 2 * ((s : ℤ) ^ 2 - 6 * (t : ℤ) ^ 2) →
      leg p (s : ℤ) = 1 := by
    intro s t hs0 hst e
    refine leg_dvd_one hp h8 s hs0 fun l hl hl3 hls => ?_
    have hlt : ¬ (l : ℤ) ∣ (t : ℤ) ^ 2 := fun h =>
      not_dvd_coprimeP1 hl hst hls (dvd_of_dvd_sqP1 hl (natZ_dvdP1 (by push_cast; exact h)))
    have hdiv : (l : ℤ) ∣ (p : ℤ) * (D : ℤ) ^ 2 - ((t : ℤ) ^ 2) ^ 2 := by
      rw [e]; obtain ⟨c, hc⟩ := zdvd_natP1 hls
      exact ⟨c * (s : ℤ) * ((s : ℤ) ^ 2 - 6 * (t : ℤ) ^ 2), by rw [hc]; ring⟩
    have hlD : ¬ (l : ℤ) ∣ (D : ℤ) := by
      intro hlD
      obtain ⟨c, hc⟩ := hlD
      obtain ⟨d, hd⟩ := hdiv
      apply hlt
      rcases zdvd_mul hl ((t : ℤ) ^ 2) ((t : ℤ) ^ 2)
        ⟨p * c * c * l - d, by rw [← sq]; linear_combination -hd + (p : ℤ) * ((D : ℤ) + l * c) * hc⟩
        with h | h <;> exact h
    exact leg_of_cong hl hl3 hlD hlt hdiv
  have hls := hlegs s t hs0 hst (by rw [eD, eA, eB]; ring)
  have hlt := hlegs t s ht0 (Nat.Coprime.symm hst) (by rw [eD, eA, eB]; ring)
  have hlB : leg p ((2 * w : ℕ) : ℤ) = 1 := by
    rw [eB, leg_mul hp hp3, leg_mul hp hp3, leg_two_p1 hp h8, hls, hlt]; rfl
  have hpB := not_dvd_of_leg_oneP1 hp hlB
  have hz := zhao_leg_2 hp h8 hZ (x := (C : ℤ)) (y := ((2 * w : ℕ) : ℤ))
    ⟨D ^ 2, by rw [eC, eB]; rw [eA, eB] at eD; linear_combination -eD⟩ hpB
  rw [show (C : ℤ) + ((2 * w : ℕ) : ℤ) = ((s : ℤ) + t) ^ 2 by rw [eC, eB]; ring,
    leg_mul hp hp3, hlB, Int.one_mul] at hz
  have := leg_sq_nonnegP1 hp hp3 ((s : ℤ) + t)
  omega

/-! ## 4. Class `m = p·□` -/

theorem killA {p : ℕ} (hp : IsPrime p) (h8 : p % 8 = 1) (hZ : Zhao p) {A B C D : ℕ}
    (hm : p * A ^ 2 = B ^ 2 + D ^ 2) (hv : C ^ 2 = D ^ 2 + 2 * B ^ 2) (cop : Nat.Coprime D C)
    (hD : D % 2 = 1) (hB0 : 0 < B) : False := by
  have hp3 := three_leP1 hp h8
  have hDC : D < C := by
    have : 0 < B ^ 2 := Nat.pow_pos hB0
    exact sq_lt_sq' (by omega)
  obtain ⟨k, rfl⟩ : ∃ k, C = D + k := ⟨C - D, by omega⟩
  have hk : 2 * D * k + k ^ 2 = 2 * B ^ 2 := by
    have e : D ^ 2 + (2 * D * k + k ^ 2) = D ^ 2 + 2 * B ^ 2 := by rw [← hv]; ring
    exact Nat.add_left_cancel e
  have hk2 : k % 2 = 0 := by
    have := sq_parP k
    rw [show 2 * D * k = 2 * (D * k) by ring] at hk
    generalize D * k = Y at *
    generalize k ^ 2 = K at *
    generalize B ^ 2 = Z at *
    omega
  obtain ⟨e, rfl⟩ : ∃ e, k = 2 * e := ⟨k / 2, by omega⟩
  have hB2 : 2 * (e * (D + e)) = B ^ 2 := by
    have : 2 * (2 * (e * (D + e))) = 2 * B ^ 2 := by rw [← hk]; ring
    exact Nat.eq_of_mul_eq_mul_left (by decide) this
  have hBe : B % 2 = 0 := by
    have := sq_parP B
    generalize e * (D + e) = Y at *
    generalize B ^ 2 = Z at *
    omega
  obtain ⟨b, rfl⟩ : ∃ b, B = 2 * b := ⟨B / 2, by omega⟩
  have hef : e * (D + e) = 2 * b ^ 2 := by
    have : 2 * (e * (D + e)) = 2 * (2 * b ^ 2) := by rw [hB2]; ring
    exact Nat.eq_of_mul_eq_mul_left (by decide) this
  have cef : Nat.Coprime e (D + e) := by
    change Nat.gcd e (D + e) = 1
    have g1 : Nat.gcd e (D + e) ∣ e := Nat.gcd_dvd_left _ _
    have g2 : Nat.gcd e (D + e) ∣ D + e := Nat.gcd_dvd_right _ _
    generalize Nat.gcd e (D + e) = g at g1 g2
    have gD : g ∣ D := (Nat.dvd_add_left g1).mp g2
    have gC : g ∣ D + 2 * e := Nat.dvd_add gD (Nat.dvd_trans g1 ⟨2, by ring⟩)
    have := Nat.dvd_gcd gD gC
    rw [Nat.Coprime.gcd_eq_one cop] at this
    exact Nat.eq_one_of_dvd_one this
  generalize hf : D + e = f at hef cef
  -- `pA² = e² + f²`
  have hpef : (p : ℤ) * (A : ℤ) ^ 2 = (e : ℤ) ^ 2 + (f : ℤ) ^ 2 := by
    have e1 := cast_eqP1 hm
    have e2 := cast_eqP1 hef
    have e3 := cast_eqP1 hf
    push_cast at e1 e2 e3
    rw [← e3]; rw [← e3] at e2; linear_combination e1 - 2 * e2
  -- `p ∤ f`
  have hpf : ¬ (p : ℤ) ∣ (f : ℤ) := by
    intro hpf
    obtain ⟨c, hc⟩ := hpf
    have hpe : (p : ℤ) ∣ (e : ℤ) := by
      rcases zdvd_mul hp (e : ℤ) (e : ℤ) ⟨A ^ 2 - p * c ^ 2, by
        rw [hc] at hpef; linear_combination -hpef⟩ with h | h <;> exact h
    exact not_dvd_coprimeP1 hp cef (natZ_dvdP1 hpe) (natZ_dvdP1 ⟨c, hc⟩)
  -- `(f/p) = 1`
  have hlf : leg p (f : ℤ) = 1 := by
    rcases split_two_sqP1 cef hef with ⟨g, h, -, hfh⟩ | ⟨g, h, -, hfh⟩
    · rw [cast_eqP1 hfh] at hpf ⊢
      push_cast at hpf ⊢
      exact leg_sq hp hp3 _ fun hh => hpf (by obtain ⟨c, hc⟩ := hh; exact ⟨c * h, by rw [sq, hc]; ring⟩)
    · rw [cast_eqP1 hfh] at hpf ⊢
      push_cast at hpf ⊢
      rw [leg_mul hp hp3, leg_two_p1 hp h8, Int.one_mul]
      exact leg_sq hp hp3 _ fun hh => hpf (by obtain ⟨c, hc⟩ := hh; exact ⟨2 * c * h, by rw [sq, hc]; ring⟩)
  -- `(D/p) = 1`
  have hD0 : 0 < D := by omega
  have hlD : leg p (D : ℤ) = 1 := by
    refine leg_dvd_one hp h8 D hD0 fun l hl hl3 hlD => ?_
    have hlB : ¬ l ∣ 2 * b := by
      intro hlB
      apply not_dvd_coprimeP1 hl cop hlD
      apply dvd_of_dvd_sqP1 hl
      rw [hv]
      exact Nat.dvd_add (Nat.dvd_trans hlD ⟨D, by ring⟩) (Nat.dvd_trans hlB ⟨2 * (2 * b), by ring⟩)
    have hlA : ¬ l ∣ A := by
      intro hlA
      apply hlB
      apply dvd_of_dvd_sqP1 hl
      have h1 : l ∣ (2 * b) ^ 2 + D ^ 2 := by
        rw [← hm]; exact Nat.dvd_trans hlA ⟨p * A, by ring⟩
      exact (Nat.dvd_add_left (Nat.dvd_trans hlD ⟨D, by ring⟩)).mp h1
    refine leg_of_cong hl hl3 (D := (A : ℤ)) (T := ((2 * b : ℕ) : ℤ)) (fun h => hlA (natZ_dvdP1 h))
      (fun h => hlB (natZ_dvdP1 h)) ?_
    obtain ⟨c, hc⟩ := zdvd_natP1 hlD
    have e1 := cast_eqP1 hm
    push_cast at e1 ⊢
    exact ⟨c * D, by rw [e1, hc]; ring⟩
  -- the contradiction
  have hz := zhao_leg_i hp h8 hZ (x := -(e : ℤ)) (y := (f : ℤ)) ⟨A ^ 2, by rw [hpef]; ring⟩ hpf
  rw [show -(e : ℤ) + (f : ℤ) = (D : ℤ) by
      have e3 := cast_eqP1 hf; push_cast at e3; rw [← e3]; ring,
    leg_mul hp hp3, hlf, hlD] at hz
  exact absurd hz (by decide)

end TDLean.Millennium.BSD.P1
