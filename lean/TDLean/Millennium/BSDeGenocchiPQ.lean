import TDLean.Millennium.BSDeGenocchi

/-!
# Bastien for `2pq`: `y² = x³ − (2pq)²x` has rank `0` for distinct primes `p, q ≡ 5 (mod 8)`,
choice-free

For distinct primes `p ≡ q ≡ 5 (mod 8)` the only rational points of `E_{2pq} : y² = x³ − (2pq)²x` are
the 2-torsion points (`2pq` is not a congruent number, Bastien 1915). Projectively, on integers:

**`curve_points2PQ`**: `Y²Z = X³ − (2pq)²XZ²` with `Z ≠ 0` forces `Y = 0` and `X ∈ {0, 2pqZ, −2pqZ}`.

Route: `triE` (`BSDeGenocchi`) with the primitive case **`prim2PQ`** (`k = pq`). A primitive triangle has
pairwise coprime `u = m − n`, `v = m + n`, `m`, `n` with `uvmn = 2pq r²`; each is `s·□` with `s ∣ 2pq`.
* `m = 2m'` even: `u, v ≡ 1 (mod 4)` (`p ≡ q ≡ 1 mod 4`), but `u + v = 4m'`;
* `n = 2n'` even, 16 placements of `p` and `q` among `u, v, m, n'`:
  - `u, v` with different classes mod 8 (8 cases): `u + v = 2m` fails mod 8;
  - `m = pA², n' = qB²` (or `p ↔ q`): mod 16, as for `2p`;
  - `u = pqD²`, `v = pqC²`, `u = pD², v = qC²` (or `p ↔ q`): `(2/p) = −1` (`two_sqE`, `two_sq2E`)
    forces a common prime factor of two coprime factors;
  - `m = pqA²`: `C = D + 2t`, `t = τ²`, `D + t = σ²` and `σ⁴ + τ⁴ = pqA²`, but `−1` is not a fourth power
    mod `p ≡ 5 (mod 8)` (`quartE`: `σ^{p−1} ≡ −τ^{p−1}`, Fermat);
  - `n' = pqB²`: the descent `descentE`.

Tier `[propext, Quot.sound]`, on integers only.
-/

namespace TDLean.Millennium.BSD.CF

open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Factor.Pure (euclid_lemma)

/-! ## 1. Residue facts for `p ≡ 5 (mod 8)` -/

theorem leg_twoE {p : ℕ} (hp : IsPrime p) (h8 : p % 8 = 5) : leg p 2 = -1 := by
  rw [MCx.leg_two_mod8 hp (by omega), if_neg (by omega)]

/-- **`x² + p·z = 2y²` with `p ≡ 5 (mod 8)` forces `p ∣ y`** (`(2/p) = −1`). -/
theorem two_sqE {p : ℕ} (hp : IsPrime p) (h8 : p % 8 = 5) {x y z : ℕ} (h : x ^ 2 + p * z = 2 * y ^ 2) :
    p ∣ y := by
  have hZ := congrArg (Nat.cast : ℕ → ℤ) h
  push_cast at hZ
  exact nat_dvd_of_intPQ (nonresPQ hp (by omega) (leg_twoE hp h8) (x := (x : ℤ))
    ⟨-(z : ℤ), by linear_combination hZ⟩)

/-- **`x² = 2y² + p·z` with `p ≡ 5 (mod 8)` forces `p ∣ y`.** -/
theorem two_sq2E {p : ℕ} (hp : IsPrime p) (h8 : p % 8 = 5) {x y z : ℕ} (h : x ^ 2 = 2 * y ^ 2 + p * z) :
    p ∣ y := by
  have hZ := congrArg (Nat.cast : ℕ → ℤ) h
  push_cast at hZ
  exact nat_dvd_of_intPQ (nonresPQ hp (by omega) (leg_twoE hp h8) (x := (x : ℤ))
    ⟨(z : ℤ), by linear_combination hZ⟩)

theorem neg_pow_oddE (x : ℤ) (J : ℕ) : (-x) ^ (2 * J + 1) = -(x ^ (2 * J + 1)) := by
  rw [pow_succ, pow_succ, pow_mul, pow_mul, neg_sq]; ring

/-- **`−1` is not a fourth power mod `p ≡ 5 (mod 8)`**: `p ∣ σ⁴ + τ⁴` forces `p ∣ τ`. -/
theorem quartE {p : ℕ} (hp : IsPrime p) (h8 : p % 8 = 5) {σ τ : ℤ} (h : (p : ℤ) ∣ σ ^ 4 + τ ^ 4) :
    (p : ℤ) ∣ τ := by
  rcases Int.decEq (τ % (p : ℤ)) 0 with hτ | hτ
  case isTrue => exact Int.dvd_of_emod_eq_zero hτ
  exfalso
  have hτ' : ¬ (p : ℤ) ∣ τ := fun h => hτ (Int.emod_eq_zero_of_dvd h)
  have hσ' : ¬ (p : ℤ) ∣ σ := by
    intro hs
    apply hτ'
    have h4 : (p : ℤ) ∣ τ ^ 4 := by
      obtain ⟨c, hc⟩ := hs
      obtain ⟨d, hd⟩ := h
      rw [hc] at hd
      exact ⟨d - (p : ℤ) ^ 3 * c ^ 4, by linear_combination hd⟩
    rw [show τ ^ 4 = τ * (τ * (τ * τ)) by ring] at h4
    rcases zdvd_mul hp _ _ h4 with h1 | h1
    · exact h1
    rcases zdvd_mul hp _ _ h1 with h2 | h2
    · exact h2
    rcases zdvd_mul hp _ _ h2 with h3 | h3 <;> exact h3
  have fs := flt_unit hp σ hσ'
  have ft := flt_unit hp τ hτ'
  have hpe : p - 1 = 4 * (2 * ((p - 5) / 8) + 1) := by omega
  generalize (p - 5) / 8 = J at hpe
  rw [hpe] at fs ft
  have hc : Cg p (σ ^ 4) (-(τ ^ 4)) := by
    obtain ⟨d, hd⟩ := h; exact ⟨d, by linear_combination hd⟩
  obtain ⟨a, ha⟩ := cg_pow hc (2 * J + 1)
  rw [neg_pow_oddE, ← pow_mul, ← pow_mul] at ha
  obtain ⟨b, hb⟩ := fs
  obtain ⟨d, hd⟩ := ft
  have h2 : (p : ℤ) ∣ 2 := ⟨a - b - d, by linear_combination ha - hb - hd⟩
  exact not_dvd_small (p := p) (by omega) (by decide) (by decide) h2

/-- **The quartic case** `m = pqA²`: `C² + D² = 2pqA²`, `C² = D² + 4B²` with `gcd(D², C²) = 1` is
impossible for `p ≡ 5 (mod 8)`. -/
theorem quartCaseE {p q : ℕ} (hp : IsPrime p) (h8 : p % 8 = 5) {D C A B : ℕ}
    (hcop : Nat.Coprime (D ^ 2) (C ^ 2)) (h1 : C ^ 2 + D ^ 2 = 2 * (p * (q * A ^ 2)))
    (h2 : C ^ 2 = D ^ 2 + 4 * B ^ 2) : False := by
  have hp2 : 2 ≤ p := hp.1
  have hDC : D ≤ C := by
    rcases Nat.lt_or_ge C D with h' | h'
    · exfalso
      have : C ^ 2 < D ^ 2 := Nat.pow_lt_pow_left h' (by decide)
      omega
    · exact h'
  obtain ⟨j, hj⟩ : ∃ j, C = D + j := ⟨C - D, by omega⟩
  have hj2 : j % 2 = 0 := by
    have e3 : D ^ 2 + 4 * B ^ 2 = D ^ 2 + 2 * (D * j) + j ^ 2 := by rw [← h2, hj]; ring
    have := sq_parP j
    generalize D ^ 2 = Y at *
    generalize D * j = Z at *
    generalize j ^ 2 = K at *
    generalize B ^ 2 = W at *
    omega
  obtain ⟨t, rfl⟩ : ∃ t, j = 2 * t := ⟨j / 2, by omega⟩
  subst hj
  have hB : t * (D + t) = B ^ 2 := by
    have e4 : D ^ 2 + 4 * B ^ 2 = D ^ 2 + 4 * (t * (D + t)) := by rw [← h2]; ring
    generalize t * (D + t) = T at *
    generalize B ^ 2 = W at *
    omega
  have hS : (D + t) ^ 2 + t ^ 2 = p * (q * A ^ 2) := by
    have e5 : 2 * ((D + t) ^ 2 + t ^ 2) = 2 * (p * (q * A ^ 2)) := by rw [← h1]; ring
    exact Nat.eq_of_mul_eq_mul_left (by decide) e5
  -- `gcd(t, D + t) = 1`
  have ctD : Nat.Coprime t (D + t) := by
    change Nat.gcd t (D + t) = 1
    have g1 : Nat.gcd t (D + t) ∣ t := Nat.gcd_dvd_left _ _
    have g2 : Nat.gcd t (D + t) ∣ D + t := Nat.gcd_dvd_right _ _
    generalize Nat.gcd t (D + t) = g at g1 g2 ⊢
    have gD : g ∣ D := (Nat.dvd_add_left g1).mp g2
    have gC : g ∣ D + 2 * t := Nat.dvd_add gD (Nat.dvd_trans g1 ⟨2, Nat.mul_comm _ _⟩)
    have := Nat.dvd_gcd (dvd_sq_ofPQ gD) (dvd_sq_ofPQ gC)
    rw [Nat.Coprime.gcd_eq_one hcop] at this
    exact Nat.eq_one_of_dvd_one this
  obtain ⟨⟨τ, hτ⟩, ⟨σ, hσ⟩⟩ := sq2P ctD hB
  have hq4 : (p : ℤ) ∣ (σ : ℤ) ^ 4 + (τ : ℤ) ^ 4 := by
    have e6 := congrArg (Nat.cast : ℕ → ℤ) hS
    rw [hσ, hτ] at e6
    push_cast at e6
    exact ⟨(q : ℤ) * (A : ℤ) ^ 2, by linear_combination e6⟩
  have hpτ := nat_dvd_of_intPQ (quartE hp h8 hq4)
  have hpt : p ∣ t := by rw [hτ]; exact dvd_sq_ofPQ hpτ
  have hpσ4 : (p : ℤ) ∣ (σ : ℤ) ^ 4 := by
    obtain ⟨d, hd⟩ := hpτ
    have hd' : (τ : ℤ) = (p : ℤ) * (d : ℤ) := by rw [hd]; push_cast; ring
    obtain ⟨c, hc⟩ := hq4
    rw [hd'] at hc
    exact ⟨c - (p : ℤ) ^ 3 * (d : ℤ) ^ 4, by linear_combination hc⟩
  have hpσ : p ∣ σ := by
    have h4 : (p : ℤ) ∣ (σ : ℤ) * ((σ : ℤ) * ((σ : ℤ) * (σ : ℤ))) := by
      rw [show (σ : ℤ) * ((σ : ℤ) * ((σ : ℤ) * (σ : ℤ))) = (σ : ℤ) ^ 4 by ring]; exact hpσ4
    apply nat_dvd_of_intPQ
    rcases zdvd_mul hp _ _ h4 with h1 | h1
    · exact h1
    rcases zdvd_mul hp _ _ h1 with h2 | h2
    · exact h2
    rcases zdvd_mul hp _ _ h2 with h3 | h3 <;> exact h3
  have hpDt : p ∣ D + t := by rw [hσ]; exact dvd_sq_ofPQ hpσ
  exact copr_contraPQ hp2 ctD hpt hpDt

/-- `e² ∣ 2pq` forces `e = 1` for distinct odd primes `p, q`. -/
theorem sq_dvd_twoPQE {p q : ℕ} (hp : IsPrime p) (hq : IsPrime q) (hp2 : p % 2 = 1) (hq2 : q % 2 = 1)
    (hpq : p ≠ q) {e : ℕ} (h : e ^ 2 ∣ 2 * (p * q)) : e = 1 := by
  have hp0 : 0 < p := by omega
  have hpe : ¬ p ∣ e := by
    intro hd
    obtain ⟨k, rfl⟩ := hd
    obtain ⟨t, ht⟩ := h
    have e2 : p * (p * (k ^ 2 * t)) = p * (2 * q) := by
      rw [show p * (p * (k ^ 2 * t)) = (p * k) ^ 2 * t by ring, ← ht]; ring
    have h2q : p ∣ 2 * q := ⟨k ^ 2 * t, (Nat.eq_of_mul_eq_mul_left hp0 e2).symm⟩
    rcases euclid_lemma hp _ _ h2q with h2 | h2
    · have := Nat.le_of_dvd (by decide) h2; have := hp.1; omega
    · rcases hq.2 p h2 with h3 | h3
      · have := hp.1; omega
      · exact hpq h3
  have hcop : Nat.Coprime (e ^ 2) p := by
    rcases hp.2 _ (Nat.gcd_dvd_right (e ^ 2) p) with h1 | h1
    · exact h1
    · exfalso
      have h2 : p ∣ e ^ 2 := by
        have := Nat.gcd_dvd_left (e ^ 2) p
        rw [h1] at this; exact this
      rw [sq] at h2
      rcases euclid_lemma hp _ _ h2 with h3 | h3 <;> exact hpe h3
  have h2 : e ^ 2 ∣ 2 * q := Nat.Coprime.dvd_of_dvd_mul_left hcop (by
    rw [show p * (2 * q) = 2 * (p * q) by ring]; exact h)
  exact sq_dvd_twoP hq hq2 h2

/-! ## 2. The primitive case for `2pq` -/

set_option maxHeartbeats 4000000 in
/-- **The primitive case for `2pq`, `p ≡ q ≡ 5 (mod 8)`.** -/
theorem prim2PQ {p q : ℕ} (hp : IsPrime p) (hq : IsPrime q) (hp8 : p % 8 = 5) (hq8 : q % 8 = 5) :
    PrimE (p * q) := by
  intro c ih a w r h hcop hab hr
  have hp2 : 2 ≤ p := hp.1
  have hq2 : 2 ≤ q := hq.1
  have hpq0 : 0 < p * q := Nat.mul_pos (by omega) (by omega)
  obtain ⟨n, u, v, hn0, hu2, hv, hprod, cuv, cum, cun, cvm, cvn, cmn, hc⟩ :=
    factorsE hpq0 h hcop hab hr
  have hv2 : v % 2 = 1 := by omega
  have hp4 : p % 4 = 1 := by omega
  have hq4 : q % 4 = 1 := by omega
  have hpq8 : (p * q) % 8 = 1 := by rw [Nat.mul_mod, hp8, hq8]
  have hpq4 : (p * q) % 4 = 1 := by omega
  obtain ⟨n', hn' | hn'⟩ := split2 n
  · -- `n = 2n'` even, `m` odd
    subst hn'
    have hm2 : (2 * n' + u) % 2 = 1 := by omega
    have hprod' : u * v * (2 * n' + u) * n' = p * (q * r ^ 2) := Nat.eq_of_mul_eq_mul_left
      (by decide : 0 < 2) (by rw [show 2 * (p * (q * r ^ 2)) = 2 * (p * q) * r ^ 2 by ring, ← hprod]; ring)
    have dn : n' ∣ 2 * n' := ⟨2, Nat.mul_comm _ _⟩
    have cun' := Nat.Coprime.coprime_dvd_right dn cun
    have cvn' := Nat.Coprime.coprime_dvd_right dn cvn
    have cmn' := Nat.Coprime.coprime_dvd_right dn cmn
    rcases split4PQ hp hprod' with ⟨f, hf, e⟩ | ⟨f, hf, e⟩ | ⟨f, hf, e⟩ | ⟨f, hf, e⟩
    · rcases split4PQ hq e with ⟨g, hg, e'⟩ | ⟨g, hg, e'⟩ | ⟨g, hg, e'⟩ | ⟨g, hg, e'⟩
      · obtain ⟨D, C, A, B, hD, hC, hA, hB⟩ := sq4_dvdPQ cuv cum cun' cvm cvn' cmn' (dvd_pqPQ hf hg) dvd_rfl dvd_rfl dvd_rfl e'
        have hu' : u = (p * q) * D ^ 2 := by rw [hf, hg, hD]; ring
        have hv' : v = 1 * C ^ 2 := by rw [hC, Nat.one_mul]
        have hm' : 2 * n' + u = 1 * A ^ 2 := by rw [hA, Nat.one_mul]
        have hn'' : n' = 1 * B ^ 2 := by rw [hB, Nat.one_mul]
        have h1 : C ^ 2 + p * (q * D ^ 2) = 2 * A ^ 2 := by
          rw [Nat.one_mul] at hv' hm'
          rw [show p * (q * D ^ 2) = p * q * D ^ 2 by ring, ← hv', ← hu', ← hm']; omega
        have hpA := two_sqE hp hp8 h1
        exact copr_contraPQ hp2 cum ⟨q * D ^ 2, by rw [hu']; ring⟩ (by rw [hm', Nat.one_mul]; exact dvd_sq_ofPQ hpA)
      · obtain ⟨D, C, A, B, hD, hC, hA, hB⟩ := sq4_dvdPQ cuv cum cun' cvm cvn' cmn' (dvd_pPQ hf) (dvd_pPQ hg) dvd_rfl dvd_rfl e'
        have hu' : u = p * D ^ 2 := by rw [hf, hD]
        have hv' : v = q * C ^ 2 := by rw [hg, hC]
        have hm' : 2 * n' + u = 1 * A ^ 2 := by rw [hA, Nat.one_mul]
        have hn'' : n' = 1 * B ^ 2 := by rw [hB, Nat.one_mul]
        have h1 : A ^ 2 = 2 * B ^ 2 + p * D ^ 2 := by
          rw [Nat.one_mul] at hm' hn''
          rw [← hm', ← hn'', ← hu']
        have hpB := two_sq2E hp hp8 h1
        exact copr_contraPQ hp2 cun' ⟨D ^ 2, hu'⟩ (by rw [hn'', Nat.one_mul]; exact dvd_sq_ofPQ hpB)
      · obtain ⟨D, C, A, B, hD, hC, hA, hB⟩ := sq4_dvdPQ cuv cum cun' cvm cvn' cmn' (dvd_pPQ hf) dvd_rfl (dvd_pPQ hg) dvd_rfl e'
        have hu' : u = p * D ^ 2 := by rw [hf, hD]
        have hv' : v = 1 * C ^ 2 := by rw [hC, Nat.one_mul]
        have hm' : 2 * n' + u = q * A ^ 2 := by rw [hg, hA]
        have hn'' : n' = 1 * B ^ 2 := by rw [hB, Nat.one_mul]
        have k1 := smod8E p D
        have k2 := smod8E 1 C
        have k3 := smod8E q A
        generalize p * D ^ 2 = X1 at *
        generalize 1 * C ^ 2 = X2 at *
        generalize q * A ^ 2 = X3 at *
        generalize p * q = P at *
        omega
      · obtain ⟨D, C, A, B, hD, hC, hA, hB⟩ := sq4_dvdPQ cuv cum cun' cvm cvn' cmn' (dvd_pPQ hf) dvd_rfl dvd_rfl (dvd_pPQ hg) e'
        have hu' : u = p * D ^ 2 := by rw [hf, hD]
        have hv' : v = 1 * C ^ 2 := by rw [hC, Nat.one_mul]
        have hm' : 2 * n' + u = 1 * A ^ 2 := by rw [hA, Nat.one_mul]
        have hn'' : n' = q * B ^ 2 := by rw [hg, hB]
        have k1 := smod8E p D
        have k2 := smod8E 1 C
        have k3 := smod8E 1 A
        generalize p * D ^ 2 = X1 at *
        generalize 1 * C ^ 2 = X2 at *
        generalize 1 * A ^ 2 = X3 at *
        generalize p * q = P at *
        omega
    · rcases split4PQ hq e with ⟨g, hg, e'⟩ | ⟨g, hg, e'⟩ | ⟨g, hg, e'⟩ | ⟨g, hg, e'⟩
      · obtain ⟨D, C, A, B, hD, hC, hA, hB⟩ := sq4_dvdPQ cuv cum cun' cvm cvn' cmn' (dvd_pPQ hg) (dvd_pPQ hf) dvd_rfl dvd_rfl e'
        have hu' : u = q * D ^ 2 := by rw [hg, hD]
        have hv' : v = p * C ^ 2 := by rw [hf, hC]
        have hm' : 2 * n' + u = 1 * A ^ 2 := by rw [hA, Nat.one_mul]
        have hn'' : n' = 1 * B ^ 2 := by rw [hB, Nat.one_mul]
        have h1 : A ^ 2 = 2 * B ^ 2 + q * D ^ 2 := by
          rw [Nat.one_mul] at hm' hn''
          rw [← hm', ← hn'', ← hu']
        have hqB := two_sq2E hq hq8 h1
        exact copr_contraPQ hq2 cun' ⟨D ^ 2, hu'⟩ (by rw [hn'', Nat.one_mul]; exact dvd_sq_ofPQ hqB)
      · obtain ⟨D, C, A, B, hD, hC, hA, hB⟩ := sq4_dvdPQ cuv cum cun' cvm cvn' cmn' dvd_rfl (dvd_pqPQ hf hg) dvd_rfl dvd_rfl e'
        have hu' : u = 1 * D ^ 2 := by rw [hD, Nat.one_mul]
        have hv' : v = (p * q) * C ^ 2 := by rw [hf, hg, hC]; ring
        have hm' : 2 * n' + u = 1 * A ^ 2 := by rw [hA, Nat.one_mul]
        have hn'' : n' = 1 * B ^ 2 := by rw [hB, Nat.one_mul]
        have h1 : D ^ 2 + p * (q * C ^ 2) = 2 * A ^ 2 := by
          rw [Nat.one_mul] at hu' hm'
          rw [show p * (q * C ^ 2) = p * q * C ^ 2 by ring, ← hv', ← hu', ← hm']; omega
        have hpA := two_sqE hp hp8 h1
        exact copr_contraPQ hp2 cvm ⟨q * C ^ 2, by rw [hv']; ring⟩ (by rw [hm', Nat.one_mul]; exact dvd_sq_ofPQ hpA)
      · obtain ⟨D, C, A, B, hD, hC, hA, hB⟩ := sq4_dvdPQ cuv cum cun' cvm cvn' cmn' dvd_rfl (dvd_pPQ hf) (dvd_pPQ hg) dvd_rfl e'
        have hu' : u = 1 * D ^ 2 := by rw [hD, Nat.one_mul]
        have hv' : v = p * C ^ 2 := by rw [hf, hC]
        have hm' : 2 * n' + u = q * A ^ 2 := by rw [hg, hA]
        have hn'' : n' = 1 * B ^ 2 := by rw [hB, Nat.one_mul]
        have k1 := smod8E 1 D
        have k2 := smod8E p C
        have k3 := smod8E q A
        generalize 1 * D ^ 2 = X1 at *
        generalize p * C ^ 2 = X2 at *
        generalize q * A ^ 2 = X3 at *
        generalize p * q = P at *
        omega
      · obtain ⟨D, C, A, B, hD, hC, hA, hB⟩ := sq4_dvdPQ cuv cum cun' cvm cvn' cmn' dvd_rfl (dvd_pPQ hf) dvd_rfl (dvd_pPQ hg) e'
        have hu' : u = 1 * D ^ 2 := by rw [hD, Nat.one_mul]
        have hv' : v = p * C ^ 2 := by rw [hf, hC]
        have hm' : 2 * n' + u = 1 * A ^ 2 := by rw [hA, Nat.one_mul]
        have hn'' : n' = q * B ^ 2 := by rw [hg, hB]
        have k1 := smod8E 1 D
        have k2 := smod8E p C
        have k3 := smod8E 1 A
        generalize 1 * D ^ 2 = X1 at *
        generalize p * C ^ 2 = X2 at *
        generalize 1 * A ^ 2 = X3 at *
        generalize p * q = P at *
        omega
    · rcases split4PQ hq e with ⟨g, hg, e'⟩ | ⟨g, hg, e'⟩ | ⟨g, hg, e'⟩ | ⟨g, hg, e'⟩
      · obtain ⟨D, C, A, B, hD, hC, hA, hB⟩ := sq4_dvdPQ cuv cum cun' cvm cvn' cmn' (dvd_pPQ hg) dvd_rfl (dvd_pPQ hf) dvd_rfl e'
        have hu' : u = q * D ^ 2 := by rw [hg, hD]
        have hv' : v = 1 * C ^ 2 := by rw [hC, Nat.one_mul]
        have hm' : 2 * n' + u = p * A ^ 2 := by rw [hf, hA]
        have hn'' : n' = 1 * B ^ 2 := by rw [hB, Nat.one_mul]
        have k1 := smod8E q D
        have k2 := smod8E 1 C
        have k3 := smod8E p A
        generalize q * D ^ 2 = X1 at *
        generalize 1 * C ^ 2 = X2 at *
        generalize p * A ^ 2 = X3 at *
        generalize p * q = P at *
        omega
      · obtain ⟨D, C, A, B, hD, hC, hA, hB⟩ := sq4_dvdPQ cuv cum cun' cvm cvn' cmn' dvd_rfl (dvd_pPQ hg) (dvd_pPQ hf) dvd_rfl e'
        have hu' : u = 1 * D ^ 2 := by rw [hD, Nat.one_mul]
        have hv' : v = q * C ^ 2 := by rw [hg, hC]
        have hm' : 2 * n' + u = p * A ^ 2 := by rw [hf, hA]
        have hn'' : n' = 1 * B ^ 2 := by rw [hB, Nat.one_mul]
        have k1 := smod8E 1 D
        have k2 := smod8E q C
        have k3 := smod8E p A
        generalize 1 * D ^ 2 = X1 at *
        generalize q * C ^ 2 = X2 at *
        generalize p * A ^ 2 = X3 at *
        generalize p * q = P at *
        omega
      · obtain ⟨D, C, A, B, hD, hC, hA, hB⟩ := sq4_dvdPQ cuv cum cun' cvm cvn' cmn' dvd_rfl dvd_rfl (dvd_pqPQ hf hg) dvd_rfl e'
        have hu' : u = 1 * D ^ 2 := by rw [hD, Nat.one_mul]
        have hv' : v = 1 * C ^ 2 := by rw [hC, Nat.one_mul]
        have hm' : 2 * n' + u = (p * q) * A ^ 2 := by rw [hf, hg, hA]; ring
        have hn'' : n' = 1 * B ^ 2 := by rw [hB, Nat.one_mul]
        rw [Nat.one_mul] at hu' hv' hn''
        refine quartCaseE hp hp8 (q := q) (D := D) (C := C) (A := A) (B := B) (by rw [← hu', ← hv']; exact cuv) ?_ ?_
        · rw [show p * (q * A ^ 2) = p * q * A ^ 2 by ring, ← hu', ← hv', ← hm']; omega
        · rw [← hu', ← hv', ← hn'']; omega
      · obtain ⟨D, C, A, B, hD, hC, hA, hB⟩ := sq4_dvdPQ cuv cum cun' cvm cvn' cmn' dvd_rfl dvd_rfl (dvd_pPQ hf) (dvd_pPQ hg) e'
        have hu' : u = 1 * D ^ 2 := by rw [hD, Nat.one_mul]
        have hv' : v = 1 * C ^ 2 := by rw [hC, Nat.one_mul]
        have hm' : 2 * n' + u = p * A ^ 2 := by rw [hf, hA]
        have hn'' : n' = q * B ^ 2 := by rw [hg, hB]
        rw [Nat.one_mul] at hu' hv'
        have k1 := smod8E p A
        have k4 := smod8E q B
        have k2 := osq16E (sq_odd_ofE (D := D) (by rw [← hu']; exact hu2))
        have k3 := osq16E (sq_odd_ofE (D := C) (by rw [← hv']; exact hv2))
        generalize p * A ^ 2 = X3 at *
        generalize q * B ^ 2 = X4 at *
        generalize D ^ 2 = Y at *
        generalize C ^ 2 = Z at *
        generalize p * q = P at *
        omega
    · rcases split4PQ hq e with ⟨g, hg, e'⟩ | ⟨g, hg, e'⟩ | ⟨g, hg, e'⟩ | ⟨g, hg, e'⟩
      · obtain ⟨D, C, A, B, hD, hC, hA, hB⟩ := sq4_dvdPQ cuv cum cun' cvm cvn' cmn' (dvd_pPQ hg) dvd_rfl dvd_rfl (dvd_pPQ hf) e'
        have hu' : u = q * D ^ 2 := by rw [hg, hD]
        have hv' : v = 1 * C ^ 2 := by rw [hC, Nat.one_mul]
        have hm' : 2 * n' + u = 1 * A ^ 2 := by rw [hA, Nat.one_mul]
        have hn'' : n' = p * B ^ 2 := by rw [hf, hB]
        have k1 := smod8E q D
        have k2 := smod8E 1 C
        have k3 := smod8E 1 A
        generalize q * D ^ 2 = X1 at *
        generalize 1 * C ^ 2 = X2 at *
        generalize 1 * A ^ 2 = X3 at *
        generalize p * q = P at *
        omega
      · obtain ⟨D, C, A, B, hD, hC, hA, hB⟩ := sq4_dvdPQ cuv cum cun' cvm cvn' cmn' dvd_rfl (dvd_pPQ hg) dvd_rfl (dvd_pPQ hf) e'
        have hu' : u = 1 * D ^ 2 := by rw [hD, Nat.one_mul]
        have hv' : v = q * C ^ 2 := by rw [hg, hC]
        have hm' : 2 * n' + u = 1 * A ^ 2 := by rw [hA, Nat.one_mul]
        have hn'' : n' = p * B ^ 2 := by rw [hf, hB]
        have k1 := smod8E 1 D
        have k2 := smod8E q C
        have k3 := smod8E 1 A
        generalize 1 * D ^ 2 = X1 at *
        generalize q * C ^ 2 = X2 at *
        generalize 1 * A ^ 2 = X3 at *
        generalize p * q = P at *
        omega
      · obtain ⟨D, C, A, B, hD, hC, hA, hB⟩ := sq4_dvdPQ cuv cum cun' cvm cvn' cmn' dvd_rfl dvd_rfl (dvd_pPQ hg) (dvd_pPQ hf) e'
        have hu' : u = 1 * D ^ 2 := by rw [hD, Nat.one_mul]
        have hv' : v = 1 * C ^ 2 := by rw [hC, Nat.one_mul]
        have hm' : 2 * n' + u = q * A ^ 2 := by rw [hg, hA]
        have hn'' : n' = p * B ^ 2 := by rw [hf, hB]
        rw [Nat.one_mul] at hu' hv'
        have k1 := smod8E q A
        have k4 := smod8E p B
        have k2 := osq16E (sq_odd_ofE (D := D) (by rw [← hu']; exact hu2))
        have k3 := osq16E (sq_odd_ofE (D := C) (by rw [← hv']; exact hv2))
        generalize q * A ^ 2 = X3 at *
        generalize p * B ^ 2 = X4 at *
        generalize D ^ 2 = Y at *
        generalize C ^ 2 = Z at *
        generalize p * q = P at *
        omega
      · obtain ⟨D, C, A, B, hD, hC, hA, hB⟩ := sq4_dvdPQ cuv cum cun' cvm cvn' cmn' dvd_rfl dvd_rfl dvd_rfl (dvd_pqPQ hf hg) e'
        have hu' : u = 1 * D ^ 2 := by rw [hD, Nat.one_mul]
        have hv' : v = 1 * C ^ 2 := by rw [hC, Nat.one_mul]
        have hm' : 2 * n' + u = 1 * A ^ 2 := by rw [hA, Nat.one_mul]
        have hn'' : n' = (p * q) * B ^ 2 := by rw [hf, hg, hB]; ring
        rw [Nat.one_mul] at hu' hv' hm'
        obtain ⟨s, t, hst, harea, hB0, hlt⟩ := descentE (k := p * q) hc hv hn0 hu' hv' hm' (by rw [hn''])
        exact ih A hlt s t B 2 hst harea hB0 (by decide)

  · -- `n` odd, `m = n + u = 2m'` even: `u + v = 4m'` with `u ≡ v ≡ 1 (mod 4)`
    obtain ⟨m', hm'⟩ : ∃ m', n + u = 2 * m' := ⟨(n + u) / 2, by omega⟩
    have hprod' : u * v * m' * n = p * (q * r ^ 2) := Nat.eq_of_mul_eq_mul_left
      (by decide : 0 < 2) (by rw [show 2 * (p * (q * r ^ 2)) = 2 * (p * q) * r ^ 2 by ring, ← hprod, hm']; ring)
    have dm : m' ∣ n + u := ⟨2, by rw [hm']; ring⟩
    have cum' := Nat.Coprime.coprime_dvd_right dm cum
    have cvm' := Nat.Coprime.coprime_dvd_right dm cvm
    have cmn' := Nat.Coprime.coprime_dvd_left dm cmn
    have key : u % 4 = 1 → v % 4 = 1 → False := fun h1 h2 => by omega
    rcases split4PQ hp hprod' with ⟨f, hf, e⟩ | ⟨f, hf, e⟩ | ⟨f, hf, e⟩ | ⟨f, hf, e⟩
    · rcases split4PQ hq e with ⟨g, hg, e'⟩ | ⟨g, hg, e'⟩ | ⟨g, hg, e'⟩ | ⟨g, hg, e'⟩
      · obtain ⟨D, C, A, B, hD, hC, hA, hB⟩ := sq4_dvdPQ cuv cum' cun cvm' cvn cmn' (dvd_pqPQ hf hg) dvd_rfl dvd_rfl dvd_rfl e'
        exact key (mod4E (s := p * q) (D := D) hpq4 (by rw [hf, hg, hD]; ring) hu2) (mod4E rfl (by rw [hC, Nat.one_mul]) hv2)
      · obtain ⟨D, C, A, B, hD, hC, hA, hB⟩ := sq4_dvdPQ cuv cum' cun cvm' cvn cmn' (dvd_pPQ hf) (dvd_pPQ hg) dvd_rfl dvd_rfl e'
        exact key (mod4E hp4 (by rw [hf, hD]) hu2) (mod4E hq4 (by rw [hg, hC]) hv2)
      · obtain ⟨D, C, A, B, hD, hC, hA, hB⟩ := sq4_dvdPQ cuv cum' cun cvm' cvn cmn' (dvd_pPQ hf) dvd_rfl (dvd_pPQ hg) dvd_rfl e'
        exact key (mod4E hp4 (by rw [hf, hD]) hu2) (mod4E rfl (by rw [hC, Nat.one_mul]) hv2)
      · obtain ⟨D, C, A, B, hD, hC, hA, hB⟩ := sq4_dvdPQ cuv cum' cun cvm' cvn cmn' (dvd_pPQ hf) dvd_rfl dvd_rfl (dvd_pPQ hg) e'
        exact key (mod4E hp4 (by rw [hf, hD]) hu2) (mod4E rfl (by rw [hC, Nat.one_mul]) hv2)
    · rcases split4PQ hq e with ⟨g, hg, e'⟩ | ⟨g, hg, e'⟩ | ⟨g, hg, e'⟩ | ⟨g, hg, e'⟩
      · obtain ⟨D, C, A, B, hD, hC, hA, hB⟩ := sq4_dvdPQ cuv cum' cun cvm' cvn cmn' (dvd_pPQ hg) (dvd_pPQ hf) dvd_rfl dvd_rfl e'
        exact key (mod4E hq4 (by rw [hg, hD]) hu2) (mod4E hp4 (by rw [hf, hC]) hv2)
      · obtain ⟨D, C, A, B, hD, hC, hA, hB⟩ := sq4_dvdPQ cuv cum' cun cvm' cvn cmn' dvd_rfl (dvd_pqPQ hf hg) dvd_rfl dvd_rfl e'
        exact key (mod4E rfl (by rw [hD, Nat.one_mul]) hu2) (mod4E (s := p * q) (D := C) hpq4 (by rw [hf, hg, hC]; ring) hv2)
      · obtain ⟨D, C, A, B, hD, hC, hA, hB⟩ := sq4_dvdPQ cuv cum' cun cvm' cvn cmn' dvd_rfl (dvd_pPQ hf) (dvd_pPQ hg) dvd_rfl e'
        exact key (mod4E rfl (by rw [hD, Nat.one_mul]) hu2) (mod4E hp4 (by rw [hf, hC]) hv2)
      · obtain ⟨D, C, A, B, hD, hC, hA, hB⟩ := sq4_dvdPQ cuv cum' cun cvm' cvn cmn' dvd_rfl (dvd_pPQ hf) dvd_rfl (dvd_pPQ hg) e'
        exact key (mod4E rfl (by rw [hD, Nat.one_mul]) hu2) (mod4E hp4 (by rw [hf, hC]) hv2)
    · rcases split4PQ hq e with ⟨g, hg, e'⟩ | ⟨g, hg, e'⟩ | ⟨g, hg, e'⟩ | ⟨g, hg, e'⟩
      · obtain ⟨D, C, A, B, hD, hC, hA, hB⟩ := sq4_dvdPQ cuv cum' cun cvm' cvn cmn' (dvd_pPQ hg) dvd_rfl (dvd_pPQ hf) dvd_rfl e'
        exact key (mod4E hq4 (by rw [hg, hD]) hu2) (mod4E rfl (by rw [hC, Nat.one_mul]) hv2)
      · obtain ⟨D, C, A, B, hD, hC, hA, hB⟩ := sq4_dvdPQ cuv cum' cun cvm' cvn cmn' dvd_rfl (dvd_pPQ hg) (dvd_pPQ hf) dvd_rfl e'
        exact key (mod4E rfl (by rw [hD, Nat.one_mul]) hu2) (mod4E hq4 (by rw [hg, hC]) hv2)
      · obtain ⟨D, C, A, B, hD, hC, hA, hB⟩ := sq4_dvdPQ cuv cum' cun cvm' cvn cmn' dvd_rfl dvd_rfl (dvd_pqPQ hf hg) dvd_rfl e'
        exact key (mod4E rfl (by rw [hD, Nat.one_mul]) hu2) (mod4E rfl (by rw [hC, Nat.one_mul]) hv2)
      · obtain ⟨D, C, A, B, hD, hC, hA, hB⟩ := sq4_dvdPQ cuv cum' cun cvm' cvn cmn' dvd_rfl dvd_rfl (dvd_pPQ hf) (dvd_pPQ hg) e'
        exact key (mod4E rfl (by rw [hD, Nat.one_mul]) hu2) (mod4E rfl (by rw [hC, Nat.one_mul]) hv2)
    · rcases split4PQ hq e with ⟨g, hg, e'⟩ | ⟨g, hg, e'⟩ | ⟨g, hg, e'⟩ | ⟨g, hg, e'⟩
      · obtain ⟨D, C, A, B, hD, hC, hA, hB⟩ := sq4_dvdPQ cuv cum' cun cvm' cvn cmn' (dvd_pPQ hg) dvd_rfl dvd_rfl (dvd_pPQ hf) e'
        exact key (mod4E hq4 (by rw [hg, hD]) hu2) (mod4E rfl (by rw [hC, Nat.one_mul]) hv2)
      · obtain ⟨D, C, A, B, hD, hC, hA, hB⟩ := sq4_dvdPQ cuv cum' cun cvm' cvn cmn' dvd_rfl (dvd_pPQ hg) dvd_rfl (dvd_pPQ hf) e'
        exact key (mod4E rfl (by rw [hD, Nat.one_mul]) hu2) (mod4E hq4 (by rw [hg, hC]) hv2)
      · obtain ⟨D, C, A, B, hD, hC, hA, hB⟩ := sq4_dvdPQ cuv cum' cun cvm' cvn cmn' dvd_rfl dvd_rfl (dvd_pPQ hg) (dvd_pPQ hf) e'
        exact key (mod4E rfl (by rw [hD, Nat.one_mul]) hu2) (mod4E rfl (by rw [hC, Nat.one_mul]) hv2)
      · obtain ⟨D, C, A, B, hD, hC, hA, hB⟩ := sq4_dvdPQ cuv cum' cun cvm' cvn cmn' dvd_rfl dvd_rfl dvd_rfl (dvd_pqPQ hf hg) e'
        exact key (mod4E rfl (by rw [hD, Nat.one_mul]) hu2) (mod4E rfl (by rw [hC, Nat.one_mul]) hv2)


/-- **No integer right triangle has area `2pq` times a rational square**, `p ≠ q` primes `≡ 5 (mod 8)`. -/
theorem tri2PQ {p q : ℕ} (hp : IsPrime p) (hq : IsPrime q) (hp8 : p % 8 = 5) (hq8 : q % 8 = 5)
    (hpq : p ≠ q) :
    ∀ c a b r e : ℕ, a ^ 2 + b ^ 2 = c ^ 2 → a * b * e ^ 2 = 2 * (2 * (p * q)) * r ^ 2 → 0 < r →
      0 < e → False :=
  triE (by rw [Nat.mul_mod, show p % 2 = 1 by omega, show q % 2 = 1 by omega])
    (fun _ hf => sq_dvd_twoPQE hp hq (by omega) (by omega) hpq hf) (prim2PQ hp hq hp8 hq8)

/-- **Bastien: `2pq` (`p ≠ q` primes `≡ 5 mod 8`) is not a congruent number**: the integer projective
points of `Y²Z = X³ − (2pq)²XZ²` with `Z ≠ 0` are the 2-torsion points. -/
theorem curve_points2PQ {p q : ℕ} (hp : IsPrime p) (hq : IsPrime q) (hp8 : p % 8 = 5) (hq8 : q % 8 = 5)
    (hpq : p ≠ q) :
    ∀ X Y Z : ℤ, Z ≠ 0 → Y ^ 2 * Z = X ^ 3 - ((2 * (p * q) : ℕ) : ℤ) ^ 2 * X * Z ^ 2 →
      Y = 0 ∧ (X = 0 ∨ X = ((2 * (p * q) : ℕ) : ℤ) * Z ∨ X = -((2 * (p * q) : ℕ) : ℤ) * Z) :=
  curve_pointsE (tri2PQ hp hq hp8 hq8 hpq)

end TDLean.Millennium.BSD.CF
