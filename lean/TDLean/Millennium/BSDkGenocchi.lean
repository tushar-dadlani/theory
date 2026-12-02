import TDLean.Millennium.BSDnGenocchi
import TDLean.Millennium.BSDkRecip

/-!
# Iskra's theorem: `y² = x³ − n²x` has rank `0` for `n = p₁⋯p_k`, `pᵢ ≡ 3 (mod 8)`,
`(p_j/p_i) = −1` for `j < i`, choice-free

Iskra (1996): if `p₁, …, p_k` are primes `≡ 3 (mod 8)` with `(p_j/p_i) = −1` for all `j < i`, then
`n = p₁⋯p_k` is not a congruent number. Projectively, on integers:

**`curve_pointsK`**: `Y²Z = X³ − n²XZ²` with `Z ≠ 0` forces `Y = 0` and `X ∈ {0, nZ, −nZ}`.

The hypothesis is `Iskra ps`: every `p ∈ ps` is a prime `≡ 3 (mod 8)` and `ps` is
`List.Pairwise (fun a b => (a/b) = −1)` (`a` before `b`), exactly Iskra's condition. By quadratic
reciprocity for `p ≡ q ≡ 3 (mod 4)` (`legP_recip3`, choice-free) this gives `(p_i/p_j) = +1` for
`j < i` (`up_of_iskra`), and the primes are distinct.

Route (the descent of `BSDnGenocchi`, now for any number of primes): a point with `Y ≠ 0` gives an
integer right triangle of area `n·□`; **`triK`**: no integer right triangle `a² + b² = c²` has
`ab e² = 2n r²`, `r, e > 0` (strong induction on `c`). A primitive triangle `(m² − n'², 2mn', m² + n'²)`
has `(m − n')(m + n') m n' = n r²` with four pairwise coprime factors. Splitting the primes of `ps`
one by one (`split4K`) writes the factors as `d₁D², d₂C², d₃A², d₄B²` with `d₁d₂d₃d₄ = n`.
* `d₁ = d₂ = d₃ = 1`: `n' = nB²`, the descent of `BSDpGenocchi` to a smaller triangle;
* otherwise let `p` be the **first** prime of `ps` dividing `d₁d₂d₃` (`pivotK`): every other prime of
  `d₁d₂d₃` comes later, so is a square mod `p`, hence `(d_j/p) = 1` for the two `d_j` (`j ≤ 3`) not
  divisible by `p` (`legK_one`). Reducing `u + v = 2m` mod `p`:
  `p ∣ m`: `d₂C² ≡ −d₁D²`, `(−d₁d₂/p) = (−1/p) = −1`;
  `p ∣ u`: `d₂C² ≡ 2d₃A²`, `(2d₂d₃/p) = (2/p) = −1`;
  `p ∣ v`: `d₁D² ≡ 2d₃A²`, `(2d₁d₃/p) = −1`;
  each contradicts the coprimality of the four factors (`nonresPQ`).

Tier `[propext, Quot.sound]`, on integers only. Mathlib's `Module.rank` statement is in
`Audit/BridgeBSDkRank.lean` (classical).
-/

namespace TDLean.Millennium.BSD.CF

open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Factor.Pure (euclid_lemma)

/-! ## 1. Iskra's condition -/

/-- **Iskra's condition** `(p_j/p_i) = −1` for `j < i` (`a` before `b` in the list: `(a/b) = −1`). -/
def IskraCond (ps : List ℕ) : Prop := ps.Pairwise (fun a b => leg b (a : ℤ) = -1)

/-- **The hypotheses of Iskra's theorem**: primes `≡ 3 (mod 8)` satisfying `IskraCond`. -/
def Iskra (ps : List ℕ) : Prop := (∀ p ∈ ps, IsPrime p ∧ p % 8 = 3) ∧ IskraCond ps

theorem ne_of_legK {a b : ℕ} (hb : IsPrime b) (h : leg b (a : ℤ) = -1) : a ≠ b := by
  intro e
  subst e
  rw [leg_dvd hb ⟨1, by ring⟩] at h
  exact absurd h (by decide)

/-- By reciprocity, Iskra's condition says that **every later prime is a square mod every earlier
one**. -/
theorem up_of_iskra {ps : List ℕ} (h : Iskra ps) : ps.Pairwise (fun a b => leg a (b : ℤ) = 1) :=
  List.Pairwise.imp_of_mem (fun {a b} ha hb hab => by
    have pa := h.1 a ha
    have pb := h.1 b hb
    rw [legP_recip3 pa.1 pb.1 (by omega) (by omega) (Ne.symm (ne_of_legK pb.1 hab).symm), hab]
    rfl) h.2

theorem nodup_of_iskra {ps : List ℕ} (h : Iskra ps) : ps.Pairwise (fun a b => a ≠ b) :=
  List.Pairwise.imp_of_mem (fun {_ b} _ hb hab => ne_of_legK (h.1 b hb).1 hab) h.2

/-! ## 2. Products of primes -/

theorem copr_of_not_dvdK {r d : ℕ} (hr : IsPrime r) (h : ¬ r ∣ d) : Nat.Coprime d r := by
  rcases hr.2 _ (Nat.gcd_dvd_right d r) with h1 | h1
  · exact h1
  · exfalso
    have := Nat.gcd_dvd_left d r
    rw [h1] at this
    exact h this

/-- A prime dividing a product of primes is one of them. -/
theorem mem_of_dvd_prodK {q : ℕ} (hq : IsPrime q) :
    ∀ ps : List ℕ, (∀ r ∈ ps, IsPrime r) → q ∣ ps.prod → q ∈ ps
  | [], _, h => by
    exfalso
    rw [List.prod_nil] at h
    have := Nat.le_of_dvd (by decide) h
    have := hq.1
    omega
  | r :: ps, hps, h => by
    rw [List.prod_cons] at h
    rcases euclid_lemma hq _ _ h with h1 | h1
    · rcases (hps r List.mem_cons_self).2 q h1 with h2 | h2
      · exact absurd h2 (by have := hq.1; omega)
      · rw [h2]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_of_dvd_prodK hq ps (fun x hx => hps x (List.mem_cons_of_mem _ hx)) h1)

/-- A divisor `≠ 1` of a product of primes has a prime factor in the list. -/
theorem exists_mem_dvdK : ∀ ps : List ℕ, (∀ r ∈ ps, IsPrime r) → ∀ d : ℕ, d ∣ ps.prod → d ≠ 1 →
    ∃ q ∈ ps, q ∣ d
  | [], _, d, h, h1 => absurd (Nat.eq_one_of_dvd_one h) h1
  | r :: ps, hps, d, h, h1 => by
    rw [List.prod_cons] at h
    by_cases h0 : d % r = 0
    · exact ⟨r, List.mem_cons_self, Nat.dvd_of_mod_eq_zero h0⟩
    · have hc := copr_of_not_dvdK (hps r List.mem_cons_self) (fun h' => h0 (Nat.mod_eq_zero_of_dvd h'))
      obtain ⟨q, hq, hqd⟩ := exists_mem_dvdK ps (fun x hx => hps x (List.mem_cons_of_mem _ hx)) d
        (Nat.Coprime.dvd_of_dvd_mul_left hc h) h1
      exact ⟨q, List.mem_cons_of_mem _ hq, hqd⟩

/-- **`(d/p) = 1` when every prime factor of `d ∣ ∏ ps` is a square mod `p`.** -/
theorem legK_one {p : ℕ} (hp : IsPrime p) (h3 : 3 ≤ p) :
    ∀ ps : List ℕ, (∀ r ∈ ps, IsPrime r) → ∀ d : ℕ, d ∣ ps.prod →
      (∀ q ∈ ps, q ∣ d → leg p (q : ℤ) = 1) → leg p (d : ℤ) = 1
  | [], _, d, h, _ => by
    rw [Nat.eq_one_of_dvd_one h, Nat.cast_one]; exact leg_one hp h3
  | r :: ps, hps, d, h, hq => by
    rw [List.prod_cons] at h
    have hps' : ∀ x ∈ ps, IsPrime x := fun x hx => hps x (List.mem_cons_of_mem _ hx)
    by_cases h0 : d % r = 0
    · obtain ⟨d', rfl⟩ := Nat.dvd_of_mod_eq_zero h0
      have hr0 : 0 < r := by have := (hps r List.mem_cons_self).1; omega
      have hd' : d' ∣ ps.prod := Nat.dvd_of_mul_dvd_mul_left hr0 h
      rw [Nat.cast_mul, leg_mul hp h3, hq r List.mem_cons_self ⟨d', rfl⟩,
        legK_one hp h3 ps hps' d' hd' fun x hx hxd => hq x (List.mem_cons_of_mem _ hx)
          (Nat.dvd_trans hxd ⟨r, Nat.mul_comm _ _⟩)]
      rfl
    · have hc := copr_of_not_dvdK (hps r List.mem_cons_self) (fun h' => h0 (Nat.mod_eq_zero_of_dvd h'))
      exact legK_one hp h3 ps hps' d (Nat.Coprime.dvd_of_dvd_mul_left hc h)
        fun x hx hxd => hq x (List.mem_cons_of_mem _ hx) hxd

/-- `e² ∣ 2 ∏ ps` forces `e = 1` for distinct odd primes. -/
theorem sq_dvd_twoK {e : ℕ} : ∀ ps : List ℕ, (∀ r ∈ ps, IsPrime r ∧ r % 2 = 1) →
    ps.Pairwise (fun a b => a ≠ b) → e ^ 2 ∣ 2 * ps.prod → e = 1
  | [], _, _, h => by
    rw [List.prod_nil] at h
    have h2 : e ^ 2 ≤ 2 := Nat.le_of_dvd (by decide) h
    have he : e ≠ 0 := by
      rintro rfl
      obtain ⟨t, ht⟩ := h
      rw [show (0 : ℕ) ^ 2 * t = 0 by ring] at ht
      exact absurd ht (by decide)
    rcases Nat.lt_or_ge e 2 with h' | h'
    · omega
    · exfalso
      have : 2 * 2 ≤ e ^ 2 := by rw [sq]; exact Nat.mul_le_mul h' h'
      omega
  | r :: ps, hps, hnd, h => by
    have hr := (hps r List.mem_cons_self).1
    have hro := (hps r List.mem_cons_self).2
    have hr0 : 0 < r := by have := hr.1; omega
    have hps' : ∀ x ∈ ps, IsPrime x ∧ x % 2 = 1 := fun x hx => hps x (List.mem_cons_of_mem _ hx)
    have hnd' := (List.pairwise_cons.mp hnd).2
    have hrn : r ∉ ps := fun hm => (List.pairwise_cons.mp hnd).1 r hm rfl
    rw [List.prod_cons] at h
    have hre : ¬ r ∣ e := by
      intro hd
      obtain ⟨k, rfl⟩ := hd
      obtain ⟨t, ht⟩ := h
      have e2 : r * (r * (k ^ 2 * t)) = r * (2 * ps.prod) := by
        rw [show r * (r * (k ^ 2 * t)) = (r * k) ^ 2 * t by ring, ← ht]; ring
      have h2q : r ∣ 2 * ps.prod := ⟨k ^ 2 * t, (Nat.eq_of_mul_eq_mul_left hr0 e2).symm⟩
      rcases euclid_lemma hr _ _ h2q with h2 | h2
      · have := Nat.le_of_dvd (by decide) h2; have := hr.1; omega
      · exact hrn (mem_of_dvd_prodK hr ps (fun x hx => (hps' x hx).1) h2)
    have hcop : Nat.Coprime (e ^ 2) r := by
      rcases hr.2 _ (Nat.gcd_dvd_right (e ^ 2) r) with h1 | h1
      · exact h1
      · exfalso
        have h2 : r ∣ e ^ 2 := by
          have := Nat.gcd_dvd_left (e ^ 2) r
          rw [h1] at this; exact this
        rw [sq] at h2
        rcases euclid_lemma hr _ _ h2 with h3 | h3 <;> exact hre h3
    have h2 : e ^ 2 ∣ 2 * ps.prod := Nat.Coprime.dvd_of_dvd_mul_left hcop (by
      rw [show r * (2 * ps.prod) = 2 * (r * ps.prod) by ring]; exact h)
    exact sq_dvd_twoK ps hps' hnd' h2

/-- **The pivot**: the first prime of `ps` dividing `D`; every other prime of `ps` dividing `D` is a
square mod it. -/
theorem pivotK {D : ℕ} : ∀ ps : List ℕ, ps.Pairwise (fun a b => leg a (b : ℤ) = 1) →
    (∃ q ∈ ps, q ∣ D) → ∃ p ∈ ps, p ∣ D ∧ ∀ q ∈ ps, q ∣ D → q ≠ p → leg p (q : ℤ) = 1
  | [], _, h => by
    obtain ⟨q, hq, _⟩ := h
    exact absurd hq List.not_mem_nil
  | a :: ps, hup, h => by
    have hup' := List.pairwise_cons.mp hup
    by_cases h0 : D % a = 0
    · refine ⟨a, List.mem_cons_self, Nat.dvd_of_mod_eq_zero h0, fun q hq _ hne => ?_⟩
      rcases List.mem_cons.mp hq with h1 | h1
      · exact absurd h1 hne
      · exact hup'.1 q h1
    · have hw : ∃ q ∈ ps, q ∣ D := by
        obtain ⟨q, hq, hqd⟩ := h
        rcases List.mem_cons.mp hq with h1 | h1
        · subst h1; exact absurd (Nat.mod_eq_zero_of_dvd hqd) h0
        · exact ⟨q, h1, hqd⟩
      obtain ⟨p, hp, hpd, hall⟩ := pivotK ps hup'.2 hw
      refine ⟨p, List.mem_cons_of_mem _ hp, hpd, fun q hq hqd hne => ?_⟩
      rcases List.mem_cons.mp hq with h1 | h1
      · subst h1; exact absurd (Nat.mod_eq_zero_of_dvd hqd) h0
      · exact hall q h1 hqd hne

/-- **Splitting `∏ ps · R` over four factors**: `xᵢ = dᵢ fᵢ` with `d₁d₂d₃d₄ = ∏ ps`, `f₁f₂f₃f₄ = R`. -/
theorem split4K : ∀ ps : List ℕ, (∀ r ∈ ps, IsPrime r) → ∀ x1 x2 x3 x4 R : ℕ,
    x1 * x2 * x3 * x4 = ps.prod * R →
    ∃ d1 d2 d3 d4 f1 f2 f3 f4 : ℕ, x1 = d1 * f1 ∧ x2 = d2 * f2 ∧ x3 = d3 * f3 ∧ x4 = d4 * f4 ∧
      f1 * f2 * f3 * f4 = R ∧ d1 * d2 * d3 * d4 = ps.prod
  | [], _, x1, x2, x3, x4, R, h => ⟨1, 1, 1, 1, x1, x2, x3, x4, by ring, by ring, by ring, by ring,
      by rw [h, List.prod_nil]; ring, by rw [List.prod_nil]; rfl⟩
  | r :: ps, hps, x1, x2, x3, x4, R, h => by
    have hps' : ∀ x ∈ ps, IsPrime x := fun x hx => hps x (List.mem_cons_of_mem _ hx)
    have hr := hps r List.mem_cons_self
    have h' : x1 * x2 * x3 * x4 = r * (ps.prod * R) := by rw [h, List.prod_cons]; ring
    rcases split4PQ hr h' with ⟨g, hx, e⟩ | ⟨g, hx, e⟩ | ⟨g, hx, e⟩ | ⟨g, hx, e⟩
    · obtain ⟨d1, d2, d3, d4, f1, f2, f3, f4, e1, e2, e3, e4, hf, hd⟩ := split4K ps hps' _ _ _ _ _ e
      exact ⟨r * d1, d2, d3, d4, f1, f2, f3, f4, by rw [hx, e1]; ring, e2, e3, e4, hf,
        by rw [List.prod_cons, ← hd]; ring⟩
    · obtain ⟨d1, d2, d3, d4, f1, f2, f3, f4, e1, e2, e3, e4, hf, hd⟩ := split4K ps hps' _ _ _ _ _ e
      exact ⟨d1, r * d2, d3, d4, f1, f2, f3, f4, e1, by rw [hx, e2]; ring, e3, e4, hf,
        by rw [List.prod_cons, ← hd]; ring⟩
    · obtain ⟨d1, d2, d3, d4, f1, f2, f3, f4, e1, e2, e3, e4, hf, hd⟩ := split4K ps hps' _ _ _ _ _ e
      exact ⟨d1, d2, r * d3, d4, f1, f2, f3, f4, e1, e2, by rw [hx, e3]; ring, e4, hf,
        by rw [List.prod_cons, ← hd]; ring⟩
    · obtain ⟨d1, d2, d3, d4, f1, f2, f3, f4, e1, e2, e3, e4, hf, hd⟩ := split4K ps hps' _ _ _ _ _ e
      exact ⟨d1, d2, d3, r * d4, f1, f2, f3, f4, e1, e2, e3, by rw [hx, e4]; ring, hf,
        by rw [List.prod_cons, ← hd]; ring⟩

/-! ## 3. The local contradiction at the pivot -/

theorem dvd_of_dvd_mulK {p a b : ℕ} (h : p ∣ a) : p ∣ a * b := Nat.dvd_trans h ⟨b, rfl⟩

/-- The nonresidue step in `ℕ`: `p ∣ c₁ y² · c₂ … ` packaged as `p ∣ X² − c Y²` over `ℤ`. -/
theorem nonresK {p : ℕ} (hp : IsPrime p) (h3 : 3 ≤ p) {c : ℤ} (hc : leg p c = -1) {X Y : ℕ} {Z : ℤ}
    (hd : (X : ℤ) ^ 2 - c * (Y : ℤ) ^ 2 = (p : ℤ) * Z) : p ∣ Y :=
  nat_dvd_of_intPQ (nonresPQ hp h3 hc ⟨Z, hd⟩)


/-! ## 4. The primitive triangle -/

theorem prod_posK : ∀ ps : List ℕ, (∀ r ∈ ps, 2 ≤ r) → 0 < ps.prod
  | [], _ => by rw [List.prod_nil]; decide
  | r :: ps, h => by
    rw [List.prod_cons]
    exact Nat.mul_pos (by have := h r List.mem_cons_self; omega)
      (prod_posK ps fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem prod_oddK : ∀ ps : List ℕ, (∀ r ∈ ps, r % 2 = 1) → ps.prod % 2 = 1
  | [], _ => by rw [List.prod_nil]; decide
  | r :: ps, h => by
    rw [List.prod_cons, Nat.mul_mod, h r List.mem_cons_self,
      prod_oddK ps fun x hx => h x (List.mem_cons_of_mem _ hx)]

/-- **The primitive case** for Iskra's `n = ∏ ps`: a primitive right triangle `a² + (2w)² = c²` with
`a · 2w = 2n r²` leads to a contradiction at the pivot prime or to a triangle with smaller
hypotenuse. -/
theorem primK {ps : List ℕ} (hI : Iskra ps) {c : ℕ}
    (ih : ∀ c' < c, ∀ a b r e : ℕ, a ^ 2 + b ^ 2 = c' ^ 2 → a * b * e ^ 2 = 2 * ps.prod * r ^ 2 →
      0 < r → 0 < e → False)
    {a w r : ℕ} (h : a ^ 2 + (2 * w) ^ 2 = c ^ 2) (hcop : Nat.Coprime a (2 * w))
    (hab : a * (2 * w) = 2 * ps.prod * r ^ 2) (hr : 0 < r) : False := by
  have hpr : ∀ x ∈ ps, IsPrime x := fun x hx => (hI.1 x hx).1
  have hN0 : 0 < ps.prod := prod_posK ps fun x hx => (hpr x hx).1
  have hpos : 0 < 2 * ps.prod * r ^ 2 := Nat.mul_pos (Nat.mul_pos (by decide) hN0) (Nat.pow_pos hr)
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
  have hprod : u * v * (n + u) * n = ps.prod * r ^ 2 := by
    have e : 2 * (u * v * (n + u) * n) = 2 * (ps.prod * r ^ 2) := by
      rw [show 2 * (ps.prod * r ^ 2) = 2 * ps.prod * r ^ 2 by ring, ← hab, hau, hwmn]; ring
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
  have K : ∀ {y1 y2 y3 y4 : ℕ}, y1 ∣ u → y2 ∣ v → y3 ∣ n + u → y4 ∣ n → y1 * y2 * y3 * y4 = r ^ 2 →
      ∃ A B C D, y1 = A ^ 2 ∧ y2 = B ^ 2 ∧ y3 = C ^ 2 ∧ y4 = D ^ 2 :=
    fun d1 d2 d3 d4 h => sq4_dvdPQ cuv cum cun cvm cvn hmn d1 d2 d3 d4 h
  obtain ⟨d1, d2, d3, d4, f1, f2, f3, f4, e1, e2, e3, e4, hf4, hd⟩ := split4K ps hpr _ _ _ _ _ hprod
  obtain ⟨D, C, A, B, hD, hC, hA, hB⟩ := K ⟨d1, by rw [e1, Nat.mul_comm]⟩ ⟨d2, by rw [e2, Nat.mul_comm]⟩
    ⟨d3, by rw [e3, Nat.mul_comm]⟩ ⟨d4, by rw [e4, Nat.mul_comm]⟩ hf4
  have hu' : u = d1 * D ^ 2 := by rw [e1, hD]
  have hv' : v = d2 * C ^ 2 := by rw [e2, hC]
  have hm' : n + u = d3 * A ^ 2 := by rw [e3, hA]
  by_cases hD1 : d1 * d2 * d3 = 1
  · -- `d₁ = d₂ = d₃ = 1`, `n = N B²`: the descent
    have h12 : d1 * d2 = 1 := Nat.eq_one_of_mul_eq_one_right hD1
    have hd3 : d3 = 1 := Nat.eq_one_of_mul_eq_one_left hD1
    have hd1 : d1 = 1 := Nat.eq_one_of_mul_eq_one_right h12
    have hd2 : d2 = 1 := Nat.eq_one_of_mul_eq_one_left h12
    subst hd1 hd2 hd3
    rw [Nat.one_mul] at hu' hv' hm'
    clear hD hC hA
    have hD := hu'
    have hC := hv'
    have hA := hm'
    have hf : n = ps.prod * B ^ 2 := by
      rw [e4, hB, ← hd]; ring
    have hv2 : v % 2 = 1 := by omega
    have hNodd : ps.prod % 2 = 1 := prod_oddK ps fun x hx => by have := (hI.1 x hx).2; omega
    generalize ps.prod = N at hf hN0 ih hNodd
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
        have e2 : n % 2 = 1 := by
          rw [hf, Nat.mul_mod, k, h0]; omega
        omega
    obtain ⟨B', rfl⟩ : ∃ B', B = 2 * B' := ⟨B / 2, by omega⟩
    have hB' : 0 < B' := by
      rcases Nat.eq_zero_or_pos B' with h0 | h0
      · subst h0; rw [hf, show N * (2 * 0) ^ 2 = 0 by ring] at hn0
        exact absurd hn0 (Nat.lt_irrefl 0)
      · exact h0
    have hn4 : n = 4 * (N * B' ^ 2) := by rw [hf]; ring
    -- `C = D + 2t`
    have hCD : D ^ 2 + 2 * n = C ^ 2 := by rw [← hD, ← hC, ← hv]; ring
    have hDC : D < C := sq_lt_sq' (by omega)
    obtain ⟨k, hk⟩ : ∃ k, C = D + k := ⟨C - D, by omega⟩
    have hk2 : k % 2 = 0 := by
      have e3 : D ^ 2 + 2 * n = D ^ 2 + 2 * (D * k) + k ^ 2 := by rw [hCD, hk]; ring
      have := sq_parP k
      generalize D ^ 2 = Y at *
      generalize D * k = Z at *
      generalize k ^ 2 = K' at *
      omega
    obtain ⟨t, rfl⟩ : ∃ t, k = 2 * t := ⟨k / 2, by omega⟩
    subst hk
    have hst : (D + t) * t * 1 ^ 2 = 2 * N * B' ^ 2 := by
      have e4 : D ^ 2 + 2 * n = D ^ 2 + 4 * ((D + t) * t) := by rw [hCD]; ring
      rw [hn4] at e4
      have e5 : 8 * (N * B' ^ 2) = 4 * ((D + t) * t) := by omega
      rw [Nat.one_pow, Nat.mul_one, show 2 * N * B' ^ 2 = 2 * (N * B' ^ 2) by ring]
      generalize N * B' ^ 2 = M at *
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
  · -- the pivot
    have hDd : d1 * d2 * d3 ∣ ps.prod := ⟨d4, hd.symm⟩
    obtain ⟨q, hq, hqd⟩ := exists_mem_dvdK ps hpr _ hDd hD1
    obtain ⟨p, hp, hpd, hall⟩ := pivotK ps (up_of_iskra hI) ⟨q, hq, hqd⟩
    have hpP := (hI.1 p hp).1
    have hp8 := (hI.1 p hp).2
    have hp3 : 3 ≤ p := by omega
    have hp2 : 2 ≤ p := by omega
    have legd : ∀ {d : ℕ}, d ∣ d1 * d2 * d3 → ¬ p ∣ d → leg p (d : ℤ) = 1 := fun hdD hpd' =>
      legK_one hpP hp3 ps hpr _ (Nat.dvd_trans hdD hDd) fun q hq hqd =>
        hall q hq (Nat.dvd_trans hqd hdD) (fun e => hpd' (e ▸ hqd))
    have rel : d1 * D ^ 2 + d2 * C ^ 2 = 2 * (d3 * A ^ 2) := by
      rw [← hu', ← hv', ← hm', ← hv]; ring
    have hZ := congrArg (Nat.cast : ℕ → ℤ) rel
    push_cast at hZ
    have dd1 : d1 ∣ u := ⟨f1, e1⟩
    have dd2 : d2 ∣ v := ⟨f2, e2⟩
    have dd3 : d3 ∣ n + u := ⟨f3, e3⟩
    have m1 : d1 ∣ d1 * d2 * d3 := ⟨d2 * d3, by ring⟩
    have m2 : d2 ∣ d1 * d2 * d3 := ⟨d1 * d3, by ring⟩
    have m3 : d3 ∣ d1 * d2 * d3 := ⟨d1 * d2, by ring⟩
    have sqd : ∀ {X d : ℕ}, p ∣ X → p ∣ d * X ^ 2 := fun {X d} h1 => Nat.dvd_trans h1 ⟨d * X, by ring⟩
    rcases euclid_lemma hpP _ _ hpd with h12 | h3'
    · rcases euclid_lemma hpP _ _ h12 with h1' | h2'
      · -- `p ∣ u`: `d₂C² ≡ 2d₃A²`
        obtain ⟨k, hk⟩ := h1'
        have hk' : (d1 : ℤ) = p * k := by rw [hk]; push_cast; ring
        have l2 := legd m2 (fun h' => copr_contraPQ hp2 cuv (Nat.dvd_trans ⟨k, hk⟩ dd1) (Nat.dvd_trans h' dd2))
        have l3 := legd m3 (fun h' => copr_contraPQ hp2 cum (Nat.dvd_trans ⟨k, hk⟩ dd1) (Nat.dvd_trans h' dd3))
        have hc : leg p (2 * (d2 : ℤ) * d3) = -1 := by
          rw [leg_mul hpP hp3, leg_mul hpP hp3, leg_twoPQ hpP hp8, l2, l3]; rfl
        have hA' := nonresK hpP hp3 hc (X := d2 * C) (Y := A) (Z := -((d2 : ℤ) * k * D ^ 2)) (by
          push_cast; linear_combination (d2 : ℤ) * hZ - ((d2 : ℤ) * D ^ 2) * hk')
        exact copr_contraPQ hp2 cum (Nat.dvd_trans ⟨k, hk⟩ dd1) (by rw [hm']; exact sqd hA')
      · -- `p ∣ v`: `d₁D² ≡ 2d₃A²`
        obtain ⟨k, hk⟩ := h2'
        have hk' : (d2 : ℤ) = p * k := by rw [hk]; push_cast; ring
        have l1 := legd m1 (fun h' => copr_contraPQ hp2 cuv (Nat.dvd_trans h' dd1) (Nat.dvd_trans ⟨k, hk⟩ dd2))
        have l3 := legd m3 (fun h' => copr_contraPQ hp2 cvm (Nat.dvd_trans ⟨k, hk⟩ dd2) (Nat.dvd_trans h' dd3))
        have hc : leg p (2 * (d1 : ℤ) * d3) = -1 := by
          rw [leg_mul hpP hp3, leg_mul hpP hp3, leg_twoPQ hpP hp8, l1, l3]; rfl
        have hA' := nonresK hpP hp3 hc (X := d1 * D) (Y := A) (Z := -((d1 : ℤ) * k * C ^ 2)) (by
          push_cast; linear_combination (d1 : ℤ) * hZ - ((d1 : ℤ) * C ^ 2) * hk')
        exact copr_contraPQ hp2 cvm (Nat.dvd_trans ⟨k, hk⟩ dd2) (by rw [hm']; exact sqd hA')
    · -- `p ∣ m`: `d₂C² ≡ −d₁D²`
      obtain ⟨k, hk⟩ := h3'
      have hk' : (d3 : ℤ) = p * k := by rw [hk]; push_cast; ring
      have l1 := legd m1 (fun h' => copr_contraPQ hp2 cum (Nat.dvd_trans h' dd1) (Nat.dvd_trans ⟨k, hk⟩ dd3))
      have l2 := legd m2 (fun h' => copr_contraPQ hp2 cvm (Nat.dvd_trans h' dd2) (Nat.dvd_trans ⟨k, hk⟩ dd3))
      have hc : leg p (-((d1 : ℤ) * d2)) = -1 := by
        rw [show -((d1 : ℤ) * d2) = (-1) * ((d1 : ℤ) * d2) by ring, leg_mul hpP hp3, leg_mul hpP hp3,
          leg_neg_onePQ hpP hp8, l1, l2]; rfl
      have hD' := nonresK hpP hp3 hc (X := d2 * C) (Y := D) (Z := 2 * (d2 : ℤ) * k * A ^ 2) (by
        push_cast; linear_combination (d2 : ℤ) * hZ + (2 * (d2 : ℤ) * A ^ 2) * hk')
      exact copr_contraPQ hp2 cum (by rw [hu']; exact sqd hD') (Nat.dvd_trans ⟨k, hk⟩ dd3)

/-! ## 5. No right triangle of area `n·□` -/

/-- **No integer right triangle has area `n = ∏ ps` times a rational square** under Iskra's
condition: `a² + b² = c²`, `ab e² = 2n r²` has no solution with `r, e > 0`. -/
theorem triK {ps : List ℕ} (hI : Iskra ps) :
    ∀ c a b r e : ℕ, a ^ 2 + b ^ 2 = c ^ 2 → a * b * e ^ 2 = 2 * ps.prod * r ^ 2 → 0 < r → 0 < e →
      False := by
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ih =>
  intro a b r e h hab hr he
  have hN0 : 0 < ps.prod := prod_posK ps fun x hx => (hI.1 x hx).1.1
  have hpos : 0 < 2 * ps.prod * r ^ 2 := Nat.mul_pos (Nat.mul_pos (by decide) hN0) (Nat.pow_pos hr)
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
  have hab' : a * b * e' ^ 2 = 2 * ps.prod * r' ^ 2 :=
    Nat.eq_of_mul_eq_mul_left hd2 (by
      rw [show d ^ 2 * (a * b * e' ^ 2) = a * b * (e' * d) ^ 2 by ring, hab]; ring)
  have he1 : e' = 1 := by
    refine sq_dvd_twoK ps (fun x hx => ⟨(hI.1 x hx).1, by have := (hI.1 x hx).2; omega⟩)
      (nodup_of_iskra hI) ?_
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
    exact primK hI ih h hg hab' hr'0
  · obtain ⟨w, hw' | hw'⟩ := split2 a
    · subst hw'
      exact primK hI ih (by rw [Nat.add_comm]; exact h) (Nat.Coprime.symm hg)
        (by rw [Nat.mul_comm]; exact hab') hr'0
    · exact legs_not_both_odd h (by omega) (by omega)

/-! ## 6. The curve `y² = x³ − n²x` -/

/-- **A rational point of `y² = x³ − n²x` has `y = 0`** (Iskra's `n`), projectively. -/
theorem curve_Y_zeroK {ps : List ℕ} (hI : Iskra ps) {X Y Z : ℤ} (hZ : Z ≠ 0)
    (h : Y ^ 2 * Z = X ^ 3 - ((ps.prod : ℕ) : ℤ) ^ 2 * X * Z ^ 2) : Y = 0 := by
  by_cases hY : Y = 0
  · exact hY
  exfalso
  generalize hN : ps.prod = N at h
  have hABC : (X ^ 2 - (N : ℤ) ^ 2 * Z ^ 2) ^ 2 + (2 * (N : ℤ) * X * Z) ^ 2
      = (X ^ 2 + (N : ℤ) ^ 2 * Z ^ 2) ^ 2 := by ring
  have hAB : (X ^ 2 - (N : ℤ) ^ 2 * Z ^ 2) * (2 * (N : ℤ) * X * Z) = 2 * (N : ℤ) * (Z * Y) ^ 2 := by
    linear_combination (-2 * (N : ℤ) * Z) * h
  generalize X ^ 2 - (N : ℤ) ^ 2 * Z ^ 2 = A at *
  generalize 2 * (N : ℤ) * X * Z = B at *
  generalize X ^ 2 + (N : ℤ) ^ 2 * Z ^ 2 = C at *
  have hD : Z * Y ≠ 0 := Int.mul_ne_zero hZ hY
  generalize Z * Y = D at *
  refine triK hI C.natAbs A.natAbs B.natAbs D.natAbs 1 ?_ ?_
    (Int.natAbs_pos.mpr hD) (by decide)
  · apply Int.ofNat.inj
    change ((A.natAbs ^ 2 + B.natAbs ^ 2 : ℕ) : ℤ) = ((C.natAbs ^ 2 : ℕ) : ℤ)
    rw [Int.natCast_add, Int.natCast_pow, Int.natCast_pow, Int.natCast_pow, Int.natAbs_sq,
      Int.natAbs_sq, Int.natAbs_sq]; exact hABC
  · rw [Nat.one_pow, Nat.mul_one, ← Int.natAbs_mul, hAB, Int.natAbs_mul, Int.natAbs_mul,
      Int.natAbs_pow, Int.natAbs_natCast, hN]
    rfl

/-- **Iskra: `n = ∏ ps` (primes `≡ 3 mod 8`, `(p_j/p_i) = −1` for `j < i`) is not a congruent
number**: the integer projective points of `Y²Z = X³ − n²XZ²` with `Z ≠ 0` are `(0 : 0 : 1)`,
`(±n : 0 : 1)` (up to scaling); `E_n(ℚ)` is its 2-torsion and has rank `0`. -/
theorem curve_pointsK {ps : List ℕ} (hI : Iskra ps) :
    ∀ X Y Z : ℤ, Z ≠ 0 → Y ^ 2 * Z = X ^ 3 - ((ps.prod : ℕ) : ℤ) ^ 2 * X * Z ^ 2 →
      Y = 0 ∧ (X = 0 ∨ X = ((ps.prod : ℕ) : ℤ) * Z ∨ X = -((ps.prod : ℕ) : ℤ) * Z) := by
  intro X Y Z hZ h
  have hY := curve_Y_zeroK hI hZ h
  refine ⟨hY, ?_⟩
  subst hY
  generalize ((ps.prod : ℕ) : ℤ) = N at h ⊢
  have : X * ((X - N * Z) * (X + N * Z)) = 0 := by linear_combination -h
  rcases Int.mul_eq_zero.mp this with h1 | h1
  · exact Or.inl h1
  rcases Int.mul_eq_zero.mp h1 with h2 | h2
  · exact Or.inr (Or.inl (by linear_combination h2))
  · exact Or.inr (Or.inr (by linear_combination h2))

end TDLean.Millennium.BSD.CF
