import TDLean.Millennium.BSDQAp

/-!
# Quartic twists: the Hecke character `ψ_D(α) = conj((D/α)₄) α` for every `D`, choice-free

For an integer `D ≠ 0` and a primary `α = x + iy` (`y` even, `x + y ≡ 1 mod 4`), the quartic
symbol `(D/α)₄` is defined by quartic reciprocity, as a product of local symbols over the prime
factorisation of `|D|` (least factors `lf`), all explicit in `α`:

    χ_D(α) = (−1/α)₄^{[D < 0]} · Π_{ℓ ∣ |D|} χ_ℓ(α),
    χ_2 = chi2,  χ_ℓ = chiL1 ℓ J_ℓ (ℓ ≡ 1 mod 4, `J_ℓ = sqm1 ℓ`),  χ_ℓ = chiM1 · chiL3 ℓ (ℓ ≡ 3 mod 4).

* **`chiD_prime`**: at every primary prime `π = a + bi` of norm `p ∤ D`, `χ_D(π) = (D/π)₄`
  (`chiG17 p I D`, `p ∣ a + bI`), by `recip2`, `recipL1`, `recipL3`, `recipM1` (`BSDQRecip`);
* **`chiD_mul`**: `χ_D(αβ) = χ_D(α) χ_D(β)` for primary `α, β` (`chiL1`, `chiL3` are
  multiplicative on all of `ℤ[i]`; `chi2`, `chiM1` on primaries, a finite check mod 8);
* `chiD_int`: `χ_D(k) = 1` for rational `k ≡ 1 (mod 4)` prime to the odd part of `D`;
* `chiD_bad`: `χ_D(α) = 0` when an odd prime `ℓ ∣ D` divides `N α`;
* `psiReQ D`, `psiImQ D`: the real and imaginary parts of `ψ_D(α) = conj(χ_D(α)) α`.
-/

namespace TDLean.Millennium.BSD.QT

open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Millennium.BSD.CF

set_option linter.unusedSectionVars false

/-! ## 1. Definitions -/

/-- The largest `j < n` with `ℓ ∣ j² + 1` (or `0`). -/
def sqm1Aux (l : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => if ((j : ℤ) ^ 2 + 1) % (l : ℤ) = 0 then j else sqm1Aux l j

/-- A square root of `−1` mod `ℓ`. -/
def sqm1 (l : ℕ) : ℤ := (sqm1Aux l l : ℕ)

theorem sqm1Aux_spec (l : ℕ) : ∀ n : ℕ, (∃ j : ℕ, j < n ∧ (l : ℤ) ∣ (j : ℤ) ^ 2 + 1) →
    (l : ℤ) ∣ ((sqm1Aux l n : ℕ) : ℤ) ^ 2 + 1
  | 0, ⟨_, hj, _⟩ => absurd hj (Nat.not_lt_zero _)
  | n + 1, ⟨j, hj, hd⟩ => by
    unfold sqm1Aux
    by_cases h : ((n : ℤ) ^ 2 + 1) % (l : ℤ) = 0
    · rw [if_pos h]; exact Int.dvd_of_emod_eq_zero h
    · rw [if_neg h]
      refine sqm1Aux_spec l n ⟨j, ?_, hd⟩
      rcases Nat.lt_or_ge j n with h' | h'
      · exact h'
      · exfalso; have : j = n := by omega
        subst this; exact h (Int.emod_eq_zero_of_dvd hd)

theorem sqm1_spec {l : ℕ} (hl : IsPrime l) (hl1 : l % 4 = 1) : (l : ℤ) ∣ sqm1 l ^ 2 + 1 := by
  obtain ⟨i, hi, hd⟩ := exists_sqrt_neg_one hl hl1
  exact sqm1Aux_spec l l ⟨i, hi, hd⟩

/-- The local symbol `χ_ℓ(α)` at a prime `ℓ`. -/
def chiP (l : ℕ) (x y : ℤ) : GaussianInt :=
  if l = 2 then chi2 x y else if l % 4 = 1 then chiL1 l (sqm1 l) x y else chiM1 x y * chiL3 l x y

/-- `Π_{ℓ ∣ n} χ_ℓ(α)` over the factorisation of `n` by least factors, with fuel. -/
def chiNF : ℕ → ℕ → ℤ → ℤ → GaussianInt
  | 0, _, _, _ => 1
  | f + 1, n, x, y =>
    if 2 ≤ n then chiP (TDLean.Factor.EuclidLoop.lf n) x y *
      chiNF f (n / TDLean.Factor.EuclidLoop.lf n) x y else 1

/-- **The quartic symbol `χ_D(α) = (D/α)₄`.** -/
def chiD (D : ℤ) (x y : ℤ) : GaussianInt :=
  (if D < 0 then chiM1 x y else 1) * chiNF D.natAbs D.natAbs x y

/-- `Re ψ_D(x + iy)`, `ψ_D(α) = conj(χ_D(α)) α`. -/
def psiReQ (D : ℤ) (x y : ℤ) : ℤ := (cj17 (chiD D x y) * ⟨x, y⟩).re

/-- `Im ψ_D(x + iy)`. -/
def psiImQ (D : ℤ) (x y : ℤ) : ℤ := (cj17 (chiD D x y) * ⟨x, y⟩).im

theorem lf_facts {n : ℕ} (hn : 2 ≤ n) :
    IsPrime (TDLean.Factor.EuclidLoop.lf n) ∧ 2 ≤ TDLean.Factor.EuclidLoop.lf n ∧
      n = TDLean.Factor.EuclidLoop.lf n * (n / TDLean.Factor.EuclidLoop.lf n) ∧
      n / TDLean.Factor.EuclidLoop.lf n < n ∧ 0 < n / TDLean.Factor.EuclidLoop.lf n := by
  have hl := TDLean.Factor.EuclidLoop.lf_spec hn
  have hlp := TDLean.Factor.EuclidLoop.lf_prime hn
  generalize TDLean.Factor.EuclidLoop.lf n = l at hl hlp
  obtain ⟨hl2, ⟨m, hm⟩, _⟩ := hl
  have hl0 : 0 < l := by omega
  have hdiv : n / l = m := by rw [hm]; exact Nat.mul_div_cancel_left m hl0
  rw [hdiv]
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with e | e
    · rw [e, Nat.mul_zero] at hm; omega
    · exact e
  refine ⟨hlp, hl2, hm, ?_, hm0⟩
  rw [hm]
  have := Nat.mul_le_mul_right m hl2
  omega

/-! ## 2. Values at primary primes -/

section AtPrime

variable {p : ℕ} {I : ℤ} (hp : IsPrime p) (h1 : p % 4 = 1) (hI : (p : ℤ) ∣ I ^ 2 + 1)
  {a b : ℤ} (hab : (p : ℤ) = a ^ 2 + b ^ 2) (hb : b % 2 = 0) (hπ : (p : ℤ) ∣ a + b * I)
include hp h1 hI hab hb hπ

theorem chiP_prime {l : ℕ} (hl : IsPrime l) (hlp : l ≠ p) : chiP l a b = chiG17 p I (l : ℤ) := by
  unfold chiP
  by_cases h2 : l = 2
  · subst h2; rw [if_pos rfl]; exact (recip2 hp h1 hI hab hb hπ).symm
  rw [if_neg h2]
  have hl3 : 3 ≤ l := by have := hl.1; omega
  have hodd := prime_odd hl hl3
  by_cases h4 : l % 4 = 1
  · rw [if_pos h4]; exact (recipL1 hp h1 hI hab hb hπ hl h4 hlp (sqm1_spec hl h4)).symm
  · rw [if_neg h4]; exact (recipL3 hp h1 hI hab hb hπ hl (by omega) hlp).symm

theorem chiNF_prime : ∀ f n : ℕ, n ≤ f → 0 < n → ¬ (p : ℤ) ∣ (n : ℤ) →
    chiNF f n a b = chiG17 p I (n : ℤ)
  | 0, n, hn, h0, _ => absurd h0 (by omega)
  | f + 1, n, hn, h0, hpn => by
    unfold chiNF
    by_cases h2 : 2 ≤ n
    · rw [if_pos h2]
      obtain ⟨hlp, hl2, he, hlt, hm0⟩ := lf_facts h2
      generalize TDLean.Factor.EuclidLoop.lf n = l at hlp hl2 he hlt hm0 ⊢
      generalize n / l = m at hlt hm0 he ⊢
      subst he
      have hne : l ≠ p := by
        rintro rfl; exact hpn ⟨(m : ℤ), by push_cast; ring⟩
      have hpm : ¬ (p : ℤ) ∣ (m : ℤ) := fun h => hpn (by
        obtain ⟨r, hr⟩ := h; exact ⟨l * r, by push_cast; rw [hr]; ring⟩)
      rw [chiP_prime hp h1 hI hab hb hπ hlp hne, chiNF_prime f m (by omega) hm0 hpm,
        ← chiG17_mul hp h1 hI]
      congr 1
    · rw [if_neg h2]
      have : n = 1 := by omega
      subst this
      exact (chiG17_one hp h1 hI).symm

/-- **`χ_D(π) = (D/π)₄`** at every primary prime `π` of norm `p ∤ D`. -/
theorem chiD_prime {D : ℤ} (hD0 : D ≠ 0) (hpD : ¬ (p : ℤ) ∣ D) : chiD D a b = chiG17 p I D := by
  have hn0 : 0 < D.natAbs := by omega
  have hpn : ¬ (p : ℤ) ∣ (D.natAbs : ℤ) := fun h => hpD (by
    rcases Int.natAbs_eq D with e | e
    · rw [e]; exact h
    · rw [e]; exact Int.dvd_neg.mpr h)
  unfold chiD
  rw [chiNF_prime hp h1 hI hab hb hπ D.natAbs D.natAbs (le_refl _) hn0 hpn]
  by_cases hneg : D < 0
  · rw [if_pos hneg, ← recipM1 hp h1 hI hab hb hπ, ← chiG17_mul hp h1 hI]
    congr 1; omega
  · rw [if_neg hneg, one_mul]
    congr 1; omega

end AtPrime

/-- `χ_{p, −I} = conj χ_{p, I}`. -/
theorem chiG17_negI {p : ℕ} {I : ℤ} (hp : IsPrime p) (h1 : p % 4 = 1) (hI : (p : ℤ) ∣ I ^ 2 + 1)
    (t : ℤ) : chiG17 p (-I) t = cj17 (chiG17 p I t) := by
  have hI' : (p : ℤ) ∣ (-I) ^ 2 + 1 := by rw [neg_sq]; exact hI
  by_cases ht : (p : ℤ) ∣ t
  · unfold chiG17; rw [chiK17_dvd ht, chiK17_dvd ht]; rfl
  obtain ⟨hk, ⟨r1, hr1⟩⟩ := chiK17_spec hp h1 hI ht
  obtain ⟨hk', ⟨r2, hr2⟩⟩ := chiK17_spec hp h1 hI' ht
  have key : ∀ c, c < 4 → (p : ℤ) ∣ (-I) ^ ((4 - c) % 4) - I ^ c := fun c hc => by
    obtain ⟨s, hs⟩ := hI
    match c, hc with
    | 0, _ => exact ⟨0, by norm_num⟩
    | 1, _ => exact ⟨-(I * s), by
        show (-I) ^ 3 - I ^ 1 = _; linear_combination (-I) * hs⟩
    | 2, _ => exact ⟨0, by show (-I) ^ 2 - I ^ 2 = _; ring⟩
    | 3, _ => exact ⟨-(I * s), by show (-I) ^ 1 - I ^ 3 = _; linear_combination (-I) * hs⟩
  obtain ⟨r3, hr3⟩ := key _ hk
  have e := powI_inj17 hp h1 hI' hk' (Nat.mod_lt (4 - chiK17 p I t) (by decide))
    ⟨r1 - r2 - r3, by linear_combination hr1 - hr2 - hr3⟩
  unfold chiG17
  rw [e]
  have cjk : ∀ c, c < 4 → cj17 (iU17 c) = iU17 ((4 - c) % 4) := by decide +kernel
  exact (cjk _ hk).symm

/-! ## 3. Multiplicativity -/

theorem chiL1_mul {l : ℕ} {J : ℤ} (hl : IsPrime l) (hl1 : l % 4 = 1) (hJ : (l : ℤ) ∣ J ^ 2 + 1)
    (x y u v : ℤ) : chiL1 l J (x * u - y * v) (x * v + y * u) = chiL1 l J x y * chiL1 l J u v := by
  obtain ⟨s, hs⟩ := hJ
  have e1 : chiG17 l J ((x * u - y * v) + (x * v + y * u) * J) =
      chiG17 l J ((x + y * J) * (u + v * J)) :=
    chiG17_congr hl hl1 ⟨s, hs⟩ ⟨-(y * v * s), by linear_combination (-(y * v)) * hs⟩
  have e2 : chiG17 l J ((x * u - y * v) - (x * v + y * u) * J) =
      chiG17 l J ((x - y * J) * (u - v * J)) :=
    chiG17_congr hl hl1 ⟨s, hs⟩ ⟨-(y * v * s), by linear_combination (-(y * v)) * hs⟩
  unfold chiL1
  rw [e1, e2, chiG17_mul hl hl1 ⟨s, hs⟩, chiG17_mul hl hl1 ⟨s, hs⟩, cj17_mul]; ring

/-- `chiK3 ℓ z = c` when `b3 ℓ z ≡ i^c`. -/
theorem chiK3_of {l : ℕ} (hl3 : 3 ≤ l) {z : GaussianInt} {c : ℕ} (hc : c < 4)
    (G : GDvd l (b3 l z - iU17 c)) : chiK3 l z = c := by
  have hGc := fun c' (hc' : c' < 4) (h : GDvd l (b3 l z - iU17 c')) =>
    iU_inj3 hl3 hc hc' (by
      have := gdvd_sub h G
      rw [show b3 l z - iU17 c' - (b3 l z - iU17 c) = iU17 c - iU17 c' by ring] at this
      exact this)
  have hE : ∀ c', c' < 4 → ((b3 l z - iU17 c').re % l = 0 ∧
      (b3 l z - iU17 c').im % l = 0 ↔ c = c') := fun c' hc' => by
    constructor
    · rintro ⟨e1, e2⟩
      exact hGc c' hc' (gdvd_iff.mpr ⟨Int.dvd_of_emod_eq_zero e1, Int.dvd_of_emod_eq_zero e2⟩)
    · rintro rfl
      obtain ⟨d1, d2⟩ := gdvd_iff.mp G
      exact ⟨Int.emod_eq_zero_of_dvd d1, Int.emod_eq_zero_of_dvd d2⟩
  unfold chiK3
  match c, hc with
  | 0, _ => rw [if_pos ((hE 0 (by decide)).mpr rfl)]
  | 1, _ =>
    rw [if_neg (fun h => absurd ((hE 0 (by decide)).mp h) (by decide)),
      if_pos ((hE 1 (by decide)).mpr rfl)]
  | 2, _ =>
    rw [if_neg (fun h => absurd ((hE 0 (by decide)).mp h) (by decide)),
      if_neg (fun h => absurd ((hE 1 (by decide)).mp h) (by decide)),
      if_pos ((hE 2 (by decide)).mpr rfl)]
  | 3, _ =>
    rw [if_neg (fun h => absurd ((hE 0 (by decide)).mp h) (by decide)),
      if_neg (fun h => absurd ((hE 1 (by decide)).mp h) (by decide)),
      if_neg (fun h => absurd ((hE 2 (by decide)).mp h) (by decide)),
      if_pos ((hE 3 (by decide)).mpr rfl)]

/-- `chiK3 ℓ z = 4` when `ℓ ∣ N z`. -/
theorem chiK3_four {l : ℕ} (hl : IsPrime l) (hl3 : l % 4 = 3) {z : GaussianInt}
    (hN : (l : ℤ) ∣ gN z) : chiK3 l z = 4 := by
  have hl3' : 3 ≤ l := by have := hl.1; omega
  have hz : GDvd l z := gdvd_iff.mpr (sq_dvd3 hl hl3 hN)
  have hb : GDvd l (b3 l z) := by
    unfold b3
    obtain ⟨k, hk⟩ : ∃ k, (l + 1) / 2 = k + 1 := ⟨(l + 1) / 2 - 1, by omega⟩
    rw [hk, pow_succ]
    obtain ⟨w, hw⟩ := hz
    exact ⟨z ^ k * w * (gN z : GaussianInt) ^ ((l - 3) / 4), by rw [hw]; ring⟩
  have hn : ∀ c, c < 4 → ¬ ((b3 l z - iU17 c).re % l = 0 ∧ (b3 l z - iU17 c).im % l = 0) :=
    fun c hc ⟨e1, e2⟩ => iU_ne_zero_mod hl3' hc (by
      have := gdvd_sub hb (gdvd_iff.mpr ⟨Int.dvd_of_emod_eq_zero e1, Int.dvd_of_emod_eq_zero e2⟩)
      rw [show b3 l z - (b3 l z - iU17 c) = iU17 c by ring] at this
      exact this)
  unfold chiK3
  rw [if_neg (hn 0 (by decide)), if_neg (hn 1 (by decide)), if_neg (hn 2 (by decide)),
    if_neg (hn 3 (by decide))]

theorem chiK3_spec {l : ℕ} (hl : IsPrime l) (hl3 : l % 4 = 3) {z : GaussianInt}
    (hN : ¬ (l : ℤ) ∣ gN z) : chiK3 l z < 4 ∧ GDvd l (b3 l z - iU17 (chiK3 l z)) := by
  have hl3' : 3 ≤ l := by have := hl.1; omega
  obtain ⟨c, hc, G⟩ := unit_of_pow3 hl hl3 hN
  rw [chiK3_of hl3' hc G]; exact ⟨hc, G⟩

theorem chiL3_mul {l : ℕ} (hl : IsPrime l) (hl3 : l % 4 = 3) (x y u v : ℤ) :
    chiL3 l (x * u - y * v) (x * v + y * u) = chiL3 l x y * chiL3 l u v := by
  have hl3' : 3 ≤ l := by have := hl.1; omega
  have hprod : (⟨x * u - y * v, x * v + y * u⟩ : GaussianInt) = ⟨x, y⟩ * ⟨u, v⟩ :=
    Zsqrtd.ext (by rw [Zsqrtd.re_mul]; try ring) (by rw [Zsqrtd.im_mul]; try ring)
  unfold chiL3
  rw [hprod]
  by_cases hz : (l : ℤ) ∣ gN ⟨x, y⟩
  · rw [chiK3_four hl hl3 hz, chiK3_four hl hl3 (by rw [gN_mul]; exact Dvd.dvd.mul_right hz _)]
    show (0 : GaussianInt) = 0 * _; ring
  by_cases hw : (l : ℤ) ∣ gN ⟨u, v⟩
  · rw [chiK3_four hl hl3 hw, chiK3_four hl hl3 (by rw [gN_mul]; exact Dvd.dvd.mul_left hw _)]
    show (0 : GaussianInt) = _ * 0; ring
  obtain ⟨c1, G1⟩ := chiK3_spec hl hl3 hz
  obtain ⟨c2, G2⟩ := chiK3_spec hl hl3 hw
  have G : GDvd l (b3 l (⟨x, y⟩ * ⟨u, v⟩) -
      iU17 ((chiK3 l ⟨x, y⟩ + chiK3 l ⟨u, v⟩) % 4)) := by
    rw [b3_mul, iU17_mul _ c1 _ c2]
    obtain ⟨w1, hw1⟩ := G1; obtain ⟨w2, hw2⟩ := G2
    exact ⟨w1 * b3 l ⟨u, v⟩ + iU17 (chiK3 l ⟨x, y⟩) * w2, by
      linear_combination b3 l ⟨u, v⟩ * hw1 + iU17 (chiK3 l ⟨x, y⟩) * hw2⟩
  rw [chiK3_of hl3' (Nat.mod_lt _ (by decide)) G, iU17_mul _ c1 _ c2]

/-! ### The 2-adic pieces: reduction mod 8 and a finite check -/

/-- `χ₈` on residues. -/
def c8i (n : ℤ) : ℤ := TDLean.Millennium.BSD.BC.c8r ((n % 8).toNat)

theorem c8r_refl : ∀ r, r < 8 → TDLean.Millennium.BSD.BC.c8r ((8 - r) % 8) =
    TDLean.Millennium.BSD.BC.c8r r := by decide

theorem c8z_eq (n : ℤ) : c8z n = c8i n := by
  unfold c8z c8i TDLean.Millennium.BSD.BC.c8
  rcases Int.le_total 0 n with h | h
  · rw [show n.natAbs % 8 = (n % 8).toNat by omega]
  · rw [show n.natAbs % 8 = (8 - (n % 8).toNat) % 8 by omega]
    exact c8r_refl _ (by omega)

theorem c8i_emod (n : ℤ) : c8i (n % 8) = c8i n := by
  unfold c8i; rw [Int.emod_emod_of_dvd n (by decide)]

theorem sq_red8 (x : ℤ) : x ^ 2 = (x % 8) ^ 2 + 16 * ((x / 8) * (x % 8) + 4 * (x / 8) ^ 2) := by
  have e := Int.emod_add_mul_ediv x 8
  conv_lhs => rw [← e]
  ring

theorem N4_red (x y : ℤ) : ∃ K : ℤ, (x ^ 2 + y ^ 2) / 4 = ((x % 8) ^ 2 + (y % 8) ^ 2) / 4 + 4 * K := by
  refine ⟨(x / 8) * (x % 8) + 4 * (x / 8) ^ 2 + ((y / 8) * (y % 8) + 4 * (y / 8) ^ 2), ?_⟩
  rw [sq_red8 x, sq_red8 y]
  generalize (x / 8) * (x % 8) + 4 * (x / 8) ^ 2 = A
  generalize (y / 8) * (y % 8) + 4 * (y / 8) ^ 2 = B
  rw [show (x % 8) ^ 2 + 16 * A + ((y % 8) ^ 2 + 16 * B) =
    ((x % 8) ^ 2 + (y % 8) ^ 2) + (4 * (A + B)) * 4 by ring, Int.add_mul_ediv_right _ _ (by decide)]

theorem chiM1_red (x y : ℤ) : chiM1 x y = chiM1 (x % 8) (y % 8) := by
  obtain ⟨K, hK⟩ := N4_red x y
  unfold chiM1
  rw [hK]
  have : (((x % 8) ^ 2 + (y % 8) ^ 2) / 4 + 4 * K) % 2 = (((x % 8) ^ 2 + (y % 8) ^ 2) / 4) % 2 := by
    omega
  rw [this]

theorem chi2_red (x y : ℤ) : chi2 x y = chi2 (x % 8) (y % 8) := by
  obtain ⟨K, hK⟩ := N4_red x y
  unfold chi2
  rw [hK, c8z_eq, c8z_eq, ← c8i_emod (x + y), ← c8i_emod (x % 8 + y % 8),
    show (x + y) % 8 = (x % 8 + y % 8) % 8 from Int.add_emod x y 8]
  have : (3 * (((x % 8) ^ 2 + (y % 8) ^ 2) / 4 + 4 * K) % 4) =
      (3 * (((x % 8) ^ 2 + (y % 8) ^ 2) / 4) % 4) := by omega
  rw [this]

def primQ (x y : ℤ) : Prop := y % 2 = 0 ∧ (x + y) % 4 = 1

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 1024 in
theorem two_mul_check2 : ∀ r : ℕ, r < 8 → ∀ s : ℕ, s < 8 → ∀ t : ℕ, t < 8 → ∀ w : ℕ, w < 8 →
    s % 2 = 0 → (r + s) % 4 = 1 → w % 2 = 0 → (t + w) % 4 = 1 →
    chi2 ((r : ℤ) * t - (s : ℤ) * w) ((r : ℤ) * w + (s : ℤ) * t) = chi2 r s * chi2 t w := by
  decide +kernel

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 1024 in
theorem two_mul_checkM : ∀ r : ℕ, r < 8 → ∀ s : ℕ, s < 8 → ∀ t : ℕ, t < 8 → ∀ w : ℕ, w < 8 →
    s % 2 = 0 → (r + s) % 4 = 1 → w % 2 = 0 → (t + w) % 4 = 1 →
    chiM1 ((r : ℤ) * t - (s : ℤ) * w) ((r : ℤ) * w + (s : ℤ) * t) = chiM1 r s * chiM1 t w := by
  decide +kernel

theorem two_mul_check (r : ℕ) (hr : r < 8) (s : ℕ) (hs : s < 8) (t : ℕ) (ht : t < 8) (w : ℕ)
    (hw : w < 8) (a1 : s % 2 = 0) (a2 : (r + s) % 4 = 1) (a3 : w % 2 = 0) (a4 : (t + w) % 4 = 1) :
    chi2 ((r : ℤ) * t - (s : ℤ) * w) ((r : ℤ) * w + (s : ℤ) * t) = chi2 r s * chi2 t w ∧
    chiM1 ((r : ℤ) * t - (s : ℤ) * w) ((r : ℤ) * w + (s : ℤ) * t) = chiM1 r s * chiM1 t w :=
  ⟨two_mul_check2 r hr s hs t ht w hw a1 a2 a3 a4, two_mul_checkM r hr s hs t ht w hw a1 a2 a3 a4⟩

theorem nat_res8 (x : ℤ) : ∃ r : ℕ, r < 8 ∧ x % 8 = (r : ℤ) :=
  ⟨(x % 8).toNat, by omega, by omega⟩

theorem res8_mul (x y u v : ℤ) :
    (x * u - y * v) % 8 = ((x % 8) * (u % 8) - (y % 8) * (v % 8)) % 8 ∧
    (x * v + y * u) % 8 = ((x % 8) * (v % 8) + (y % 8) * (u % 8)) % 8 := by
  constructor
  · rw [Int.sub_emod, Int.mul_emod x, Int.mul_emod y, ← Int.sub_emod]
  · rw [Int.add_emod, Int.mul_emod x, Int.mul_emod y, ← Int.add_emod]

theorem chi2M1_mul {x y u v : ℤ} (h1 : primQ x y) (h2 : primQ u v) :
    chi2 (x * u - y * v) (x * v + y * u) = chi2 x y * chi2 u v ∧
    chiM1 (x * u - y * v) (x * v + y * u) = chiM1 x y * chiM1 u v := by
  obtain ⟨r, hr, er⟩ := nat_res8 x
  obtain ⟨s, hs, es⟩ := nat_res8 y
  obtain ⟨t, ht, et⟩ := nat_res8 u
  obtain ⟨w, hw, ew⟩ := nat_res8 v
  obtain ⟨m1, m2⟩ := res8_mul x y u v
  have k := two_mul_check r hr s hs t ht w hw (by unfold primQ at h1; omega)
    (by unfold primQ at h1; omega) (by unfold primQ at h2; omega) (by unfold primQ at h2; omega)
  rw [chi2_red (x * u - y * v), chi2_red x, chi2_red u, chiM1_red (x * u - y * v), chiM1_red x,
    chiM1_red u, m1, m2, er, es, et, ew, ← chi2_red, ← chiM1_red]
  exact k

theorem chiP_mul {l : ℕ} (hl : IsPrime l) {x y u v : ℤ} (h1 : primQ x y) (h2 : primQ u v) :
    chiP l (x * u - y * v) (x * v + y * u) = chiP l x y * chiP l u v := by
  unfold chiP
  by_cases h2' : l = 2
  · rw [if_pos h2', if_pos h2', if_pos h2']; exact (chi2M1_mul h1 h2).1
  rw [if_neg h2', if_neg h2', if_neg h2']
  have hl3 : 3 ≤ l := by have := hl.1; omega
  have hodd := prime_odd hl hl3
  by_cases h4 : l % 4 = 1
  · rw [if_pos h4, if_pos h4, if_pos h4]; exact chiL1_mul hl h4 (sqm1_spec hl h4) x y u v
  · rw [if_neg h4, if_neg h4, if_neg h4, (chi2M1_mul h1 h2).2, chiL3_mul hl (by omega)]; ring

theorem chiNF_mul {x y u v : ℤ} (h1 : primQ x y) (h2 : primQ u v) :
    ∀ f n : ℕ, chiNF f n (x * u - y * v) (x * v + y * u) = chiNF f n x y * chiNF f n u v
  | 0, _ => by show (1 : GaussianInt) = 1 * 1; ring
  | f + 1, n => by
    unfold chiNF
    by_cases h : 2 ≤ n
    · rw [if_pos h, if_pos h, if_pos h, chiP_mul (lf_facts h).1 h1 h2, chiNF_mul h1 h2 f]; ring
    · rw [if_neg h, if_neg h, if_neg h]; ring

/-- **`χ_D` is multiplicative on primaries.** -/
theorem chiD_mul (D : ℤ) {x y u v : ℤ} (h1 : primQ x y) (h2 : primQ u v) :
    chiD D (x * u - y * v) (x * v + y * u) = chiD D x y * chiD D u v := by
  unfold chiD
  rw [chiNF_mul h1 h2]
  by_cases h : D < 0
  · rw [if_pos h, if_pos h, if_pos h, (chi2M1_mul h1 h2).2]; ring
  · rw [if_neg h, if_neg h, if_neg h]; ring

/-! ## 4. Rational integers and bad primes -/

theorem two_int_check : ∀ r : ℕ, r < 8 → r % 4 = 1 → chi2 (r : ℤ) 0 = 1 ∧ chiM1 (r : ℤ) 0 = 1 := by
  decide +kernel

theorem chi2M1_int {k : ℤ} (hk : k % 4 = 1) : chi2 k 0 = 1 ∧ chiM1 k 0 = 1 := by
  obtain ⟨r, hr, er⟩ := nat_res8 k
  rw [chi2_red, chiM1_red, er, show (0 : ℤ) % 8 = 0 by rfl]
  exact two_int_check r hr (by omega)

theorem iU_mul_cj_self : ∀ c, c < 4 → iU17 c * cj17 (iU17 c) = 1 := by decide +kernel

theorem chiP_int {l : ℕ} (hl : IsPrime l) {k : ℤ} (hk : k % 4 = 1) (hlk : ¬ (l : ℤ) ∣ k) :
    chiP l k 0 = 1 := by
  unfold chiP
  by_cases h2 : l = 2
  · rw [if_pos h2]; exact (chi2M1_int hk).1
  rw [if_neg h2]
  have hl3 : 3 ≤ l := by have := hl.1; omega
  have hodd := prime_odd hl hl3
  by_cases h4 : l % 4 = 1
  · rw [if_pos h4]
    unfold chiL1
    rw [show k + 0 * sqm1 l = k by ring, show k - 0 * sqm1 l = k by ring]
    unfold chiG17
    exact iU_mul_cj_self _ (chiK_lt4 hl h4 (sqm1_spec hl h4) hlk)
  · rw [if_neg h4, (chi2M1_int hk).2, one_mul]
    have hl3' : l % 4 = 3 := by omega
    -- `b3 ℓ k = k^{ℓ−1} ≡ 1`
    have hb : b3 l ⟨k, 0⟩ = ((k ^ (l - 1) : ℤ) : GaussianInt) := by
      have e0 : (⟨k, 0⟩ : GaussianInt) = (k : GaussianInt) :=
        Zsqrtd.ext (by rw [Zsqrtd.re_intCast]) (by rw [Zsqrtd.im_intCast])
      have eN : gN ⟨k, 0⟩ = k ^ 2 := by show k ^ 2 + (0 : ℤ) ^ 2 = k ^ 2; ring
      unfold b3
      rw [eN, e0, int_pow_cast, int_pow_cast, ← pow_mul, ← pow_add]
      congr 1; omega
    have hf : (l : ℤ) ∣ k ^ (l - 1) - 1 := by
      have hf := flt hl k
      have e : k ^ l = k * k ^ (l - 1) := by rw [← pow_succ']; congr 1; omega
      rw [e, show k * k ^ (l - 1) - k = k * (k ^ (l - 1) - 1) by ring] at hf
      exact (zdvd_mul hl _ _ hf).resolve_left hlk
    have G : GDvd l (b3 l ⟨k, 0⟩ - iU17 0) := by
      rw [hb]
      obtain ⟨r, hr⟩ := hf
      exact ⟨(r : GaussianInt), by
        show ((k ^ (l - 1) : ℤ) : GaussianInt) - 1 = _
        rw [show ((l : ℕ) : GaussianInt) = (((l : ℤ)) : GaussianInt) by push_cast; rfl,
          ← Int.cast_mul, ← hr]; push_cast; ring⟩
    unfold chiL3
    rw [chiK3_of hl3 (by decide) G]; rfl

theorem chiNF_int {k : ℤ} (hk : k % 4 = 1) : ∀ f n : ℕ,
    (∀ l : ℕ, IsPrime l → l ∣ n → ¬ (l : ℤ) ∣ k) → chiNF f n k 0 = 1
  | 0, _, _ => rfl
  | f + 1, n, H => by
    unfold chiNF
    by_cases h : 2 ≤ n
    · rw [if_pos h]
      obtain ⟨hlp, _, he, _, _⟩ := lf_facts h
      generalize TDLean.Factor.EuclidLoop.lf n = l at hlp he ⊢
      rw [chiP_int hlp hk (H l hlp ⟨n / l, he⟩), one_mul]
      exact chiNF_int hk f (n / l) fun q hq hqd => H q hq (by
        obtain ⟨c, hc⟩ := hqd; exact ⟨l * c, by rw [he, hc]; ring⟩)
    · rw [if_neg h]

/-- **`χ_D(k) = 1`** for a rational `k ≡ 1 (mod 4)` with no odd prime factor in common with `D`. -/
theorem chiD_int {D k : ℤ} (hk : k % 4 = 1)
    (H : ∀ l : ℕ, IsPrime l → (l : ℤ) ∣ D → ¬ (l : ℤ) ∣ k) : chiD D k 0 = 1 := by
  unfold chiD
  rw [chiNF_int hk _ _ fun l hl hld => H l hl (by
    rcases Int.natAbs_eq D with e | e
    · rw [e]; exact Int.ofNat_dvd.mpr hld
    · rw [e]; exact Int.dvd_neg.mpr (Int.ofNat_dvd.mpr hld))]
  by_cases h : D < 0
  · rw [if_pos h, (chi2M1_int hk).2]; ring
  · rw [if_neg h]; ring

theorem chiP_bad {l : ℕ} (hl : IsPrime l) (h2 : l ≠ 2) {x y : ℤ} (h : (l : ℤ) ∣ x ^ 2 + y ^ 2) :
    chiP l x y = 0 := by
  unfold chiP
  rw [if_neg h2]
  have hl3 : 3 ≤ l := by have := hl.1; omega
  have hodd := prime_odd hl hl3
  by_cases h4 : l % 4 = 1
  · rw [if_pos h4]
    have hJ := sqm1_spec hl h4
    obtain ⟨s, hs⟩ := hJ
    obtain ⟨t, ht⟩ := h
    have hp : (l : ℤ) ∣ (x + y * sqm1 l) * (x - y * sqm1 l) :=
      ⟨t - y ^ 2 * s, by linear_combination ht - y ^ 2 * hs⟩
    unfold chiL1
    rcases zdvd_mul hl _ _ hp with hd | hd
    · unfold chiG17; rw [chiK17_dvd hd]; show (0 : GaussianInt) * _ = 0; ring
    · unfold chiG17; rw [chiK17_dvd hd (p := l)]; show _ * cj17 0 = 0; rw [show cj17 0 = 0 by rfl]; ring
  · rw [if_neg h4]
    unfold chiL3
    rw [chiK3_four hl (by omega) (show (l : ℤ) ∣ gN ⟨x, y⟩ from h)]
    show _ * (0 : GaussianInt) = 0; ring

theorem chiNF_bad {l : ℕ} (hl : IsPrime l) (h2 : l ≠ 2) {x y : ℤ} (h : (l : ℤ) ∣ x ^ 2 + y ^ 2) :
    ∀ f n : ℕ, n ≤ f → 0 < n → l ∣ n → chiNF f n x y = 0
  | 0, n, hn, hn0, _ => absurd hn0 (by omega)
  | f + 1, n, hn, hn0, hld => by
    unfold chiNF
    have h2n : 2 ≤ n := by have := Nat.le_of_dvd hn0 hld; have := hl.1; omega
    rw [if_pos h2n]
    obtain ⟨hlp, _, he, hlt, hm0⟩ := lf_facts h2n
    generalize TDLean.Factor.EuclidLoop.lf n = q at hlp he hlt hm0 ⊢
    by_cases hq : q = l
    · subst hq; rw [chiP_bad hlp h2 h]; ring
    · have hd : l ∣ n / q := by
        have : (l : ℤ) ∣ (q : ℤ) * ((n / q : ℕ) : ℤ) := by
          rw [← Nat.cast_mul, ← he]; exact Int.ofNat_dvd.mpr hld
        rcases zdvd_mul hl _ _ this with h' | h'
        · exfalso
          rcases hlp.2 l (Int.ofNat_dvd.mp h') with e | e
          · have := hl.1; omega
          · exact hq e.symm
        · exact Int.ofNat_dvd.mp h'
      rw [chiNF_bad hl h2 h f (n / q) (by omega) hm0 hd]; ring

/-- **`χ_D(α) = 0`** when an odd prime `ℓ ∣ D` divides `N α`. -/
theorem chiD_bad {D : ℤ} (hD0 : D ≠ 0) {l : ℕ} (hl : IsPrime l) (h2 : l ≠ 2) (hlD : (l : ℤ) ∣ D) {x y : ℤ}
    (h : (l : ℤ) ∣ x ^ 2 + y ^ 2) : chiD D x y = 0 := by
  unfold chiD
  rw [chiNF_bad hl h2 h D.natAbs D.natAbs (le_refl _) (by omega) (by
    have := Int.natAbs_dvd_natAbs.mpr hlD; simpa using this)]
  ring

/-! ## 5. `ψ_D` -/

/-- **`ψ_D` is multiplicative on primaries** (real part). -/
theorem psiQ_mul (D : ℤ) {x y u v : ℤ} (h1 : primQ x y) (h2 : primQ u v) :
    psiReQ D (x * u - y * v) (x * v + y * u) = psiReQ D x y * psiReQ D u v - psiImQ D x y * psiImQ D u v := by
  unfold psiReQ psiImQ
  rw [chiD_mul D h1 h2, cj17_mul]
  have e : (⟨x * u - y * v, x * v + y * u⟩ : GaussianInt) = ⟨x, y⟩ * ⟨u, v⟩ :=
    Zsqrtd.ext (by rw [Zsqrtd.re_mul]; try ring) (by rw [Zsqrtd.im_mul]; try ring)
  rw [e]
  generalize cj17 (chiD D x y) = A
  generalize cj17 (chiD D u v) = B
  simp only [Zsqrtd.re_mul, Zsqrtd.im_mul]; ring

theorem psiQ_scale (D : ℤ) {k : ℤ} (hk : k % 4 = 1)
    (H : ∀ l : ℕ, IsPrime l → (l : ℤ) ∣ D → ¬ (l : ℤ) ∣ k) {u v : ℤ} (h : primQ u v) :
    psiReQ D (k * u) (k * v) = k * psiReQ D u v := by
  have hk1 : primQ k 0 := ⟨rfl, by omega⟩
  have := psiQ_mul D hk1 h
  rw [show k * u - 0 * v = k * u by ring, show k * v + 0 * u = k * v by ring] at this
  rw [this]
  unfold psiReQ psiImQ
  rw [chiD_int hk H]
  simp only [show cj17 1 = 1 by rfl, one_mul, Zsqrtd.re_mul, Zsqrtd.im_mul]
  show k * _ - 0 * _ = _
  ring

/-- `ψ_D(π̄) = conj ψ_D(π)` at a primary prime of norm `p ∤ D`. -/
theorem psiQ_conj {D : ℤ} (hD0 : D ≠ 0) {p : ℕ} (hp : IsPrime p) (h1 : p % 4 = 1)
    (hpD : ¬ (p : ℤ) ∣ D) {a b : ℤ} (hab : (p : ℤ) = a ^ 2 + b ^ 2) (hb : b % 2 = 0) :
    psiReQ D a (-b) = psiReQ D a b ∧ psiImQ D a (-b) = -psiImQ D a b := by
  obtain ⟨I, hI, hπ⟩ := exists_I17 hp h1 hab
  have hab' : (p : ℤ) = a ^ 2 + (-b) ^ 2 := by rw [hab]; ring
  have hπ' : (p : ℤ) ∣ a + -b * -I := by rw [show a + -b * -I = a + b * I by ring]; exact hπ
  have hI' : (p : ℤ) ∣ (-I) ^ 2 + 1 := by rw [neg_sq]; exact hI
  have e1 := chiD_prime hp h1 hI hab hb hπ hD0 hpD
  have e2 := chiD_prime hp h1 hI' hab' (by omega) hπ' hD0 hpD
  rw [chiG17_negI hp h1 hI] at e2
  unfold psiReQ psiImQ
  rw [e1, e2]
  generalize chiG17 p I D = u
  unfold cj17
  simp only [Zsqrtd.re_mul, Zsqrtd.im_mul]
  constructor <;> ring

/-- info: 'TDLean.Millennium.BSD.QT.chiD_prime' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms chiD_prime

/-- info: 'TDLean.Millennium.BSD.QT.chiD_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms chiD_mul

/-- info: 'TDLean.Millennium.BSD.QT.chiD_int' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms chiD_int

/-- info: 'TDLean.Millennium.BSD.QT.chiD_bad' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms chiD_bad

/-- info: 'TDLean.Millennium.BSD.QT.psiQ_conj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms psiQ_conj

end TDLean.Millennium.BSD.QT
