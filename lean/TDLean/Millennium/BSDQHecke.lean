import TDLean.Millennium.BSDQChar
import TDLean.Millennium.BSD17CoeffHecke

/-!
# Quartic twists: `aₙ(y² = x³ − Dx)` are the Hecke coefficients of `ψ_D`, for every `D ≠ 0`

With `ψ_D(α) = conj((D/α)₄) α` (`psiReQ D`, `psiImQ D`, `BSDQChar`) and

    thetaCoeffQ D n = Σ_{α primary, N α = n} Re ψ_D(α)

(`tcBox n (tcQw n (psiReQ D))`, the lattice sum of `BSDThetaCoeff`), Hecke's relations are proved
as in `BSD17CoeffHecke` (whose weighted lattice lemmas `tcPw17_pi`, `tcPw17_scale`, `tc17_split`
hold for any weight and are reused), now for every `D`:

* `p ≡ 1 (4)`, `p ∤ D`, `π = a + bi` primary: `2 Re ψ_D(π) P(m) = P(pm) + R(m)` (`psiQ_conj`),
  `R(m) = 0` for `p ∤ m`, `R(pm) = p P(m)` (`chiD_int`: `ψ_D(p) = p`);
* `p ≡ 3 (4)`, `p ∤ D`: `P(pm) = 0` for `p ∤ m`, `P(p²m) = ψ_D(−p) P(m) = −p P(m)`;
* `p = 2` or odd `p ∣ D`: `P(pm) = 0` (`chiD_bad`; `p = 2` ramified), and `a_p = 0`, `p ∣ Δ`.

With `ap_WD` and `chiD_prime` (`a_p = 2 Re ψ_D(π)` at the good split primes):

**`aN_WD`**: for every `D ≠ 0` and `n ≥ 1`, `aₙ(y² = x³ − Dx) = thetaCoeffQ D n`.
Tier `[propext, Quot.sound]`.
-/

namespace TDLean.Millennium.BSD.QT

open TDLean.Constructive TDLean.Constructive.Cx TDLean.Factor TDLean.Factor.FactorGraph
open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Millennium.BSD.CF

set_option linter.unusedSectionVars false

/-- **The Hecke coefficients of `ψ_D`**: `Σ_{α primary, N α = n} Re ψ_D(α)`. -/
def thetaCoeffQ (D : ℤ) (n : ℕ) : ℤ := tcBox n (tcQw n (psiReQ D))

/-- `Σ_{α primary, N α = n} Im ψ_D(α)`. -/
def tcIQ (D : ℤ) (n : ℕ) : ℤ := tcBox n (tcQw n (psiImQ D))

/-- `R(m) = Σ_{N β = pm, p ∣ β} Re ψ_D(β)`. -/
def tcRQ (D : ℤ) (p m : ℕ) : ℤ :=
  tcBox (p * m) (fun x y => if x % (p : ℤ) = 0 ∧ y % (p : ℤ) = 0 then
    tcQw (p * m) (psiReQ D) x y else 0)

section Hecke

variable {D : ℤ} (hD0 : D ≠ 0)
include hD0

/-- `p ∤ k` for primes `p ≠ ℓ`. -/
theorem coprime_prime {p : ℕ} (hp : IsPrime p) :
    ∀ l : ℕ, IsPrime l → (l : ℤ) ∣ (p : ℤ) → ¬ (p : ℤ) ∣ D → (l : ℤ) ∣ D → False := by
  intro l hl hlp hpD hlD
  rcases hp.2 l (Int.ofNat_dvd.mp hlp) with e | e
  · have := hl.1; omega
  · subst e; exact hpD hlD

theorem cop_p {p : ℕ} (hp : IsPrime p) (hpD : ¬ (p : ℤ) ∣ D) :
    ∀ l : ℕ, IsPrime l → (l : ℤ) ∣ D → ¬ (l : ℤ) ∣ (p : ℤ) :=
  fun l hl hlD hlp => coprime_prime hD0 hp l hl hlp hpD hlD

theorem cop_negp {p : ℕ} (hp : IsPrime p) (hpD : ¬ (p : ℤ) ∣ D) :
    ∀ l : ℕ, IsPrime l → (l : ℤ) ∣ D → ¬ (l : ℤ) ∣ -(p : ℤ) :=
  fun l hl hlD hlp => coprime_prime hD0 hp l hl (Int.dvd_neg.mp hlp) hpD hlD

/-- **Hecke relation at `p ≡ 1 (mod 4)`, `p ∤ D`**: `2 Re ψ_D(π) P(m) = P(pm) + R(m)`. -/
theorem tcPQ_hecke1 {p : ℕ} (hp : IsPrime p) (hp1 : p % 4 = 1) (hpD : ¬ (p : ℤ) ∣ D) {a b : ℤ}
    (hab : (p : ℤ) = a ^ 2 + b ^ 2) (hb : b % 2 = 0) (h4 : (a + b) % 4 = 1) (m : ℕ) :
    2 * psiReQ D a b * thetaCoeffQ D m = thetaCoeffQ D (p * m) + tcRQ D p m := by
  have A := tcPw17_pi (psiReQ D) hp hp1 hab hb h4 m
  have B := tcPw17_pi (psiReQ D) hp hp1 (a := a) (b := -b) (by rw [hab]; ring) (by omega)
    (by omega) m
  have L : ∀ c, primQ a c → tcBox m (tcQw m fun u v => psiReQ D (a * u - c * v) (a * v + c * u)) =
      psiReQ D a c * thetaCoeffQ D m + (-psiImQ D a c) * tcIQ D m := by
    intro c hc; unfold thetaCoeffQ tcIQ; rw [← tcBox_mul, ← tcBox_mul, ← tcBox_add]
    exact tcBox_congr fun x y _ _ => by
      unfold tcQw
      split
      · next h => exact (psiQ_mul D hc ⟨h.1, h.2.1⟩).trans (by ring)
      · ring
  have S := tcBox_add (p * m)
    (fun x y => if (y * a - x * b) % p = 0 then tcQw (p * m) (psiReQ D) x y else 0)
    (fun x y => if (y * a - x * -b) % p = 0 then tcQw (p * m) (psiReQ D) x y else 0)
  rw [A, B, L b ⟨hb, h4⟩, L (-b) ⟨by omega, by omega⟩,
    tcBox_congr (G := fun x y => tcQw (p * m) (psiReQ D) x y +
      (if x % (p : ℤ) = 0 ∧ y % (p : ℤ) = 0 then tcQw (p * m) (psiReQ D) x y else 0))
      (fun x y _ _ => tc17_split (psiReQ D) hp hp1 hab m x y), tcBox_add] at S
  have hc := psiQ_conj hD0 hp hp1 hpD hab hb
  rw [show thetaCoeffQ D (p * m) + tcRQ D p m = _ from S, hc.1, hc.2]; ring

theorem tcRQ_zero {p m : ℕ} (hp2 : 2 ≤ p) (hm : ¬ p ∣ m) : tcRQ D p m = 0 :=
  tcBox_zero fun x y _ _ => by
    by_cases c : x % (p : ℤ) = 0 ∧ y % (p : ℤ) = 0
    · rw [if_pos c]
      by_cases hQ : tcQw (p * m) (psiReQ D) x y = 0
      · exact hQ
      · exfalso
        obtain ⟨-, -, c3⟩ := tcQw_ne hQ
        exact hm (dvd_m_of hp2 (zdvd_of_emod c.1) (zdvd_of_emod c.2) c3)
    · rw [if_neg c]

/-- `Σ_{N α = m} Re ψ_D(kα) = k P(m)` for `k ≡ 1 (4)` prime to the odd part of `D`. -/
theorem tcPQ_scaled {k : ℤ} (hk : k % 4 = 1)
    (H : ∀ l : ℕ, IsPrime l → (l : ℤ) ∣ D → ¬ (l : ℤ) ∣ k) (m : ℕ) :
    tcBox m (tcQw m fun u v => psiReQ D (k * u) (k * v)) = k * thetaCoeffQ D m := by
  unfold thetaCoeffQ
  rw [← tcBox_mul]
  exact tcBox_congr fun x y _ _ => by
    unfold tcQw
    split
    · next h => exact psiQ_scale D hk H ⟨h.1, h.2.1⟩
    · ring

theorem tcRQ_mul {p : ℕ} (hp : IsPrime p) (hp1 : p % 4 = 1) (hpD : ¬ (p : ℤ) ∣ D) (m : ℕ) :
    tcRQ D p (p * m) = p * thetaCoeffQ D m := by
  unfold tcRQ
  rw [show p * (p * m) = (p * p) * m by rw [Nat.mul_assoc]]
  rw [tcPw17_scale (psiReQ D) (k := (p : ℤ)) (by omega) (by have := hp.1; omega) (q := p * p)
    (by push_cast; rfl) m]
  exact tcPQ_scaled hD0 (by omega) (cop_p hD0 hp hpD) m

theorem tcPQ_3zero {p m : ℕ} (hp : IsPrime p) (h3 : p % 4 = 3) (hm : ¬ p ∣ m) :
    thetaCoeffQ D (p * m) = 0 :=
  tcBox_zero fun x y _ _ => by
    by_cases hQ : tcQw (p * m) (psiReQ D) x y = 0
    · exact hQ
    · exfalso
      obtain ⟨-, -, c3⟩ := tcQw_ne hQ
      have : (p : ℤ) ∣ x ^ 2 + y ^ 2 := ⟨m, by rw [c3]; push_cast; rfl⟩
      obtain ⟨hx, hy⟩ := sq_dvd3 hp h3 this
      exact hm (dvd_m_of hp.1 hx hy c3)

theorem tcPQ_3mul {p : ℕ} (hp : IsPrime p) (h3 : p % 4 = 3) (hpD : ¬ (p : ℤ) ∣ D) (m : ℕ) :
    thetaCoeffQ D (p * p * m) = -(p : ℤ) * thetaCoeffQ D m := by
  rw [← tcPQ_scaled hD0 (k := -(p : ℤ)) (by omega) (cop_negp hD0 hp hpD) m,
    ← tcPw17_scale (psiReQ D) (k := -(p : ℤ)) (by omega)
    (by have := hp.1; omega) (q := p * p) (by push_cast; ring) m]
  unfold thetaCoeffQ
  exact tcBox_congr fun x y _ _ => by
    by_cases hQ : tcQw (p * p * m) (psiReQ D) x y = 0
    · rw [hQ]; split <;> rfl
    · obtain ⟨-, -, c3⟩ := tcQw_ne hQ
      have : (p : ℤ) ∣ x ^ 2 + y ^ 2 := ⟨p * m, by rw [c3]; push_cast; ring⟩
      obtain ⟨hx, hy⟩ := sq_dvd3 hp h3 this
      rw [if_pos ⟨emod_of_zdvd (Int.neg_dvd.mpr hx), emod_of_zdvd (Int.neg_dvd.mpr hy)⟩]

theorem tcPQ_2 (m : ℕ) : thetaCoeffQ D (2 * m) = 0 :=
  tcBox_zero fun x y _ _ => by
    by_cases hQ : tcQw (2 * m) (psiReQ D) x y = 0
    · exact hQ
    · exfalso
      obtain ⟨c1, c2, c3⟩ := tcQw_ne hQ
      have ex : x = 2 * (x / 2) + 1 := by omega
      have ey : y = 2 * (y / 2) := by omega
      generalize x / 2 = s at ex
      generalize y / 2 = t at ey
      have e : x ^ 2 + y ^ 2 = 4 * (s * s + s + t * t) + 1 := by rw [ex, ey]; ring
      rw [e] at c3
      push_cast at c3
      generalize s * s + s + t * t = K at c3
      omega

/-- `P(ℓm) = 0` for an odd prime `ℓ ∣ D`. -/
theorem tcPQ_bad {l : ℕ} (hl : IsPrime l) (h2 : l ≠ 2) (hlD : (l : ℤ) ∣ D) (m : ℕ) :
    thetaCoeffQ D (l * m) = 0 :=
  tcBox_zero fun x y _ _ => by
    by_cases hQ : tcQw (l * m) (psiReQ D) x y = 0
    · exact hQ
    · obtain ⟨c1, c2, c3⟩ := tcQw_ne hQ
      have h : (l : ℤ) ∣ x ^ 2 + y ^ 2 := ⟨m, by rw [c3]; push_cast; rfl⟩
      rw [tcQw_pos ⟨c1, c2, c3⟩]
      unfold psiReQ
      rw [chiD_bad hD0 hl h2 hlD h]
      show (cj17 0 * _).re = 0
      rw [show cj17 0 = 0 by rfl, zero_mul]; rfl

end Hecke

/-! ## The curve side -/

theorem bad_WD_two (D : ℤ) : (2 : ℤ) ∣ (WD D).Δ := ⟨32 * D ^ 3, by rw [WD_disc]; ring⟩

theorem bad_WD {D : ℤ} {l : ℕ} (hlD : (l : ℤ) ∣ D) : (l : ℤ) ∣ (WD D).Δ := by
  obtain ⟨r, hr⟩ := hlD
  exact ⟨64 * r * D ^ 2, by rw [WD_disc, hr]; ring⟩

theorem good_WD {D : ℤ} {p : ℕ} (hp : IsPrime p) (h2 : p ≠ 2) (hpD : ¬ (p : ℤ) ∣ D) :
    goodZ (WD D) p = true := by
  rw [goodZ_iff, WD_disc]
  intro h
  have n64 : ¬ (p : ℤ) ∣ 64 := by
    rw [show (64 : ℤ) = 2 ^ 6 by rfl]
    exact dvd_two_pow hp (not_dvd_two hp h2) 6
  rcases zdvd_mul hp _ _ h with h | h
  · exact n64 h
  · exact dvd_two_pow hp hpD 3 h

/-- **`a_p = 2 Re ψ_D(π)`** at every prime `p ≡ 1 (4)`, `p ∤ D`, `π = a + bi` primary. -/
theorem ap_WD_psi {D : ℤ} (hD0 : D ≠ 0) {p : ℕ} (hp : IsPrime p) (h1 : p % 4 = 1)
    (hpD : ¬ (p : ℤ) ∣ D) {a b : ℤ} (hab : (p : ℤ) = a ^ 2 + b ^ 2) (hb : b % 2 = 0)
    (h4 : (a + b) % 4 = 1) : apZ (WD D) p = 2 * psiReQ D a b := by
  obtain ⟨I, hI, hπ⟩ := exists_I17 hp h1 hab
  rw [ap_WD D hp h1 hpD hab hb h4 hI hπ]
  unfold psiReQ
  rw [chiD_prime hp h1 hI hab hb hπ hD0 hpD]

/-- At a bad prime with `a_p = 0`, `P(pᵏ m) = a_{pᵏ} P(m)` reduces to `P(p · _) = 0`. -/
theorem tcPQ_pow_bad {D : ℤ} {p : ℕ} (hbad : (p : ℤ) ∣ (WD D).Δ) (ha : apZ (WD D) p = 0)
    (hz : ∀ m, thetaCoeffQ D (p * m) = 0) (m : ℕ) :
    ∀ k, thetaCoeffQ D (p ^ k * m) = apkZ (WD D) p k * thetaCoeffQ D m
  | 0 => by rw [pow_zero, Nat.one_mul]; exact (Int.one_mul _).symm
  | k + 1 => by
    rw [apkZ_bad (WD D) p hbad, ha, zero_pow (Nat.succ_ne_zero k), Int.zero_mul,
      show p ^ (k + 1) * m = p * (p ^ k * m) by ring]
    exact hz _

/-- **`P(pᵏm) = a_{pᵏ} P(m)`** for `p ∤ m`. -/
theorem tcPQ_pow {D : ℤ} (hD0 : D ≠ 0) {p : ℕ} (hp : IsPrime p) {m : ℕ} (hm : ¬ p ∣ m) :
    ∀ k, thetaCoeffQ D (p ^ k * m) = apkZ (WD D) p k * thetaCoeffQ D m := by
  by_cases h2 : p = 2
  · subst h2
    exact tcPQ_pow_bad (bad_WD_two D) (ap_WD_two D) (tcPQ_2 hD0) m
  by_cases hpD : (p : ℤ) ∣ D
  · exact tcPQ_pow_bad (bad_WD hpD) (ap_WD_bad D hp h2 hpD) (tcPQ_bad hD0 hp h2 hpD) m
  have hodd : p % 2 = 1 := by
    by_cases h : p % 2 = 0
    · exfalso
      rcases hp.2 2 (Nat.dvd_of_mod_eq_zero h) with e | e
      · exact absurd e (by decide)
      · exact h2 e.symm
    · omega
  have hg := good_WD hp h2 hpD
  have hrec : ∀ k, apkZ (WD D) p (k + 1 + 1) =
      apZ (WD D) p * apkZ (WD D) p (k + 1) - p * apkZ (WD D) p k := fun k => by
    show apZ (WD D) p * apkZ (WD D) p (k + 1) - (if goodZ (WD D) p then (p : ℤ) else 0) *
      apkZ (WD D) p k = _
    rw [if_pos hg]
  have h1' : apkZ (WD D) p 1 = apZ (WD D) p := rfl
  suffices HH : ∀ k, thetaCoeffQ D (p ^ k * m) = apkZ (WD D) p k * thetaCoeffQ D m ∧
      thetaCoeffQ D (p ^ (k + 1) * m) = apkZ (WD D) p (k + 1) * thetaCoeffQ D m from
    fun k => (HH k).1
  by_cases h1 : p % 4 = 1
  · obtain ⟨a, b, hab, hb, h4, -⟩ := fermat_two_sq hp h1
    have hap := ap_WD_psi hD0 hp h1 hpD hab hb h4
    intro k
    induction k with
    | zero =>
      refine ⟨by rw [pow_zero, Nat.one_mul]; exact (Int.one_mul _).symm, ?_⟩
      have HK := tcPQ_hecke1 hD0 hp h1 hpD hab hb h4 m
      rw [tcRQ_zero hD0 hp.1 hm, Int.add_zero] at HK
      rw [Nat.zero_add, pow_one, h1', hap]; exact HK.symm
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      have HK := tcPQ_hecke1 hD0 hp h1 hpD hab hb h4 (p ^ (k + 1) * m)
      have e1 : p * (p ^ (k + 1) * m) = p ^ (k + 1 + 1) * m := by ring
      have e2 : p ^ (k + 1) * m = p * (p ^ k * m) := by ring
      have R := tcRQ_mul hD0 hp h1 hpD (p ^ k * m)
      rw [← e2] at R
      rw [e1, R, ih.1, ih.2] at HK
      rw [hrec, hap]
      linear_combination -1 * HK
  · have h3 : p % 4 = 3 := by omega
    intro k
    induction k with
    | zero =>
      refine ⟨by rw [pow_zero, Nat.one_mul]; exact (Int.one_mul _).symm, ?_⟩
      rw [Nat.zero_add, pow_one, tcPQ_3zero hD0 hp h3 hm, h1', ap_WD_three D hp h3, Int.zero_mul]
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      rw [show p ^ (k + 1 + 1) * m = p * p * (p ^ k * m) by ring, tcPQ_3mul hD0 hp h3 hpD, ih.1,
        hrec, ap_WD_three D hp h3]
      ring

theorem tcPQ_one (D : ℤ) : thetaCoeffQ D 1 = 1 := by
  unfold thetaCoeffQ
  rw [tcBox_one (x0 := 1) (y0 := 0) (by unfold tcIn; decide) (by unfold tcIn; decide)
    (fun x y hx hy hne => by
      unfold tcIn at hx hy
      unfold tcQw
      split
      · next c =>
        exfalso
        have ex : x = -1 ∨ x = 0 ∨ x = 1 := by push_cast at hx; omega
        have ey : y = -1 ∨ y = 0 ∨ y = 1 := by push_cast at hy; omega
        rcases ex with rfl | rfl | rfl <;> rcases ey with rfl | rfl | rfl <;>
          first | exact hne ⟨rfl, rfl⟩ | exact absurd c (by decide)
      · rfl)]
  rw [tcQw_pos (by decide)]
  unfold psiReQ
  rw [chiD_int (by decide) fun l hl _ hl1 => by
    have := Int.le_of_dvd (by decide) hl1; have := hl.1; omega]
  rfl

/-- **The L-series coefficients of every quartic twist `y² = x³ − Dx` are the Hecke
coefficients of `ψ_D(α) = conj((D/α)₄) α`**: `aₙ(W_D) = Σ_{α primary, N α = n} Re ψ_D(α)` for
all `n ≥ 1`, every `D ≠ 0`, choice-free. -/
theorem aN_WD (D : ℤ) (hD0 : D ≠ 0) (n : ℕ) (hn : 0 < n) : aN (WD D) n = thetaCoeffQ D n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h1 : n = 1
    · subst h1
      rw [show aN (WD D) 1 = 1 from mulN_at_one _ (fun _ => rfl), tcPQ_one]
    · obtain ⟨i, -, hi⟩ := exists_exp_pos (show 2 ≤ n by omega)
      have hdvd : nthPrime i ∣ n := by
        have := ZGraph.prime_dvd_eval hi; rwa [eval_ofNat n hn] at this
      have hp := isPrime_nth i
      obtain ⟨k, m, e, hm0, hm⟩ := tc_decomp hp.1 n hn
      have hk : k ≠ 0 := by
        rintro rfl; rw [pow_zero, Nat.one_mul] at e; subst e; exact hm hdvd
      have hmn : m < n := by
        have h2 : nthPrime i ≤ nthPrime i ^ k := Nat.le_self_pow hk _
        have h3 : 2 * m ≤ nthPrime i ^ k * m := Nat.mul_le_mul_right m (by have := hp.1; omega)
        omega
      rw [e, aN_split (WD D) hm0 hm, tcPQ_pow hD0 hp hm, ih m hmn hm0]

/-- info: 'TDLean.Millennium.BSD.QT.ap_WD_psi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ap_WD_psi

/-- info: 'TDLean.Millennium.BSD.QT.tcPQ_pow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms tcPQ_pow

/-- info: 'TDLean.Millennium.BSD.QT.aN_WD' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms aN_WD

end TDLean.Millennium.BSD.QT
