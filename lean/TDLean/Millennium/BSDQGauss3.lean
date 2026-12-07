import TDLean.Millennium.BSDQGauss2

/-!
# Quartic twists, Gauss sums III: the odd part of `χ_D` and its Gauss sum by CRT, choice-free

The quartic symbol `χ_D = (−1/α)₄^{[D<0]} Π_{ℓ ∣ |D|} χ_ℓ` (`QT.chiD`, primes with multiplicity by
least factors) splits as (`chiNF_dec`)

    chiNF |D| = chiM1^{cnt3} · chi2^{cnt2} · oddNF,      oddNF = Π_{ℓ odd} χ'_ℓ,

with `χ'_ℓ = chiO ℓ` the local symbols of `BSDQGauss2` (`cnt3` counts the prime factors `≡ 3 mod 4`,
`cnt2` the factors `2`). With `Λ = conj(oddNF)` and `r = rodd n` the odd radical of `n`
(`roddF`, by the same recursion), for every `n` whose odd primes occur at most cubed,
**`gaussInd`**: for every base modulus `M₀` with no odd prime factor and every `F₀` periodic mod
`M₀`, there is `c ≡ r⁻¹ (mod M₀)` with

    (F₀ Λ)^(β) mod M₀ r  =  F̂₀(cβ) mod M₀ · r · Λ(i) · Λ(β).

The proof is an induction on `n` along the least factor: the factor `ℓ^v` of the least odd prime is
split off (`peel`, using that `lf(n/ℓ) = ℓ` while `ℓ ∣ n/ℓ`), the CRT for a prime `ℓ ∤ M`
(`crt_dft`, from `crt_prodK` and `eQ_splitN`) factors the transform, `lamO_gauss` evaluates the
local factor and the rational multipliers drop out (`χ'(k) = 1`).

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.BSD.QG

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime lf lf_spec lf_prime LeastFactor)
open TDLean.Millennium.BSD.CF
open TDLean.Millennium.BSD.QT

set_option linter.unusedSectionVars false
set_option linter.style.show false

/-! ## The decomposition of `chiNF` -/

/-- `Π_{ℓ ∣ n, ℓ odd} χ'_ℓ` (with multiplicity), by least factors with fuel. -/
def oddNF : ℕ → ℕ → ℤ → ℤ → GaussianInt
  | 0, _, _, _ => 1
  | f + 1, n, x, y => if 2 ≤ n then (if lf n = 2 then 1 else chiO (lf n) x y) * oddNF f (n / lf n) x y else 1

/-- The number of prime factors `≡ 3 (mod 4)`, with multiplicity. -/
def cnt3 : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f + 1, n => if 2 ≤ n then (if lf n ≠ 2 ∧ lf n % 4 ≠ 1 then 1 else 0) + cnt3 f (n / lf n) else 0

/-- The number of factors `2`. -/
def cnt2 : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f + 1, n => if 2 ≤ n then (if lf n = 2 then 1 else 0) + cnt2 f (n / lf n) else 0

/-- The odd radical: each odd prime counted at its last occurrence. -/
def roddF : ℕ → ℕ → ℕ
  | 0, _ => 1
  | f + 1, n => if 2 ≤ n then (if lf n = 2 ∨ (n / lf n) % lf n = 0 then 1 else lf n) * roddF f (n / lf n) else 1

theorem chiP_split (l : ℕ) (x y : ℤ) : QT.chiP l x y =
    chiM1 x y ^ (if l ≠ 2 ∧ l % 4 ≠ 1 then 1 else 0) * chi2 x y ^ (if l = 2 then 1 else 0) *
      (if l = 2 then 1 else chiO l x y) := by
  unfold QT.chiP chiO
  by_cases h2 : l = 2
  · subst h2; simp
  · by_cases h1 : l % 4 = 1
    · simp [h2, h1]
    · simp [h2, h1]

theorem chiNF_dec (x y : ℤ) : ∀ f n : ℕ,
    chiNF f n x y = chiM1 x y ^ cnt3 f n * chi2 x y ^ cnt2 f n * oddNF f n x y
  | 0, n => by simp [chiNF, cnt3, cnt2, oddNF]
  | f + 1, n => by
    unfold chiNF cnt3 cnt2 oddNF
    by_cases h : 2 ≤ n
    · simp only [if_pos h]
      rw [chiNF_dec x y f, chiP_split, pow_add, pow_add]
      ring
    · simp only [if_neg h]; ring

/-! ## Fuel independence and unfolding -/

theorem oddNF_fi (x y : ℤ) : ∀ f g m : ℕ, m ≤ f → m ≤ g → oddNF f m x y = oddNF g m x y
  | 0, 0, _, _, _ => rfl
  | 0, g + 1, m, h1, _ => by
    have : m = 0 := by omega
    subst this; simp [oddNF]
  | f + 1, 0, m, _, h2 => by
    have : m = 0 := by omega
    subst this; simp [oddNF]
  | f + 1, g + 1, m, h1, h2 => by
    unfold oddNF
    by_cases h : 2 ≤ m
    · simp only [if_pos h]
      obtain ⟨_, _, _, hlt, _⟩ := lf_facts h
      rw [oddNF_fi x y f g (m / lf m) (by omega) (by omega)]
    · simp only [if_neg h]

theorem roddF_fi : ∀ f g m : ℕ, m ≤ f → m ≤ g → roddF f m = roddF g m
  | 0, 0, _, _, _ => rfl
  | 0, g + 1, m, h1, _ => by
    have : m = 0 := by omega
    subst this; simp [roddF]
  | f + 1, 0, m, _, h2 => by
    have : m = 0 := by omega
    subst this; simp [roddF]
  | f + 1, g + 1, m, h1, h2 => by
    unfold roddF
    by_cases h : 2 ≤ m
    · simp only [if_pos h]
      obtain ⟨_, _, _, hlt, _⟩ := lf_facts h
      rw [roddF_fi f g (m / lf m) (by omega) (by omega)]
    · simp only [if_neg h]

/-- `Λ_n = conj(oddNF n)`. -/
abbrev LamN (n : ℕ) (x y : ℤ) : GaussianInt := cj17 (oddNF n n x y)
/-- The odd radical `r_n`. -/
abbrev RN (n : ℕ) : ℕ := roddF n n

theorem oddNF_unfold {n : ℕ} (hn : 2 ≤ n) (x y : ℤ) :
    oddNF n n x y = (if lf n = 2 then 1 else chiO (lf n) x y) * oddNF (n / lf n) (n / lf n) x y := by
  obtain ⟨f, rfl⟩ : ∃ f, n = f + 1 := ⟨n - 1, by omega⟩
  obtain ⟨_, _, _, hlt, _⟩ := lf_facts hn
  conv_lhs => unfold oddNF
  rw [if_pos hn, oddNF_fi x y f _ _ (by omega) (le_refl _)]

theorem roddF_unfold {n : ℕ} (hn : 2 ≤ n) :
    RN n = (if lf n = 2 ∨ (n / lf n) % lf n = 0 then 1 else lf n) * RN (n / lf n) := by
  obtain ⟨f, rfl⟩ : ∃ f, n = f + 1 := ⟨n - 1, by omega⟩
  obtain ⟨_, _, _, hlt, _⟩ := lf_facts hn
  show roddF (f + 1) (f + 1) = _
  conv_lhs => unfold roddF
  rw [if_pos hn, roddF_fi f _ _ (by omega) (le_refl _)]

theorem oddNF_small {n : ℕ} (hn : n < 2) (x y : ℤ) : oddNF n n x y = 1 := by
  rcases n with _ | n
  · rfl
  · unfold oddNF; rw [if_neg (by omega)]

theorem roddF_small {n : ℕ} (hn : n < 2) : RN n = 1 := by
  rcases n with _ | n
  · rfl
  · show roddF (n + 1) (n + 1) = 1
    unfold roddF; rw [if_neg (by omega)]

/-! ## Least factors -/

theorem lf_eq_of {m l : ℕ} (hm : 2 ≤ m) (hl2 : 2 ≤ l) (hd : l ∣ m)
    (hmin : ∀ j, 2 ≤ j → j < l → ¬ j ∣ m) : lf m = l := by
  obtain ⟨h2, hdl, hminl⟩ := lf_spec hm
  rcases Nat.lt_trichotomy (lf m) l with h | h | h
  · exact absurd hdl (hmin _ h2 h)
  · exact h
  · exact absurd hd (hminl _ hl2 h)

theorem nmod_ne {l m : ℕ} (h : ¬ m % l = 0) : ¬ l ∣ m := fun ⟨c, hc⟩ => h (by rw [hc, Nat.mul_mod_right])

/-- **Peeling the least odd prime**: `n = ℓ^v n'` with `ℓ ∤ n'`, `1 ≤ v ≤ 3`. -/
theorem peel {n : ℕ} (hn : 2 ≤ n) (hl2 : lf n ≠ 2) (hfree : ∀ m, 2 ≤ m → ¬ m ^ 4 ∣ n) :
    ∃ v n', 1 ≤ v ∧ v ≤ 3 ∧ n = lf n ^ v * n' ∧ ¬ lf n ∣ n' ∧ 1 ≤ n' ∧
      (∀ x y, oddNF n n x y = chiO (lf n) x y ^ v * oddNF n' n' x y) ∧ RN n = lf n * RN n' := by
  obtain ⟨hlp, hl2', he, hlt, hm0⟩ := lf_facts hn
  obtain ⟨_, _, hmin⟩ := lf_spec hn
  generalize hL : lf n = l at hlp hl2' he hlt hm0 hmin hl2 ⊢
  have hl3 : 3 ≤ l := by omega
  have hon := oddNF_unfold hn
  have hrn := roddF_unfold hn
  rw [hL] at hon hrn
  simp only [if_neg hl2] at hon
  generalize hm1 : n / l = m1 at he hlt hm0 hon hrn
  -- minimality passes to divisors of `n`
  have hmin' : ∀ m, m ∣ n → ∀ j, 2 ≤ j → j < l → ¬ j ∣ m := fun m hm j hj hjl hjm =>
    hmin j hj hjl (Nat.dvd_trans hjm hm)
  by_cases h1 : m1 % l = 0
  · obtain ⟨m2, hm2⟩ : l ∣ m1 := Nat.dvd_of_mod_eq_zero h1
    have hm1_2 : 2 ≤ m1 := by
      rcases m2 with _ | m2
      · rw [hm2] at hm0; omega
      · rw [hm2]; have := Nat.mul_le_mul_left l (show 1 ≤ m2 + 1 by omega); omega
    have hlf1 : lf m1 = l := lf_eq_of hm1_2 hl2' ⟨m2, hm2⟩ (hmin' m1 ⟨l, by rw [he, Nat.mul_comm]⟩)
    obtain ⟨_, _, he1, hlt1, hm0'⟩ := lf_facts hm1_2
    have hon1 := oddNF_unfold hm1_2
    have hrn1 := roddF_unfold hm1_2
    rw [hlf1] at hon1 hrn1 he1 hlt1 hm0'
    simp only [if_neg hl2] at hon1
    rw [if_pos (Or.inr h1), Nat.one_mul] at hrn
    have hd2 : m1 / l = m2 := by rw [hm2]; exact Nat.mul_div_cancel_left m2 (by omega)
    rw [hd2] at hon1 hrn1 hlt1 hm0'
    by_cases h2 : m2 % l = 0
    · obtain ⟨m3, hm3⟩ : l ∣ m2 := Nat.dvd_of_mod_eq_zero h2
      have hm2_2 : 2 ≤ m2 := by
        rcases m3 with _ | m3
        · rw [hm3] at hm0'; omega
        · rw [hm3]; have := Nat.mul_le_mul_left l (show 1 ≤ m3 + 1 by omega); omega
      have hlf2 : lf m2 = l := lf_eq_of hm2_2 hl2' ⟨m3, hm3⟩
        (hmin' m2 ⟨l * l, by rw [he, hm2]; ring⟩)
      have hon2 := oddNF_unfold hm2_2
      have hrn2 := roddF_unfold hm2_2
      rw [hlf2] at hon2 hrn2
      simp only [if_neg hl2] at hon2
      rw [if_pos (Or.inr h2), Nat.one_mul] at hrn1
      have hd3 : m2 / l = m3 := by rw [hm3]; exact Nat.mul_div_cancel_left m3 (by omega)
      rw [hd3] at hon2 hrn2
      have h3' : ¬ m3 % l = 0 := fun h3 => by
        obtain ⟨m4, hm4⟩ := Nat.dvd_of_mod_eq_zero h3
        exact hfree l hl2' ⟨m4, by rw [he, hm2, hm3, hm4]; ring⟩
      rw [if_neg (by rintro (h | h); exact hl2 h; exact h3' h)] at hrn2
      have hm3_1 : 1 ≤ m3 := by
        rcases m3 with _ | m3
        · rw [hm3] at hm0'; omega
        · omega
      refine ⟨3, m3, by omega, le_refl _, by rw [he, hm2, hm3]; ring, nmod_ne h3', hm3_1,
        fun x y => by rw [hon, hon1, hon2]; ring, by rw [hrn, hrn1, hrn2]⟩
    · rw [if_neg (by rintro (h | h); exact hl2 h; exact h2 h)] at hrn1
      have hm2_1 : 1 ≤ m2 := by omega
      refine ⟨2, m2, by omega, by omega, by rw [he, hm2]; ring, nmod_ne h2, hm2_1,
        fun x y => by rw [hon, hon1]; ring, by rw [hrn, hrn1]⟩
  · rw [if_neg (by rintro (h | h); exact hl2 h; exact h1 h)] at hrn
    exact ⟨1, m1, le_refl _, by omega, by rw [he]; ring, nmod_ne h1, hm0,
      fun x y => by rw [hon]; ring, hrn⟩

/-! ## The transform at a general modulus and the CRT -/

/-- `F̂(k, l) = Σ_{x,y<M} F(x, y) e(kx/M) e(ly/M)`. -/
def dftM (M : ℕ) (F : ℤ → ℤ → GaussianInt) (k l : ℕ) : Cx :=
  bsum M (fun x y => ofG (F x y) * (eQ (M - 1) (k * x) * eQ (M - 1) (l * y)))

/-- Periodicity mod `M`. -/
def Per (M : ℕ) (F : ℤ → ℤ → GaussianInt) : Prop :=
  ∀ x y x' y' : ℤ, (M : ℤ) ∣ x - x' → (M : ℤ) ∣ y - y' → F x y = F x' y'

/-- Invariance under rational units mod `r`. -/
def RatT (r : ℕ) (F : ℤ → ℤ → GaussianInt) : Prop :=
  ∀ b b' : ℤ, (r : ℤ) ∣ b * b' - 1 → ∀ k l : ℤ, F (b * k) (b * l) = F k l

/-- No odd prime divides `M`. -/
def NoOdd (M : ℕ) : Prop := ∀ l : ℕ, IsPrime l → 3 ≤ l → ¬ (l : ℤ) ∣ (M : ℤ)

theorem dftM_respects {M : ℕ} {F G : ℤ → ℤ → GaussianInt} (h : ∀ x y : ℤ, F x y = G x y) (k l : ℕ) :
    Eqv (dftM M F k l) (dftM M G k l) :=
  bsum_respects fun x _ y _ => by rw [h]; exact eqv_refl _

theorem nat_mod_mul (a b p : ℕ) : (a * b) % p = (a * (b % p)) % p := by
  rw [Nat.mul_mod, Nat.mul_mod a (b % p), Nat.mod_mod]

theorem per_mod {M : ℕ} {F : ℤ → ℤ → GaussianInt} (hF : Per M F) (_hM : 0 < M) (x y : ℕ) :
    F x y = F ((x % M : ℕ) : ℤ) ((y % M : ℕ) : ℤ) := by
  refine hF _ _ _ _ ⟨(x / M : ℕ), ?_⟩ ⟨(y / M : ℕ), ?_⟩
  · have := Nat.div_add_mod x M; push_cast; zify at this; linear_combination -this
  · have := Nat.div_add_mod y M; push_cast; zify at this; linear_combination -this

theorem crt_alg (L F a1 a2 b1 b2 e1 e2 : Cx) (h1 : Eqv e1 (a1 * b1)) (h2 : Eqv e2 (a2 * b2)) :
    Eqv ((L * F) * (e1 * e2)) ((L * (a1 * a2)) * (F * (b1 * b2))) := by
  refine eqv_trans (mul_respects (eqv_refl _) (mul_respects h1 h2)) ?_
  exact CE.eqv [L, F, a1, a2, b1, b2] (e1 := .mul (.mul (.var 0) (.var 1)) (.mul (.mul (.var 2) (.var 4))
      (.mul (.var 3) (.var 5))))
    (e2 := .mul (.mul (.var 0) (.mul (.var 2) (.var 3))) (.mul (.var 1) (.mul (.var 4) (.var 5))))
    (fun v => by cering2) (fun v => by cering2)

/-- **CRT for the transform**, `p` prime, `p ∤ M`. -/
theorem crt_dft {p M : ℕ} (hp : IsPrime p) (hpM : ¬ (p : ℤ) ∣ (M : ℤ)) (hM : 0 < M)
    {lam F : ℤ → ℤ → GaussianInt} (hlam : Per p lam) (hF : Per M F) :
    ∃ a b : ℕ, (p : ℤ) ∣ (M : ℤ) * a - 1 ∧ (M : ℤ) ∣ (p : ℤ) * b - 1 ∧ ∀ k l : ℕ,
      Eqv (dftM (p * M) (fun x y => lam x y * F x y) k l) (dftM p lam (a * k) (a * l) * dftM M F (b * k) (b * l)) := by
  obtain ⟨x, y, hx, hy⟩ := bezK hp hpM hM
  refine ⟨x, y, hx, hy, fun k l => ?_⟩
  have hp0 : 0 < p := by have := hp.1; omega
  obtain ⟨P, rfl⟩ : ∃ P, p = P + 1 := ⟨p - 1, by omega⟩
  obtain ⟨S, rfl⟩ : ∃ S, M = S + 1 := ⟨M - 1, by omega⟩
  have h0 : ((P + 1) * (S + 1) - 1) + 1 = (P + 1) * (S + 1) := by
    have : 1 ≤ (P + 1) * (S + 1) := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    omega
  have hb : (((P + 1) * (S + 1) : ℕ) : ℤ) ∣ (((S + 1) * x + (P + 1) * y : ℕ) : ℤ) - 1 := by
    have h1 : ((P + 1 : ℕ) : ℤ) ∣ (((S + 1) * x + (P + 1) * y : ℕ) : ℤ) - 1 := by
      obtain ⟨c, hc⟩ := hx
      exact ⟨c + (y : ℤ), by push_cast at hc ⊢; linear_combination hc⟩
    have h2 : ((S + 1 : ℕ) : ℤ) ∣ (((S + 1) * x + (P + 1) * y : ℕ) : ℤ) - 1 := by
      obtain ⟨c, hc⟩ := hy
      exact ⟨c + (x : ℤ), by push_cast at hc ⊢; linear_combination hc⟩
    have := dvd_mulN hp hpM h2 h1
    rw [Nat.mul_comm] at this
    exact this
  have hsplit := fun n => eQ_splitN P S ((P + 1) * (S + 1) - 1) x y h0 hb n
  unfold dftM bsum
  refine eqv_trans ?_ (crt_prodK hp hpM
    (fun u u' => ofG (lam u u') * (eQ (P + 1 - 1) (x * k * u) * eQ (P + 1 - 1) (x * l * u')))
    (fun v v' => ofG (F v v') * (eQ (S + 1 - 1) (y * k * v) * eQ (S + 1 - 1) (y * l * v'))))
  refine esum_respects' fun r _ => esum_respects' fun s _ => ?_
  show Eqv (ofG (lam r s * F r s) * (eQ ((P + 1) * (S + 1) - 1) (k * r) * eQ ((P + 1) * (S + 1) - 1) (l * s))) _
  rw [per_mod hlam hp0 r s, per_mod hF hM r s]
  refine eqv_trans (mul_respects (ofG_mul _ _) (eqv_refl _)) (crt_alg _ _ _ _ _ _ _ _ ?_ ?_)
  · refine eqv_trans (hsplit (k * r)) (mul_respects ?_ ?_)
    · show Eqv _ (eQ P (x * k * (r % (P + 1))))
      refine eqv_trans ?_ (eqv_symm (eQ_mod P _))
      rw [show x * (k * r) = x * k * r by ring, nat_mod_mul (x * k) r]; exact eqv_refl _
    · show Eqv _ (eQ S (y * k * (r % (S + 1))))
      refine eqv_trans ?_ (eqv_symm (eQ_mod S _))
      rw [show y * (k * r) = y * k * r by ring, nat_mod_mul (y * k) r]; exact eqv_refl _
  · refine eqv_trans (hsplit (l * s)) (mul_respects ?_ ?_)
    · show Eqv _ (eQ P (x * l * (s % (P + 1))))
      refine eqv_trans ?_ (eqv_symm (eQ_mod P _))
      rw [show x * (l * s) = x * l * s by ring, nat_mod_mul (x * l) s]; exact eqv_refl _
    · show Eqv _ (eQ S (y * l * (s % (S + 1))))
      refine eqv_trans ?_ (eqv_symm (eQ_mod S _))
      rw [show y * (l * s) = y * l * s by ring, nat_mod_mul (y * l) s]; exact eqv_refl _

/-! ## The induction -/

theorem dftM_succ (P : ℕ) (F : ℤ → ℤ → GaussianInt) (k l : ℕ) : dftM (P + 1) F k l = dftG P F k l := rfl

theorem lamO_rat {l v : ℕ} (hl : IsPrime l) (h3 : 3 ≤ l) (hv1 : 1 ≤ v) (hv3 : v ≤ 3) {b : ℤ}
    (hb : ¬ (l : ℤ) ∣ b) (k m : ℤ) : lamO l v (b * k) (b * m) = lamO l v k m := by
  have H := lamO_loc hl h3 hv1 hv3
  have e := H.mul b 0 k m
  rw [show b * k - 0 * m = b * k by ring, show b * m + 0 * k = b * m by ring, H.rat b hb, one_mul] at e
  exact e

theorem unit_of_dvd {M : ℕ} {l : ℕ} (h3 : 3 ≤ l) (hl : (l : ℤ) ∣ (M : ℤ)) {b b' : ℤ}
    (h : (M : ℤ) ∣ b * b' - 1) : ¬ (l : ℤ) ∣ b := fun hb => by
  have h1 : (l : ℤ) ∣ 1 := by
    have := Int.dvd_sub (Dvd.dvd.mul_right hb b') (Int.dvd_trans hl h)
    rwa [show b * b' - (b * b' - 1) = 1 by ring] at this
  have := Int.le_of_dvd (by decide) h1
  omega

theorem ind_alg (D0 Ll Lk L' Lk' : Cx) (l r : ℤ) :
    Eqv ((ofZ l * (Ll * Lk)) * (D0 * (ofZ r * (L' * Lk'))))
      (D0 * (ofZ (l * r) * ((Ll * L') * (Lk * Lk')))) := by
  refine eqv_trans ?_ (mul_respects (eqv_refl _) (mul_respects (eqv_symm (ofZ_mul _ _)) (eqv_refl _)))
  exact CE.eqv [ofZ l, Ll, Lk, D0, ofZ r, L', Lk']
    (e1 := .mul (.mul (.var 0) (.mul (.var 1) (.var 2))) (.mul (.var 3) (.mul (.var 4) (.mul (.var 5) (.var 6)))))
    (e2 := .mul (.var 3) (.mul (.mul (.var 0) (.var 4)) (.mul (.mul (.var 1) (.var 5)) (.mul (.var 2) (.var 6)))))
    (fun v => by cering2) (fun v => by cering2)

/-- **The Gauss sum of the odd part, by induction on the least factor.** -/
theorem gaussInd : ∀ f n : ℕ, n ≤ f → 1 ≤ n → (∀ m, 2 ≤ m → ¬ m ^ 4 ∣ n) →
    1 ≤ RN n ∧ RN n ∣ n ∧ Per (RN n) (LamN n) ∧ RatT (RN n) (LamN n) ∧
    ∀ (M0 : ℕ) (F0 : ℤ → ℤ → GaussianInt), 1 ≤ M0 → NoOdd M0 → Per M0 F0 →
      ∃ c : ℕ, (M0 : ℤ) ∣ (c : ℤ) * (RN n : ℤ) - 1 ∧ ∀ k l : ℕ,
        Eqv (dftM (M0 * RN n) (fun x y => F0 x y * LamN n x y) k l)
          (dftM M0 F0 (c * k) (c * l) * (ofZ (RN n : ℤ) * (ofG (LamN n 0 1) * ofG (LamN n k l))))
  | 0, n, hnf, h1, _ => absurd h1 (by omega)
  | f + 1, n, hnf, h1, hfree => by
    rcases Nat.lt_or_ge n 2 with hn | hn
    · have eL : LamN n = fun _ _ => 1 := funext fun x => funext fun y => by
        simp only [LamN, oddNF_small hn]; rfl
      rw [eL, roddF_small hn]
      refine ⟨le_refl _, Nat.one_dvd _, fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl,
        fun M0 F0 _ _ _ => ⟨1, ⟨0, by ring⟩, fun k l => ?_⟩⟩
      rw [Nat.mul_one, Nat.one_mul, Nat.one_mul]
      refine eqv_trans (dftM_respects (G := F0) (fun x y => mul_one _) k l) ?_
      refine eqv_symm (eqv_trans (mul_respects (eqv_refl _) (eqv_trans (mul_respects ofZ_one
        (eqv_trans (mul_respects ofG_one ofG_one) (one_mul_eqv' _))) (one_mul_eqv' _))) (mul_one_eqv _))
    · by_cases hl2 : lf n = 2
      · obtain ⟨_, _, he, hlt, hm0⟩ := lf_facts hn
        rw [hl2] at he hlt hm0
        have eL : LamN n = LamN (n / 2) := funext fun x => funext fun y => by
          simp only [LamN]; rw [oddNF_unfold hn, if_pos hl2, one_mul, hl2]
        have eR : RN n = RN (n / 2) := by
          rw [roddF_unfold hn, if_pos (Or.inl hl2), Nat.one_mul, hl2]
        have hfree' : ∀ m, 2 ≤ m → ¬ m ^ 4 ∣ n / 2 := fun m hm hd =>
          hfree m hm (Nat.dvd_trans hd ⟨2, by rw [Nat.mul_comm]; exact he⟩)
        obtain ⟨i1, i2, i3, i4, i5⟩ := gaussInd f (n / 2) (by omega) hm0 hfree'
        rw [eL, eR]
        exact ⟨i1, Nat.dvd_trans i2 ⟨2, by rw [Nat.mul_comm]; exact he⟩, i3, i4, i5⟩
      · obtain ⟨v, n', hv1, hv3, he, hln, hn1, hon, hrn⟩ := peel hn hl2 hfree
        have hlp := lf_prime hn
        have hl3 : 3 ≤ lf n := by have := hlp.1; omega
        generalize hL : lf n = l at hlp hl3 he hln hon hrn
        have hl0 : 0 < l := by omega
        have hlt : n' < n := by
          rw [he]
          have h1' : 3 ≤ l ^ v := Nat.le_trans hl3 (by
            calc l = l ^ 1 := (Nat.pow_one l).symm
              _ ≤ l ^ v := Nat.pow_le_pow_right hl0 hv1)
          have := Nat.mul_le_mul_right n' h1'
          omega
        have hfree' : ∀ m, 2 ≤ m → ¬ m ^ 4 ∣ n' := fun m hm hd =>
          hfree m hm (Nat.dvd_trans hd ⟨l ^ v, by rw [he, Nat.mul_comm]⟩)
        obtain ⟨i1, i2, i3, i4, i5⟩ := gaussInd f n' (by omega) hn1 hfree'
        have eL : LamN n = fun x y => lamO l v x y * LamN n' x y := funext fun x => funext fun y => by
          simp only [LamN, lamO]; rw [hon, cj17_mul]
        have hlR : ¬ (l : ℤ) ∣ (RN n' : ℤ) := fun h => hln (by
          have := Int.dvd_trans h (Int.ofNat_dvd.mpr i2)
          exact Int.ofNat_dvd.mp this)
        have Hl := lamO_loc hlp hl3 hv1 hv3
        rw [eL, hrn]
        refine ⟨by have := Nat.mul_le_mul (show 1 ≤ l by omega) i1; omega, ?_, ?_, ?_, ?_⟩
        · rw [he]
          exact Nat.mul_dvd_mul (Dvd.intro_left (l ^ (v - 1)) (by
            rw [← Nat.pow_succ]; congr 1; omega)) i2
        · intro x y x' y' hx hy
          have d1 : (l : ℤ) ∣ (l * RN n' : ℕ) := Int.ofNat_dvd.mpr (Nat.dvd_mul_right _ _)
          have d2 : (RN n' : ℤ) ∣ (l * RN n' : ℕ) := Int.ofNat_dvd.mpr (Nat.dvd_mul_left _ _)
          show lamO l v x y * LamN n' x y = lamO l v x' y' * LamN n' x' y'
          rw [Hl.cong x y x' y' (Int.dvd_trans d1 hx) (Int.dvd_trans d1 hy),
            i3 x y x' y' (Int.dvd_trans d2 hx) (Int.dvd_trans d2 hy)]
        · intro b b' hb k m
          have d1 : (l : ℤ) ∣ ((l * RN n' : ℕ) : ℤ) := Int.ofNat_dvd.mpr (Nat.dvd_mul_right _ _)
          have d2 : (RN n' : ℤ) ∣ ((l * RN n' : ℕ) : ℤ) := Int.ofNat_dvd.mpr (Nat.dvd_mul_left _ _)
          show lamO l v (b * k) (b * m) * LamN n' (b * k) (b * m) = lamO l v k m * LamN n' k m
          rw [lamO_rat hlp hl3 hv1 hv3 (unit_of_dvd hl3 d1 hb), i4 b b' (Int.dvd_trans d2 hb)]
        · intro M0 F0 hM0 hno hF0
          obtain ⟨c', hc', hform⟩ := i5 M0 F0 hM0 hno hF0
          have hM : 0 < M0 * RN n' := Nat.mul_pos (by omega) (by omega)
          have hlM : ¬ (l : ℤ) ∣ ((M0 * RN n' : ℕ) : ℤ) := fun h => by
            push_cast at h
            rcases zdvd_mul hlp _ _ h with h' | h'
            · exact hno l hlp hl3 h'
            · exact hlR h'
          have hFper : Per (M0 * RN n') (fun x y => F0 x y * LamN n' x y) := by
            intro x y x' y' hx hy
            have d1 : (M0 : ℤ) ∣ ((M0 * RN n' : ℕ) : ℤ) := Int.ofNat_dvd.mpr (Nat.dvd_mul_right _ _)
            have d2 : (RN n' : ℤ) ∣ ((M0 * RN n' : ℕ) : ℤ) := Int.ofNat_dvd.mpr (Nat.dvd_mul_left _ _)
            show F0 x y * LamN n' x y = F0 x' y' * LamN n' x' y'
            rw [hF0 x y x' y' (Int.dvd_trans d1 hx) (Int.dvd_trans d1 hy),
              i3 x y x' y' (Int.dvd_trans d2 hx) (Int.dvd_trans d2 hy)]
          obtain ⟨a, b, ha, hb, hcrt⟩ := crt_dft hlp hlM hM (lam := lamO l v) Hl.cong hFper
          refine ⟨c' * b, ?_, fun k m => ?_⟩
          · have d1 : (M0 : ℤ) ∣ ((M0 * RN n' : ℕ) : ℤ) := Int.ofNat_dvd.mpr (Nat.dvd_mul_right _ _)
            obtain ⟨u, hu⟩ := hc'
            obtain ⟨w, hw⟩ := Int.dvd_trans d1 hb
            refine ⟨(c' : ℤ) * RN n' * w + u, ?_⟩
            push_cast
            linear_combination ((c' : ℤ) * RN n') * hw + hu
          · have hmod : M0 * (l * RN n') = l * (M0 * RN n') := by ring
            rw [hmod]
            refine eqv_trans (dftM_respects (G := fun x y => lamO l v x y * (F0 x y * LamN n' x y))
              (fun x y => by ring) k m) (eqv_trans (hcrt k m) ?_)
            obtain ⟨P, hP⟩ : ∃ P, l = P + 1 := ⟨l - 1, by omega⟩
            have hg := lamO_gauss (P := P) (v := v) (hP ▸ hlp) (by omega) hv1 hv3 (a * k) (a * m)
            rw [← dftM_succ, ← hP] at hg
            have hau : ¬ (l : ℤ) ∣ (a : ℤ) := fun h => by
              have h1 : (l : ℤ) ∣ 1 := by
                have := Int.dvd_sub (Dvd.dvd.mul_left h ((M0 * RN n' : ℕ) : ℤ)) ha
                rwa [show ((M0 * RN n' : ℕ) : ℤ) * a - (((M0 * RN n' : ℕ) : ℤ) * a - 1) = 1 by ring] at this
              have := Int.le_of_dvd (by decide) h1
              omega
            have e1 : lamO l v ((a * k : ℕ) : ℤ) ((a * m : ℕ) : ℤ) = lamO l v (k : ℤ) (m : ℤ) := by
              push_cast; exact lamO_rat hlp hl3 hv1 hv3 hau _ _
            have d2 : (RN n' : ℤ) ∣ ((M0 * RN n' : ℕ) : ℤ) := Int.ofNat_dvd.mpr (Nat.dvd_mul_left _ _)
            have e2 : LamN n' ((b * k : ℕ) : ℤ) ((b * m : ℕ) : ℤ) = LamN n' (k : ℤ) (m : ℤ) := by
              push_cast
              exact i4 b l (by obtain ⟨w, hw⟩ := Int.dvd_trans d2 hb; exact ⟨w, by linear_combination hw⟩) _ _
            rw [e1] at hg
            refine eqv_trans (mul_respects hg (hform (b * k) (b * m))) ?_
            rw [e2, show c' * (b * k) = c' * b * k by ring, show c' * (b * m) = c' * b * m by ring]
            refine eqv_trans (ind_alg _ _ _ _ _ _ _) ?_
            refine mul_respects (eqv_refl _) (mul_respects (by push_cast; exact eqv_refl _) ?_)
            exact eqv_symm (mul_respects (ofG_mul _ _) (ofG_mul _ _))

end TDLean.Millennium.BSD.QG

/-- info: 'TDLean.Millennium.BSD.QG.chiNF_dec' depends on axioms: [propext] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.QG.chiNF_dec

/-- info: 'TDLean.Millennium.BSD.QG.peel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.QG.peel

/-- info: 'TDLean.Millennium.BSD.QG.crt_dft' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.QG.crt_dft

/-- info: 'TDLean.Millennium.BSD.QG.gaussInd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.QG.gaussInd
