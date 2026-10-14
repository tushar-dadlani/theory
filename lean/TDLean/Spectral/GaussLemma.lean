/-
  TDLean.Spectral.GaussLemma

  ORACLE: spectral-theory/GaussLemma.v

  WHAT IS PROVED. Gauss's lemma for the Legendre symbol (not Gauss's lemma on primitive
  polynomials): for an odd prime `p` and `p ∤ a`,
  `legendre p a = (−1)^μ` with `μ = #{k ∈ [1, (p−1)/2] : (k a mod p) > (p−1)/2}`
  (`legendre_gauss`), by the Rocq route: the least absolute residues `fres k` of `k a` are a
  permutation of `1, …, (p−1)/2` (`fres_inj`, `fres_perm`), so
  `∏ (k a mod p) ≡ (−1)^μ · ((p−1)/2)! ≡ ((p−1)/2)! · a^((p−1)/2)` (`prod_res_sign`,
  `prod_res_val`), the factorial is prime to `p` (`fact_coprime`), and Euler's criterion
  (`LegendreSymbol.legendre_eq_legendreSym`, `legendreSym.eq_pow`) pins the sign. All 19 Rocq
  results are ported (and the definitions `Zprod`, `res`, `fres`, `sgn`, `mu`).

  TRANSCRIPTION. Rocq `prime (Z.of_nat p)` is `p.Prime` (`EuclidPrimes.zprime_natCast_iff`);
  `seq 1 n` is `List.range' 1 n`; `Zprod l = fold_right Z.mul 1 l` is `l.prod`
  (`Zprod_eq_prod`); the integer exponents `Z.of_nat n` are natural exponents.

  MATHLIB IDENTIFICATIONS. `legendre = legendreSym` (wave 6); `mu p a` is exactly the
  cardinality in mathlib's `ZMod.gauss_lemma`,
  `#{x ∈ Ico 1 (p/2).succ | p/2 < (a · x : ZMod p).val}` (`mu_eq_card`), and
  `legendre_gauss_of_mathlib` re-derives `legendre_gauss` from `ZMod.gauss_lemma`.
  `Zprod_perm` is `List.Perm.prod_eq`, `Zprod_map_mul` is `List.prod_map_mul`,
  `neg1_pow_pm1` is `neg_one_pow_eq_or`.

  FINDINGS. All true as stated, none vacuous. Rocq "Closed under the global context"; Lean
  `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.LegendreSymbol
import Mathlib.NumberTheory.LegendreSymbol.GaussEisensteinLemmas

namespace TDLean.Spectral.GaussLemma

open TDLean.Spectral.LegendreSymbol TDLean.Spectral.ZmodPStar

/-! ## §1 Products of integer lists -/

/-- Rocq `Zprod l = fold_right Z.mul 1 l`. -/
def Zprod (l : List ℤ) : ℤ := l.foldr (· * ·) 1

theorem Zprod_eq_prod (l : List ℤ) : Zprod l = l.prod := by
  rw [Zprod, List.prod_eq_foldr]

/-- ORACLE: spectral-theory/GaussLemma.v : Zprod_cons. -/
theorem Zprod_cons (x : ℤ) (l : List ℤ) : Zprod (x :: l) = x * Zprod l := rfl

/-- ORACLE: spectral-theory/GaussLemma.v : Zprod_perm. -/
theorem Zprod_perm {l l' : List ℤ} (h : l.Perm l') : Zprod l = Zprod l' := by
  rw [Zprod_eq_prod, Zprod_eq_prod, h.prod_eq]

/-- ORACLE: spectral-theory/GaussLemma.v : Zprod_map_mul. -/
theorem Zprod_map_mul {A : Type*} (f g : A → ℤ) (l : List A) :
    Zprod (l.map fun x => f x * g x) = Zprod (l.map f) * Zprod (l.map g) := by
  rw [Zprod_eq_prod, Zprod_eq_prod, Zprod_eq_prod, List.prod_map_mul]

/-- ORACLE: spectral-theory/GaussLemma.v : Zprod_mod_cong. -/
theorem Zprod_mod_cong {A : Type*} (f g : A → ℤ) (l : List A) (P : ℤ)
    (h : ∀ x ∈ l, f x % P = g x % P) : Zprod (l.map f) % P = Zprod (l.map g) % P := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.map_cons, Zprod_cons]
    rw [Int.mul_emod, h x (by simp), ih fun y hy => h y (by simp [hy]), ← Int.mul_emod]

/-- ORACLE: spectral-theory/GaussLemma.v : Zprod_const. -/
theorem Zprod_const {A : Type*} (c : ℤ) (l : List A) :
    Zprod (l.map fun _ => c) = c ^ l.length := by
  rw [Zprod_eq_prod, List.map_const', List.prod_replicate]

/-- ORACLE: spectral-theory/GaussLemma.v : Zprod_signs. -/
theorem Zprod_signs {A : Type*} (b : A → Bool) (l : List A) :
    Zprod (l.map fun x => if b x then -1 else 1) = (-1) ^ (l.filter b).length := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.map_cons, Zprod_cons, ih, List.filter_cons]
    cases b x <;> simp [pow_succ]

/-! ## §2 The Gauss-lemma set-up -/

section GaussSec

variable {p a : ℕ}

/-- ORACLE: spectral-theory/GaussLemma.v : GHp3. -/
theorem GHp3 (hp : p.Prime) (hodd : p % 2 = 1) : 3 ≤ p := by
  have := hp.two_le; omega

/-- ORACLE: spectral-theory/GaussLemma.v : GHH. -/
theorem GHH (hp : p.Prime) (hodd : p % 2 = 1) : 2 * hlf p = p - 1 :=
  two_hlf p hodd hp.two_le

/-- ORACLE: spectral-theory/GaussLemma.v : GHnda. -/
theorem GHnda (hna : ¬ p ∣ a) : ¬ p ∣ a := hna

variable (p a)

/-- Rocq `res k = (k a) mod p`. -/
def res (k : ℕ) : ℕ := (k * a) % p

/-- Rocq `fres k`: the least absolute residue of `k a`, in absolute value. -/
def fres (k : ℕ) : ℕ := if res p a k ≤ hlf p then res p a k else p - res p a k

/-- Rocq `sgn k`: its sign. -/
def sgn (k : ℕ) : ℤ := if res p a k ≤ hlf p then 1 else -1

/-- Rocq `mu = #{k ∈ [1, (p−1)/2] : (k a mod p) > (p−1)/2}`. -/
def mu : ℕ := ((List.range' 1 (hlf p)).filter fun k => !decide (res p a k ≤ hlf p)).length

variable {p a}

/-- ORACLE: spectral-theory/GaussLemma.v : res_bound. -/
theorem res_bound (hp : p.Prime) (hodd : p % 2 = 1) (hna : ¬ p ∣ a) (k : ℕ)
    (hk : 1 ≤ k ∧ k ≤ hlf p) : 1 ≤ res p a k ∧ res p a k ≤ p - 1 := by
  have HH := GHH hp hodd
  have hlt : res p a k < p := Nat.mod_lt _ hp.pos
  have hnz : res p a k ≠ 0 := fun E => by
    rcases (Nat.Prime.dvd_mul hp).1 (Nat.dvd_of_mod_eq_zero E) with h | h
    · exact unit_not_div p k hk.1 (by omega) h
    · exact hna h
  omega

/-- ORACLE: spectral-theory/GaussLemma.v : fres_bound. -/
theorem fres_bound (hp : p.Prime) (hodd : p % 2 = 1) (hna : ¬ p ∣ a) (k : ℕ)
    (hk : 1 ≤ k ∧ k ≤ hlf p) : 1 ≤ fres p a k ∧ fres p a k ≤ hlf p := by
  have HH := GHH hp hodd
  have hb := res_bound hp hodd hna k hk
  unfold fres; split_ifs <;> omega

/-- ORACLE: spectral-theory/GaussLemma.v : res_sgn_cong. `res k ≡ ± fres k (mod p)`. -/
theorem res_sgn_cong (hp : p.Prime) (hodd : p % 2 = 1) (hna : ¬ p ∣ a) (k : ℕ)
    (hk : 1 ≤ k ∧ k ≤ hlf p) :
    (res p a k : ℤ) % p = (sgn p a k * (fres p a k : ℤ)) % p := by
  have hb := res_bound hp hodd hna k hk
  unfold sgn fres; split_ifs
  · rw [one_mul]
  · rw [Nat.cast_sub (by omega), show (-1 : ℤ) * (p - res p a k) = res p a k + (-1) * p by ring,
      Int.add_mul_emod_self_right]

/-- ORACLE: spectral-theory/GaussLemma.v : fres_inj. -/
theorem fres_inj (hp : p.Prime) (hodd : p % 2 = 1) (hna : ¬ p ∣ a) (i j : ℕ)
    (hi : 1 ≤ i ∧ i ≤ hlf p) (hj : 1 ≤ j ∧ j ≤ hlf p) (hij : fres p a i = fres p a j) :
    i = j := by
  have HH := GHH hp hodd
  have hcancel : res p a i = res p a j → i = j := fun E => by
    have hm := cancel_mod p a i j hp hna (by rw [Nat.mul_comm a i, Nat.mul_comm a j]; exact E)
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hm
  have hsum : res p a i + res p a j ≠ p := fun hs => by
    have hd : p ∣ (i + j) * a := by
      apply Nat.dvd_of_mod_eq_zero
      rw [Nat.add_mul, Nat.add_mod]; unfold res at hs; rw [hs, Nat.mod_self]
    rcases (Nat.Prime.dvd_mul hp).1 hd with h | h
    · have := Nat.le_of_dvd (by omega) h; omega
    · exact hna h
  have hri := res_bound hp hodd hna i hi
  have hrj := res_bound hp hodd hna j hj
  unfold fres at hij
  split_ifs at hij <;> exact hcancel (by omega)

/-- ORACLE: spectral-theory/GaussLemma.v : fres_perm.
`k ↦ fres k` permutes `1, …, (p−1)/2`. -/
theorem fres_perm (hp : p.Prime) (hodd : p % 2 = 1) (hna : ¬ p ∣ a) :
    ((List.range' 1 (hlf p)).map (fres p a)).Perm (List.range' 1 (hlf p)) := by
  have hnd : ((List.range' 1 (hlf p)).map (fres p a)).Nodup := by
    refine List.Nodup.map_on (fun i hi j hj h => ?_) List.nodup_range'
    rw [List.mem_range'_1] at hi hj
    exact fres_inj hp hodd hna i j ⟨hi.1, by omega⟩ ⟨hj.1, by omega⟩ h
  have hsub : (List.range' 1 (hlf p)).map (fres p a) ⊆ List.range' 1 (hlf p) := by
    intro y hy
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hy
    rw [List.mem_range'_1] at hk ⊢
    have := fres_bound hp hodd hna k ⟨hk.1, by omega⟩
    omega
  exact (List.subperm_of_subset hnd hsub).perm_of_length_le (by simp)

/-! ## §3 The two product computations and Gauss's lemma -/

/-- ORACLE: spectral-theory/GaussLemma.v : fact_coprime. `((p−1)/2)!` is prime to `p`. -/
theorem fact_coprime (hp : p.Prime) (hodd : p % 2 = 1) :
    ¬ (p : ℤ) ∣ Zprod ((List.range' 1 (hlf p)).map fun k : ℕ => (k : ℤ)) := by
  have HH := GHH hp hodd
  rw [Zprod_eq_prod]
  intro h
  rw [← Nat.cast_list_prod, Int.natCast_dvd_natCast] at h
  obtain ⟨x, hx, hdx⟩ := prime_div_prod p _ hp h
  rw [List.mem_range'_1] at hx
  exact unit_not_div p x hx.1 (by omega) hdx

/-- ORACLE: spectral-theory/GaussLemma.v : prod_res_sign.
`∏ (k a mod p) ≡ (−1)^μ · ((p−1)/2)! (mod p)`. -/
theorem prod_res_sign (hp : p.Prime) (hodd : p % 2 = 1) (hna : ¬ p ∣ a) :
    Zprod ((List.range' 1 (hlf p)).map fun k => (res p a k : ℤ)) % p
      = ((-1) ^ mu p a * Zprod ((List.range' 1 (hlf p)).map fun k : ℕ => (k : ℤ))) % p := by
  rw [Zprod_mod_cong _ (fun k => sgn p a k * (fres p a k : ℤ)) _ _ fun k hk =>
    res_sgn_cong hp hodd hna k (by rw [List.mem_range'_1] at hk; omega), Zprod_map_mul]
  congr 2
  · rw [mu, ← Zprod_signs]
    congr 1
    refine List.map_congr_left fun k _ => ?_
    unfold sgn; by_cases h : res p a k ≤ hlf p <;> simp [h]
  · rw [show ((List.range' 1 (hlf p)).map fun k => (fres p a k : ℤ)) =
        ((List.range' 1 (hlf p)).map (fres p a)).map (Nat.cast : ℕ → ℤ) by simp]
    exact Zprod_perm ((fres_perm hp hodd hna).map _)

/-- ORACLE: spectral-theory/GaussLemma.v : prod_res_val.
`∏ (k a mod p) ≡ ((p−1)/2)! · a^((p−1)/2) (mod p)`. -/
theorem prod_res_val :
    Zprod ((List.range' 1 (hlf p)).map fun k => (res p a k : ℤ)) % p
      = (Zprod ((List.range' 1 (hlf p)).map fun k : ℕ => (k : ℤ)) * (a : ℤ) ^ hlf p) % p := by
  rw [Zprod_mod_cong _ (fun k : ℕ => (k : ℤ) * (a : ℤ)) _ _ fun k _ => by
    rw [res, Int.natCast_mod, Int.emod_emod, Nat.cast_mul], Zprod_map_mul, Zprod_const,
    List.length_range']

/-- ORACLE: spectral-theory/GaussLemma.v : neg1_pow_pm1. -/
theorem neg1_pow_pm1 (n : ℕ) : (-1 : ℤ) ^ n = 1 ∨ (-1 : ℤ) ^ n = -1 := neg_one_pow_eq_or ℤ n

/-- ORACLE: spectral-theory/GaussLemma.v : legendre_gauss.
**Gauss's lemma**: `(a/p) = (−1)^μ`. -/
theorem legendre_gauss (hp : p.Prime) (hodd : p % 2 = 1) (hna : ¬ p ∣ a) :
    legendre p a = (-1) ^ mu p a := by
  haveI := Fact.mk hp
  have hp2 : p ≠ 2 := by omega
  set F := Zprod ((List.range' 1 (hlf p)).map fun k : ℕ => (k : ℤ))
  have hF : (F : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact fact_coprime hp hodd
  have hcong : ((F * (a : ℤ) ^ hlf p : ℤ) : ZMod p) = (((-1) ^ mu p a * F : ℤ) : ZMod p) := by
    rw [ZMod.intCast_eq_intCast_iff', ← prod_res_val, prod_res_sign hp hodd hna]
  push_cast at hcong
  rw [mul_comm ((-1 : ZMod p) ^ _)] at hcong
  have hpow := mul_left_cancel₀ hF hcong
  apply sign_mod_inj p _ _ (GHp3 hp hodd) (legendre_pm1 p a hna) (neg1_pow_pm1 _)
  rw [← ZMod.intCast_eq_intCast_iff', legendre_eq_legendreSym p hp2, legendreSym.eq_pow,
    Int.cast_natCast, ← hlf_eq_div_two p hodd, hpow]
  push_cast; rfl

/-- `mu p a` is the cardinality in mathlib's `ZMod.gauss_lemma`. -/
theorem mu_eq_card (hodd : p % 2 = 1) :
    mu p a = (Finset.filter (fun x : ℕ => p / 2 < ((a : ℤ) * x.cast : ZMod p).val)
      (Finset.Ico 1 (p / 2).succ)).card := by
  rw [mu, ← List.toFinset_card_of_nodup (List.Nodup.filter _ List.nodup_range'),
    List.toFinset_filter]
  congr 1
  ext x
  simp only [Finset.mem_filter, List.mem_toFinset, List.mem_range'_1, Finset.mem_Ico,
    Bool.not_eq_true', decide_eq_false_iff_not, not_le, hlf_eq_div_two p hodd]
  rw [show ((a : ℤ) : ZMod p) * (x : ZMod p) = ((x * a : ℕ) : ZMod p) by push_cast; ring,
    ZMod.val_natCast, res]
  omega

/-- `legendre_gauss` re-derived from mathlib's `ZMod.gauss_lemma`. -/
theorem legendre_gauss_of_mathlib (hp : p.Prime) (hodd : p % 2 = 1) (hna : ¬ p ∣ a) :
    legendre p a = (-1) ^ mu p a := by
  haveI := Fact.mk hp
  have hp2 : p ≠ 2 := by omega
  rw [legendre_eq_legendreSym p hp2, mu_eq_card hodd]
  exact ZMod.gauss_lemma hp2 (by rw [Int.cast_natCast]; exact natCast_ne_zero hna)

end GaussSec

end TDLean.Spectral.GaussLemma
