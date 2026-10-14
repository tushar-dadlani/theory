/-
  TDLean.Spectral.VonMangoldtGlobal

  ORACLE: spectral-theory/VonMangoldtGlobal.v

  WHAT IS ACTUALLY PROVED. A from-scratch von Mangoldt function `Lam : ℕ → ℝ`
  (`Lam n = log (spf n)` if `n` is a power of its smallest prime factor `spf n`, decided by the
  fuelled test `is_pow`; else `0`), and the identity `∑_{d ∣ n} Lam d = log n` for `n ≥ 1`
  (`vonmangoldt_identity`), with the supporting arithmetic: `spf` is the least divisor `≥ 2`
  and is prime; the coprime divisor split `c = gcd(c,a)·gcd(c,b)`; the divisor list of a
  coprime product is a permutation of the pairwise products; `Lam` vanishes on coprime
  products of non-units; divisors of `p^k` are the `p^j`.

  MATHLIB IDENTIFICATIONS (the point of this port; 74 Coq files import this one).
  * `Lam_eq_vonMangoldt : Lam n = ArithmeticFunction.vonMangoldt n` for EVERY `n : ℕ`
    (including `0` and `1`); bundled as `LamAF_eq_vonMangoldt : LamAF = Λ` where
    `LamAF : ArithmeticFunction ℝ`.
  * `Lam_ofReal_eq_LamC : (Lam n : ℂ) = TDLean.Zeta.LamC n`, the complex von Mangoldt
    function used by the repo's `L(Λ, s) = −ζ′/ζ` (`TDLean.Zeta.LS_vonMangoldt_eq`).
  * `nprime_iff_prime : nprime p ↔ Nat.Prime p`; `spf_eq_minFac : 2 ≤ n → spf n = n.minFac`.
  * `divisors_toFinset : (divisors n).toFinset = Nat.divisors n` and
    `dsum_eq_sum_divisors : dsum f n = ∑ d ∈ n.divisors, f d`.
  * `vonmangoldt_identity` is then mathlib's `ArithmeticFunction.vonMangoldt_sum`; in
    Dirichlet-convolution form `LamAF * ζ = log` (`LamAF_mul_zeta`).

  FINDINGS.
  * `dsum_mult` (additivity of `d ↦ ∑_{d∣n} Λ` over COPRIME products) does not need
    coprimality: it holds for all `a, b ≥ 1`, since the sum is `log` (`dsum_mult_general`).
  * Fuel arguments (`least_div`, `is_pow`, `pval_fuel`) are artefacts of Coq's structural
    recursion; the fuel hypotheses are exactly what makes the statements true, nothing more.
  * `spf 0 = 0` and `spf 1 = 1`, whereas `Nat.minFac 0 = 2`, `Nat.minFac 1 = 1`; agreement is
    for `n ≠ 0` (`spf_eq_minFac'`). This does not affect `Lam`, which agrees everywhere.
  * All Coq statements are true as stated.

  FOR LATER PORTS (Coq name → Lean name). New ports should use mathlib's `Λ` directly and
  cite the bridge when transcribing a Coq statement about `Lam`.
    `Lam`                     → `TDLean.Spectral.VonMangoldtGlobal.Lam`
                                 (= `ArithmeticFunction.vonMangoldt`, `Lam_eq_vonMangoldt`;
                                  rewrite with `Lam_eq_vonMangoldt'` : `Lam = fun n => Λ n`)
    `dsum f n`                → `dsum f n` (= `∑ d ∈ n.divisors, f d`, `dsum_eq_sum_divisors`)
    `divisors`                → `divisors` (`.toFinset = Nat.divisors`; same list as
                                 `TDLean.Spectral.Totient.divisors`)
    `spf`                     → `spf` (= `Nat.minFac` on `n ≥ 2`, `spf_eq_minFac`)
    `nprime`                  → `nprime` (↔ `Nat.Prime`, `nprime_iff_prime`)
    `vonmangoldt_identity`    → `vonmangoldt_identity` (= `ArithmeticFunction.vonMangoldt_sum`)
    `Lam_prime_pow`           → `Lam_prime_pow` (cf. `vonMangoldt_apply_pow`)

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.Totient
import TDLean.Zeta.VonMangoldt
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Data.Nat.Prime.Pow
import Mathlib.Data.List.ProdSigma

namespace TDLean.Spectral.VonMangoldtGlobal

open Finset ArithmeticFunction

/-! ## 1. Smallest prime factor -/

/-- ORACLE: spectral-theory/VonMangoldtGlobal.v : least_div. -/
def least_div : ℕ → ℕ → ℕ → ℕ
  | 0, _, n => n
  | f + 1, k, n => if n % k = 0 then k else least_div f (k + 1) n

/-- ORACLE: spectral-theory/VonMangoldtGlobal.v : spf. -/
def spf (n : ℕ) : ℕ := least_div n 2 n

/-- ORACLE: spectral-theory/VonMangoldtGlobal.v : least_div_divides. -/
theorem least_div_divides (fuel k n : ℕ) (hk : 2 ≤ k) (hkn : k ≤ n) (hf : n - k < fuel) :
    least_div fuel k n ∣ n := by
  induction fuel generalizing k with
  | zero => omega
  | succ f ih =>
    simp only [least_div]
    split_ifs with h
    · exact Nat.dvd_of_mod_eq_zero h
    · have hne : k ≠ n := by rintro rfl; simp at h
      exact ih (k + 1) (by omega) (by omega) (by omega)

/-- ORACLE: spectral-theory/VonMangoldtGlobal.v : least_div_least. -/
theorem least_div_least (fuel k n j : ℕ) (hk : 2 ≤ k) (hkn : k ≤ n) (hkj : k ≤ j)
    (hj : j < least_div fuel k n) (hf : n - k < fuel) : ¬ j ∣ n := by
  induction fuel generalizing k with
  | zero => omega
  | succ f ih =>
    simp only [least_div] at hj
    split_ifs at hj with h
    · omega
    · have hne : k ≠ n := by rintro rfl; simp at h
      rcases Nat.eq_or_lt_of_le hkj with rfl | hlt
      · exact fun hd => h (Nat.mod_eq_zero_of_dvd hd)
      · exact ih (k + 1) (by omega) (by omega) (by omega) hj (by omega)

/-- ORACLE: spectral-theory/VonMangoldtGlobal.v : least_div_ge2. -/
theorem least_div_ge2 (fuel k n : ℕ) (hk : 2 ≤ k) (hn : 2 ≤ n) : 2 ≤ least_div fuel k n := by
  induction fuel generalizing k with
  | zero => simpa [least_div] using hn
  | succ f ih =>
    simp only [least_div]; split_ifs
    · exact hk
    · exact ih (k + 1) (by omega)

/-- ORACLE: spectral-theory/VonMangoldtGlobal.v : spf_divides. -/
theorem spf_divides (n : ℕ) (hn : 2 ≤ n) : spf n ∣ n :=
  least_div_divides n 2 n le_rfl hn (by omega)

/-- ORACLE: spectral-theory/VonMangoldtGlobal.v : spf_ge2. -/
theorem spf_ge2 (n : ℕ) (hn : 2 ≤ n) : 2 ≤ spf n := least_div_ge2 n 2 n le_rfl hn

/-- ORACLE: spectral-theory/VonMangoldtGlobal.v : spf_least. -/
theorem spf_least (n e : ℕ) (hn : 2 ≤ n) (he : 2 ≤ e) (hlt : e < spf n) : ¬ e ∣ n :=
  least_div_least n 2 n e le_rfl hn he hlt (by omega)

/-! ## 2. Primality -/

/-- ORACLE: spectral-theory/VonMangoldtGlobal.v : nprime. -/
def nprime (p : ℕ) : Prop := 2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

/-- IDENTIFICATION: `nprime` is `Nat.Prime`. -/
theorem nprime_iff_prime (p : ℕ) : nprime p ↔ Nat.Prime p := Nat.prime_def.symm

/-- ORACLE: spectral-theory/VonMangoldtGlobal.v : spf_nprime. -/
theorem spf_nprime (n : ℕ) (hn : 2 ≤ n) : nprime (spf n) := by
  refine ⟨spf_ge2 n hn, fun d hd => ?_⟩
  have hp2 := spf_ge2 n hn
  have hdle : d ≤ spf n := Nat.le_of_dvd (by omega) hd
  have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hd (by omega)
  by_contra hcon
  push_neg at hcon
  exact spf_least n d hn (by omega) (lt_of_le_of_ne hdle hcon.2)
    (hd.trans (spf_divides n hn))

/-- IDENTIFICATION: `spf = Nat.minFac` on `n ≥ 2`. -/
theorem spf_eq_minFac (n : ℕ) (hn : 2 ≤ n) : spf n = n.minFac := by
  have hp := (nprime_iff_prime _).mp (spf_nprime n hn)
  apply le_antisymm
  · by_contra h
    push_neg at h
    exact spf_least n n.minFac hn (Nat.minFac_prime (by omega)).two_le h (Nat.minFac_dvd n)
  · exact Nat.minFac_le_of_dvd hp.two_le (spf_divides n hn)

theorem spf_one : spf 1 = 1 := rfl
theorem spf_zero : spf 0 = 0 := rfl

/-- `spf = Nat.minFac` away from `0`. -/
theorem spf_eq_minFac' (n : ℕ) (hn : n ≠ 0) : spf n = n.minFac := by
  rcases Nat.lt_or_ge n 2 with h | h
  · interval_cases n; · exact absurd rfl hn
    · rw [spf_one, Nat.minFac_one]
  · exact spf_eq_minFac n h

/-! ## 3. Divisors and the divisor sum -/

/-- ORACLE: spectral-theory/VonMangoldtGlobal.v : divisors. -/
def divisors (n : ℕ) : List ℕ := (List.range' 1 n).filter fun d => n % d == 0

theorem divisors_eq_totient_divisors : divisors = TDLean.Spectral.Totient.divisors := rfl

/-- ORACLE: spectral-theory/VonMangoldtGlobal.v : in_divisors. -/
theorem in_divisors (n d : ℕ) : d ∈ divisors n ↔ (1 ≤ d ∧ d ≤ n) ∧ d ∣ n := by
  simp only [divisors, List.mem_filter, List.mem_range'_1, beq_iff_eq]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨⟨by omega, by omega⟩, Nat.dvd_of_mod_eq_zero h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨by omega, by omega⟩, Nat.mod_eq_zero_of_dvd h2⟩

/-- ORACLE: spectral-theory/VonMangoldtGlobal.v : divisors_nodup. -/
theorem divisors_nodup (n : ℕ) : (divisors n).Nodup := (List.nodup_range' ..).filter _

/-- IDENTIFICATION: the divisor list enumerates `Nat.divisors n`. -/
theorem divisors_toFinset (n : ℕ) : (divisors n).toFinset = Nat.divisors n :=
  TDLean.Spectral.Totient.divisors_toFinset n

/-- ORACLE: spectral-theory/VonMangoldtGlobal.v : dsum. (`fold_right Rplus 0` is
  `List.sum`.) -/
noncomputable def dsum (f : ℕ → ℝ) (n : ℕ) : ℝ := ((divisors n).map f).sum

/-- IDENTIFICATION: `dsum f n = ∑ d ∈ n.divisors, f d`. -/
theorem dsum_eq_sum_divisors (f : ℕ → ℝ) (n : ℕ) : dsum f n = ∑ d ∈ Nat.divisors n, f d :=
  TDLean.Spectral.Totient.dsum_eq_sum_divisors f n

/-- ORACLE: spectral-theory/VonMangoldtGlobal.v : Rsum_perm. -/
theorem Rsum_perm (l l' : List ℝ) (h : l.Perm l') : l.sum = l'.sum := h.sum_eq

/-- ORACLE: spectral-theory/VonMangoldtGlobal.v : dsum_perm. -/
theorem dsum_perm (f : ℕ → ℝ) (l l' : List ℕ) (h : l.Perm l') :
    (l.map f).sum = (l'.map f).sum := (h.map f).sum_eq

/-! ## 4–5. Coprime divisor split and gcd helpers -/

/-- ORACLE: spectral-theory/VonMangoldtGlobal.v : split_divisor. -/
theorem split_divisor (a b c : ℕ) (hab : Nat.gcd a b = 1) (_ha : 1 ≤ a) (_hb : 1 ≤ b)
    (hc : c ∣ a * b) : c = Nat.gcd c a * Nat.gcd c b := by
  rw [← Nat.Coprime.gcd_mul c hab, Nat.gcd_eq_left hc]

/-- ORACLE: spectral-theory/VonMangoldtGlobal.v : gcd_coprime_of_dvd. -/
theorem gcd_coprime_of_dvd (a b e : ℕ) (heb : e ∣ b) (hab : Nat.gcd a b = 1) :
    Nat.gcd e a = 1 :=
  Nat.Coprime.symm (Nat.Coprime.coprime_dvd_right heb hab)

/-- ORACLE: spectral-theory/VonMangoldtGlobal.v : gcd_mul_coprime. -/
theorem gcd_mul_coprime (a d e : ℕ) (hda : d ∣ a) (hea : Nat.gcd e a = 1) :
    Nat.gcd (d * e) a = d := by
  rw [Nat.Coprime.gcd_mul_right_cancel d hea, Nat.gcd_eq_left hda]

/-! ## 6. NoDup plumbing -/

/-- ORACLE: spectral-theory/VonMangoldtGlobal.v : NoDup_map_inj. -/
theorem NoDup_map_inj {A B : Type*} (f : A → B) (l : List A)
    (hinj : ∀ x y, x ∈ l → y ∈ l → f x = f y → x = y) (hnd : l.Nodup) : (l.map f).Nodup :=
  TDLean.Spectral.Totient.NoDup_map_inj f l hinj hnd

/-- ORACLE: spectral-theory/VonMangoldtGlobal.v : NoDup_list_prod. (`list_prod` is
  `List.product`, `×ˢ`, with the same enumeration order.) -/
theorem NoDup_list_prod {A B : Type*} (l1 : List A) (l2 : List B) (h1 : l1.Nodup)
    (h2 : l2.Nodup) : (l1 ×ˢ l2).Nodup := h1.product h2

/-! ## 7. The divisor-list bijection -/

/-- ORACLE: spectral-theory/VonMangoldtGlobal.v : prod_map_inj. -/
theorem prod_map_inj (a b : ℕ) (hab : Nat.gcd a b = 1) (_ha : 1 ≤ a) (_hb : 1 ≤ b)
    (de1 de2 : ℕ × ℕ) (h1 : de1 ∈ divisors a ×ˢ divisors b) (h2 : de2 ∈ divisors a ×ˢ divisors b)
    (heq : de1.1 * de1.2 = de2.1 * de2.2) : de1 = de2 := by
  obtain ⟨d1, e1⟩ := de1
  obtain ⟨d2, e2⟩ := de2
  simp only [List.mem_product, in_divisors] at h1 h2
  simp only at heq
  have hc1 := gcd_mul_coprime a d1 e1 h1.1.2 (gcd_coprime_of_dvd a b e1 h1.2.2 hab)
  have hc2 := gcd_mul_coprime a d2 e2 h2.1.2 (gcd_coprime_of_dvd a b e2 h2.2.2 hab)
  have hdd : d1 = d2 := by rw [← hc1, ← hc2, heq]
  subst hdd
  have : e1 = e2 := Nat.eq_of_mul_eq_mul_left (by omega) heq
  rw [this]

/-- ORACLE: spectral-theory/VonMangoldtGlobal.v : divisors_prod_perm. -/
theorem divisors_prod_perm (a b : ℕ) (hab : Nat.gcd a b = 1) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (divisors (a * b)).Perm ((divisors a ×ˢ divisors b).map fun de => de.1 * de.2) := by
  rw [List.perm_ext_iff_of_nodup (divisors_nodup _)
    (NoDup_map_inj _ _ (fun x y hx hy h => prod_map_inj a b hab ha hb x y hx hy h)
      (NoDup_list_prod _ _ (divisors_nodup a) (divisors_nodup b)))]
  intro c
  simp only [List.mem_map, List.mem_product, in_divisors, Prod.exists]
  constructor
  · rintro ⟨_, hcd⟩
    refine ⟨Nat.gcd c a, Nat.gcd c b, ⟨⟨⟨Nat.gcd_pos_of_pos_right _ ha,
      Nat.le_of_dvd ha (Nat.gcd_dvd_right _ _)⟩, Nat.gcd_dvd_right _ _⟩,
      ⟨⟨Nat.gcd_pos_of_pos_right _ hb, Nat.le_of_dvd hb (Nat.gcd_dvd_right _ _)⟩,
      Nat.gcd_dvd_right _ _⟩⟩, (split_divisor a b c hab ha hb hcd).symm⟩
  · rintro ⟨d, e, ⟨⟨⟨hd1, _⟩, hdd⟩, ⟨⟨he1, _⟩, hed⟩⟩, rfl⟩
    have hdvd := Nat.mul_dvd_mul hdd hed
    exact ⟨⟨Nat.mul_pos hd1 he1, Nat.le_of_dvd (Nat.mul_pos ha hb) hdvd⟩, hdvd⟩

/-- ORACLE: spectral-theory/VonMangoldtGlobal.v : dsum_prod. -/
theorem dsum_prod (f : ℕ → ℝ) (a b : ℕ) (hab : Nat.gcd a b = 1) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    dsum f (a * b) = ((divisors a ×ˢ divisors b).map fun de => f (de.1 * de.2)).sum := by
  rw [dsum, dsum_perm f _ _ (divisors_prod_perm a b hab ha hb), List.map_map]
  rfl

/-! ## 8. The global von Mangoldt function -/

/-- ORACLE: spectral-theory/VonMangoldtGlobal.v : nprime_euclid. -/
theorem nprime_euclid (p a b : ℕ) (hp : nprime p) (h : p ∣ a * b) : p ∣ a ∨ p ∣ b :=
  ((nprime_iff_prime p).mp hp).dvd_mul.mp h

/-- ORACLE: spectral-theory/VonMangoldtGlobal.v : prime_dvd_prime_pow. -/
theorem prime_dvd_prime_pow (p q k : ℕ) (hp : nprime p) (hq : nprime q) (h : p ∣ q ^ k) :
    p = q := by
  rw [nprime_iff_prime] at hp hq
  exact (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow h)

/-- ORACLE: spectral-theory/VonMangoldtGlobal.v : is_pow. -/
def is_pow : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, p, n => if n = 1 then true else if n % p = 0 then is_pow f p (n / p) else false

/-- ORACLE: spectral-theory/VonMangoldtGlobal.v : is_pow_true_pow. -/
theorem is_pow_true_pow (fuel p n : ℕ) (_hp : 2 ≤ p) (h : is_pow fuel p n = true) :
    ∃ k, n = p ^ k := by
  induction fuel generalizing n with
  | zero => simp [is_pow] at h
  | succ f ih =>
    simp only [is_pow] at h
    split_ifs at h with h1 h2
    · exact ⟨0, by simp [h1]⟩
    · obtain ⟨k, hk⟩ := ih (n / p) h
      refine ⟨k + 1, ?_⟩
      rw [pow_succ, ← hk, Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h2)]

/-- ORACLE: spectral-theory/VonMangoldtGlobal.v : Lam. -/
noncomputable def Lam (n : ℕ) : ℝ := if is_pow n (spf n) n then Real.log (spf n) else 0

/-- ORACLE: spectral-theory/VonMangoldtGlobal.v : Lam_1. -/
theorem Lam_1 : Lam 1 = 0 := by simp [Lam, spf_one]

/-! ## 10 (moved up). Prime powers -/

/-- ORACLE: spectral-theory/VonMangoldtGlobal.v : dvd_prime_pow. -/
theorem dvd_prime_pow (p k d : ℕ) (hp : nprime p) (h : d ∣ p ^ k) : ∃ j, j ≤ k ∧ d = p ^ j :=
  (Nat.dvd_prime_pow ((nprime_iff_prime p).mp hp)).mp h

/-- ORACLE: spectral-theory/VonMangoldtGlobal.v : spf_prime_pow. -/
theorem spf_prime_pow (p j : ℕ) (hp : nprime p) (hj : 1 ≤ j) : spf (p ^ j) = p := by
  have hp' := (nprime_iff_prime p).mp hp
  rw [spf_eq_minFac _ ?_, Nat.pow_minFac (by omega), hp'.minFac_eq]
  calc 2 ≤ p := hp'.two_le
    _ = p ^ 1 := (pow_one p).symm
    _ ≤ p ^ j := Nat.pow_le_pow_right hp'.pos hj

/-- ORACLE: spectral-theory/VonMangoldtGlobal.v : is_pow_pow_true. -/
theorem is_pow_pow_true (fuel p j : ℕ) (hp : 2 ≤ p) (hj : j < fuel) :
    is_pow fuel p (p ^ j) = true := by
  induction fuel generalizing j with
  | zero => omega
  | succ f ih =>
    simp only [is_pow]
    split_ifs with h1 h2
    · rfl
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by
        rcases Nat.eq_zero_or_pos j with rfl | h; · simp at h1
        omega⟩
      rw [pow_succ, Nat.mul_div_cancel _ (by omega)]
      exact ih i (by omega)
    · exfalso; apply h2
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by
        rcases Nat.eq_zero_or_pos j with rfl | h; · simp at h1
        omega⟩
      simp [pow_succ]

/-- ORACLE: spectral-theory/VonMangoldtGlobal.v : Lam_prime_pow. -/
theorem Lam_prime_pow (p j : ℕ) (hp : nprime p) (hj : 1 ≤ j) : Lam (p ^ j) = Real.log p := by
  have hp2 := hp.1
  have hlt : j < p ^ j := Nat.lt_pow_self (by omega)
  simp [Lam, spf_prime_pow p j hp hj, is_pow_pow_true _ p j hp2 hlt]

/-! ### The identification with `ArithmeticFunction.vonMangoldt` -/

/-- IDENTIFICATION: `Lam` is mathlib's von Mangoldt function, at every `n`. -/
theorem Lam_eq_vonMangoldt (n : ℕ) : Lam n = Λ n := by
  rcases Nat.lt_or_ge n 2 with h | h
  · interval_cases n
    · simp [Lam, is_pow]
    · rw [Lam_1, vonMangoldt_apply_one]
  by_cases hpp : IsPrimePow n
  · obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).mp hpp
    rw [Lam_prime_pow p k ((nprime_iff_prime p).mpr hp) hk, vonMangoldt_apply_pow hk.ne',
      vonMangoldt_apply_prime hp]
  · rw [(vonMangoldt_eq_zero_iff).mpr hpp, Lam, if_neg]
    intro htrue
    obtain ⟨k, hk⟩ := is_pow_true_pow _ _ _ (spf_ge2 n h) htrue
    have hp := (nprime_iff_prime _).mp (spf_nprime n h)
    refine hpp ((isPrimePow_nat_iff n).mpr ⟨spf n, k, hp, ?_, hk.symm⟩)
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp at hk; omega
    · exact hk0

/-- Function-level form of the identification, for rewriting. -/
theorem Lam_eq_vonMangoldt' : Lam = fun n => Λ n := funext Lam_eq_vonMangoldt

/-- `Lam` bundled as an arithmetic function. -/
noncomputable def LamAF : ArithmeticFunction ℝ :=
  ⟨Lam, by rw [Lam_eq_vonMangoldt]; exact ArithmeticFunction.map_zero⟩

/-- IDENTIFICATION (bundled): `LamAF = Λ` as arithmetic functions. -/
theorem LamAF_eq_vonMangoldt : LamAF = Λ := by
  ext n; exact Lam_eq_vonMangoldt n

/-- The divisor-sum identity in Dirichlet-convolution form: `Λ ∗ 1 = log`. -/
theorem LamAF_mul_zeta : LamAF * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) = log := by
  rw [LamAF_eq_vonMangoldt]; exact vonMangoldt_mul_zeta

/-- Bridge to the repo's complex von Mangoldt function `TDLean.Zeta.LamC`. -/
theorem Lam_ofReal_eq_LamC (n : ℕ) : (Lam n : ℂ) = TDLean.Zeta.LamC n := by
  rw [Lam_eq_vonMangoldt]; rfl

/-! ### Back to the Coq order -/

/-- ORACLE: spectral-theory/VonMangoldtGlobal.v : Lam_mul_zero. -/
theorem Lam_mul_zero (d e : ℕ) (hd : 2 ≤ d) (he : 2 ≤ e) (hde : Nat.gcd d e = 1) :
    Lam (d * e) = 0 := by
  rw [Lam_eq_vonMangoldt, vonMangoldt_eq_zero_iff]
  intro hpp
  rcases (Nat.Coprime.isPrimePow_dvd_mul hde hpp).mp dvd_rfl with h | h
  · have := Nat.le_of_dvd (by omega) h; nlinarith
  · have := Nat.le_of_dvd (by omega) h; nlinarith

/-- ORACLE: spectral-theory/VonMangoldtGlobal.v : Lam_collapse. -/
theorem Lam_collapse (d e : ℕ) (hde : Nat.gcd d e = 1) (hd : 1 ≤ d) (he : 1 ≤ e) :
    Lam (d * e) = (if d = 1 then Lam e else 0) + (if e = 1 then Lam d else 0) := by
  by_cases hd1 : d = 1
  · subst hd1
    by_cases he1 : e = 1
    · subst he1; simp [Lam_1]
    · simp [he1]
  · by_cases he1 : e = 1
    · subst he1; simp [hd1]
    · rw [Lam_mul_zero d e (by omega) (by omega) hde]; simp [hd1, he1]

/-! ## 9. Sum manipulation -/

/-- ORACLE: spectral-theory/VonMangoldtGlobal.v : Rsum_app. -/
theorem Rsum_app (l1 l2 : List ℝ) : (l1 ++ l2).sum = l1.sum + l2.sum := List.sum_append

/-- ORACLE: spectral-theory/VonMangoldtGlobal.v : Rsum_plus. -/
theorem Rsum_plus {A : Type*} (f g : A → ℝ) (l : List A) :
    (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := List.sum_map_add

/-- ORACLE: spectral-theory/VonMangoldtGlobal.v : Rsum_pull_if. -/
theorem Rsum_pull_if (bb : Bool) (h : ℕ → ℝ) (l : List ℕ) :
    (l.map fun e => if bb then h e else 0).sum = if bb then (l.map h).sum else 0 := by
  cases bb <;> simp

/-- ORACLE: spectral-theory/VonMangoldtGlobal.v : Rsum_if1_notin. -/
theorem Rsum_if1_notin (L : List ℕ) (B : ℝ) (h : 1 ∉ L) :
    (L.map fun d => if d = 1 then B else 0).sum = 0 := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    simp only [List.mem_cons, not_or] at h
    simp [Ne.symm h.1, ih h.2]

/-- ORACLE: spectral-theory/VonMangoldtGlobal.v : Rsum_if1. -/
theorem Rsum_if1 (L : List ℕ) (B : ℝ) (hnd : L.Nodup) (hin : 1 ∈ L) :
    (L.map fun d => if d = 1 then B else 0).sum = B := by
  induction L with
  | nil => simp at hin
  | cons x L ih =>
    rw [List.nodup_cons] at hnd
    by_cases hx : x = 1
    · subst hx; simp [Rsum_if1_notin L B hnd.1]
    · rcases List.mem_cons.mp hin with h | h
      · exact absurd h.symm hx
      · simp [hx, ih hnd.2 h]

/-- ORACLE: spectral-theory/VonMangoldtGlobal.v : Fubini_list_prod. -/
theorem Fubini_list_prod (g : ℕ → ℕ → ℝ) (l1 l2 : List ℕ) :
    ((l1 ×ˢ l2).map fun de => g de.1 de.2).sum = (l1.map fun d => (l2.map (g d)).sum).sum := by
  induction l1 with
  | nil => rfl
  | cons x l1 ih =>
    rw [List.product_cons, List.map_append, List.sum_append, ih, List.map_map]
    rfl

/-- ORACLE: spectral-theory/VonMangoldtGlobal.v : in_1_divisors. -/
theorem in_1_divisors (n : ℕ) (hn : 1 ≤ n) : 1 ∈ divisors n :=
  (in_divisors n 1).mpr ⟨⟨le_rfl, hn⟩, one_dvd n⟩

/-! ## 10. Prime-power divisors -/

/-- ORACLE: spectral-theory/VonMangoldtGlobal.v : divisors_primepow. (`seq 0 (S k)` is
  `List.range' 0 (k + 1)`.) -/
theorem divisors_primepow (p k : ℕ) (hp : nprime p) :
    (divisors (p ^ k)).Perm ((List.range' 0 (k + 1)).map fun j => p ^ j) := by
  have hp' := (nprime_iff_prime p).mp hp
  rw [List.perm_ext_iff_of_nodup (divisors_nodup _)
    ((List.nodup_range' ..).map (Nat.pow_right_injective hp'.two_le))]
  intro d
  rw [← List.mem_toFinset, divisors_toFinset, Nat.mem_divisors_prime_pow hp']
  simp only [List.mem_map, List.mem_range'_1]
  constructor
  · rintro ⟨j, hj, rfl⟩; exact ⟨j, by omega, rfl⟩
  · rintro ⟨j, hj, rfl⟩; exact ⟨j, by omega, rfl⟩

/-- ORACLE: spectral-theory/VonMangoldtGlobal.v : pow_pos_R. -/
theorem pow_pos_R (p k : ℕ) (hp : 1 ≤ p) : (0 : ℝ) < ((p ^ k : ℕ) : ℝ) := by
  exact_mod_cast Nat.pow_pos (n := k) hp

/-- ORACLE: spectral-theory/VonMangoldtGlobal.v : sum_pow_Lam. -/
theorem sum_pow_Lam (p k : ℕ) (hp : nprime p) :
    ((List.range' 0 (k + 1)).map fun j => Lam (p ^ j)).sum = Real.log ((p ^ k : ℕ) : ℝ) := by
  have hp2 := hp.1
  induction k with
  | zero => simp [Lam_1]
  | succ k ih =>
    rw [List.range'_1_concat, List.map_append, List.sum_append, ih]
    simp only [zero_add, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [Lam_prime_pow p (k + 1) hp (by omega), pow_succ, Nat.cast_mul,
      Real.log_mul (pow_pos_R p k (by omega)).ne' (by positivity)]

/-- ORACLE: spectral-theory/VonMangoldtGlobal.v : dsum_primepow. -/
theorem dsum_primepow (p k : ℕ) (hp : nprime p) :
    dsum Lam (p ^ k) = Real.log ((p ^ k : ℕ) : ℝ) := by
  rw [dsum, dsum_perm Lam _ _ (divisors_primepow p k hp), List.map_map]
  exact sum_pow_Lam p k hp

/-! ## 11. Valuation and assembly -/

/-- ORACLE: spectral-theory/VonMangoldtGlobal.v : coprime_ppow_pfree. -/
theorem coprime_ppow_pfree (p a m : ℕ) (hp : nprime p) (h : ¬ p ∣ m) :
    Nat.gcd (p ^ a) m = 1 :=
  Nat.Coprime.pow_left a (((nprime_iff_prime p).mp hp).coprime_iff_not_dvd.mpr h)

/-- ORACLE: spectral-theory/VonMangoldtGlobal.v : pval_fuel. (The fuel bound is not
  needed.) -/
theorem pval_fuel (fuel p n : ℕ) (hp : 2 ≤ p) (hn : 1 ≤ n) (_hf : n ≤ fuel) :
    ∃ a m, n = p ^ a * m ∧ ¬ p ∣ m ∧ 1 ≤ m := by
  obtain ⟨a, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : n ≠ 0) p (by omega)
  refine ⟨a, m, rfl, hm, ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | h
  · simp at hm
  · exact h

/-- ORACLE: spectral-theory/VonMangoldtGlobal.v : vonmangoldt_identity.
  `∑_{d ∣ n} Λ(d) = log n` (mathlib: `ArithmeticFunction.vonMangoldt_sum`). -/
theorem vonmangoldt_identity (n : ℕ) (_hn : 1 ≤ n) : dsum Lam n = Real.log n := by
  rw [dsum_eq_sum_divisors, Lam_eq_vonMangoldt']
  exact vonMangoldt_sum

/-- ORACLE: spectral-theory/VonMangoldtGlobal.v : dsum_mult. -/
theorem dsum_mult (a b : ℕ) (_hab : Nat.gcd a b = 1) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    dsum Lam (a * b) = dsum Lam a + dsum Lam b := by
  rw [vonmangoldt_identity _ (Nat.mul_pos ha hb), vonmangoldt_identity a ha,
    vonmangoldt_identity b hb, Nat.cast_mul,
    Real.log_mul (by exact_mod_cast (by omega : a ≠ 0)) (by exact_mod_cast (by omega : b ≠ 0))]

/-- FINDING: `dsum_mult` holds without coprimality. -/
theorem dsum_mult_general (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    dsum Lam (a * b) = dsum Lam a + dsum Lam b := by
  rw [vonmangoldt_identity _ (Nat.mul_pos ha hb), vonmangoldt_identity a ha,
    vonmangoldt_identity b hb, Nat.cast_mul,
    Real.log_mul (by exact_mod_cast (by omega : a ≠ 0)) (by exact_mod_cast (by omega : b ≠ 0))]

end TDLean.Spectral.VonMangoldtGlobal
