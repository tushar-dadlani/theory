/-
  TDLean.Constructive.CxEuler -- the Euler product `Π_p (1 − p^{−s}) · ζ(s) → 1` on `Re s > 1`,
  with a rate, in sieve form.

  * Primes and small divisors by bounded search (`isPrimeB`, `sdf P n`: no divisor in
    `[2, P]`), decidable without choice; **Euclid for small divisors** via `gcd`
    (`dvd_of_dvd_prime_mul`). No unique factorisation is needed.
  * **Sieved zeta sums** `Z_P(s) = Σ_{n : sdf P n} n^{−s}` (`Cx.Zs`). For `p = P+1` prime the
    sieved set is closed under `n ↦ p n`, so multiplying by `1 − p^{−s}` removes exactly the
    multiples of `p` (`Cx.Zs_sieve`); the finite identity is a reindexing in blocks of `p`
    (`Cx.esum_reindex`), with `p^{−s} n^{−s} = (pn)^{−s}` (`Cx.npow_mul`). For `P+1` composite
    the sieved set does not change.
  * **The Euler product with a rate** (`Cx.euler_product`):
    `‖Π_{p ≤ Q+1} (1 − p^{−s}) · ζ(s) − 1‖ ≤ 2(j+1) (Q+1)^{−1/(j+1)}` on `Re s ≥ 1 + 1/(j+1)`,
    since `Z_{Q+1}(s) = 1 + Σ_{n > Q+1}` (sieved terms).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxZetaPole
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

/-! ## Primes and small divisors -/

/-- `n` has no divisor `d` with `2 ≤ d ≤ P`. -/
def sdf (P n : Nat) : Bool := decide (∀ d, d < P + 1 → 2 ≤ d → ¬ d ∣ n)

/-- `p` is prime: `2 ≤ p` and no divisor `2 ≤ d < p`. -/
def isPrimeB (p : Nat) : Bool := decide (2 ≤ p ∧ ∀ d, d < p → 2 ≤ d → ¬ d ∣ p)

theorem sdf_iff (P n : Nat) : sdf P n = true ↔ ∀ d, d < P + 1 → 2 ≤ d → ¬ d ∣ n := by
  unfold sdf; exact decide_eq_true_iff

theorem isPrimeB_iff (p : Nat) :
    isPrimeB p = true ↔ (2 ≤ p ∧ ∀ d, d < p → 2 ≤ d → ¬ d ∣ p) := by
  unfold isPrimeB; exact decide_eq_true_iff

/-- **Euclid, for small divisors**: `p` prime, `2 ≤ d < p`, `d ∣ p n` give `d ∣ n`. -/
theorem dvd_of_dvd_prime_mul {p d n : Nat} (hp : isPrimeB p = true) (hd2 : 2 ≤ d) (hdp : d < p)
    (h : d ∣ p * n) : d ∣ n := by
  have hp' := (isPrimeB_iff p).1 hp
  have hg : Nat.gcd d p = 1 := by
    have g1 := Nat.gcd_dvd_right d p
    have g2 := Nat.gcd_dvd_left d p
    have gpos : 0 < Nat.gcd d p := Nat.gcd_pos_of_pos_left _ (by omega)
    have gle : Nat.gcd d p ≤ d := Nat.le_of_dvd (by omega) g2
    cases Nat.decEq (Nat.gcd d p) 1 with
    | isTrue e => exact e
    | isFalse e => exact absurd g1 (hp'.2 _ (by omega) (by omega))
  exact Nat.Coprime.dvd_of_dvd_mul_left hg h

/-- For `p = P+1` prime, the sieved set is closed under `n ↦ p n` (both ways). -/
theorem sdf_mul_prime {P : Nat} (hp : isPrimeB (P + 1) = true) (n : Nat) :
    sdf P ((P + 1) * n) = sdf P n := by
  cases h1 : sdf P n with
  | true =>
    have h := (sdf_iff P n).1 h1
    exact (sdf_iff P _).2 fun d hd hd2 hdv =>
      h d hd hd2 (dvd_of_dvd_prime_mul hp hd2 (by omega) hdv)
  | false =>
    cases h2 : sdf P ((P + 1) * n) with
    | false => rfl
    | true =>
      have h := (sdf_iff P _).1 h2
      have : sdf P n = true := (sdf_iff P n).2 fun d hd hd2 hdv =>
        h d hd hd2 (Nat.dvd_trans hdv (Nat.dvd_mul_left n (P + 1)))
      rw [h1] at this; exact absurd this (by decide)

/-- **Prime step**: `sdf (P+1) n = sdf P n ∧ ¬ (P+1) ∣ n` for `P+1` prime. -/
theorem sdf_succ_prime {P : Nat} (hp : isPrimeB (P + 1) = true) (n : Nat) :
    sdf (P + 1) n = (sdf P n && !decide ((P + 1) ∣ n)) := by
  have h2 := ((isPrimeB_iff _).1 hp).1
  apply Bool.eq_iff_iff.2
  rw [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, sdf_iff, sdf_iff]
  constructor
  · intro h
    exact ⟨fun d hd hd2 => h d (by omega) hd2, h (P + 1) (by omega) h2⟩
  · intro ⟨h, hn⟩ d hd hd2
    cases Nat.lt_or_ge d (P + 1) with
    | inl hl => exact h d hl hd2
    | inr hg =>
      have : d = P + 1 := by omega
      rw [this]; exact hn

/-- **Composite step**: `sdf (P+1) = sdf P` when `P+1` is not prime. -/
theorem sdf_succ_comp {P : Nat} (hp : isPrimeB (P + 1) = false) (n : Nat) :
    sdf (P + 1) n = sdf P n := by
  apply Bool.eq_iff_iff.2
  rw [sdf_iff, sdf_iff]
  constructor
  · intro h d hd hd2; exact h d (by omega) hd2
  · intro h d hd hd2 hdv
    cases Nat.lt_or_ge d (P + 1) with
    | inl hl => exact h d hl hd2 hdv
    | inr hg =>
      have hd' : d = P + 1 := by omega
      subst hd'
      have : isPrimeB (P + 1) = true := (isPrimeB_iff _).2 ⟨hd2, fun e he he2 hev =>
        h e he he2 (Nat.dvd_trans hev hdv)⟩
      rw [hp] at this; exact absurd this (by decide)

theorem sdf_zero (n : Nat) : sdf 0 n = true := (sdf_iff 0 n).2 fun d hd hd2 => by omega

theorem sdf_one (P : Nat) : sdf P 1 = true :=
  (sdf_iff P 1).2 fun d _ hd2 hdv => by have := Nat.le_of_dvd (by omega) hdv; omega

theorem sdf_small {P n : Nat} (h2 : 2 ≤ n) (hn : n ≤ P) : sdf P n = false := by
  cases h : sdf P n with
  | false => rfl
  | true => exact absurd (Nat.dvd_refl n) ((sdf_iff P n).1 h n (by omega) h2)

namespace Cx

/-! ## Identities -/

theorem neg2_alg (s A B : Cx) : Eqv (-(s * A) + -(s * B)) (-(s * (A + B))) :=
  ⟨RE.eqv [s.re, s.im, A.re, A.im, B.re, B.im]
    (e1 := (.add (.neg (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3))))) (.neg
      (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))))))
    (e2 := (.neg (.add (.mul (.var 0) (.add (.var 2) (.var 4))) (.neg (.mul (.var 1) (.add (.var
      3) (.var 5)))))))
    fun v => by qring,
  RE.eqv [s.re, s.im, A.re, A.im, B.re, B.im]
    (e1 := (.add (.neg (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2)))) (.neg (.add (.mul
      (.var 0) (.var 5)) (.mul (.var 1) (.var 4))))))
    (e2 := (.neg (.add (.mul (.var 0) (.add (.var 3) (.var 5))) (.mul (.var 1) (.add (.var 2)
      (.var 4))))))
    fun v => by qring⟩

theorem r4_alg (A B C D : Cx) : Eqv ((A + B) + (C + D)) ((A + C) + (B + D)) :=
  ⟨RE.eqv [A.re, A.im, B.re, B.im, C.re, C.im, D.re, D.im]
    (e1 := (.add (.add (.var 0) (.var 2)) (.add (.var 4) (.var 6))))
    (e2 := (.add (.add (.var 0) (.var 4)) (.add (.var 2) (.var 6))))
    fun v => by qring,
  RE.eqv [A.re, A.im, B.re, B.im, C.re, C.im, D.re, D.im]
    (e1 := (.add (.add (.var 1) (.var 3)) (.add (.var 5) (.var 7))))
    (e2 := (.add (.add (.var 1) (.var 5)) (.add (.var 3) (.var 7))))
    fun v => by qring⟩

theorem assoc_add (E e f : Cx) : Eqv ((E + e) + f) (E + (e + f)) :=
  ⟨RE.eqv [E.re, E.im, e.re, e.im, f.re, f.im]
    (e1 := (.add (.add (.var 0) (.var 2)) (.var 4)))
    (e2 := (.add (.var 0) (.add (.var 2) (.var 4))))
    fun v => by qring,
  RE.eqv [E.re, E.im, e.re, e.im, f.re, f.im]
    (e1 := (.add (.add (.var 1) (.var 3)) (.var 5)))
    (e2 := (.add (.var 1) (.add (.var 3) (.var 5))))
    fun v => by qring⟩

theorem zero_add' (x : Cx) : Eqv (ofR (R.ofQ 0) + x) x :=
  ⟨RE.eqv [x.re, x.im]
    (e1 := (.add (.const 0) (.var 0)))
    (e2 := (.var 0))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; iring,
  RE.eqv [x.re, x.im]
    (e1 := (.add (.const 0) (.var 1)))
    (e2 := (.var 1))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; iring⟩

theorem add_zero' (x : Cx) : Eqv x (x + ofR (R.ofQ 0)) :=
  ⟨RE.eqv [x.re, x.im]
    (e1 := (.var 0))
    (e2 := (.add (.var 0) (.const 0)))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; iring,
  RE.eqv [x.re, x.im]
    (e1 := (.var 1))
    (e2 := (.add (.var 1) (.const 0)))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; iring⟩

theorem dist_alg (c X y : Cx) : Eqv (c * (X + y)) (c * X + c * y) :=
  ⟨RE.eqv [c.re, c.im, X.re, X.im, y.re, y.im]
    (e1 := (.add (.mul (.var 0) (.add (.var 2) (.var 4))) (.neg (.mul (.var 1) (.add (.var 3)
      (.var 5))))))
    (e2 := (.add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.add (.mul (.var
      0) (.var 4)) (.neg (.mul (.var 1) (.var 5))))))
    fun v => by qring,
  RE.eqv [c.re, c.im, X.re, X.im, y.re, y.im]
    (e1 := (.add (.mul (.var 0) (.add (.var 3) (.var 5))) (.mul (.var 1) (.add (.var 2) (.var
      4)))))
    (e2 := (.add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.add (.mul (.var 0)
      (.var 5)) (.mul (.var 1) (.var 4)))))
    fun v => by qring⟩

theorem sieve_alg (Zp Z c SG SF SFN : Cx) :
    Eqv (Zp + -(Z + -(c * Z))) (((-(SG + -Zp) + (SF + -Z)) + -(c * (SFN + -Z))) +
      ((SG + c * SFN) + -SF)) :=
  ⟨RE.eqv [Zp.re, Zp.im, Z.re, Z.im, c.re, c.im, SG.re, SG.im, SF.re, SF.im, SFN.re, SFN.im]
    (e1 := (.add (.var 0) (.neg (.add (.var 2) (.neg (.add (.mul (.var 4) (.var 2)) (.neg (.mul
      (.var 5) (.var 3)))))))))
    (e2 := (.add (.add (.add (.neg (.add (.var 6) (.neg (.var 0)))) (.add (.var 8) (.neg (.var
      2)))) (.neg (.add (.mul (.var 4) (.add (.var 10) (.neg (.var 2)))) (.neg (.mul (.var 5)
      (.add (.var 11) (.neg (.var 3)))))))) (.add (.add (.var 6) (.add (.mul (.var 4) (.var 10))
      (.neg (.mul (.var 5) (.var 11))))) (.neg (.var 8)))))
    fun v => by qring,
  RE.eqv [Zp.re, Zp.im, Z.re, Z.im, c.re, c.im, SG.re, SG.im, SF.re, SF.im, SFN.re, SFN.im]
    (e1 := (.add (.var 1) (.neg (.add (.var 3) (.neg (.add (.mul (.var 4) (.var 3)) (.mul (.var 5)
      (.var 2))))))))
    (e2 := (.add (.add (.add (.neg (.add (.var 7) (.neg (.var 1)))) (.add (.var 9) (.neg (.var
      3)))) (.neg (.add (.mul (.var 4) (.add (.var 11) (.neg (.var 3)))) (.mul (.var 5) (.add
      (.var 10) (.neg (.var 2))))))) (.add (.add (.var 7) (.add (.mul (.var 4) (.var 11)) (.mul
      (.var 5) (.var 10)))) (.neg (.var 9)))))
    fun v => by qring⟩

theorem eul_step_alg (E c Z : Cx) :
    Eqv ((E * (ofR (R.ofQ 1) + -c)) * Z) (E * Z + -(c * (E * Z))) :=
  ⟨RE.eqv [E.re, E.im, c.re, c.im, Z.re, Z.im]
    (e1 := (.add (.mul (.add (.mul (.var 0) (.add (.const 1) (.neg (.var 2)))) (.neg (.mul (.var
      1) (.add (.const 0) (.neg (.var 3)))))) (.var 4)) (.neg (.mul (.add (.mul (.var 0) (.add
      (.const 0) (.neg (.var 3)))) (.mul (.var 1) (.add (.const 1) (.neg (.var 2))))) (.var 5)))))
    (e2 := (.add (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.neg (.add (.mul
      (.var 2) (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5))))) (.neg (.mul (.var
      3) (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4)))))))))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; iring,
  RE.eqv [E.re, E.im, c.re, c.im, Z.re, Z.im]
    (e1 := (.add (.mul (.add (.mul (.var 0) (.add (.const 1) (.neg (.var 2)))) (.neg (.mul (.var
      1) (.add (.const 0) (.neg (.var 3)))))) (.var 5)) (.mul (.add (.mul (.var 0) (.add (.const
      0) (.neg (.var 3)))) (.mul (.var 1) (.add (.const 1) (.neg (.var 2))))) (.var 4))))
    (e2 := (.add (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.neg (.add (.mul (.var
      2) (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4)))) (.mul (.var 3) (.add (.mul
      (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))))))))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; iring⟩

theorem rate_alg (Z SL SQ : Cx) :
    Eqv (Z + -ofR (R.ofQ 1)) ((-(SL + -Z) + (SL + -SQ)) + (SQ + -ofR (R.ofQ 1))) :=
  ⟨RE.eqv [Z.re, Z.im, SL.re, SL.im, SQ.re, SQ.im]
    (e1 := (.add (.var 0) (.neg (.const 1))))
    (e2 := (.add (.add (.neg (.add (.var 2) (.neg (.var 0)))) (.add (.var 2) (.neg (.var 4))))
      (.add (.var 4) (.neg (.const 1)))))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; iring,
  RE.eqv [Z.re, Z.im, SL.re, SL.im, SQ.re, SQ.im]
    (e1 := (.add (.var 1) (.neg (.const 0))))
    (e2 := (.add (.add (.neg (.add (.var 3) (.neg (.var 1)))) (.add (.var 3) (.neg (.var 5))))
      (.add (.var 5) (.neg (.const 0)))))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; iring⟩

/-! ## `p^{−s} n^{−s} = (pn)^{−s}` -/

theorem _root_.TDLean.Constructive.R.lnat_add (a b : Nat) :
    R.Eqv (R.lnat a + R.lnat b) (R.lnat (a + b + a * b)) :=
  R.eqv_of_exp_eqv (R.eqv_trans (R.exp_add _ _) (R.eqv_trans (R.mul_respects (R.exp_lnat a)
    (R.exp_lnat b)) (R.eqv_trans (RE.eqv [] (e1 := .mul (.const (mq (a + 1))) (.const (mq (b + 1))))
      (e2 := .const (mq (a + b + a * b + 1))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, Int.natCast_mul]
        first | iring | (push_cast; iring)) (R.eqv_symm (R.exp_lnat _)))))

/-- **`(a+1)^{−s} (b+1)^{−s} = ((a+1)(b+1))^{−s}`.** -/
theorem npow_mul (s : Cx) (a b : Nat) : Eqv (npow s a * npow s b) (npow s (a + b + a * b)) :=
  eqv_trans (eqv_symm (exp_add _ _)) (exp_respects (eqv_trans (neg2_alg _ _ _) (neg_respects
    (mul_respects (eqv_refl s) (eqv_trans (eqv_symm (ofR_add _ _))
      ⟨R.lnat_add a b, R.eqv_refl _⟩)))))

/-! ## Sieved zeta sums -/

/-- The term `[χ(m+1)] (m+1)^{−s}`. -/
def wz (χ : Nat → Bool) (s : Cx) (m : Nat) : Cx := cond (χ (m + 1)) (npow s m) (ofR (R.ofQ 0))

theorem wz_true {χ : Nat → Bool} {m : Nat} (h : χ (m + 1) = true) (s : Cx) :
    wz χ s m = npow s m := by unfold wz; rw [h]; rfl

theorem wz_false {χ : Nat → Bool} {m : Nat} (h : χ (m + 1) = false) (s : Cx) :
    wz χ s m = ofR (R.ofQ 0) := by unfold wz; rw [h]; rfl

theorem norm_zero_le' : R.Le (norm (ofR (R.ofQ 0))) (R.ofQ 0) :=
  R.le_of_eqv (norm_zero_eqv (eqv_refl _))

theorem wz_le (χ : Nat → Bool) (s : Cx) (m : Nat) : R.Le (norm (wz χ s m)) (norm (npow s m)) := by
  cases h : χ (m + 1) with
  | true => rw [wz_true h]; exact R.le_refl _
  | false => rw [wz_false h]; exact R.le_trans norm_zero_le' (norm_nonneg _)

theorem wz_bound (χ : Nat → Bool) {j : Nat} {s : Cx} (hs : ZHalf j s) : DBound (wz χ s) 2 j :=
  fun m => R.le_trans (wz_le χ s m) (zterm_le hs m)

/-- **`Σ_{χ(n)} n^{−s}`** on `Re s ≥ 1 + 1/(j+1)`. -/
def Zs (χ : Nat → Bool) (j : Nat) (s : Cx) (hs : ZHalf j s) : Cx :=
  (dSeq (wz χ s) 2 j (wz_bound χ hs)).lim

theorem Zs_spec (χ : Nat → Bool) {j : Nat} {s : Cx} (hs : ZHalf j s) (k N : Nat)
    (hN : dμ 2 j k ≤ N) :
    R.Le (norm (dsum (wz χ s) N + -Zs χ j s hs)) (R.ofQ (invSucc k + invSucc k)) :=
  (dSeq (wz χ s) 2 j (wz_bound χ hs)).lim_spec k N hN

theorem Zs_congr {χ χ' : Nat → Bool} (h : ∀ n, χ n = χ' n) {j : Nat} {s : Cx} (hs : ZHalf j s) :
    Eqv (Zs χ j s hs) (Zs χ' j s hs) :=
  CauchySeq.lim_eqv _ _ (dsum_respects fun m => by unfold wz; rw [h]; exact eqv_refl _)

theorem zsum_dsum (s : Cx) : ∀ N, Eqv (zsum s N) (dsum (wz (sdf 0) s) N)
  | 0 => by
    change Eqv (npow s 0) (wz (sdf 0) s 0); rw [wz_true (sdf_zero _)]; exact eqv_refl _
  | N + 1 => add_respects (zsum_dsum s N) (by rw [wz_true (sdf_zero _)]; exact eqv_refl _)

theorem Zs_zero {j : Nat} {s : Cx} (hs : ZHalf j s) : Eqv (zeta j s hs) (Zs (sdf 0) j s hs) :=
  CauchySeq.lim_eqv _ _ (zsum_dsum s)

/-! ## Reindexing in blocks -/

/-- `Σ_{m < n} f m`. -/
def esum (f : Nat → Cx) : Nat → Cx
  | 0 => ofR (R.ofQ 0)
  | n + 1 => esum f n + f n

theorem dsum_esum (f : Nat → Cx) : ∀ N, Eqv (dsum f N) (esum f (N + 1))
  | 0 => eqv_symm (zero_add' _)
  | N + 1 => add_respects (dsum_esum f N) (eqv_refl _)

theorem esum_add (f : Nat → Cx) (a : Nat) : ∀ b,
    Eqv (esum f (a + b)) (esum f a + esum (fun t => f (a + t)) b)
  | 0 => add_zero' _
  | b + 1 => eqv_trans (add_respects (esum_add f a b) (eqv_refl _)) (assoc_add _ _ _)

theorem esum_congr {f g : Nat → Cx} {n : Nat} (h : ∀ t, t < n → Eqv (f t) (g t)) :
    ∀ b, b ≤ n → Eqv (esum f b) (esum g b)
  | 0, _ => eqv_refl _
  | b + 1, hb => add_respects (esum_congr h b (by omega)) (h b (by omega))

theorem esum_smul (c : Cx) (f : Nat → Cx) : ∀ N,
    Eqv (esum (fun n => c * f n) N) (c * esum f N)
  | 0 => eqv_symm (mul_zero_eqv c)
  | N + 1 => eqv_trans (add_respects (esum_smul c f N) (eqv_refl _)) (eqv_symm (dist_alg _ _ _))

theorem not_dvd_block (q K t : Nat) (ht : t < q) : ¬ (q + 1) ∣ (q + 1) * K + t + 1 := by
  intro h
  have h1 := (Nat.dvd_iff_mod_eq_zero ..).1 h
  rw [Nat.add_assoc, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)] at h1
  omega

/-- The sieve's block identity: in a block of `p = q+1` consecutive terms, only the last
  number is a multiple of `p`. -/
theorem block {q : Nat} (χ : Nat → Bool) (hcl : ∀ n, χ ((q + 1) * n) = χ n)
    (s : Cx) (K : Nat) :
    Eqv (esum (fun t => wz χ s ((q + 1) * K + t)) (q + 1))
      (esum (fun t => wz (fun n => χ n && !decide ((q + 1) ∣ n)) s ((q + 1) * K + t)) (q + 1) +
        npow s q * wz χ s K) := by
  have hpre := esum_congr (n := q) (f := fun t => wz χ s ((q + 1) * K + t))
    (g := fun t => wz (fun n => χ n && !decide ((q + 1) ∣ n)) s ((q + 1) * K + t)) (fun t ht => by
      change Eqv (cond (χ ((q + 1) * K + t + 1)) _ _) (cond (χ ((q + 1) * K + t + 1) &&
        !decide ((q + 1) ∣ (q + 1) * K + t + 1)) _ _)
      rw [decide_eq_false (not_dvd_block q K t ht), Bool.not_false, Bool.and_true]
      exact eqv_refl _) q (Nat.le_refl q)
  have hlast : (q + 1) * K + q + 1 = (q + 1) * (K + 1) := by rw [Nat.mul_succ]; omega
  have hdv : (q + 1) ∣ (q + 1) * K + q + 1 := by rw [hlast]; exact Nat.dvd_mul_right _ _
  have hG : wz (fun n => χ n && !decide ((q + 1) ∣ n)) s ((q + 1) * K + q) = ofR (R.ofQ 0) := by
    change cond (χ ((q + 1) * K + q + 1) && !decide ((q + 1) ∣ (q + 1) * K + q + 1)) _ _ = _
    rw [decide_eq_true hdv, Bool.not_true, Bool.and_false]; rfl
  have hF : Eqv (wz χ s ((q + 1) * K + q)) (npow s q * wz χ s K) := by
    unfold wz
    rw [hlast, hcl (K + 1)]
    cases χ (K + 1) with
    | true =>
      have e : (q + 1) * K + q = q + K + q * K := by
        rw [Nat.succ_mul]; omega
      change Eqv (npow s ((q + 1) * K + q)) (npow s q * npow s K)
      rw [e]; exact eqv_symm (npow_mul s q K)
    | false => exact eqv_symm (mul_zero_eqv _)
  change Eqv (esum (fun t => wz χ s ((q + 1) * K + t)) q + wz χ s ((q + 1) * K + q))
    (esum (fun t => wz (fun n => χ n && !decide ((q + 1) ∣ n)) s ((q + 1) * K + t)) q +
      wz (fun n => χ n && !decide ((q + 1) ∣ n)) s ((q + 1) * K + q) + npow s q * wz χ s K)
  rw [hG]
  exact eqv_trans (add_respects hpre hF) (eqv_trans (add_respects (add_zero' _) (eqv_refl _))
    (eqv_refl _))

/-- **The reindexing**: `Σ_{m < pN} F = Σ_{m < pN} G + p^{−s} Σ_{n < N} F` for the sieve
  by `p = q+1`. -/
theorem esum_reindex {q : Nat} (χ : Nat → Bool)
    (hcl : ∀ n, χ ((q + 1) * n) = χ n) (s : Cx) : ∀ N,
    Eqv (esum (wz χ s) ((q + 1) * N))
      (esum (wz (fun n => χ n && !decide ((q + 1) ∣ n)) s) ((q + 1) * N) +
        npow s q * esum (wz χ s) N)
  | 0 => eqv_trans (add_zero' _) (add_respects (eqv_refl _) (eqv_symm (mul_zero_eqv _)))
  | N + 1 => by
    rw [Nat.mul_succ]
    refine eqv_trans (esum_add _ _ _) (eqv_trans (add_respects (esum_reindex χ hcl s N)
      (block χ hcl s N)) (eqv_trans (r4_alg _ _ _ _) (add_respects
        (eqv_symm (esum_add _ _ _)) ?_)))
    exact eqv_symm (dist_alg _ _ _)

/-! ## The sieve on the limits -/

theorem re_nonneg_of_half {j : Nat} {s : Cx} (hs : ZHalf j s) : R.Le (R.ofQ 0) s.re :=
  R.le_trans (R.le_of_eqv_of_le (RE.eqv [] (e1 := .const 0) (e2 := .add (.const 0) (.const 0))
    fun v => by simp only [RE.ev]; unfold Q.Eqv; decide)
    (R.add_le_add (R.ofQ_le (by unfold Q.Le; decide)) (R.ofQ_le (invSucc_nonneg j)))) hs

theorem norm_npow_le_two {j : Nat} {s : Cx} (hs : ZHalf j s) (n : Nat) :
    R.Le (norm (npow s n)) (R.ofQ (mq 2)) :=
  R.le_trans (norm_npow_le s n) (R.le_of_le_of_eqv (R.mul_le_mul_ofQ (ofInt_nonneg _)
    (rpow_le_one _ (re_nonneg_of_half hs) n)) (RE.eqv [] (e1 := .mul (.const (mq 2)) (.const 1))
      (e2 := .const (mq 2)) fun v => by simp only [RE.ev]; exact qmul_one _))

/-- **The sieve by a prime `p = P+1`**: `Z_{χ'} = (1 − p^{−s}) Z_χ` for `χ = sdf P`,
  `χ' = χ ∧ ¬ p ∣ ·`. -/
theorem Zs_sieve {P j : Nat} (hp : isPrimeB (P + 1) = true) {s : Cx} (hs : ZHalf j s) :
    Eqv (Zs (fun n => sdf P n && !decide ((P + 1) ∣ n)) j s hs)
      (Zs (sdf P) j s hs + -(npow s P * Zs (sdf P) j s hs)) := by
  refine eqv_of_norm_sub (R.le_of_le_add_small (c := 8) fun k => ?_)
  have hL : (P + 1) * (dμ 2 j k + 1) = ((P + 1) * dμ 2 j k + P) + 1 := by
    rw [Nat.mul_succ]; omega
  have hre := esum_reindex (sdf P) (sdf_mul_prime hp) s (dμ 2 j k + 1)
  rw [hL] at hre
  have hfin : Eqv (dsum (wz (sdf P) s) ((P + 1) * dμ 2 j k + P))
      (dsum (wz (fun n => sdf P n && !decide ((P + 1) ∣ n)) s) ((P + 1) * dμ 2 j k + P) +
        npow s P * dsum (wz (sdf P) s) (dμ 2 j k)) :=
    eqv_trans (dsum_esum _ _) (eqv_trans hre (add_respects (eqv_symm (dsum_esum _ _))
      (mul_respects (eqv_refl _) (eqv_symm (dsum_esum _ _)))))
  have hNL : dμ 2 j k ≤ (P + 1) * dμ 2 j k + P :=
    Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos P)) (Nat.le_add_right _ _)
  have e1 := Zs_spec (sdf P) hs k _ hNL
  have e2 := Zs_spec (fun n => sdf P n && !decide ((P + 1) ∣ n)) hs k _ hNL
  have e3 := Zs_spec (sdf P) hs k _ (Nat.le_refl _)
  have hc := norm_npow_le_two hs P
  generalize dsum (wz (sdf P) s) ((P + 1) * dμ 2 j k + P) = SF at e1 hfin
  generalize dsum (wz (fun n => sdf P n && !decide ((P + 1) ∣ n)) s) ((P + 1) * dμ 2 j k + P) = SG
    at e2 hfin
  generalize dsum (wz (sdf P) s) (dμ 2 j k) = SFN at e3 hfin
  generalize Zs (sdf P) j s hs = Z at e1 e3 ⊢
  generalize Zs (fun n => sdf P n && !decide ((P + 1) ∣ n)) j s hs = Zp at e2 ⊢
  generalize npow s P = c at hc hfin ⊢
  have h0 : R.Le (norm ((SG + c * SFN) + -SF)) (R.ofQ 0) :=
    R.le_of_eqv (norm_zero_eqv (eqv_trans (add_respects (eqv_symm hfin) (eqv_refl _))
      (sub_self_zero _)))
  refine R.le_of_eqv_of_le (norm_respects (sieve_alg Zp Z c SG SF SFN)) (R.le_trans
    (norm_add_le _ _) (R.le_trans (R.add_le_add (R.le_trans (norm_add_le _ _) (R.add_le_add
      (R.le_trans (norm_add_le _ _) (R.add_le_add (R.le_of_eqv_of_le (norm_neg _) e2) e1))
      (R.le_of_eqv_of_le (norm_neg _) (R.le_trans (norm_mul_le_of hc) (R.mul_le_mul_ofQ
        (ofInt_nonneg _) e3))))) h0) (R.le_of_eqv ?_)))
  exact RE.eqv [] (e1 := .add (.add (.add (.const (invSucc k + invSucc k))
    (.const (invSucc k + invSucc k))) (.mul (.const (mq 2)) (.const (invSucc k + invSucc k))))
    (.const 0)) (e2 := .add (.const 0) (.const (ofInt ((8 : Nat) : Int) * invSucc k))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt,
        invSucc, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; first | iring | (push_cast; iring)

/-! ## The Euler product -/

/-- `Π_{p ≤ P prime} (1 − p^{−s})`. -/
def eulerP (s : Cx) : Nat → Cx
  | 0 => ofR (R.ofQ 1)
  | P + 1 => cond (isPrimeB (P + 1)) (eulerP s P * (ofR (R.ofQ 1) + -npow s P)) (eulerP s P)

/-- **`Π_{p ≤ P} (1 − p^{−s}) · ζ(s) = Σ_{n : no divisor in [2, P]} n^{−s}`.** -/
theorem euler_sieve {j : Nat} {s : Cx} (hs : ZHalf j s) : ∀ P,
    Eqv (eulerP s P * zeta j s hs) (Zs (sdf P) j s hs)
  | 0 => eqv_trans (one_mul_eqv _) (Zs_zero hs)
  | P + 1 => by
    change Eqv (cond (isPrimeB (P + 1)) (eulerP s P * (ofR (R.ofQ 1) + -npow s P)) (eulerP s P) *
      zeta j s hs) _
    cases h : isPrimeB (P + 1) with
    | false =>
      exact eqv_trans (euler_sieve hs P) (Zs_congr (fun n => (sdf_succ_comp h n).symm) hs)
    | true =>
      exact eqv_trans (eul_step_alg _ _ _) (eqv_trans (add_respects (euler_sieve hs P)
        (neg_respects (mul_respects (eqv_refl _) (euler_sieve hs P)))) (eqv_trans
          (eqv_symm (Zs_sieve h hs)) (Zs_congr (fun n => (sdf_succ_prime h n).symm) hs)))

theorem sum_small (s : Cx) (Q : Nat) : ∀ m, m ≤ Q →
    Eqv (dsum (wz (sdf (Q + 1)) s) m) (npow s 0)
  | 0, _ => by
    change Eqv (wz (sdf (Q + 1)) s 0) _; rw [wz_true (sdf_one _)]; exact eqv_refl _
  | m + 1, hm => by
    change Eqv (dsum (wz (sdf (Q + 1)) s) m + wz (sdf (Q + 1)) s (m + 1)) _
    rw [wz_false (sdf_small (by omega) (by omega))]
    exact eqv_trans (add_respects (sum_small s Q m (by omega)) (eqv_refl _))
      (eqv_symm (add_zero' _))

/-- **The Euler product with a rate**: on `Re s ≥ 1 + 1/(j+1)`,
  `‖Π_{p ≤ M+1} (1 − p^{−s}) · ζ(s) − 1‖ ≤ 2(j+1) (M+1)^{−1/(j+1)}`. -/
theorem euler_product {j : Nat} {s : Cx} (hs : ZHalf j s) (M : Nat) :
    R.Le (norm (eulerP s (M + 1) * zeta j s hs + -ofR (R.ofQ 1)))
      (R.ofQ (mq (2 * (j + 1))) * R.rpowNeg (R.ofQ (invSucc j)) M) := by
  refine R.le_of_eqv_of_le (norm_respects (add_respects (euler_sieve hs (M + 1)) (eqv_refl _)))
    (R.le_of_le_add_small (c := 2) fun k => ?_)
  have e := Zs_spec (sdf (M + 1)) hs k (M + dμ 2 j k) (Nat.le_add_left _ _)
  have d := dclose (wz_bound (sdf (M + 1)) hs) (Nat.le_add_right M (dμ 2 j k))
  have hQ : R.Le (norm (dsum (wz (sdf (M + 1)) s) M + -ofR (R.ofQ 1))) (R.ofQ 0) :=
    R.le_of_eqv (norm_zero_eqv (eqv_trans (add_respects (eqv_trans (sum_small s M M
      (Nat.le_refl _)) (npow_zero s)) (eqv_refl _)) (sub_self_zero _)))
  have hY := R.ofQ_mul_nonneg (ofInt_nonneg (2 * (j + 1))) (R.rpow_nonneg (R.ofQ (invSucc j)) M)
  generalize dsum (wz (sdf (M + 1)) s) (M + dμ 2 j k) = SL at e d
  generalize dsum (wz (sdf (M + 1)) s) M = SQ at d hQ
  generalize Zs (sdf (M + 1)) j s hs = Z at e ⊢
  generalize R.ofQ (mq (2 * (j + 1))) * R.rpowNeg (R.ofQ (invSucc j)) M = Y at d hY ⊢
  refine R.le_of_eqv_of_le (norm_respects (rate_alg Z SL SQ)) (R.le_trans (norm_add_le _ _)
    (R.le_trans (R.add_le_add (R.le_trans (norm_add_le _ _) (R.add_le_add (R.le_of_eqv_of_le
      (norm_neg _) e) d)) hQ) (R.le_of_eqv ?_)))
  exact RE.eqv [Y] (e1 := .add (.add (.const (invSucc k + invSucc k)) (.var 0)) (.const 0))
    (e2 := .add (.var 0) (.const (ofInt ((2 : Nat) : Int) * invSucc k))) fun v => by
      simp only [RE.ev]; generalize v 0 = y
      unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, ofInt, invSucc,
        Int.natCast_mul, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]
      first | iring | (push_cast; iring)

end Cx

end TDLean.Constructive
