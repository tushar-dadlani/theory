/-
  TDLean.PureReal.CEulerProd308 -- **H382: Euclid for small divisors, with no axioms at all** (the parts of `TDLean.Constructive.CxEuler` the
  height-308 chain uses).

  Guards: `TDLean/Audit/PureRealWaveW482.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CEuler
import TDLean.Factor.PureUnique

set_option Elab.async false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

set_option linter.unusedSimpArgs false

/-! ## Primes and small divisors -/

open TDLean.Factor.EuclidLoop (decDvd quot_unique le_of_dvd' dvd_trans' IsPrime lf lf_spec lf_prime)
open TDLean.Factor.Pure (euclid_lemma prime_dvd_prime mul_left_cancel')

/-- `k ∣ n` as a Boolean, decided without axioms (`TDLean.Factor.EuclidLoop.decDvd`). -/
def dvdB (k n : Nat) : Bool := @decide (k ∣ n) (decDvd k n)

theorem dvdB_true {k n : Nat} (h : k ∣ n) : dvdB k n = true := @decide_eq_true _ (decDvd k n) h
theorem dvdB_false {k n : Nat} (h : ¬ k ∣ n) : dvdB k n = false := @decide_eq_false _ (decDvd k n) h
theorem of_dvdB_true {k n : Nat} (h : dvdB k n = true) : k ∣ n := @of_decide_eq_true _ (decDvd k n) h
theorem of_dvdB_false {k n : Nat} (h : dvdB k n = false) : ¬ k ∣ n := @of_decide_eq_false _ (decDvd k n) h

/-- `n` has no divisor `d` with `2 ≤ d ≤ P`. -/
def sdf : Nat → Nat → Bool
  | 0, _ => true
  | 1, _ => true
  | P + 2, n => sdf (P + 1) n && !dvdB (P + 2) n

/-- `p` is prime: `2 ≤ p` and no divisor `2 ≤ d < p`. -/
def isPrimeB : Nat → Bool
  | 0 => false
  | 1 => false
  | p + 2 => sdf (p + 1) (p + 2)

theorem band_l {a b : Bool} (h : (a && b) = true) : a = true := by cases a <;> cases b <;> first | rfl | exact absurd h (by decide)
theorem band_r {a b : Bool} (h : (a && b) = true) : b = true := by cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

theorem lt_two_cases {d : Nat} (hd : d < 2) (h2 : 2 ≤ d) : False := Nat.lt_irrefl d (Nat.lt_of_lt_of_le hd h2)

/-- `sdf` true: no small divisor. -/
theorem sdf_spec : ∀ (P n : Nat), sdf P n = true → ∀ d, d < P + 1 → 2 ≤ d → ¬ d ∣ n
  | 0, _, _, d, hd, h2, _ => lt_two_cases (Nat.lt_of_lt_of_le hd (Nat.le_succ 1)) h2 |>.elim
  | 1, _, _, d, hd, h2, _ => lt_two_cases hd h2
  | P + 2, n, h, d, hd, h2, hdv => by
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hd) with
    | inl e =>
      have hb := band_r h
      rw [dvdB_true (e ▸ hdv)] at hb
      exact absurd hb (by decide)
    | inr hl => exact sdf_spec (P + 1) n (band_l h) d hl h2 hdv

/-- `sdf` false: a small divisor. -/
theorem sdf_wit : ∀ (P n : Nat), sdf P n = false → ∃ d, d < P + 1 ∧ 2 ≤ d ∧ d ∣ n
  | 0, _, h => Bool.noConfusion h
  | 1, _, h => Bool.noConfusion h
  | P + 2, n, h => by
    cases h1 : sdf (P + 1) n with
    | false =>
      obtain ⟨d, hd, h2, hdv⟩ := sdf_wit (P + 1) n h1
      exact ⟨d, Nat.lt_succ_of_lt hd, h2, hdv⟩
    | true =>
      cases h2 : dvdB (P + 2) n with
      | true => exact ⟨P + 2, Nat.lt_succ_self _, Nat.le_add_left 2 P, of_dvdB_true h2⟩
      | false =>
        have : sdf (P + 2) n = true := by show (sdf (P + 1) n && !dvdB (P + 2) n) = true; rw [h1, h2]; rfl
        rw [h] at this; exact absurd this (by decide)

theorem sdf_of : ∀ (P n : Nat), (∀ d, d < P + 1 → 2 ≤ d → ¬ d ∣ n) → sdf P n = true := fun P n h =>
  match hh : sdf P n with
  | true => rfl
  | false => by
    obtain ⟨d, hd, h2, hdv⟩ := sdf_wit P n hh
    exact absurd hdv (h d hd h2)

theorem dvd_zero_imp {n : Nat} (h : 0 ∣ n) : n = 0 := by
  obtain ⟨c, hc⟩ := h; rw [hc, Nat.zero_mul]

/-- `isPrimeB` gives a prime in the sense of the factor graphs. -/
theorem isPrime_of : ∀ {p : Nat}, isPrimeB p = true → IsPrime p
  | 0, h => absurd h (by decide)
  | 1, h => absurd h (by decide)
  | p + 2, h => ⟨Nat.le_add_left 2 p, fun d hdv => by
      cases d with
      | zero => exact absurd (dvd_zero_imp hdv) (fun e => Nat.noConfusion e)
      | succ d =>
        cases d with
        | zero => exact .inl rfl
        | succ d =>
          have hle := le_of_dvd' (Nat.zero_lt_succ _) hdv
          cases Nat.eq_or_lt_of_le hle with
          | inl e => exact .inr e
          | inr hl => exact absurd hdv (sdf_spec (p + 1) (p + 2) h (d + 2) hl (Nat.le_add_left 2 d))⟩

theorem two_le_of_prime {p : Nat} (h : isPrimeB p = true) : 2 ≤ p := (isPrime_of h).1

theorem dvd_mul_left'' (a b : Nat) : a ∣ b * a := ⟨b, Nat.mul_comm b a⟩
theorem dvd_mul_right'' (a b : Nat) : a ∣ a * b := ⟨b, rfl⟩

theorem mul_left_comm'' (a b c : Nat) : a * (b * c) = b * (a * c) := by
  rw [← TDLean.Factor.EuclidLoop.mul_assoc', Nat.mul_comm a b, TDLean.Factor.EuclidLoop.mul_assoc']

/-- **Euclid, for small divisors**: `p` prime, `2 ≤ d < p`, `d ∣ p n` give `d ∣ n` (strong induction
  on `d` through its least prime factor). -/
theorem dvd_of_dvd_prime_mul_aux {p : Nat} (hp : isPrimeB p = true) :
    ∀ (B d n : Nat), d < B → 1 ≤ d → d < p → d ∣ p * n → d ∣ n
  | 0, d, _, hB, _, _, _ => absurd hB (Nat.not_lt_zero d)
  | B + 1, d, n, hB, h1, hdp, h => by
    cases Nat.eq_or_lt_of_le h1 with
    | inl e => rw [← e]; exact ⟨n, (Nat.one_mul n).symm⟩
    | inr h2 =>
      have hlf := lf_spec h2
      have hq := lf_prime h2
      have hqd : lf d ∣ d := hlf.2.1
      have hqpn := dvd_trans' hqd h
      have hqd_le : lf d ≤ d := le_of_dvd' (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 0) h1) hqd
      match euclid_lemma hq p n hqpn with
      | .inl hqp =>
        have e := prime_dvd_prime hq (isPrime_of hp) hqp
        exact absurd (Nat.lt_of_le_of_lt hqd_le hdp) (by rw [e]; exact Nat.lt_irrefl p)
      | .inr hqn =>
        obtain ⟨d', hd'⟩ := hqd
        obtain ⟨n', hn'⟩ := hqn
        have hq0 : 0 < lf d := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hq.1
        have hd'pos : 1 ≤ d' := by
          cases d' with
          | zero => rw [Nat.mul_zero] at hd'; rw [hd'] at h1; exact absurd h1 (Nat.not_succ_le_zero 0)
          | succ k => exact Nat.succ_le_succ (Nat.zero_le k)
        have hd'lt : d' < d := by
          have : 1 * d' < lf d * d' :=
            Nat.mul_lt_mul_of_pos_right (Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) hq.1) hd'pos
          rw [Nat.one_mul, ← hd'] at this; exact this
        obtain ⟨c, hc⟩ := h
        have hc' : lf d * (p * n') = lf d * (d' * c) := by
          rw [mul_left_comm'' (lf d) p n', ← hn', ← TDLean.Factor.EuclidLoop.mul_assoc', ← hd']; exact hc
        have hdc := mul_left_cancel' hq0 hc'
        obtain ⟨m, hm⟩ := dvd_of_dvd_prime_mul_aux hp B d' n' (Nat.lt_of_lt_of_le hd'lt (Nat.le_of_lt_succ hB))
          hd'pos (Nat.lt_trans hd'lt hdp) ⟨c, hdc⟩
        exact ⟨m, hn'.trans ((congrArg (fun x => lf d * x) hm).trans ((TDLean.Factor.EuclidLoop.mul_assoc' _ _ _).symm.trans (congrArg (· * m) hd'.symm)))⟩

theorem dvd_of_dvd_prime_mul {p d n : Nat} (hp : isPrimeB p = true) (hd2 : 2 ≤ d) (hdp : d < p)
    (h : d ∣ p * n) : d ∣ n :=
  dvd_of_dvd_prime_mul_aux hp (d + 1) d n (Nat.lt_succ_self d) (Nat.le_trans (Nat.le_succ 1) hd2) hdp h

theorem bool_eq_of {a b : Bool} (h1 : a = true → b = true) (h2 : b = true → a = true) : a = b := by
  cases a <;> cases b
  · rfl
  · exact h2 rfl
  · exact (h1 rfl).symm
  · rfl

/-- For `p = P+1` prime, the sieved set is closed under `n ↦ p n` (both ways). -/
theorem sdf_mul_prime_aux {P : Nat} (hp : isPrimeB (P + 1) = true) (n : Nat) :
    ∀ Q, Q ≤ P → sdf Q ((P + 1) * n) = sdf Q n
  | 0, _ => rfl
  | 1, _ => rfl
  | Q + 2, hQ => by
    show (sdf (Q + 1) ((P + 1) * n) && !dvdB (Q + 2) ((P + 1) * n)) = (sdf (Q + 1) n && !dvdB (Q + 2) n)
    rw [sdf_mul_prime_aux hp n (Q + 1) (Nat.le_of_succ_le hQ)]
    have e : dvdB (Q + 2) ((P + 1) * n) = dvdB (Q + 2) n := bool_eq_of
      (fun h => dvdB_true (dvd_of_dvd_prime_mul hp (Nat.le_add_left 2 Q) (Nat.lt_succ_of_le hQ) (of_dvdB_true h)))
      (fun h => dvdB_true (dvd_trans' (of_dvdB_true h) (dvd_mul_left'' n (P + 1))))
    rw [e]

theorem sdf_mul_prime {P : Nat} (hp : isPrimeB (P + 1) = true) (n : Nat) :
    sdf P ((P + 1) * n) = sdf P n := sdf_mul_prime_aux hp n P (Nat.le_refl P)

/-- **Prime step**: `sdf (P+1) n = sdf P n ∧ ¬ (P+1) ∣ n` for `P+1` prime. -/
theorem sdf_succ_prime {P : Nat} (hp : isPrimeB (P + 1) = true) (n : Nat) :
    sdf (P + 1) n = (sdf P n && !dvdB (P + 1) n) := by
  cases P with
  | zero => exact absurd hp (by decide)
  | succ P => rfl

/-- **Composite step**: `sdf (P+1) = sdf P` when `P+1` is not prime. -/
theorem sdf_succ_comp {P : Nat} (hp : isPrimeB (P + 1) = false) (n : Nat) :
    sdf (P + 1) n = sdf P n := by
  cases P with
  | zero => rfl
  | succ P =>
    show (sdf (P + 1) n && !dvdB (P + 2) n) = sdf (P + 1) n
    cases h : dvdB (P + 2) n with
    | false => cases sdf (P + 1) n <;> rfl
    | true =>
      obtain ⟨d, hd, h2, hdv⟩ := sdf_wit (P + 1) (P + 2) hp
      have hn : sdf (P + 1) n = false := match hh : sdf (P + 1) n with
        | false => rfl
        | true => absurd (dvd_trans' hdv (of_dvdB_true h)) (sdf_spec (P + 1) n hh d hd h2)
      rw [hn]; rfl

theorem sdf_zero (n : Nat) : sdf 0 n = true := rfl

theorem sdf_one (P : Nat) : sdf P 1 = true :=
  sdf_of P 1 fun d _ hd2 hdv => Nat.lt_irrefl 1 (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) hd2)
    (le_of_dvd' (Nat.zero_lt_succ 0) hdv))

theorem sdf_small {P n : Nat} (h2 : 2 ≤ n) (hn : n ≤ P) : sdf P n = false :=
  match hh : sdf P n with
  | false => rfl
  | true => absurd ⟨1, (Nat.mul_one n).symm⟩ (sdf_spec P n hh n (Nat.lt_succ_of_le hn) h2)

namespace C

/-! ## Identities -/

theorem sieve_alg (Zp Z c SG SF SFN : C) :
    Eqv (Zp + -(Z + -(c * Z))) (((-(SG + -Zp) + (SF + -Z)) + -(c * (SFN + -Z))) +
      ((SG + c * SFN) + -SF)) :=
  ⟨RE.eqvQ [Zp.re, Zp.im, Z.re, Z.im, c.re, c.im, SG.re, SG.im, SF.re, SF.im, SFN.re, SFN.im]
    (e1 := (.add (.var 0) (.neg (.add (.var 2) (.neg (.add (.mul (.var 4) (.var 2)) (.neg (.mul
      (.var 5) (.var 3)))))))))
    (e2 := (.add (.add (.add (.neg (.add (.var 6) (.neg (.var 0)))) (.add (.var 8) (.neg (.var
      2)))) (.neg (.add (.mul (.var 4) (.add (.var 10) (.neg (.var 2)))) (.neg (.mul (.var 5)
      (.add (.var 11) (.neg (.var 3)))))))) (.add (.add (.var 6) (.add (.mul (.var 4) (.var 10))
      (.neg (.mul (.var 5) (.var 11))))) (.neg (.var 8)))))
    (by decide +kernel),
  RE.eqvQ [Zp.re, Zp.im, Z.re, Z.im, c.re, c.im, SG.re, SG.im, SF.re, SF.im, SFN.re, SFN.im]
    (e1 := (.add (.var 1) (.neg (.add (.var 3) (.neg (.add (.mul (.var 4) (.var 3)) (.mul (.var 5)
      (.var 2))))))))
    (e2 := (.add (.add (.add (.neg (.add (.var 7) (.neg (.var 1)))) (.add (.var 9) (.neg (.var
      3)))) (.neg (.add (.mul (.var 4) (.add (.var 11) (.neg (.var 3)))) (.mul (.var 5) (.add
      (.var 10) (.neg (.var 2))))))) (.add (.add (.var 7) (.add (.mul (.var 4) (.var 11)) (.mul
      (.var 5) (.var 10)))) (.neg (.var 9)))))
    (by decide +kernel)⟩

theorem eul_step_alg (E c Z : C) :
    Eqv ((E * (ofR (R.ofQ 1) + -c)) * Z) (E * Z + -(c * (E * Z))) :=
  ⟨RE.eqvQ [E.re, E.im, c.re, c.im, Z.re, Z.im]
    (e1 := (.add (.mul (.add (.mul (.var 0) (.add (.const 1) (.neg (.var 2)))) (.neg (.mul (.var
      1) (.add (.const 0) (.neg (.var 3)))))) (.var 4)) (.neg (.mul (.add (.mul (.var 0) (.add
      (.const 0) (.neg (.var 3)))) (.mul (.var 1) (.add (.const 1) (.neg (.var 2))))) (.var 5)))))
    (e2 := (.add (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.neg (.add (.mul
      (.var 2) (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5))))) (.neg (.mul (.var
      3) (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4)))))))))
    (by decide +kernel),
  RE.eqvQ [E.re, E.im, c.re, c.im, Z.re, Z.im]
    (e1 := (.add (.mul (.add (.mul (.var 0) (.add (.const 1) (.neg (.var 2)))) (.neg (.mul (.var
      1) (.add (.const 0) (.neg (.var 3)))))) (.var 5)) (.mul (.add (.mul (.var 0) (.add (.const
      0) (.neg (.var 3)))) (.mul (.var 1) (.add (.const 1) (.neg (.var 2))))) (.var 4))))
    (e2 := (.add (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.neg (.add (.mul (.var
      2) (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4)))) (.mul (.var 3) (.add (.mul
      (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))))))))
    (by decide +kernel)⟩

theorem rate_alg (Z SL SQ : C) :
    Eqv (Z + -ofR (R.ofQ 1)) ((-(SL + -Z) + (SL + -SQ)) + (SQ + -ofR (R.ofQ 1))) :=
  ⟨RE.eqvQ [Z.re, Z.im, SL.re, SL.im, SQ.re, SQ.im]
    (e1 := (.add (.var 0) (.neg (.const 1))))
    (e2 := (.add (.add (.neg (.add (.var 2) (.neg (.var 0)))) (.add (.var 2) (.neg (.var 4))))
      (.add (.var 4) (.neg (.const 1)))))
    (by decide +kernel),
  RE.eqvQ [Z.re, Z.im, SL.re, SL.im, SQ.re, SQ.im]
    (e1 := (.add (.var 1) (.neg (.const 0))))
    (e2 := (.add (.add (.neg (.add (.var 3) (.neg (.var 1)))) (.add (.var 3) (.neg (.var 5))))
      (.add (.var 5) (.neg (.const 0)))))
    (by decide +kernel)⟩

/-! ## `p^{−s} n^{−s} = (pn)^{−s}` -/

/-! ## Sieved zeta sums -/

/-- The term `[χ(m+1)] (m+1)^{−s}`. -/
def wz (χ : Nat → Bool) (s : C) (m : Nat) : C := cond (χ (m + 1)) (npowN s m) (ofR (R.ofQ 0))

theorem wz_true {χ : Nat → Bool} {m : Nat} (h : χ (m + 1) = true) (s : C) :
    wz χ s m = npowN s m := by unfold wz; rw [h]; rfl

theorem wz_false {χ : Nat → Bool} {m : Nat} (h : χ (m + 1) = false) (s : C) :
    wz χ s m = ofR (R.ofQ 0) := by unfold wz; rw [h]; rfl

theorem wz_le (χ : Nat → Bool) (s : C) (m : Nat) : R.Le (n1 (wz χ s m)) (n1 (npowN s m)) := by
  cases h : χ (m + 1) with
  | true => rw [wz_true h]; exact R.le_refl _
  | false => rw [wz_false h]; exact R.le_trans n1_zero_le' (n1_nonneg _)

theorem wz_bound (χ : Nat → Bool) {j : Nat} {s : C} (hs : ZHalf j s) : DBound (wz χ s) 2 j :=
  fun m => R.le_trans (wz_le χ s m) (zterm_le hs m)

/-- **`Σ_{χ(n)} n^{−s}`** on `Re s ≥ 1 + 1/(j+1)`. -/
def Zs (χ : Nat → Bool) (j : Nat) (s : C) (hs : ZHalf j s) : C :=
  (dSeq (wz χ s) 2 j (wz_bound χ hs)).lim

theorem Zs_spec (χ : Nat → Bool) {j : Nat} {s : C} (hs : ZHalf j s) (k N : Nat)
    (hN : dμ 2 j k ≤ N) :
    R.Le (n1 (dsum (wz χ s) N + -Zs χ j s hs)) (R.ofQ (invSucc k + invSucc k)) :=
  (dSeq (wz χ s) 2 j (wz_bound χ hs)).lim_spec k N hN

theorem Zs_congr {χ χ' : Nat → Bool} (h : ∀ n, χ n = χ' n) {j : Nat} {s : C} (hs : ZHalf j s) :
    Eqv (Zs χ j s hs) (Zs χ' j s hs) :=
  CauchySeq.lim_eqv _ _ (dsum_respects fun m => by unfold wz; rw [h]; exact eqv_refl _)

theorem zsum_dsum (s : C) : ∀ N, Eqv (zsum s N) (dsum (wz (sdf 0) s) N)
  | 0 => by
    change Eqv (npowN s 0) (wz (sdf 0) s 0); rw [wz_true (sdf_zero _)]; exact eqv_refl _
  | N + 1 => add_respects (zsum_dsum s N) (by rw [wz_true (sdf_zero _)]; exact eqv_refl _)

theorem Zs_zero {j : Nat} {s : C} (hs : ZHalf j s) : Eqv (zeta j s hs) (Zs (sdf 0) j s hs) :=
  CauchySeq.lim_eqv _ _ (zsum_dsum s)

/-! ## Reindexing in blocks -/

theorem not_dvd_block (q K t : Nat) (ht : t < q) : ¬ (q + 1) ∣ (q + 1) * K + t + 1 := by
  intro ⟨c, hc⟩
  have h1 : (q + 1) * K ≤ (q + 1) * K + t + 1 := Nat.le_trans (Nat.le_add_right _ t) (Nat.le_succ _)
  have h2 : (q + 1) * K + t + 1 < (q + 1) * (K + 1) := by
    rw [Nat.mul_succ, Nat.add_assoc]
    exact Nat.add_lt_add_left (Nat.succ_lt_succ ht) _
  have e := quot_unique h1 h2 hc
  have hc2 : (q + 1) * K + t + 1 = (q + 1) * K := by first | (rw [e]; exact hc) | (rw [← e]; exact hc) | (rw [e] at hc; exact hc) | (rw [← e] at hc; exact hc)
  have : t + 1 = 0 := TDLean.Factor.Pure.add_left_cancel' (a := (q + 1) * K) (by rw [← Nat.add_assoc, Nat.add_zero]; exact hc2)
  exact Nat.noConfusion this

/-- The sieve's block identity: in a block of `p = q+1` consecutive terms, only the last
  number is a multiple of `p`. -/
theorem block {q : Nat} (χ : Nat → Bool) (hcl : ∀ n, χ ((q + 1) * n) = χ n)
    (s : C) (K : Nat) :
    Eqv (esum (fun t => wz χ s ((q + 1) * K + t)) (q + 1))
      (esum (fun t => wz (fun n => χ n && !dvdB (q + 1) n) s ((q + 1) * K + t)) (q + 1) +
        npowN s q * wz χ s K) := by
  have hpre := esum_congr (n := q) (f := fun t => wz χ s ((q + 1) * K + t))
    (g := fun t => wz (fun n => χ n && !dvdB (q + 1) n) s ((q + 1) * K + t)) (fun t ht => by
      change Eqv (cond (χ ((q + 1) * K + t + 1)) _ _) (cond (χ ((q + 1) * K + t + 1) &&
        !dvdB (q + 1) ((q + 1) * K + t + 1)) _ _)
      rw [dvdB_false (not_dvd_block q K t ht), Bool.not_false, Bool.and_true]
      exact eqv_refl _) q (Nat.le_refl q)
  have hlast : (q + 1) * K + q + 1 = (q + 1) * (K + 1) := (Nat.add_assoc _ _ _).trans (Nat.mul_succ _ _).symm
  have hdv : (q + 1) ∣ (q + 1) * K + q + 1 := by rw [hlast]; exact ⟨K + 1, rfl⟩
  have hG : wz (fun n => χ n && !dvdB (q + 1) n) s ((q + 1) * K + q) = ofR (R.ofQ 0) := by
    change cond (χ ((q + 1) * K + q + 1) && !dvdB (q + 1) ((q + 1) * K + q + 1)) _ _ = _
    rw [dvdB_true hdv, Bool.not_true, Bool.and_false]; rfl
  have hF : Eqv (wz χ s ((q + 1) * K + q)) (npowN s q * wz χ s K) := by
    unfold wz
    rw [hlast, hcl (K + 1)]
    cases χ (K + 1) with
    | true =>
      have e : (q + 1) * K + q = q + K + q * K := by
        rw [Nat.succ_mul, Nat.add_comm (q * K + K) q, Nat.add_comm (q * K) K, Nat.add_assoc]
      change Eqv (npowN s ((q + 1) * K + q)) (npowN s q * npowN s K)
      rw [e]; exact eqv_symm (npowN_mul s q K)
    | false => exact eqv_symm (mul_zero_eqv _)
  change Eqv (esum (fun t => wz χ s ((q + 1) * K + t)) q + wz χ s ((q + 1) * K + q))
    (esum (fun t => wz (fun n => χ n && !dvdB (q + 1) n) s ((q + 1) * K + t)) q +
      wz (fun n => χ n && !dvdB (q + 1) n) s ((q + 1) * K + q) + npowN s q * wz χ s K)
  rw [hG]
  exact eqv_trans (add_respects hpre hF) (eqv_trans (add_respects (add_zero' _) (eqv_refl _))
    (eqv_refl _))

/-- **The reindexing**: `Σ_{m < pN} F = Σ_{m < pN} G + p^{−s} Σ_{n < N} F` for the sieve
  by `p = q+1`. -/
theorem esum_reindex {q : Nat} (χ : Nat → Bool)
    (hcl : ∀ n, χ ((q + 1) * n) = χ n) (s : C) : ∀ N,
    Eqv (esum (wz χ s) ((q + 1) * N))
      (esum (wz (fun n => χ n && !dvdB (q + 1) n) s) ((q + 1) * N) +
        npowN s q * esum (wz χ s) N)
  | 0 => eqv_trans (add_zero' _) (add_respects (eqv_refl _) (eqv_symm (mul_zero_eqv _)))
  | N + 1 => by
    rw [Nat.mul_succ]
    refine eqv_trans (esum_add _ _ _) (eqv_trans (add_respects (esum_reindex χ hcl s N)
      (block χ hcl s N)) (eqv_trans (r4_alg _ _ _ _) (add_respects
        (eqv_symm (esum_add _ _ _)) ?_)))
    exact eqv_symm (dist_alg _ _ _)

/-! ## The sieve on the limits -/

theorem re_nonneg_of_half {j : Nat} {s : C} (hs : ZHalf j s) : R.Le (R.ofQ 0) s.re :=
  R.le_trans (R.le_of_eqv_of_le (RE.eqvQ [] (e1 := .const 0) (e2 := .add (.const 0) (.const 0))
    (by decide +kernel))
    (R.add_le_add (R.ofQ_le (by unfold Q.Le; decide)) (R.ofQ_le (Q.invSucc_nonneg j)))) hs

theorem ceuler_re2  :
    Q.Eqv ((qn 2) * (1)) (qn 2) := by pring

theorem norm_npow_le_two {j : Nat} {s : C} (hs : ZHalf j s) (n : Nat) :
    R.Le (n1 (npowN s n)) (R.ofQ (qn 2)) :=
  R.le_trans (n1_npowN_le s n) (R.le_of_le_of_eqv (R.mul_le_mul_ofQ (Q.ofNat_nonneg _)
    (rpow_le_one _ (re_nonneg_of_half hs) n)) (RE.eqv [] (e1 := .mul (.const (qn 2)) (.const 1))
      (e2 := .const (qn 2)) fun v => ceuler_re2 ))

/-- **The sieve by a prime `p = P+1`**: `Z_{χ'} = (1 − p^{−s}) Z_χ` for `χ = sdf P`,
  `χ' = χ ∧ ¬ p ∣ ·`. -/
theorem Zs_sieve {P j : Nat} (hp : isPrimeB (P + 1) = true) {s : C} (hs : ZHalf j s) :
    Eqv (Zs (fun n => sdf P n && !dvdB (P + 1) n) j s hs)
      (Zs (sdf P) j s hs + -(npowN s P * Zs (sdf P) j s hs)) := by
  refine eqv_of_n1_sub (R.le_of_le_add_small (c := 8) fun k => ?_)
  have hL : (P + 1) * (dμ 2 j k + 1) = ((P + 1) * dμ 2 j k + P) + 1 :=
    (Nat.mul_succ _ _).trans (Nat.add_assoc _ _ _).symm
  have hre := esum_reindex (sdf P) (sdf_mul_prime hp) s (dμ 2 j k + 1)
  rw [hL] at hre
  have hfin : Eqv (dsum (wz (sdf P) s) ((P + 1) * dμ 2 j k + P))
      (dsum (wz (fun n => sdf P n && !dvdB (P + 1) n) s) ((P + 1) * dμ 2 j k + P) +
        npowN s P * dsum (wz (sdf P) s) (dμ 2 j k)) :=
    eqv_trans (dsum_esum _ _) (eqv_trans hre (add_respects (eqv_symm (dsum_esum _ _))
      (mul_respects (eqv_refl _) (eqv_symm (dsum_esum _ _)))))
  have hNL : dμ 2 j k ≤ (P + 1) * dμ 2 j k + P :=
    Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos P)) (Nat.le_add_right _ _)
  have e1 := Zs_spec (sdf P) hs k _ hNL
  have e2 := Zs_spec (fun n => sdf P n && !dvdB (P + 1) n) hs k _ hNL
  have e3 := Zs_spec (sdf P) hs k _ (Nat.le_refl _)
  have hc := norm_npow_le_two hs P
  generalize dsum (wz (sdf P) s) ((P + 1) * dμ 2 j k + P) = SF at e1 hfin
  generalize dsum (wz (fun n => sdf P n && !dvdB (P + 1) n) s) ((P + 1) * dμ 2 j k + P) = SG
    at e2 hfin
  generalize dsum (wz (sdf P) s) (dμ 2 j k) = SFN at e3 hfin
  generalize Zs (sdf P) j s hs = Z at e1 e3 ⊢
  generalize Zs (fun n => sdf P n && !dvdB (P + 1) n) j s hs = Zp at e2 ⊢
  generalize npowN s P = c at hc hfin ⊢
  have h0 : R.Le (n1 ((SG + c * SFN) + -SF)) (R.ofQ 0) :=
    R.le_of_eqv (n1_zero_eqv (eqv_trans (add_respects (eqv_symm hfin) (eqv_refl _))
      (sub_self_zero _)))
  refine R.le_of_eqv_of_le (n1_respects (sieve_alg Zp Z c SG SF SFN)) (R.le_trans
    (n1_add_le _ _) (R.le_trans (R.add_le_add (R.le_trans (n1_add_le _ _) (R.add_le_add
      (R.le_trans (n1_add_le _ _) (R.add_le_add (R.le_of_eqv_of_le (n1_neg _) e2) e1))
      (R.le_of_eqv_of_le (n1_neg _) (R.le_trans (n1_mul_le_ofQ hc) (R.mul_le_mul_ofQ
        (Q.ofNat_nonneg _) e3))))) h0) (R.le_of_eqv ?_)))
  exact RE.eqv [] (e1 := .add (.add (.add (.const (invSucc k + invSucc k))
    (.const (invSucc k + invSucc k))) (.mul (.const (qn 2)) (.const (invSucc k + invSucc k))))
    (.const 0)) (e2 := .add (.const 0) (.const (qn 8 * invSucc k))) fun vv => by show Q.Eqv ((((invSucc k + invSucc k) + (invSucc k + invSucc k)) + ((qn 2) * (invSucc k + invSucc k))) + (0)) ((0) + (qn 8 * invSucc k)); pring

/-! ## The Euler product -/

/-- `Π_{p ≤ P prime} (1 − p^{−s})`. -/
def eulerP (s : C) : Nat → C
  | 0 => ofR (R.ofQ 1)
  | P + 1 => cond (isPrimeB (P + 1)) (eulerP s P * (ofR (R.ofQ 1) + -npowN s P)) (eulerP s P)

/-- **`Π_{p ≤ P} (1 − p^{−s}) · ζ(s) = Σ_{n : no divisor in [2, P]} n^{−s}`.** -/
theorem euler_sieve {j : Nat} {s : C} (hs : ZHalf j s) : ∀ P,
    Eqv (eulerP s P * zeta j s hs) (Zs (sdf P) j s hs)
  | 0 => eqv_trans (one_mul_eqv _) (Zs_zero hs)
  | P + 1 => by
    change Eqv (cond (isPrimeB (P + 1)) (eulerP s P * (ofR (R.ofQ 1) + -npowN s P)) (eulerP s P) *
      zeta j s hs) _
    cases h : isPrimeB (P + 1) with
    | false =>
      exact eqv_trans (euler_sieve hs P) (Zs_congr (fun n => (sdf_succ_comp h n).symm) hs)
    | true =>
      exact eqv_trans (eul_step_alg _ _ _) (eqv_trans (add_respects (euler_sieve hs P)
        (neg_respects (mul_respects (eqv_refl _) (euler_sieve hs P)))) (eqv_trans
          (eqv_symm (Zs_sieve h hs)) (Zs_congr (fun n => (sdf_succ_prime h n).symm) hs)))

theorem sum_small (s : C) (Q : Nat) : ∀ m, m ≤ Q →
    Eqv (dsum (wz (sdf (Q + 1)) s) m) (npowN s 0)
  | 0, _ => by
    change Eqv (wz (sdf (Q + 1)) s 0) _; rw [wz_true (sdf_one _)]; exact eqv_refl _
  | m + 1, hm => by
    change Eqv (dsum (wz (sdf (Q + 1)) s) m + wz (sdf (Q + 1)) s (m + 1)) _
    rw [wz_false (sdf_small (Nat.le_add_left 2 m) (Nat.succ_le_succ hm))]
    exact eqv_trans (add_respects (sum_small s Q m (Nat.le_of_succ_le hm)) (eqv_refl _))
      (eqv_symm (add_zero' _))

/-- **The Euler product with a rate**: on `Re s ≥ 1 + 1/(j+1)`,
  `‖Π_{p ≤ M+1} (1 − p^{−s}) · ζ(s) − 1‖ ≤ 2(j+1) (M+1)^{−1/(j+1)}`. -/
theorem euler_product {j : Nat} {s : C} (hs : ZHalf j s) (M : Nat) :
    R.Le (n1 (eulerP s (M + 1) * zeta j s hs + -ofR (R.ofQ 1)))
      (R.ofQ (qn (2 * (j + 1))) * R.rpowNeg (R.ofQ (invSucc j)) M) := by
  refine R.le_of_eqv_of_le (n1_respects (add_respects (euler_sieve hs (M + 1)) (eqv_refl _)))
    (R.le_of_le_add_small (c := 2) fun k => ?_)
  have e := Zs_spec (sdf (M + 1)) hs k (M + dμ 2 j k) (Nat.le_add_left _ _)
  have d := dclose (wz_bound (sdf (M + 1)) hs) (Nat.le_add_right M (dμ 2 j k))
  have hQ : R.Le (n1 (dsum (wz (sdf (M + 1)) s) M + -ofR (R.ofQ 1))) (R.ofQ 0) :=
    R.le_of_eqv (n1_zero_eqv (eqv_trans (add_respects (eqv_trans (sum_small s M M
      (Nat.le_refl _)) (npowN_zero s)) (eqv_refl _)) (sub_self_zero _)))
  have hY := R.ofQ_mul_nonneg (Q.ofNat_nonneg (2 * (j + 1))) (R.rpow_nonneg (R.ofQ (invSucc j)) M)
  generalize dsum (wz (sdf (M + 1)) s) (M + dμ 2 j k) = SL at e d
  generalize dsum (wz (sdf (M + 1)) s) M = SQ at d hQ
  generalize Zs (sdf (M + 1)) j s hs = Z at e ⊢
  generalize R.ofQ (qn (2 * (j + 1))) * R.rpowNeg (R.ofQ (invSucc j)) M = Y at d hY ⊢
  refine R.le_of_eqv_of_le (n1_respects (rate_alg Z SL SQ)) (R.le_trans (n1_add_le _ _)
    (R.le_trans (R.add_le_add (R.le_trans (n1_add_le _ _) (R.add_le_add (R.le_of_eqv_of_le
      (n1_neg _) e) d)) hQ) (R.le_of_eqv ?_)))
  exact RE.eqv [Y] (e1 := .add (.add (.const (invSucc k + invSucc k)) (.var 0)) (.const 0))
    (e2 := .add (.var 0) (.const (qn 2 * invSucc k))) fun vv => by show Q.Eqv (((invSucc k + invSucc k) + (vv 0)) + (0)) ((vv 0) + (qn 2 * invSucc k)); generalize vv 0 = v0; pring

end C

end TDLean.PureReal
