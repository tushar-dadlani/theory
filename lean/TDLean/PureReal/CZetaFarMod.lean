/-
  TDLean.PureReal.CZetaFarMod -- **H177: two-sided bounds on `|ζ(s)|²` far to the right, with no axioms at all**, the
  input of the far term of Turing's bound at heights 308 and 344 (the parts of `TDLean.Constructive.CxFar308`,
  `CxFar344` that used the Euler–Maclaurin boxes of the σ-pieces 1–9). For `Re s ≥ 2 + δ`, every term has
  `|Re (n+1)^{−s}|, |Im (n+1)^{−s}| ≤ (n+1)^{−2} pₙ` with `pₙ e^{δℓₙ} ≥ 1` (`C.zt_reim_far`, the check `C.farOKd`);
  for `n ≥ 21` the same holds with `ℓ ≤ log 22` (`C.tailOKd`), and a telescoping sum with a rational factor
  (`R.tail_telc`, `C.lim_tail`) bounds the tail by `p/21`. So `Re ζ ∈ [1 − E, 1 + E]` and `|Im ζ| ≤ E`
  (`C.zeta_far_parts`), and `(1 − E)² ≤ |ζ|² ≤ (1 + E)² + E²` (`C.ns_far`) with `E = E(δ)` a computed rational.
  `C.log_enc` turns rational bounds `e^α ≤ A ≤ Y ≤ B ≤ e^β` into `α ≤ log Y ≤ β`.

  Guards: `TDLean/Audit/PureRealWave217.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CZetaFar

set_option Elab.async false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

/-- **One far term, both parts**: `Re s ≥ 2 + δ`, `ℓ ≤ log(n+1)`, `1 ≤ p·e^{δℓ}` give
  `|Re (n+1)^{−s}|, |Im (n+1)^{−s}| ≤ p/(n+1)²`. -/
theorem zt_reim_far {s : C} {δ l q p : Q} (hδ : Q.Le 0 δ) (hσ : R.Le (R.ofQ (2 + δ)) s.re) (n : Nat)
    (hl : R.Le (R.ofQ l) (R.lnatP n)) (hq : Q.Eqv q (δ * l))
    (hp : R.Le (R.ofQ 1) (R.ofQ p * R.exp (R.ofQ q))) :
    R.Le (R.abs (zt s n).re) (R.ofQ (invSucc n * invSucc n * p)) ∧
      R.Le (R.abs (zt s n).im) (R.ofQ (invSucc n * invSucc n * p)) := by
  have hL0 := R.lnatP_nonneg n
  have m1 : R.Le (R.lnatP n * R.ofQ (2 + δ)) (R.lnatP n * s.re) := R.mul_le_mul_left hL0 hσ
  have m2 : R.Le (R.ofQ δ * R.ofQ l) (R.ofQ δ * R.lnatP n) := R.mul_le_mul_left (R.ofQ_le hδ) hl
  have a1 : R.Le (R.lnatP n + R.lnatP n + R.ofQ q) (R.lnatP n + R.lnatP n + R.ofQ δ * R.lnatP n) :=
    R.add_le_add (R.le_refl _) (R.le_of_eqv_of_le (RE.eqv [] (e1 := .const q) (e2 := .mul (.const δ) (.const l))
      fun _ => hq) m2)
  have T : R.Le (R.lnatP n + R.lnatP n + R.ofQ q) (s.re * R.lnatP n) :=
    R.le_trans a1 (R.le_of_eqv_of_le (RE.eqv [R.lnatP n]
      (e1 := .add (.add (.var 0) (.var 0)) (.mul (.const δ) (.var 0))) (e2 := .mul (.var 0) (.const (2 + δ)))
      fun v => show Q.Eqv (v 0 + v 0 + δ * v 0) (v 0 * (2 + δ)) by generalize v 0 = a; pring)
      (R.le_of_le_of_eqv m1 (R.mul_comm _ _)))
  have eS : R.Eqv (R.exp (-(R.lnatP n + R.lnatP n + R.ofQ q)))
      (R.exp (-R.lnatP n) * R.exp (-R.lnatP n) * R.exp (-R.ofQ q)) :=
    R.eqv_trans (R.exp_respects (RE.eqv [R.lnatP n] (e1 := .neg (.add (.add (.var 0) (.var 0)) (.const q)))
      (e2 := .add (.add (.neg (.var 0)) (.neg (.var 0))) (.neg (.const q)))
      fun v => show Q.Eqv (-(v 0 + v 0 + q)) (-v 0 + -v 0 + -q) by generalize v 0 = a; pring))
      (R.eqv_trans (R.exp_add _ _) (R.mul_respects (R.exp_add _ _) (R.eqv_refl _)))
  have hA0 : R.Le (R.ofQ 0) (R.ofQ (invSucc n) * R.ofQ (invSucc n)) :=
    R.le_of_le_of_eqv (R.ofQ_le (Q.mul_nonneg (Q.invSucc_nonneg n) (Q.invSucc_nonneg n)))
      (RE.eqv [] (e1 := .const (invSucc n * invSucc n)) (e2 := .mul (.const (invSucc n)) (.const (invSucc n)))
        fun _ => Q.eqv_refl' _)
  have hE : R.Le (R.exp (-(s.re * R.lnatP n))) (R.ofQ (invSucc n * invSucc n * p)) := by
    refine R.le_trans (R.exp_le_exp (R.neg_le_neg T)) (R.le_trans (R.le_of_eqv eS) ?_)
    refine R.le_of_eqv_of_le (R.mul_respects (R.mul_respects (R.exp_neg_lnatP n) (R.exp_neg_lnatP n)) (R.eqv_refl _))
      (R.le_trans (R.mul_le_mul_left hA0 (R.exp_neg_le hp)) (R.le_of_eqv ?_))
    exact RE.eqv [] (e1 := .mul (.mul (.const (invSucc n)) (.const (invSucc n))) (.const p))
      (e2 := .const (invSucc n * invSucc n * p)) fun _ => Q.eqv_refl' _
  exact ⟨show R.Le (R.abs (R.exp (-(s.re * R.lnatP n)) * R.cos (-(s.im * R.lnatP n)) +
        -(R.ofQ 0 * R.sin (-(s.im * R.lnatP n))))) _ from
      R.abs_prod_re (R.exp_nonneg _) hE (R.abs_cos_le_one _),
    show R.Le (R.abs (R.exp (-(s.re * R.lnatP n)) * R.sin (-(s.im * R.lnatP n)) +
        R.ofQ 0 * R.cos (-(s.im * R.lnatP n)))) _ from
      R.abs_prod_im (R.exp_nonneg _) hE (R.abs_sin_le_one _)⟩

/-! ## The checks, for a rational `δ ≥ 0` -/

abbrev qFd (d : Q) (n : Nat) : Q := d * lF n
abbrev eFd (d : Q) (n : Nat) : Q := expLo (qFd d n) (kE (qFd d n))
abbrev pFd (d : Q) (n : Nat) : Q := qinvS (eFd d n)
/-- The bound of term `n` at `Re s ≥ 2 + δ`. -/
abbrev bFd (d : Q) (n : Nat) : Q := invSucc n * invSucc n * pFd d n

/-- **The check of term `n`**: `e^{ℓₙ} ≤ n + 1`, and `pₙ e^{δℓₙ} ≥ 1` through the enclosure of `e^{δℓₙ}`. -/
def farOKd (d : Q) (n : Nat) : Bool :=
  expOK (lF n) (kE (lF n)) && decide (Q.Le (expHi (lF n) (kE (lF n))) (qn (n + 1))) &&
    expOK (qFd d n) (kE (qFd d n)) && decide (Q.Le 0 (pFd d n)) && decide (Q.Le 1 (pFd d n * eFd d n))

theorem farOKd_spec {d : Q} (hd : Q.Le 0 d) {n : Nat} (h : farOKd d n = true) {s : C}
    (hσ : R.Le (R.ofQ (2 + d)) s.re) :
    R.Le (R.abs (zt s n).re) (R.ofQ (bFd d n)) ∧ R.Le (R.abs (zt s n).im) (R.ofQ (bFd d n)) := by
  have h1 := xe_band h
  have h2 := xe_band h1.1
  have h3 := xe_band h2.1
  have h4 := xe_band h3.1
  have hl : R.Le (R.ofQ (lF n)) (R.lnatP n) :=
    R.log_lo (R.le_trans (expEnc_spec h4.1).2 (R.ofQ_le (of_decide_eq_true h4.2)))
  have hp0 : Q.Le 0 (pFd d n) := of_decide_eq_true h2.2
  have hpe : Q.Le 1 (pFd d n * eFd d n) := of_decide_eq_true h1.2
  have hp : R.Le (R.ofQ 1) (R.ofQ (pFd d n) * R.exp (R.ofQ (qFd d n))) :=
    R.le_trans (R.ofQ_le hpe) (R.le_of_eqv_of_le (RE.eqv [] (e1 := .const (pFd d n * eFd d n))
      (e2 := .mul (.const (pFd d n)) (.const (eFd d n))) fun _ => Q.eqv_refl' _)
      (R.mul_le_mul_left (R.ofQ_le hp0) (expEnc_spec h3.2).1))
  exact zt_reim_far hd hσ n hl (Q.eqv_refl' _) hp

/-- `ℓ_T = 3164/1024 ≤ log 22`. -/
abbrev lT : Q := Q.frac (Z.ofNat 3164) 1023
abbrev qTd (d : Q) : Q := d * lT
abbrev eTd (d : Q) : Q := expLo (qTd d) (kE (qTd d))
abbrev pTd (d : Q) : Q := qinvS (eTd d)

/-- **The check of the tail**: `e^{ℓ_T} ≤ 22` and `p_T e^{δℓ_T} ≥ 1`. -/
def tailOKd (d : Q) : Bool :=
  expOK lT (kE lT) && decide (Q.Le (expHi lT (kE lT)) (qn 22)) &&
    expOK (qTd d) (kE (qTd d)) && decide (Q.Le 0 (pTd d)) && decide (Q.Le 1 (pTd d * eTd d))

theorem tq_re1 (n : Nat) (p : Q) : Q.Eqv (invSucc n * invSucc n * p) (p * (invSucc n * invSucc n)) := by pring

/-- **Every term past the twenty-first** has both parts at most `p_T/(n+1)²`. -/
theorem tailOKd_spec {d : Q} (hd : Q.Le 0 d) (h : tailOKd d = true) {s : C} (hσ : R.Le (R.ofQ (2 + d)) s.re)
    {n : Nat} (hn : 21 ≤ n) :
    R.Le (R.abs (zt s n).re) (R.ofQ (pTd d * (invSucc n * invSucc n))) ∧
      R.Le (R.abs (zt s n).im) (R.ofQ (pTd d * (invSucc n * invSucc n))) := by
  have h1 := xe_band h
  have h2 := xe_band h1.1
  have h3 := xe_band h2.1
  have h4 := xe_band h3.1
  have h22 : Q.Le (qn 22) (qn (n + 1)) := Q.ofZ_le (Z.ofNat_le (Nat.succ_le_succ hn))
  have hl : R.Le (R.ofQ lT) (R.lnatP n) :=
    R.log_lo (R.le_trans (expEnc_spec h4.1).2 (R.ofQ_le (Q.le_trans (of_decide_eq_true h4.2) h22)))
  have hp0 : Q.Le 0 (pTd d) := of_decide_eq_true h2.2
  have hpe : Q.Le 1 (pTd d * eTd d) := of_decide_eq_true h1.2
  have hp : R.Le (R.ofQ 1) (R.ofQ (pTd d) * R.exp (R.ofQ (qTd d))) :=
    R.le_trans (R.ofQ_le hpe) (R.le_of_eqv_of_le (RE.eqv [] (e1 := .const (pTd d * eTd d))
      (e2 := .mul (.const (pTd d)) (.const (eTd d))) fun _ => Q.eqv_refl' _)
      (R.mul_le_mul_left (R.ofQ_le hp0) (expEnc_spec h3.2).1))
  have t := zt_reim_far hd hσ n hl (Q.eqv_refl' _) hp
  exact ⟨R.le_trans t.1 (R.ofQ_le (Q.le_of_eqv (tq_re1 n _))), R.le_trans t.2 (R.ofQ_le (Q.le_of_eqv (tq_re1 n _)))⟩

/-! ## Telescoping with a rational factor -/

theorem tq_re2 (c a b : Q) : Q.Le (c * a) (c * b) → Q.Le (c * a) (c * b) := id

/-- **Telescoping**: steps `|u N| ≤ c/(N+1)²` for `N ≥ k + 1` give `|P(k+1+d) − P(k+1)| ≤ c(1/(k+1) − 1/(k+d+1))`. -/
theorem R.tail_telc {P u : Nat → R} (hP : ∀ N, R.Eqv (P (N + 1)) (P N + u N)) {c : Q} (hc : Q.Le 0 c) (k : Nat)
    (hu : ∀ N, k + 1 ≤ N → R.Le (R.abs (u N)) (R.ofQ (c * (invSucc N * invSucc N)))) :
    ∀ d, R.Le (R.abs (P (k + 1 + d) + -P (k + 1))) (R.ofQ (c * (invSucc k - invSucc (k + d))))
  | 0 => R.le_trans (RE.le [P (k + 1)] (e1 := .abs (.add (.var 0) (.neg (.var 0)))) (e2 := .const 0) fun v =>
      Q.le_of_eqv (Q.eqv_trans' (Q.abs_respects (show Q.Eqv (v 0 + -v 0) 0 by generalize v 0 = a; pring))
        (show Q.Eqv (Q.abs 0) 0 by decide)))
      (R.ofQ_le (Q.le_of_eqv (show Q.Eqv 0 (c * (invSucc k - invSucc (k + 0))) by pring)))
  | d + 1 => by
    have ih := R.tail_telc hP hc k hu d
    have tri : R.Le (R.abs ((P (k + 1 + d) + u (k + 1 + d)) + -P (k + 1)))
        (R.abs (P (k + 1 + d) + -P (k + 1)) + R.abs (u (k + 1 + d))) :=
      RE.le [P (k + 1 + d), u (k + 1 + d), P (k + 1)] (e1 := .abs (.add (.add (.var 0) (.var 1)) (.neg (.var 2))))
        (e2 := .add (.abs (.add (.var 0) (.neg (.var 2)))) (.abs (.var 1))) fun v => by
          show Q.Le (Q.abs ((v 0 + v 1) + -v 2)) (Q.abs (v 0 + -v 2) + Q.abs (v 1))
          exact Q.le_of_eqv_of_le (Q.abs_respects (show Q.Eqv ((v 0 + -v 2) + v 1) ((v 0 + v 1) + -v 2) by
            generalize v 0 = a; generalize v 1 = b; generalize v 2 = c; pring)) (Q.abs_add_le _ _)
    refine R.le_trans (R.le_of_eqv_of_le (R.abs_respects (R.add_respects (hP (k + 1 + d)) (R.eqv_refl _))) tri) ?_
    refine R.le_trans (R.add_le_add ih (hu (k + 1 + d) (Nat.le_add_right (k + 1) d))) ?_
    refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (c * (invSucc k - invSucc (k + d))))
      (.const (c * (invSucc (k + 1 + d) * invSucc (k + 1 + d)))))
      (e2 := .const (c * (invSucc k - invSucc (k + d)) + c * (invSucc (k + 1 + d) * invSucc (k + 1 + d))))
        fun _ => Q.eqv_refl' _)) ?_
    refine R.ofQ_le (Q.le_trans (Q.add_le_add (Q.le_refl _)
      (Q.mul_le_mul hc (Q.le_refl c) (Q.mul_nonneg (Q.invSucc_nonneg _) (Q.invSucc_nonneg _)) (Q.tel k d)))
      (Q.le_of_eqv ?_))
    show Q.Eqv (c * (invSucc k - invSucc (k + d)) + c * (invSucc (k + d) - invSucc (k + 1 + d)))
      (c * (invSucc k - invSucc (k + (d + 1))))
    pring

theorem R.tail_telc' {P u : Nat → R} (hP : ∀ N, R.Eqv (P (N + 1)) (P N + u N)) {c : Q} (hc : Q.Le 0 c) (k : Nat)
    (hu : ∀ N, k + 1 ≤ N → R.Le (R.abs (u N)) (R.ofQ (c * (invSucc N * invSucc N)))) (d : Nat) :
    R.Le (R.abs (P (k + 1 + d) + -P (k + 1))) (R.ofQ (c * invSucc k)) :=
  R.le_trans (R.tail_telc hP hc k hu d) (R.ofQ_le (Q.le_of_le_of_eqv
    (Q.le_add_of_nonneg_right (Q.mul_nonneg hc (Q.invSucc_nonneg (k + d))))
    (show Q.Eqv (c * (invSucc k - invSucc (k + d)) + c * invSucc (k + d)) (c * invSucc k) by pring)))

theorem le_kj (k : Nat) : ∀ j, j + 1 ≤ k + 1 + j
  | 0 => Nat.succ_le_succ (Nat.zero_le k)
  | j + 1 => Nat.succ_le_succ (le_kj k j)

theorem tq_re3 (a b : Q) : Q.Eqv (b + a) (a + qn 1 * b) := by pring

/-- **The limit is within `c/(k+1)` of `P(k+1)`** when the steps past `k` are at most `c/(N+1)²`. -/
theorem lim_tail {P u : Nat → R} (hP : ∀ N, R.Eqv (P (N + 1)) (P N + u N))
    (hu2 : ∀ N, R.Le (R.abs (u N)) (R.ofQ (invSucc N * invSucc N))) {c : Q} (hc : Q.Le 0 c) (k : Nat)
    (hu : ∀ N, k + 1 ≤ N → R.Le (R.abs (u N)) (R.ofQ (c * (invSucc N * invSucc N)))) :
    R.Le (R.abs ((R.telSeq hP hu2).lim + -P (k + 1))) (R.ofQ (c * invSucc k)) :=
  R.le_of_le_add_small (c := 1) fun j => by
    have nr := TDLean.PureReal.CauchySeq.lim_spec (R.telSeq hP hu2) j (k + 1 + j) (le_kj k j)
    have d1 : R.Le (R.abs ((R.telSeq hP hu2).lim + -P (k + 1 + j))) (R.ofQ (invSucc j)) :=
      R.abs_sub_le_of (R.le_of_near (R.near_symm nr)) (R.le_of_near nr)
    have d2 := R.tail_telc' hP hc k hu j
    have t : R.Le (R.abs ((R.telSeq hP hu2).lim + -P (k + 1)))
        (R.abs ((R.telSeq hP hu2).lim + -P (k + 1 + j)) + R.abs (P (k + 1 + j) + -P (k + 1))) :=
      RE.le [(R.telSeq hP hu2).lim, P (k + 1 + j), P (k + 1)] (e1 := .abs (.add (.var 0) (.neg (.var 2))))
        (e2 := .add (.abs (.add (.var 0) (.neg (.var 1)))) (.abs (.add (.var 1) (.neg (.var 2))))) fun v =>
        Q.le_of_eqv_of_le (Q.abs_respects (show Q.Eqv ((v 0 + -v 1) + (v 1 + -v 2)) (v 0 + -v 2) by
          generalize v 0 = a; generalize v 1 = b; generalize v 2 = c; pring)) (Q.abs_add_le _ _)
    refine R.le_trans t (R.le_trans (R.add_le_add d1 d2) (R.le_of_eqv ?_))
    exact RE.eqv [] (e1 := .add (.const (invSucc j)) (.const (c * invSucc k)))
      (e2 := .add (.const (c * invSucc k)) (.const (qn 1 * invSucc j))) fun _ => tq_re3 _ _

/-! ## `ζ` far to the right -/

/-- `Σ_{1 ≤ n ≤ N} bₙ`. -/
def sumBd (d : Q) : Nat → Q
  | 0 => 0
  | N + 1 => sumBd d N + bFd d (N + 1)

/-- **The bound `E(δ)`**: twenty terms and the tail. -/
abbrev Ed (d : Q) : Q := sumBd d 20 + pTd d * invSucc 20

theorem zp_one_re (s : C) : R.Eqv (zp s 1).re (R.ofQ 1) :=
  R.eqv_trans (RE.eqv [(zt s 0).re] (e1 := .add (.const 0) (.var 0)) (e2 := .var 0)
    fun v => show Q.Eqv (0 + v 0) (v 0) by generalize v 0 = a; pring) (npow_one s).1

theorem zp_one_im (s : C) : R.Eqv (zp s 1).im (R.ofQ 0) :=
  R.eqv_trans (RE.eqv [(zt s 0).im] (e1 := .add (.const 0) (.var 0)) (e2 := .var 0)
    fun v => show Q.Eqv (0 + v 0) (v 0) by generalize v 0 = a; pring) (npow_one s).2

/-- **The partial sums**: `|Re P(N+1) − 1|, |Im P(N+1)| ≤ Σ_{n ≤ N} bₙ`. -/
theorem zp_far_box {d : Q} (hd : Q.Le 0 d) {s : C} (hσ : R.Le (R.ofQ (2 + d)) s.re) :
    ∀ N, (∀ n, n < N → farOKd d (n + 1) = true) →
      R.Le (R.abs ((zp s (N + 1)).re + -R.ofQ 1)) (R.ofQ (sumBd d N)) ∧
        R.Le (R.abs (zp s (N + 1)).im) (R.ofQ (sumBd d N))
  | 0, _ => ⟨R.le_of_eqv (R.eqv_trans (R.abs_respects (R.eqv_trans (R.add_respects (zp_one_re s) (R.eqv_refl _))
        (RE.eqvQ [] (e1 := .add (.const 1) (.neg (.const 1))) (e2 := .const 0) (by decide +kernel))))
        (R.abs_ofQ_eqv 0)),
      R.le_of_eqv (R.eqv_trans (R.abs_respects (zp_one_im s)) (R.abs_ofQ_eqv 0))⟩
  | N + 1, h => by
    have ih := zp_far_box hd hσ N fun n hn => h n (Nat.lt_succ_of_lt hn)
    have t := farOKd_spec hd (h N (Nat.lt_succ_self N)) hσ
    have tr : R.Le (R.abs (((zp s (N + 1)).re + (zt s (N + 1)).re) + -R.ofQ 1))
        (R.abs ((zp s (N + 1)).re + -R.ofQ 1) + R.abs (zt s (N + 1)).re) :=
      RE.le [(zp s (N + 1)).re, (zt s (N + 1)).re] (e1 := .abs (.add (.add (.var 0) (.var 1)) (.neg (.const 1))))
        (e2 := .add (.abs (.add (.var 0) (.neg (.const 1)))) (.abs (.var 1))) fun v =>
        Q.le_of_eqv_of_le (Q.abs_respects (show Q.Eqv ((v 0 + -1) + v 1) ((v 0 + v 1) + -1) by
          generalize v 0 = a; generalize v 1 = b; pring)) (Q.abs_add_le _ _)
    have ti : R.Le (R.abs ((zp s (N + 1)).im + (zt s (N + 1)).im))
        (R.abs (zp s (N + 1)).im + R.abs (zt s (N + 1)).im) :=
      RE.le [(zp s (N + 1)).im, (zt s (N + 1)).im] (e1 := .abs (.add (.var 0) (.var 1)))
        (e2 := .add (.abs (.var 0)) (.abs (.var 1))) fun v => Q.abs_add_le _ _
    have e2 : R.Eqv (R.ofQ (sumBd d N) + R.ofQ (bFd d (N + 1))) (R.ofQ (sumBd d (N + 1))) :=
      RE.eqv [] (e1 := .add (.const (sumBd d N)) (.const (bFd d (N + 1)))) (e2 := .const (sumBd d (N + 1)))
        fun _ => Q.eqv_refl' _
    exact ⟨R.le_trans tr (R.le_trans (R.add_le_add ih.1 t.1) (R.le_of_eqv e2)),
      R.le_trans ti (R.le_trans (R.add_le_add ih.2 t.2) (R.le_of_eqv e2))⟩

theorem zf_re1 (a b : Q) : Q.Eqv (1 + -(b + a)) ((-b + -a) + 1) := by pring
theorem zf_re2 (a b : Q) : Q.Eqv (1 + (b + a)) ((b + a) + 1) := by pring

/-- From `|L − P| ≤ a` and `|P − 1| ≤ b`: `1 − (b + a) ≤ L ≤ 1 + (b + a)`. -/
theorem bnd_comb {L P : R} {a b : Q} (h1 : R.Le (R.abs (L + -P)) (R.ofQ a)) (h2 : R.Le (R.abs (P + -R.ofQ 1)) (R.ofQ b)) :
    R.Le (R.ofQ (1 + -(b + a))) L ∧ R.Le L (R.ofQ (1 + (b + a))) := by
  have l1 := R.neg_le_of_abs_le h1
  have l2 := R.neg_le_of_abs_le h2
  have u1 := R.le_trans (R.le_abs_self' _) h1
  have u2 := R.le_trans (R.le_abs_self' _) h2
  refine ⟨R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (1 + -(b + a)))
    (e2 := .add (.add (.const (-b)) (.const (-a))) (.const 1)) fun _ => zf_re1 a b))
    (R.le_trans (R.add_le_add (R.add_le_add l2 l1) (R.le_refl _)) (R.le_of_eqv ?_)),
    R.le_trans (R.le_of_eqv ?_) (R.le_trans (R.add_le_add (R.add_le_add u2 u1) (R.le_refl _))
      (R.le_of_eqv (RE.eqv [] (e1 := .add (.add (.const b) (.const a)) (.const 1)) (e2 := .const (1 + (b + a)))
        fun _ => Q.eqv_symm' (zf_re2 a b))))⟩
  · exact RE.eqv [L, P] (e1 := .add (.add (.add (.var 1) (.neg (.const 1))) (.add (.var 0) (.neg (.var 1)))) (.const 1))
      (e2 := .var 0) fun v => show Q.Eqv ((v 1 + -1) + (v 0 + -v 1) + 1) (v 0) by
        generalize v 0 = x; generalize v 1 = y; pring
  · exact RE.eqv [L, P] (e1 := .var 0)
      (e2 := .add (.add (.add (.var 1) (.neg (.const 1))) (.add (.var 0) (.neg (.var 1)))) (.const 1))
      fun v => show Q.Eqv (v 0) ((v 1 + -1) + (v 0 + -v 1) + 1) by generalize v 0 = x; generalize v 1 = y; pring

theorem zf_re3 (a b : Q) : Q.Eqv (a + b) (b + a) := by pring

/-- **`Re ζ ∈ [1 − E, 1 + E]` and `|Im ζ| ≤ E` for `Re s ≥ 2 + δ`**, `E = E(δ)` computed. -/
theorem zeta_far_parts {d : Q} (hd : Q.Le 0 d) (hall : ∀ n, n < 20 → farOKd d (n + 1) = true)
    (ht : tailOKd d = true) {s : C} (hσ : R.Le (R.ofQ (2 + d)) s.re) (h2 : R.Le (R.ofQ 2) s.re) :
    R.Le (R.ofQ (1 + -Ed d)) (zeta2 s h2).re ∧ R.Le (zeta2 s h2).re (R.ofQ (1 + Ed d)) ∧
      R.Le (R.abs (zeta2 s h2).im) (R.ofQ (Ed d)) := by
  have hp0 : Q.Le 0 (pTd d) := of_decide_eq_true (xe_band (xe_band ht).1).2
  have box := zp_far_box hd hσ 20 hall
  have tre := lim_tail (P := fun N => (zp s N).re) (u := fun N => (zt s N).re) (fun _ => R.eqv_refl _)
    (zt_re_abs h2) hp0 20 fun N hN => (tailOKd_spec hd ht hσ hN).1
  have tim := lim_tail (P := fun N => (zp s N).im) (u := fun N => (zt s N).im) (fun _ => R.eqv_refl _)
    (zt_im_abs h2) hp0 20 fun N hN => (tailOKd_spec hd ht hσ hN).2
  have c := bnd_comb tre box.1
  refine ⟨c.1, c.2, ?_⟩
  have t : R.Le (R.abs (zeta2 s h2).im)
      (R.abs ((zeta2 s h2).im + -(zp s 21).im) + R.abs (zp s 21).im) :=
    RE.le [(zeta2 s h2).im, (zp s 21).im] (e1 := .abs (.var 0))
      (e2 := .add (.abs (.add (.var 0) (.neg (.var 1)))) (.abs (.var 1))) fun v =>
      Q.le_of_eqv_of_le (Q.abs_respects (show Q.Eqv ((v 0 + -v 1) + v 1) (v 0) by
        generalize v 0 = a; generalize v 1 = b; pring)) (Q.abs_add_le _ _)
  exact R.le_trans t (R.le_trans (R.add_le_add tim box.2) (R.le_of_eqv (RE.eqv []
    (e1 := .add (.const (pTd d * invSucc 20)) (.const (sumBd d 20))) (e2 := .const (Ed d)) fun _ => zf_re3 _ _)))

/-- **`(1 − E)² ≤ |ζ|² ≤ (1 + E)² + E²`** for `Re s ≥ 2 + δ`, when `E ≤ 1`. -/
theorem ns_far {d : Q} (hd : Q.Le 0 d) (hall : ∀ n, n < 20 → farOKd d (n + 1) = true)
    (ht : tailOKd d = true) (hE1 : Q.Le (Ed d) 1) {s : C} (hσ : R.Le (R.ofQ (2 + d)) s.re)
    (h2 : R.Le (R.ofQ 2) s.re) :
    R.Le (R.ofQ ((1 + -Ed d) * (1 + -Ed d))) (normSq (zeta2 s h2)) ∧
      R.Le (normSq (zeta2 s h2)) (R.ofQ ((1 + Ed d) * (1 + Ed d) + Ed d * Ed d)) := by
  obtain ⟨hl, hu, hi⟩ := zeta_far_parts hd hall ht hσ h2
  have hE0 : Q.Le 0 (Ed d) := R.le_of_ofQ_le (R.le_trans (R.abs_nonneg (zeta2 s h2).im) hi)
  have hm0 : Q.Le 0 (1 + -Ed d) := Q.sub_nonneg' hE1
  have hre0 : R.Le (R.ofQ 0) (zeta2 s h2).re := R.le_trans (R.ofQ_le hm0) hl
  have hp0 : Q.Le 0 (1 + Ed d) := Q.le_trans (by decide +kernel) (Q.le_add_of_nonneg_right hE0)
  have sq : ∀ x : Q, R.Eqv (R.ofQ (x * x)) (R.ofQ x * R.ofQ x) := fun x =>
    RE.eqv [] (e1 := .const (x * x)) (e2 := .mul (.const x) (.const x)) fun _ => Q.eqv_refl' _
  have im2 : R.Le ((zeta2 s h2).im * (zeta2 s h2).im) (R.ofQ (Ed d) * R.ofQ (Ed d)) :=
    R.le_trans (R.le_of_eqv (R.eqv_trans (R.eqv_symm (R.abs_of_nonneg' (R.mul_self_nonneg _))) (R.abs_mul_eqv _ _)))
      (rmul_le2 hi hi (R.ofQ_le hE0) (R.abs_nonneg _))
  refine ⟨R.le_trans (R.le_of_eqv (sq _)) (R.le_trans (rmul_le2 hl hl hre0 (R.ofQ_le hm0)) ?_), ?_⟩
  · exact R.le_trans (R.le_of_eqv (RE.eqvQ [(zeta2 s h2).re * (zeta2 s h2).re] (e1 := .var 0)
      (e2 := .add (.var 0) (.const 0)) (by decide +kernel))) (R.add_le_add (R.le_refl _) (R.mul_self_nonneg _))
  · refine R.le_trans (R.add_le_add (rmul_le2 hu hu (R.ofQ_le hp0) hre0) im2) (R.le_of_eqv ?_)
    exact RE.eqv [] (e1 := .add (.mul (.const (1 + Ed d)) (.const (1 + Ed d))) (.mul (.const (Ed d)) (.const (Ed d))))
      (e2 := .const ((1 + Ed d) * (1 + Ed d) + Ed d * Ed d)) fun _ => Q.eqv_refl' _

/-- **Logarithms from rational bounds**: `e^α ≤ A ≤ Y ≤ B ≤ e^β` give `α ≤ log Y ≤ β`. -/
theorem log_enc {Y : R} (hY : R.PosBound Y) {A B α β : Q} (hA : R.Le (R.ofQ A) Y) (hB : R.Le Y (R.ofQ B))
    (ha : R.Le (R.exp (R.ofQ α)) (R.ofQ A)) (hb : R.Le (R.ofQ B) (R.exp (R.ofQ β))) :
    R.Le (R.ofQ α) (R.log Y hY) ∧ R.Le (R.log Y hY) (R.ofQ β) :=
  ⟨R.le_of_exp_le (R.le_trans ha (R.le_trans hA (R.le_of_eqv (R.eqv_symm (R.exp_log Y hY))))),
   R.le_of_exp_le (R.le_trans (R.le_of_eqv (R.exp_log Y hY)) (R.le_trans hB hb))⟩

end C

end TDLean.PureReal
