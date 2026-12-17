/-
  TDLean.Constructive.CxAlphaSer -- **A3 (Selberg): the Dirichlet series of `ζ^{−1/2}`**.

  * `dconv_int`: the Dirichlet product of `Σ A(n)w_a(n)` and `Σ B(n)w_b(n)` (integer coefficients) whose weights
    multiply to a common `W(n)` along `(d+1)(e+1) = n+1` is `Σ (A ⋆ B)(n) W(n)`.
  * For a set `S` of prime indices: `α_S(n) = mulN (restr S aLoc) n / 4^{Ω(n)}` (the coefficients of `ζ^{−1/2}` with
    the primes of `S` removed), `|α_S(n)| ≤ 1`; `F_S(w) = Σ α_S(n) n^{−w}`, `M_S(w) = Σ μ_S(n) n^{−w}`
    (`μ_S = μ` off `S`, `0` on multiples of primes in `S`), and **`F_S(w)² = M_S(w)`** (`alSer_sq`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxMulLoc
import TDLean.Constructive.CxMuSeries
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q TDLean.Factor TDLean.Factor.FactorGraph

set_option linter.unusedSimpArgs false

macro "qeqA" : tactic => `(tactic| (unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, mq, ofInt, invSucc, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring))

namespace Cx

theorem absQle {t : Q} {c : Q} (ht : Q.Le (Q.abs t) c) : R.Le (R.abs (R.ofQ t)) (R.ofQ c) :=
  R.le_of_eqv_of_le (R.eqv_symm (RE.eqv [] (e1 := .abs (.const t)) (e2 := .const (Q.abs t)) fun _ => Q.eqv_refl _))
    (R.ofQ_le ht)

theorem ofQ_mulA (a b : Q) : R.Eqv (R.ofQ (a * b)) (R.ofQ a * R.ofQ b) :=
  RE.eqv [] (e1 := .const (a * b)) (e2 := .mul (.const a) (.const b)) fun _ => Q.eqv_refl _

theorem mul4E' (a b P Q : Cx) : Eqv ((a * P) * (b * Q)) ((a * b) * (P * Q)) :=
  ⟨RE.eqv [(a).re, (a).im, (b).re, (b).im, (P).re, (P).im, (Q).re, (Q).im]
      (e1 := (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.add (.mul (.var 2) (.var 6)) (.neg (.mul (.var 3) (.var 7))))) (.neg (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.add (.mul (.var 2) (.var 7)) (.mul (.var 3) (.var 6)))))))
      (e2 := (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7))))) (.neg (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6)))))))
      fun v => by simp only [RE.ev]; qeqA,
    RE.eqv [(a).re, (a).im, (b).re, (b).im, (P).re, (P).im, (Q).re, (Q).im]
      (e1 := (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.add (.mul (.var 2) (.var 7)) (.mul (.var 3) (.var 6)))) (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.add (.mul (.var 2) (.var 6)) (.neg (.mul (.var 3) (.var 7)))))))
      (e2 := (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6)))) (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7)))))))
      fun v => by simp only [RE.ev]; qeqA⟩

/-! ## Picking the cofactor -/

/-- The `e`-sum picks the cofactor of `d + 1`. -/
theorem esum_pick_dep (G : Nat → Cx) (n d : Nat) :
    Eqv (esum (fun e => cond (decide ((d + 1) * (e + 1) = n + 1)) (G e) (ofR (R.ofQ 0))) (n + 1))
      (cond (decide ((n + 1) % (d + 1) = 0)) (G ((n + 1) / (d + 1) - 1)) (ofR (R.ofQ 0))) := by
  by_cases h : (n + 1) % (d + 1) = 0
  · rw [decide_eq_true h]
    obtain ⟨c, hc⟩ := Nat.dvd_of_mod_eq_zero h
    have hc1 : 1 ≤ c := by
      rcases Nat.eq_zero_or_pos c with h0 | h0
      · rw [h0, Nat.mul_zero] at hc; omega
      · exact h0
    have hcle : c ≤ n + 1 := by
      have : c * 1 ≤ c * (d + 1) := Nat.mul_le_mul_left c (by omega)
      rw [Nat.mul_comm (d + 1)] at hc; omega
    have hq : (n + 1) / (d + 1) = c := by rw [hc]; exact Nat.mul_div_cancel_left c (Nat.succ_pos d)
    rw [hq]
    refine eqv_trans (esum_single (q := c - 1) (n + 1) (by omega) (fun e _ he => ?_)) ?_
    · have hne : ¬ ((d + 1) * (e + 1) = n + 1) := fun he' => he (by
        have h2 : (d + 1) * (e + 1) = (d + 1) * c := by rw [he', hc]
        have := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos d) h2
        omega)
      rw [decide_eq_false hne]; exact eqv_refl _
    · rw [decide_eq_true (by rw [hc, Nat.sub_add_cancel hc1])]; exact eqv_refl _
  · rw [decide_eq_false h]
    refine esum_zero (fun e _ => ?_) (n + 1) (Nat.le_refl _)
    have hne : ¬ ((d + 1) * (e + 1) = n + 1) := fun he => h (Nat.mod_eq_zero_of_dvd ⟨e + 1, he.symm⟩)
    rw [decide_eq_false hne]; exact eqv_refl _

/-- **The Dirichlet product of integer-coefficient series with multiplying weights.** -/
theorem dconv_int (A B : Nat → Int) (wa wb W : Nat → Cx)
    (hw : ∀ d e n, (d + 1) * (e + 1) = n + 1 → Eqv (wa d * wb e) (W n)) (n : Nat) :
    Eqv (dconv (fun d => cxInt (A (d + 1)) * wa d) (fun e => cxInt (B (e + 1)) * wb e) n)
      (cxInt (TDLean.Factor.zsum (fun d => if (n + 1) % d = 0 then A d * B ((n + 1) / d) else 0) (n + 1)) * W n) := by
  have h1 : Eqv (dconv (fun d => cxInt (A (d + 1)) * wa d) (fun e => cxInt (B (e + 1)) * wb e) n)
      (esum (fun d => esum (fun e => cond (decide ((d + 1) * (e + 1) = n + 1))
        (cxInt (A (d + 1) * B (e + 1)) * W n) (ofR (R.ofQ 0))) (n + 1)) (n + 1)) := by
    refine esum_congr (fun d _ => esum_congr (fun e _ => ?_) _ (Nat.le_refl _)) _ (Nat.le_refl _)
    by_cases h : (d + 1) * (e + 1) = n + 1
    · rw [decide_eq_true h]
      show Eqv (cxInt (A (d + 1)) * wa d * (cxInt (B (e + 1)) * wb e)) (cxInt (A (d + 1) * B (e + 1)) * W n)
      refine eqv_trans (mul4E' _ _ _ _) (mul_respects (cxInt_mul _ _) (hw d e n h))
    · rw [decide_eq_false h]; exact eqv_refl _
  have hpick : Eqv (esum (fun d => esum (fun e => cond (decide ((d + 1) * (e + 1) = n + 1))
        (cxInt (A (d + 1) * B (e + 1)) * W n) (ofR (R.ofQ 0))) (n + 1)) (n + 1))
      (esum (fun d => cond (decide ((n + 1) % (d + 1) = 0))
        (cxInt (A (d + 1) * B ((n + 1) / (d + 1) - 1 + 1)) * W n) (ofR (R.ofQ 0))) (n + 1)) :=
    esum_congr (fun d _ => esum_pick_dep (fun e => cxInt (A (d + 1) * B (e + 1)) * W n) n d) _ (Nat.le_refl _)
  let h : Nat → Int := fun d => if (n + 1) % d = 0 then A d * B ((n + 1) / d) else 0
  have h2 : ∀ d, d < n + 1 → Eqv (cond (decide ((n + 1) % (d + 1) = 0))
      (cxInt (A (d + 1) * B ((n + 1) / (d + 1) - 1 + 1)) * W n) (ofR (R.ofQ 0))) (cxInt (h (d + 1)) * W n) := fun d _ => by
    by_cases hd : (n + 1) % (d + 1) = 0
    · rw [decide_eq_true hd]
      show Eqv _ (cxInt (if (n + 1) % (d + 1) = 0 then _ else 0) * W n)
      rw [if_pos hd]
      have hpos : 1 ≤ (n + 1) / (d + 1) := by
        obtain ⟨c, hc⟩ := Nat.dvd_of_mod_eq_zero hd
        rw [hc, Nat.mul_div_cancel_left c (Nat.succ_pos d)]
        rcases Nat.eq_zero_or_pos c with h0 | h0
        · rw [h0, Nat.mul_zero] at hc; omega
        · exact h0
      rw [Nat.sub_add_cancel hpos]; exact eqv_refl _
    · rw [decide_eq_false hd]
      show Eqv _ (cxInt (if (n + 1) % (d + 1) = 0 then _ else 0) * W n)
      rw [if_neg hd]
      exact eqv_symm (eqv_trans (mul_respects cxInt_zero (eqv_refl _)) (zero_mul_eqv _))
  have h3 : Eqv (esum (fun d => cxInt (h (d + 1)) * W n) (n + 1)) (cxInt (TDLean.Factor.zsum h (n + 1)) * W n) :=
    eqv_trans (esum_mul_right (fun d => cxInt (h (d + 1))) (W n) (n + 1)) (mul_respects (esum_cxInt_shift h (n + 1)) (eqv_refl _))
  exact eqv_trans h1 (eqv_trans hpick (eqv_trans (esum_congr h2 _ (Nat.le_refl _)) h3))

/-! ## The coefficients -/

/-- `4^{Ω(n)}`. -/
abbrev F4 (n : Nat) : Int := mulN c4 n

theorem F4_pos (n : Nat) : 0 < F4 n := mulN_pos_of (fun _ k => Int.pow_pos (by decide)) n

/-- `1/4^{Ω(n)}` as a rational. -/
def invF4 (n : Nat) : Q := ⟨1, (F4 n).toNat, by have := F4_pos n; omega⟩

/-- The weight `(n+1)^{−w}/4^{Ω(n+1)}`. -/
abbrev wF4 (w : Cx) (n : Nat) : Cx := ofR (R.ofQ (invF4 (n + 1))) * npow w n

theorem F4_div {d e n : Nat} (h : (d + 1) * (e + 1) = n + 1) : F4 (d + 1) * F4 (e + 1) = F4 (n + 1) := by
  have hd : d + 1 ∣ n + 1 := ⟨e + 1, h.symm⟩
  have hq : (n + 1) / (d + 1) = e + 1 := by rw [← h]; exact Nat.mul_div_cancel_left _ (Nat.succ_pos d)
  have := mulN_div_exp c4 (fun _ => rfl) c4_exp (Nat.succ_pos n) hd
  rwa [hq] at this

theorem invF4_mul {d e n : Nat} (h : (d + 1) * (e + 1) = n + 1) :
    invF4 (d + 1) * invF4 (e + 1) = invF4 (n + 1) := by
  have hF := F4_div h
  have h1 := F4_pos (d + 1); have h2 := F4_pos (e + 1)
  unfold invF4
  show (⟨1 * 1, (F4 (d + 1)).toNat * (F4 (e + 1)).toNat, _⟩ : Q) = _
  congr 1
  rw [← hF]
  have : ((F4 (d + 1)).toNat * (F4 (e + 1)).toNat : Int) = F4 (d + 1) * F4 (e + 1) := by
    push_cast; rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]
  omega

theorem wF4_mul (w : Cx) {d e n : Nat} (h : (d + 1) * (e + 1) = n + 1) : Eqv (wF4 w d * wF4 w e) (wF4 w n) := by
  refine eqv_trans (mul4E' _ _ _ _) (mul_respects ?_ ?_)
  · refine eqv_trans (eqv_symm (ofR_mul' _ _)) ?_
    show Eqv (ofR (R.ofQ (invF4 (d + 1)) * R.ofQ (invF4 (e + 1)))) (ofR (R.ofQ (invF4 (n + 1))))
    rw [← invF4_mul h]
    exact ofR_respects (ofQ_mulA _ _)
  · have hn : d + e + d * e = n := by
      have : (d + 1) * (e + 1) = d * e + d + e + 1 := by iring
      omega
    exact eqv_trans (npow_mul w d e) (by rw [hn]; exact eqv_refl _)

/-! ## The series -/

/-- `4^{Ω(n)} α_S(n)`. -/
abbrev alC (S : Nat → Bool) (n : Nat) : Int := mulN (restr S aLoc) n

/-- `μ_S(n)`. -/
abbrev muS (S : Nat → Bool) (n : Nat) : Int := mulN (restr S cMu) n

theorem restr_aLoc_le (S : Nat → Bool) (i k : Nat) : -c4 i k ≤ restr S aLoc i k ∧ restr S aLoc i k ≤ c4 i k := by
  have hb : bLoc i k ≤ 4 ^ k := by
    unfold bLoc
    by_cases h0 : k = 0
    · rw [if_pos h0, h0]; decide
    · rw [if_neg h0]
      by_cases h1 : k = 1
      · rw [if_pos h1, h1]; decide
      · have e : (if k = 1 then (2 : Int) else 4 ^ k) = 4 ^ k := by rw [if_neg h1]
        exact Int.le_of_eq e
  have h4 : (1 : Int) ≤ 4 ^ k := by have : (0 : Int) < 4 ^ k := Int.pow_pos (by decide); omega
  unfold restr c4
  by_cases hS : S i = true
  · rw [if_pos hS]
    by_cases hk : k = 0
    · rw [if_pos hk]; exact ⟨by omega, h4⟩
    · rw [if_neg hk]
      have h0 : (0 : Int) ≤ 4 ^ k := Int.le_trans (by decide) h4
      exact ⟨by omega, h0⟩
  · rw [if_neg hS]
    have ha := aLoc_le i k
    exact ⟨Int.le_trans (Int.neg_le_neg hb) ha.1, Int.le_trans ha.2 hb⟩

theorem alC_le (S : Nat → Bool) (n : Nat) : ((alC S n).natAbs : Int) ≤ F4 n := mulN_abs_le (restr_aLoc_le S) n

theorem zprod_one : ∀ n, zprod (fun _ => 1) n = 1
  | 0 => rfl
  | n + 1 => by show zprod _ n * 1 = 1; rw [zprod_one n]; rfl

theorem restr_cMu_le (S : Nat → Bool) (i k : Nat) : -1 ≤ restr S cMu i k ∧ restr S cMu i k ≤ 1 := by
  unfold restr cMu
  by_cases hS : S i = true
  · rw [if_pos hS]; by_cases hk : k = 0
    · rw [if_pos hk]; decide
    · rw [if_neg hk]; decide
  · rw [if_neg hS]; by_cases hk : k = 0
    · rw [if_pos hk]; decide
    · rw [if_neg hk]; by_cases hk1 : k = 1
      · rw [if_pos hk1]; decide
      · rw [if_neg hk1]; decide

theorem muS_le (S : Nat → Bool) (n : Nat) : ((muS S n).natAbs : Int) ≤ 1 := by
  have h := mulN_abs_le (c := restr S cMu) (c' := fun _ _ => 1) (restr_cMu_le S) n
  refine Int.le_trans h (Int.le_of_eq ?_)
  exact zprod_one n

theorem norm_cxInt_invF4 {a : Int} {m : Nat} (h : (a.natAbs : Int) ≤ F4 m) :
    R.Le (norm (cxInt a * ofR (R.ofQ (invF4 m)))) (R.ofQ (mq 1)) := by
  have e1 : Eqv (cxInt a * ofR (R.ofQ (invF4 m))) (ofR (R.ofQ (ofInt a * invF4 m))) :=
    eqv_trans (eqv_symm (ofR_mul' (R.ofQ (ofInt a)) (R.ofQ (invF4 m)))) (ofR_respects (R.eqv_symm (ofQ_mulA (ofInt a) (invF4 m))))
  have e2 : R.Eqv (norm (ofR (R.ofQ (ofInt a * invF4 m)))) (R.abs (R.ofQ (ofInt a * invF4 m))) := norm_ofR _
  have hF := F4_pos m
  have hq : Q.Le (Q.abs (ofInt a * invF4 m)) (mq 1) := by
    unfold Q.Le Q.abs invF4 mq ofInt
    simp only [mul_num, mul_den]
    show ((a * 1).natAbs : Int) * 1 ≤ 1 * ((1 * (F4 m).toNat : Nat) : Int)
    rw [Int.mul_one, Int.mul_one, Int.one_mul, Nat.one_mul, Int.toNat_of_nonneg (by omega)]
    exact h
  exact R.le_of_eqv_of_le (norm_respects e1) (R.le_of_eqv_of_le e2 (absQle hq))

/-- The terms `α_S(n+1)(n+1)^{−w}`. -/
abbrev alT (S : Nat → Bool) (w : Cx) (n : Nat) : Cx := cxInt (alC S (n + 1)) * wF4 w n

/-- The terms `μ_S(n+1)(n+1)^{−w}`. -/
abbrev muST (S : Nat → Bool) (w : Cx) (n : Nat) : Cx := cxInt (muS S (n + 1)) * npow w n

theorem alT_dbound (S : Nat → Bool) {j : Nat} {w : Cx} (hw : ZHalf j w) : DBound (alT S w) 2 j := fun n => by
  have e : Eqv (alT S w n) ((cxInt (alC S (n + 1)) * ofR (R.ofQ (invF4 (n + 1)))) * npow w n) := eqv_symm (mul_assoc _ _ _)
  exact R.le_of_eqv_of_le (norm_respects e)
    (R.le_trans (norm_mul_le_of (norm_cxInt_invF4 (alC_le S (n + 1))))
      (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (by unfold Q.Le mq ofInt; decide)) (npow_dbound hw n))
        (R.le_of_eqv (RE.eqv [R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j)) n]
          (e1 := .mul (.const (mq 1)) (.mul (.const (mq 2)) (.var 0))) (e2 := .mul (.const (mq 2)) (.var 0)) fun v => by
            simp only [RE.ev]; qeqA))))

theorem norm_cxInt_le1 {a : Int} (h : (a.natAbs : Int) ≤ 1) : R.Le (norm (cxInt a)) (R.ofQ (mq 1)) := by
  have e2 : R.Eqv (norm (ofR (R.ofQ (ofInt a)))) (R.abs (R.ofQ (ofInt a))) := norm_ofR _
  have hq : Q.Le (Q.abs (ofInt a)) (mq 1) := by
    unfold Q.Le Q.abs mq ofInt; simp only
    show (a.natAbs : Int) * 1 ≤ 1 * 1
    rw [Int.mul_one, Int.mul_one]; exact h
  exact R.le_of_eqv_of_le e2 (absQle hq)

theorem muST_dbound (S : Nat → Bool) {j : Nat} {w : Cx} (hw : ZHalf j w) : DBound (muST S w) 2 j := fun n =>
  R.le_trans (norm_mul_le_of (norm_cxInt_le1 (muS_le S (n + 1))))
    (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (by unfold Q.Le mq ofInt; decide)) (npow_dbound hw n))
      (R.le_of_eqv (RE.eqv [R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j)) n]
        (e1 := .mul (.const (mq 1)) (.mul (.const (mq 2)) (.var 0))) (e2 := .mul (.const (mq 2)) (.var 0)) fun v => by
          simp only [RE.ev]; qeqA)))

/-- **`F_S(w) = Σ α_S(n) n^{−w}`.** -/
def alSer (S : Nat → Bool) {j : Nat} (w : Cx) (hw : ZHalf j w) : Cx := dLim (alT S w) (alT_dbound S hw)

/-- **`M_S(w) = Σ μ_S(n) n^{−w}`.** -/
def muSSer (S : Nat → Bool) {j : Nat} (w : Cx) (hw : ZHalf j w) : Cx := dLim (muST S w) (muST_dbound S hw)

/-- The local data of `α_S ⋆ α_S`. -/
theorem cconv_alS (S : Nat → Bool) (i e : Nat) :
    cconv (restr S aLoc) (restr S aLoc) i e = c4 i e * restr S cMu i e := by
  rw [cconv_restr]
  unfold restr
  by_cases hS : S i = true
  · simp only [hS, if_true]; unfold c4; split
    · rename_i h; rw [h]; rfl
    · rw [Int.mul_zero]
  · simp only [hS]; exact aLoc_sq i e

theorem zsum_alS (S : Nat → Bool) (n : Nat) :
    TDLean.Factor.zsum (fun d => if (n + 1) % d = 0 then alC S d * alC S ((n + 1) / d) else 0) (n + 1) =
      F4 (n + 1) * muS S (n + 1) := by
  have hc : ∀ i, restr S aLoc i 0 = 1 := fun i => by unfold restr aLoc; split <;> rfl
  rw [conv_range _ _ hc hc (Nat.succ_pos n), ← mulN_mul]
  show mulN (cconv (restr S aLoc) (restr S aLoc)) (n + 1) = mulN (fun i k => c4 i k * restr S cMu i k) (n + 1)
  rw [show cconv (restr S aLoc) (restr S aLoc) = fun i k => c4 i k * restr S cMu i k from
    funext fun i => funext fun e => cconv_alS S i e]

theorem cxInt_F4_cancel (m : Int) (n : Nat) : Eqv (cxInt (F4 n * m) * ofR (R.ofQ (invF4 n))) (cxInt m) := by
  have hF := F4_pos n
  refine eqv_trans (eqv_symm (ofR_mul' _ _)) (ofR_respects (R.eqv_trans (R.eqv_symm (ofQ_mulA _ _)) (R.ofQ_eqv ?_)))
  unfold Q.Eqv invF4 ofInt; simp only [mul_num, mul_den]
  show F4 n * m * 1 * ((1 : Nat) : Int) = m * ((1 * (F4 n).toNat : Nat) : Int)
  rw [Nat.one_mul, Int.toNat_of_nonneg (by omega)]; push_cast; iring

/-- **`(α_S ⋆ α_S)(n) = μ_S(n)`** termwise. -/
theorem dconv_alS (S : Nat → Bool) (w : Cx) (n : Nat) : Eqv (dconv (alT S w) (alT S w) n) (muST S w n) := by
  refine eqv_trans (dconv_int (fun m => alC S m) (fun m => alC S m) (wF4 w) (wF4 w) (wF4 w) (fun d e n h => wF4_mul w h) n) ?_
  rw [zsum_alS]
  refine eqv_trans (mul_respects (eqv_refl _) (eqv_refl _)) ?_
  show Eqv (cxInt (F4 (n + 1) * muS S (n + 1)) * (ofR (R.ofQ (invF4 (n + 1))) * npow w n)) (cxInt (muS S (n + 1)) * npow w n)
  exact eqv_trans (eqv_symm (mul_assoc _ _ _)) (mul_respects (cxInt_F4_cancel _ _) (eqv_refl _))

/-- **`F_S(w)² = M_S(w)`.** -/
theorem alSer_sq (S : Nat → Bool) {j : Nat} {w : Cx} (hw : ZHalf j w) :
    Eqv (alSer S w hw * alSer S w hw) (muSSer S w hw) :=
  have hc : DBound (dconv (alT S w) (alT S w)) 2 j := fun n =>
    R.le_of_eqv_of_le (norm_respects (dconv_alS S w n)) (muST_dbound S hw n)
  eqv_trans (dmul_lim (alT_dbound S hw) (alT_dbound S hw) hc) (dLim_congr hc (muST_dbound S hw) (dconv_alS S w))

end Cx

end TDLean.Constructive
