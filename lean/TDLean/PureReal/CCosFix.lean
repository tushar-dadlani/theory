/-
  TDLean.PureReal.CCosFix -- **H111: a fixed-point evaluator for `cos`, with no axioms at all** (the parts of
  `TDLean.Constructive.CxCosFix` the RH chain uses): the even partial sums `cosT q K = Σ_{k≤K} (−1)ᵏ q^{2k}/(2k)!`
  (`C.cosT`, the tower's `tys cosC q (2K)`) are bracketed in one pass by rounded terms and sums (`C.cpStep`,
  `C.cpStep_spec`), and with the tower's enclosure `R.cos_encl` this gives certified bounds
  **`C.cos_lo_step`**, **`C.cos_hi_step`** of `cos q` for `0 ≤ q ≤ M`, `K ≥ 2M`.
  Changed from the original: the sign of the next term is read from the coefficient `cosC (2(k+1))` (`= ±1`,
  `C.cs_ev`) instead of from `(k+1) % 2`, so no lemma about `Nat.mod` is needed; the generic `Series` enclosure
  `R.ofSeries_ofQ_closeM` is replaced by `R.cos_encl` and `tm_anti` (`C.cos_tail_le`); the two-pass `cosLo`, `cosHi`
  are not needed.

  Guards: `TDLean/Audit/PureRealWave151.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CExpFix

set_option Elab.async false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

/-! ## The even coefficients -/

/-- `cos` coefficients at even degree are `±1`, at odd degree `0`. -/
theorem cs_ev : ∀ k, (Q.Eqv (cs (2 * k)).1 1 ∨ Q.Eqv (cs (2 * k)).1 (-1)) ∧ Q.Eqv (cs (2 * k)).2 0
  | 0 => ⟨Or.inl (show Q.Eqv 1 1 by decide), show Q.Eqv 0 0 by decide⟩
  | k + 1 => by
    obtain ⟨h1, h2⟩ := cs_ev k
    have e1 : (cs (2 * (k + 1))).1 = -(cs (2 * k)).1 := rfl
    have e2 : (cs (2 * (k + 1))).2 = -(cs (2 * k)).2 := rfl
    refine ⟨?_, ?_⟩
    · rw [e1]
      cases h1 with
      | inl h => exact Or.inr (Q.neg_respects h)
      | inr h => exact Or.inl (Q.eqv_trans' (Q.neg_respects h) (show Q.Eqv (-(-1)) 1 by decide))
    · rw [e2]; exact Q.eqv_trans' (Q.neg_respects h2) (show Q.Eqv (-0) 0 by decide)

theorem cosC_odd (k : Nat) : Q.Eqv (cosC (2 * k + 1)) 0 :=
  Q.eqv_trans' (Q.neg_respects (cs_ev k).2) (show Q.Eqv (-0) 0 by decide)

/-- The even partial sum `Σ_{k≤K} (−1)ᵏ q^{2k}/(2k)!`. -/
abbrev cosT (q : Q) (K : Nat) : Q := tys cosC q (2 * K)

theorem tys_step (q : Q) (k : Nat) : tys cosC q (2 * (k + 1)) =
    tys cosC q (2 * k) + cosC (2 * k + 1) * tm q (2 * k + 1) + cosC (2 * (k + 1)) * tm q (2 * (k + 1)) := rfl

theorem tm_two (q : Q) (k : Nat) : tm q (2 * (k + 1)) = tm q (2 * k) * q * invSucc (2 * k) * q * invSucc (2 * k + 1) := rfl

theorem eq_plus {c1 c2 T t1 t2 : Q} (h1 : Q.Eqv c1 0) (h2 : Q.Eqv c2 1) : Q.Eqv (T + c1 * t1 + c2 * t2) (T + t2) :=
  Q.eqv_trans' (Q.add_respects (Q.add_respects (Q.eqv_refl' T) (Q.mul_respects h1 (Q.eqv_refl' t1)))
    (Q.mul_respects h2 (Q.eqv_refl' t2))) (show Q.Eqv (T + 0 * t1 + 1 * t2) (T + t2) by pring)

theorem eq_minus {c1 c2 T t1 t2 : Q} (h1 : Q.Eqv c1 0) (h2 : Q.Eqv c2 (-1)) : Q.Eqv (T + c1 * t1 + c2 * t2) (T + -t2) :=
  Q.eqv_trans' (Q.add_respects (Q.add_respects (Q.eqv_refl' T) (Q.mul_respects h1 (Q.eqv_refl' t1)))
    (Q.mul_respects h2 (Q.eqv_refl' t2))) (show Q.Eqv (T + 0 * t1 + -1 * t2) (T + -t2) by pring)

/-! ## Single-pass `cos` -/

/-- The next rounded-down term (degree `2k → 2k+2`). -/
def cpTl (P : Nat) (q : Q) (k : Nat) (st : (Q × Q) × (Q × Q)) : Q :=
  rdn P (rdn P (st.1.1 * q * invSucc (2 * k)) * q * invSucc (2 * k + 1))
/-- The next rounded-up term. -/
def cpTh (P : Nat) (q : Q) (k : Nat) (st : (Q × Q) × (Q × Q)) : Q :=
  rup P (rup P (st.1.2 * q * invSucc (2 * k)) * q * invSucc (2 * k + 1))

/-- Add or subtract the new terms according to the sign of the coefficient. -/
def cpPick (P k : Nat) (tl th : Q) (st : (Q × Q) × (Q × Q)) : (Q × Q) × (Q × Q) :=
  if Q.Le 0 (cosC (2 * (k + 1))) then ((tl, th), (rdn P (st.2.1 + tl), rup P (st.2.2 + th)))
  else ((tl, th), (rdn P (st.2.1 + -th), rup P (st.2.2 + -tl)))

theorem cpPick_pos {P k : Nat} {tl th : Q} {st : (Q × Q) × (Q × Q)} (h : Q.Le 0 (cosC (2 * (k + 1)))) :
    cpPick P k tl th st = ((tl, th), (rdn P (st.2.1 + tl), rup P (st.2.2 + th))) := by
  unfold cpPick; rw [if_pos h]

theorem cpPick_neg {P k : Nat} {tl th : Q} {st : (Q × Q) × (Q × Q)} (h : ¬ Q.Le 0 (cosC (2 * (k + 1)))) :
    cpPick P k tl th st = ((tl, th), (rdn P (st.2.1 + -th), rup P (st.2.2 + -tl))) := by
  unfold cpPick; rw [if_neg h]

/-- One step of the rounded alternating sum: terms of degree `2k → 2k+2`, sums of index `k → k+1`. -/
def cpStepF (P : Nat) (q : Q) (k : Nat) (st : (Q × Q) × (Q × Q)) : (Q × Q) × (Q × Q) :=
  cpPick P k (cpTl P q k st) (cpTh P q k st) st

def cpStep (P : Nat) (q : Q) : Nat → (Q × Q) × (Q × Q)
  | 0 => ((1, 1), (1, 1))
  | k + 1 => cpStepF P q k (cpStep P q k)

theorem cpStep_succ (P : Nat) (q : Q) (k : Nat) :
    cpStep P q (k + 1) = cpPick P k (cpTl P q k (cpStep P q k)) (cpTh P q k (cpStep P q k)) (cpStep P q k) := rfl

theorem cpStep_spec (P : Nat) {q : Q} (hq : Q.Le 0 q) (k : Nat) :
    (Q.Le 0 (cpStep P q k).1.1 ∧ Q.Le (cpStep P q k).1.1 (tm q (2 * k)) ∧ Q.Le (tm q (2 * k)) (cpStep P q k).1.2) ∧
      Q.Le (cpStep P q k).2.1 (cosT q k) ∧ Q.Le (cosT q k) (cpStep P q k).2.2 := by
  induction k with
  | zero => exact ⟨⟨Q.one_nonneg, Q.le_refl _, Q.le_refl _⟩, Q.le_refl _, Q.le_refl _⟩
  | succ k ih =>
    rw [cpStep_succ]
    generalize cpStep P q k = A at ih ⊢
    obtain ⟨⟨h0, h1, h2⟩, h3, h4⟩ := ih
    have c1 := Q.invSucc_nonneg (2 * k)
    have c2 := Q.invSucc_nonneg (2 * k + 1)
    have a0 := rdn_nonneg P (Q.mul_nonneg (Q.mul_nonneg h0 hq) c1)
    have a1 := Q.le_trans (rdn_le P (A.1.1 * q * invSucc (2 * k))) (mul3_leQ h0 h1 hq c1)
    have tl0 : Q.Le 0 (cpTl P q k A) := rdn_nonneg P (Q.mul_nonneg (Q.mul_nonneg a0 hq) c2)
    have tl1 : Q.Le (cpTl P q k A) (tm q (2 * (k + 1))) := by
      rw [tm_two]
      exact Q.le_trans (rdn_le P (rdn P (A.1.1 * q * invSucc (2 * k)) * q * invSucc (2 * k + 1))) (mul3_leQ a0 a1 hq c2)
    have b1 := Q.le_trans (mul3_leQ (tm_nonneg' hq _) h2 hq c1) (rup_ge P (A.1.2 * q * invSucc (2 * k)))
    have th1 : Q.Le (tm q (2 * (k + 1))) (cpTh P q k A) := by
      rw [tm_two]
      exact Q.le_trans (mul3_leQ (Q.mul_nonneg (Q.mul_nonneg (tm_nonneg' hq _) hq) c1) b1 hq c2)
        (rup_ge P (rup P (A.1.2 * q * invSucc (2 * k)) * q * invSucc (2 * k + 1)))
    have hev := (cs_ev (k + 1)).1
    have hodd := cosC_odd k
    show (Q.Le 0 (cpPick P k (cpTl P q k A) (cpTh P q k A) A).1.1 ∧
        Q.Le (cpPick P k (cpTl P q k A) (cpTh P q k A) A).1.1 (tm q (2 * (k + 1))) ∧
        Q.Le (tm q (2 * (k + 1))) (cpPick P k (cpTl P q k A) (cpTh P q k A) A).1.2) ∧
      Q.Le (cpPick P k (cpTl P q k A) (cpTh P q k A) A).2.1 (tys cosC q (2 * (k + 1))) ∧
      Q.Le (tys cosC q (2 * (k + 1))) (cpPick P k (cpTl P q k A) (cpTh P q k A) A).2.2
    rw [tys_step]
    match Q.decLe 0 (cosC (2 * (k + 1))) with
    | isTrue h =>
      have hc : Q.Eqv (cosC (2 * (k + 1))) 1 := by
        cases hev with
        | inl e => exact e
        | inr e => exact absurd (Q.le_of_le_of_eqv h e) (show ¬ Q.Le 0 (-1) by decide)
      have e := eq_plus (T := tys cosC q (2 * k)) (t1 := tm q (2 * k + 1)) (t2 := tm q (2 * (k + 1))) hodd hc
      rw [cpPick_pos h]
      exact ⟨⟨tl0, tl1, th1⟩,
        Q.le_trans (rdn_le P (A.2.1 + cpTl P q k A)) (Q.le_of_le_of_eqv (Q.add_le_add h3 tl1) (Q.eqv_symm' e)),
        Q.le_trans (Q.le_of_eqv e) (Q.le_trans (Q.add_le_add h4 th1) (rup_ge P (A.2.2 + cpTh P q k A)))⟩
    | isFalse h =>
      have hc : Q.Eqv (cosC (2 * (k + 1))) (-1) := by
        cases hev with
        | inl e => exact absurd (Q.le_of_le_of_eqv (show Q.Le 0 1 by decide) (Q.eqv_symm' e)) h
        | inr e => exact e
      have e := eq_minus (T := tys cosC q (2 * k)) (t1 := tm q (2 * k + 1)) (t2 := tm q (2 * (k + 1))) hodd hc
      rw [cpPick_neg h]
      exact ⟨⟨tl0, tl1, th1⟩,
        Q.le_trans (rdn_le P (A.2.1 + -cpTh P q k A)) (Q.le_of_le_of_eqv (Q.add_le_add h3 (Q.neg_le_neg' th1)) (Q.eqv_symm' e)),
        Q.le_trans (Q.le_of_eqv e) (Q.le_trans (Q.add_le_add h4 (Q.neg_le_neg' tl1)) (rup_ge P (A.2.2 + -cpTl P q k A)))⟩

/-! ## Enclosures of `cos` -/

theorem cos_tail_le {M K : Nat} (hK : 2 * M ≤ K) : Q.Le (tm (qn M) (2 * K)) (tm (qn M) K) := by
  have e : 2 * K = K + K := by nring
  rw [e]; exact tm_anti hK K

theorem two_le_twoK {M K : Nat} (hK : 2 * M ≤ K) : 2 * M ≤ 2 * K :=
  Nat.le_trans hK (le_of_eq_add (c := K) (by nring))

/-- **`cos q ≥ Σlo − M^K/K!`**, single pass, for `0 ≤ q`, `|q| ≤ M`, `K ≥ 2M`. -/
theorem cos_lo_step {q : Q} (hq : Q.Le 0 q) {M : Nat} (hM : Q.Le (Q.abs q) (qn M)) (P : Nat) {K : Nat} (hK : 2 * M ≤ K) :
    R.Le (R.ofQ ((cpStep P q K).2.1 + -(tm (qn M) K))) (R.cos (R.ofQ q)) :=
  R.le_trans (R.ofQ_le (Q.add_le_add (cpStep_spec P hq K).2.1 (Q.neg_le_neg' (cos_tail_le hK))))
    (R.ge_of_encl (R.cos_encl hM (two_le_twoK hK)))

/-- **`cos q ≤ Σhi + M^K/K!`**, single pass. -/
theorem cos_hi_step {q : Q} (hq : Q.Le 0 q) {M : Nat} (hM : Q.Le (Q.abs q) (qn M)) (P : Nat) {K : Nat} (hK : 2 * M ≤ K) :
    R.Le (R.cos (R.ofQ q)) (R.ofQ ((cpStep P q K).2.2 + tm (qn M) K)) :=
  R.le_trans (R.le_of_encl (R.cos_encl hM (two_le_twoK hK)))
    (R.ofQ_le (Q.add_le_add (cpStep_spec P hq K).2.2 (cos_tail_le hK)))

/-- A smoke test in the kernel: `cos 1 ≥ 0.54` from 12 rounded steps at `2^{-40}`. -/
theorem cos1_check : Q.Le (Q.frac (Z.ofNat 54) 99) ((cpStep 40 1 12).2.1 + -(tm (qn 1) 12)) := by decide +kernel

end C

end TDLean.PureReal
