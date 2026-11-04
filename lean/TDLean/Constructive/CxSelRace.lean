/-
  TDLean.Constructive.CxSelRace -- **H3 (Selberg): the race algebra** (W702).

  `selberg_cond` (W561) ends in
  `2νλ(H·Low) − ν(Λ′λ² + P) − 2νλ(Λ′τ) − λ(H·Q₂) ≤ R`, `H = m′+1`, `Λ′ = m′+L+1`, `R = λν²Hδ(m′+2)ℓ`.
  With bounds `Lo ≤ Low`, `P ≤ P_b`, `τ ≤ τ_b`, `Q₂ ≤ Q_b` and four balance conditions
  `λΛ′ ≤ ¼·Lo·H`, `P_b ≤ ¼·λH·Lo` (Selberg's condition on `h = a/log X`), `Λ′τ_b ≤ ⅛·H·Lo`, `Q_b ≤ ½·ν·Lo`,
  every negative term is at most a fixed fraction of the main one, and **`¾·νλ·H·Lo ≤ R`** (`race_abs`). After
  dividing by `λνH`: `¾·Lo ≤ νδ(m′+2)ℓ`, the count of zeros (`race_count`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxSelSums

namespace TDLean.Constructive

open Q

namespace Cx

/-- **The race**: the left side of `selberg_cond` is at least `¾·νλ·H·Lo` under the four balance conditions. -/
theorem race_abs {a b Hh Lm Low Lo Pt Pb τ τb Q2 Qb Rr : R}
    (ha : R.Le (R.ofQ 0) a) (hb : R.Le (R.ofQ 0) b) (hH : R.Le (R.ofQ 0) Hh) (hL : R.Le (R.ofQ 0) Lm)
    (hLo : R.Le Lo Low) (hP : R.Le Pt Pb) (hτ : R.Le τ τb) (hQ : R.Le Q2 Qb)
    (h1 : R.Le (b * Lm) (R.ofQ (invSucc 3) * (Lo * Hh))) (h2 : R.Le Pb (R.ofQ (invSucc 3) * (b * (Hh * Lo))))
    (h3 : R.Le (Lm * τb) (R.ofQ (invSucc 7) * (Hh * Lo))) (h4 : R.Le Qb (R.ofQ (invSucc 1) * (a * Lo)))
    (hc : R.Le (R.ofQ 2 * a * b * (Hh * Low) + -(a * (Lm * (b * b) + Pt)) + -(R.ofQ 2 * a * b * (Lm * τ)) +
      -(b * (Hh * Q2))) Rr) :
    R.Le (R.ofQ ⟨3, 4, by decide⟩ * (a * (b * (Hh * Lo)))) Rr := by
  have hab : R.Le (R.ofQ 0) (R.ofQ 2 * a * b) :=
    R.mul_nonneg (R.mul_nonneg (R.ofQ_le (by unfold Q.Le; decide : Q.Le 0 2)) ha) hb
  -- the main term
  have t1 : R.Le (R.ofQ 2 * a * b * (Hh * Lo)) (R.ofQ 2 * a * b * (Hh * Low)) :=
    R.mul_le_mul_left' hab (R.mul_le_mul_left' hH hLo)
  -- `Λ′λ² + P ≤ λ·¼LoH + ¼λHLo`
  have t2a : R.Le (Lm * (b * b)) (b * (R.ofQ (invSucc 3) * (Lo * Hh))) :=
    R.le_trans (R.le_of_eqv (RE.eqv [Lm, b] (e1 := .mul (.var 0) (.mul (.var 1) (.var 1)))
      (e2 := .mul (.var 1) (.mul (.var 1) (.var 0))) fun v => by qringc)) (R.mul_le_mul_left' hb h1)
  have t2 : R.Le (a * (Lm * (b * b) + Pt)) (a * (b * (R.ofQ (invSucc 3) * (Lo * Hh)) + R.ofQ (invSucc 3) * (b * (Hh * Lo)))) :=
    R.mul_le_mul_left' ha (R.add_le_add t2a (R.le_trans hP h2))
  -- `2νλΛ′τ ≤ 2νλ·⅛HLo`
  have t3 : R.Le (R.ofQ 2 * a * b * (Lm * τ)) (R.ofQ 2 * a * b * (R.ofQ (invSucc 7) * (Hh * Lo))) :=
    R.mul_le_mul_left' hab (R.le_trans (R.mul_le_mul_left' hL hτ) h3)
  -- `λHQ₂ ≤ λH·½νLo`
  have t4 : R.Le (b * (Hh * Q2)) (b * (Hh * (R.ofQ (invSucc 1) * (a * Lo)))) :=
    R.mul_le_mul_left' hb (R.mul_le_mul_left' hH (R.le_trans hQ h4))
  have hsum := R.add_le_add (R.add_le_add (R.add_le_add t1 (R.neg_le_neg t2)) (R.neg_le_neg t3)) (R.neg_le_neg t4)
  refine R.le_trans (R.le_of_eqv ?_) (R.le_trans hsum hc)
  exact RE.eqv [a, b, Hh, Lo]
    (e1 := .mul (.const ⟨3, 4, by decide⟩) (.mul (.var 0) (.mul (.var 1) (.mul (.var 2) (.var 3)))))
    (e2 := .add (.add (.add (.mul (.mul (.mul (.const 2) (.var 0)) (.var 1)) (.mul (.var 2) (.var 3)))
      (.neg (.mul (.var 0) (.add (.mul (.var 1) (.mul (.const (invSucc 3)) (.mul (.var 3) (.var 2))))
        (.mul (.const (invSucc 3)) (.mul (.var 1) (.mul (.var 2) (.var 3))))))))
      (.neg (.mul (.mul (.mul (.const 2) (.var 0)) (.var 1)) (.mul (.const (invSucc 7)) (.mul (.var 2) (.var 3))))))
      (.neg (.mul (.var 1) (.mul (.var 2) (.mul (.const (invSucc 1)) (.mul (.var 0) (.var 3)))))))
    fun v => by qrpr

/-- **The count**: dividing `¾·νλH·Lo ≤ λ(ν²·HD)·K` (`HD = H·δ`) by `νλH ≥ 1/(c+1)` gives `¾·Lo ≤ ν·(δ·K)`. -/
theorem race_count {a b Hh Lo HD D K : R} {c : Nat} (hX : R.Le (R.ofQ (invSucc c)) (a * (b * Hh)))
    (hHD : R.Eqv HD (Hh * D))
    (h : R.Le (R.ofQ ⟨3, 4, by decide⟩ * (a * (b * (Hh * Lo)))) (b * (a * a * HD) * K)) :
    R.Le (R.ofQ ⟨3, 4, by decide⟩ * Lo) (a * (D * K)) := by
  refine R.le_cancel hX (R.le_trans (R.le_of_eqv ?_) (R.le_trans h (R.le_of_eqv ?_)))
  · exact RE.eqv [a, b, Hh, Lo] (e1 := .mul (.mul (.var 0) (.mul (.var 1) (.var 2))) (.mul (.const ⟨3, 4, by decide⟩) (.var 3)))
      (e2 := .mul (.const ⟨3, 4, by decide⟩) (.mul (.var 0) (.mul (.var 1) (.mul (.var 2) (.var 3))))) fun v => by qringc
  · refine R.eqv_trans (R.mul_respects (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _) hHD)) (R.eqv_refl _)) ?_
    exact RE.eqv [a, b, Hh, D, K] (e1 := .mul (.mul (.var 1) (.mul (.mul (.var 0) (.var 0)) (.mul (.var 2) (.var 3)))) (.var 4))
      (e2 := .mul (.mul (.var 0) (.mul (.var 1) (.var 2))) (.mul (.var 0) (.mul (.var 3) (.var 4)))) fun v => by qringc

end Cx

end TDLean.Constructive
