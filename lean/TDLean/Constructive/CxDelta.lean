/-
  TDLean.Constructive.CxDelta -- **The finite-difference operator `Δ′`**.

  On families `Φ : ℤ → ℂ` (think `Φ j = Φ(α + jh)`), `Δ′Φ j = ½Φ(j+1) + ½Φ(j−1) − c·Φ j` with `|c| ≤ 1`.
  Iterates at most double distances (`Cx.dltN_close`) and bounds (`Cx.dltN_bd`), are linear (`Cx.dltN_add`,
  `Cx.dltN_cmul`), and act on geometric families `Φ(j±1) = p^{±}Φ j` by `λ = ½p⁺ + ½p⁻ − c` (`Cx.dltN_eigen`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxHardyLam
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- `Δ′Φ j = ½Φ(j+1) + ½Φ(j−1) − cΦ j`. -/
def dlt (c : Cx) (Φ : Int → Cx) (j : Int) : Cx :=
  ofR (R.ofQ (invSucc 1)) * Φ (j + 1) + ofR (R.ofQ (invSucc 1)) * Φ (j - 1) + -(c * Φ j)

/-- The iterates `Δ′ⁿ`. -/
def dltN (c : Cx) : Nat → (Int → Cx) → (Int → Cx)
  | 0, Φ => Φ
  | n + 1, Φ => dlt c (dltN c n Φ)

theorem dlt_resp (c : Cx) {Φ Ψ : Int → Cx} (h : ∀ j, Eqv (Φ j) (Ψ j)) (j : Int) : Eqv (dlt c Φ j) (dlt c Ψ j) :=
  add_respects (add_respects (mul_respects (eqv_refl _) (h _)) (mul_respects (eqv_refl _) (h _)))
    (neg_respects (mul_respects (eqv_refl _) (h _)))

theorem dltN_resp (c : Cx) : ∀ (n : Nat) {Φ Ψ : Int → Cx}, (∀ j, Eqv (Φ j) (Ψ j)) → ∀ j, Eqv (dltN c n Φ j) (dltN c n Ψ j)
  | 0, _, _, h, j => h j
  | n + 1, _, _, h, j => dlt_resp c (dltN_resp c n h) j

theorem dlt_alg (c a b d a' b' d' : Cx) :
    Eqv ((ofR (R.ofQ (invSucc 1)) * a + ofR (R.ofQ (invSucc 1)) * b + -(c * d)) +
        -(ofR (R.ofQ (invSucc 1)) * a' + ofR (R.ofQ (invSucc 1)) * b' + -(c * d')))
      (ofR (R.ofQ (invSucc 1)) * (a + -a') + ofR (R.ofQ (invSucc 1)) * (b + -b') + -(c * (d + -d'))) :=
  ⟨RE.eqv [a.re, a.im, b.re, b.im, d.re, d.im, a'.re, a'.im, b'.re, b'.im, d'.re, d'.im, c.re, c.im]
      (e1 := .add (.add (.add (.add (.mul (.const (invSucc 1)) (.var 0)) (.neg (.mul (.const 0) (.var 1))))
          (.add (.mul (.const (invSucc 1)) (.var 2)) (.neg (.mul (.const 0) (.var 3)))))
          (.neg (.add (.mul (.var 12) (.var 4)) (.neg (.mul (.var 13) (.var 5))))))
        (.neg (.add (.add (.add (.mul (.const (invSucc 1)) (.var 6)) (.neg (.mul (.const 0) (.var 7))))
          (.add (.mul (.const (invSucc 1)) (.var 8)) (.neg (.mul (.const 0) (.var 9)))))
          (.neg (.add (.mul (.var 12) (.var 10)) (.neg (.mul (.var 13) (.var 11))))))))
      (e2 := .add (.add (.add (.mul (.const (invSucc 1)) (.add (.var 0) (.neg (.var 6)))) (.neg (.mul (.const 0) (.add (.var 1) (.neg (.var 7))))))
          (.add (.mul (.const (invSucc 1)) (.add (.var 2) (.neg (.var 8)))) (.neg (.mul (.const 0) (.add (.var 3) (.neg (.var 9)))))))
        (.neg (.add (.mul (.var 12) (.add (.var 4) (.neg (.var 10)))) (.neg (.mul (.var 13) (.add (.var 5) (.neg (.var 11))))))))
      fun v => by simp only [RE.ev]; qeq,
    RE.eqv [a.re, a.im, b.re, b.im, d.re, d.im, a'.re, a'.im, b'.re, b'.im, d'.re, d'.im, c.re, c.im]
      (e1 := .add (.add (.add (.add (.mul (.const (invSucc 1)) (.var 1)) (.mul (.const 0) (.var 0)))
          (.add (.mul (.const (invSucc 1)) (.var 3)) (.mul (.const 0) (.var 2))))
          (.neg (.add (.mul (.var 12) (.var 5)) (.mul (.var 13) (.var 4)))))
        (.neg (.add (.add (.add (.mul (.const (invSucc 1)) (.var 7)) (.mul (.const 0) (.var 6)))
          (.add (.mul (.const (invSucc 1)) (.var 9)) (.mul (.const 0) (.var 8))))
          (.neg (.add (.mul (.var 12) (.var 11)) (.mul (.var 13) (.var 10)))))))
      (e2 := .add (.add (.add (.mul (.const (invSucc 1)) (.add (.var 1) (.neg (.var 7)))) (.mul (.const 0) (.add (.var 0) (.neg (.var 6)))))
          (.add (.mul (.const (invSucc 1)) (.add (.var 3) (.neg (.var 9)))) (.mul (.const 0) (.add (.var 2) (.neg (.var 8))))))
        (.neg (.add (.mul (.var 12) (.add (.var 5) (.neg (.var 11)))) (.mul (.var 13) (.add (.var 4) (.neg (.var 10)))))))
      fun v => by simp only [RE.ev]; qeq⟩

/-- **`Δ′` at most doubles a uniform bound** on the differences. -/
theorem dlt_close {c : Cx} (hc : R.Le (norm c) (R.ofQ 1)) {Φ Ψ : Int → Cx} {e : R} (j : Int)
    (h1 : R.Le (norm (Φ (j + 1) + -Ψ (j + 1))) e) (h2 : R.Le (norm (Φ (j - 1) + -Ψ (j - 1))) e)
    (h3 : R.Le (norm (Φ j + -Ψ j)) e) : R.Le (norm (dlt c Φ j + -dlt c Ψ j)) (R.ofQ (mq 2) * e) := by
  have hh : R.Le (norm (ofR (R.ofQ (invSucc 1)))) (R.ofQ (invSucc 1)) :=
    R.le_of_eqv (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (R.ofQ_le (invSucc_nonneg 1))))
  refine R.le_of_eqv_of_le (norm_respects (dlt_alg _ _ _ _ _ _ _)) (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add
    (R.le_trans (norm_add_le _ _) (R.add_le_add (R.le_trans (norm_mul_le _ _) (rmul_le2 hh h1 (R.ofQ_le (invSucc_nonneg 1))
      (norm_nonneg _))) (R.le_trans (norm_mul_le _ _) (rmul_le2 hh h2 (R.ofQ_le (invSucc_nonneg 1)) (norm_nonneg _)))))
    (R.le_of_eqv_of_le (norm_neg _) (R.le_trans (norm_mul_le _ _) (rmul_le2 hc h3 (R.ofQ_le (by unfold Q.Le; decide))
      (norm_nonneg _))))) (R.le_of_eqv ?_)))
  exact RE.eqv [e] (e1 := .add (.add (.mul (.const (invSucc 1)) (.var 0)) (.mul (.const (invSucc 1)) (.var 0)))
    (.mul (.const 1) (.var 0))) (e2 := .mul (.const (mq 2)) (.var 0)) fun v => by simp only [RE.ev]; qeq

theorem pow2_eqv (n : Nat) (e : R) : R.Eqv (R.ofQ (mq 2) * (R.ofQ (mq (2 ^ n)) * e)) (R.ofQ (mq (2 ^ (n + 1))) * e) := by
  rw [Nat.pow_succ]; generalize 2 ^ n = P
  exact RE.eqv [e] (e1 := .mul (.const (mq 2)) (.mul (.const (mq P)) (.var 0))) (e2 := .mul (.const (mq (P * 2))) (.var 0))
    fun v => by simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]; push_cast; iring

/-- **`Δ′ⁿ` multiplies distances by at most `2ⁿ`.** -/
theorem dltN_close {c : Cx} (hc : R.Le (norm c) (R.ofQ 1)) : ∀ (n : Nat) (Φ Ψ : Int → Cx) (e : R) (j0 : Int),
    (∀ j : Int, -(n : Int) ≤ j - j0 → j - j0 ≤ n → R.Le (norm (Φ j + -Ψ j)) e) →
    R.Le (norm (dltN c n Φ j0 + -dltN c n Ψ j0)) (R.ofQ (mq (2 ^ n)) * e)
  | 0, Φ, Ψ, e, j0, h => R.le_trans (h j0 (by omega) (by omega)) (R.le_of_eqv (RE.eqv [e] (e1 := .var 0)
      (e2 := .mul (.const (mq (2 ^ 0))) (.var 0)) fun v => by simp only [RE.ev]; qeq))
  | n + 1, Φ, Ψ, e, j0, h => by
    have i1 := dltN_close hc n Φ Ψ e (j0 + 1) (fun j a b => h j (by push_cast at a b ⊢; omega) (by push_cast at a b ⊢; omega))
    have i2 := dltN_close hc n Φ Ψ e (j0 - 1) (fun j a b => h j (by push_cast at a b ⊢; omega) (by push_cast at a b ⊢; omega))
    have i3 := dltN_close hc n Φ Ψ e j0 (fun j a b => h j (by push_cast at a b ⊢; omega) (by push_cast at a b ⊢; omega))
    exact R.le_trans (dlt_close hc j0 i1 i2 i3) (R.le_of_eqv (pow2_eqv n e))

theorem dlt_lin_alg (c a b d a' b' d' : Cx) :
    Eqv (ofR (R.ofQ (invSucc 1)) * (a + a') + ofR (R.ofQ (invSucc 1)) * (b + b') + -(c * (d + d')))
      ((ofR (R.ofQ (invSucc 1)) * a + ofR (R.ofQ (invSucc 1)) * b + -(c * d)) +
        (ofR (R.ofQ (invSucc 1)) * a' + ofR (R.ofQ (invSucc 1)) * b' + -(c * d'))) :=
  ⟨RE.eqv [(a).re, (a).im, (b).re, (b).im, (d).re, (d).im, (a').re, (a').im, (b').re, (b').im, (d').re, (d').im, (c).re, (c).im]
      (e1 := (.add (.add (.add (.mul (.const (invSucc 1)) (.add (.var 0) (.var 6))) (.neg (.mul (.const 0) (.add (.var 1) (.var 7))))) (.add (.mul (.const (invSucc 1)) (.add (.var 2) (.var 8))) (.neg (.mul (.const 0) (.add (.var 3) (.var 9)))))) (.neg (.add (.mul (.var 12) (.add (.var 4) (.var 10))) (.neg (.mul (.var 13) (.add (.var 5) (.var 11))))))))
      (e2 := (.add (.add (.add (.add (.mul (.const (invSucc 1)) (.var 0)) (.neg (.mul (.const 0) (.var 1)))) (.add (.mul (.const (invSucc 1)) (.var 2)) (.neg (.mul (.const 0) (.var 3))))) (.neg (.add (.mul (.var 12) (.var 4)) (.neg (.mul (.var 13) (.var 5)))))) (.add (.add (.add (.mul (.const (invSucc 1)) (.var 6)) (.neg (.mul (.const 0) (.var 7)))) (.add (.mul (.const (invSucc 1)) (.var 8)) (.neg (.mul (.const 0) (.var 9))))) (.neg (.add (.mul (.var 12) (.var 10)) (.neg (.mul (.var 13) (.var 11))))))))
      fun v => by simp only [RE.ev]; qeq,
    RE.eqv [(a).re, (a).im, (b).re, (b).im, (d).re, (d).im, (a').re, (a').im, (b').re, (b').im, (d').re, (d').im, (c).re, (c).im]
      (e1 := (.add (.add (.add (.mul (.const (invSucc 1)) (.add (.var 1) (.var 7))) (.mul (.const 0) (.add (.var 0) (.var 6)))) (.add (.mul (.const (invSucc 1)) (.add (.var 3) (.var 9))) (.mul (.const 0) (.add (.var 2) (.var 8))))) (.neg (.add (.mul (.var 12) (.add (.var 5) (.var 11))) (.mul (.var 13) (.add (.var 4) (.var 10)))))))
      (e2 := (.add (.add (.add (.add (.mul (.const (invSucc 1)) (.var 1)) (.mul (.const 0) (.var 0))) (.add (.mul (.const (invSucc 1)) (.var 3)) (.mul (.const 0) (.var 2)))) (.neg (.add (.mul (.var 12) (.var 5)) (.mul (.var 13) (.var 4))))) (.add (.add (.add (.mul (.const (invSucc 1)) (.var 7)) (.mul (.const 0) (.var 6))) (.add (.mul (.const (invSucc 1)) (.var 9)) (.mul (.const 0) (.var 8)))) (.neg (.add (.mul (.var 12) (.var 11)) (.mul (.var 13) (.var 10)))))))
      fun v => by simp only [RE.ev]; qeq⟩

theorem dltN_add (c : Cx) : ∀ (n : Nat) (Φ Ψ : Int → Cx) (j : Int),
    Eqv (dltN c n (fun i => Φ i + Ψ i) j) (dltN c n Φ j + dltN c n Ψ j)
  | 0, _, _, _ => eqv_refl _
  | n + 1, Φ, Ψ, j => by
    show Eqv (dlt c (dltN c n (fun i => Φ i + Ψ i)) j) (dlt c (dltN c n Φ) j + dlt c (dltN c n Ψ) j)
    exact eqv_trans (dlt_resp c (dltN_add c n Φ Ψ) j) (dlt_lin_alg _ _ _ _ _ _ _)

theorem dlt_cmul_alg (a b d c k : Cx) :
    Eqv (ofR (R.ofQ (invSucc 1)) * (k * a) + ofR (R.ofQ (invSucc 1)) * (k * b) + -(c * (k * d)))
      (k * (ofR (R.ofQ (invSucc 1)) * a + ofR (R.ofQ (invSucc 1)) * b + -(c * d))) :=
  ⟨RE.eqv [(a).re, (a).im, (b).re, (b).im, (d).re, (d).im, (c).re, (c).im, (k).re, (k).im]
      (e1 := (.add (.add (.add (.mul (.const (invSucc 1)) (.add (.mul (.var 8) (.var 0)) (.neg (.mul (.var 9) (.var 1))))) (.neg (.mul (.const 0) (.add (.mul (.var 8) (.var 1)) (.mul (.var 9) (.var 0)))))) (.add (.mul (.const (invSucc 1)) (.add (.mul (.var 8) (.var 2)) (.neg (.mul (.var 9) (.var 3))))) (.neg (.mul (.const 0) (.add (.mul (.var 8) (.var 3)) (.mul (.var 9) (.var 2))))))) (.neg (.add (.mul (.var 6) (.add (.mul (.var 8) (.var 4)) (.neg (.mul (.var 9) (.var 5))))) (.neg (.mul (.var 7) (.add (.mul (.var 8) (.var 5)) (.mul (.var 9) (.var 4)))))))))
      (e2 := (.add (.mul (.var 8) (.add (.add (.add (.mul (.const (invSucc 1)) (.var 0)) (.neg (.mul (.const 0) (.var 1)))) (.add (.mul (.const (invSucc 1)) (.var 2)) (.neg (.mul (.const 0) (.var 3))))) (.neg (.add (.mul (.var 6) (.var 4)) (.neg (.mul (.var 7) (.var 5))))))) (.neg (.mul (.var 9) (.add (.add (.add (.mul (.const (invSucc 1)) (.var 1)) (.mul (.const 0) (.var 0))) (.add (.mul (.const (invSucc 1)) (.var 3)) (.mul (.const 0) (.var 2)))) (.neg (.add (.mul (.var 6) (.var 5)) (.mul (.var 7) (.var 4)))))))))
      fun v => by simp only [RE.ev]; qeq,
    RE.eqv [(a).re, (a).im, (b).re, (b).im, (d).re, (d).im, (c).re, (c).im, (k).re, (k).im]
      (e1 := (.add (.add (.add (.mul (.const (invSucc 1)) (.add (.mul (.var 8) (.var 1)) (.mul (.var 9) (.var 0)))) (.mul (.const 0) (.add (.mul (.var 8) (.var 0)) (.neg (.mul (.var 9) (.var 1)))))) (.add (.mul (.const (invSucc 1)) (.add (.mul (.var 8) (.var 3)) (.mul (.var 9) (.var 2)))) (.mul (.const 0) (.add (.mul (.var 8) (.var 2)) (.neg (.mul (.var 9) (.var 3))))))) (.neg (.add (.mul (.var 6) (.add (.mul (.var 8) (.var 5)) (.mul (.var 9) (.var 4)))) (.mul (.var 7) (.add (.mul (.var 8) (.var 4)) (.neg (.mul (.var 9) (.var 5)))))))))
      (e2 := (.add (.mul (.var 8) (.add (.add (.add (.mul (.const (invSucc 1)) (.var 1)) (.mul (.const 0) (.var 0))) (.add (.mul (.const (invSucc 1)) (.var 3)) (.mul (.const 0) (.var 2)))) (.neg (.add (.mul (.var 6) (.var 5)) (.mul (.var 7) (.var 4)))))) (.mul (.var 9) (.add (.add (.add (.mul (.const (invSucc 1)) (.var 0)) (.neg (.mul (.const 0) (.var 1)))) (.add (.mul (.const (invSucc 1)) (.var 2)) (.neg (.mul (.const 0) (.var 3))))) (.neg (.add (.mul (.var 6) (.var 4)) (.neg (.mul (.var 7) (.var 5)))))))))
      fun v => by simp only [RE.ev]; qeq⟩

theorem dltN_cmul (c k : Cx) : ∀ (n : Nat) (Φ : Int → Cx) (j : Int), Eqv (dltN c n (fun i => k * Φ i) j) (k * dltN c n Φ j)
  | 0, _, _ => eqv_refl _
  | n + 1, Φ, j => by
    show Eqv (dlt c (dltN c n (fun i => k * Φ i)) j) (k * dlt c (dltN c n Φ) j)
    exact eqv_trans (dlt_resp c (dltN_cmul c k n Φ) j) (dlt_cmul_alg _ _ _ _ _)

theorem dlt_zero_alg (c : Cx) :
    Eqv (ofR (R.ofQ (invSucc 1)) * ofR (R.ofQ 0) + ofR (R.ofQ (invSucc 1)) * ofR (R.ofQ 0) + -(c * ofR (R.ofQ 0))) (ofR (R.ofQ 0)) :=
  ⟨RE.eqv [(c).re, (c).im]
      (e1 := (.add (.add (.add (.mul (.const (invSucc 1)) (.const (0))) (.neg (.mul (.const 0) (.const 0)))) (.add (.mul (.const (invSucc 1)) (.const (0))) (.neg (.mul (.const 0) (.const 0))))) (.neg (.add (.mul (.var 0) (.const (0))) (.neg (.mul (.var 1) (.const 0)))))))
      (e2 := (.const (0)))
      fun v => by simp only [RE.ev]; qeq,
    RE.eqv [(c).re, (c).im]
      (e1 := (.add (.add (.add (.mul (.const (invSucc 1)) (.const 0)) (.mul (.const 0) (.const (0)))) (.add (.mul (.const (invSucc 1)) (.const 0)) (.mul (.const 0) (.const (0))))) (.neg (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.const (0)))))))
      (e2 := (.const 0))
      fun v => by simp only [RE.ev]; qeq⟩

theorem dltN_zero (c : Cx) : ∀ (n : Nat) (j : Int), Eqv (dltN c n (fun _ => ofR (R.ofQ 0)) j) (ofR (R.ofQ 0))
  | 0, _ => eqv_refl _
  | n + 1, j => eqv_trans (dlt_resp c (dltN_zero c n) j) (dlt_zero_alg c)

/-- **`|Δ′ⁿΦ| ≤ 2ⁿ e`** from `|Φ| ≤ e` on the `n`-neighbourhood. -/
theorem dltN_bd {c : Cx} (hc : R.Le (norm c) (R.ofQ 1)) (n : Nat) (Φ : Int → Cx) (e : R) (j0 : Int)
    (h : ∀ j : Int, -(n : Int) ≤ j - j0 → j - j0 ≤ n → R.Le (norm (Φ j)) e) :
    R.Le (norm (dltN c n Φ j0)) (R.ofQ (mq (2 ^ n)) * e) := by
  have hz : ∀ x : Cx, Eqv (x + -ofR (R.ofQ 0)) x := fun x => eqv_trans (add_respects (eqv_refl _) neg_zero_eqv) (eqv_symm (add_zero' x))
  have hc' := dltN_close hc n Φ (fun _ => ofR (R.ofQ 0)) e j0 (fun j a b => R.le_of_eqv_of_le (norm_respects (hz _)) (h j a b))
  exact R.le_of_eqv_of_le (norm_respects (eqv_symm (eqv_trans (add_respects (eqv_refl _) (neg_respects (dltN_zero c n j0))) (hz _)))) hc'

theorem dlt_eig_alg (L p q X c : Cx) :
    Eqv (ofR (R.ofQ (invSucc 1)) * (L * (p * X)) + ofR (R.ofQ (invSucc 1)) * (L * (q * X)) + -(c * (L * X)))
      ((L * (ofR (R.ofQ (invSucc 1)) * p + ofR (R.ofQ (invSucc 1)) * q + -c)) * X) :=
  ⟨RE.eqv [(L).re, (L).im, (p).re, (p).im, (q).re, (q).im, (X).re, (X).im, (c).re, (c).im]
      (e1 := (.add (.add (.add (.mul (.const (invSucc 1)) (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 6)) (.neg (.mul (.var 3) (.var 7))))) (.neg (.mul (.var 1) (.add (.mul (.var 2) (.var 7)) (.mul (.var 3) (.var 6))))))) (.neg (.mul (.const 0) (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 7)) (.mul (.var 3) (.var 6)))) (.mul (.var 1) (.add (.mul (.var 2) (.var 6)) (.neg (.mul (.var 3) (.var 7))))))))) (.add (.mul (.const (invSucc 1)) (.add (.mul (.var 0) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7))))) (.neg (.mul (.var 1) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6))))))) (.neg (.mul (.const 0) (.add (.mul (.var 0) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6)))) (.mul (.var 1) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7)))))))))) (.neg (.add (.mul (.var 8) (.add (.mul (.var 0) (.var 6)) (.neg (.mul (.var 1) (.var 7))))) (.neg (.mul (.var 9) (.add (.mul (.var 0) (.var 7)) (.mul (.var 1) (.var 6)))))))))
      (e2 := (.add (.mul (.add (.mul (.var 0) (.add (.add (.add (.mul (.const (invSucc 1)) (.var 2)) (.neg (.mul (.const 0) (.var 3)))) (.add (.mul (.const (invSucc 1)) (.var 4)) (.neg (.mul (.const 0) (.var 5))))) (.neg (.var 8)))) (.neg (.mul (.var 1) (.add (.add (.add (.mul (.const (invSucc 1)) (.var 3)) (.mul (.const 0) (.var 2))) (.add (.mul (.const (invSucc 1)) (.var 5)) (.mul (.const 0) (.var 4)))) (.neg (.var 9)))))) (.var 6)) (.neg (.mul (.add (.mul (.var 0) (.add (.add (.add (.mul (.const (invSucc 1)) (.var 3)) (.mul (.const 0) (.var 2))) (.add (.mul (.const (invSucc 1)) (.var 5)) (.mul (.const 0) (.var 4)))) (.neg (.var 9)))) (.mul (.var 1) (.add (.add (.add (.mul (.const (invSucc 1)) (.var 2)) (.neg (.mul (.const 0) (.var 3)))) (.add (.mul (.const (invSucc 1)) (.var 4)) (.neg (.mul (.const 0) (.var 5))))) (.neg (.var 8))))) (.var 7)))))
      fun v => by simp only [RE.ev]; qeq,
    RE.eqv [(L).re, (L).im, (p).re, (p).im, (q).re, (q).im, (X).re, (X).im, (c).re, (c).im]
      (e1 := (.add (.add (.add (.mul (.const (invSucc 1)) (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 7)) (.mul (.var 3) (.var 6)))) (.mul (.var 1) (.add (.mul (.var 2) (.var 6)) (.neg (.mul (.var 3) (.var 7))))))) (.mul (.const 0) (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 6)) (.neg (.mul (.var 3) (.var 7))))) (.neg (.mul (.var 1) (.add (.mul (.var 2) (.var 7)) (.mul (.var 3) (.var 6)))))))) (.add (.mul (.const (invSucc 1)) (.add (.mul (.var 0) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6)))) (.mul (.var 1) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7))))))) (.mul (.const 0) (.add (.mul (.var 0) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7))))) (.neg (.mul (.var 1) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6))))))))) (.neg (.add (.mul (.var 8) (.add (.mul (.var 0) (.var 7)) (.mul (.var 1) (.var 6)))) (.mul (.var 9) (.add (.mul (.var 0) (.var 6)) (.neg (.mul (.var 1) (.var 7)))))))))
      (e2 := (.add (.mul (.add (.mul (.var 0) (.add (.add (.add (.mul (.const (invSucc 1)) (.var 2)) (.neg (.mul (.const 0) (.var 3)))) (.add (.mul (.const (invSucc 1)) (.var 4)) (.neg (.mul (.const 0) (.var 5))))) (.neg (.var 8)))) (.neg (.mul (.var 1) (.add (.add (.add (.mul (.const (invSucc 1)) (.var 3)) (.mul (.const 0) (.var 2))) (.add (.mul (.const (invSucc 1)) (.var 5)) (.mul (.const 0) (.var 4)))) (.neg (.var 9)))))) (.var 7)) (.mul (.add (.mul (.var 0) (.add (.add (.add (.mul (.const (invSucc 1)) (.var 3)) (.mul (.const 0) (.var 2))) (.add (.mul (.const (invSucc 1)) (.var 5)) (.mul (.const 0) (.var 4)))) (.neg (.var 9)))) (.mul (.var 1) (.add (.add (.add (.mul (.const (invSucc 1)) (.var 2)) (.neg (.mul (.const 0) (.var 3)))) (.add (.mul (.const (invSucc 1)) (.var 4)) (.neg (.mul (.const 0) (.var 5))))) (.neg (.var 8))))) (.var 6))))
      fun v => by simp only [RE.ev]; qeq⟩

/-- **Geometric families are eigenvectors**: `Φ(j+1) = pΦ j`, `Φ(j−1) = qΦ j` give `Δ′ⁿΦ = λⁿΦ`, `λ = ½p + ½q − c`. -/
theorem dltN_eigen (c p q : Cx) (Φ : Int → Cx) (hp : ∀ j, Eqv (Φ (j + 1)) (p * Φ j)) (hq : ∀ j, Eqv (Φ (j - 1)) (q * Φ j)) :
    ∀ (n : Nat) (j : Int), Eqv (dltN c n Φ j)
      (pow (ofR (R.ofQ (invSucc 1)) * p + ofR (R.ofQ (invSucc 1)) * q + -c) n * Φ j)
  | 0, j => eqv_symm (one_mulC _)
  | n + 1, j => by
    show Eqv (dlt c (dltN c n Φ) j) _
    refine eqv_trans (dlt_resp c (dltN_eigen c p q Φ hp hq n) j) ?_
    refine eqv_trans (add_respects (add_respects (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (hp j)))
      (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (hq j)))) (eqv_refl _)) ?_
    exact dlt_eig_alg _ _ _ _ _

/-! ### The families -/

/-- `βⱼ = α + jh`. -/
abbrev bJ (α h : Q) (j : Int) : Q := α + ofInt j * h

theorem bJ_succ (α h : Q) (j : Int) : R.Eqv (R.ofQ (bJ α h (j + 1))) (R.ofQ (bJ α h j) + R.ofQ h) :=
  RE.eqv [] (e1 := .const (bJ α h (j + 1))) (e2 := .add (.const (bJ α h j)) (.const h)) fun v => by
    simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, ofInt]; push_cast; iring

theorem bJ_pred (α h : Q) (j : Int) : R.Eqv (R.ofQ (bJ α h (j - 1))) (R.ofQ (bJ α h j) + -R.ofQ h) :=
  RE.eqv [] (e1 := .const (bJ α h (j - 1))) (e2 := .add (.const (bJ α h j)) (.neg (.const h))) fun v => by
    simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, neg_num, neg_den, ofInt]; push_cast; iring

/-- `cos(h/2)`. -/
abbrev cHf (h : Q) : Cx := ofR (R.cos (R.ofQ (invSucc 1) * R.ofQ h))

theorem cHf_norm (h : Q) : R.Le (norm (cHf h)) (R.ofQ 1) :=
  R.le_of_eqv_of_le (norm_ofR _) (R.abs_cos_le_one _)

/-- `e^{βⱼt}`. -/
abbrev wJ (α h : Q) (t : R) (j : Int) : Cx := eBt (bJ α h j) t

theorem wJ_succ (α h : Q) (t : R) (j : Int) : Eqv (wJ α h t (j + 1)) (exp (ofR (R.ofQ h * t)) * wJ α h t j) :=
  eqv_trans (exp_respects (eqv_trans (ofR_respects' (R.eqv_trans (R.mul_respects (bJ_succ α h j) (R.eqv_refl _))
      (RE.eqv [R.ofQ (bJ α h j), R.ofQ h, t] (e1 := .mul (.add (.var 0) (.var 1)) (.var 2))
        (e2 := .add (.mul (.var 1) (.var 2)) (.mul (.var 0) (.var 2))) fun v => by qring))) (ofR_add _ _))) (exp_add _ _)

theorem wJ_pred (α h : Q) (t : R) (j : Int) : Eqv (wJ α h t (j - 1)) (exp (ofR (-(R.ofQ h * t))) * wJ α h t j) :=
  eqv_trans (exp_respects (eqv_trans (ofR_respects' (R.eqv_trans (R.mul_respects (bJ_pred α h j) (R.eqv_refl _))
      (RE.eqv [R.ofQ (bJ α h j), R.ofQ h, t] (e1 := .mul (.add (.var 0) (.neg (.var 1))) (.var 2))
        (e2 := .add (.neg (.mul (.var 1) (.var 2))) (.mul (.var 0) (.var 2))) fun v => by qring))) (ofR_add _ _))) (exp_add _ _)

/-- `λ_t = cosh(ht) − cos(h/2)`. -/
abbrev lamTh (h : Q) (t : R) : Cx :=
  ofR (R.ofQ (invSucc 1)) * exp (ofR (R.ofQ h * t)) + ofR (R.ofQ (invSucc 1)) * exp (ofR (-(R.ofQ h * t))) + -cHf h

/-- **The weights**: `Δ′ⁿ e^{βⱼt} = (cosh ht − cos(h/2))ⁿ e^{βⱼt}`. -/
theorem dltN_wJ (α h : Q) (t : R) (n : Nat) (j : Int) :
    Eqv (dltN (cHf h) n (wJ α h t) j) (pow (lamTh h t) n * wJ α h t j) :=
  dltN_eigen _ _ _ _ (wJ_succ α h t) (wJ_pred α h t) n j

/-! ### The cosh part is killed -/

theorem q4_shift (x B B' H : R) (hB : R.Eqv B' (B + H)) :
    Eqv (ofR (R.ofQ (invSucc 3)) * ⟨x, B' + B'⟩) (⟨R.ofQ 0, R.ofQ (invSucc 1) * H⟩ + ofR (R.ofQ (invSucc 3)) * ⟨x, B + B⟩) :=
  ⟨RE.eqv [x, B, B'] (e1 := .add (.mul (.const (invSucc 3)) (.var 0)) (.neg (.mul (.const 0) (.add (.var 2) (.var 2)))))
      (e2 := .add (.const 0) (.add (.mul (.const (invSucc 3)) (.var 0)) (.neg (.mul (.const 0) (.add (.var 1) (.var 1))))))
      fun v => by simp only [RE.ev]; qeq,
    R.eqv_trans (R.add_respects (R.mul_respects (R.eqv_refl _) (R.add_respects hB hB)) (R.eqv_refl _))
      (RE.eqv [x, B, H] (e1 := .add (.mul (.const (invSucc 3)) (.add (.add (.var 1) (.var 2)) (.add (.var 1) (.var 2))))
          (.mul (.const 0) (.var 0)))
        (e2 := .add (.mul (.const (invSucc 1)) (.var 2)) (.add (.mul (.const (invSucc 3)) (.add (.var 1) (.var 1)))
          (.mul (.const 0) (.var 0)))) fun v => by simp only [RE.ev]; qeq)⟩

theorem q4n_shift (x B B' H : R) (hB : R.Eqv B' (B + H)) :
    Eqv (ofR (R.ofQ (invSucc 3)) * -(⟨x, B' + B'⟩ : Cx))
      (⟨R.ofQ 0, -(R.ofQ (invSucc 1) * H)⟩ + ofR (R.ofQ (invSucc 3)) * -(⟨x, B + B⟩ : Cx)) :=
  ⟨RE.eqv [x, B, B'] (e1 := .add (.mul (.const (invSucc 3)) (.neg (.var 0))) (.neg (.mul (.const 0) (.neg (.add (.var 2) (.var 2))))))
      (e2 := .add (.const 0) (.add (.mul (.const (invSucc 3)) (.neg (.var 0))) (.neg (.mul (.const 0) (.neg (.add (.var 1) (.var 1)))))))
      fun v => by simp only [RE.ev]; qeq,
    R.eqv_trans (R.add_respects (R.mul_respects (R.eqv_refl _) (R.neg_respects (R.add_respects hB hB))) (R.eqv_refl _))
      (RE.eqv [x, B, H] (e1 := .add (.mul (.const (invSucc 3)) (.neg (.add (.add (.var 1) (.var 2)) (.add (.var 1) (.var 2)))))
          (.mul (.const 0) (.neg (.var 0))))
        (e2 := .add (.neg (.mul (.const (invSucc 1)) (.var 2))) (.add (.mul (.const (invSucc 3)) (.neg (.add (.var 1) (.var 1))))
          (.mul (.const 0) (.neg (.var 0))))) fun v => by simp only [RE.ev]; qeq)⟩

theorem dbl_q (b : Q) : R.Eqv (R.ofQ (b + b)) (R.ofQ b + R.ofQ b) :=
  RE.eqv [] (e1 := .const (b + b)) (e2 := .add (.const b) (.const b)) fun _ => Q.eqv_refl _

theorem pt_dbl (x : R) (b : Q) : Eqv (⟨x, R.ofQ (b + b)⟩ : Cx) ⟨x, R.ofQ b + R.ofQ b⟩ := ⟨R.eqv_refl _, dbl_q b⟩

/-- `e^{(x + 2iβⱼ)/4}`. -/
abbrev cPJ (α h : Q) (x : R) (j : Int) : Cx := eq4 ⟨x, R.ofQ (bJ α h j + bJ α h j)⟩

/-- `e^{−(x + 2iβⱼ)/4}`. -/
abbrev cNJ (α h : Q) (x : R) (j : Int) : Cx := eq4 (-(⟨x, R.ofQ (bJ α h j + bJ α h j)⟩ : Cx))

theorem cPJ_succ (α h : Q) (x : R) (j : Int) :
    Eqv (cPJ α h x (j + 1)) (exp ⟨R.ofQ 0, R.ofQ (invSucc 1) * R.ofQ h⟩ * cPJ α h x j) :=
  eqv_trans (eq4_resp (pt_dbl x _)) (eqv_trans (exp_respects (eqv_trans (q4_shift x _ _ _ (bJ_succ α h j))
    (add_respects (eqv_refl _) (mul_respects (eqv_refl _) (eqv_symm (pt_dbl x (bJ α h j))))))) (exp_add _ _))

theorem cPJ_pred (α h : Q) (x : R) (j : Int) :
    Eqv (cPJ α h x (j - 1)) (exp ⟨R.ofQ 0, R.ofQ (invSucc 1) * -R.ofQ h⟩ * cPJ α h x j) :=
  eqv_trans (eq4_resp (pt_dbl x _)) (eqv_trans (exp_respects (eqv_trans (q4_shift x _ _ _ (bJ_pred α h j))
    (add_respects (eqv_refl _) (mul_respects (eqv_refl _) (eqv_symm (pt_dbl x (bJ α h j))))))) (exp_add _ _))

theorem cNJ_succ (α h : Q) (x : R) (j : Int) :
    Eqv (cNJ α h x (j + 1)) (exp ⟨R.ofQ 0, -(R.ofQ (invSucc 1) * R.ofQ h)⟩ * cNJ α h x j) :=
  eqv_trans (eq4_resp (neg_respects (pt_dbl x _))) (eqv_trans (exp_respects (eqv_trans (q4n_shift x _ _ _ (bJ_succ α h j))
    (add_respects (eqv_refl _) (mul_respects (eqv_refl _) (neg_respects (eqv_symm (pt_dbl x (bJ α h j)))))))) (exp_add _ _))

theorem cNJ_pred (α h : Q) (x : R) (j : Int) :
    Eqv (cNJ α h x (j - 1)) (exp ⟨R.ofQ 0, -(R.ofQ (invSucc 1) * -R.ofQ h)⟩ * cNJ α h x j) :=
  eqv_trans (eq4_resp (neg_respects (pt_dbl x _))) (eqv_trans (exp_respects (eqv_trans (q4n_shift x _ _ _ (bJ_pred α h j))
    (add_respects (eqv_refl _) (mul_respects (eqv_refl _) (neg_respects (eqv_symm (pt_dbl x (bJ α h j)))))))) (exp_add _ _))

/-- **Euler**: `½e^{iw} + ½e^{iw′} − cos w = 0` for `w′ = −w`. -/
theorem euler_kill (w w' : R) (hw : R.Eqv w' (-w)) :
    Eqv (ofR (R.ofQ (invSucc 1)) * exp ⟨R.ofQ 0, w⟩ + ofR (R.ofQ (invSucc 1)) * exp ⟨R.ofQ 0, w'⟩ + -ofR (R.cos w))
      (ofR (R.ofQ 0)) := by
  have c' : R.Eqv (R.cos w') (R.cos w) := R.eqv_trans (R.cos_respects hw) (R.cos_neg w)
  have s' : R.Eqv (R.sin w') (-R.sin w) := R.eqv_trans (R.sin_respects hw) (R.sin_neg w)
  have e0 := R.exp_zero
  change Eqv ⟨_, _⟩ ⟨_, _⟩
  constructor
  · show R.Eqv (R.ofQ (invSucc 1) * (R.exp (R.ofQ 0) * R.cos w) + -(R.ofQ 0 * (R.exp (R.ofQ 0) * R.sin w)) +
      (R.ofQ (invSucc 1) * (R.exp (R.ofQ 0) * R.cos w') + -(R.ofQ 0 * (R.exp (R.ofQ 0) * R.sin w'))) + -R.cos w) (R.ofQ 0)
    refine R.eqv_trans (R.add_respects (R.add_respects (R.add_respects (R.mul_respects (R.eqv_refl _) (R.mul_respects e0 (R.eqv_refl _)))
      (R.eqv_refl _)) (R.add_respects (R.mul_respects (R.eqv_refl _) (R.mul_respects e0 c')) (R.eqv_refl _))) (R.eqv_refl _)) ?_
    exact RE.eqv [R.cos w, R.exp (R.ofQ 0) * R.sin w, R.exp (R.ofQ 0) * R.sin w']
      (e1 := .add (.add (.add (.mul (.const (invSucc 1)) (.mul (.const 1) (.var 0))) (.neg (.mul (.const 0) (.var 1))))
        (.add (.mul (.const (invSucc 1)) (.mul (.const 1) (.var 0))) (.neg (.mul (.const 0) (.var 2))))) (.neg (.var 0)))
      (e2 := .const 0) fun v => by simp only [RE.ev]; qeq
  · show R.Eqv (R.ofQ (invSucc 1) * (R.exp (R.ofQ 0) * R.sin w) + R.ofQ 0 * (R.exp (R.ofQ 0) * R.cos w) +
      (R.ofQ (invSucc 1) * (R.exp (R.ofQ 0) * R.sin w') + R.ofQ 0 * (R.exp (R.ofQ 0) * R.cos w')) + -R.ofQ 0) (R.ofQ 0)
    refine R.eqv_trans (R.add_respects (R.add_respects (R.add_respects (R.mul_respects (R.eqv_refl _) (R.mul_respects e0 (R.eqv_refl _)))
      (R.eqv_refl _)) (R.add_respects (R.mul_respects (R.eqv_refl _) (R.mul_respects e0 s')) (R.eqv_refl _))) (R.eqv_refl _)) ?_
    exact RE.eqv [R.sin w, R.exp (R.ofQ 0) * R.cos w, R.exp (R.ofQ 0) * R.cos w']
      (e1 := .add (.add (.add (.mul (.const (invSucc 1)) (.mul (.const 1) (.var 0))) (.mul (.const 0) (.var 1)))
        (.add (.mul (.const (invSucc 1)) (.mul (.const 1) (.neg (.var 0)))) (.mul (.const 0) (.var 2)))) (.neg (.const 0)))
      (e2 := .const 0) fun v => by simp only [RE.ev]; qeq

theorem czero_mul (z : Cx) : Eqv (ofR (R.ofQ 0) * z) (ofR (R.ofQ 0)) :=
  ⟨RE.eqv [(z).re, (z).im]
      (e1 := (.add (.mul (.const (0)) (.var 0)) (.neg (.mul (.const 0) (.var 1)))))
      (e2 := (.const (0)))
      fun v => by simp only [RE.ev]; qeq,
    RE.eqv [(z).re, (z).im]
      (e1 := (.add (.mul (.const (0)) (.var 1)) (.mul (.const 0) (.var 0))))
      (e2 := (.const 0))
      fun v => by simp only [RE.ev]; qeq⟩

theorem cmul_zero (z : Cx) : Eqv (z * ofR (R.ofQ 0)) (ofR (R.ofQ 0)) :=
  ⟨RE.eqv [(z).re, (z).im]
      (e1 := (.add (.mul (.var 0) (.const (0))) (.neg (.mul (.var 1) (.const 0)))))
      (e2 := (.const (0)))
      fun v => by simp only [RE.ev]; qeq,
    RE.eqv [(z).re, (z).im]
      (e1 := (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.const (0)))))
      (e2 := (.const 0))
      fun v => by simp only [RE.ev]; qeq⟩

theorem pow_succ_zero {l : Cx} (hl : Eqv l (ofR (R.ofQ 0))) (n : Nat) (z : Cx) : Eqv (pow l (n + 1) * z) (ofR (R.ofQ 0)) :=
  eqv_trans (mul_respects (eqv_trans (mul_respects (eqv_refl _) hl) (cmul_zero _)) (eqv_refl _)) (czero_mul _)

/-- **`Δ′ⁿ⁺¹` kills `e^{(x+2iβ)/4}`.** -/
theorem dltN_cPJ (α h : Q) (x : R) (n : Nat) (j : Int) : Eqv (dltN (cHf h) (n + 1) (cPJ α h x) j) (ofR (R.ofQ 0)) := by
  refine eqv_trans (dltN_eigen _ _ _ _ (cPJ_succ α h x) (cPJ_pred α h x) (n + 1) j) (pow_succ_zero ?_ n _)
  exact euler_kill _ _ (RE.eqv [R.ofQ h] (e1 := .mul (.const (invSucc 1)) (.neg (.var 0))) (e2 := .neg (.mul (.const (invSucc 1)) (.var 0)))
    fun v => by simp only [RE.ev]; qeq)

/-- **`Δ′ⁿ⁺¹` kills `e^{−(x+2iβ)/4}`.** -/
theorem dltN_cNJ (α h : Q) (x : R) (n : Nat) (j : Int) : Eqv (dltN (cHf h) (n + 1) (cNJ α h x) j) (ofR (R.ofQ 0)) := by
  refine eqv_trans (dltN_eigen _ _ _ _ (cNJ_succ α h x) (cNJ_pred α h x) (n + 1) j) (pow_succ_zero ?_ n _)
  have hw : R.Eqv (-(R.ofQ (invSucc 1) * -R.ofQ h)) (R.ofQ (invSucc 1) * R.ofQ h) :=
    RE.eqv [R.ofQ h] (e1 := .neg (.mul (.const (invSucc 1)) (.neg (.var 0)))) (e2 := .mul (.const (invSucc 1)) (.var 0))
      fun v => by simp only [RE.ev]; qeq
  have k := euler_kill (R.ofQ (invSucc 1) * R.ofQ h) (-(R.ofQ (invSucc 1) * R.ofQ h)) (R.eqv_refl _)
  refine eqv_trans ?_ k
  refine eqv_trans (add_respects (add_comm' _ _) (eqv_refl _)) (add_respects (add_respects
    (mul_respects (eqv_refl _) (exp_respects ⟨R.eqv_refl _, hw⟩)) (eqv_refl _)) (eqv_refl _))

theorem hdec_alg (P N X : Cx) :
    Eqv (ofR (R.ofQ (invSucc 1)) * (P + N) + -(ofR (R.ofQ (invSucc 1)) * X))
      ((ofR (R.ofQ (invSucc 1)) * P + ofR (R.ofQ (invSucc 1)) * N) + ofR (R.ofQ (-(invSucc 1))) * X) :=
  ⟨RE.eqv [(P).re, (P).im, (N).re, (N).im, (X).re, (X).im]
      (e1 := (.add (.add (.mul (.const (invSucc 1)) (.add (.var 0) (.var 2))) (.neg (.mul (.const 0) (.add (.var 1) (.var 3))))) (.neg (.add (.mul (.const (invSucc 1)) (.var 4)) (.neg (.mul (.const 0) (.var 5)))))))
      (e2 := (.add (.add (.add (.mul (.const (invSucc 1)) (.var 0)) (.neg (.mul (.const 0) (.var 1)))) (.add (.mul (.const (invSucc 1)) (.var 2)) (.neg (.mul (.const 0) (.var 3))))) (.add (.mul (.const (-(invSucc 1))) (.var 4)) (.neg (.mul (.const 0) (.var 5))))))
      fun v => by simp only [RE.ev]; qeq,
    RE.eqv [(P).re, (P).im, (N).re, (N).im, (X).re, (X).im]
      (e1 := (.add (.add (.mul (.const (invSucc 1)) (.add (.var 1) (.var 3))) (.mul (.const 0) (.add (.var 0) (.var 2)))) (.neg (.add (.mul (.const (invSucc 1)) (.var 5)) (.mul (.const 0) (.var 4))))))
      (e2 := (.add (.add (.add (.mul (.const (invSucc 1)) (.var 1)) (.mul (.const 0) (.var 0))) (.add (.mul (.const (invSucc 1)) (.var 3)) (.mul (.const 0) (.var 2)))) (.add (.mul (.const (-(invSucc 1))) (.var 5)) (.mul (.const 0) (.var 4)))))
      fun v => by simp only [RE.ev]; qeq⟩

theorem hfin_alg (X : Cx) :
    Eqv ((ofR (R.ofQ (invSucc 1)) * ofR (R.ofQ 0) + ofR (R.ofQ (invSucc 1)) * ofR (R.ofQ 0)) + ofR (R.ofQ (-(invSucc 1))) * X)
      (ofR (R.ofQ (-(invSucc 1))) * X) :=
  ⟨RE.eqv [(X).re, (X).im]
      (e1 := (.add (.add (.add (.mul (.const (invSucc 1)) (.const (0))) (.neg (.mul (.const 0) (.const 0)))) (.add (.mul (.const (invSucc 1)) (.const (0))) (.neg (.mul (.const 0) (.const 0))))) (.add (.mul (.const (-(invSucc 1))) (.var 0)) (.neg (.mul (.const 0) (.var 1))))))
      (e2 := (.add (.mul (.const (-(invSucc 1))) (.var 0)) (.neg (.mul (.const 0) (.var 1)))))
      fun v => by simp only [RE.ev]; qeq,
    RE.eqv [(X).re, (X).im]
      (e1 := (.add (.add (.add (.mul (.const (invSucc 1)) (.const 0)) (.mul (.const 0) (.const (0)))) (.add (.mul (.const (invSucc 1)) (.const 0)) (.mul (.const 0) (.const (0))))) (.add (.mul (.const (-(invSucc 1))) (.var 1)) (.mul (.const 0) (.var 0)))))
      (e2 := (.add (.mul (.const (-(invSucc 1))) (.var 1)) (.mul (.const 0) (.var 0))))
      fun v => by simp only [RE.ev]; qeq⟩

section HFam
variable (A : Nat) {C0 : Nat} {y0 : Q} (hy0 : Q.Le 0 y0)
  (hcos : ∀ y : R, R.Le (R.ofQ (-y0)) y → R.Le y (R.ofQ y0) → R.Le (R.ofQ (invSucc C0)) (R.cos y))

/-- `H(x + 2iβⱼ)`. -/
abbrev HJ (α h : Q) (x : R) (j : Int) : Cx := HT A hy0 hcos ⟨x, R.ofQ (bJ α h j + bJ α h j)⟩

/-- `E(x + 2iβⱼ)`. -/
abbrev EJ (α h : Q) (x : R) (j : Int) : Cx := ET A hy0 hcos ⟨x, R.ofQ (bJ α h j + bJ α h j)⟩

/-- **`Δ′ⁿ⁺¹H = −½Δ′ⁿ⁺¹E`**: the `cosh(u/4)` part of `H = cosh(u/4) − ½E` is killed. -/
theorem dltN_HJ (α h : Q) (x : R) (n : Nat) (j0 : Int) :
    Eqv (dltN (cHf h) (n + 1) (HJ A hy0 hcos α h x) j0) (ofR (R.ofQ (-(invSucc 1))) * dltN (cHf h) (n + 1) (EJ A hy0 hcos α h x) j0) := by
  have dec : ∀ j, Eqv (HJ A hy0 hcos α h x j) ((ofR (R.ofQ (invSucc 1)) * cPJ α h x j + ofR (R.ofQ (invSucc 1)) * cNJ α h x j) +
      ofR (R.ofQ (-(invSucc 1))) * EJ A hy0 hcos α h x j) := fun j => eqv_trans (ht_alg _ _ _) (hdec_alg _ _ _)
  refine eqv_trans (dltN_resp _ (n + 1) dec j0) ?_
  refine eqv_trans (dltN_add _ (n + 1) _ _ j0) ?_
  refine eqv_trans (add_respects (dltN_add _ (n + 1) _ _ j0) (dltN_cmul _ _ (n + 1) _ j0)) ?_
  refine eqv_trans (add_respects (add_respects (eqv_trans (dltN_cmul _ _ (n + 1) _ j0) (mul_respects (eqv_refl _) (dltN_cPJ α h x n j0)))
    (eqv_trans (dltN_cmul _ _ (n + 1) _ j0) (mul_respects (eqv_refl _) (dltN_cNJ α h x n j0)))) (eqv_refl _)) ?_
  exact hfin_alg _

end HFam

end Cx

end TDLean.Constructive
