/-
  TDLean.Constructive.CxMertensHolo -- **`V(s) = Σ M(n+1)Δₙ(s)` is holomorphic** under a Mertens bound.

  On `MDom σ₀ j j' S = {σ₀ + 1/(j'+1) + 1/(2j+1) ≤ Re s, ‖s‖ ≤ S}`, the terms `M(n+1)Δₙ(s)`, their derivatives
  `M(n+1)Δₙ'(s)` and their second-order remainders carry `(n+1)^{σ₀}·(n+1)^{−Re s}(n+1)^{1/(2j+1)}/(n+1)
  ≤ (n+1)^{−1−1/(j'+1)}` (`Cx.mertens_conv`), so `Cx.series_hasDeriv` applies:
  * **`Cx.mSer_hasDeriv`**: `V` has the derivative `V' = Σ M(n+1)Δₙ'(s)` on `MDom`, with an explicit modulus.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxDeltaRem
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

namespace Cx

/-- The domain `Re s ≥ σ₀ + 1/(j'+1) + 1/(2j+1)`, `‖s‖ ≤ S`. -/
abbrev MDom (σ0 : R) (j j' S : Nat) (s : Cx) : Prop :=
  R.Le (σ0 + R.ofQ (invSucc j') + R.ofQ (invSucc (2 * j + 1))) s.re ∧ R.Le (norm s) (R.ofQ (mq S))

/-- `(n+1)^{σ₀}·(n+1)^{−σ}(n+1)^{ε}/(n+1) ≤ (n+1)^{−1−1/(j'+1)}` for `σ ≥ σ₀ + 1/(j'+1) + ε`. -/
theorem mertens_conv {σ0 σ : R} {j j' : Nat} (hσ : R.Le (σ0 + R.ofQ (invSucc j') + R.ofQ (invSucc (2 * j + 1))) σ) (n : Nat) :
    R.Le (R.rpowNeg (-σ0) n * (R.exp (-(σ * R.lnat n)) * R.exp (R.ofQ (invSucc (2 * j + 1)) * R.lnat n) * R.ofQ (invSucc n)))
      (R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j')) n) := by
  have hL := R.lnat_nonneg n
  have e : R.Eqv (R.rpowNeg (-σ0) n * (R.exp (-(σ * R.lnat n)) * R.exp (R.ofQ (invSucc (2 * j + 1)) * R.lnat n) * R.ofQ (invSucc n)))
      (R.exp (-((-σ0) * R.lnat n) + (-(σ * R.lnat n) + R.ofQ (invSucc (2 * j + 1)) * R.lnat n + -R.lnat n))) := by
    refine R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.eqv_symm (R.exp_add _ _)) (R.eqv_symm (R.exp_neg_lnat n))))
      (R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.eqv_symm (R.exp_add _ _))) (R.eqv_symm (R.exp_add _ _)))
  refine R.le_trans (R.le_of_eqv e) (R.exp_mono ?_)
  have h1 := R.mul_le_mul_nonneg hσ hL
  have E1 : R.Eqv (-((-σ0) * R.lnat n) + (-(σ * R.lnat n) + R.ofQ (invSucc (2 * j + 1)) * R.lnat n + -R.lnat n))
      (-(σ * R.lnat n) + (σ0 * R.lnat n + R.ofQ (invSucc (2 * j + 1)) * R.lnat n + -R.lnat n)) :=
    RE.eqv [σ0, σ, R.lnat n] (e1 := .add (.neg (.mul (.neg (.var 0)) (.var 2))) (.add (.add (.neg (.mul (.var 1) (.var 2)))
        (.mul (.const (invSucc (2 * j + 1))) (.var 2))) (.neg (.var 2))))
      (e2 := .add (.neg (.mul (.var 1) (.var 2))) (.add (.add (.mul (.var 0) (.var 2)) (.mul (.const (invSucc (2 * j + 1))) (.var 2)))
        (.neg (.var 2)))) fun v => by qringc
  have E2 : R.Eqv (-((σ0 + R.ofQ (invSucc j') + R.ofQ (invSucc (2 * j + 1))) * R.lnat n) +
      (σ0 * R.lnat n + R.ofQ (invSucc (2 * j + 1)) * R.lnat n + -R.lnat n)) (-((R.ofQ 1 + R.ofQ (invSucc j')) * R.lnat n)) :=
    RE.eqv [σ0, R.lnat n] (e1 := .add (.neg (.mul (.add (.add (.var 0) (.const (invSucc j'))) (.const (invSucc (2 * j + 1)))) (.var 1)))
        (.add (.add (.mul (.var 0) (.var 1)) (.mul (.const (invSucc (2 * j + 1))) (.var 1))) (.neg (.var 1))))
      (e2 := .neg (.mul (.add (.const 1) (.const (invSucc j'))) (.var 1))) fun v => by qringc
  exact R.le_trans (R.le_of_eqv E1) (R.le_trans (R.add_le_add (R.neg_le_neg h1) (R.le_refl _)) (R.le_of_eqv E2))

theorem cfac_alg (c a1 a d h : Cx) : Eqv (c * a1 + -(c * a) + -((c * d) * h)) (c * (a1 + -a + -(d * h))) :=
  ⟨RE.eqv [c.re, c.im, a1.re, a1.im, a.re, a.im, d.re, d.im, h.re, h.im]
    (e1 := (.add (.add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.neg (.add
      (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))))) (.neg (.add (.mul (.add (.mul
      (.var 0) (.var 6)) (.neg (.mul (.var 1) (.var 7)))) (.var 8)) (.neg (.mul (.add (.mul (.var
      0) (.var 7)) (.mul (.var 1) (.var 6))) (.var 9)))))))
    (e2 := (.add (.mul (.var 0) (.add (.add (.var 2) (.neg (.var 4))) (.neg (.add (.mul (.var 6)
      (.var 8)) (.neg (.mul (.var 7) (.var 9))))))) (.neg (.mul (.var 1) (.add (.add (.var 3)
      (.neg (.var 5))) (.neg (.add (.mul (.var 6) (.var 9)) (.mul (.var 7) (.var 8)))))))))
    fun v => by qringc,
  RE.eqv [c.re, c.im, a1.re, a1.im, a.re, a.im, d.re, d.im, h.re, h.im]
    (e1 := (.add (.add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.neg (.add (.mul
      (.var 0) (.var 5)) (.mul (.var 1) (.var 4))))) (.neg (.add (.mul (.add (.mul (.var 0) (.var
      6)) (.neg (.mul (.var 1) (.var 7)))) (.var 9)) (.mul (.add (.mul (.var 0) (.var 7)) (.mul
      (.var 1) (.var 6))) (.var 8))))))
    (e2 := (.add (.mul (.var 0) (.add (.add (.var 3) (.neg (.var 5))) (.neg (.add (.mul (.var 6)
      (.var 9)) (.mul (.var 7) (.var 8)))))) (.mul (.var 1) (.add (.add (.var 2) (.neg (.var 4)))
      (.neg (.add (.mul (.var 6) (.var 8)) (.neg (.mul (.var 7) (.var 9)))))))))
    fun v => by qringc⟩

theorem mdom_re {σ0 : R} {j j' S : Nat} {s : Cx} (hs : MDom σ0 j j' S s) : R.Le (σ0 + R.ofQ (invSucc j')) s.re :=
  R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv [σ0] (e1 := .add (.var 0) (.const (invSucc j')))
    (e2 := .add (.add (.var 0) (.const (invSucc j'))) (.const 0)) fun v => by qringc))
    (R.add_le_add (R.le_refl _) (R.ofQ_le (invSucc_nonneg _)))) hs.1

/-- The derivative terms `M(n+1)Δₙ'(s)` are summable on `MDom`. -/
theorem vD_dbound {σ0 : R} {C j j' S : Nat} (hM : MertensBound σ0 C) {s : Cx} (hs : MDom σ0 j j' S s) :
    DBound (fun n => cxInt (TDLean.Factor.mertens (n + 1)) * delD s n) (C * dDK j S) j' := fun n => by
  have h := R.le_trans (norm_mul_le _ _) (rmul_le2 (hM n) (delD_bound (j := j) hs.2 n)
    (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.rpow_nonneg _ _)) (norm_nonneg _))
  refine R.le_trans h (R.le_trans (R.le_of_eqv ?_) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (mertens_conv hs.1 n)))
  exact RE.eqv [R.rpowNeg (-σ0) n, R.exp (-(s.re * R.lnat n)) * R.exp (R.ofQ (invSucc (2 * j + 1)) * R.lnat n) * R.ofQ (invSucc n)]
    (e1 := .mul (.mul (.const (mq C)) (.var 0)) (.mul (.const (mq (dDK j S))) (.var 1)))
    (e2 := .mul (.const (mq (C * dDK j S))) (.mul (.var 0) (.var 1))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt]; push_cast; iring

/-- The second-order remainders of `M(n+1)Δₙ(s)`. -/
theorem vT_rem {σ0 : R} {C j j' S : Nat} (hM : MertensBound σ0 C) (n : Nat) (s h : Cx) (hs : MDom σ0 j j' S s)
    (hsh : MDom σ0 j j' S (s + h)) (hh : R.Le (norm h) (R.ofQ (invSucc (4 * j + 3)))) :
    R.Le (norm (vT (s + h) n + -vT s n + -((cxInt (TDLean.Factor.mertens (n + 1)) * delD s n) * h)))
      ((norm h * norm h * R.ofQ (mq (C * dRK j S))) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j')) n) := by
  have hr := delT_rem (j := j) hs.2 hsh.2 hh n
  have h1 := R.le_trans (R.le_of_eqv (norm_respects (cfac_alg _ _ _ _ _))) (R.le_trans (norm_mul_le _ _)
    (rmul_le2 (hM n) hr (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.rpow_nonneg _ _)) (norm_nonneg _)))
  refine R.le_trans h1 (R.le_trans (R.le_of_eqv ?_) (R.mul_le_mul_left' (R.mul_nonneg (R.mul_self_nonneg _)
    (R.ofQ_le (ofInt_nonneg _))) (mertens_conv hs.1 n)))
  exact RE.eqv [R.rpowNeg (-σ0) n, norm h, R.exp (-(s.re * R.lnat n)) * R.exp (R.ofQ (invSucc (2 * j + 1)) * R.lnat n) * R.ofQ (invSucc n)]
    (e1 := .mul (.mul (.const (mq C)) (.var 0)) (.mul (.const (mq (dRK j S))) (.mul (.mul (.var 1) (.var 1)) (.var 2))))
    (e2 := .mul (.mul (.mul (.var 1) (.var 1)) (.const (mq (C * dRK j S)))) (.mul (.var 0) (.var 2))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt]; push_cast; iring

/-- **`V` is holomorphic on `MDom`** with `V' = Σ M(n+1)Δₙ'`. -/
theorem mSer_hasDeriv {σ0 : R} {C : Nat} (hM : MertensBound σ0 C) (j j' S : Nat) :
    HasDerivOnD (MDom σ0 j j' S)
      (fun s hs => sF (fun n s => vT s n) (fun s hs => vT_dbound hM hs.2 (mdom_re hs)) s hs)
      (fun s hs => sF' (fun n s => cxInt (TDLean.Factor.mertens (n + 1)) * delD s n) (fun s hs => vD_dbound hM hs) s hs)
      (fun k => C * dRK j S * (j' + 2) * (k + 1) + (4 * j + 3)) :=
  series_hasDeriv (fun n s => vT s n) (fun n s => cxInt (TDLean.Factor.mertens (n + 1)) * delD s n)
    (fun s hs => vT_dbound hM hs.2 (mdom_re hs)) (fun s hs => vD_dbound hM hs)
    (fun n s h hs hsh hh => vT_rem hM n s h hs hsh hh)

/-- On `MDom`, `sF` is the Mertens series `V`. -/
theorem sF_mSer {σ0 : R} {C j j' S : Nat} (hM : MertensBound σ0 C) {s : Cx} (hs : MDom σ0 j j' S s) :
    sF (fun n s => vT s n) (fun s hs => vT_dbound hM hs.2 (mdom_re (j := j) hs)) s hs = mSer hM hs.2 (mdom_re hs) := rfl

end Cx

end TDLean.Constructive
