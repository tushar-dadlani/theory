/-
  TDLean.Constructive.CxTermwise -- **term-by-term differentiation of series**.

  If on a set `D` the terms `fₙ(s)` and their derivatives `fₙ'(s)` are bounded by
  `K (n+1)^{−1−δ}`, and the second-order remainders by `‖h‖² K₂ (n+1)^{−1−δ}`, then
  `F = Σ fₙ` has the derivative `F' = Σ fₙ'` on `D`, with remainder
  `‖F(s+h) − F(s) − F'(s) h‖ ≤ K₂ (j+2) ‖h‖²` (`Cx.series_rem`) and an explicit modulus
  (`Cx.series_hasDeriv`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxZeroFree
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- The limit of a Dirichlet-type series. -/
def dLim (f : Nat → Cx) {K j : Nat} (hf : DBound f K j) : Cx := (dSeq f K j hf).lim

theorem dLim_spec {f : Nat → Cx} {K j : Nat} (hf : DBound f K j) (k N : Nat)
    (hN : dμ K j k ≤ N) : R.Le (norm (dsum f N + -dLim f hf)) (R.ofQ (invSucc k + invSucc k)) :=
  (dSeq f K j hf).lim_spec k N hN

theorem rpow_zero_eqv (x : R) : R.Eqv (R.rpowNeg x 0) (R.ofQ 1) :=
  R.eqv_trans (R.exp_respects (R.eqv_trans (R.neg_respects (R.mul_respects (R.eqv_refl x)
    R.lnat_zero)) (RE.eqv [x] (e1 := .neg (.mul (.var 0) (.const 0))) (e2 := .const 0)
      fun v => by qr2))) R.exp_zero

/-- **`‖Σ_{n ≤ N} gₙ‖ ≤ c (j+2)`** for `‖gₙ‖ ≤ c (n+1)^{−1−δ}`, `c ≥ 0`. -/
theorem dsum_le_real {g : Nat → Cx} {c : R} {j : Nat} (hc : R.Le (R.ofQ 0) c)
    (hg : ∀ n, R.Le (norm (g n)) (c * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j)) n)) : ∀ N,
    R.Le (norm (dsum g N))
      (c * (R.ofQ 1 + R.ofQ (mq (j + 1)) * (R.ofQ 1 + -R.rpowNeg (R.ofQ (invSucc j)) N)))
  | 0 => R.le_trans (hg 0) (R.mul_le_mul_left' hc (R.le_of_eqv (R.eqv_trans
      (rpow_zero_eqv _) (R.eqv_symm (R.eqv_trans (R.add_respects (R.eqv_refl _)
        (R.mul_respects (R.eqv_refl _) (R.add_respects (R.eqv_refl _) (R.neg_respects
          (rpow_zero_eqv _))))) (RE.eqv [] (e1 := .add (.const 1) (.mul (.const (mq (j + 1)))
            (.add (.const 1) (.neg (.const 1))))) (e2 := .const 1) fun v => by
              simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
                mul_num, mul_den, mq, ofInt, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
                show (1 : Q).den = 1 from rfl]; first | iring | (push_cast; iring)))))))
  | N + 1 => by
    have ih := dsum_le_real hc hg N
    have ht := R.rpow_tele' j N
    refine R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add ih (R.le_trans (hg (N + 1))
      (R.mul_le_mul_left' hc ht))) (R.le_of_eqv ?_))
    exact RE.eqv [c, R.rpowNeg (R.ofQ (invSucc j)) N, R.rpowNeg (R.ofQ (invSucc j)) (N + 1)]
      (e1 := .add (.mul (.var 0) (.add (.const 1) (.mul (.const (mq (j + 1))) (.add (.const 1)
          (.neg (.var 1))))))
        (.mul (.var 0) (.mul (.const (mq (j + 1))) (.add (.var 1) (.neg (.var 2))))))
      (e2 := .mul (.var 0) (.add (.const 1) (.mul (.const (mq (j + 1))) (.add (.const 1)
        (.neg (.var 2)))))) fun v => by qringc

theorem dsum_le_real' {g : Nat → Cx} {c : R} {j : Nat} (hc : R.Le (R.ofQ 0) c)
    (hg : ∀ n, R.Le (norm (g n)) (c * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j)) n)) (N : Nat) :
    R.Le (norm (dsum g N)) (c * R.ofQ (mq (j + 2))) := by
  refine R.le_trans (dsum_le_real hc hg N) (R.mul_le_mul_left' hc ?_)
  have hr := R.rpow_nonneg (R.ofQ (invSucc j)) N
  refine R.le_trans (R.add_le_add (R.le_refl _) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
    (R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg hr)) (R.le_of_eqv (RE.eqv []
      (e1 := .add (.const 1) (.neg (.const 0))) (e2 := .const 1) fun v => by qr2)))))
    (R.le_of_eqv (RE.eqv [] (e1 := .add (.const 1) (.mul (.const (mq (j + 1))) (.const 1)))
      (e2 := .const (mq (j + 2))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt,
          Int.natCast_mul, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]
        first | iring | (push_cast; iring)))

theorem tsplit_alg (F1 F0 Fd h A1 A0 B : Cx) :
    Eqv (F1 + -F0 + -(Fd * h))
      ((A1 + -A0 + -(B * h)) + -(A1 + -F1) + (A0 + -F0) + (B + -Fd) * h) :=
  ⟨RE.eqv [F1.re, F1.im, F0.re, F0.im, Fd.re, Fd.im, h.re, h.im, A1.re, A1.im, A0.re, A0.im,
      B.re, B.im]
    (e1 := (.add (.add (.var 0) (.neg (.var 2))) (.neg (.add (.mul (.var 4) (.var 6)) (.neg (.mul
      (.var 5) (.var 7)))))))
    (e2 := (.add (.add (.add (.add (.add (.var 8) (.neg (.var 10))) (.neg (.add (.mul (.var 12)
      (.var 6)) (.neg (.mul (.var 13) (.var 7)))))) (.neg (.add (.var 8) (.neg (.var 0))))) (.add
      (.var 10) (.neg (.var 2)))) (.add (.mul (.add (.var 12) (.neg (.var 4))) (.var 6)) (.neg
      (.mul (.add (.var 13) (.neg (.var 5))) (.var 7))))))
    fun v => by qring,
  RE.eqv [F1.re, F1.im, F0.re, F0.im, Fd.re, Fd.im, h.re, h.im, A1.re, A1.im, A0.re, A0.im,
      B.re, B.im]
    (e1 := (.add (.add (.var 1) (.neg (.var 3))) (.neg (.add (.mul (.var 4) (.var 7)) (.mul (.var
      5) (.var 6))))))
    (e2 := (.add (.add (.add (.add (.add (.var 9) (.neg (.var 11))) (.neg (.add (.mul (.var 12)
      (.var 7)) (.mul (.var 13) (.var 6))))) (.neg (.add (.var 9) (.neg (.var 1))))) (.add (.var
      11) (.neg (.var 3)))) (.add (.mul (.add (.var 12) (.neg (.var 4))) (.var 7)) (.mul (.add
      (.var 13) (.neg (.var 5))) (.var 6)))))
    fun v => by qring⟩

theorem tstep_alg (A1 A0 B a1 a0 b h : Cx) :
    Eqv ((A1 + a1) + -(A0 + a0) + -((B + b) * h)) ((A1 + -A0 + -(B * h)) + (a1 + -a0 + -(b * h))) :=
  ⟨RE.eqv [A1.re, A1.im, A0.re, A0.im, B.re, B.im, a1.re, a1.im, a0.re, a0.im, b.re, b.im, h.re,
      h.im]
    (e1 := (.add (.add (.add (.var 0) (.var 6)) (.neg (.add (.var 2) (.var 8)))) (.neg (.add (.mul
      (.add (.var 4) (.var 10)) (.var 12)) (.neg (.mul (.add (.var 5) (.var 11)) (.var 13)))))))
    (e2 := (.add (.add (.add (.var 0) (.neg (.var 2))) (.neg (.add (.mul (.var 4) (.var 12)) (.neg
      (.mul (.var 5) (.var 13)))))) (.add (.add (.var 6) (.neg (.var 8))) (.neg (.add (.mul (.var
      10) (.var 12)) (.neg (.mul (.var 11) (.var 13))))))))
    fun v => by qring,
  RE.eqv [A1.re, A1.im, A0.re, A0.im, B.re, B.im, a1.re, a1.im, a0.re, a0.im, b.re, b.im, h.re,
      h.im]
    (e1 := (.add (.add (.add (.var 1) (.var 7)) (.neg (.add (.var 3) (.var 9)))) (.neg (.add (.mul
      (.add (.var 4) (.var 10)) (.var 13)) (.mul (.add (.var 5) (.var 11)) (.var 12))))))
    (e2 := (.add (.add (.add (.var 1) (.neg (.var 3))) (.neg (.add (.mul (.var 4) (.var 13)) (.mul
      (.var 5) (.var 12))))) (.add (.add (.var 7) (.neg (.var 9))) (.neg (.add (.mul (.var 10)
      (.var 13)) (.mul (.var 11) (.var 12)))))))
    fun v => by qring⟩

theorem dsum_trem (g1 g0 g' : Nat → Cx) (h : Cx) : ∀ N,
    Eqv (dsum g1 N + -dsum g0 N + -(dsum g' N * h)) (dsum (fun n => g1 n + -g0 n + -(g' n * h)) N)
  | 0 => eqv_refl _
  | N + 1 => eqv_trans (tstep_alg _ _ _ _ _ _ _) (add_respects (dsum_trem g1 g0 g' h N) (eqv_refl _))

section
variable {D : Cx → Prop} (f f' : Nat → Cx → Cx) {K K' K2 j m : Nat}
  (hf : ∀ s, D s → DBound (fun n => f n s) K j)
  (hf' : ∀ s, D s → DBound (fun n => f' n s) K' j)
  (hrem : ∀ n s h, D s → D (s + h) → R.Le (norm h) (R.ofQ (invSucc m)) →
    R.Le (norm (f n (s + h) + -f n s + -(f' n s * h)))
      ((norm h * norm h * R.ofQ (mq K2)) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j)) n))

/-- The sum `Σ fₙ(s)`. -/
def sF (s : Cx) (hs : D s) : Cx := dLim (fun n => f n s) (hf s hs)

/-- The termwise derivative `Σ fₙ'(s)`. -/
def sF' (s : Cx) (hs : D s) : Cx := dLim (fun n => f' n s) (hf' s hs)

include hrem in
/-- **The second-order remainder of a series**: `≤ K₂ (j+2) ‖h‖²` for `‖h‖ ≤ 1/(m+1)`. -/
theorem series_rem {s h : Cx} (hs : D s) (hsh : D (s + h))
    (hh : R.Le (norm h) (R.ofQ (invSucc m))) :
    R.Le (norm (sF f hf (s + h) hsh + -sF f hf s hs + -(sF' f' hf' s hs * h)))
      ((norm h * norm h * R.ofQ (mq K2)) * R.ofQ (mq (j + 2))) := by
  have hc : R.Le (R.ofQ 0) (norm h * norm h * R.ofQ (mq K2)) :=
    R.mul_nonneg (R.mul_self_nonneg _) (R.ofQ_le (ofInt_nonneg _))
  refine R.le_of_le_add_small (c := 6) fun k => ?_
  obtain ⟨N, hN⟩ : ∃ N, N = dμ K j k + dμ K' j k := ⟨_, rfl⟩
  have e1 := dLim_spec (hf (s + h) hsh) k N (by omega)
  have e0 := dLim_spec (hf s hs) k N (by omega)
  have ed := dLim_spec (hf' s hs) k N (by omega)
  have hr := dsum_le_real' hc (fun n => hrem n s h hs hsh hh) N
  have hA : R.Le (norm (dsum (fun n => f n (s + h)) N + -dsum (fun n => f n s) N +
      -(dsum (fun n => f' n s) N * h)))
      ((norm h * norm h * R.ofQ (mq K2)) * R.ofQ (mq (j + 2))) :=
    R.le_of_eqv_of_le (norm_respects (dsum_trem _ _ _ h N)) hr
  have hB : R.Le (norm ((dsum (fun n => f' n s) N + -sF' f' hf' s hs) * h))
      (R.ofQ (invSucc k + invSucc k) * R.ofQ 1) :=
    R.le_trans (norm_mul_le _ _) (rmul_le2 ed (R.le_trans hh (R.ofQ_le (invSucc_le_one _))) (R.ofQ_le (add_nonneg (invSucc_nonneg _)
      (invSucc_nonneg _))) (norm_nonneg _))
  refine R.le_of_eqv_of_le (norm_respects (tsplit_alg _ _ _ _ (dsum (fun n => f n (s + h)) N)
    (dsum (fun n => f n s) N) (dsum (fun n => f' n s) N))) (R.le_trans (norm_add_le _ _)
      (R.le_trans (R.add_le_add (R.le_trans (norm_add_le _ _) (R.add_le_add (R.le_trans
        (norm_add_le _ _) (R.add_le_add hA (R.le_of_eqv_of_le (norm_neg _) e1))) e0)) hB)
        (R.le_of_eqv ?_)))
  exact RE.eqv [(norm h * norm h * R.ofQ (mq K2)) * R.ofQ (mq (j + 2))]
    (e1 := .add (.add (.add (.var 0) (.const (invSucc k + invSucc k)))
      (.const (invSucc k + invSucc k))) (.mul (.const (invSucc k + invSucc k)) (.const 1)))
    (e2 := .add (.var 0) (.const (ofInt ((6 : Nat) : Int) * invSucc k))) fun v => by
      simp only [RE.ev]; generalize v 0 = x; unfold Q.Eqv; simp only [add_num, add_den, mul_num,
        mul_den, ofInt, invSucc, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl,
        Int.natCast_mul]; first | iring | (push_cast; iring)

include hrem in
/-- **Term-by-term differentiation**: `(Σ fₙ)' = Σ fₙ'` on `D`, modulus `K₂(j+2)(k+1) + m`
  (the remainders are needed only for `‖h‖ ≤ 1/(m+1)`). -/
theorem series_hasDeriv :
    HasDerivOnD D (fun s hs => sF f hf s hs) (fun s hs => sF' f' hf' s hs)
      (fun k => K2 * (j + 2) * (k + 1) + m) := by
  intro k s h hs hsh hh'
  have hn := norm_nonneg h
  have hh1 : R.Le (norm h) (R.ofQ (invSucc m)) :=
    R.le_trans hh' (R.ofQ_le (invSucc_anti (Nat.le_add_left _ _)))
  have hh : R.Le (norm h) (R.ofQ (invSucc (K2 * (j + 2) * (k + 1)))) :=
    R.le_trans hh' (R.ofQ_le (invSucc_anti (Nat.le_add_right _ _)))
  have r := series_rem f f' hf hf' hrem hs hsh hh1
  refine R.le_trans r ?_
  have hq : R.Le (norm h * R.ofQ (mq (K2 * (j + 2)))) (R.ofQ (invSucc k)) :=
    R.le_trans (R.mul_le_mul_nonneg hh (R.ofQ_le (ofInt_nonneg _))) (R.le_trans (R.le_of_eqv
      (RE.eqv [] (e1 := .mul (.const (invSucc (K2 * (j + 2) * (k + 1)))) (.const (mq (K2 * (j + 2)))))
        (e2 := .const (ofInt ((K2 * (j + 2) : Nat) : Int) * invSucc (K2 * (j + 2) * (k + 1))))
        fun v => by
          simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, invSucc,
            Int.natCast_mul]; first | iring | (push_cast; iring))) (R.ofQ_le (ofInt_mul_invSucc_le (Nat.le_succ _))))
  refine R.le_trans (R.le_of_eqv (RE.eqv [norm h] (e1 := .mul (.mul (.mul (.var 0) (.var 0))
    (.const (mq K2))) (.const (mq (j + 2)))) (e2 := .mul (.mul (.var 0)
      (.const (mq (K2 * (j + 2))))) (.var 0)) fun v => by
        simp only [RE.ev]; generalize v 0 = x; unfold Q.Eqv; simp only [mul_num, mul_den, mq,
          ofInt, Int.natCast_mul]; first | iring | (push_cast; iring))) ?_
  refine R.le_trans (R.mul_le_mul_nonneg hq hn) (R.le_refl _)

end

end Cx

end TDLean.Constructive
