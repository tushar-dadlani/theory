/-
  TDLean.Constructive.CxRootSum -- **W292: the sum over the model's roots in Landau's lemma**.

  For `W = 1/d` (`d W = 1`):
  * **`Re d ≥ 0` gives `Re W ≥ 0`** (`Cx.re_inv_nonneg`): `|d|² W = d̄`, so `|d|² Re W = Re d`;
  * **`‖d‖ ≥ δ` gives `‖W‖ ≤ 2/δ`** (`Cx.norm_invW_le`), through `|d|²|W|² = 1`.
  Hence for the partial-fraction sum `Σ 1/(x − z)` over a list of roots, each lying to the left of `x` or
  at distance `≥ δ`: **`−Re Σ 1/(x − z) ≤ (#roots)·2/δ`** (`Cx.wsum_re_lower`). In Landau's lemma the roots
  of the model inside the box lie to the left (`Cx.root_excl`) and those outside are far, so the whole sum
  costs `O(degree) = O(log T)`; no Borel–Carathéodory step is needed.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxZeroModel
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem conjw_alg (d W : Cx) : Eqv (conj d * (d * W)) (ofR (d.re * d.re + d.im * d.im) * W) :=
  ⟨RE.eqv [(d).re, (d).im, (W).re, (W).im]
      (e1 := (.add (.mul (.var 0) (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3))))) (.neg (.mul (.neg (.var 1)) (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2)))))))
      (e2 := (.add (.mul (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) (.var 2)) (.neg (.mul (.const 0) (.var 3)))))
      fun v => by qrc,
    RE.eqv [(d).re, (d).im, (W).re, (W).im]
      (e1 := (.add (.mul (.var 0) (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2)))) (.mul (.neg (.var 1)) (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))))))
      (e2 := (.add (.mul (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) (.var 3)) (.mul (.const 0) (.var 2))))
      fun v => by qrc⟩

/-- **`d W = 1` and `Re d ≥ 0` give `Re W ≥ 0`**, given `|d|² ≥ ν > 0`. -/
theorem re_inv_nonneg {d W : Cx} (h : Eqv (d * W) (ofR (R.ofQ 1))) (hd : R.Le (R.ofQ 0) d.re) {ν : Q}
    (hν : 0 < ν.num) (hn : R.Le (R.ofQ ν) (normSq d)) : R.Le (R.ofQ 0) W.re := by
  have e : R.Eqv (normSq d * W.re) d.re := by
    have k := eqv_trans (eqv_symm (conjw_alg d W)) (eqv_trans (mul_respects (eqv_refl _) h) (mul_one_eqv _))
    exact R.eqv_trans (RE.eqv [normSq d, W.re, W.im] (e1 := .mul (.var 0) (.var 1))
      (e2 := .add (.mul (.var 0) (.var 1)) (.neg (.mul (.const 0) (.var 2)))) fun v => by qrc) k.1
  have hν0 : Q.Le 0 ν := by
    unfold Q.Le; simp only [show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; omega
  refine R.le_of_le_imp fun hw => ?_
  -- `W.re ≤ 0`: then `ν (−W.re) ≤ |d|² (−W.re) = −Re d ≤ 0`
  have hm : R.Le (R.ofQ 0) (-W.re) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .neg (.const 0)) fun _ => show Q.Eqv 0 (-0) by decide)) (R.neg_le_neg hw)
  have k1 := R.mul_le_mul_nonneg hn hm
  have k2 : R.Le (R.ofQ ν * -W.re) (R.ofQ 0) :=
    R.le_trans k1 (R.le_trans (R.le_of_eqv (R.eqv_trans (RE.eqv [normSq d, W.re] (e1 := .mul (.var 0) (.neg (.var 1)))
      (e2 := .neg (.mul (.var 0) (.var 1))) fun v => by qrc) (R.neg_respects e))) (R.le_trans (R.neg_le_neg hd)
        (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun _ => show Q.Eqv (-0) 0 by decide))))
  -- so `−W.re ≤ 0`
  have k3 : R.Le (-W.re) (R.ofQ 0) := by
    have t := R.mul_le_mul_left' (R.ofQ_le (qinv_nonneg hν)) k2
    refine R.le_of_eqv_of_le (RE.eqv [-W.re] (e1 := .var 0) (e2 := .mul (.const (Q.inv ν hν)) (.mul (.const ν) (.var 0)))
      fun v => ?_) (R.le_of_le_of_eqv t (RE.eqv [] (e1 := .mul (.const (Q.inv ν hν)) (.const 0)) (e2 := .const 0)
        fun v => by qrc))
    simp only [RE.ev]; exact qinv_cancel hν _
  exact R.le_trans (R.le_of_eqv (RE.eqv [W.re] (e1 := .const 0) (e2 := .add (.var 0) (.neg (.var 0))) fun v => by qrc))
    (R.le_trans (R.add_le_add (R.le_refl _) k3) (R.le_of_eqv (RE.eqv [W.re] (e1 := .add (.var 0) (.const 0))
      (e2 := .var 0) fun v => by qrc)))

/-- **`d W = 1` and `‖d‖ ≥ δ` give `‖W‖ ≤ 2/δ`.** -/
theorem norm_invW_le {d W : Cx} (h : Eqv (d * W) (ofR (R.ofQ 1))) {δ : Q} (hδ : 0 < δ.num)
    (hd : R.Le (R.ofQ δ) (norm d)) : R.Le (norm W) (R.ofQ (mq 2 * Q.inv δ hδ)) := by
  have hδ0 : Q.Le 0 δ := by
    unfold Q.Le; simp only [show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; omega
  have h1 : R.Eqv (normSq d * normSq W) (R.ofQ 1) :=
    R.eqv_trans (R.eqv_symm (normSq_mul d W)) (R.eqv_trans (normSq_respects h) normSq_one)
  have hd2 : R.Le (R.ofQ δ * R.ofQ δ) (R.ofQ (mq 2) * normSq d) :=
    R.le_trans (rmul_le2 hd hd (norm_nonneg _) (R.ofQ_le hδ0)) (norm_sq_le_two d)
  have hW2 := norm_sq_le_two W
  have hsq : R.Le ((norm W * R.ofQ δ) * (norm W * R.ofQ δ)) (R.ofQ 2 * R.ofQ 2) := by
    have k := rmul_le2 hW2 hd2 (R.mul_nonneg (R.ofQ_le (ofInt_nonneg 2)) (normSq_nonneg W))
      (R.mul_nonneg (R.ofQ_le hδ0) (R.ofQ_le hδ0))
    refine R.le_trans (R.le_of_eqv (RE.eqv [norm W] (e1 := .mul (.mul (.var 0) (.const δ)) (.mul (.var 0) (.const δ)))
      (e2 := .mul (.mul (.var 0) (.var 0)) (.mul (.const δ) (.const δ))) fun v => by qrc)) (R.le_trans k
        (R.le_trans (R.le_of_eqv (RE.eqv [normSq W, normSq d]
          (e1 := .mul (.mul (.const (mq 2)) (.var 0)) (.mul (.const (mq 2)) (.var 1)))
          (e2 := .mul (.mul (.const 2) (.const 2)) (.mul (.var 1) (.var 0))) fun v => by qrcN))
          (R.le_of_eqv (R.eqv_trans (R.mul_respects (R.eqv_refl _) h1) (RE.eqv []
            (e1 := .mul (.mul (.const 2) (.const 2)) (.const 1)) (e2 := .mul (.const 2) (.const 2))
            fun _ => show Q.Eqv (2 * 2 * 1) (2 * 2) by decide)))))
  have hle := R.le_of_sq_le_q (q := 2) (by decide) (R.mul_nonneg (norm_nonneg _) (R.ofQ_le hδ0)) hsq
  have t := R.mul_le_mul_left' (R.ofQ_le (qinv_nonneg hδ)) hle
  refine R.le_of_eqv_of_le (RE.eqv [norm W] (e1 := .var 0)
    (e2 := .mul (.const (Q.inv δ hδ)) (.mul (.var 0) (.const δ))) fun v => ?_) (R.le_of_le_of_eqv t (RE.eqv []
      (e1 := .mul (.const (Q.inv δ hδ)) (.const 2)) (e2 := .const (mq 2 * Q.inv δ hδ)) fun v => ?_))
  · simp only [RE.ev]; exact Q.eqv_trans (qinv_cancel hδ _) (Q.mul_respects (Q.eqv_refl _) (Q.mul_comm _ _))
  · simp only [RE.ev]; exact Q.eqv_trans (Q.mul_comm _ _) (Q.mul_respects (by decide) (Q.eqv_refl _))

/-- `dsq 0 0 z = |z|²`. -/
theorem dsq_normSq (z : Cx) : R.Eqv (dsq 0 0 z) (normSq z) :=
  RE.eqv [z.re, z.im] (e1 := .add (.mul (.add (.var 0) (.neg (.const 0))) (.add (.var 0) (.neg (.const 0))))
    (.mul (.add (.var 1) (.neg (.const 0))) (.add (.var 1) (.neg (.const 0)))))
    (e2 := .add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) fun v => by qrc

theorem mm_inv {m : Nat} {x : R} (h : R.Le (R.ofQ (invSucc 0)) (R.ofQ (mq (m * m)) * x)) (hm : 1 ≤ m) :
    R.Le (R.ofQ (invSucc (m * m - 1))) x := by
  have hm2 : m * m - 1 + 1 = m * m := by have : 1 ≤ m * m := Nat.mul_le_mul hm hm; omega
  have t := R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg (m * m - 1))) h
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc (m * m - 1)))
    (e2 := .mul (.const (invSucc (m * m - 1))) (.const (invSucc 0))) fun v => by qrc; try simp)) (R.le_trans t
      (R.le_of_eqv (RE.eqv [x] (e1 := .mul (.const (invSucc (m * m - 1))) (.mul (.const (mq (m * m))) (.var 0)))
        (e2 := .var 0) fun v => ?_)))
  simp only [RE.ev]; rw [← hm2]; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, invSucc]; push_cast; iring

/-- **The partial-fraction sum**: `−Re Σ 1/(x − z) ≤ (#roots)·2/δ` when each root is to the left of `x`
or at distance `≥ δ`. -/
theorem wsum_re_lower {m : Nat} (hm : 1 ≤ m) {x : Cx} {δ : Q} (hδ : 0 < δ.num) : ∀ (zs : List Cx),
    (∀ z, z ∈ zs → R.Le (R.ofQ (invSucc 0)) (R.ofQ (mq (m * m)) * dsq 0 0 (x + -z))) →
    (∀ z, z ∈ zs → R.Le (R.ofQ 0) (x + -z).re ∨ R.Le (R.ofQ δ) (norm (x + -z))) →
    R.Le (-(wsumL zs m x).re) (R.ofQ (mq zs.length * (mq 2 * Q.inv δ hδ)))
  | [], _, _ => R.le_of_eqv (RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const (mq 0 * (mq 2 * Q.inv δ hδ)))
      fun v => by simp only [RE.ev]; unfold Q.Eqv; simp only [neg_num, neg_den, mul_num, mul_den, mq, ofInt,
        show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; iring)
  | z :: zs, hsep, hcase => by
    have ih := wsum_re_lower hm hδ zs (fun w hw => hsep w (List.Mem.tail _ hw)) (fun w hw => hcase w (List.Mem.tail _ hw))
    have hmul := wkn_mul (hsep z (List.Mem.head _))
    have hq0 : Q.Le 0 (mq 2 * Q.inv δ hδ) := Q.mul_nonneg (ofInt_nonneg _) (qinv_nonneg hδ)
    have one : R.Le (-(wkn z m x).re) (R.ofQ (mq 2 * Q.inv δ hδ)) := by
      rcases hcase z (List.Mem.head _) with hl | hf
      · have hν : R.Le (R.ofQ (invSucc (m * m - 1))) (normSq (x + -z)) :=
          R.le_of_le_of_eqv (mm_inv (hsep z (List.Mem.head _)) hm) (dsq_normSq _)
        have hw := re_inv_nonneg hmul hl (by show (0 : Int) < 1; decide) hν
        exact R.le_trans (R.le_trans (R.neg_le_neg hw) (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0)
          fun _ => show Q.Eqv (-0) 0 by decide))) (R.ofQ_le hq0)
      · exact R.le_trans (R.le_trans (R.le_abs_self' (-(wkn z m x).re)) (R.le_of_eqv (R.abs_neg_eqv _)))
          (R.le_trans (abs_re_le (wkn z m x)) (norm_invW_le hmul hδ hf))
    refine R.le_trans (R.le_of_eqv (RE.eqv [(wkn z m x).re, (wsumL zs m x).re] (e1 := .neg (.add (.var 0) (.var 1)))
      (e2 := .add (.neg (.var 0)) (.neg (.var 1))) fun v => by qrc)) (R.le_trans (R.add_le_add one ih) (R.le_of_eqv ?_))
    exact RE.eqv [] (e1 := .add (.const (mq 2 * Q.inv δ hδ)) (.const (mq zs.length * (mq 2 * Q.inv δ hδ))))
      (e2 := .const (mq (z :: zs).length * (mq 2 * Q.inv δ hδ))) fun v => by
        simp only [RE.ev, List.length_cons]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt]
        push_cast; iring

end Cx

end TDLean.Constructive
