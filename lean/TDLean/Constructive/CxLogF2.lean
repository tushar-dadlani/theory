/-
  TDLean.Constructive.CxLogF2 -- **W384: the segment logarithm is a holomorphic logarithm**.

  For `H : Cx.LogHyp` (`F` apart from `0` and Lipschitz on the disk `DB c₀ m`, `L = H.lgS`, W383):
  * `Cx.exp_re_le_norm`: `e^{Re w} ≤ ‖e^w‖`;
  * `Cx.LogHyp.lgS_lip`: **`‖L(z) − L(z')‖ ≤ Λ‖z − z'‖`**, `Λ = (N+1)·K_log·6(K+1)B`;
  * `Cx.LogHyp.lgS_add`: **`L(z+h) = L(z) + log(1 + v)`**, `v = (F(z+h) − F(z))/F(z)`, for small `h` (both sides
    exponentiate to `F(z+h)/F(c₀)` and differ by less than `π`, `Cx.exp_inj_small`);
  * **`Cx.LogHyp.lgS_hasDeriv`**: **`L′ = F′/F`** with an explicit modulus, once `F′ = F'` (`HasDerivOnD`);
  * `Cx.LogHyp.lgS_c0`: `L(c₀) = 0`; **`Cx.LogHyp.lgS_re_le`**: `e^{Re L(z)} ≤ 2(K+1)A` when `‖F(z)‖ ≤ A`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxLogF
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- Ring normalisation with `invSucc`, `mq` and small numerals. -/
macro "qrlf" : tactic =>
  `(tactic| (simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
    mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
    show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl]; try (first | iring | (push_cast; iring))))

theorem lf_dr (Fa Fa1 Fb Fb1 Ib Ib1 : Cx) : Eqv ((Fa + -Fa1) * Ib + (Fa1 * Ib1) * ((Fb1 + -Fb) * Ib)) ((Fa * Ib + -(Fa1 * Ib1)) + (Fa1 * Ib) * (Ib1 * Fb1 + -ofR (R.ofQ 1)) + -((Fa1 * Ib1) * (Fb * Ib + -ofR (R.ofQ 1)))) :=
  ⟨RE.eqv [(Fa).re, (Fa).im, (Fa1).re, (Fa1).im, (Ib).re, (Ib).im, (Ib1).re, (Ib1).im, (Fb1).re, (Fb1).im, (Fb).re, (Fb).im]
      (e1 := (.add (.add (.mul (.add (.var 0) (.neg (.var 2))) (.var 4)) (.neg (.mul (.add (.var 1) (.neg (.var 3))) (.var 5)))) (.add (.mul (.add (.mul (.var 2) (.var 6)) (.neg (.mul (.var 3) (.var 7)))) (.add (.mul (.add (.var 8) (.neg (.var 10))) (.var 4)) (.neg (.mul (.add (.var 9) (.neg (.var 11))) (.var 5))))) (.neg (.mul (.add (.mul (.var 2) (.var 7)) (.mul (.var 3) (.var 6))) (.add (.mul (.add (.var 8) (.neg (.var 10))) (.var 5)) (.mul (.add (.var 9) (.neg (.var 11))) (.var 4))))))))
      (e2 := (.add (.add (.add (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.neg (.add (.mul (.var 2) (.var 6)) (.neg (.mul (.var 3) (.var 7)))))) (.add (.mul (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))) (.add (.add (.mul (.var 6) (.var 8)) (.neg (.mul (.var 7) (.var 9)))) (.neg (.const 1)))) (.neg (.mul (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4))) (.add (.add (.mul (.var 6) (.var 9)) (.mul (.var 7) (.var 8))) (.neg (.const 0))))))) (.neg (.add (.mul (.add (.mul (.var 2) (.var 6)) (.neg (.mul (.var 3) (.var 7)))) (.add (.add (.mul (.var 10) (.var 4)) (.neg (.mul (.var 11) (.var 5)))) (.neg (.const 1)))) (.neg (.mul (.add (.mul (.var 2) (.var 7)) (.mul (.var 3) (.var 6))) (.add (.add (.mul (.var 10) (.var 5)) (.mul (.var 11) (.var 4))) (.neg (.const 0)))))))))
      fun v => by qr2,
   RE.eqv [(Fa).re, (Fa).im, (Fa1).re, (Fa1).im, (Ib).re, (Ib).im, (Ib1).re, (Ib1).im, (Fb1).re, (Fb1).im, (Fb).re, (Fb).im]
      (e1 := (.add (.add (.mul (.add (.var 0) (.neg (.var 2))) (.var 5)) (.mul (.add (.var 1) (.neg (.var 3))) (.var 4))) (.add (.mul (.add (.mul (.var 2) (.var 6)) (.neg (.mul (.var 3) (.var 7)))) (.add (.mul (.add (.var 8) (.neg (.var 10))) (.var 5)) (.mul (.add (.var 9) (.neg (.var 11))) (.var 4)))) (.mul (.add (.mul (.var 2) (.var 7)) (.mul (.var 3) (.var 6))) (.add (.mul (.add (.var 8) (.neg (.var 10))) (.var 4)) (.neg (.mul (.add (.var 9) (.neg (.var 11))) (.var 5))))))))
      (e2 := (.add (.add (.add (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.neg (.add (.mul (.var 2) (.var 7)) (.mul (.var 3) (.var 6))))) (.add (.mul (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))) (.add (.add (.mul (.var 6) (.var 9)) (.mul (.var 7) (.var 8))) (.neg (.const 0)))) (.mul (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4))) (.add (.add (.mul (.var 6) (.var 8)) (.neg (.mul (.var 7) (.var 9)))) (.neg (.const 1)))))) (.neg (.add (.mul (.add (.mul (.var 2) (.var 6)) (.neg (.mul (.var 3) (.var 7)))) (.add (.add (.mul (.var 10) (.var 5)) (.mul (.var 11) (.var 4))) (.neg (.const 0)))) (.mul (.add (.mul (.var 2) (.var 7)) (.mul (.var 3) (.var 6))) (.add (.add (.mul (.var 10) (.var 4)) (.neg (.mul (.var 11) (.var 5)))) (.neg (.const 1))))))))
      fun v => by qr2⟩

theorem lf_pz (C T Z W : Cx) : Eqv ((C + T * (Z + -C)) + -(C + T * (W + -C))) (T * (Z + -W)) :=
  ⟨RE.eqv [(C).re, (C).im, (T).re, (T).im, (Z).re, (Z).im, (W).re, (W).im]
      (e1 := (.add (.add (.var 0) (.add (.mul (.var 2) (.add (.var 4) (.neg (.var 0)))) (.neg (.mul (.var 3) (.add (.var 5) (.neg (.var 1))))))) (.neg (.add (.var 0) (.add (.mul (.var 2) (.add (.var 6) (.neg (.var 0)))) (.neg (.mul (.var 3) (.add (.var 7) (.neg (.var 1))))))))))
      (e2 := (.add (.mul (.var 2) (.add (.var 4) (.neg (.var 6)))) (.neg (.mul (.var 3) (.add (.var 5) (.neg (.var 7)))))))
      fun v => by qr2,
   RE.eqv [(C).re, (C).im, (T).re, (T).im, (Z).re, (Z).im, (W).re, (W).im]
      (e1 := (.add (.add (.var 1) (.add (.mul (.var 2) (.add (.var 5) (.neg (.var 1)))) (.mul (.var 3) (.add (.var 4) (.neg (.var 0)))))) (.neg (.add (.var 1) (.add (.mul (.var 2) (.add (.var 7) (.neg (.var 1)))) (.mul (.var 3) (.add (.var 6) (.neg (.var 0)))))))))
      (e2 := (.add (.mul (.var 2) (.add (.var 5) (.neg (.var 7)))) (.mul (.var 3) (.add (.var 4) (.neg (.var 6))))))
      fun v => by qr2⟩

theorem lf_r1 (X Y : Cx) : Eqv ((ofR (R.ofQ 1) + X) + -(ofR (R.ofQ 1) + Y)) (X + -Y) :=
  ⟨RE.eqv [(X).re, (X).im, (Y).re, (Y).im]
      (e1 := (.add (.add (.const 1) (.var 0)) (.neg (.add (.const 1) (.var 2)))))
      (e2 := (.add (.var 0) (.neg (.var 2))))
      fun v => by qr2,
   RE.eqv [(X).re, (X).im, (Y).re, (Y).im]
      (e1 := (.add (.add (.const 0) (.var 1)) (.neg (.add (.const 0) (.var 3)))))
      (e2 := (.add (.var 1) (.neg (.var 3))))
      fun v => by qr2⟩

theorem lf_abc (A B C : Cx) : Eqv (A + -(B + C)) ((A + -B) + -C) :=
  ⟨RE.eqv [(A).re, (A).im, (B).re, (B).im, (C).re, (C).im]
      (e1 := (.add (.var 0) (.neg (.add (.var 2) (.var 4)))))
      (e2 := (.add (.add (.var 0) (.neg (.var 2))) (.neg (.var 4))))
      fun v => by qr2,
   RE.eqv [(A).re, (A).im, (B).re, (B).im, (C).re, (C).im]
      (e1 := (.add (.var 1) (.neg (.add (.var 3) (.var 5)))))
      (e2 := (.add (.add (.var 1) (.neg (.var 3))) (.neg (.var 5))))
      fun v => by qr2⟩

theorem lf_dv (A B I F h : Cx) : Eqv ((A + -B) * I + -((F * I) * h)) ((A + -B + -(F * h)) * I) :=
  ⟨RE.eqv [(A).re, (A).im, (B).re, (B).im, (I).re, (I).im, (F).re, (F).im, (h).re, (h).im]
      (e1 := (.add (.add (.mul (.add (.var 0) (.neg (.var 2))) (.var 4)) (.neg (.mul (.add (.var 1) (.neg (.var 3))) (.var 5)))) (.neg (.add (.mul (.add (.mul (.var 6) (.var 4)) (.neg (.mul (.var 7) (.var 5)))) (.var 8)) (.neg (.mul (.add (.mul (.var 6) (.var 5)) (.mul (.var 7) (.var 4))) (.var 9)))))))
      (e2 := (.add (.mul (.add (.add (.var 0) (.neg (.var 2))) (.neg (.add (.mul (.var 6) (.var 8)) (.neg (.mul (.var 7) (.var 9)))))) (.var 4)) (.neg (.mul (.add (.add (.var 1) (.neg (.var 3))) (.neg (.add (.mul (.var 6) (.var 9)) (.mul (.var 7) (.var 8))))) (.var 5)))))
      fun v => by qr2,
   RE.eqv [(A).re, (A).im, (B).re, (B).im, (I).re, (I).im, (F).re, (F).im, (h).re, (h).im]
      (e1 := (.add (.add (.mul (.add (.var 0) (.neg (.var 2))) (.var 5)) (.mul (.add (.var 1) (.neg (.var 3))) (.var 4))) (.neg (.add (.mul (.add (.mul (.var 6) (.var 4)) (.neg (.mul (.var 7) (.var 5)))) (.var 9)) (.mul (.add (.mul (.var 6) (.var 5)) (.mul (.var 7) (.var 4))) (.var 8))))))
      (e2 := (.add (.mul (.add (.add (.var 0) (.neg (.var 2))) (.neg (.add (.mul (.var 6) (.var 8)) (.neg (.mul (.var 7) (.var 9)))))) (.var 5)) (.mul (.add (.add (.var 1) (.neg (.var 3))) (.neg (.add (.mul (.var 6) (.var 9)) (.mul (.var 7) (.var 8))))) (.var 4))))
      fun v => by qr2⟩

theorem lf_sp (L V W : Cx) : Eqv (L + -W) ((L + -ofR (R.ofQ 0) + -(ofR (R.ofQ 1) * V)) + (V + -W)) :=
  ⟨RE.eqv [(L).re, (L).im, (W).re, (W).im, (V).re, (V).im]
      (e1 := (.add (.var 0) (.neg (.var 2))))
      (e2 := (.add (.add (.add (.var 0) (.neg (.const 0))) (.neg (.add (.mul (.const 1) (.var 4)) (.neg (.mul (.const 0) (.var 5)))))) (.add (.var 4) (.neg (.var 2)))))
      fun v => by qr2,
   RE.eqv [(L).re, (L).im, (W).re, (W).im, (V).re, (V).im]
      (e1 := (.add (.var 1) (.neg (.var 3))))
      (e2 := (.add (.add (.add (.var 1) (.neg (.const 0))) (.neg (.add (.mul (.const 1) (.var 5)) (.mul (.const 0) (.var 4))))) (.add (.var 5) (.neg (.var 3)))))
      fun v => by qr2⟩

theorem lf_mz (W : Cx) : Eqv (W * ofR (R.ofQ 0)) (ofR (R.ofQ 0)) :=
  ⟨RE.eqv [(W).re, (W).im]
      (e1 := (.add (.mul (.var 0) (.const 0)) (.neg (.mul (.var 1) (.const 0)))))
      (e2 := (.const 0))
      fun v => by qr2,
   RE.eqv [(W).re, (W).im]
      (e1 := (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.const 0))))
      (e2 := (.const 0))
      fun v => by qr2⟩

theorem lf_sw (Z W : Cx) : Eqv (W + -Z) (-(Z + -W)) :=
  ⟨RE.eqv [(W).re, (W).im, (Z).re, (Z).im]
      (e1 := (.add (.var 0) (.neg (.var 2))))
      (e2 := (.neg (.add (.var 2) (.neg (.var 0)))))
      fun v => by qr2,
   RE.eqv [(W).re, (W).im, (Z).re, (Z).im]
      (e1 := (.add (.var 1) (.neg (.var 3))))
      (e2 := (.neg (.add (.var 3) (.neg (.var 1)))))
      fun v => by qr2⟩

theorem lf_ad (A B C D : Cx) : Eqv ((A + C) + -(B + D)) ((A + -B) + (C + -D)) :=
  ⟨RE.eqv [(A).re, (A).im, (C).re, (C).im, (B).re, (B).im, (D).re, (D).im]
      (e1 := (.add (.add (.var 0) (.var 2)) (.neg (.add (.var 4) (.var 6)))))
      (e2 := (.add (.add (.var 0) (.neg (.var 4))) (.add (.var 2) (.neg (.var 6)))))
      fun v => by qr2,
   RE.eqv [(A).re, (A).im, (C).re, (C).im, (B).re, (B).im, (D).re, (D).im]
      (e1 := (.add (.add (.var 1) (.var 3)) (.neg (.add (.var 5) (.var 7)))))
      (e2 := (.add (.add (.var 1) (.neg (.var 5))) (.add (.var 3) (.neg (.var 7)))))
      fun v => by qr2⟩

theorem lf_zh (Z H : Cx) : Eqv ((Z + H) + -Z) (H) :=
  ⟨RE.eqv [(Z).re, (Z).im, (H).re, (H).im]
      (e1 := (.add (.add (.var 0) (.var 2)) (.neg (.var 0))))
      (e2 := (.var 2))
      fun v => by qr2,
   RE.eqv [(Z).re, (Z).im, (H).re, (H).im]
      (e1 := (.add (.add (.var 1) (.var 3)) (.neg (.var 1))))
      (e2 := (.var 3))
      fun v => by qr2⟩

theorem lf_al (A L X : Cx) : Eqv ((A + L) + -A + -X) (L + -X) :=
  ⟨RE.eqv [(A).re, (A).im, (L).re, (L).im, (X).re, (X).im]
      (e1 := (.add (.add (.add (.var 0) (.var 2)) (.neg (.var 0))) (.neg (.var 4))))
      (e2 := (.add (.var 2) (.neg (.var 4))))
      fun v => by qr2,
   RE.eqv [(A).re, (A).im, (L).re, (L).im, (X).re, (X).im]
      (e1 := (.add (.add (.add (.var 1) (.var 3)) (.neg (.var 1))) (.neg (.var 5))))
      (e2 := (.add (.var 3) (.neg (.var 5))))
      fun v => by qr2⟩


theorem lf_cc (C T : Cx) : Eqv (C + T * (C + -C)) (C) :=
  ⟨RE.eqv [(C).re, (C).im, (T).re, (T).im]
      (e1 := (.add (.var 0) (.add (.mul (.var 2) (.add (.var 0) (.neg (.var 0)))) (.neg (.mul (.var 3) (.add (.var 1) (.neg (.var 1))))))))
      (e2 := (.var 0))
      fun v => by qr2,
   RE.eqv [(C).re, (C).im, (T).re, (T).im]
      (e1 := (.add (.var 1) (.add (.mul (.var 2) (.add (.var 1) (.neg (.var 1)))) (.mul (.var 3) (.add (.var 0) (.neg (.var 0)))))))
      (e2 := (.var 1))
      fun v => by qr2⟩

theorem lf_zm (I : Cx) : Eqv (ofR (R.ofQ 0) * I) (ofR (R.ofQ 0)) :=
  ⟨RE.eqv [(I).re, (I).im]
      (e1 := (.add (.mul (.const 0) (.var 0)) (.neg (.mul (.const 0) (.var 1)))))
      (e2 := (.const 0))
      fun v => by qr2,
   RE.eqv [(I).re, (I).im]
      (e1 := (.add (.mul (.const 0) (.var 1)) (.mul (.const 0) (.var 0))))
      (e2 := (.const 0))
      fun v => by qr2⟩



theorem lf_1m (X : Cx) : Eqv (ofR (R.ofQ 1) * X) (X) :=
  ⟨RE.eqv [(X).re, (X).im]
      (e1 := (.add (.mul (.const 1) (.var 0)) (.neg (.mul (.const 0) (.var 1)))))
      (e2 := (.var 0))
      fun v => by qr2,
   RE.eqv [(X).re, (X).im]
      (e1 := (.add (.mul (.const 1) (.var 1)) (.mul (.const 0) (.var 0))))
      (e2 := (.var 1))
      fun v => by qr2⟩


theorem inv_one' (a : Apart0 (ofR (R.ofQ 1))) : Eqv (inv (ofR (R.ofQ 1)) a) (ofR (R.ofQ 1)) :=
  eqv_trans (eqv_symm (lf_1m _)) (mul_inv _ a)

/-- **`e^{Re w} ≤ ‖e^w‖`** (`|cos| + |sin| ≥ cos² + sin² = 1`). -/
theorem exp_re_le_norm (w : Cx) : R.Le (R.exp w.re) (norm (exp w)) := by
  have hc : R.Le (R.cos w.im * R.cos w.im) (R.abs (R.cos w.im)) :=
    R.le_trans (R.le_abs_self' _) (R.le_of_eqv_of_le (R.abs_mul_eqv _ _) (R.le_trans (R.mul_le_mul_left' (R.abs_nonneg _)
      (R.abs_cos_le_one _)) (R.le_of_eqv (RE.eqv [R.abs (R.cos w.im)] (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0)
        fun v => by qr2))))
  have hs : R.Le (R.sin w.im * R.sin w.im) (R.abs (R.sin w.im)) :=
    R.le_trans (R.le_abs_self' _) (R.le_of_eqv_of_le (R.abs_mul_eqv _ _) (R.le_trans (R.mul_le_mul_left' (R.abs_nonneg _)
      (R.abs_sin_le_one _)) (R.le_of_eqv (RE.eqv [R.abs (R.sin w.im)] (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0)
        fun v => by qr2))))
  have h1 : R.Le (R.ofQ 1) (R.abs (R.sin w.im) + R.abs (R.cos w.im)) :=
    R.le_of_eqv_of_le (R.eqv_symm (R.pyth w.im)) (R.add_le_add hs hc)
  have e : R.Eqv (norm (exp w)) (R.exp w.re * (R.abs (R.sin w.im) + R.abs (R.cos w.im))) := by
    show R.Eqv (R.abs (R.exp w.re * R.cos w.im) + R.abs (R.exp w.re * R.sin w.im)) _
    refine R.eqv_trans (R.add_respects (R.eqv_trans (R.abs_mul_eqv _ _) (R.mul_respects (R.abs_of_nonneg (R.exp_nonneg _))
      (R.eqv_refl _))) (R.eqv_trans (R.abs_mul_eqv _ _) (R.mul_respects (R.abs_of_nonneg (R.exp_nonneg _)) (R.eqv_refl _)))) ?_
    exact RE.eqv [R.exp w.re, R.abs (R.cos w.im), R.abs (R.sin w.im)]
      (e1 := .add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 2))) (e2 := .mul (.var 0) (.add (.var 2) (.var 1)))
      fun v => by qr2
  exact R.le_trans (R.le_of_eqv (RE.eqv [R.exp w.re] (e1 := .var 0) (e2 := .mul (.var 0) (.const 1)) fun v => by qr2))
    (R.le_trans (R.mul_le_mul_left' (R.exp_nonneg _) h1) (R.le_of_eqv (R.eqv_symm e)))

theorem ratio_gen (A B I : Cx) (h : Eqv (B * I) (ofR (R.ofQ 1))) : Eqv (ofR (R.ofQ 1) + (A + -B) * I) (A * I) :=
  eqv_trans (lf_ratio _ _ _) (eqv_trans (add_respects (eqv_refl _) (eqv_trans (add_respects (eqv_refl _)
    (neg_respects h)) (sub_self_zero _))) (eqv_symm (cz_eqv _)))

theorem norm_sub_comm' (z w : Cx) : R.Eqv (norm (w + -z)) (norm (z + -w)) :=
  R.eqv_trans (norm_respects (lf_sw _ _)) (norm_neg _)

/-- `‖Σ fᵢ − Σ gᵢ‖ ≤ n·c` when every `‖fᵢ − gᵢ‖ ≤ c`. -/
theorem esum_diff_le {f g : Nat → Cx} {c : R} (h : ∀ i, R.Le (norm (f i + -g i)) c) :
    ∀ n, R.Le (norm (esum f n + -esum g n)) (R.ofQ (mq n) * c)
  | 0 => R.le_trans (R.le_of_eqv (norm_zero_eqv (sub_self_zero _))) (R.le_of_eqv_of_le (RE.eqv [c] (e1 := .const 0)
      (e2 := .mul (.const (mq 0)) (.var 0)) fun v => by qrlf) (R.le_refl _))
  | n + 1 => R.le_of_eqv_of_le (norm_respects (lf_ad _ _ _ _)) (R.le_trans (norm_add_le _ _)
      (R.le_trans (R.add_le_add (esum_diff_le h n) (h n)) (R.le_of_eqv (RE.eqv [c]
        (e1 := .add (.mul (.const (mq n)) (.var 0)) (.var 0)) (e2 := .mul (.const (mq (n + 1))) (.var 0)) fun v => by qrlf))))

namespace LogHyp

variable (H : LogHyp)

theorem c0_D : DB H.c0 H.m H.c0 :=
  R.le_trans (R.le_of_eqv (norm_zero_eqv (sub_self_zero _))) (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _)))

theorem pS_diff {z z' : Cx} (i : Nat) : R.Le (norm (H.pS z i + -H.pS z' i)) (norm (z + -z')) :=
  R.le_of_eqv_of_le (norm_respects (lf_pz _ _ _ _)) (R.le_of_eqv_of_le (norm_tmul (H.tS_nonneg i) _)
    (R.le_trans (R.mul_le_mul_nonneg (R.ofQ_le (H.tS_le_one i)) (norm_nonneg _)) (R.le_of_eqv
      (RE.eqv [norm (z + -z')] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by qr2))))

theorem ratio_le2 {z : Cx} (hz : DB H.c0 H.m z) (i : Nat) :
    R.Le (norm (H.F (H.pS z (i + 1)) * inv (H.F (H.pS z i)) (H.apF (H.pS_D hz i)))) (R.ofQ (mq 2)) :=
  R.le_of_eqv_of_le (norm_respects (eqv_symm (H.ratio_eq hz i))) (R.le_trans (norm_add_le _ _) (R.le_trans
    (R.add_le_add (R.le_of_eqv norm_ofR_one) (H.uS_small hz i)) (R.le_trans (R.le_of_eqv (RE.eqv []
      (e1 := .add (.const 1) (.const (invSucc 1))) (e2 := .const (1 + invSucc 1)) fun _ => Q.eqv_refl _))
      (R.ofQ_le (by unfold Q.Le mq ofInt invSucc; decide)))))

/-- **The ratios are Lipschitz in `z`**. -/
theorem ratio_lip {z z' : Cx} (hz : DB H.c0 H.m z) (hz' : DB H.c0 H.m z') (i : Nat) :
    R.Le (norm (H.F (H.pS z (i + 1)) * inv (H.F (H.pS z i)) (H.apF (H.pS_D hz i)) +
        -(H.F (H.pS z' (i + 1)) * inv (H.F (H.pS z' i)) (H.apF (H.pS_D hz' i)))))
      (R.ofQ (mq (6 * (H.K + 1) * H.B)) * norm (z + -z')) := by
  have m1 := mul_inv _ (H.apF (H.pS_D hz i))
  have m2 : Eqv (inv (H.F (H.pS z' i)) (H.apF (H.pS_D hz' i)) * H.F (H.pS z' i)) (ofR (R.ofQ 1)) :=
    eqv_trans (mul_comm' _ _) (mul_inv _ _)
  have eX := lf_dr (H.F (H.pS z (i + 1))) (H.F (H.pS z' (i + 1))) (H.F (H.pS z i)) (H.F (H.pS z' i))
    (inv (H.F (H.pS z i)) (H.apF (H.pS_D hz i))) (inv (H.F (H.pS z' i)) (H.apF (H.pS_D hz' i)))
  have eD : Eqv (H.F (H.pS z (i + 1)) * inv (H.F (H.pS z i)) (H.apF (H.pS_D hz i)) +
        -(H.F (H.pS z' (i + 1)) * inv (H.F (H.pS z' i)) (H.apF (H.pS_D hz' i))))
      ((H.F (H.pS z (i + 1)) + -H.F (H.pS z' (i + 1))) * inv (H.F (H.pS z i)) (H.apF (H.pS_D hz i)) +
        (H.F (H.pS z' (i + 1)) * inv (H.F (H.pS z' i)) (H.apF (H.pS_D hz' i))) *
          ((H.F (H.pS z' i) + -H.F (H.pS z i)) * inv (H.F (H.pS z i)) (H.apF (H.pS_D hz i)))) := by
    refine eqv_symm (eqv_trans eX ?_)
    refine eqv_trans (add_respects (add_respects (eqv_refl _) (eqv_trans (mul_respects (eqv_refl _)
      (eqv_trans (add_respects m2 (eqv_refl _)) (sub_self_zero _))) (lf_mz _))) (neg_respects (eqv_trans
        (mul_respects (eqv_refl _) (eqv_trans (add_respects m1 (eqv_refl _)) (sub_self_zero _))) (lf_mz _)))) ?_
    exact ⟨RE.eqv [(H.F (H.pS z (i + 1)) * inv (H.F (H.pS z i)) (H.apF (H.pS_D hz i)) +
          -(H.F (H.pS z' (i + 1)) * inv (H.F (H.pS z' i)) (H.apF (H.pS_D hz' i)))).re]
        (e1 := .add (.add (.var 0) (.const 0)) (.neg (.const 0))) (e2 := .var 0) fun v => by qr2,
      RE.eqv [(H.F (H.pS z (i + 1)) * inv (H.F (H.pS z i)) (H.apF (H.pS_D hz i)) +
          -(H.F (H.pS z' (i + 1)) * inv (H.F (H.pS z' i)) (H.apF (H.pS_D hz' i)))).im]
        (e1 := .add (.add (.var 0) (.const 0)) (.neg (.const 0))) (e2 := .var 0) fun v => by qr2⟩
  have hI := norm_inv_le _ (H.apF (H.pS_D hz i))
  have hA : R.Le (norm (H.F (H.pS z (i + 1)) + -H.F (H.pS z' (i + 1)))) (R.ofQ (mq H.B) * norm (z + -z')) :=
    R.le_trans (H.lip _ _ (H.pS_D hz (i + 1)) (H.pS_D hz' (i + 1))) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (H.pS_diff _))
  have hB : R.Le (norm (H.F (H.pS z' i) + -H.F (H.pS z i))) (R.ofQ (mq H.B) * norm (z + -z')) :=
    R.le_trans (H.lip _ _ (H.pS_D hz' i) (H.pS_D hz i)) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
      (R.le_trans (H.pS_diff _) (R.le_of_eqv (norm_sub_comm' _ _))))
  have hn := norm_nonneg (z + -z')
  have hBn : R.Le (R.ofQ 0) (R.ofQ (mq H.B) * norm (z + -z')) := R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) hn
  refine R.le_of_eqv_of_le (norm_respects eD) (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add
    (R.le_trans (norm_mul_le _ _) (rmul_le2 hA hI hBn (norm_nonneg _)))
    (R.le_trans (norm_mul_le _ _) (rmul_le2 (H.ratio_le2 hz' i) (R.le_trans (norm_mul_le _ _) (rmul_le2 hB hI hBn (norm_nonneg _)))
      (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _)))) (R.le_of_eqv ?_)))
  exact RE.eqv [norm (z + -z')]
    (e1 := .add (.mul (.mul (.const (mq H.B)) (.var 0)) (.const (mq (2 * (H.K + 1)))))
      (.mul (.const (mq 2)) (.mul (.mul (.const (mq H.B)) (.var 0)) (.const (mq (2 * (H.K + 1)))))))
    (e2 := .mul (.const (mq (6 * (H.K + 1) * H.B))) (.var 0)) fun v => by qrlf

/-- **`L` is Lipschitz**. -/
theorem lgS_lip {z z' : Cx} (hz : DB H.c0 H.m z) (hz' : DB H.c0 H.m z') :
    R.Le (norm (H.lgS hz + -H.lgS hz'))
      (R.ofQ (mq (H.N + 1)) * (R.ofQ (mq (lgK 1 2)) * (R.ofQ (mq (6 * (H.K + 1) * H.B)) * norm (z + -z')))) := by
  refine esum_diff_le (fun i => ?_) (H.N + 1)
  refine R.le_trans (lg_lip (ld1p (H.uS_small hz' i)) (ld1p (H.uS_small hz i))) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
    (R.le_of_eqv_of_le (norm_respects (lf_r1 _ _)) ?_))
  refine R.le_of_eqv_of_le (norm_respects (eqv_symm (lf_r1 _ _))) (R.le_of_eqv_of_le (norm_respects (add_respects
    (H.ratio_eq hz i) (neg_respects (H.ratio_eq hz' i)))) (H.ratio_lip hz hz' i))

/-! ### Local additivity and the derivative -/

/-- `v = (F(z+h) − F(z))/F(z)`. -/
def vS {z h : Cx} (hz : DB H.c0 H.m z) : Cx := (H.F (z + h) + -H.F z) * inv (H.F z) (H.apF hz)

/-- The smallness index for `h`. -/
abbrev Mloc : Nat := (H.N + 1) * (lgK 1 2 * (6 * (H.K + 1) * H.B)) + lgK 1 2 * (2 * (H.K + 1) * H.B) +
  2 * (2 * (H.K + 1) * H.B) + 1

theorem vS_le {z h : Cx} (hz : DB H.c0 H.m z) (hzh : DB H.c0 H.m (z + h)) :
    R.Le (norm (H.vS (h := h) hz)) (R.ofQ (mq (2 * (H.K + 1) * H.B)) * norm h) := by
  refine R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 (R.le_trans (H.lip _ _ hzh hz) (R.mul_le_mul_left'
    (R.ofQ_le (ofInt_nonneg _)) (R.le_of_eqv (norm_respects (lf_zh _ _))))) (norm_inv_le _ _)
    (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _)) (norm_nonneg _)) (R.le_of_eqv ?_))
  exact RE.eqv [norm h] (e1 := .mul (.mul (.const (mq H.B)) (.var 0)) (.const (mq (2 * (H.K + 1)))))
    (e2 := .mul (.const (mq (2 * (H.K + 1) * H.B))) (.var 0)) fun v => by qrlf

theorem q_half (a M : Nat) (h : 2 * a + 1 ≤ M) : Q.Le (mq a * invSucc M) (invSucc 1) := by
  unfold Q.Le mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; omega

theorem mq_mul_inv (a M : Nat) : R.Eqv (R.ofQ (mq a) * R.ofQ (invSucc M)) (R.ofQ (mq a * invSucc M)) :=
  RE.eqv [] (e1 := .mul (.const (mq a)) (.const (invSucc M))) (e2 := .const (mq a * invSucc M)) fun _ => Q.eqv_refl _

theorem q_loc (a b c : Nat) : Q.Le (mq a * invSucc (a + b + c)) 1 := by
  unfold Q.Le mq ofInt invSucc; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl]; push_cast; omega

theorem vS_small {z h : Cx} (hz : DB H.c0 H.m z) (hzh : DB H.c0 H.m (z + h)) (hh : R.Le (norm h) (R.ofQ (invSucc H.Mloc))) :
    R.Le (norm (H.vS (h := h) hz)) (R.ofQ (invSucc 1)) :=
  R.le_trans (H.vS_le hz hzh) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hh) (R.le_trans
    (R.le_of_eqv (mq_mul_inv _ _)) (R.ofQ_le (q_half _ _ (by unfold Mloc; omega)))))

/-- **Local additivity**: `L(z+h) = L(z) + log(1 + v)` for `‖h‖ ≤ 1/(M_loc+1)`. -/
theorem lgS_add {z h : Cx} (hz : DB H.c0 H.m z) (hzh : DB H.c0 H.m (z + h)) (hh : R.Le (norm h) (R.ofQ (invSucc H.Mloc))) :
    Eqv (H.lgS hzh) (H.lgS hz + lgD 1 2 (ofR (R.ofQ 1) + H.vS (h := h) hz) (ld1p (H.vS_small hz hzh hh))) := by
  have hc := H.c0_D
  have e1 := H.exp_lgS hzh hc
  have e2 : Eqv (exp (H.lgS hz + lgD 1 2 (ofR (R.ofQ 1) + H.vS (h := h) hz) (ld1p (H.vS_small hz hzh hh))))
      (H.F (z + h) * inv (H.F H.c0) (H.apF hc)) :=
    eqv_trans (exp_add _ _) (eqv_trans (mul_respects (H.exp_lgS hz hc) (eqv_trans (Cx.exp_log _ _)
      (ratio_gen _ _ _ (mul_inv _ _)))) (eqv_trans (lf_tel _ _ _ _) (eqv_trans (mul_respects (eqv_refl _)
        (mul_inv _ _)) (lf_one _))))
  refine exp_inj_small (eqv_trans e1 (eqv_symm e2)) ?_
  have hL := H.lgS_lip hzh hz
  have hl1 := log1p_lip (H.vS_small hz hzh hh)
  have hv := H.vS_le hz hzh
  have hzh' : R.Eqv (norm (z + h + -z)) (norm h) := norm_respects (lf_zh _ _)
  have hn := norm_nonneg h
  have hsum : R.Le (norm (H.lgS hzh + -(H.lgS hz + lgD 1 2 (ofR (R.ofQ 1) + H.vS (h := h) hz) (ld1p (H.vS_small hz hzh hh)))))
      (R.ofQ (mq ((H.N + 1) * (lgK 1 2 * (6 * (H.K + 1) * H.B)) + lgK 1 2 * (2 * (H.K + 1) * H.B))) * norm h) := by
    refine R.le_of_eqv_of_le (norm_respects (lf_abc _ _ _)) (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add
      (R.le_trans hL (R.le_of_eqv (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _) (R.mul_respects
        (R.eqv_refl _) hzh'))))) (R.le_trans (R.le_of_eqv_of_le (norm_neg _) hl1) (R.mul_le_mul_left'
          (R.ofQ_le (ofInt_nonneg _)) hv))) (R.le_of_eqv ?_)))
    exact RE.eqv [norm h] (e1 := .add (.mul (.const (mq (H.N + 1))) (.mul (.const (mq (lgK 1 2)))
        (.mul (.const (mq (6 * (H.K + 1) * H.B))) (.var 0))))
        (.mul (.const (mq (lgK 1 2))) (.mul (.const (mq (2 * (H.K + 1) * H.B))) (.var 0))))
      (e2 := .mul (.const (mq ((H.N + 1) * (lgK 1 2 * (6 * (H.K + 1) * H.B)) + lgK 1 2 * (2 * (H.K + 1) * H.B)))) (.var 0))
      fun v => by qrlf
  have h1 : R.Le (norm (H.lgS hzh + -(H.lgS hz + lgD 1 2 (ofR (R.ofQ 1) + H.vS (h := h) hz) (ld1p (H.vS_small hz hzh hh)))))
      (R.ofQ 1) :=
    R.le_trans hsum (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hh) (R.le_trans (R.le_of_eqv
      (mq_mul_inv _ _)) (R.ofQ_le (q_loc _ _ _))))
  refine R.le_trans (abs_im_le (H.lgS hzh + -(H.lgS hz + lgD 1 2 (ofR (R.ofQ 1) + H.vS (h := h) hz) (ld1p (H.vS_small hz hzh hh)))))
    (R.le_trans h1 ?_)
  refine R.le_trans (R.le_trans (R.ofQ_le (show Q.Le 1 2 by decide)) R.two_le_pi) ?_
  exact R.le_trans (R.le_of_eqv (RE.eqv [R.pi] (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by qr2))
    (R.add_le_add (R.le_refl _) (R.ofQ_le (invSucc_nonneg 3)))

/-- The derivative index. -/
abbrev kkL (k : Nat) : Nat := 2 * (H.K + 1) * (H.B + 1) * (k + 1)

theorem mq_le_of' {a b : Nat} (h : a ≤ b) : Q.Le (mq a) (mq b) := by
  unfold Q.Le mq ofInt; simp only [show ((1 : Nat) : Int) = 1 from rfl]; push_cast; omega

theorem q_w0 (y W : Nat) : Q.Le (mq y * invSucc ((W + 1) * y)) (invSucc W) := by
  unfold Q.Le mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; iring_nf; omega

theorem q_w (x y W : Nat) (h : x ≤ y) : Q.Le (mq x * invSucc ((W + 1) * y)) (invSucc W) :=
  Q.le_trans (Q.mul_le_mul (ofInt_nonneg _) (mq_le_of' h) (invSucc_nonneg _) (Q.le_refl _)) (q_w0 y W)

theorem q_kk (c k : Nat) : Q.Le (invSucc (c * (k + 1)) * mq c) (invSucc k) := by
  unfold Q.Le mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; iring_nf; omega

/-- **`L′ = F′/F`**: the segment logarithm is a holomorphic logarithm of `F`. -/
theorem lgS_hasDeriv (F' : Cx → Cx) {ωF : Nat → Nat}
    (hder : HasDerivOnD (DB H.c0 H.m) (fun z _ => H.F z) (fun z _ => F' z) ωF) :
    HasDerivOnD (DB H.c0 H.m) (fun z hz => H.lgS hz) (fun z hz => F' z * inv (H.F z) (H.apF hz))
      (fun k => ωF (H.kkL k) + (lgW 1 2 (H.kkL k) + 1) * (2 * (H.K + 1) * (H.B + 1)) + H.Mloc) := by
  intro k z h hz hzh hh
  dsimp only at hh
  have h1 : R.Le (norm h) (R.ofQ (invSucc (ωF (H.kkL k)))) := R.le_trans hh (R.ofQ_le (invSucc_anti (by omega)))
  have h2 : R.Le (norm h) (R.ofQ (invSucc H.Mloc)) := R.le_trans hh (R.ofQ_le (invSucc_anti (by omega)))
  have h3 : R.Le (norm h) (R.ofQ (invSucc ((lgW 1 2 (H.kkL k) + 1) * (2 * (H.K + 1) * (H.B + 1))))) :=
    R.le_trans hh (R.ofQ_le (invSucc_anti (by omega)))
  have add := H.lgS_add hz hzh h2
  have hv := H.vS_le hz hzh
  have hvs : R.Le (norm (H.vS (h := h) hz)) (R.ofQ (invSucc (lgW 1 2 (H.kkL k)))) :=
    R.le_trans hv (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) h3) (R.le_trans (R.le_of_eqv (mq_mul_inv _ _))
      (R.ofQ_le (q_w _ _ _ (Nat.mul_le_mul_left _ (Nat.le_succ _))))))
  have dL := lg_hasDeriv 1 2 (H.kkL k) (ofR (R.ofQ 1)) (H.vS (h := h) hz) ld1 (ld1p (H.vS_small hz hzh h2)) hvs
  have dF := hder (H.kkL k) z h hz hzh h1
  have hI := norm_inv_le _ (H.apF hz)
  have b2 : R.Le (norm (H.vS (h := h) hz + -((F' z * inv (H.F z) (H.apF hz)) * h)))
      ((R.ofQ (invSucc (H.kkL k)) * norm h) * R.ofQ (mq (2 * (H.K + 1)))) :=
    R.le_of_eqv_of_le (norm_respects (lf_dv _ _ _ _ _)) (R.le_trans (norm_mul_le _ _) (rmul_le2 dF hI
      (R.mul_nonneg (R.ofQ_le (invSucc_nonneg _)) (norm_nonneg _)) (norm_nonneg _)))
  have e0 : Eqv (lgD 1 2 (ofR (R.ofQ 1) + H.vS (h := h) hz) (ld1p (H.vS_small hz hzh h2)) + -ofR (R.ofQ 0) +
        -(ofR (R.ofQ 1) * H.vS (h := h) hz))
      (lgD 1 2 (ofR (R.ofQ 1) + H.vS (h := h) hz) (ld1p (H.vS_small hz hzh h2)) + -lgD 1 2 (ofR (R.ofQ 1)) ld1 +
        -(inv (ofR (R.ofQ 1)) (apart_of_re ld1.1) * H.vS (h := h) hz)) :=
    add_respects (add_respects (eqv_refl _) (neg_respects (eqv_symm (log_one _))))
      (neg_respects (mul_respects (eqv_symm (inv_one' _)) (eqv_refl _)))
  have eL : Eqv (H.lgS hzh + -H.lgS hz + -((F' z * inv (H.F z) (H.apF hz)) * h))
      ((lgD 1 2 (ofR (R.ofQ 1) + H.vS (h := h) hz) (ld1p (H.vS_small hz hzh h2)) + -ofR (R.ofQ 0) +
        -(ofR (R.ofQ 1) * H.vS (h := h) hz)) + (H.vS (h := h) hz + -((F' z * inv (H.F z) (H.apF hz)) * h))) :=
    eqv_trans (add_respects (add_respects add (eqv_refl _)) (eqv_refl _)) (eqv_trans (lf_al _ _ _) (lf_sp _ _ _))
  refine R.le_of_eqv_of_le (norm_respects eL) (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add
    (R.le_of_eqv_of_le (norm_respects e0) (R.le_trans dL (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg _)) hv))) b2) ?_))
  refine R.le_trans (R.le_of_eqv (RE.eqv [norm h]
    (e1 := .add (.mul (.const (invSucc (H.kkL k))) (.mul (.const (mq (2 * (H.K + 1) * H.B))) (.var 0)))
      (.mul (.mul (.const (invSucc (H.kkL k))) (.var 0)) (.const (mq (2 * (H.K + 1))))))
    (e2 := .mul (.const (invSucc (H.kkL k) * mq (2 * (H.K + 1) * (H.B + 1)))) (.var 0)) fun v => by qrlf))
    (R.mul_le_mul_nonneg (R.ofQ_le (q_kk _ _)) (norm_nonneg _))

/-- **`L(c₀) = 0`.** -/
theorem lgS_c0 : Eqv (H.lgS H.c0_D) (ofR (R.ofQ 0)) := by
  have hp : ∀ j, Eqv (H.pS H.c0 j) H.c0 := fun j => lf_cc _ _
  have hu : ∀ i, Eqv (ofR (R.ofQ 1) + H.uS H.c0_D i) (ofR (R.ofQ 1)) := fun i =>
    eqv_trans (add_respects (eqv_refl _) (eqv_trans (mul_respects (eqv_trans (add_respects (H.hFe (eqv_trans (hp _)
      (eqv_symm (hp i)))) (eqv_refl _)) (sub_self_zero _)) (eqv_refl _)) (lf_zm _))) (eqv_symm (cz_eqv _))
  have ht : ∀ i, Eqv (lgD 1 2 (ofR (R.ofQ 1) + H.uS H.c0_D i) (ld1p (H.uS_small H.c0_D i))) (ofR (R.ofQ 0)) := fun i =>
    eqv_trans (lg_resp _ ld1 (hu i)) (log_one _)
  have key : ∀ n, Eqv (esum (fun i => lgD 1 2 (ofR (R.ofQ 1) + H.uS H.c0_D i) (ld1p (H.uS_small H.c0_D i))) n)
      (ofR (R.ofQ 0)) := fun n => by
    induction n with
    | zero => exact eqv_refl _
    | succ n ih => exact eqv_trans (add_respects ih (ht n)) (eqv_symm (cz_eqv _))
  exact key (H.N + 1)

/-- **`e^{Re L(z)} ≤ 2(K+1)A`** when `‖F(z)‖ ≤ A`. -/
theorem lgS_re_le {z : Cx} (hz : DB H.c0 H.m z) {A : Nat} (hA : R.Le (norm (H.F z)) (R.ofQ (mq A))) :
    R.Le (R.exp (H.lgS hz).re) (R.ofQ (mq (A * (2 * (H.K + 1))))) :=
  R.le_trans (exp_re_le_norm _) (R.le_of_eqv_of_le (norm_respects (H.exp_lgS hz H.c0_D)) (R.le_trans (norm_mul_le _ _)
    (R.le_trans (rmul_le2 hA (norm_inv_le _ _) (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _)) (R.le_of_eqv (RE.eqv []
      (e1 := .mul (.const (mq A)) (.const (mq (2 * (H.K + 1))))) (e2 := .const (mq (A * (2 * (H.K + 1))))) fun v => by qrlf)))))

end LogHyp

end Cx

end TDLean.Constructive
