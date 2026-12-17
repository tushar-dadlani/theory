/-
  TDLean.Constructive.CxZetaDerivAgree -- the continued `ζ'` agrees with `ζ'` on `Re s > 1`.

  * **Derivatives are unique** (`Cx.deriv_unique_core`): if `F, G` agree at `s` and `s + h` for
    a small real `h > 0` and both have derivatives there to accuracy `1/(k+1)`, then
    `‖F' − G'‖ ≤ 2/(k+1)`.
  * Points with `Re s > 1` stay in both domains when moved to the right (`Cx.zhalf_shift`,
    `Cx.pdom_of_zhalf`), and `ζ = ζ_C` there; so **`ζ'(s) = ζ_C'(s)`** for `zetaD` (the series
    `−Σ log n · n^{−s}`) and `zetaCD` (`−1/(s−1)² + η'`) (`Cx.zetaD_eq_zetaCD`), for any
    parameters of the continuation (`Cx.zetaCD_eqv`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxRHalf
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem du_alg (A0 A1 B0 B1 F G h : Cx) :
    Eqv ((F + -G) * h) ((-(A1 + -A0 + -(F * h)) + (B1 + -B0 + -(G * h))) +
      ((A1 + -B1) + -(A0 + -B0))) :=
  ⟨RE.eqv [A0.re, A0.im, A1.re, A1.im, B0.re, B0.im, B1.re, B1.im, F.re, F.im, G.re, G.im, h.re,
      h.im]
    (e1 := (.add (.mul (.add (.var 8) (.neg (.var 10))) (.var 12)) (.neg (.mul (.add (.var 9)
      (.neg (.var 11))) (.var 13)))))
    (e2 := (.add (.add (.neg (.add (.add (.var 2) (.neg (.var 0))) (.neg (.add (.mul (.var 8)
      (.var 12)) (.neg (.mul (.var 9) (.var 13))))))) (.add (.add (.var 6) (.neg (.var 4))) (.neg
      (.add (.mul (.var 10) (.var 12)) (.neg (.mul (.var 11) (.var 13))))))) (.add (.add (.var 2)
      (.neg (.var 6))) (.neg (.add (.var 0) (.neg (.var 4)))))))
    fun v => by qring,
  RE.eqv [A0.re, A0.im, A1.re, A1.im, B0.re, B0.im, B1.re, B1.im, F.re, F.im, G.re, G.im, h.re,
      h.im]
    (e1 := (.add (.mul (.add (.var 8) (.neg (.var 10))) (.var 13)) (.mul (.add (.var 9) (.neg
      (.var 11))) (.var 12))))
    (e2 := (.add (.add (.neg (.add (.add (.var 3) (.neg (.var 1))) (.neg (.add (.mul (.var 8)
      (.var 13)) (.mul (.var 9) (.var 12)))))) (.add (.add (.var 7) (.neg (.var 5))) (.neg (.add
      (.mul (.var 10) (.var 13)) (.mul (.var 11) (.var 12)))))) (.add (.add (.var 3) (.neg (.var
      7))) (.neg (.add (.var 1) (.neg (.var 5)))))))
    fun v => by qring⟩

/-- **Derivatives are unique**: agreement at `s` and `s + h` (`h = 1/(M+1)`) and derivatives to
  accuracy `1/(k+1)` give `‖F' − G'‖ ≤ 2/(k+1)`. -/
theorem deriv_unique_core {A0 A1 B0 B1 F G : Cx} {k M : Nat}
    (hA : R.Le (norm (A1 + -A0 + -(F * ofR (R.ofQ (invSucc M)))))
      (R.ofQ (invSucc k) * norm (ofR (R.ofQ (invSucc M)))))
    (hB : R.Le (norm (B1 + -B0 + -(G * ofR (R.ofQ (invSucc M)))))
      (R.ofQ (invSucc k) * norm (ofR (R.ofQ (invSucc M)))))
    (e1 : Eqv A1 B1) (e0 : Eqv A0 B0) :
    R.Le (norm (F + -G)) (R.ofQ (invSucc k + invSucc k)) := by
  have ht := R.abs_of_nonneg (R.ofQ_le (invSucc_nonneg M))
  have hT : R.Eqv (norm (ofR (R.ofQ (invSucc M)))) (R.ofQ (invSucc M)) :=
    R.eqv_trans (norm_ofR _) ht
  have hX : R.Eqv (norm ((F + -G) * ofR (R.ofQ (invSucc M))))
      (R.ofQ (invSucc M) * norm (F + -G)) :=
    R.eqv_trans (norm_respects (mul_comm _ _)) (R.eqv_trans (norm_ofR_mul _ _)
      (R.mul_respects ht (R.eqv_refl _)))
  have h0 : R.Le (norm ((A1 + -B1) + -(A0 + -B0))) (R.ofQ 0) :=
    R.le_of_eqv (norm_zero_eqv (eqv_trans (add_respects (eqv_trans (add_respects e1 (eqv_refl _))
      (sub_self_zero _)) (neg_respects (eqv_trans (add_respects e0 (eqv_refl _))
        (sub_self_zero _)))) (eqv_trans (add_respects (eqv_refl _) neg_zero_eqv) (zero_add' _))))
  have main : R.Le (R.ofQ (invSucc M) * norm (F + -G))
      ((R.ofQ (invSucc k) * R.ofQ (invSucc M) + R.ofQ (invSucc k) * R.ofQ (invSucc M)) +
        R.ofQ 0) :=
    R.le_of_eqv_of_le (R.eqv_symm hX) (R.le_of_eqv_of_le (norm_respects (du_alg A0 A1 B0 B1 F G _))
      (R.le_trans (norm_add_le _ _) (R.add_le_add (R.le_trans (norm_add_le _ _) (R.add_le_add
        (R.le_of_eqv_of_le (norm_neg _) (R.le_of_le_of_eqv hA (R.mul_respects (R.eqv_refl _) hT)))
        (R.le_of_le_of_eqv hB (R.mul_respects (R.eqv_refl _) hT)))) h0)))
  generalize norm (F + -G) = X at main ⊢
  refine R.le_of_eqv_of_le (RE.eqv [X] (e1 := .var 0)
    (e2 := .mul (.const (mq (M + 1))) (.mul (.const (invSucc M)) (.var 0))) fun v => by
      simp only [RE.ev]; generalize v 0 = y; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt,
        invSucc, Int.natCast_mul]; first | iring | (push_cast; iring))
    (R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _) main) (R.le_of_eqv (RE.eqv []
      (e1 := .mul (.const (mq (M + 1))) (.add (.add (.mul (.const (invSucc k)) (.const (invSucc M)))
        (.mul (.const (invSucc k)) (.const (invSucc M)))) (.const 0)))
      (e2 := .const (invSucc k + invSucc k)) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt,
          invSucc, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
          show (0 : Q).den = 1 from rfl]; first | iring | (push_cast; iring))))

/-! ## Moving right from `Re s > 1` -/

theorem zstrip_of_zhalf {j : Nat} {s : Cx} (hs : ZHalf j s) : ZStrip j s :=
  R.le_trans (R.le_of_eqv_of_le (RE.eqv [] (e1 := .const (invSucc j))
    (e2 := .add (.const 0) (.const (invSucc j))) fun v => by qringc)
    (R.add_le_add (R.ofQ_le (by unfold Q.Le; decide)) (R.le_refl _))) hs

theorem pdom_of_zhalf {j : Nat} {s : Cx} (hs : ZHalf j s) : PDom j s := by
  refine R.le_trans ?_ (R.le_trans (R.le_abs_self' _) (abs_re_le (s + -ofR (R.ofQ 1))))
  change R.Le (R.ofQ (invSucc j)) (s.re + -R.ofQ 1)
  refine R.le_trans ?_ (R.add_le_add hs (R.le_refl _))
  exact R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc j))
    (e2 := .add (.add (.const 1) (.const (invSucc j))) (.neg (.const 1))) fun v => by qringc)

theorem zhalf_shift {j : Nat} {s : Cx} (hs : ZHalf j s) (M : Nat) :
    ZHalf j (s + ofR (R.ofQ (invSucc M))) :=
  R.le_trans (R.le_of_eqv_of_le (R.eqv_symm (R.add_zero0 _)) (R.add_le_add hs
    (R.ofQ_le (invSucc_nonneg M)))) (R.le_refl _)

theorem norm_shift_le {s : Cx} {S : Nat} (hS : R.Le (norm s) (R.ofQ (mq S))) (M : Nat) :
    R.Le (norm (s + ofR (R.ofQ (invSucc M)))) (R.ofQ (mq (S + 1))) :=
  R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add hS (R.le_of_eqv (R.eqv_trans
    (norm_ofR _) (R.abs_of_nonneg (R.ofQ_le (invSucc_nonneg M)))))) (R.le_trans (R.add_le_add
      (R.le_refl _) (R.ofQ_le (invSucc_le_one M))) (R.le_of_eqv (RE.eqv []
        (e1 := .add (.const (mq S)) (.const 1)) (e2 := .const (mq (S + 1))) fun v => by qringc))))

theorem cdom_of_zhalf {j S : Nat} {s : Cx} (hs : ZHalf j s) (hS : R.Le (norm s) (R.ofQ (mq S))) :
    CDom j S j s :=
  ⟨⟨zstrip_of_zhalf hs, hS⟩, pdom_of_zhalf hs⟩

/-- `ζ'_C` does not depend on the parameters of the continuation. -/
theorem zetaCD_eqv {j S k j' S' k' : Nat} {s : Cx} (h : CDom j S k s) (h' : CDom j' S' k' s) :
    Eqv (zetaCD j S k s h) (zetaCD j' S' k' s h') :=
  add_respects (neg_respects (mul_respects (inv_unique (mul_inv _ _) (mul_inv _ _))
    (inv_unique (mul_inv _ _) (mul_inv _ _)))) (etaD_eqv _ _ _ _ (eqv_refl _))

theorem zetaD_eq_zetaCD_core {j S : Nat} {s : Cx} (hs : ZHalf j s)
    (hS : R.Le (norm s) (R.ofQ (mq S))) :
    Eqv (zetaD j s hs) (zetaCD j (S + 1) j s (cdom_of_zhalf hs (R.le_trans hS
      (R.ofQ_le (by unfold Q.Le mq ofInt; push_cast; omega))))) := by
  refine eqv_of_norm_sub (R.le_of_le_add_small (c := 2) fun k => ?_)
  have hS1 : R.Le (norm s) (R.ofQ (mq (S + 1))) :=
    R.le_trans hS (R.ofQ_le (by unfold Q.Le mq ofInt; push_cast; omega))
  obtain ⟨M, hM1, hM2⟩ : ∃ M, zC j * (k + 1) + (4 * j + 3) ≤ M ∧
      zpC j (S + 1) j * (k + 1) + (4 * j + 3) ≤ M :=
    ⟨_, Nat.le_add_right _ _, Nat.le_add_left _ _⟩
  have hn : R.Le (norm (ofR (R.ofQ (invSucc M)))) (R.ofQ (invSucc M)) :=
    R.le_of_eqv (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (R.ofQ_le (invSucc_nonneg M))))
  have hsh := zhalf_shift hs M
  have hC := cdom_of_zhalf hs hS1
  have hCh := cdom_of_zhalf hsh (norm_shift_le hS M)
  have hA := zeta_hasDeriv j k s _ hs hsh (R.le_trans hn (R.ofQ_le (invSucc_anti hM1)))
  have hB := zetaC_hasDeriv j (S + 1) j k s _ hC hCh (R.le_trans hn (R.ofQ_le (invSucc_anti hM2)))
  have e1 := zeta_eqv_zetaC hsh hCh.1.1 hCh.1.2 ⟨j, hCh.2⟩
  have e0 := zeta_eqv_zetaC hs hC.1.1 hC.1.2 ⟨j, hC.2⟩
  exact R.le_trans (deriv_unique_core hA hB e1 e0) (R.le_of_eqv (RE.eqv []
    (e1 := .const (invSucc k + invSucc k))
    (e2 := .add (.const 0) (.const (ofInt ((2 : Nat) : Int) * invSucc k))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, ofInt,
        invSucc, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; first | iring | (push_cast; iring)))

/-- **`ζ'(s) = ζ_C'(s)` on `Re s > 1`**: the series `−Σ log n · n^{−s}` equals the derivative
  `−1/(s−1)² + η'(s)` of the continuation, for any parameters of the latter. -/
theorem zetaD_eq_zetaCD {j j' S' k' : Nat} {s : Cx} (hs : ZHalf j s) (hC : CDom j' S' k' s) :
    Eqv (zetaD j s hs) (zetaCD j' S' k' s hC) :=
  eqv_trans (zetaD_eq_zetaCD_core hs hC.1.2) (zetaCD_eqv _ _)

end Cx

end TDLean.Constructive
