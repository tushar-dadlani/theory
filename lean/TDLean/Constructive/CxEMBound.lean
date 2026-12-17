/-
  TDLean.Constructive.CxEMBound -- **`|F(s, L)| ≤ C(S) ((S+2) L)⁵`**, the size of the Euler–Maclaurin
  remainder function.

  `F − T₄F = Σᵢ cᵢ (e^{βᵢL} − T₄(βᵢL))` (`Cx.emFT_alg`) and `T₄F = 0` (`Cx.emT_zero`); each remainder is
  `≤ |βᵢL|⁵ e^{|βᵢL|}` (`Cx.exp_remK`), `|βᵢ| ≤ S + 2`, and the coefficients are `≤ (S+1) + 2S(S+1) + 1`
  (`Cx.emc_bd`). So for `‖s‖ ≤ S`, `0 ≤ L`, `(S + 2) L ≤ 1`: **`‖F(s, L)‖ ≤ 5·C_S·e·((S+2)L)⁵`**
  (`Cx.emF_bd`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxEMTaylor
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem emFT_alg (c0 c1 c2 c3 c4 c5 E1 E2 E3 E4 E5 T1 T2 T3 T4 T5 : Cx) :
    Eqv (c0 + c1 * E1 + c2 * E2 + c3 * E3 + c4 * E4 + c5 * E5 + -(c0 + c1 * T1 + c2 * T2 + c3 * T3 + c4 * T4 + c5 * T5))
      (c1 * (E1 + -T1) + c2 * (E2 + -T2) + c3 * (E3 + -T3) + c4 * (E4 + -T4) + c5 * (E5 + -T5)) :=
  ⟨RE.eqv [c0.re, c0.im, c1.re, c1.im, c2.re, c2.im, c3.re, c3.im, c4.re, c4.im, c5.re, c5.im, E1.re, E1.im, E2.re, E2.im, E3.re, E3.im, E4.re, E4.im, E5.re, E5.im, T1.re, T1.im, T2.re, T2.im, T3.re, T3.im, T4.re, T4.im, T5.re, T5.im]
    (e1 := (.add (.add (.add (.add (.add (.add (.var 0) (.add (.mul (.var 2) (.var 12)) (.neg (.mul (.var 3) (.var 13))))) (.add (.mul (.var 4) (.var 14)) (.neg (.mul (.var 5) (.var 15))))) (.add (.mul (.var 6) (.var 16)) (.neg (.mul (.var 7) (.var 17))))) (.add (.mul (.var 8) (.var 18)) (.neg (.mul (.var 9) (.var 19))))) (.add (.mul (.var 10) (.var 20)) (.neg (.mul (.var 11) (.var 21))))) (.neg (.add (.add (.add (.add (.add (.var 0) (.add (.mul (.var 2) (.var 22)) (.neg (.mul (.var 3) (.var 23))))) (.add (.mul (.var 4) (.var 24)) (.neg (.mul (.var 5) (.var 25))))) (.add (.mul (.var 6) (.var 26)) (.neg (.mul (.var 7) (.var 27))))) (.add (.mul (.var 8) (.var 28)) (.neg (.mul (.var 9) (.var 29))))) (.add (.mul (.var 10) (.var 30)) (.neg (.mul (.var 11) (.var 31))))))))
    (e2 := (.add (.add (.add (.add (.add (.mul (.var 2) (.add (.var 12) (.neg (.var 22)))) (.neg (.mul (.var 3) (.add (.var 13) (.neg (.var 23)))))) (.add (.mul (.var 4) (.add (.var 14) (.neg (.var 24)))) (.neg (.mul (.var 5) (.add (.var 15) (.neg (.var 25))))))) (.add (.mul (.var 6) (.add (.var 16) (.neg (.var 26)))) (.neg (.mul (.var 7) (.add (.var 17) (.neg (.var 27))))))) (.add (.mul (.var 8) (.add (.var 18) (.neg (.var 28)))) (.neg (.mul (.var 9) (.add (.var 19) (.neg (.var 29))))))) (.add (.mul (.var 10) (.add (.var 20) (.neg (.var 30)))) (.neg (.mul (.var 11) (.add (.var 21) (.neg (.var 31)))))))) fun v => by qringc,
  RE.eqv [c0.re, c0.im, c1.re, c1.im, c2.re, c2.im, c3.re, c3.im, c4.re, c4.im, c5.re, c5.im, E1.re, E1.im, E2.re, E2.im, E3.re, E3.im, E4.re, E4.im, E5.re, E5.im, T1.re, T1.im, T2.re, T2.im, T3.re, T3.im, T4.re, T4.im, T5.re, T5.im]
    (e1 := (.add (.add (.add (.add (.add (.add (.var 1) (.add (.mul (.var 2) (.var 13)) (.mul (.var 3) (.var 12)))) (.add (.mul (.var 4) (.var 15)) (.mul (.var 5) (.var 14)))) (.add (.mul (.var 6) (.var 17)) (.mul (.var 7) (.var 16)))) (.add (.mul (.var 8) (.var 19)) (.mul (.var 9) (.var 18)))) (.add (.mul (.var 10) (.var 21)) (.mul (.var 11) (.var 20)))) (.neg (.add (.add (.add (.add (.add (.var 1) (.add (.mul (.var 2) (.var 23)) (.mul (.var 3) (.var 22)))) (.add (.mul (.var 4) (.var 25)) (.mul (.var 5) (.var 24)))) (.add (.mul (.var 6) (.var 27)) (.mul (.var 7) (.var 26)))) (.add (.mul (.var 8) (.var 29)) (.mul (.var 9) (.var 28)))) (.add (.mul (.var 10) (.var 31)) (.mul (.var 11) (.var 30)))))))
    (e2 := (.add (.add (.add (.add (.add (.mul (.var 2) (.add (.var 13) (.neg (.var 23)))) (.mul (.var 3) (.add (.var 12) (.neg (.var 22))))) (.add (.mul (.var 4) (.add (.var 15) (.neg (.var 25)))) (.mul (.var 5) (.add (.var 14) (.neg (.var 24)))))) (.add (.mul (.var 6) (.add (.var 17) (.neg (.var 27)))) (.mul (.var 7) (.add (.var 16) (.neg (.var 26)))))) (.add (.mul (.var 8) (.add (.var 19) (.neg (.var 29)))) (.mul (.var 9) (.add (.var 18) (.neg (.var 28)))))) (.add (.mul (.var 10) (.add (.var 21) (.neg (.var 31)))) (.mul (.var 11) (.add (.var 20) (.neg (.var 30))))))) fun v => by qringc⟩

theorem norm_q_le2 : R.Le (norm (ofR (R.ofQ 2))) (R.ofQ (mq 2)) :=
  R.le_of_eqv_of_le (R.eqv_trans (norm_ofR _) (R.abs_ofQ_eqv _)) (R.ofQ_le (by unfold Q.Le Q.abs mq ofInt; decide))

theorem norm_q_le1 {q : Q} (h : Q.Le (Q.abs q) (mq 1)) : R.Le (norm (ofR (R.ofQ q))) (R.ofQ (mq 1)) :=
  R.le_of_eqv_of_le (R.eqv_trans (norm_ofR _) (R.abs_ofQ_eqv _)) (R.ofQ_le h)

/-- The coefficient bound `(S+1) + 2S(S+1) + 1`. -/
abbrev emCB (S : Nat) : Nat := (S + 1) + (S * (S + 1) + S * (S + 1)) + 1

section B
variable {S : Nat} {s : Cx} (hS : R.Le (norm s) (R.ofQ (mq S)))

include hS in
theorem sm1_bd : R.Le (norm (s + -ofR (R.ofQ 1))) (R.ofQ (mq (S + 1))) :=
  R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add hS (R.le_of_eqv_of_le (norm_neg _) one_le_mq1))
    (R.le_of_eqv (mq_addR _ _)))

include hS in
theorem emA_bd : R.Le (norm (emA s)) (R.ofQ (mq (S + 1))) :=
  R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 (sm1_bd hS) (norm_q_le1 (by unfold Q.Le Q.abs mq ofInt invSucc; decide))
    (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _)) (R.le_of_eqv (R.eqv_trans (mq_mul _ _) (R.ofQ_eqv (by
      unfold Q.Eqv mq ofInt; simp only [Int.natCast_mul]; first | iring | (push_cast; iring))))))

include hS in
theorem emB_bd : R.Le (norm (emB s)) (R.ofQ (mq (S * (S + 1)))) :=
  R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 (R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 hS (sm1_bd hS)
    (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _)) (R.le_of_eqv (mq_mul _ _))))
    (norm_q_le1 (by unfold Q.Le Q.abs mq ofInt invSucc; decide)) (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _))
    (R.le_of_eqv (R.eqv_trans (mq_mul _ _) (R.ofQ_eqv (by unfold Q.Eqv mq ofInt; simp only [Int.natCast_mul]; first | iring | (push_cast; iring))))))

include hS in
theorem emc_gen {x : Cx} (h : R.Le (norm x) (norm (emA s) + (norm (emB s) + norm (emB s)) + R.ofQ (mq 1))) :
    R.Le (norm x) (R.ofQ (mq (emCB S))) :=
  R.le_trans h (R.le_trans (R.add_le_add (R.add_le_add (emA_bd hS) (R.add_le_add (emB_bd hS) (emB_bd hS))) (R.le_refl _))
    (R.le_of_eqv (R.eqv_trans (R.add_respects (R.eqv_trans (R.add_respects (R.eqv_refl _) (mq_addR _ _)) (mq_addR _ _))
      (R.eqv_refl _)) (mq_addR _ _))))

theorem nadd3 (a b c : Cx) : R.Le (norm (a + b + c)) (norm a + norm b + norm c) :=
  R.le_trans (norm_add_le _ _) (R.add_le_add (norm_add_le _ _) (R.le_refl _))

theorem nneg (a : Cx) : R.Eqv (norm (-a)) (norm a) := norm_neg a

theorem le_add_nn {x y : R} (hy : R.Le (R.ofQ 0) y) : R.Le x (x + y) :=
  R.le_trans (R.le_of_eqv (RE.eqv [x] (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by qringc))
    (R.add_le_add (R.le_refl _) hy)

theorem le_add_nn' {x y : R} (hy : R.Le (R.ofQ 0) y) : R.Le x (y + x) :=
  R.le_trans (R.le_of_eqv (RE.eqv [x] (e1 := .var 0) (e2 := .add (.const 0) (.var 0)) fun v => by qringc))
    (R.add_le_add hy (R.le_refl _))

include hS in
theorem emc_bd : R.Le (norm (emc0 s)) (R.ofQ (mq (emCB S))) ∧ R.Le (norm (emc1 s)) (R.ofQ (mq (emCB S))) ∧
    R.Le (norm (emc2 s)) (R.ofQ (mq (emCB S))) ∧ R.Le (norm (emc3 s)) (R.ofQ (mq (emCB S))) ∧
    R.Le (norm (emc4 s)) (R.ofQ (mq (emCB S))) ∧ R.Le (norm (emc5 s)) (R.ofQ (mq (emCB S))) := by
  have hA := norm_nonneg (emA s)
  have hB := norm_nonneg (emB s)
  have h1 : R.Le (norm (ofR (R.ofQ 1))) (R.ofQ (mq 1)) := one_le_mq1
  have z1 : R.Le (R.ofQ 0) (R.ofQ (mq 1)) := R.ofQ_le (ofInt_nonneg _)
  have hBB : R.Le (norm (emB s)) (norm (emB s) + norm (emB s)) := le_add_nn hB
  have hBB0 : R.Le (R.ofQ 0) (norm (emB s) + norm (emB s)) := R.add_nn hB hB
  have hA0 : R.Le (R.ofQ 0) (norm (emA s) + (norm (emB s) + norm (emB s))) := R.add_nn hA hBB0
  refine ⟨emc_gen hS ?_, emc_gen hS ?_, emc_gen hS ?_, emc_gen hS ?_, emc_gen hS ?_, emc_gen hS ?_⟩
  · exact R.le_trans (nadd3 _ _ _) (R.add_le_add (R.add_le_add (R.le_of_eqv (nneg _)) (R.le_trans (R.le_of_eqv (nneg _)) hBB))
      (R.le_of_eqv_of_le (nneg _) h1))
  · exact R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (R.le_refl _) (norm_add_le _ _)) (le_add_nn z1))
  · exact R.le_trans (R.le_of_eqv (nneg _)) (R.le_trans hBB (R.le_trans (le_add_nn' hA) (le_add_nn z1)))
  · exact R.le_trans (nadd3 _ _ _) (R.add_le_add (R.add_le_add (R.le_refl _) hBB) h1)
  · exact R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (R.le_of_eqv (nneg _)) (R.le_trans (R.le_of_eqv (nneg _))
      (norm_add_le _ _))) (le_add_nn z1))
  · exact R.le_trans hBB (R.le_trans (le_add_nn' hA) (le_add_nn z1))

end B

/-- One remainder term: `‖c (e^{βL} − T₄(βL))‖ ≤ C · ((S+2)L)⁵ e`. -/
theorem emterm_bd {c β : Cx} {L : R} {CB S : Nat} (hc : R.Le (norm c) (R.ofQ (mq CB)))
    (hβ : R.Le (norm β) (R.ofQ (mq (S + 2)))) (hL0 : R.Le (R.ofQ 0) L)
    (hSL : R.Le (R.ofQ (mq (S + 2)) * L) (R.ofQ (mq 1))) :
    R.Le (norm (c * (exp (β * ofR L) + -psumN ecoef (β * ofR L) 4)))
      (R.ofQ (mq CB) * (R.pw (R.ofQ (mq (S + 2)) * L) 5 * R.ofQ (mq (eB 1)))) := by
  have hw : R.Le (norm (β * ofR L)) (R.ofQ (mq (S + 2)) * L) :=
    R.le_trans (norm_mul_le _ _) (rmul_le2 hβ (R.le_of_eqv (R.eqv_trans (norm_ofR L) (R.abs_of_nonneg hL0)))
      (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _))
  have hr := exp_remK (β * ofR L) 4
  have hp := R.pw_mono (norm_nonneg _) hw 5
  have he : R.Le (R.exp (norm (β * ofR L))) (R.ofQ (mq (eB 1))) :=
    R.le_trans (R.exp_mono (R.le_trans hw hSL)) (R.le_trans (R.le_abs_self' _) (R.abs_le_bound _))
  have hP0 := R.pw_nonneg (norm_nonneg (β * ofR L)) 5
  have hE0 := R.exp_nonneg (norm (β * ofR L))
  exact R.le_trans (norm_mul_le _ _) (rmul_le2 hc (R.le_trans hr (rmul_le2 hp he
    (R.pw_nonneg (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) hL0) 5) hE0)) (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _))

theorem sub_zero_alg (x z : Cx) (h : Eqv z (ofR (R.ofQ 0))) : Eqv x (x + -z) :=
  eqv_trans (show Eqv x (x + -ofR (R.ofQ 0)) from ⟨RE.eqv [x.re] (e1 := .var 0) (e2 := .add (.var 0) (.neg (.const 0)))
      fun v => by qringc, RE.eqv [x.im] (e1 := .var 0) (e2 := .add (.var 0) (.neg (.const 0))) fun v => by qringc⟩)
    (add_respects (eqv_refl _) (neg_respects (eqv_symm h)))

/-- **`‖F(s, L)‖ ≤ 5 C_S e ((S+2)L)⁵`** for `‖s‖ ≤ S`, `0 ≤ L`, `(S+2)L ≤ 1`. -/
theorem emF_bd {S : Nat} {s : Cx} (hS : R.Le (norm s) (R.ofQ (mq S))) {L : R} (hL0 : R.Le (R.ofQ 0) L)
    (hSL : R.Le (R.ofQ (mq (S + 2)) * L) (R.ofQ (mq 1))) :
    R.Le (norm (emF s L)) (R.ofQ (mq (5 * (emCB S * eB 1))) * R.pw (R.ofQ (mq (S + 2)) * L) 5) := by
  obtain ⟨_, c1, c2, c3, c4, c5⟩ := emc_bd hS
  have b1 : R.Le (norm emb1) (R.ofQ (mq (S + 2))) := R.le_trans one_le_mq1 (mqle (by omega))
  have b2 : R.Le (norm emb2) (R.ofQ (mq (S + 2))) :=
    R.le_trans (norm_q_le2) (mqle (by omega))
  have b3 : R.Le (norm (emb3 s)) (R.ofQ (mq (S + 2))) :=
    R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add one_le_mq1 (R.le_of_eqv_of_le (norm_neg _) hS))
      (R.le_trans (R.le_of_eqv (mq_addR _ _)) (mqle (by omega))))
  have b4 : R.Le (norm (emb4 s)) (R.ofQ (mq (S + 2))) := R.le_of_eqv_of_le (norm_neg _) (R.le_trans hS (mqle (by omega)))
  have b5 : R.Le (norm (emb5 s)) (R.ofQ (mq (S + 2))) :=
    R.le_of_eqv_of_le (norm_neg _) (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add hS one_le_mq1)
      (R.le_trans (R.le_of_eqv (mq_addR _ _)) (mqle (by omega)))))
  refine R.le_of_eqv_of_le (norm_respects (eqv_trans (sub_zero_alg _ _ (emT_zero s L)) (emFT_alg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)))
    (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (R.le_trans (norm_add_le _ _) (R.add_le_add
      (R.le_trans (norm_add_le _ _) (R.add_le_add (R.le_trans (norm_add_le _ _) (R.add_le_add
        (emterm_bd c1 b1 hL0 hSL) (emterm_bd c2 b2 hL0 hSL))) (emterm_bd c3 b3 hL0 hSL))) (emterm_bd c4 b4 hL0 hSL)))
      (emterm_bd c5 b5 hL0 hSL)) (R.le_of_eqv ?_)))
  exact RE.eqv [R.pw (R.ofQ (mq (S + 2)) * L) 5]
    (e1 := .add (.add (.add (.add (.mul (.const (mq (emCB S))) (.mul (.var 0) (.const (mq (eB 1)))))
      (.mul (.const (mq (emCB S))) (.mul (.var 0) (.const (mq (eB 1))))))
      (.mul (.const (mq (emCB S))) (.mul (.var 0) (.const (mq (eB 1))))))
      (.mul (.const (mq (emCB S))) (.mul (.var 0) (.const (mq (eB 1))))))
      (.mul (.const (mq (emCB S))) (.mul (.var 0) (.const (mq (eB 1))))))
    (e2 := .mul (.const (mq (5 * (emCB S * eB 1)))) (.var 0)) fun v => by
      generalize emCB S = C; generalize eB 1 = E; qringc

end Cx

end TDLean.Constructive
