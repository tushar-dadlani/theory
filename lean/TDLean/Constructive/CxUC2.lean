/-
  TDLean.Constructive.CxUC2 -- **Joint uniform continuity, algebra**.

  Products of bounded jointly uniformly continuous functions (`Cx.uc2_mul`), functions of one variable
  (`Cx.uc2_t`, `Cx.uc2_s`), and the phase `e^{its/2}` (`Cx.uc2_phase`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxHardyXi
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem mul4_alg (a b c d : Cx) : Eqv (a * b + -(c * d)) ((a + -c) * b + c * (b + -d)) :=
  ⟨RE.eqv [a.re, a.im, b.re, b.im, c.re, c.im, d.re, d.im]
      (e1 := .add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3))))
        (.neg (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7))))))
      (e2 := .add (.add (.mul (.add (.var 0) (.neg (.var 4))) (.var 2)) (.neg (.mul (.add (.var 1) (.neg (.var 5))) (.var 3))))
        (.add (.mul (.var 4) (.add (.var 2) (.neg (.var 6)))) (.neg (.mul (.var 5) (.add (.var 3) (.neg (.var 7)))))))
      fun v => by qring,
    RE.eqv [a.re, a.im, b.re, b.im, c.re, c.im, d.re, d.im]
      (e1 := .add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2)))
        (.neg (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6)))))
      (e2 := .add (.add (.mul (.add (.var 0) (.neg (.var 4))) (.var 3)) (.mul (.add (.var 1) (.neg (.var 5))) (.var 2)))
        (.add (.mul (.var 4) (.add (.var 3) (.neg (.var 7)))) (.mul (.var 5) (.add (.var 2) (.neg (.var 6))))))
      fun v => by qring⟩

theorem u2_small {x : R} {B k : Nat} (hx : R.Le x (R.ofQ (invSucc (2 * (B + 1) * (k + 1))))) (hx0 : R.Le (R.ofQ 0) x) :
    R.Le (R.ofQ (mq B) * x) (R.ofQ (invSucc (2 * k + 1))) := by
  refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hx) (R.le_trans (R.le_of_eqv (RE.eqv []
    (e1 := .mul (.const (mq B)) (.const (invSucc (2 * (B + 1) * (k + 1))))) (e2 := .const (mq B * invSucc (2 * (B + 1) * (k + 1))))
    fun _ => Q.eqv_refl _)) (R.ofQ_le ?_))
  unfold Q.Le mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast
  iring_nf
  have p1 : (0 : Int) ≤ (B : Int) * (k : Int) := Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  omega

section
variable {f g : R → R → Cx} {M : Nat} {ω1 ω2 : Nat → Nat} {Bf Bg : Nat}

/-- **Products of bounded jointly uniformly continuous functions.** -/
theorem uc2_mul (hf : UC2 f M ω1) (hg : UC2 g M ω2)
    (hBf : ∀ t s, R.Le (R.abs t) (R.ofQ (mq M)) → R.Le (R.abs s) (R.ofQ (mq M)) → R.Le (norm (f t s)) (R.ofQ (mq Bf)))
    (hBg : ∀ t s, R.Le (R.abs t) (R.ofQ (mq M)) → R.Le (R.abs s) (R.ofQ (mq M)) → R.Le (norm (g t s)) (R.ofQ (mq Bg))) :
    UC2 (fun t s => f t s * g t s) M (fun k => ω1 (2 * (Bg + 1) * (k + 1)) + ω2 (2 * (Bf + 1) * (k + 1))) := by
  intro k t t' v v' ht ht' hv hv' htt hvv
  have e1 := hf (2 * (Bg + 1) * (k + 1)) t t' v v' ht ht' hv hv'
    (R.le_trans htt (R.ofQ_le (invSucc_anti (Nat.le_add_right _ _))))
    (R.le_trans hvv (R.ofQ_le (invSucc_anti (Nat.le_add_right _ _))))
  have e2 := hg (2 * (Bf + 1) * (k + 1)) t t' v v' ht ht' hv hv'
    (R.le_trans htt (R.ofQ_le (invSucc_anti (Nat.le_add_left _ _))))
    (R.le_trans hvv (R.ofQ_le (invSucc_anti (Nat.le_add_left _ _))))
  refine R.le_of_eqv_of_le (norm_respects (mul4_alg _ _ _ _)) (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add
    (R.le_trans (norm_mul_le _ _) (R.le_trans (R.le_of_eqv (R.mul_comm _ _)) (R.le_trans
      (R.mul_le_mul_nonneg (hBg t v ht hv) (norm_nonneg _)) (u2_small e1 (norm_nonneg _)))))
    (R.le_trans (norm_mul_le _ _) (R.le_trans (R.mul_le_mul_nonneg (hBf t' v' ht' hv') (norm_nonneg _))
      (u2_small e2 (norm_nonneg _))))) (R.le_of_eqv ?_)))
  exact RE.eqv [] (e1 := .add (.const (invSucc (2 * k + 1))) (.const (invSucc (2 * k + 1)))) (e2 := .const (invSucc k))
    fun v => by simp only [RE.ev]; exact invSucc_double k

end

theorem uc2_of_t {f : R → Cx} {M : Nat} {ω : Nat → Nat} (hf : UCI f M ω) : UC2 (fun t _ => f t) M ω :=
  fun k t t' _ _ ht ht' _ _ htt _ => hf k t t' ht ht' htt

theorem uc2_of_s {f : R → Cx} {M : Nat} {ω : Nat → Nat} (hf : UCI f M ω) : UC2 (fun _ s => f s) M ω :=
  fun k _ _ v v' _ _ hv hv' _ hvv => hf k v v' hv hv' hvv

/-- `e^{itx/2}`. -/
abbrev phH (t x : R) : Cx := exp (cHt t * ofR x)

theorem phH_norm (t x : R) : R.Le (norm (phH t x)) (R.ofQ (mq 2)) := by
  refine R.le_trans (norm_exp_le2 _) (R.le_of_eqv_of_le (R.mul_respects (R.eqv_refl _) (R.exp_respects ?_))
    (R.le_of_eqv (R.eqv_trans (R.mul_respects (R.eqv_refl _) R.exp_zero) (RE.eqv [] (e1 := .mul (.const (mq 2)) (.const 1))
      (e2 := .const (mq 2)) fun v => by simp only [RE.ev]; decide))))
  exact RE.eqv [t, x] (e1 := .add (.mul (.const 0) (.var 1)) (.neg (.mul (.mul (.const (invSucc 1)) (.var 0)) (.const 0))))
    (e2 := .const 0) fun v => by simp only [RE.ev]; qeq

/-- The modulus of the phase on `[−M, M]²`. -/
abbrev ωph (M : Nat) (k : Nat) : Nat := 2 * (1 + 1 * eB 1) * (M + 1) * (k + 1)

theorem ph_diff (t t' v v' : R) : Eqv (cHt t * ofR v + -(cHt t' * ofR v'))
    ⟨R.ofQ 0, R.ofQ (invSucc 1) * (t * (v + -v') + (t + -t') * v')⟩ :=
  ⟨RE.eqv [t, t', v, v'] (e1 := .add (.add (.mul (.const 0) (.var 2)) (.neg (.mul (.mul (.const (invSucc 1)) (.var 0)) (.const 0))))
      (.neg (.add (.mul (.const 0) (.var 3)) (.neg (.mul (.mul (.const (invSucc 1)) (.var 1)) (.const 0))))))
      (e2 := .const 0) fun v => by simp only [RE.ev]; qeq,
    RE.eqv [t, t', v, v'] (e1 := .add (.add (.mul (.const 0) (.const 0)) (.mul (.mul (.const (invSucc 1)) (.var 0)) (.var 2)))
      (.neg (.add (.mul (.const 0) (.const 0)) (.mul (.mul (.const (invSucc 1)) (.var 1)) (.var 3)))))
      (e2 := .mul (.const (invSucc 1)) (.add (.mul (.var 0) (.add (.var 2) (.neg (.var 3)))) (.mul (.add (.var 0) (.neg (.var 1))) (.var 3))))
      fun v => by simp only [RE.ev]; qeq⟩

theorem uc2_phase (M : Nat) : UC2 phH M (ωph M) := by
  intro k t t' v v' ht ht' hv hv' htt hvv
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = invSucc (ωph M k) := ⟨_, rfl⟩
  rw [← hδ] at htt hvv
  have hδ0 : Q.Le 0 δ := by rw [hδ]; exact invSucc_nonneg _
  have e : Eqv (cHt t * ofR v + -(cHt t' * ofR v'))
      ⟨R.ofQ 0, R.ofQ (invSucc 1) * (t * (v + -v') + (t + -t') * v')⟩ := ph_diff t t' v v'
  have hMd : Q.Le (mq M * δ) (mq 1) := by
    rw [hδ]; unfold ωph; generalize eB 1 = E
    unfold Q.Le mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast
    iring_nf
    have p1 : (0 : Int) ≤ (M : Int) * (E : Int) := Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    have p2 : (0 : Int) ≤ (M : Int) * (E : Int) * (k : Int) := Int.mul_nonneg p1 (Int.natCast_nonneg _)
    have p3 : (0 : Int) ≤ (E : Int) * (k : Int) := Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    have p4 : (0 : Int) ≤ (M : Int) * (k : Int) := Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    omega
  have hd : R.Le (norm (cHt t * ofR v + -(cHt t' * ofR v'))) (R.ofQ (mq M * δ)) := by
    refine R.le_of_eqv_of_le (norm_respects e) ?_
    change R.Le (R.abs (R.ofQ 0) + R.abs (R.ofQ (invSucc 1) * (t * (v + -v') + (t + -t') * v'))) _
    refine R.le_trans (R.add_le_add (R.le_of_eqv (R.abs_of_nonneg (R.le_refl _))) (R.le_trans (R.le_of_eqv (R.abs_mul_eqv _ _))
      (R.le_trans (R.mul_le_mul_nonneg (R.le_of_eqv (R.abs_of_nonneg (R.ofQ_le (invSucc_nonneg 1)))) (R.abs_nonneg _))
        (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 1)) (R.le_trans (R.abs_add_le _ _) (R.add_le_add
          (R.le_trans (R.le_of_eqv (R.abs_mul_eqv _ _)) (rmul_le2 ht hvv (R.ofQ_le (ofInt_nonneg _)) (R.abs_nonneg _)))
          (R.le_trans (R.le_of_eqv (R.abs_mul_eqv _ _)) (rmul_le2 htt hv' (R.ofQ_le hδ0) (R.abs_nonneg _))))))))) (R.le_of_eqv ?_)
    exact RE.eqv [] (e1 := .add (.const 0) (.mul (.const (invSucc 1)) (.add (.mul (.const (mq M)) (.const δ)) (.mul (.const δ) (.const (mq M))))))
      (e2 := .const (mq M * δ)) fun v => by simp only [RE.ev]; qeq
  have hs := exp_sub_le (cHt t * ofR v) (cHt t' * ofR v') (W := 1) (R.le_trans hd (R.ofQ_le hMd))
  have b1 : R.Le (norm (exp (cHt t' * ofR v')) * (R.ofQ (mq (1 + 1 * eB 1)) * norm (cHt t * ofR v + -(cHt t' * ofR v'))))
      (R.ofQ (mq 2) * (R.ofQ (mq (1 + 1 * eB 1)) * R.ofQ (mq M * δ))) := by
    have p1 : R.Le (norm (exp (cHt t' * ofR v'))) (R.ofQ (mq 2)) := phH_norm t' v'
    have p2 : R.Le (R.ofQ (mq (1 + 1 * eB 1)) * norm (cHt t * ofR v + -(cHt t' * ofR v')))
        (R.ofQ (mq (1 + 1 * eB 1)) * R.ofQ (mq M * δ)) := R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hd
    have p3 : R.Le (R.ofQ 0) (R.ofQ (mq 2)) := R.ofQ_le (ofInt_nonneg _)
    have p4 : R.Le (R.ofQ 0) (R.ofQ (mq (1 + 1 * eB 1)) * norm (cHt t * ofR v + -(cHt t' * ofR v'))) :=
      R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _)
    exact rmul_le2 p1 p2 p3 p4
  have E : R.Eqv (R.ofQ (mq 2) * (R.ofQ (mq (1 + 1 * eB 1)) * R.ofQ (mq M * δ)))
      (R.ofQ (mq 2 * (mq (1 + 1 * eB 1) * (mq M * δ)))) :=
    RE.eqv [] (e1 := .mul (.const (mq 2)) (.mul (.const (mq (1 + 1 * eB 1))) (.const (mq M * δ))))
      (e2 := .const (mq 2 * (mq (1 + 1 * eB 1) * (mq M * δ)))) fun _ => Q.eqv_refl _
  have Qf : Q.Le (mq 2 * (mq (1 + 1 * eB 1) * (mq M * δ))) (invSucc k) := by
    rw [hδ]; unfold ωph; generalize eB 1 = E
    unfold Q.Le mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast
    iring_nf
    have p1 : (0 : Int) ≤ (M : Int) * (E : Int) := Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    have p2 : (0 : Int) ≤ (M : Int) * (E : Int) * (k : Int) := Int.mul_nonneg p1 (Int.natCast_nonneg _)
    have p3 : (0 : Int) ≤ (E : Int) * (k : Int) := Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    have p4 : (0 : Int) ≤ (M : Int) * (k : Int) := Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    omega
  exact R.le_trans hs (R.le_trans b1 (R.le_trans (R.le_of_eqv E) (R.ofQ_le Qf)))

end Cx

end TDLean.Constructive
