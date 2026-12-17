/-
  TDLean.Constructive.CxPsiReal -- **W900: the `k`-th digamma term in real form** (Move 10, digamma identity,
  stage D, part 1).

  From `Cx.wsF_val` and `Cx.wInt0_val`: with `E₁ = e^{p_k}`, `E₂ = e^{2p_k}` (`Cx.wE1`, `Cx.wE2`),
  **`Cx.wsF_split`**: `∫ wsF k = c₁·sqT k + c₂·hqT 2 k + c₃·hqT 1 k + c₄·hqT 2 k·(4E₁ − E₂)`, with
  `c₁ = −2π/3`, `c₂ = −3π/8`, `c₃ = π/2`, `c₄ = π/8` (`Cx.wc1` … `Cx.wc4`; the terms of `sqS`, `hqS 2`, `hqS 1`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxPsiJk
import TDLean.Constructive.CxQuarterConst
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- `e^{p_k} = e^{−(2k+½)}`. -/
abbrev wE1 (k : Nat) : R := R.exp (-(R.ofQ (-1) * pR k))

/-- `e^{2p_k}`. -/
abbrev wE2 (k : Nat) : R := R.exp (-(R.ofQ (-mq 2) * pR k))

abbrev wc1 : R := R.ofQ (-(mq 2 * invSucc 2)) * R.pi
abbrev wc2 : R := R.ofQ (-(mq 3 * invSucc 7)) * R.pi
abbrev wc3 : R := R.ofQ (invSucc 1) * R.pi
abbrev wc4 : R := R.ofQ (invSucc 7) * R.pi

/-- The four term sequences. -/
abbrev wf1 (k : Nat) : Cx := ofR (R.ofQ (sqS.t k))
abbrev wf2 (k : Nat) : Cx := ofR (R.ofQ ((hqS 2).t k))
abbrev wf3 (k : Nat) : Cx := ofR (R.ofQ ((hqS 1).t k))
abbrev wf4 (k : Nat) : Cx := ofR (R.ofQ ((hqS 2).t k) * (R.ofQ (mq 4) * wE1 k + -wE2 k))

theorem rq_add {u v : Cx} {x y : R} (h1 : Eqv u (ofR x)) (h2 : Eqv v (ofR y)) : Eqv (u + v) (ofR (x + y)) :=
  eqv_trans (add_respects h1 h2)
    ⟨R.eqv_refl _, RE.eqv [] (e1 := .add (.const 0) (.const 0)) (e2 := .const 0) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; decide⟩

theorem wsF_real (k : Nat) :
    R.Eqv (R.ofQ (invSucc k) * (R.ofQ (invSucc 1) * (R.ofQ (mq 2) * R.pi * R.ofQ (mq 2 * invSucc 2))) + -Jr k)
      (wc1 * R.ofQ (sqS.t k) + (wc2 * R.ofQ ((hqS 2).t k) + (wc3 * R.ofQ ((hqS 1).t k) +
        wc4 * (R.ofQ ((hqS 2).t k) * (R.ofQ (mq 4) * wE1 k + -wE2 k))))) :=
  RE.eqv [R.pi, wE1 k, wE2 k] (e1 := (.add (.mul (.const (invSucc k)) (.mul (.const (invSucc 1)) (.mul (.mul (.const (mq 2)) (.var 0)) (.const (mq 2 * invSucc 2))))) (.neg (.neg (.mul (.mul (.mul (.const (mq 2)) (.var 0)) (.mul (.mul (.mul (.const (mq 2 * invSucc (4 * k))) (.const (mq 2 * invSucc (4 * k)))) (.const (mq 2 * invSucc (4 * k)))) (.const (mq 2 * invSucc (4 * k))))) (.add (.add (.add (.add (.mul (.const (mq 4)) (.var 1)) (.neg (.var 2))) (.const (-mq 3))) (.mul (.const (-mq 2)) (.const (pyk k)))) (.mul (.const (mq 2 * invSucc 2)) (.mul (.mul (.const (pyk k)) (.const (pyk k))) (.const (pyk k)))))))))) (e2 := (.add (.mul (.mul (.const (-(mq 2 * invSucc 2))) (.var 0)) (.const (sqS.t k))) (.add (.mul (.mul (.const (-(mq 3 * invSucc 7))) (.var 0)) (.const ((hqS 2).t k))) (.add (.mul (.mul (.const (invSucc 1)) (.var 0)) (.const ((hqS 1).t k))) (.mul (.mul (.const (invSucc 7)) (.var 0)) (.mul (.const ((hqS 2).t k)) (.add (.mul (.const (mq 4)) (.var 1)) (.neg (.var 2))))))))) fun v => by
    simp only [RE.ev]; unfold Q.Eqv
    simp only [sqS, hqS, sqT, hqT, add_num, add_den, neg_num, neg_den, mul_num, mul_den, mq, ofInt, invSucc,
      Int.natCast_mul, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl,
      show (1 : Q).den = 1 from rfl, show (-1 : Q).num = -1 from rfl, show (-1 : Q).den = 1 from rfl]
    push_cast; iring

/-- **The `k`-th term in real form.** -/
theorem wsF_split (k : Nat) :
    Eqv (LInt (wsF k) (wsF_loc k).2 (tdecay_m ws_tpb k))
      (ofR wc1 * wf1 k + (ofR wc2 * wf2 k + (ofR wc3 * wf3 k + ofR wc4 * wf4 k))) := by
  refine eqv_trans (wsF_val k) (eqv_trans (rq_add (iq_rr (rq_refl _) wInt0_val) (iq_rneg (rq_refl _)))
    (eqv_trans (ofR_respR (wsF_real k)) (eqv_symm ?_)))
  exact rq_add (iq_rr (rq_refl _) (rq_refl _)) (rq_add (iq_rr (rq_refl _) (rq_refl _))
    (rq_add (iq_rr (rq_refl _) (rq_refl _)) (iq_rr (rq_refl _) (rq_refl _))))

end Cx

end TDLean.Constructive
