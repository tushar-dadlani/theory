/-
  TDLean.Constructive.CxHardyWin -- **G7l (Hardy): the window**.

  Above any `T`, `Ξ` has a point `t₀ ∈ [t_l + ¼, t_l + ¾]` (`t_l = 4(c_Q+1)(T+1) + 1`) with `|Ξ(t₀)| ≥ 1/(L+1)`
  (local non-vanishing, `xiLocNZ`), its sign `σ = ±1` is decided on a rational approximation (`sign_pos`/`sign_neg`), and
  by the modulus of `Ξ`, **`σΞ ≥ 1/(2L+2)` on a window around `t₀`** (`Cx.hardy_window`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxHardyFin
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem q_halfL (L : Nat) : Q.Eqv (invSucc L + -invSucc (2 * L + 1)) (invSucc (2 * L + 1)) := by
  unfold Q.Eqv invSucc; simp only [add_num, add_den, neg_num, neg_den]; push_cast; iring

theorem q_unit_quarter (t : Nat) : Q.Eqv ((mq (t + 1) + -mq t) * invSucc 3) (invSucc 3) := by
  unfold Q.Eqv mq ofInt invSucc; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den]; push_cast; iring

/-- **The window**: a point `t₀` above `T` and a sign `σ` with `σΞ ≥ 1/(2L+2)` near `t₀`. -/
theorem hardy_window (T : Nat) : ∃ (σ t0 : Q) (L : Nat), (σ = 1 ∨ σ = -1) ∧
    Q.Le (mq (4 * (Cbd 3 + 1) * (T + 1) + 1) + invSucc 3) t0 ∧
    Q.Le t0 (mq (4 * (Cbd 3 + 1) * (T + 1) + 1 + 1) + -invSucc 3) ∧
    ∀ τ : R, R.Le (R.abs (τ + -R.ofQ t0)) (R.ofQ (invSucc (xiω (4 * (Cbd 3 + 1) * (T + 1) + 1 + 2) (2 * L + 1) + 3))) →
      R.Le (R.ofQ (invSucc (2 * L + 1))) (R.ofQ σ * RXi τ) := by
  let tl : Nat := 4 * (Cbd 3 + 1) * (T + 1) + 1
  have hTa : Q.Le (-(mq (tl + 2))) (mq tl) := by unfold Q.Le mq ofInt; simp only [neg_num, neg_den]; push_cast; omega
  have hTb : Q.Le (mq (tl + 1)) (mq (tl + 2)) := by unfold Q.Le mq ofInt; push_cast; omega
  have h3 : Q.Lt 0 (mq (tl + 1) + -mq tl) := by
    unfold Q.Lt mq ofInt; simp only [add_num, add_den, neg_num, neg_den, show (0 : Q).num = 0 from rfl,
      show (0 : Q).den = 1 from rfl]; push_cast; omega
  let H := xiLocNZ hTa hTb
  have lo := H.lo (mq tl) (mq (tl + 1)) (Q.le_refl _) (Q.le_refl _) h3
  have hi := H.hi (mq tl) (mq (tl + 1)) (Q.le_refl _) (Q.le_refl _) h3
  have ap := H.apart (mq tl) (mq (tl + 1)) (Q.le_refl _) (Q.le_refl _) h3
  let t0 := H.pt (mq tl) (mq (tl + 1))
  let L := H.lev (mq tl) (mq (tl + 1))
  have lo' : Q.Le (mq tl + invSucc 3) t0 :=
    Q.le_trans (R.ofQ_le_reflect (R.le_trans (R.le_of_eqv (qofQ_add _ _)) (R.le_trans (R.add_le_add (R.le_refl _)
      (R.le_of_eqv (R.ofQ_eqv (Q.eqv_symm (q_unit_quarter tl))))) (R.le_of_eqv (R.eqv_symm (qofQ_add _ _)))))) lo
  have hi' : Q.Le t0 (mq (tl + 1) + -invSucc 3) :=
    Q.le_trans hi (R.ofQ_le_reflect (R.le_trans (R.le_of_eqv (qofQ_sub _ _)) (R.le_trans (R.add_le_add (R.le_refl _)
      (R.neg_le_neg (R.le_of_eqv (R.ofQ_eqv (Q.eqv_symm (q_unit_quarter tl)))))) (R.le_of_eqv (R.eqv_symm (qofQ_sub _ _))))))
  -- `|t₀| ≤ t_l + 1`
  have z0 : Q.Le 0 (mq tl + invSucc 3) := by
    unfold Q.Le mq ofInt invSucc; simp only [add_num, add_den, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]
    push_cast; omega
  have q0 : Q.Le 0 t0 := Q.le_trans z0 lo'
  have t0b : R.Le (R.abs (R.ofQ t0)) (R.ofQ (mq (tl + 1))) :=
    R.le_trans (R.le_of_eqv (R.abs_of_nonneg (R.ofQ_le q0))) (R.ofQ_le (Q.le_trans hi' (q_sub_le (invSucc_nonneg 3))))
  have t0b2 : R.Le (R.abs (R.ofQ t0)) (R.ofQ (mq (tl + 2))) := R.le_trans t0b (R.ofQ_le hTb)
  -- the window
  have core : ∀ σ : Q, Q.Le (Q.abs σ) 1 → R.Le (R.ofQ (invSucc L)) (R.ofQ σ * RXi (R.ofQ t0)) →
      ∀ τ : R, R.Le (R.abs (τ + -R.ofQ t0)) (R.ofQ (invSucc (xiω (tl + 2) (2 * L + 1) + 3))) →
        R.Le (R.ofQ (invSucc (2 * L + 1))) (R.ofQ σ * RXi τ) := fun σ hσ h0 τ hτ => by
    have w1 : Q.Le (invSucc (xiω (tl + 2) (2 * L + 1) + 3)) (invSucc (xiω (tl + 2) (2 * L + 1))) := invSucc_anti (by omega)
    have w2 : Q.Le (invSucc (xiω (tl + 2) (2 * L + 1) + 3)) (invSucc 3) := invSucc_anti (by omega)
    have q2 : Q.Le (invSucc 3 + mq (tl + 1)) (mq (tl + 2)) := by
      unfold Q.Le mq ofInt invSucc; simp only [add_num, add_den]; push_cast; omega
    have τb : R.Le (R.abs τ) (R.ofQ (mq (tl + 2))) :=
      R.le_trans (R.le_of_eqv (R.abs_respects (RE.eqv [τ, R.ofQ t0] (e1 := .var 0) (e2 := .add (.add (.var 0) (.neg (.var 1))) (.var 1))
        fun v => by qring))) (R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add (R.le_trans hτ (R.ofQ_le w2)) t0b)
          (R.le_trans (R.le_of_eqv (R.eqv_symm (qofQ_add _ _))) (R.ofQ_le q2))))
    have u := RXi_uc (2 * L + 1) τb t0b2 (R.le_trans hτ (R.ofQ_le w1))
    have us := abs_sig_le hσ u
    have dσ : R.Eqv (R.ofQ σ * RXi τ) (R.ofQ σ * RXi (R.ofQ t0) + (R.ofQ σ * RXi τ + -(R.ofQ σ * RXi (R.ofQ t0)))) :=
      RE.eqv [R.ofQ σ * RXi τ, R.ofQ σ * RXi (R.ofQ t0)] (e1 := .var 0) (e2 := .add (.var 1) (.add (.var 0) (.neg (.var 1))))
        fun v => by qring
    have us' : R.Le (R.abs (R.ofQ σ * RXi τ + -(R.ofQ σ * RXi (R.ofQ t0)))) (R.ofQ (invSucc (2 * L + 1))) :=
      R.le_trans (R.le_of_eqv (R.abs_respects (RE.eqv [R.ofQ σ, RXi τ, RXi (R.ofQ t0)]
        (e1 := .add (.mul (.var 0) (.var 1)) (.neg (.mul (.var 0) (.var 2)))) (e2 := .mul (.var 0) (.add (.var 1) (.neg (.var 2))))
        fun v => by qring))) us
    refine R.le_of_le_of_eqv (R.le_trans (R.le_of_eqv ?_) (R.add_le_add h0 (R.le_trans (R.neg_le_neg us') (Cx.fb_negabs_le _))))
      (R.eqv_symm dσ)
    exact R.eqv_trans (R.ofQ_eqv (Q.eqv_symm (q_halfL L))) (qofQ_sub _ _)
  -- decide the sign
  have A := R.abs_sub_seq (RXi (R.ofQ t0)) (2 * L + 1)
  by_cases hq : Q.Le 0 ((RXi (R.ofQ t0)).seq (2 * L + 1))
  · have sp := sign_pos ap A hq
    refine ⟨1, t0, L, Or.inl rfl, lo', hi', core 1 (by decide) ?_⟩
    exact R.le_trans ap (R.le_of_eqv (R.eqv_trans (R.abs_of_nonneg sp) (RE.eqv [RXi (R.ofQ t0)] (e1 := .var 0)
      (e2 := .mul (.const 1) (.var 0)) fun v => by simp only [RE.ev]; qeq)))
  · have sn := sign_neg ap A hq
    refine ⟨-1, t0, L, Or.inr rfl, lo', hi', core (-1) (by decide) ?_⟩
    exact R.le_trans ap (R.le_of_eqv (R.eqv_trans (abs_of_nonpos' sn) (RE.eqv [RXi (R.ofQ t0)] (e1 := .neg (.var 0))
      (e2 := .mul (.const (-1)) (.var 0)) fun v => by simp only [RE.ev]; qeq)))

end Cx

end TDLean.Constructive
