/-
  TDLean.Constructive.CxLogSharp -- **W722: the sharp log-integral `∫ₐᵇ log(|x − q| + ρ) ≥ (b − a + 2ρ) log t − 2t`**
  (sharp Turing sides, part 5).

  `Cx.int_lnAbs_ge` (W658) bounds `∫ₐᵇ log(|x − q| + ρ)` below by `−2`, whatever the length. For the Poisson–Jensen
  route the inner model roots are charged exactly this integral, so the constant matters: the true minimum over `q` is
  `2φ(ℓ/2 + ρ)`, `φ(y) = y(log y − 1)`, `ℓ = b − a` (`≈ −1.81` for the Turing side `ℓ = 6/5`, against `−2`).
  * `Cx.log_tan`: `s(log t − log s) ≤ t − s` for rationals `s, t ≥ 1/(c+1)` (the tangent line of `log` at `s`, both
    signs: `log_gap` when `s ≤ t`, `1 − d ≤ e^{−d}` when `t ≤ s`), so `φ(s) ≥ s log t − t` (`Cx.phi_tan`);
  * `Cx.int_abs_rgt`, `Cx.int_abs_lft`: `∫ₐᵇ log(|x − a| + ρ) ≥ φ(b − a + ρ)` and `∫ₐᵇ log(|x − b| + ρ) ≥ φ(b − a + ρ)`
    (antiderivatives of W658, the endpoint term `φ(ρ) ≤ 0` dropped);
  * **`Cx.int_lnAbs_sharp`**: **`∫ₐᵇ log(|x − q| + ρ) dx ≥ (b − a + 2ρ) log t − 2t`** for every rational `t > 0`,
    any `q`: split at `q` inside `[a, b]` (`φ(s₁) + φ(s₂)` with `s₁ + s₂ = ℓ + 2ρ`), and outside compare with the nearer
    endpoint. With `t = ℓ/2 + ρ` this is `2φ(ℓ/2 + ρ)`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxNearInt
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- `φ(s) = s(log s − 1)` at a rational `s`. -/
abbrev phiQ (c : Nat) (s : Q) : R := R.ofQ s * (R.logC c (R.ofQ s) + -R.ofQ 1)

theorem logC_eqv_log {c : Nat} {y : R} (hy : R.Le (R.ofQ (invSucc c)) y) (hp : R.PosBound y) :
    R.Eqv (R.logC c y) (R.log y hp) :=
  R.log_respects _ _ (R.clamp_eqv hy)

theorem logC_mono_ge {c : Nat} {y z : R} (hy : R.Le (R.ofQ (invSucc c)) y) (h : R.Le y z) :
    R.Le (R.logC c y) (R.logC c z) :=
  R.le_of_eqv_of_le (logC_eqv_log hy (R.posBound_of_ge c hy))
    (R.le_trans (R.log_mono (R.posBound_of_ge c (R.le_trans hy h)) (R.posBound_of_ge c hy) h)
    (R.le_of_eqv (R.eqv_symm (logC_eqv_log (R.le_trans hy h) (R.posBound_of_ge c (R.le_trans hy h))))))

/-! ## The tangent line of `log` -/

/-- **`s(log t − log s) ≤ t − s`** for rationals `s, t ≥ 1/(c+1)`. -/
theorem log_tan {c : Nat} {s t : Q} (hs : Q.Le (invSucc c) s) (ht : Q.Le (invSucc c) t) :
    R.Le (R.ofQ s * (R.logC c (R.ofQ t) + -R.logC c (R.ofQ s))) (R.ofQ (t + -s)) := by
  have ps := R.posBound_of_ge c (R.ofQ_le hs)
  have pt := R.posBound_of_ge c (R.ofQ_le ht)
  have hs0 : R.Le (R.ofQ 0) (R.ofQ s) := R.ofQ_le (Q.le_trans (invSucc_nonneg c) hs)
  have ht0 : R.Le (R.ofQ 0) (R.ofQ t) := R.ofQ_le (Q.le_trans (invSucc_nonneg c) ht)
  refine R.le_of_eqv_of_le (R.mul_respects (R.eqv_refl _) (R.add_respects (logC_eqv_log (R.ofQ_le ht) pt)
    (R.neg_respects (logC_eqv_log (R.ofQ_le hs) ps)))) (R.le_of_le_of_eqv ?_ (qsubR t s))
  by_cases h : Q.Le s t
  · exact (log_gap pt ps (R.ofQ_le h) hs0).2
  · have h' : Q.Le t s := Q.le_of_lt (Q.lt_of_not_le h)
    have g := (log_gap ps pt (R.ofQ_le h') ht0).1
    have m := R.mul_le_mul_left' hs0 (R.one_sub_le_exp_neg g)
    have eA : R.Eqv (R.exp (-(R.log (R.ofQ s) ps + -R.log (R.ofQ t) pt)))
        (R.exp (R.log (R.ofQ t) pt) * R.exp (-R.log (R.ofQ s) ps)) :=
      R.eqv_trans (R.exp_respects (RE.eqv [R.log (R.ofQ s) ps, R.log (R.ofQ t) pt]
        (e1 := .neg (.add (.var 0) (.neg (.var 1)))) (e2 := .add (.var 1) (.neg (.var 0))) fun v => by qringc))
        (R.exp_add _ _)
    have eB : R.Eqv (R.ofQ s * R.exp (-(R.log (R.ofQ s) ps + -R.log (R.ofQ t) pt))) (R.ofQ t) := by
      refine R.eqv_trans (R.mul_respects (R.eqv_symm (R.exp_log _ ps)) eA) ?_
      refine R.eqv_trans (RE.eqv [R.exp (R.log (R.ofQ s) ps), R.exp (-R.log (R.ofQ s) ps), R.exp (R.log (R.ofQ t) pt)]
        (e1 := .mul (.var 0) (.mul (.var 2) (.var 1))) (e2 := .mul (.mul (.var 0) (.var 1)) (.var 2)) fun v => by qringc) ?_
      refine R.eqv_trans (R.mul_respects (R.exp_mul_exp_neg _) (R.exp_log _ pt)) ?_
      exact RE.eqv [] (e1 := .mul (.const 1) (.const t)) (e2 := .const t) fun v => by qringc
    have m' := R.le_of_le_of_eqv m eB
    have eC : R.Eqv (R.ofQ s * (R.log (R.ofQ t) pt + -R.log (R.ofQ s) ps))
        ((R.ofQ s * (R.ofQ 1 + -(R.log (R.ofQ s) ps + -R.log (R.ofQ t) pt))) + -R.ofQ s) :=
      RE.eqv [R.log (R.ofQ s) ps, R.log (R.ofQ t) pt]
        (e1 := .mul (.const s) (.add (.var 1) (.neg (.var 0))))
        (e2 := .add (.mul (.const s) (.add (.const 1) (.neg (.add (.var 0) (.neg (.var 1)))))) (.neg (.const s)))
        fun v => by qringc
    exact R.le_of_eqv_of_le eC (R.add_le_add m' (R.le_refl _))

/-- **`φ(s) ≥ s log t − t`**. -/
theorem phi_tan {c : Nat} {s t : Q} (hs : Q.Le (invSucc c) s) (ht : Q.Le (invSucc c) t) :
    R.Le (R.ofQ s * R.logC c (R.ofQ t) + -R.ofQ t) (phiQ c s) := by
  have k := log_tan hs ht
  refine R.le_trans (R.le_of_eqv (RE.eqv [R.logC c (R.ofQ s), R.logC c (R.ofQ t)]
    (e1 := .add (.mul (.const s) (.var 1)) (.neg (.const t)))
    (e2 := .add (.add (.mul (.const s) (.add (.var 0) (.neg (.const 1)))) (.mul (.const s) (.add (.var 1) (.neg (.var 0)))))
      (.neg (.const (t + -s)))) fun v => by qringc)) ?_
  refine R.le_trans (R.add_le_add (R.add_le_add (R.le_refl _) k) (R.le_refl _)) (R.le_of_eqv ?_)
  exact RE.eqv [R.logC c (R.ofQ s)] (e1 := .add (.add (.mul (.const s) (.add (.var 0) (.neg (.const 1)))) (.const (t + -s)))
      (.neg (.const (t + -s)))) (e2 := .mul (.const s) (.add (.var 0) (.neg (.const 1)))) fun v => by qringc

/-- **`φ(s₁) + φ(s₂) ≥ (s₁ + s₂) log t − 2t`**. -/
theorem phi2_tan {c : Nat} {s1 s2 S t : Q} (h1 : Q.Le (invSucc c) s1) (h2 : Q.Le (invSucc c) s2)
    (ht : Q.Le (invSucc c) t) (hS : Q.Eqv (s1 + s2) S) :
    R.Le (R.ofQ S * R.logC c (R.ofQ t) + -R.ofQ (t + t)) (phiQ c s1 + phiQ c s2) := by
  refine R.le_trans (R.le_of_eqv ?_) (R.add_le_add (phi_tan h1 ht) (phi_tan h2 ht))
  have eS : R.Eqv (R.ofQ S) (R.ofQ (s1 + s2)) := R.ofQ_eqv (Q.eqv_symm hS)
  refine R.eqv_trans (R.add_respects (R.mul_respects eS (R.eqv_refl _)) (R.eqv_refl _)) ?_
  exact RE.eqv [R.logC c (R.ofQ t)] (e1 := .add (.mul (.const (s1 + s2)) (.var 0)) (.neg (.const (t + t))))
    (e2 := .add (.add (.mul (.const s1) (.var 0)) (.neg (.const t))) (.add (.mul (.const s2) (.var 0)) (.neg (.const t))))
    fun v => by qringc

theorem phiQ_nonpos {c : Nat} {ρ : Q} (hρ : Q.Le (invSucc c) ρ) (hρ1 : Q.Le ρ 1) : R.Le (phiQ c ρ) (R.ofQ 0) :=
  ylog_hi (R.ofQ_le hρ) (R.ofQ_le hρ1)

/-! ## The two endpoint integrals -/

theorem q_le_sub_bd {a b q ρ : Q} (hq : Q.Le a q) (hρ1 : Q.Le ρ 1) : Q.Le (b + -(q + -ρ)) (b + -a + 1) :=
  Q.le_trans (Q.le_of_eqv (by unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den]; push_cast; iring))
    (Q.add_le_add (Q.add_le_add (Q.le_refl b) (Q.neg_le_neg' hq)) hρ1)

theorem q_le_sub_bd' {a b q ρ : Q} (hq : Q.Le q b) (hρ1 : Q.Le ρ 1) : Q.Le (q + ρ + -a) (b + -a + 1) :=
  Q.le_trans (Q.le_of_eqv (by unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den]; push_cast; iring))
    (Q.add_le_add (Q.add_le_add hq (Q.le_refl _)) hρ1)

set_option maxHeartbeats 1000000 in
/-- **`∫ₐᵇ log(|x − a| + ρ) ≥ φ(b − a + ρ)`**. -/
theorem int_abs_rgt {c M N : Nat} (hN : 1 ≤ N) {a b ρ : Q} {ω : Nat → Nat} (hU : R.UCOn (lnAbs c a ρ) M ω)
    (hab : Q.Le a b) (ha : Q.Le (Q.abs a) (mq M)) (hb : Q.Le (Q.abs b) (mq M))
    (hρ : Q.Le (invSucc c) ρ) (hρ1 : Q.Le ρ 1) (hbN : Q.Le (b + -(a + -ρ)) (mq N)) :
    R.Le (phiQ c (b + -a + ρ)) (R.integral hU ha hb) := by
  have hρ0 : Q.Le 0 ρ := Q.le_trans (invSucc_nonneg c) hρ
  have hp := q_shift_bd (s := -ρ) ha (q_abs_le_one (Q.neg_le_neg' hρ1)
    (Q.le_trans (Q.neg_le_neg' hρ0) (by decide)))
  have hUR := R.ucOn_logC_comp (K := fun x => x + -R.ofQ (a + -ρ)) c M (2 * M + 1) (lip_subR _) (fun x hx => sub_bd hx hp)
  have eap : Q.Eqv (a + -(a + -ρ)) ρ := by unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den]; push_cast; iring
  have hap : Q.Le (invSucc c) (a + -(a + -ρ)) := Q.le_trans hρ (Q.le_of_eqv (Q.eqv_symm eap))
  have e : ∀ t : Q, Q.Le a t → Q.Le t b → R.Eqv (lnR c (a + -ρ) (R.ofQ t)) (lnAbs c a ρ (R.ofQ t)) := fun t h1 _ => by
    have h0 : R.Le (R.ofQ 0) (R.ofQ t + -R.ofQ a) := R.le_of_le_of_eqv (R.ofQ_le (Q.sub_nonneg' h1))
      (R.eqv_symm (qsubR t a))
    exact R.logC_respects c (R.eqv_trans (RE.eqv [] (e1 := .add (.const t) (.neg (.const (a + -ρ))))
      (e2 := .add (.add (.const t) (.neg (.const a))) (.const ρ)) fun v => by lqs)
      (R.add_respects (R.eqv_symm (R.abs_of_nonneg h0)) (R.eqv_refl _)))
  have eI : R.Eqv (R.integral hU ha hb) (R.integral hUR ha hb) :=
    R.integral_unique (R.integral_spec hU ha hb) (R.IsIntegralOn_congr_on hab e (R.integral_spec hUR ha hb))
  obtain ⟨ωF, hF⟩ := lnR_derivIQ c N hN hap hbN
  have eF := R.integral_eq_of_derivI hUR hab hF (FlnR_respects c (a + -ρ)) ha hb
  refine R.le_of_le_of_eqv ?_ (R.eqv_symm (R.eqv_trans eI eF))
  have eb : R.Eqv (R.ofQ b + -R.ofQ (a + -ρ)) (R.ofQ (b + -a + ρ)) :=
    RE.eqv [] (e1 := .add (.const b) (.neg (.const (a + -ρ)))) (e2 := .const (b + -a + ρ)) fun v => by lqs
  have ea : R.Eqv (R.ofQ a + -R.ofQ (a + -ρ)) (R.ofQ ρ) :=
    RE.eqv [] (e1 := .add (.const a) (.neg (.const (a + -ρ)))) (e2 := .const ρ) fun v => by lqs
  have hFb : R.Eqv (FlnR c (a + -ρ) (R.ofQ b)) (phiQ c (b + -a + ρ)) :=
    R.mul_respects eb (R.add_respects (R.logC_respects c eb) (R.eqv_refl _))
  have hFa : R.Le (FlnR c (a + -ρ) (R.ofQ a)) (R.ofQ 0) :=
    R.le_of_eqv_of_le (R.mul_respects ea (R.add_respects (R.logC_respects c ea) (R.eqv_refl _))) (phiQ_nonpos hρ hρ1)
  refine R.le_trans (R.le_of_eqv (RE.eqv [phiQ c (b + -a + ρ)] (e1 := .var 0) (e2 := .add (.var 0) (.neg (.const 0)))
    fun v => by qringc)) (R.add_le_add (R.le_of_eqv (R.eqv_symm hFb)) (R.neg_le_neg hFa))

set_option maxHeartbeats 1000000 in
/-- **`∫ₐᵇ log(|x − b| + ρ) ≥ φ(b − a + ρ)`**. -/
theorem int_abs_lft {c M N : Nat} (hN : 1 ≤ N) {a b ρ : Q} {ω : Nat → Nat} (hU : R.UCOn (lnAbs c b ρ) M ω)
    (hab : Q.Le a b) (ha : Q.Le (Q.abs a) (mq M)) (hb : Q.Le (Q.abs b) (mq M))
    (hρ : Q.Le (invSucc c) ρ) (hρ1 : Q.Le ρ 1) (haN : Q.Le (b + ρ + -a) (mq N)) :
    R.Le (phiQ c (b + -a + ρ)) (R.integral hU ha hb) := by
  have hρ0 : Q.Le 0 ρ := Q.le_trans (invSucc_nonneg c) hρ
  have hp := q_shift_bd (s := ρ) hb (q_abs_le_one (Q.le_trans (by decide) hρ0) hρ1)
  have hUL := R.ucOn_logC_comp (K := fun x => R.ofQ (b + ρ) + -x) c M (2 * M + 1) (lip_subL _) (fun x hx => sub_bd' hx hp)
  have ebp : Q.Eqv (b + ρ + -b) ρ := by unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den]; push_cast; iring
  have hbp : Q.Le (invSucc c) (b + ρ + -b) := Q.le_trans hρ (Q.le_of_eqv (Q.eqv_symm ebp))
  have e : ∀ t : Q, Q.Le a t → Q.Le t b → R.Eqv (lnL c (b + ρ) (R.ofQ t)) (lnAbs c b ρ (R.ofQ t)) := fun t _ h2 => by
    have h0 : R.Le (R.ofQ 0) (R.ofQ b + -R.ofQ t) := R.le_of_le_of_eqv (R.ofQ_le (Q.sub_nonneg' h2))
      (R.eqv_symm (qsubR b t))
    have eab : R.Eqv (R.abs (R.ofQ t + -R.ofQ b)) (R.ofQ b + -R.ofQ t) :=
      R.eqv_trans (R.abs_respects (RE.eqv [] (e1 := .add (.const t) (.neg (.const b)))
        (e2 := .neg (.add (.const b) (.neg (.const t)))) fun v => by lqs)) (R.eqv_trans (R.abs_neg_eqv _) (R.abs_of_nonneg h0))
    exact R.logC_respects c (R.eqv_trans (RE.eqv [] (e1 := .add (.const (b + ρ)) (.neg (.const t)))
      (e2 := .add (.add (.const b) (.neg (.const t))) (.const ρ)) fun v => by lqs)
      (R.add_respects (R.eqv_symm eab) (R.eqv_refl _)))
  have eI : R.Eqv (R.integral hU ha hb) (R.integral hUL ha hb) :=
    R.integral_unique (R.integral_spec hU ha hb) (R.IsIntegralOn_congr_on hab e (R.integral_spec hUL ha hb))
  obtain ⟨ωF, hF⟩ := lnL_derivIQ c N hN hbp haN
  have eF := R.integral_eq_of_derivI hUL hab hF (FlnL_respects c (b + ρ)) ha hb
  refine R.le_of_le_of_eqv ?_ (R.eqv_symm (R.eqv_trans eI eF))
  have ea : R.Eqv (R.ofQ (b + ρ) + -R.ofQ a) (R.ofQ (b + -a + ρ)) :=
    RE.eqv [] (e1 := .add (.const (b + ρ)) (.neg (.const a))) (e2 := .const (b + -a + ρ)) fun v => by lqs
  have eb : R.Eqv (R.ofQ (b + ρ) + -R.ofQ b) (R.ofQ ρ) :=
    RE.eqv [] (e1 := .add (.const (b + ρ)) (.neg (.const b))) (e2 := .const ρ) fun v => by lqs
  have hFb : R.Le (phiQ c ρ) (R.ofQ 0) := phiQ_nonpos hρ hρ1
  -- `F(b) − F(a) = −φ(ρ) + φ(b − a + ρ)`
  have eFab : R.Eqv (FlnL c (b + ρ) (R.ofQ b) + -FlnL c (b + ρ) (R.ofQ a)) (phiQ c (b + -a + ρ) + -phiQ c ρ) := by
    refine R.eqv_trans (R.add_respects (R.mul_respects (R.eqv_refl _) (R.add_respects (R.logC_respects c eb) (R.eqv_refl _)))
      (R.neg_respects (R.mul_respects (R.eqv_refl _) (R.add_respects (R.logC_respects c ea) (R.eqv_refl _))))) ?_
    exact RE.eqv [R.logC c (R.ofQ ρ), R.logC c (R.ofQ (b + -a + ρ))]
      (e1 := .add (.mul (.add (.const b) (.neg (.const (b + ρ)))) (.add (.var 0) (.neg (.const 1))))
        (.neg (.mul (.add (.const a) (.neg (.const (b + ρ)))) (.add (.var 1) (.neg (.const 1))))))
      (e2 := .add (.mul (.const (b + -a + ρ)) (.add (.var 1) (.neg (.const 1))))
        (.neg (.mul (.const ρ) (.add (.var 0) (.neg (.const 1)))))) fun v => by lqs
  refine R.le_of_le_of_eqv ?_ (R.eqv_symm eFab)
  exact R.le_trans (R.le_of_eqv (RE.eqv [phiQ c (b + -a + ρ)] (e1 := .var 0) (e2 := .add (.var 0) (.neg (.const 0)))
    fun v => by qringc)) (R.add_le_add (R.le_refl _) (R.neg_le_neg hFb))

/-! ## Any position of `q` -/

theorem lnAbs_ge_rho {c : Nat} {q ρ : Q} (hρ : Q.Le (invSucc c) ρ) (x : R) :
    R.Le (R.ofQ (invSucc c)) (R.abs (x + -R.ofQ q) + R.ofQ ρ) :=
  R.le_trans (R.ofQ_le hρ) (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const ρ) (e2 := .add (.const 0) (.const ρ))
    fun v => by qringc)) (R.add_le_add (R.abs_nonneg _) (R.le_refl _)))

set_option maxHeartbeats 2000000 in
/-- **`∫ₐᵇ log(|x − q| + ρ) dx ≥ (b − a + 2ρ) log t − 2t`** for rationals `a ≤ b` in `[−M, M]`, any `q` in `[−M, M]`,
  `1/(c+1) ≤ ρ ≤ 1`, `t ≥ 1/(c+1)` and `b − a + 1 ≤ N`. With `t = (b − a)/2 + ρ` the bound is `2φ((b − a)/2 + ρ)`, the
  value at the midpoint, which is the minimum over `q`. -/
theorem int_lnAbs_sharp {c M N : Nat} (hN : 1 ≤ N) {q ρ a b t : Q} {ω : Nat → Nat} (hU : R.UCOn (lnAbs c q ρ) M ω)
    (hab : Q.Le a b) (ha : Q.Le (Q.abs a) (mq M)) (hb : Q.Le (Q.abs b) (mq M)) (hq : Q.Le (Q.abs q) (mq M))
    (hρ : Q.Le (invSucc c) ρ) (hρ1 : Q.Le ρ 1) (ht : Q.Le (invSucc c) t) (hL : Q.Le (b + -a + 1) (mq N)) :
    R.Le (R.ofQ (b + -a + (ρ + ρ)) * R.logC c (R.ofQ t) + -R.ofQ (t + t)) (R.integral hU ha hb) := by
  have hρ0 : Q.Le 0 ρ := Q.le_trans (invSucc_nonneg c) hρ
  have hs1 : ∀ {u v : Q}, Q.Le u v → Q.Le (invSucc c) (v + -u + ρ) := fun huv =>
    Q.le_trans hρ (Q.le_add_of_nonneg_left (Q.sub_nonneg' huv))
  by_cases h1 : Q.Le q a
  · -- compare with `q = a`
    have hUa := lnAbs_ucOn c M ha hρ0 hρ1
    have hmono := R.integral_mono' hUa hU ha hb hab fun s h1s _ => by
      have h0a : R.Le (R.ofQ 0) (R.ofQ s + -R.ofQ a) := R.le_of_le_of_eqv (R.ofQ_le (Q.sub_nonneg' h1s))
        (R.eqv_symm (qsubR s a))
      have h0q : R.Le (R.ofQ 0) (R.ofQ s + -R.ofQ q) := R.le_of_le_of_eqv (R.ofQ_le (Q.sub_nonneg' (Q.le_trans h1 h1s)))
        (R.eqv_symm (qsubR s q))
      refine logC_mono_ge (lnAbs_ge_rho hρ _) (R.add_le_add ?_ (R.le_refl _))
      refine R.le_of_eqv_of_le (R.abs_of_nonneg h0a) (R.le_of_le_of_eqv ?_ (R.eqv_symm (R.abs_of_nonneg h0q)))
      exact R.add_le_add (R.le_refl _) (R.neg_le_neg (R.ofQ_le h1))
    have hr := int_abs_rgt hN hUa hab ha hb hρ hρ1 (Q.le_trans (q_le_sub_bd (Q.le_refl a) hρ1) hL)
    refine R.le_trans ?_ (R.le_trans hr hmono)
    have k := phi2_tan (hs1 hab) hρ ht (S := b + -a + (ρ + ρ))
      (by unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den]; push_cast; iring)
    refine R.le_trans k ?_
    exact R.le_trans (R.add_le_add (R.le_refl _) (phiQ_nonpos hρ hρ1)) (R.le_of_eqv (RE.eqv [phiQ c (b + -a + ρ)]
      (e1 := .add (.var 0) (.const 0)) (e2 := .var 0) fun v => by qringc))
  by_cases h2 : Q.Le b q
  · -- compare with `q = b`
    have hUb := lnAbs_ucOn c M hb hρ0 hρ1
    have hmono := R.integral_mono' hUb hU ha hb hab fun s _ h2s => by
      have h0b : R.Le (R.ofQ 0) (R.ofQ b + -R.ofQ s) := R.le_of_le_of_eqv (R.ofQ_le (Q.sub_nonneg' h2s))
        (R.eqv_symm (qsubR b s))
      have h0q : R.Le (R.ofQ 0) (R.ofQ q + -R.ofQ s) := R.le_of_le_of_eqv (R.ofQ_le (Q.sub_nonneg' (Q.le_trans h2s h2)))
        (R.eqv_symm (qsubR q s))
      have flip : ∀ p : Q, R.Eqv (R.abs (R.ofQ s + -R.ofQ p)) (R.abs (R.ofQ p + -R.ofQ s)) := fun p =>
        R.eqv_trans (R.abs_respects (RE.eqv [] (e1 := .add (.const s) (.neg (.const p)))
          (e2 := .neg (.add (.const p) (.neg (.const s)))) fun v => by lqs)) (R.abs_neg_eqv _)
      refine logC_mono_ge (lnAbs_ge_rho hρ _) (R.add_le_add ?_ (R.le_refl _))
      refine R.le_of_eqv_of_le (R.eqv_trans (flip b) (R.abs_of_nonneg h0b))
        (R.le_of_le_of_eqv ?_ (R.eqv_symm (R.eqv_trans (flip q) (R.abs_of_nonneg h0q))))
      exact R.add_le_add (R.ofQ_le h2) (R.le_refl _)
    have hl := int_abs_lft hN hUb hab ha hb hρ hρ1 (Q.le_trans (q_le_sub_bd' (Q.le_refl b) hρ1) hL)
    refine R.le_trans ?_ (R.le_trans hl hmono)
    have k := phi2_tan (hs1 hab) hρ ht (S := b + -a + (ρ + ρ))
      (by unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den]; push_cast; iring)
    refine R.le_trans k ?_
    exact R.le_trans (R.add_le_add (R.le_refl _) (phiQ_nonpos hρ hρ1)) (R.le_of_eqv (RE.eqv [phiQ c (b + -a + ρ)]
      (e1 := .add (.var 0) (.const 0)) (e2 := .var 0) fun v => by qringc))
  -- `a < q < b`: split at `q`
  have hm1 : Q.Lt a q := Q.lt_of_not_le h1
  have hm2 : Q.Lt q b := Q.lt_of_not_le h2
  refine R.le_of_le_of_eqv ?_ (R.eqv_symm (R.integral_add hU (lnAbs_respects c q ρ) ha hq hb hm1 hm2))
  have hl := int_abs_lft hN hU (Q.le_of_lt hm1) ha hq hρ hρ1 (Q.le_trans (q_le_sub_bd' (Q.le_of_lt hm2) hρ1) hL)
  have hr := int_abs_rgt hN hU (Q.le_of_lt hm2) hq hb hρ hρ1 (Q.le_trans (q_le_sub_bd (Q.le_of_lt hm1) hρ1) hL)
  refine R.le_trans ?_ (R.add_le_add hl hr)
  exact phi2_tan (hs1 (Q.le_of_lt hm1)) (hs1 (Q.le_of_lt hm2)) ht
    (by unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den]; push_cast; iring)

end Cx

end TDLean.Constructive
