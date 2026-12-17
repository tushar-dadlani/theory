/-
  TDLean.Constructive.CxTheta3 -- **the `θ` transformation in the Mellin variables**:
  with `ψ(e^u) = Σ_{m≥0} e^{−π(m+1)²e^u}` (the terms of `Cx.thT` at `w = 0`),
  `e^{u/2}(1 + 2ψ(e^u)) = 1 + 2ψ(e^{−u})` for every real `u`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxTheta2
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- The terms `e^{−π(m+1)²e^u}` (as in `Cx.thT`). -/
abbrev qt (u : R) (m : Nat) : Cx := ofR (R.exp (-(R.exp (R.Lm m) * R.exp u)))

theorem qt_pt (u : R) (m : Nat) : Eqv (qt u m) (pt (R.exp u) m) :=
  ofR_respects' (R.exp_respects (R.neg_respects (R.mul_respects (R.exp_Lm m) (R.eqv_refl _))))

/-- Lower bound from the inverse: `xw = 1`, `x ≤ B`, `cB = 1`, `w ≥ 0` give `c ≤ w`. -/
theorem inv_lo {x w c B : R} (hxw : R.Eqv (x * w) (R.ofQ 1)) (hcB : R.Eqv (c * B) (R.ofQ 1))
    (hc0 : R.Le (R.ofQ 0) c) (hw : R.Le (R.ofQ 0) w) (h2 : R.Le x B) : R.Le c w := by
  refine R.le_trans (R.le_of_eqv (RE.eqv [c] (e1 := .var 0) (e2 := .mul (.var 0) (.const 1))
    fun v => by qringc)) (R.le_trans (R.le_of_eqv (R.mul_respects (R.eqv_refl _) (R.eqv_symm hxw)))
      (R.le_trans (R.mul_le_mul_left' hc0 (R.mul_le_mul_nonneg h2 hw)) (R.le_of_eqv ?_)))
  refine R.eqv_trans (RE.eqv [c, B, w] (e1 := .mul (.var 0) (.mul (.var 1) (.var 2)))
    (e2 := .mul (.mul (.var 0) (.var 1)) (.var 2)) fun v => by qring) (R.eqv_trans
      (R.mul_respects hcB (R.eqv_refl _)) (RE.eqv [w] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0)
        fun v => by qringc))

theorem cB_eqv (L : Nat) : R.Eqv (R.ofQ (invSucc L) * R.ofQ (mq (L + 1))) (R.ofQ 1) :=
  RE.eqv [] (e1 := .mul (.const (invSucc L)) (.const (mq (L + 1)))) (e2 := .const 1) fun v => by
    simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den,
      show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; first | iring | (push_cast; iring)

/-- `e^t ∈ [1/(eB A + 1), eB A + 1]` for `|t| ≤ A`. -/
theorem exp_two_bounds {t : R} {A : Nat} (ht : R.Le (R.abs t) (R.ofQ (mq A))) :
    R.Le (R.ofQ (invSucc (eB A))) (R.exp t) ∧ R.Le (R.exp t) (R.ofQ (mq (eB A + 1))) := by
  have up : ∀ {s : R}, R.Le (R.abs s) (R.ofQ (mq A)) → R.Le (R.exp s) (R.ofQ (mq (eB A + 1))) :=
    fun hs => R.le_trans (rexp_le_eB' (R.le_trans (R.le_abs_self' _) hs))
      (R.ofQ_le (ofInt_le (Int.ofNat_le.2 (Nat.le_succ _))))
  refine ⟨inv_lo (x := R.exp (-t)) (R.eqv_trans (R.mul_comm _ _) (R.exp_mul_exp_neg t)) (cB_eqv _)
    (R.ofQ_le (invSucc_nonneg _)) (R.exp_nonneg _) (up (R.le_of_eqv_of_le (R.abs_neg_eqv t) ht)), up ht⟩

/-- `|u/2| ≤ A` when `|u| ≤ A`. -/
theorem half_abs {u : R} {A : Nat} (hu : R.Le (R.abs u) (R.ofQ (mq A))) :
    R.Le (R.abs (R.ofQ (invSucc 1) * u)) (R.ofQ (mq A)) :=
  R.le_trans (R.abs_mul_le_of (c := 1) (by unfold Q.Le; decide) (R.le_of_eqv_of_le
    (R.abs_of_nonneg (R.ofQ_le (invSucc_nonneg 1))) (R.ofQ_le (invSucc_le_one 1))))
    (R.le_trans (R.mul_le_mul_ofQ (by unfold Q.Le; decide) hu) (R.le_of_eqv (RE.eqv []
      (e1 := .mul (.const 1) (.const (mq A))) (e2 := .const (mq A)) fun v => by qringc)))

theorem half_add (u : R) : R.Eqv (R.ofQ (invSucc 1) * u + R.ofQ (invSucc 1) * u) u :=
  RE.eqv [u] (e1 := .add (.mul (.const (invSucc 1)) (.var 0)) (.mul (.const (invSucc 1)) (.var 0)))
    (e2 := .var 0) fun v => by
      simp only [RE.ev]; generalize v 0 = x; unfold Q.Eqv invSucc
      simp only [add_num, add_den, mul_num, mul_den]; first | iring | (push_cast; iring)

/-- A domination of `ψ(e^u)` for `|u| ≤ A`. -/
theorem qt_dbound {u : R} {A : Nat} (hu : R.Le (R.abs u) (R.ofQ (mq A))) :
    DBound (qt u) (gHK (4 * (0 + 1)) 0 (eB A)) 0 := fun n =>
  R.le_of_eqv_of_le (norm_respects (qt_pt u n)) (pt_dbound (eB A) (R.le_trans (R.le_of_eqv
    (RE.eqv [] (e1 := .const (gx 0 (eB A))) (e2 := .const (invSucc (eB A))) fun v => by
      simp only [RE.ev]; unfold gx qr Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den]
      first | iring | (push_cast; iring))) (exp_two_bounds hu).1) n)

/-- **`e^{u/2}(1 + 2ψ(e^u)) = 1 + 2ψ(e^{−u})`** (any dominations). -/
theorem theta_u {u : R} {A : Nat} (hu : R.Le (R.abs u) (R.ofQ (mq A))) {K j K' j' : Nat}
    (h1 : DBound (qt u) K j) (h2 : DBound (qt (-u)) K' j') :
    Eqv (ofR (R.exp (R.ofQ (invSucc 1) * u)) * Th (dLim _ h1)) (Th (dLim _ h2)) := by
  have hh := half_abs hu
  generalize hhd : R.ofQ (invSucc 1) * u = h at hh
  have hu2 : R.Eqv (h + h) u := by rw [← hhd]; exact half_add u
  have yy : R.Eqv (R.exp h * R.exp h) (R.exp u) :=
    R.eqv_trans (R.eqv_symm (R.exp_add h h)) (R.exp_respects hu2)
  have zz : R.Eqv (R.exp (-h) * R.exp (-h)) (R.exp (-u)) :=
    R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.exp_respects (R.eqv_trans (RE.eqv [h]
      (e1 := .add (.neg (.var 0)) (.neg (.var 0))) (e2 := .neg (.add (.var 0) (.var 0)))
        fun v => by qring) (R.neg_respects hu2)))
  have e1 : ∀ m, Eqv (pt (R.exp h * R.exp h) m) (qt u m) := fun m =>
    eqv_trans (pt_respects yy m) (eqv_symm (qt_pt u m))
  have e2 : ∀ m, Eqv (pt (R.exp (-h) * R.exp (-h)) m) (qt (-u) m) := fun m =>
    eqv_trans (pt_respects zz m) (eqv_symm (qt_pt (-u) m))
  have h1' : DBound (pt (R.exp h * R.exp h)) K j := fun n =>
    R.le_of_eqv_of_le (norm_respects (e1 n)) (h1 n)
  have h2' : DBound (pt (R.exp (-h) * R.exp (-h))) K' j' := fun n =>
    R.le_of_eqv_of_le (norm_respects (e2 n)) (h2 n)
  have hb := exp_two_bounds hh
  have t := theta_real (eB A) (R.eqv_trans (R.mul_comm _ _) (R.exp_mul_exp_neg h)) (R.exp_nonneg _)
    hb.1 hb.2 h1' h2'
  have c1 : Eqv (dLim _ h1') (dLim _ h1) := dLim_congr _ _ e1
  have c2 : Eqv (dLim _ h2') (dLim _ h2) := dLim_congr _ _ e2
  exact eqv_trans (mul_respects (eqv_refl _) (add_respects (eqv_refl _) (add_respects
    (eqv_symm c1) (eqv_symm c1)))) (eqv_trans t (add_respects (eqv_refl _) (add_respects c2 c2)))

end Cx

end TDLean.Constructive
