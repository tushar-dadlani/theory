/-
  TDLean.Constructive.CxPsiR -- **D2 (Selberg): the real theta profile**.

  `ψ(eᵘ) = Σ_{n≥0} e^{−π(n+1)²eᵘ}` with the real terms `Cx.qt` and `u` clamped to `[−A, A]`
  (`Cx.psR`, total).  On `|u| ≤ A`:
  * `‖ψ(eᵘ)‖ ≤ 4e^{−2u}` (`Cx.psR_bd`): `e^{2u}e^{−λₙeᵘ} ≤ (n+1)^{−2}` from `e^{−y}y² ≤ 4`;
  * the θ transformation in the form **`G(u) := e^{u/2}ψ(eᵘ) = ½ + ψ(e^{−u}) − ½e^{u/2}`** (`Cx.gz_theta`);
  * hence `‖G(u) − ½‖ ≤ 5e^{u/2}` for `u ≤ 0` (`Cx.gz_neg`) and `‖G(u)‖ ≤ 4e^{−u}` for `u ≥ 0` (`Cx.gz_pos`).
  `G` is the universal profile of the diagonal of `|K|²`: `e^{x/2}ψ(Beˣ) = B^{−1/2}G(x + log B)`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxIBP
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- Clamp onto `[−A, A]`. -/
abbrev clA (A : Nat) (u : R) : R := R.clampQ (-(mq A)) (mq A) u

theorem clA_abs (A : Nat) (u : R) : R.Le (R.abs (clA A u)) (R.ofQ (mq A)) :=
  clamp_abs_le (negmq_abs_le' (Nat.le_refl A)) (mq_abs_le' (Nat.le_refl A)) (sb_negmq_le A) u

theorem clA_fix {A : Nat} {u : R} (hu : R.Le (R.abs u) (R.ofQ (mq A))) : R.Eqv (clA A u) u :=
  R.clampQ_eqv (abs_box hu).1 (abs_box hu).2

theorem qt_resp {u v : R} (e : R.Eqv u v) (n : Nat) : Eqv (qt u n) (qt v n) :=
  ofR_respects' (R.exp_respects (R.neg_respects (R.mul_respects (R.eqv_refl _) (R.exp_respects e))))

/-- **`ψ(eᵘ)`** (real terms, `u` clamped to `[−A, A]`). -/
abbrev psR (A : Nat) (u : R) : Cx := dLim (qt (clA A u)) (qt_dbound (clA_abs A u))

theorem psR_eq {A : Nat} {u : R} (hu : R.Le (R.abs u) (R.ofQ (mq A))) {K j : Nat} (h : DBound (qt u) K j) :
    Eqv (psR A u) (dLim (qt u) h) :=
  dLim_congr _ _ (fun n => qt_resp (clA_fix hu) n)

theorem psR_resp (A : Nat) {u v : R} (e : R.Eqv u v) : Eqv (psR A u) (psR A v) :=
  dLim_congr _ _ (fun n => qt_resp (R.clampQ_respects _ _ e) n)

theorem rabs_negle {u : R} {A : Nat} (hu : R.Le (R.abs u) (R.ofQ (mq A))) : R.Le (R.abs (-u)) (R.ofQ (mq A)) :=
  R.le_of_eqv_of_le (R.abs_neg_eqv u) hu

/-! ## Decay -/

/-- `e^{2u}e^{−λₙeᵘ} ≤ (n+1)^{−2}`. -/
theorem qt_sq_bd (u : R) (n : Nat) :
    R.Le (R.exp (u + u) * R.exp (-(R.exp (R.Lm n) * R.exp u))) (R.ofQ (invSucc n) * R.ofQ (invSucc n)) := by
  have hE := R.exp_nonneg u
  have hc0 : R.Le (R.ofQ 0) (R.ofQ (mq (2 * (n + 1))) * R.exp u) := R.mul_nonneg (mq_nn _) hE
  have hcy : R.Le (R.ofQ (mq (2 * (n + 1))) * R.exp u) (R.exp (R.Lm n) * R.exp u) :=
    R.mul_le_mul_nonneg (R.le_trans (mqle (Nat.mul_le_mul_left 2 (Nat.le_mul_self (n + 1)))) (lamN_ge n)) hE
  have hy0 := R.le_trans hc0 hcy
  have h4 := exp_neg_sq hy0
  have hQ := R.exp_nonneg (-(R.exp (R.Lm n) * R.exp u))
  generalize R.exp (-(R.exp (R.Lm n) * R.exp u)) = W at h4 hQ ⊢
  generalize hyd : R.exp (R.Lm n) * R.exp u = y at hcy hy0 h4
  have hsq : R.Le (W * ((R.ofQ (mq (2 * (n + 1))) * R.exp u) * (R.ofQ (mq (2 * (n + 1))) * R.exp u))) (R.ofQ (mq 4)) :=
    R.le_trans (R.mul_le_mul_left' hQ (rmul_le2 hcy hcy hy0 hc0)) h4
  refine R.le_trans (R.le_of_eqv (R.mul_respects (R.exp_add u u) (R.eqv_refl W))) (R.le_trans (div_sq (B := R.ofQ 1) n ?_)
    (R.le_of_eqv (RE.eqv [R.ofQ (invSucc n) * R.ofQ (invSucc n)] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0)
      fun _ => by simp only [RE.ev]; qeqA)))
  refine R.le_cancel (c := 0) (X := R.ofQ (mq 4)) (R.ofQ_le (by unfold Q.Le mq ofInt invSucc; decide)) ?_
  refine R.le_trans (R.le_of_eqv ?_) (R.le_trans hsq (R.le_of_eqv ?_))
  · exact RE.eqv [R.exp u, W] (e1 := .mul (.const (mq 4)) (.mul (.mul (.mul (.var 0) (.var 0)) (.var 1)) (.const (mq ((n + 1) * (n + 1))))))
      (e2 := .mul (.var 1) (.mul (.mul (.const (mq (2 * (n + 1)))) (.var 0)) (.mul (.const (mq (2 * (n + 1)))) (.var 0))))
      fun v => by
        simp only [RE.ev]; generalize v 0 = a; generalize v 1 = b
        unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]; push_cast; iring
  · exact RE.eqv [] (e1 := .const (mq 4)) (e2 := .mul (.const (mq 4)) (.const 1)) fun _ => by
      simp only [RE.ev]; first | decide | (unfold Q.Eqv; decide) | (unfold Q.Eqv mq ofInt; decide) | qeqA

/-- The weighted terms `e^{2u}·e^{−λₙeᵘ}` are dominated by `(n+1)^{−2}`. -/
theorem qtw_dbound (u : R) : DBound (fun n => ofR (R.exp (u + u)) * qt u n) 1 0 := fun n => by
  refine R.le_of_eqv_of_le (R.eqv_trans (norm_ofR_mul _ _) (R.mul_respects (R.abs_of_nonneg (R.exp_nonneg _))
    (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (R.exp_nonneg _))))) (R.le_trans (qt_sq_bd u n) (R.le_of_eqv ?_))
  exact R.eqv_trans (RE.eqv [R.ofQ (invSucc n) * R.ofQ (invSucc n)] (e1 := .var 0) (e2 := .mul (.const (mq 1)) (.var 0))
    fun _ => by simp only [RE.ev]; qeqA) (R.mul_respects (R.eqv_refl _) (R.eqv_symm (rpow2 n)))

/-- **`‖ψ(eᵘ)‖ ≤ 4e^{−2u}`.** -/
theorem psR_bd {A : Nat} {u : R} (hu : R.Le (R.abs u) (R.ofQ (mq A))) :
    R.Le (norm (psR A u)) (R.ofQ (mq 4) * R.exp (-(u + u))) := by
  have e := dLim_cmul (ofR (R.exp (u + u))) (qt_dbound hu) (qtw_dbound u)
  have b := dLim_bd (qtw_dbound u)
  have h4 : R.Le (R.exp (u + u) * norm (psR A u)) (R.ofQ (mq 4)) := by
    refine R.le_trans (R.le_of_eqv (R.eqv_symm (R.eqv_trans (norm_ofR_mul _ _)
      (R.mul_respects (R.abs_of_nonneg (R.exp_nonneg _)) (R.eqv_refl _))))) (R.le_trans (R.le_of_eqv (norm_respects
        (mul_respects (eqv_refl _) (psR_eq hu (qt_dbound hu))))) (R.le_trans (R.le_of_eqv (norm_respects (eqv_symm e)))
          (R.le_trans b (R.le_of_eqv (RE.eqv [] (e1 := .const (mq (1 * (0 + 2) + 2))) (e2 := .const (mq 4))
            fun _ => by simp only [RE.ev]; first | decide | (unfold Q.Eqv mq ofInt; decide) | qeqA)))))
  have hm := R.mul_le_mul_left' (R.exp_nonneg (-(u + u))) h4
  refine R.le_trans (R.le_of_eqv ?_) (R.le_trans hm (R.le_of_eqv (R.mul_comm _ _)))
  have ee := R.exp_mul_exp_neg (u + u)
  refine R.eqv_trans (RE.eqv [norm (psR A u)] (e1 := .var 0) (e2 := .mul (.const 1) (.var 0)) fun _ => by
    simp only [RE.ev]; qeqA) (R.eqv_trans (R.mul_respects (R.eqv_symm (R.eqv_trans (R.mul_comm _ _) ee)) (R.eqv_refl _)) ?_)
  exact RE.eqv [R.exp (-(u + u)), R.exp (u + u), norm (psR A u)] (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2))
    (e2 := .mul (.var 0) (.mul (.var 1) (.var 2))) fun _ => by simp only [RE.ev]; qeqA

/-! ## The θ transformation for `G(u) = e^{u/2}ψ(eᵘ)` -/

/-- `G(u) = e^{u/2}ψ(eᵘ)`. -/
abbrev gzR (A : Nat) (u : R) : Cx := ofR (R.exp (R.ofQ (invSucc 1) * u)) * psR A u

theorem gzR_resp (A : Nat) {u v : R} (e : R.Eqv u v) : Eqv (gzR A u) (gzR A v) :=
  mul_respects (ofR_respects' (R.exp_respects (R.mul_respects (R.eqv_refl _) e))) (psR_resp A e)

theorem thR_alg (e : R) (P P' : Cx) (h : Eqv (ofR e * Th P) (Th P')) :
    Eqv (ofR e * P) (ofR (R.ofQ (invSucc 1)) + P' + -(ofR (R.ofQ (invSucc 1)) * ofR e)) := by
  have h1 : Eqv (ofR e * P) (ofR (R.ofQ (invSucc 1)) * (ofR e * Th P) + -(ofR (R.ofQ (invSucc 1)) * ofR e)) :=
    ⟨RE.eqv [e, P.re, P.im] (e1 := .add (.mul (.var 0) (.var 1)) (.neg (.mul (.const 0) (.var 2))))
      (e2 := .add (.add (.mul (.const (invSucc 1)) (.add (.mul (.var 0) (.add (.const 1) (.add (.var 1) (.var 1))))
          (.neg (.mul (.const 0) (.add (.const 0) (.add (.var 2) (.var 2)))))))
        (.neg (.mul (.const 0) (.add (.mul (.var 0) (.add (.const 0) (.add (.var 2) (.var 2))))
          (.mul (.const 0) (.add (.const 1) (.add (.var 1) (.var 1))))))))
        (.neg (.add (.mul (.const (invSucc 1)) (.var 0)) (.neg (.mul (.const 0) (.const 0))))))
      fun _ => by simp only [RE.ev]; qeqA,
     RE.eqv [e, P.re, P.im] (e1 := .add (.mul (.var 0) (.var 2)) (.mul (.const 0) (.var 1)))
      (e2 := .add (.add (.mul (.const (invSucc 1)) (.add (.mul (.var 0) (.add (.const 0) (.add (.var 2) (.var 2))))
          (.mul (.const 0) (.add (.const 1) (.add (.var 1) (.var 1))))))
        (.mul (.const 0) (.add (.mul (.var 0) (.add (.const 1) (.add (.var 1) (.var 1))))
          (.neg (.mul (.const 0) (.add (.const 0) (.add (.var 2) (.var 2))))))))
        (.neg (.add (.mul (.const (invSucc 1)) (.const 0)) (.mul (.const 0) (.var 0)))))
      fun _ => by simp only [RE.ev]; qeqA⟩
  refine eqv_trans h1 (eqv_trans (add_respects (mul_respects (eqv_refl _) h) (eqv_refl _)) ?_)
  exact ⟨RE.eqv [P'.re, P'.im, e] (e1 := .add (.add (.mul (.const (invSucc 1)) (.add (.const 1) (.add (.var 0) (.var 0))))
        (.neg (.mul (.const 0) (.add (.const 0) (.add (.var 1) (.var 1))))))
        (.neg (.add (.mul (.const (invSucc 1)) (.var 2)) (.neg (.mul (.const 0) (.const 0))))))
      (e2 := .add (.add (.const (invSucc 1)) (.var 0)) (.neg (.add (.mul (.const (invSucc 1)) (.var 2)) (.neg (.mul (.const 0) (.const 0))))))
      fun _ => by simp only [RE.ev]; qeqA,
    RE.eqv [P'.re, P'.im, e] (e1 := .add (.add (.mul (.const (invSucc 1)) (.add (.const 0) (.add (.var 1) (.var 1))))
        (.mul (.const 0) (.add (.const 1) (.add (.var 0) (.var 0)))))
        (.neg (.add (.mul (.const (invSucc 1)) (.const 0)) (.mul (.const 0) (.var 2)))))
      (e2 := .add (.add (.const 0) (.var 1)) (.neg (.add (.mul (.const (invSucc 1)) (.const 0)) (.mul (.const 0) (.var 2)))))
      fun _ => by simp only [RE.ev]; qeqA⟩

/-- **`G(u) = ½ + ψ(e^{−u}) − ½e^{u/2}`** for `|u| ≤ A`. -/
theorem gz_theta {A : Nat} {u : R} (hu : R.Le (R.abs u) (R.ofQ (mq A))) :
    Eqv (gzR A u) (ofR (R.ofQ (invSucc 1)) + psR A (-u) + -(ofR (R.ofQ (invSucc 1)) * ofR (R.exp (R.ofQ (invSucc 1) * u)))) := by
  have t := theta_u hu (qt_dbound hu) (qt_dbound (rabs_negle hu))
  have t' : Eqv (ofR (R.exp (R.ofQ (invSucc 1) * u)) * Th (psR A u)) (Th (psR A (-u))) := by
    have p1 := psR_eq hu (qt_dbound hu)
    have p2 := psR_eq (rabs_negle hu) (qt_dbound (rabs_negle hu))
    exact eqv_trans (mul_respects (eqv_refl _) (add_respects (eqv_refl _) (add_respects p1 p1)))
      (eqv_trans t (add_respects (eqv_refl _) (add_respects (eqv_symm p2) (eqv_symm p2))))
  exact thR_alg _ _ _ t'

theorem norm_half_ofR (x : R) (hx : R.Le (R.ofQ 0) x) :
    R.Eqv (norm (ofR (R.ofQ (invSucc 1)) * ofR x)) (R.ofQ (invSucc 1) * x) :=
  R.eqv_trans (norm_ofR_mul _ _) (R.mul_respects (R.abs_of_nonneg (R.ofQ_le (invSucc_nonneg 1)))
    (R.eqv_trans (norm_ofR x) (R.abs_of_nonneg hx)))

theorem q32_nn : Q.Le 0 (mq 3 * invSucc 1) := by unfold Q.Le mq ofInt invSucc; decide

/-- **`‖G(u) − ½‖ ≤ 5e^{u/2}` for `u ≤ 0`.** -/
theorem gz_neg {A : Nat} {u : R} (hu : R.Le (R.abs u) (R.ofQ (mq A))) (h0 : R.Le u (R.ofQ 0)) :
    R.Le (norm (gzR A u + -ofR (R.ofQ (invSucc 1)))) (R.ofQ (mq 5) * R.exp (R.ofQ (invSucc 1) * u)) := by
  have hb := psR_bd (rabs_negle hu)
  have hl : R.Le (-(-u + -u)) (R.ofQ (invSucc 1) * u) :=
    R.le_trans (R.le_of_eqv (RE.eqv [u] (e1 := .neg (.add (.neg (.var 0)) (.neg (.var 0))))
      (e2 := .add (.mul (.const (invSucc 1)) (.var 0)) (.mul (.const (mq 3 * invSucc 1)) (.var 0))) fun _ => by
        simp only [RE.ev]; qeqA))
      (R.le_trans (R.add_le_add (R.le_refl _) (R.mul_le_mul_left' (R.ofQ_le q32_nn) h0))
        (R.le_of_eqv (RE.eqv [u] (e1 := .add (.mul (.const (invSucc 1)) (.var 0)) (.mul (.const (mq 3 * invSucc 1)) (.const 0)))
          (e2 := .mul (.const (invSucc 1)) (.var 0)) fun _ => by simp only [RE.ev]; qeqA)))
  have he := R.exp_mono hl
  have hE := R.exp_nonneg (R.ofQ (invSucc 1) * u)
  have e : Eqv (gzR A u + -ofR (R.ofQ (invSucc 1)))
      (psR A (-u) + -(ofR (R.ofQ (invSucc 1)) * ofR (R.exp (R.ofQ (invSucc 1) * u)))) := by
    refine eqv_trans (add_respects (gz_theta hu) (eqv_refl _)) ?_
    generalize psR A (-u) = P; generalize ofR (R.ofQ (invSucc 1)) * ofR (R.exp (R.ofQ (invSucc 1) * u)) = W
    exact ⟨RE.eqv [P.re, W.re] (e1 := .add (.add (.add (.const (invSucc 1)) (.var 0)) (.neg (.var 1))) (.neg (.const (invSucc 1))))
        (e2 := .add (.var 0) (.neg (.var 1))) fun _ => by simp only [RE.ev]; qeqA,
      RE.eqv [P.im, W.im] (e1 := .add (.add (.add (.const 0) (.var 0)) (.neg (.var 1))) (.neg (.const 0)))
        (e2 := .add (.var 0) (.neg (.var 1))) fun _ => by simp only [RE.ev]; qeqA⟩
  refine R.le_of_eqv_of_le (norm_respects e) (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add
    (R.le_trans hb (R.mul_le_mul_left' (mq_nn 4) he)) (R.le_of_eqv (R.eqv_trans (norm_neg _) (norm_half_ofR _ hE)))) ?_))
  refine R.le_trans (R.add_le_add (R.le_refl _) (R.mul_le_mul_nonneg (R.ofQ_le (invSucc_le_one 1)) hE)) (R.le_of_eqv ?_)
  exact RE.eqv [R.exp (R.ofQ (invSucc 1) * u)] (e1 := .add (.mul (.const (mq 4)) (.var 0)) (.mul (.const 1) (.var 0)))
    (e2 := .mul (.const (mq 5)) (.var 0)) fun _ => by simp only [RE.ev]; qeqA

/-- **`‖G(u)‖ ≤ 4e^{−u}` for `u ≥ 0`.** -/
theorem gz_pos {A : Nat} {u : R} (hu : R.Le (R.abs u) (R.ofQ (mq A))) (h0 : R.Le (R.ofQ 0) u) :
    R.Le (norm (gzR A u)) (R.ofQ (mq 4) * R.exp (-u)) := by
  have hb := psR_bd hu
  have hE := R.exp_nonneg (R.ofQ (invSucc 1) * u)
  have hl : R.Le (R.ofQ (invSucc 1) * u + -(u + u)) (-u) :=
    R.le_trans (R.le_of_eqv (RE.eqv [u] (e1 := .add (.mul (.const (invSucc 1)) (.var 0)) (.neg (.add (.var 0) (.var 0))))
      (e2 := .add (.neg (.var 0)) (.neg (.mul (.const (invSucc 1)) (.var 0)))) fun _ => by simp only [RE.ev]; qeqA))
      (R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.mul_nonneg (R.ofQ_le (invSucc_nonneg 1)) h0)))
        (R.le_of_eqv (RE.eqv [u] (e1 := .add (.neg (.var 0)) (.neg (.const 0))) (e2 := .neg (.var 0)) fun _ => by
          simp only [RE.ev]; qeqA)))
  refine R.le_of_eqv_of_le (R.eqv_trans (norm_ofR_mul _ _) (R.mul_respects (R.abs_of_nonneg hE) (R.eqv_refl _)))
    (R.le_trans (R.mul_le_mul_left' hE hb) ?_)
  refine R.le_trans (R.le_of_eqv ?_) (R.mul_le_mul_left' (mq_nn 4) (R.exp_mono hl))
  refine R.eqv_trans ?_ (R.mul_respects (R.eqv_refl _) (R.eqv_symm (R.exp_add _ _)))
  exact RE.eqv [R.exp (R.ofQ (invSucc 1) * u), R.exp (-(u + u))] (e1 := .mul (.var 0) (.mul (.const (mq 4)) (.var 1)))
    (e2 := .mul (.const (mq 4)) (.mul (.var 0) (.var 1))) fun _ => by simp only [RE.ev]; qeqA

end Cx

end TDLean.Constructive
