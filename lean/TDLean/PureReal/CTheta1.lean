/-
  TDLean.PureReal.CTheta1 -- **H71: the Gaussian integral and the `θ` transformation at rational squares, with no axioms at
  all** (the parts of `TDLean.Constructive.CxTheta1` the RH chain uses): `r A(r²) = A(1)` for rational `r > 0` (rescaling,
  `C.gA_scale`), `A(1) = ∫_ℝ e^{−πu²} du = 1` (Poisson at `x = 1`, where both sides are `θ(1) ≥ 1`; **`C.gA_one`**), and
  **`C.theta_sq`**: `r Σ_{n∈ℤ} e^{−πr²n²} = Σ_{m∈ℤ} e^{−πm²/r²}`.

  Guards: `TDLean/Audit/PureRealWave111.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CPoisson4

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

def th1_algL : CE := (.add (.add (.ofQ 1) (.var 0)) (.var 0))
def th1_algR : CE := (.add (.ofQ 1) (.add (.var 0) (.var 0)))

theorem th1_alg (D : C) : Eqv (((ofR (R.ofQ 1)) + D) + D) ((ofR (R.ofQ 1)) + (D + D)) := by
  have e : Eqv (th1_algL.toC [D]) (th1_algR.toC [D]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def th2_algL : CE := (.mul (.var 0) (.add (.var 1) (.neg (.ofQ 1))))
def th2_algR : CE := (.add (.mul (.var 1) (.var 0)) (.neg (.var 0)))

theorem th2_alg (t A : C) : Eqv (t * (A + (-(ofR (R.ofQ 1))))) ((A * t) + (-t)) := by
  have e : Eqv (th2_algL.toC [t, A]) (th2_algR.toC [t, A]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e


/-- `r² = (P+1)²/(Q+1)²` as `(p'+1)/(q+1)`. -/
theorem gx_sq (P Qn : Nat) : Q.Eqv (gx (P * P + 2 * P) (Qn * Qn + 2 * Qn)) (qr (P + 1) Qn * qr (P + 1) Qn) := by
  show Q.Eqv (qn (P * P + 2 * P + 1) * invSucc (Qn * Qn + 2 * Qn)) (qn (P + 1) * invSucc Qn * (qn (P + 1) * invSucc Qn))
  pring

theorem gG_scale_pt (P Qn : Nat) (u : R) : Eqv (gG 0 0 (R.ofQ (qr (P + 1) Qn) * u)) (gG (P * P + 2 * P) (Qn * Qn + 2 * Qn) u) := by
  have hx1 : R.Eqv (R.ofQ (gx 0 0)) (R.ofQ 1) := R.ofQ_eqv (by decide)
  have e2 : R.Eqv (R.ofQ (gx (P * P + 2 * P) (Qn * Qn + 2 * Qn))) (R.ofQ (qr (P + 1) Qn) * R.ofQ (qr (P + 1) Qn)) :=
    R.eqv_trans (R.ofQ_eqv (gx_sq P Qn)) (R.eqv_symm (R.ofQ_mulE _ _))
  refine cexp_respects (neg_respects ?_)
  refine eqv_trans (mul_respects (ofR_respects' (R.mul_respects (R.eqv_refl _) hx1)) (eqv_refl _))
    (eqv_trans ?_ (mul_respects (ofR_respects' (R.mul_respects (R.eqv_refl _) (R.eqv_symm e2))) (eqv_refl _)))
  generalize R.pi = Pp; generalize R.ofQ (qr (P + 1) Qn) = r
  refine ⟨?_, ?_⟩
  · show R.Eqv (Pp * R.ofQ 1 * (r * u * (r * u) + -(R.ofQ 0 * R.ofQ 0)) + -(R.ofQ 0 * (r * u * R.ofQ 0 + R.ofQ 0 * (r * u))))
      (Pp * (r * r) * (u * u + -(R.ofQ 0 * R.ofQ 0)) + -(R.ofQ 0 * (u * R.ofQ 0 + R.ofQ 0 * u)))
    exact RE.eqv [Pp, r, u]
      (e1 := .add (.mul (.mul (.var 0) (.const 1)) (.add (.mul (.mul (.var 1) (.var 2)) (.mul (.var 1) (.var 2))) (.neg (.mul (.const 0) (.const 0)))))
        (.neg (.mul (.const 0) (.add (.mul (.mul (.var 1) (.var 2)) (.const 0)) (.mul (.const 0) (.mul (.var 1) (.var 2)))))))
      (e2 := .add (.mul (.mul (.var 0) (.mul (.var 1) (.var 1))) (.add (.mul (.var 2) (.var 2)) (.neg (.mul (.const 0) (.const 0)))))
        (.neg (.mul (.const 0) (.add (.mul (.var 2) (.const 0)) (.mul (.const 0) (.var 2)))))) fun v => by
        show Q.Eqv (v 0 * 1 * (v 1 * v 2 * (v 1 * v 2) + -(0 * 0)) + -(0 * (v 1 * v 2 * 0 + 0 * (v 1 * v 2))))
          (v 0 * (v 1 * v 1) * (v 2 * v 2 + -(0 * 0)) + -(0 * (v 2 * 0 + 0 * v 2)))
        generalize v 0 = a; generalize v 1 = b; generalize v 2 = c; pring
  · show R.Eqv (Pp * R.ofQ 1 * (r * u * R.ofQ 0 + R.ofQ 0 * (r * u)) + R.ofQ 0 * (r * u * (r * u) + -(R.ofQ 0 * R.ofQ 0)))
      (Pp * (r * r) * (u * R.ofQ 0 + R.ofQ 0 * u) + R.ofQ 0 * (u * u + -(R.ofQ 0 * R.ofQ 0)))
    exact RE.eqv [Pp, r, u]
      (e1 := .add (.mul (.mul (.var 0) (.const 1)) (.add (.mul (.mul (.var 1) (.var 2)) (.const 0)) (.mul (.const 0) (.mul (.var 1) (.var 2)))))
        (.mul (.const 0) (.add (.mul (.mul (.var 1) (.var 2)) (.mul (.var 1) (.var 2))) (.neg (.mul (.const 0) (.const 0))))))
      (e2 := .add (.mul (.mul (.var 0) (.mul (.var 1) (.var 1))) (.add (.mul (.var 2) (.const 0)) (.mul (.const 0) (.var 2))))
        (.mul (.const 0) (.add (.mul (.var 2) (.var 2)) (.neg (.mul (.const 0) (.const 0)))))) fun v => by
        show Q.Eqv (v 0 * 1 * (v 1 * v 2 * 0 + 0 * (v 1 * v 2)) + 0 * (v 1 * v 2 * (v 1 * v 2) + -(0 * 0)))
          (v 0 * (v 1 * v 1) * (v 2 * 0 + 0 * v 2) + 0 * (v 2 * v 2 + -(0 * 0)))
        generalize v 0 = a; generalize v 1 = b; generalize v 2 = c; pring

/-- **`r A(r²) = A(1)`** for `r = (P+1)/(Q+1)`. -/
theorem gA_scale (P Qn : Nat) : Eqv (ofR (R.ofQ (qr (P + 1) Qn)) * gA (P * P + 2 * P) (Qn * Qn + 2 * Qn)) (gA 0 0) := by
  have hU' := locuc_congr (fun u => eqv_symm (gG_scale_pt P Qn u)) (gG_locuc (P * P + 2 * P) (Qn * Qn + 2 * Qn))
  have hD' := decay_congr (fun u => eqv_symm (gG_scale_pt P Qn u)) (gG_tdecay (P * P + 2 * P) (Qn * Qn + 2 * Qn))
  have sc := LInt_scale (p := P + 1) (q := Qn) (Nat.succ_le_succ (Nat.zero_le P)) (gG_locuc 0 0) (gG_tdecay 0 0) hU' hD'
  have c := LInt_congr hU' hD' (gG_locuc (P * P + 2 * P) (Qn * Qn + 2 * Qn)) (gG_tdecay (P * P + 2 * P) (Qn * Qn + 2 * Qn)) (gG_scale_pt P Qn)
  exact eqv_trans (mul_respects (eqv_refl _) (eqv_symm c)) sc

/-! ### Real positive series -/

theorem dLim_re_ge {f : Nat → C} {K j : Nat} (hf : DBound f K j) {c : R} (N0 : Nat) (h : ∀ N, N0 ≤ N → R.Le c (dsum f N).re) : R.Le c (dLim f hf).re := by
  refine R.le_of_le_add_small (c := 2) fun k => ?_
  have e := dLim_spec hf k (dμ K j k + N0) (Nat.le_add_right _ _)
  have h1 := h (dμ K j k + N0) (Nat.le_add_left _ _)
  generalize dLim f hf = L at e ⊢
  generalize dsum f (dμ K j k + N0) = S at e h1
  have hre : R.Le (S.re + -L.re) (R.ofQ (invSucc k + invSucc k)) := R.le_trans (R.le_abs_self' _) (R.le_trans (abs_re_le (S + -L)) e)
  generalize S.re = sr at h1 hre
  generalize L.re = lr at hre ⊢
  refine R.le_trans h1 (R.le_trans (R.le_of_eqv (RE.eqv [sr, lr] (e1 := .var 0) (e2 := .add (.var 1) (.add (.var 0) (.neg (.var 1)))) fun v => by
    show Q.Eqv (v 0) (v 1 + (v 0 + -v 1))
    generalize v 0 = a; generalize v 1 = b; pring)) (R.add_le_add (R.le_refl _) (R.le_trans hre (R.le_of_eqv (two_k_eqv k)))))

theorem dsum_im_zero {f : Nat → C} (h : ∀ n, R.Eqv (f n).im (R.ofQ 0)) : ∀ N, R.Eqv (dsum f N).im (R.ofQ 0)
  | 0 => h 0
  | N + 1 => R.eqv_trans (R.add_respects (dsum_im_zero h N) (h _)) (add_zero_r _)

theorem dLim_im_zero {f : Nat → C} {K j : Nat} (hf : DBound f K j) (h : ∀ n, R.Eqv (f n).im (R.ofQ 0)) : R.Eqv (dLim f hf).im (R.ofQ 0) := by
  refine R.eqv_of_small 2 fun k => ?_
  have e := dLim_spec hf k (dμ K j k) (Nat.le_refl _)
  have hs := dsum_im_zero h (dμ K j k)
  generalize dLim f hf = L at e ⊢
  generalize dsum f (dμ K j k) = S at e hs
  have him : R.Le (R.abs (S.im + -L.im)) (R.ofQ (invSucc k + invSucc k)) := R.le_trans (abs_im_le (S + -L)) e
  generalize S.im = si at him hs
  generalize L.im = li at him ⊢
  have eq : R.Eqv (li + -R.ofQ 0) (-(si + -li) + si) :=
    RE.eqv [si, li] (e1 := .add (.var 1) (.neg (.const 0))) (e2 := .add (.neg (.add (.var 0) (.neg (.var 1)))) (.var 0)) fun v => by
      show Q.Eqv (v 1 + -0) (-(v 0 + -v 1) + v 0)
      generalize v 0 = a; generalize v 1 = b; pring
  refine R.le_trans (R.le_of_eqv (R.abs_respects eq)) (R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add (R.le_of_eqv_of_le (R.abs_neg_eqv _) him)
    (R.le_of_eqv (R.eqv_trans (R.abs_respects hs) R.abs_zero_eqv))) (R.le_of_eqv ?_)))
  exact R.eqv_trans (add_zero_r _) (two_k_eqv k)

section
variable (p' q : Nat)

/-- The Gaussian on the real line is real. -/
theorem gF_real (a u : R) : Eqv (gF a ⟨u, R.ofQ 0⟩) (ofR (R.exp (-(a * (u * u))))) := by
  have h : Eqv (-(ofR a * ((⟨u, R.ofQ 0⟩ : C) * ⟨u, R.ofQ 0⟩))) (ofR (-(a * (u * u)))) := by
    refine ⟨?_, ?_⟩
    · show R.Eqv (-(a * (u * u + -(R.ofQ 0 * R.ofQ 0)) + -(R.ofQ 0 * (u * R.ofQ 0 + R.ofQ 0 * u)))) (-(a * (u * u)))
      exact RE.eqv [a, u] (e1 := .neg (.add (.mul (.var 0) (.add (.mul (.var 1) (.var 1)) (.neg (.mul (.const 0) (.const 0)))))
          (.neg (.mul (.const 0) (.add (.mul (.var 1) (.const 0)) (.mul (.const 0) (.var 1)))))))
        (e2 := .neg (.mul (.var 0) (.mul (.var 1) (.var 1)))) fun v => by
          show Q.Eqv (-(v 0 * (v 1 * v 1 + -(0 * 0)) + -(0 * (v 1 * 0 + 0 * v 1)))) (-(v 0 * (v 1 * v 1)))
          generalize v 0 = x; generalize v 1 = y; pring
    · show R.Eqv (-(a * (u * R.ofQ 0 + R.ofQ 0 * u) + R.ofQ 0 * (u * u + -(R.ofQ 0 * R.ofQ 0)))) (R.ofQ 0)
      exact RE.eqv [a, u] (e1 := .neg (.add (.mul (.var 0) (.add (.mul (.var 1) (.const 0)) (.mul (.const 0) (.var 1))))
          (.mul (.const 0) (.add (.mul (.var 1) (.var 1)) (.neg (.mul (.const 0) (.const 0)))))))
        (e2 := .const 0) fun v => by
          show Q.Eqv (-(v 0 * (v 1 * 0 + 0 * v 1) + 0 * (v 1 * v 1 + -(0 * 0)))) 0
          generalize v 0 = x; generalize v 1 = y; pring
  exact eqv_trans (cexp_respects h) (cexp_ofR _)

/-- `g(u) = e^{−πxu²}` is real. -/
theorem gG_real (u : R) : Eqv (gG p' q u) (ofR (R.exp (-(ga p' q * (u * u))))) := gF_real _ u

theorem gG_re_nonneg (u : R) : R.Le (R.ofQ 0) (gG p' q u).re := R.le_trans (R.exp_nonneg _) (R.le_of_eqv (R.eqv_symm (gG_real p' q u).1))

theorem gG_im_zero (u : R) : R.Eqv (gG p' q u).im (R.ofQ 0) := (gG_real p' q u).2

theorem gG_zero : Eqv (gG p' q (R.ofQ (qn 0))) (ofR (R.ofQ 1)) :=
  eqv_trans (gG_real p' q _) (ofR_respects' (R.eqv_trans (R.exp_respects (by
    generalize ga p' q = a
    exact RE.eqv [a] (e1 := .neg (.mul (.var 0) (.mul (.const (qn 0)) (.const (qn 0))))) (e2 := .const 0) fun v => by
      show Q.Eqv (-(v 0 * (qn 0 * qn 0))) 0
      generalize v 0 = x; pring)) R.exp_zero))

theorem dsum_re_nonneg {f : Nat → C} (h : ∀ n, R.Le (R.ofQ 0) (f n).re) : ∀ N, R.Le (R.ofQ 0) (dsum f N).re
  | 0 => h 0
  | N + 1 => R.add_nonneg2 (dsum_re_nonneg h N) (h _)

end

theorem gC00 (m : Nat) : Eqv (gC 0 0 m) (gG 0 0 (R.ofQ (qn m))) := by
  have hbR : R.Eqv (R.ofQ (gb 0 0 m)) (R.ofQ (qn m)) := R.ofQ_eqv (show Q.Eqv (qn m * (qn (0 + 1) * invSucc 0)) (qn m) by generalize qn m = a; pring)
  refine cexp_respects ⟨?_, ?_⟩
  · refine R.eqv_trans (R.neg_respects (R.mul_respects (R.eqv_refl _) (R.mul_respects hbR hbR))) ?_
    generalize ga 0 0 = a; generalize R.ofQ (qn m) = M
    exact RE.eqv [a, M] (e1 := .neg (.mul (.var 0) (.mul (.var 1) (.var 1))))
      (e2 := .neg (.add (.mul (.var 0) (.add (.mul (.var 1) (.var 1)) (.neg (.mul (.const 0) (.const 0)))))
        (.neg (.mul (.const 0) (.add (.mul (.var 1) (.const 0)) (.mul (.const 0) (.var 1))))))) fun v => by
        show Q.Eqv (-(v 0 * (v 1 * v 1))) (-(v 0 * (v 1 * v 1 + -(0 * 0)) + -(0 * (v 1 * 0 + 0 * v 1))))
        generalize v 0 = x; generalize v 1 = y; pring
  · show R.Eqv (-(R.ofQ 0)) (-(ga 0 0 * (R.ofQ (qn m) * R.ofQ 0 + R.ofQ 0 * R.ofQ (qn m)) + R.ofQ 0 * (R.ofQ (qn m) * R.ofQ (qn m) + -(R.ofQ 0 * R.ofQ 0))))
    generalize ga 0 0 = a; generalize R.ofQ (qn m) = M
    exact RE.eqv [a, M] (e1 := .neg (.const 0))
      (e2 := .neg (.add (.mul (.var 0) (.add (.mul (.var 1) (.const 0)) (.mul (.const 0) (.var 1)))) (.mul (.const 0) (.add (.mul (.var 1) (.var 1))
        (.neg (.mul (.const 0) (.const 0))))))) fun v => by
        show Q.Eqv (-0) (-(v 0 * (v 1 * 0 + 0 * v 1) + 0 * (v 1 * v 1 + -(0 * 0))))
        generalize v 0 = x; generalize v 1 = y; pring

/-- **`∫_ℝ e^{−πu²} du = 1`.** -/
theorem gA_one : Eqv (gA 0 0) (ofR (R.ofQ 1)) := by
  have hDa := dbA1 0 0
  generalize hDadef : dLim _ hDa = Da
  have hθ : Eqv (gPer 0 0 (R.ofQ 0)) (ofR (R.ofQ 1) + (Da + Da)) := by
    refine eqv_trans (gPer_zero 0 0) ?_
    have sA := dLim_succ (dbA 0 0) hDa
    have cB : Eqv (dLim _ (dbB1 0 0)) (dLim _ hDa) := dLim_congr _ _ fun n => gG_even 0 0 _
    rw [hDadef] at sA cB
    exact eqv_trans (add_respects (eqv_trans sA (add_respects (gG_zero 0 0) (eqv_refl _))) cB) (th1_alg _)
  have hW : Eqv (gWW 0 0) (ofR (R.ofQ 1) + (Da + Da)) := by
    have c : Eqv (gD 0 0) Da := by
      rw [← hDadef]; exact dLim_congr _ _ fun i => gC00 (i + 1)
    exact add_respects (eqv_refl _) (add_respects c c)
  have hP := poisson 0 0
  have hDre : R.Le (R.ofQ 0) Da.re := by
    rw [← hDadef]; exact dLim_re_ge _ 0 fun N _ => dsum_re_nonneg (fun n => gG_re_nonneg 0 0 _) N
  have hDim : R.Eqv Da.im (R.ofQ 0) := by
    rw [← hDadef]; exact dLim_im_zero _ fun n => gG_im_zero 0 0 _
  generalize gPer 0 0 (R.ofQ 0) = θ at hθ hP
  generalize gA 0 0 = A at hP ⊢
  have hθA : Eqv θ (A * θ) := eqv_trans hP (mul_respects (eqv_refl _) (eqv_trans hW (eqv_symm hθ)))
  have ht : Eqv θ (ofR (R.ofQ 1 + (Da.re + Da.re))) := eqv_trans hθ ⟨R.eqv_refl _,
    R.eqv_trans (R.add_respects (R.eqv_refl _) (R.add_respects hDim hDim)) (RE.eqv [] (e1 := .add (.const 0) (.add (.const 0) (.const 0))) (e2 := .const 0)
      fun _ => show Q.Eqv (0 + (0 + 0)) 0 by decide)⟩
  have ht1 : R.Le (R.ofQ 1) (R.ofQ 1 + (Da.re + Da.re)) :=
    R.le_trans (R.le_of_eqv (R.eqv_symm (add_zero_r _))) (R.add_le_add (R.le_refl _) (R.add_nonneg2 hDre hDre))
  generalize R.ofQ 1 + (Da.re + Da.re) = t at ht ht1
  have hAt : Eqv (A * ofR t) (ofR t) := eqv_trans (mul_respects (eqv_refl _) (eqv_symm ht)) (eqv_trans (eqv_symm hθA) ht)
  have h0 : Eqv (ofR t * (A + -ofR (R.ofQ 1))) (ofR (R.ofQ 0)) := eqv_trans (th2_alg _ _) (eqv_trans (add_respects hAt (eqv_refl _)) (sub_self_zero _))
  have t0 : R.Le (R.ofQ 0) t := R.le_trans (R.ofQ_le (by decide)) ht1
  generalize hE : A + -ofR (R.ofQ 1) = E at h0
  have n0 : R.Le (R.abs t * n1 E) (R.ofQ 0) := R.le_of_eqv (R.eqv_trans (R.eqv_symm (n1_ofR_mul_eqv t E)) (n1_zero_eqv h0))
  have n1' : R.Le (t * n1 E) (R.abs t * n1 E) := R.le_of_eqv (R.mul_respects (R.eqv_symm (R.abs_of_nonneg' t0)) (R.eqv_refl _))
  have n2 : R.Le (R.ofQ 1 * n1 E) (t * n1 E) := R.mul_le_mul_right_r ht1 (n1_nonneg _)
  have n3 : R.Le (n1 E) (R.ofQ 1 * n1 E) := R.le_of_eqv (R.eqv_symm (R.one_mulR _))
  have n4 : R.Le (n1 E) (R.ofQ 0) := R.le_trans n3 (R.le_trans n2 (R.le_trans n1' n0))
  rw [← hE] at n4
  exact eqv_of_n1_sub n4

/-- **The `θ` transformation at rational squares**: for `r = (P+1)/(Qn+1)`, `r Σ_{n∈ℤ} e^{−πr²n²} = Σ_{m∈ℤ} e^{−πm²/r²}`. -/
theorem theta_sq (P Qn : Nat) :
    Eqv (ofR (R.ofQ (qr (P + 1) Qn)) * gPer (P * P + 2 * P) (Qn * Qn + 2 * Qn) (R.ofQ 0)) (gWW (P * P + 2 * P) (Qn * Qn + 2 * Qn)) :=
  eqv_trans (mul_respects (eqv_refl _) (poisson _ _)) (eqv_trans (eqv_symm (mul_assoc _ _ _))
    (eqv_trans (mul_respects (eqv_trans (gA_scale P Qn) gA_one) (eqv_refl _)) (onemul_alg _)))

end C

end TDLean.PureReal
