/-
  TDLean.PureReal.CPoisson2 -- **H68: Poisson summation for the Gaussian, part 2, with no axioms at all** (the parts of
  `TDLean.Constructive.CxPoisson2` the RH chain uses): the line integrals `∫_ℝ g(u) e(ju) e(−lu) du = c_{|j−l|} ∫_ℝ g`, with
  `c_0 = 1`, `c_m = e^{−πm²/x}` (`C.coef_LInt`); the Fourier coefficients of the periodized Gaussian (`C.coefG`) and
  **`C.int_FKF`**: `∫₀¹ F K_M = S_M A`.

  Guards: `TDLean/Audit/PureRealWave108.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CPoisson

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

section
variable (p' q : Nat)

/-- The Gaussian `g(u) = e^{−πxu²}`. -/
abbrev gG (u : R) : C := gHl (ga p' q) 0 u

theorem gG_locuc : LocUC (gG p' q) (fun A k => gLip (4 * (p' + 1)) (A + 0) * (k + 1)) := gHl_locuc (ga_norm p' q) (zero_abs_le 0)
theorem gG_tdecay : TDecay (gG p' q) (gHK (4 * (p' + 1)) 0 q) := gHl_tdecay (ga_ge p' q) (ga_norm p' q) (zero_abs_le 0)

/-- `A = ∫_ℝ g`. -/
def gA : C := LInt (gG p' q) (gG_locuc p' q) (gG_tdecay p' q)

/-- The coefficients `c_{|j−l|}`. -/
def gw (j l : Nat) : C := if j = l then ofR (R.ofQ 1) else if j < l then gC p' q (l - j) else gC p' q (j - l)

theorem gG_even (u : R) : Eqv (gG p' q (-u)) (gG p' q u) :=
  cexp_respects (neg_respects (mul_respects (eqv_refl _)
    ⟨RE.eqv [u] (e1 := .add (.mul (.neg (.var 0)) (.neg (.var 0))) (.neg (.mul (.const 0) (.const 0))))
        (e2 := .add (.mul (.var 0) (.var 0)) (.neg (.mul (.const 0) (.const 0)))) fun v => by
          show Q.Eqv (-v 0 * -v 0 + -(0 * 0)) (v 0 * v 0 + -(0 * 0))
          generalize v 0 = a; pring,
     RE.eqv [u] (e1 := .add (.mul (.neg (.var 0)) (.const 0)) (.mul (.const 0) (.neg (.var 0))))
        (e2 := .add (.mul (.var 0) (.const 0)) (.mul (.const 0) (.var 0))) fun v => by
          show Q.Eqv (-v 0 * 0 + 0 * -v 0) (v 0 * 0 + 0 * v 0)
          generalize v 0 = a; pring⟩))

end

theorem mul_one_eqv' (X : C) : Eqv (X * ofR (R.ofQ 1)) X := eqv_trans (mul_comm _ _) (onemul_alg X)

theorem phi_diag (j : Nat) (u : R) : Eqv (phiJL j j u) (ofR (R.ofQ 1)) :=
  eqv_trans (fefc j j u) (eqv_trans (ee_respects (RE.eqv [R.ofQ (qn j), u] (e1 := .mul (.add (.var 0) (.neg (.var 0))) (.var 1)) (e2 := .const 0) fun v => by
    show Q.Eqv ((v 0 + -v 0) * v 1) 0
    generalize v 0 = a; generalize v 1 = b; pring)) ee_zero)

theorem phi_lt (j m : Nat) (u : R) : Eqv (phiJL j (j + (m + 1)) u) (ee (-(R.ofQ (qn (m + 1)) * u))) :=
  eqv_trans (fefc _ _ u) (ee_respects (RE.eqv [u]
    (e1 := .mul (.add (.const (qn j)) (.neg (.const (qn (j + (m + 1)))))) (.var 0)) (e2 := .neg (.mul (.const (qn (m + 1))) (.var 0))) fun v => by
      show Q.Eqv ((qn j + -qn (j + (m + 1))) * v 0) (-(qn (m + 1) * v 0))
      generalize v 0 = x; pring))

theorem phi_gt (l m : Nat) (u : R) : Eqv (phiJL (l + (m + 1)) l u) (ee (-(R.ofQ (qn (m + 1)) * -u))) :=
  eqv_trans (fefc _ _ u) (ee_respects (RE.eqv [u]
    (e1 := .mul (.add (.const (qn (l + (m + 1)))) (.neg (.const (qn l)))) (.var 0)) (e2 := .neg (.mul (.const (qn (m + 1))) (.neg (.var 0)))) fun v => by
      show Q.Eqv ((qn (l + (m + 1)) + -qn l) * v 0) (-(qn (m + 1) * -v 0))
      generalize v 0 = x; pring))

section
variable (p' q : Nat)

/-- **The line integrals of `g φ`**: `∫_ℝ g(u) e(ju) e(−lu) du = c_{|j−l|} ∫_ℝ g`. -/
theorem coef_LInt (j l : Nat) {ω : Nat → Nat → Nat} {K : Nat} (hU : LocUC (fun u => gG p' q u * phiJL j l u) ω)
    (hD : TDecay (fun u => gG p' q u * phiJL j l u) K) : Eqv (LInt _ hU hD) (gw p' q j l * gA p' q) := by
  unfold gw
  cases Nat.decEq j l with
  | isTrue hjl =>
    subst hjl
    rw [if_pos rfl]
    have pt : ∀ u, Eqv (gG p' q u * phiJL j j u) (gG p' q u) := fun u => eqv_trans (mul_respects (eqv_refl _) (phi_diag j u)) (mul_one_eqv' _)
    exact eqv_trans (LInt_congr hU hD (gG_locuc p' q) (gG_tdecay p' q) pt) (eqv_symm (onemul_alg _))
  | isFalse hjl =>
    rw [if_neg hjl]
    cases Nat.decLt j l with
    | isTrue hlt =>
      rw [if_pos hlt]
      have hl := split_gap hlt
      generalize l - (j + 1) = m at hl
      subst hl
      rw [add_sub_cancel_left' j (m + 1)]
      have pt : ∀ u, Eqv (gG p' q u * phiJL j (j + (m + 1)) u) (gHl (ga p' q) 0 u * ee (-(R.ofQ (qn (m + 1)) * u))) := fun u =>
        mul_respects (eqv_refl _) (phi_lt j m u)
      have hU' := gft_locuc p' q (m + 1) (hm := Nat.succ_le_succ (Nat.zero_le m))
      have hD' := gft_tdecay p' q (m + 1) (hm := Nat.succ_le_succ (Nat.zero_le m))
      exact eqv_trans (LInt_congr hU hD hU' hD' pt) (gauss_ft p' q (m + 1) (Nat.succ_le_succ (Nat.zero_le m)) hU' hD')
    | isFalse hlt =>
      rw [if_neg hlt]
      have h' : l < j := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (fun e => hjl e.symm)
      have hl := split_gap h'
      generalize j - (l + 1) = m at hl
      subst hl
      rw [add_sub_cancel_left' l (m + 1)]
      have hU' := gft_locuc p' q (m + 1) (hm := Nat.succ_le_succ (Nat.zero_le m))
      have hD' := gft_tdecay p' q (m + 1) (hm := Nat.succ_le_succ (Nat.zero_le m))
      have hUn : LocUC (fun u => gHl (ga p' q) 0 (-u) * ee (-(R.ofQ (qn (m + 1)) * -u))) _ := fun A k x y hx hy hxy => locuc_neg hU' A k x y hx hy hxy
      have hDn : TDecay (fun u => gHl (ga p' q) 0 (-u) * ee (-(R.ofQ (qn (m + 1)) * -u))) _ := fun n u hu => decay_neg hD' n u hu
      have pt : ∀ u, Eqv (gG p' q u * phiJL (l + (m + 1)) l u) (gHl (ga p' q) 0 (-u) * ee (-(R.ofQ (qn (m + 1)) * -u))) := fun u =>
        mul_respects (eqv_symm (gG_even p' q u)) (phi_gt l m u)
      have e1 := LInt_congr hU hD hUn hDn pt
      have e2 := LInt_neg hU' hD' hUn hDn
      exact eqv_trans e1 (eqv_trans e2 (gauss_ft p' q (m + 1) (Nat.succ_le_succ (Nat.zero_le m)) hU' hD'))

theorem ga_nonneg : R.Le (R.ofQ 0) (ga p' q) := R.le_trans (R.ofQ_le (Q.invSucc_nonneg q)) (ga_ge p' q)

/-- The periodization `F(t) = Σₙ g(t + n)` of the Gaussian, on `[0, 1]`. -/
abbrev gPer (t : R) : C := sum01 (pterm_dbound (gG_tdecay p' q)) t

/-- **The Fourier coefficients of the periodized Gaussian**: `∫₀¹ F φ_{jl} = c_{|j−l|} A`. -/
theorem coefG (j l : Nat) {ωF : Nat → Nat} (hFφ : UC01 (fun t => gPer p' q t * phiJL j l t) ωF) : Eqv (int01 _ hFφ) (gw p' q j l * gA p' q) := by
  have hUg := gG_locuc p' q
  have hDg := gG_tdecay p' q
  have hg2 : ∀ u, R.Le (n1 (gG p' q u)) (R.ofQ (qn 2)) := gHl0_bd (ga_nonneg p' q)
  cases Nat.decEq j l with
  | isTrue hjl =>
    subst hjl
    have pt : ∀ u, Eqv (gG p' q u) (gG p' q u * phiJL j j u) := fun u => eqv_symm (eqv_trans (mul_respects (eqv_refl _) (phi_diag j u)) (mul_one_eqv' _))
    have hUh := locuc_congr pt hUg
    have hDh := decay_congr pt hDg
    exact eqv_trans (coefF hUg hDg hg2 j j hFφ hUh hDh) (coef_LInt p' q j j hUh hDh)
  | isFalse hjl =>
    cases Nat.decLt j l with
    | isTrue hlt =>
      have hl := split_gap hlt
      generalize l - (j + 1) = m at hl
      subst hl
      have hU' := gft_locuc p' q (m + 1) (hm := Nat.succ_le_succ (Nat.zero_le m))
      have hD' := gft_tdecay p' q (m + 1) (hm := Nat.succ_le_succ (Nat.zero_le m))
      have pt : ∀ u, Eqv (gHl (ga p' q) 0 u * ee (-(R.ofQ (qn (m + 1)) * u))) (gG p' q u * phiJL j (j + (m + 1)) u) := fun u =>
        eqv_symm (mul_respects (eqv_refl _) (phi_lt j m u))
      have hUh := locuc_congr pt hU'
      have hDh := decay_congr pt hD'
      exact eqv_trans (coefF hUg hDg hg2 _ _ hFφ hUh hDh) (coef_LInt p' q _ _ hUh hDh)
    | isFalse hlt =>
      have h' : l < j := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (fun e => hjl e.symm)
      have hl := split_gap h'
      generalize j - (l + 1) = m at hl
      subst hl
      have hU' := gft_locuc p' q (m + 1) (hm := Nat.succ_le_succ (Nat.zero_le m))
      have hD' := gft_tdecay p' q (m + 1) (hm := Nat.succ_le_succ (Nat.zero_le m))
      have hUn : LocUC (fun u => gHl (ga p' q) 0 (-u) * ee (-(R.ofQ (qn (m + 1)) * -u))) _ := fun A k x y hx hy hxy => locuc_neg hU' A k x y hx hy hxy
      have hDn : TDecay (fun u => gHl (ga p' q) 0 (-u) * ee (-(R.ofQ (qn (m + 1)) * -u))) _ := fun n u hu => decay_neg hD' n u hu
      have pt : ∀ u, Eqv (gHl (ga p' q) 0 (-u) * ee (-(R.ofQ (qn (m + 1)) * -u))) (gG p' q u * phiJL (l + (m + 1)) l u) := fun u =>
        eqv_symm (mul_respects (eqv_symm (gG_even p' q u)) (phi_gt l m u))
      have hUh := locuc_congr pt hUn
      have hDh := decay_congr pt hDn
      exact eqv_trans (coefF hUg hDg hg2 _ _ hFφ hUh hDh) (coef_LInt p' q _ _ hUh hDh)

end

theorem esum_mul_right (f : Nat → C) (c : C) : ∀ M, Eqv (esum (fun j => f j * c) M) (esum f M * c)
  | 0 => eqv_symm (zero_mul_eqv _)
  | M + 1 => eqv_trans (add_respects (esum_mul_right f c M) (eqv_refl _)) (eqv_symm (rdist_alg _ _ _))

section
variable (p' q : Nat)

/-- `S_M = Σ_{j,l<M} c_{|j−l|}`. -/
def gS (M : Nat) : C := esum (fun j => esum (fun l => gw p' q j l) M) M

/-- The decay constant of the periodization terms. -/
abbrev gKK : Nat := gHK (4 * (p' + 1)) 0 q + gHK (4 * (p' + 1)) 0 q

/-- The moduli of the periodization terms. -/
abbrev gω' : Nat → Nat → Nat := fun n k => gLip (4 * (p' + 1)) (n + 1 + 0) * (2 * k + 1 + 1) + gLip (4 * (p' + 1)) (n + 1 + 0) * (2 * k + 1 + 1)

/-- The modulus of the periodization. -/
abbrev gPerω : Nat → Nat := fun k => ωD (gω' p') (dμ (gKK p' q) 0 (5 * k + 4)) (5 * k + 4)

theorem gPer_uc : UC01 (gPer p' q) (gPerω p' q) := uc_sum01 (fun n => pterm_uc (gG_locuc p' q) n) (pterm_dbound (gG_tdecay p' q))

theorem gPer_bd (t : R) : R.Le (n1 (gPer p' q t)) (R.ofQ (qn ((gHK (4 * (p' + 1)) 0 q + gHK (4 * (p' + 1)) 0 q) * (0 + 2) + 2))) := dLim_bd _

theorem gPhi_uc (j l : Nat) : UC01 (fun t => gPer p' q t * phiJL j l t) (fun k =>
    gPerω p' q ((2 * 2) * (2 * k + 1 + 1)) + (eeSω (j + l) 0 + (16 * (j + l) + 1) * (((gKK p' q) * (0 + 2) + 2) * (2 * k + 1 + 1) + 1))) := by
  have b1 : ∀ t, R.Le (R.abs t) (R.ofQ (qn 1)) → R.Le (n1 (gPer p' q t)) (R.ofQ (qn ((gKK p' q) * (0 + 2) + 2))) := fun t _ => gPer_bd p' q t
  have b2 : ∀ t, R.Le (R.abs t) (R.ofQ (qn 1)) → R.Le (n1 (phiJL j l t)) (R.ofQ (qn (2 * 2))) := fun t _ => phiJL_bd j l t
  have h := uc_mul (B1 := (gKK p' q) * (0 + 2) + 2) (B2 := 2 * 2) (gPer_uc p' q) (fefc_uc j l) b1 b2
  exact h

/-- **`∫₀¹ F K_M = S_M A`.** -/
theorem int_FKF (M : Nat) {ω : Nat → Nat} (hG : UC01 (fun u => gPer p' q u * (FS M u * FSc M u)) ω) : Eqv (int01 _ hG) (gS p' q M * gA p' q) := by
  have hin : ∀ j, UC01 (fun u => esum (fun l => gPer p' q u * phiJL j l u) M) _ := fun j =>
    uc_esum (f := fun l u => gPer p' q u * phiJL j l u) (fun l => gPhi_uc p' q j l) M
  have hout := uc_esum (f := fun j u => esum (fun l => gPer p' q u * phiJL j l u) M) hin M
  have e1 := int01_congr hG hout fun u => eqv_trans (mul_respects (eqv_refl _) (esum_mul_esum (fun j => fe j u) (fun l => fc l u) M M))
    (eqv_trans (mul_esum' _ _ M) (esum_respects' fun j _ => mul_esum' _ _ M))
  have e2 := int01_esum (f := fun j u => esum (fun l => gPer p' q u * phiJL j l u) M) hin M
  refine eqv_trans e1 (eqv_trans e2 (eqv_trans (esum_respects' fun j _ => ?_) (esum_mul_right _ _ M)))
  exact eqv_trans (int01_esum (f := fun l u => gPer p' q u * phiJL j l u) (fun l => gPhi_uc p' q j l) M)
    (eqv_trans (esum_respects' fun l _ => coefG p' q j l _) (esum_mul_right _ _ M))

end

end C

end TDLean.PureReal
