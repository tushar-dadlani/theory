/-
  TDLean.PureReal.CGaussFT -- **H65: the Fourier transform of the Gaussian at integers, with no axioms at all** (the parts of
  `TDLean.Constructive.CxGaussFT` the RH chain uses):
  `∫_ℝ e^{−πxu²} e^{−2πimu} du = e^{−πm²/x} ∫_ℝ e^{−πxu²} du` for rational `x > 0`, `m ≥ 1` (**`C.gauss_ft`**).

  With `a = πx`, `b = m/x`: `e^{−a(u+ib)²} = e^{−au²} e^{−2πimu} e^{ab²}` (`C.gft_pt`) and `ab² = πm²/x`; the imaginary shift
  (`C.gauss_shift`) does the rest.

  Guards: `TDLean/Audit/PureRealWave105.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CFejerPrep

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

theorem decay_cmul (c : C) {f : R → C} {K : Nat} (hD : TDecay f K) : TDecay (fun u => c * f u) (cxM c * K) := fun n u hu =>
  R.le_trans (n1_mul_le_ofQ (n1_le_cxM c)) (R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) (hD n u hu)) (R.le_of_eqv (qmul_c _ _ _)))

section
variable (p' q : Nat)

/-- `x = (p'+1)/(q+1)`. -/
abbrev gx : Q := qr (p' + 1) q
/-- `a = πx`. -/
abbrev ga : R := R.pi * R.ofQ (gx p' q)
/-- `b = m/x = m(q+1)/(p'+1)`. -/
abbrev gb (m : Nat) : Q := qn m * qr (q + 1) p'

theorem gx_gb (m : Nat) : Q.Eqv (gx p' q * gb p' q m) (qn m) := by
  show Q.Eqv (qn (p' + 1) * invSucc q * (qn m * (qn (q + 1) * invSucc p'))) (qn m)
  pring

theorem ga_ge : R.Le (R.ofQ (invSucc q)) (ga p' q) := by
  have h1 : Q.Le 1 (qn (p' + 1)) := one_le_mq_succ' p'
  have hx : Q.Le (invSucc q) (gx p' q) :=
    Q.le_trans (Q.le_of_eqv' (show Q.Eqv (invSucc q) (1 * invSucc q) by generalize invSucc q = i; pring))
      (Q.mul_le_mul (by decide) h1 (Q.invSucc_nonneg _) (Q.le_refl _))
  exact R.le_trans (R.le_of_eqv (R.eqv_symm (R.one_mulR _))) (rmul_le2 (R.le_trans (R.ofQ_le (by decide)) R.one_le_pi) (R.ofQ_le hx)
    (R.le_trans (R.ofQ_le (by decide)) R.two_le_piM) (R.ofQ_le (Q.invSucc_nonneg _)))

theorem ga_norm : R.Le (n1 (ofR (ga p' q))) (R.ofQ (qn (4 * (p' + 1)))) := by
  have hx0 : Q.Le 0 (gx p' q) := qr_nonneg _ _
  have hx : Q.Le (gx p' q) (qn (p' + 1)) :=
    Q.le_trans (Q.mul_le_mul_left' (Q.ofNat_nonneg _) (Q.invSucc_le_one q)) (Q.le_of_eqv' (by generalize qn (p' + 1) = a; pring))
  have hpi0 : R.Le (R.ofQ 0) R.pi := R.le_trans (R.ofQ_le (by decide)) R.two_le_piM
  exact R.le_of_eqv_of_le (R.eqv_trans (n1_ofR _) (R.abs_of_nonneg' (R.mul_nonneg hpi0 (R.ofQ_le hx0))))
    (R.le_trans (rmul_le2 R.pi_le_fourM (R.ofQ_le hx) (R.ofQ_le (by decide)) (R.ofQ_le hx0))
      (R.le_of_eqv (R.eqv_trans (R.ofQ_mulE _ _) (R.ofQ_eqv (show Q.Eqv (4 * qn (p' + 1)) (qn (4 * (p' + 1))) by pring)))))

theorem gb_pos {m : Nat} (hm : 1 ≤ m) : Q.Lt 0 (gb p' q m) :=
  Q.mul_pos (Q.lt_of_lt_of_le q01_lt (Q.le_trans (by decide : Q.Le 1 (qn 1)) (Q.ofZ_le (Z.ofNat_le hm))))
    (Q.mul_pos (qn_pos_succ q) (Q.invSucc_pos p'))

end

theorem gft_core (P G B u : R) :
    Eqv (-(ofR (P * G) * ((⟨u, R.ofQ 0⟩ : C) * ⟨u, R.ofQ 0⟩)) + (⟨R.ofQ 0, P + P⟩ : C) * ofR (-((G * B) * u)))
      (-ofR (P * G * (B * B)) + -(ofR (P * G) * ((⟨u, B⟩ : C) * ⟨u, B⟩))) := by
  refine ⟨?_, ?_⟩
  · show R.Eqv (-(P * G * (u * u + -(R.ofQ 0 * R.ofQ 0)) + -(R.ofQ 0 * (u * R.ofQ 0 + R.ofQ 0 * u))) +
        (R.ofQ 0 * -(G * B * u) + -((P + P) * R.ofQ 0)))
      (-(P * G * (B * B)) + -(P * G * (u * u + -(B * B)) + -(R.ofQ 0 * (u * B + B * u))))
    exact RE.eqv [P, G, B, u]
      (e1 := .add (.neg (.add (.mul (.mul (.var 0) (.var 1)) (.add (.mul (.var 3) (.var 3)) (.neg (.mul (.const 0) (.const 0)))))
          (.neg (.mul (.const 0) (.add (.mul (.var 3) (.const 0)) (.mul (.const 0) (.var 3)))))))
        (.add (.mul (.const 0) (.neg (.mul (.mul (.var 1) (.var 2)) (.var 3)))) (.neg (.mul (.add (.var 0) (.var 0)) (.const 0)))))
      (e2 := .add (.neg (.mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 2))))
        (.neg (.add (.mul (.mul (.var 0) (.var 1)) (.add (.mul (.var 3) (.var 3)) (.neg (.mul (.var 2) (.var 2)))))
          (.neg (.mul (.const 0) (.add (.mul (.var 3) (.var 2)) (.mul (.var 2) (.var 3))))))))
      fun v => by
        show Q.Eqv (-(v 0 * v 1 * (v 3 * v 3 + -(0 * 0)) + -(0 * (v 3 * 0 + 0 * v 3))) + (0 * -(v 1 * v 2 * v 3) + -((v 0 + v 0) * 0)))
          (-(v 0 * v 1 * (v 2 * v 2)) + -(v 0 * v 1 * (v 3 * v 3 + -(v 2 * v 2)) + -(0 * (v 3 * v 2 + v 2 * v 3))))
        generalize v 0 = a; generalize v 1 = b; generalize v 2 = c; generalize v 3 = d; pring
  · show R.Eqv (-(P * G * (u * R.ofQ 0 + R.ofQ 0 * u) + R.ofQ 0 * (u * u + -(R.ofQ 0 * R.ofQ 0))) +
        (R.ofQ 0 * R.ofQ 0 + (P + P) * -(G * B * u)))
      (-(R.ofQ 0) + -(P * G * (u * B + B * u) + R.ofQ 0 * (u * u + -(B * B))))
    exact RE.eqv [P, G, B, u]
      (e1 := .add (.neg (.add (.mul (.mul (.var 0) (.var 1)) (.add (.mul (.var 3) (.const 0)) (.mul (.const 0) (.var 3))))
          (.mul (.const 0) (.add (.mul (.var 3) (.var 3)) (.neg (.mul (.const 0) (.const 0)))))))
        (.add (.mul (.const 0) (.const 0)) (.mul (.add (.var 0) (.var 0)) (.neg (.mul (.mul (.var 1) (.var 2)) (.var 3))))))
      (e2 := .add (.neg (.const 0)) (.neg (.add (.mul (.mul (.var 0) (.var 1)) (.add (.mul (.var 3) (.var 2)) (.mul (.var 2) (.var 3))))
          (.mul (.const 0) (.add (.mul (.var 3) (.var 3)) (.neg (.mul (.var 2) (.var 2))))))))
      fun v => by
        show Q.Eqv (-(v 0 * v 1 * (v 3 * 0 + 0 * v 3) + 0 * (v 3 * v 3 + -(0 * 0))) + (0 * 0 + (v 0 + v 0) * -(v 1 * v 2 * v 3)))
          (-0 + -(v 0 * v 1 * (v 3 * v 2 + v 2 * v 3) + 0 * (v 3 * v 3 + -(v 2 * v 2))))
        generalize v 0 = a; generalize v 1 = b; generalize v 2 = c; generalize v 3 = d; pring

section
variable (p' q : Nat)

theorem gft_exp (m : Nat) (u : R) :
    Eqv (-(ofR (ga p' q) * ((⟨u, R.ofQ 0⟩ : C) * ⟨u, R.ofQ 0⟩)) + c2pi * ofR (-(R.ofQ (qn m) * u)))
      (-ofR (ga p' q * (R.ofQ (gb p' q m) * R.ofQ (gb p' q m))) + -(ofR (ga p' q) * ((⟨u, R.ofQ (gb p' q m)⟩ : C) * ⟨u, R.ofQ (gb p' q m)⟩))) := by
  have hab : R.Eqv (R.ofQ (gx p' q) * R.ofQ (gb p' q m)) (R.ofQ (qn m)) := R.eqv_trans (R.ofQ_mulE _ _) (R.ofQ_eqv (gx_gb p' q m))
  exact eqv_trans (add_respects (eqv_refl _) (mul_respects (eqv_refl _) (ofR_respects' (R.neg_respects (R.mul_respects (R.eqv_symm hab) (R.eqv_refl u))))))
    (gft_core R.pi (R.ofQ (gx p' q)) (R.ofQ (gb p' q m)) u)

/-- **The pointwise identity**: `e^{−au²} e(−mu) = e^{−ab²} e^{−a(u+ib)²}`. -/
theorem gft_pt (m : Nat) (u : R) :
    Eqv (gHl (ga p' q) 0 u * ee (-(R.ofQ (qn m) * u))) (cexp (-ofR (ga p' q * (R.ofQ (gb p' q m) * R.ofQ (gb p' q m)))) * gHl (ga p' q) (gb p' q m) u) :=
  eqv_trans (eqv_symm (cexp_add _ _)) (eqv_trans (cexp_respects (gft_exp p' q m u)) (cexp_add _ _))

theorem gb_le (m : Nat) : Q.Le (gb p' q m) (qn (m * (q + 1))) :=
  Q.le_trans (Q.mul_le_mul_left' (Q.ofNat_nonneg _) (Q.mul_le_mul_left' (Q.ofNat_nonneg _) (Q.invSucc_le_one p')))
    (Q.le_of_eqv' (show Q.Eqv (qn m * (qn (q + 1) * 1)) (qn (m * (q + 1))) by pring))

/-- The constant `e^{−ab²} = e^{−πm²/x}`. -/
abbrev gC (m : Nat) : C := cexp (-ofR (ga p' q * (R.ofQ (gb p' q m) * R.ofQ (gb p' q m))))

theorem gft_locuc (m : Nat) {hm : 1 ≤ m} :
    LocUC (fun u => gHl (ga p' q) 0 u * ee (-(R.ofQ (qn m) * u)))
      (fun A k => gLip (4 * (p' + 1)) (A + m * (q + 1)) * (cxM (gC p' q m) * (k + 1) + 1)) := by
  have h := locuc_congr (fun u => eqv_symm (gft_pt p' q m u)) (locuc_cmul (gC p' q m) (gHl_locuc (ga_norm p' q) (b_abs (gb_pos p' q hm) (gb_le p' q m))))
  exact fun A k x y hx hy hxy => h A k x y hx hy hxy

theorem gft_tdecay (m : Nat) {hm : 1 ≤ m} :
    TDecay (fun u => gHl (ga p' q) 0 u * ee (-(R.ofQ (qn m) * u))) (cxM (gC p' q m) * gHK (4 * (p' + 1)) (m * (q + 1)) q) :=
  decay_congr (fun u => eqv_symm (gft_pt p' q m u)) (decay_cmul (gC p' q m) (gHl_tdecay (ga_ge p' q) (ga_norm p' q) (b_abs (gb_pos p' q hm) (gb_le p' q m))))

/-- **The Fourier transform of the Gaussian at an integer**: `∫_ℝ e^{−πxu²} e^{−2πimu} du = e^{−πm²/x} ∫_ℝ e^{−πxu²} du`. -/
theorem gauss_ft (m : Nat) (hm : 1 ≤ m) {ω : Nat → Nat → Nat} {K : Nat} (hU : LocUC (fun u => gHl (ga p' q) 0 u * ee (-(R.ofQ (qn m) * u))) ω)
    (hD : TDecay (fun u => gHl (ga p' q) 0 u * ee (-(R.ofQ (qn m) * u))) K) :
    Eqv (LInt _ hU hD) (gC p' q m * LInt (gHl (ga p' q) 0) (gHl_locuc (ga_norm p' q) (zero_abs_le 0)) (gHl_tdecay (ga_ge p' q) (ga_norm p' q) (zero_abs_le 0))) := by
  have hbB := gb_le p' q m
  have hb := gb_pos p' q hm
  have hUb := gHl_locuc (ga_norm p' q) (b_abs hb hbB)
  have hDb := gHl_tdecay (ga_ge p' q) (ga_norm p' q) (b_abs hb hbB)
  have hUc := locuc_cmul (gC p' q m) hUb
  have hDc := decay_cmul (gC p' q m) hDb
  have e1 := LInt_congr hU hD hUc hDc (gft_pt p' q m)
  have e2 := LInt_cmul (gC p' q m) hUb hDb hUc hDc
  have sh := gauss_shift (ga_ge p' q) (ga_norm p' q) hb hbB
  exact eqv_trans e1 (eqv_trans e2 (mul_respects (eqv_refl _) sh))

end

end C

end TDLean.PureReal
