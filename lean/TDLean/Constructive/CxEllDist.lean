/-
  TDLean.Constructive.CxEllDist -- **the `(1+i)`-multiplication law at `τ = i`** (`Cx.EllDist`), proved,
  hence **ID3 unconditionally** (route C, C3-5), choice-free.

  Put `s = 1 + i`, `u = s⁻¹ = (1 − i)/2`. In the variable `w` with `sx = πw` (so `x = πuw`, `Cx.dX`),
  `θ₂(x)θ₄(x)` is a weight-one theta function of `w`:
  * **`Cx.dH w = e^{−π(1+i)w²/2}·θ₂(πuw)θ₄(πuw)`** (entire, `Cx.dHE`) has exactly the multipliers of
    `θ₃(πw)`: `dH(w + 1) = dH(w)` (`Cx.dH_1`) and `dH(w + i) = e^{π}e^{−2πiw}dH(w)` (`Cx.dH_i`), from the half
    shifts `θ₃(x + πτ/2) = E(x)θ₂(x)`, `θ₁(x + πτ/2) = iE(x)θ₄(x)`, `θ₁(x + π/2) = θ₂(x)`, ….
  * Theta uniqueness (`Cx.eu_zero`, with `∫₀¹ θ₃(πu) du = 1`) gives **`dH(w) = C·θ₃(πw)`** (`Cx.dH_eq`),
    `C = ∫₀¹ dH`.
  * At `w = 0`: `Cθ₃(0) = θ₂(0)θ₄(0)`, and `θ₃(0)⁴ = 2θ₂(0)²θ₄(0)²` (`Cx.elx_c34`), so `C² = θ₃(0)²/2`; with
    `θ₃(0) ≥ 1` (`Cx.dth3_re`, an explicit inverse `Cx.dT'`) this gives **an inverse of `C`** (`Cx.dC_inv`).
  * **Lattice forms**: `θ₃(πw) = C⁻¹ e^{−π(1+i)w²/2}·θ₂θ₄(πuw)` (`Cx.dL3`), and, at `w + (1+i)/2` with the
    mixed half shift, `θ₁(πw) = s·g(w)·θ₁θ₃(πuw)` (`Cx.dL1`) and `θ₃(πw)² = 2g(w)²θ₂²θ₄²(πuw)` (`Cx.dL3sq`).
  * **`Cx.ellDist : EllDist`**, and the unconditional ID3: `Cx.ellX_ID3_uncond`, `Cx.ellX_ID3m_uncond`,
    `Cx.ellX_ID3v_uncond`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxEllCM
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

/-- `cering` with Mathlib's `ring` as the closer (the `iring` version exhausts memory here). -/
macro "ceringE" : tactic =>
  `(tactic| (simp only [CE.ri, RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
    mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
    show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl,
    show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl]; push_cast; ring))

/-- `cering`, also when the goal closes before `ring`. -/
macro "cering0" : tactic =>
  `(tactic| first | ceringE | (simp only [CE.ri, RE.ev] <;> unfold Q.Eqv <;> simp only [add_num, add_den, neg_num, neg_den,
    mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
    show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl,
    show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl] <;> push_cast <;> ring))

namespace Cx

/-! ## `θ₂`, `θ₄` are entire -/

def th2Ent : Ent ellTh2 ellTh2d where
  ω S := ellDω 0 S
  B S := ellDB 0 S
  B' S := ellDB 1 S
  der S := hd_mono (fun _ h => lnk_ball_imB h) (ellTh2_hasDeriv S)
  bF _ _ hw := R.le_of_eqv_of_le (norm_respects (eqv_symm (ellD2_eq _))) (ellD_bd ellF2 0 (lnk_ball_imB hw))
  bF' _ _ hw := ellD_bd ellF2 1 (lnk_ball_imB hw)
  eF e := ellTh2_congr e
  eF' e := ellD_congr ellF2 1 e

def th4Ent : Ent ellTh4 ellTh4d where
  ω S := ellDω 0 S
  B S := ellDB 0 S
  B' S := ellDB 1 S
  der S := hd_mono (fun _ h => lnk_ball_imB h) (ellTh4_hasDeriv S)
  bF _ _ hw := R.le_of_eqv_of_le (norm_respects (eqv_symm (ellD4_eq _))) (ellD_bd ellF4 0 (lnk_ball_imB hw))
  bF' _ _ hw := ellD_bd ellF4 1 (lnk_ball_imB hw)
  eF e := ellTh4_congr e
  eF' e := ellD_congr ellF4 1 e

/-! ## The function `dH` -/

/-- `u = (1 − i)/2 = (1 + i)⁻¹`. -/
abbrev dU : Cx := ofR (R.ofQ (invSucc 1)) * (ofR (R.ofQ 1) + -cI)
/-- `x = πuw`. -/
abbrev dX (w : Cx) : Cx := ofR R.pi * (dU * w)
/-- `−π(1+i)/2`. -/
abbrev dA : Cx := -(ofR R.pi * (ofR (R.ofQ (invSucc 1)) * (ofR (R.ofQ 1) + cI)))
/-- `e^{−π(1+i)w²/2}`. -/
abbrev dGau (w : Cx) : Cx := exp (dA * (w * w))
/-- **`dH(w) = e^{−π(1+i)w²/2} θ₂(πuw) θ₄(πuw)`.** -/
abbrev dH (w : Cx) : Cx := dGau w * (ellTh2 (dX w) * ellTh4 (dX w))

def dGauE := (Ent.compU (elExpEnt (ofR (R.ofQ 1)) eu_norm_one)
    ((linU dA (ofR (R.ofQ 0)) (norm_le_cxM _) zero_le_mq0).mul
      (linU (ofR (R.ofQ 1)) (ofR (R.ofQ 0)) eu_norm_one zero_le_mq0))).congrEl (G := dGau) fun w =>
    exp_respects (CE.eqv [dA, w]
      (e1 := .mul (.const 1) (.mul (.add (.mul (.var 0) (.var 1)) (.const 0)) (.add (.mul (.const 1) (.var 1)) (.const 0))))
      (e2 := .mul (.var 0) (.mul (.var 1) (.var 1))) (fun v => by cering0) (fun v => by cering0))

theorem dX_aff (w : Cx) : Eqv ((ofR R.pi * dU) * w + ofR (R.ofQ 0)) (dX w) :=
  CE.eqv [ofR R.pi, w]
    (e1 := .add (.mul (.mul (.var 0) (.mul (.const (invSucc 1)) (.add (.const 1) (.neg .ci)))) (.var 1)) (.const 0))
    (e2 := .mul (.var 0) (.mul (.mul (.const (invSucc 1)) (.add (.const 1) (.neg .ci))) (.var 1)))
    (fun v => by cering0) (fun v => by cering0)

def dT2E := (th2Ent.affine (ofR R.pi * dU) (ofR (R.ofQ 0)) (norm_le_cxM _) zero_le_mq0).congrEl
  (G := fun w => ellTh2 (dX w)) fun w => ellTh2_congr (dX_aff w)

def dT4E := (th4Ent.affine (ofR R.pi * dU) (ofR (R.ofQ 0)) (norm_le_cxM _) zero_le_mq0).congrEl
  (G := fun w => ellTh4 (dX w)) fun w => ellTh4_congr (dX_aff w)

/-- **`dH` is entire.** -/
def dHE := (dGauE.mul (dT2E.mul dT4E)).congrEl (G := dH) fun _ => eqv_refl _

/-! ## Shifts of `x = πuw` -/

theorem dX_1 (w : Cx) : Eqv (dX (w + ofR (R.ofQ 1)) + ellHI) (dX w + ellHR) := by
  refine eqv_trans (add_respects (eqv_refl _) (mul_respects (eqv_refl _) cm_h)) (eqv_trans ?_ (add_respects (eqv_refl _) (eqv_symm cm_h)))
  exact CE.eqv [ofR R.pi, w]
    (e1 := .add (.mul (.var 0) (.mul (.mul (.const (invSucc 1)) (.add (.const 1) (.neg .ci))) (.add (.var 1) (.const 1))))
      (.mul .ci (.mul (.var 0) (.const (invSucc 1)))))
    (e2 := .add (.mul (.var 0) (.mul (.mul (.const (invSucc 1)) (.add (.const 1) (.neg .ci))) (.var 1)))
      (.mul (.var 0) (.const (invSucc 1)))) (fun v => by cering0) (fun v => by cering0)

theorem dX_i (w : Cx) : Eqv (dX (w + cI)) ((dX w + ellHI) + ellHR) := by
  refine eqv_trans ?_ (eqv_symm (add_respects (add_respects (eqv_refl _) (mul_respects (eqv_refl _) cm_h)) cm_h))
  exact CE.eqv [ofR R.pi, w]
    (e1 := .mul (.var 0) (.mul (.mul (.const (invSucc 1)) (.add (.const 1) (.neg .ci))) (.add (.var 1) .ci)))
    (e2 := .add (.add (.mul (.var 0) (.mul (.mul (.const (invSucc 1)) (.add (.const 1) (.neg .ci))) (.var 1)))
      (.mul .ci (.mul (.var 0) (.const (invSucc 1))))) (.mul (.var 0) (.const (invSucc 1))))
    (fun v => by cering0) (fun v => by cering0)

theorem dX_v (w : Cx) : Eqv (dX (w + cmV)) (dX w + ellHR) := by
  refine eqv_trans ?_ (add_respects (eqv_refl _) (eqv_symm cm_h))
  exact CE.eqv [ofR R.pi, w]
    (e1 := .mul (.var 0) (.mul (.mul (.const (invSucc 1)) (.add (.const 1) (.neg .ci)))
      (.add (.var 1) (.mul (.const (invSucc 1)) (.add (.const 1) .ci)))))
    (e2 := .add (.mul (.var 0) (.mul (.mul (.const (invSucc 1)) (.add (.const 1) (.neg .ci))) (.var 1)))
      (.mul (.var 0) (.const (invSucc 1)))) (fun v => by cering0) (fun v => by cering0)

/-! ## Exponential forms -/

theorem d_ellQ : Eqv ellQ (exp (ofR R.pi * ofR (R.ofQ (invSucc 3)))) :=
  eqv_symm (eqv_trans (exp_respects (eqv_symm (ofR_mul' _ _))) (eqv_trans (exp_ofR _) (ofR_respects
    (R.exp_respects (RE.eqv [R.pi] (e1 := .mul (.var 0) (.const (invSucc 3)))
      (e2 := .neg (.mul (.mul (.var 0) (.const (ofInt (-1)))) (.const (invSucc 3)))) fun v => by qrell)))))

/-- `q^{1/4} = e^{−π/4}`. -/
abbrev dQ' : Cx := gq (R.ofQ (invSucc 3)) 1

theorem d_Q' : Eqv dQ' (exp (-(ofR R.pi * ofR (R.ofQ (invSucc 3))))) :=
  eqv_symm (eqv_trans (exp_respects (eqv_symm (neg_respects (ofR_mul' _ _)))) (eqv_trans (exp_respects
    (show Eqv (-ofR (R.pi * R.ofQ (invSucc 3))) (ofR (-(R.pi * R.ofQ (invSucc 3)))) from
      ⟨R.eqv_refl _, RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun v => by qrell⟩))
    (eqv_trans (exp_ofR _) (ofR_respects (R.exp_respects (RE.eqv [R.pi] (e1 := .neg (.mul (.var 0) (.const (invSucc 3))))
      (e2 := .neg (.mul (.mul (.var 0) (.const (ofInt 1))) (.const (invSucc 3)))) fun v => by qrell))))))

theorem d_E (y : Cx) : Eqv (ellE y) (exp (ofR R.pi * ofR (R.ofQ (invSucc 3))) * exp (-ofR (R.ofQ 1) * (cI * y))) :=
  mul_respects d_ellQ (exp_respects (mul_respects cm_ofZm1 (eqv_refl _)))

/-- `i = e^{iπ/2}`. -/
theorem d_I : Eqv cI (exp (cI * (ofR R.pi * ofR (R.ofQ (invSucc 1))))) :=
  eqv_symm (eqv_trans (exp_respects (eqv_trans (CE.eqv [cI * (ofR R.pi * ofR (R.ofQ (invSucc 1)))]
    (e1 := .var 0) (e2 := .mul (.const 1) (.var 0)) (fun v => by cering0) (fun v => by cering0))
    (mul_respects (eqv_symm ofZ_one) (mul_respects (eqv_refl _) (eqv_symm cm_h))))) ell_2i_cI)

/-- `−1 = e^{iπ}`. -/
theorem d_m1 : Eqv (-ofR (R.ofQ 1)) (exp (cI * ofR R.pi)) := by
  have h : Eqv (cI * ofR R.pi) ⟨R.ofQ 0, R.pi⟩ :=
    ⟨RE.eqv [R.pi] (e1 := .add (.mul (.const 0) (.var 0)) (.neg (.mul (.const 1) (.const 0)))) (e2 := .const 0)
      fun v => by qrell,
     RE.eqv [R.pi] (e1 := .add (.mul (.const 0) (.const 0)) (.mul (.const 1) (.var 0))) (e2 := .var 0)
      fun v => by qrell⟩
  have e := eqv_trans (add_respects (exp_respects h) (eqv_refl _)) exp_I_pi_add_one
  refine eqv_symm (eqv_trans (CE.eqv [exp (cI * ofR R.pi)] (e1 := .var 0)
    (e2 := .add (.add (.var 0) (.const 1)) (.neg (.const 1))) (fun v => by cering0) (fun v => by cering0)) ?_)
  exact eqv_trans (add_respects e (eqv_refl _)) (zero_add' _)

theorem d_e2 (a b : Cx) : Eqv (exp a * exp b) (exp (a + b)) := eqv_symm (exp_add a b)

/-! ## The multipliers of `dH` -/

theorem dGau_1 (w : Cx) :
    Eqv (dGau (w + ofR (R.ofQ 1))) (dGau w * (cI * (ellE (dX (w + ofR (R.ofQ 1))) * ellE (dX (w + ofR (R.ofQ 1)))))) := by
  refine eqv_symm (eqv_trans (mul_respects (eqv_refl _) (mul_respects d_I (mul_respects (d_E _) (d_E _)))) ?_)
  refine eqv_trans (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (eqv_trans (mul_respects (d_e2 _ _) (d_e2 _ _))
    (d_e2 _ _)))) ?_
  refine eqv_trans (mul_respects (eqv_refl _) (d_e2 _ _)) (eqv_trans (d_e2 _ _) (exp_respects ?_))
  exact CE.eqv [ofR R.pi, w]
    (e1 := .add (.mul (.neg (.mul (.var 0) (.mul (.const (invSucc 1)) (.add (.const 1) .ci)))) (.mul (.var 1) (.var 1)))
      (.add (.mul .ci (.mul (.var 0) (.const (invSucc 1))))
        (.add (.add (.mul (.var 0) (.const (invSucc 3))) (.mul (.neg (.const 1)) (.mul .ci
            (.mul (.var 0) (.mul (.mul (.const (invSucc 1)) (.add (.const 1) (.neg .ci))) (.add (.var 1) (.const 1)))))))
          (.add (.mul (.var 0) (.const (invSucc 3))) (.mul (.neg (.const 1)) (.mul .ci
            (.mul (.var 0) (.mul (.mul (.const (invSucc 1)) (.add (.const 1) (.neg .ci))) (.add (.var 1) (.const 1))))))))))
    (e2 := .mul (.neg (.mul (.var 0) (.mul (.const (invSucc 1)) (.add (.const 1) .ci)))) (.mul (.add (.var 1) (.const 1)) (.add (.var 1) (.const 1))))
    (fun v => by cering0) (fun v => by cering0)

/-- **`dH(w + 1) = dH(w)`.** -/
theorem dH_1 (w : Cx) : Eqv (dH (w + ofR (R.ofQ 1))) (dH w) := by
  have hs := dX_1 w
  have f1 : Eqv (ellE (dX (w + ofR (R.ofQ 1))) * ellTh2 (dX (w + ofR (R.ofQ 1)))) (ellTh4 (dX w)) :=
    eqv_trans (eqv_symm (ellTh3_hI _)) (eqv_trans (ellTh3_congr hs) (ellTh3_hR _))
  have f2 : Eqv (cI * (ellE (dX (w + ofR (R.ofQ 1))) * ellTh4 (dX (w + ofR (R.ofQ 1))))) (ellTh2 (dX w)) :=
    eqv_trans (eqv_symm (ellTh1_hI _)) (eqv_trans (ellTh1_congr hs) (ellTh1_hR _))
  refine eqv_trans (mul_respects (dGau_1 w) (eqv_refl _)) ?_
  refine eqv_trans (CE.eqv [dGau w, ellE (dX (w + ofR (R.ofQ 1))), ellTh2 (dX (w + ofR (R.ofQ 1))), ellTh4 (dX (w + ofR (R.ofQ 1)))]
    (e1 := .mul (.mul (.var 0) (.mul .ci (.mul (.var 1) (.var 1)))) (.mul (.var 2) (.var 3)))
    (e2 := .mul (.var 0) (.mul (.mul (.var 1) (.var 2)) (.mul .ci (.mul (.var 1) (.var 3)))))
    (fun v => by cering0) (fun v => by cering0)) ?_
  refine eqv_trans (mul_respects (eqv_refl _) (mul_respects f1 f2)) ?_
  exact mul_respects (eqv_refl _) (mul_comm _ _)

theorem dGau_i (w : Cx) :
    Eqv (dGau (w + cI) * (cI * (ellE (dX w) * ellE (dX w)))) (-(cmQW * (exp (euK (-1) * w) * dGau w))) := by
  refine eqv_trans (mul_respects (eqv_refl _) (mul_respects d_I (mul_respects (d_E _) (d_E _)))) ?_
  refine eqv_trans (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (eqv_trans (mul_respects (d_e2 _ _) (d_e2 _ _))
    (d_e2 _ _)))) ?_
  refine eqv_trans (mul_respects (eqv_refl _) (d_e2 _ _)) (eqv_trans (d_e2 _ _) ?_)
  refine eqv_symm (eqv_trans (neg_respects (mul_respects cmQW_exp (eqv_refl _))) ?_)
  refine eqv_trans (CE.eqv [exp (ofR R.pi), exp (euK (-1) * w), dGau w]
    (e1 := .neg (.mul (.var 0) (.mul (.var 1) (.var 2)))) (e2 := .mul (.neg (.const 1)) (.mul (.var 0) (.mul (.var 1) (.var 2))))
    (fun v => by cering0) (fun v => by cering0)) ?_
  refine eqv_trans (mul_respects d_m1 (eqv_trans (mul_respects (eqv_refl _) (d_e2 _ _)) (d_e2 _ _))) (eqv_trans (d_e2 _ _) ?_)
  refine exp_respects (eqv_trans (add_respects (eqv_refl _) (add_respects (eqv_refl _) (add_respects
    (mul_respects (mul_respects cm_c2pi cm_ofZm1) (eqv_refl _)) (eqv_refl _)))) ?_)
  exact CE.eqv [ofR R.pi, w]
    (e1 := .add (.mul .ci (.var 0)) (.add (.var 0) (.add (.mul (.mul (.mul (.const 2) (.mul .ci (.var 0))) (.neg (.const 1))) (.var 1))
      (.mul (.neg (.mul (.var 0) (.mul (.const (invSucc 1)) (.add (.const 1) .ci)))) (.mul (.var 1) (.var 1))))))
    (e2 := .add (.mul (.neg (.mul (.var 0) (.mul (.const (invSucc 1)) (.add (.const 1) .ci)))) (.mul (.add (.var 1) .ci) (.add (.var 1) .ci)))
      (.add (.mul .ci (.mul (.var 0) (.const (invSucc 1))))
        (.add (.add (.mul (.var 0) (.const (invSucc 3))) (.mul (.neg (.const 1)) (.mul .ci
            (.mul (.var 0) (.mul (.mul (.const (invSucc 1)) (.add (.const 1) (.neg .ci))) (.var 1))))))
          (.add (.mul (.var 0) (.const (invSucc 3))) (.mul (.neg (.const 1)) (.mul .ci
            (.mul (.var 0) (.mul (.mul (.const (invSucc 1)) (.add (.const 1) (.neg .ci))) (.var 1)))))))))
    (fun v => by cering0) (fun v => by cering0)

theorem d_g4 (a b c d : Cx) : Eqv (-(-(a * (b * c)) * d)) (a * (b * (c * d))) :=
  CE.eqv [a, b, c, d] (e1 := .neg (.mul (.neg (.mul (.var 0) (.mul (.var 1) (.var 2)))) (.var 3)))
    (e2 := .mul (.var 0) (.mul (.var 1) (.mul (.var 2) (.var 3)))) (fun v => by cering0) (fun v => by cering0)

/-- **`dH(w + i) = e^{π}e^{−2πiw}dH(w)`.** -/
theorem dH_i (w : Cx) : Eqv (dH (w + cI)) (cmQW * (exp (euK (-1) * w) * dH w)) := by
  have hs := dX_i w
  have f2 : Eqv (ellTh2 (dX (w + cI))) (-(cI * (ellE (dX w) * ellTh4 (dX w)))) :=
    eqv_trans (ellTh2_congr hs) (eqv_trans (ellTh2_hR _) (neg_respects (ellTh1_hI _)))
  have f4 : Eqv (ellTh4 (dX (w + cI))) (ellE (dX w) * ellTh2 (dX w)) :=
    eqv_trans (ellTh4_congr hs) (eqv_trans (ellTh4_hR _) (ellTh3_hI _))
  refine eqv_trans (mul_respects (eqv_refl _) (mul_respects f2 f4)) ?_
  refine eqv_trans (CE.eqv [dGau (w + cI), ellE (dX w), ellTh2 (dX w), ellTh4 (dX w)]
    (e1 := .mul (.var 0) (.mul (.neg (.mul .ci (.mul (.var 1) (.var 3)))) (.mul (.var 1) (.var 2))))
    (e2 := .neg (.mul (.mul (.var 0) (.mul .ci (.mul (.var 1) (.var 1)))) (.mul (.var 2) (.var 3))))
    (fun v => by cering0) (fun v => by cering0)) ?_
  refine eqv_trans (neg_respects (mul_respects (dGau_i w) (eqv_refl _))) ?_
  exact d_g4 _ _ _ _

/-! ## `dH = C·θ₃(π·)` -/

/-- **`C = ∫₀¹ dH`.** -/
abbrev dCo : Cx := elCoef dHE 0

def dGE := dHE.addU (cmThE.cmulE (-dCo))

theorem dG_1 (z : Cx) : Eqv (dH (z + ofR (R.ofQ 1)) + -dCo * cmTh (z + ofR (R.ofQ 1))) (dH z + -dCo * cmTh z) :=
  add_respects (dH_1 z) (mul_respects (eqv_refl _) (cmTh_1 z))

theorem dG_i (z : Cx) : Eqv (dH (z + cI) + -dCo * cmTh (z + cI)) (cmQW * (exp (euK (-1) * z) * (dH z + -dCo * cmTh z))) := by
  refine eqv_trans (add_respects (dH_i z) (mul_respects (eqv_refl _) (cmTh_i z))) ?_
  exact CE.eqv [cmQW, exp (euK (-1) * z), dH z, dCo, cmTh z]
    (e1 := .add (.mul (.var 0) (.mul (.var 1) (.var 2))) (.mul (.neg (.var 3)) (.mul (.var 0) (.mul (.var 1) (.var 4)))))
    (e2 := .mul (.var 0) (.mul (.var 1) (.add (.var 2) (.mul (.neg (.var 3)) (.var 4))))) (fun v => by cering0) (fun v => by cering0)

theorem dG_c0 : Eqv (elCoef dGE 0) (ofR (R.ofQ 0)) := by
  refine eqv_trans (cm_coef_lin dHE cmThE (-dCo)) (eqv_trans (add_respects (eqv_refl _)
    (mul_respects (eqv_refl _) cmTh_c0)) ?_)
  exact CE.eqv [dCo] (e1 := .add (.var 0) (.mul (.neg (.var 0)) (.const 1))) (e2 := .const 0)
    (fun v => by cering0) (fun v => by cering0)

/-- **`dH(w) = C·θ₃(πw)`** for every `w`. -/
theorem dH_eq (w : Cx) : Eqv (dH w) (dCo * cmTh w) := by
  have u := eu_zero dGE cmQW_inv dG_1 dG_i dG_c0 w
  refine eqv_trans ?_ (eqv_trans (add_respects u (eqv_refl _)) (zero_add' _))
  exact CE.eqv [dH w, dCo, cmTh w] (e1 := .var 0)
    (e2 := .add (.add (.var 0) (.mul (.neg (.var 1)) (.var 2))) (.mul (.var 1) (.var 2)))
    (fun v => by cering0) (fun v => by cering0)

/-! ## `θ₃(0)` and `C` are invertible -/

local notation "c0" => ofR (R.ofQ 0)

theorem d_g0re (n : Int) : R.Le (R.ofQ 0) (ell3t 1 c0 n).re := by
  have e : Eqv (ell3t 1 c0 n) (gq (R.ofQ (invSucc 3)) (1 * ((2 * n) * (2 * n)))) :=
    eqv_trans (mul_respects (eqv_refl _) (elsp_ph0 _)) (mul_one_eqv _)
  exact R.le_of_le_of_eqv (R.exp_nonneg _) (R.eqv_symm e.1)

theorem d_bzt0 : R.Le (R.ofQ 1) (bzt (ell3t 1 c0) 0).re := by
  have e : Eqv (ell3t 1 c0 ((0 : Nat) : Int)) (ofR (R.ofQ 1)) :=
    eqv_trans (mul_respects (eqv_refl _) (elsp_ph0 _)) (eqv_trans (mul_one_eqv _)
      (eqv_trans (gq_congr _ (by decide)) (gq_zero _)))
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 1) (e2 := .add (.const 1) (.const 0)) fun v => by qrell))
    (R.add_le_add (R.le_of_eqv (R.eqv_symm e.1)) (d_g0re _))

theorem d_dsum_re : ∀ N, R.Le (R.ofQ 1) (dsum (bzt (ell3t 1 c0)) N).re
  | 0 => d_bzt0
  | N + 1 => R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 1) (e2 := .add (.const 1) (.add (.const 0) (.const 0)))
      fun v => by qrell)) (R.add_le_add (d_dsum_re N) (R.add_le_add (d_g0re _) (d_g0re _)))

/-- **`Re θ₃(0) ≥ 1`.** -/
theorem dth3_re : R.Le (R.ofQ 1) (ellTh3 c0).re :=
  dLim_re_ge _ 0 fun N _ => d_dsum_re N

/-- `θ₃(0)` is apart from `0`. -/
def dth3_ap : Apart0 (ellTh3 c0) :=
  ⟨0, R.le_trans (R.le_of_eqv (R.ofQ_eqv (show Q.Eqv (invSucc 0) 1 by unfold Q.Eqv invSucc; decide)))
    (R.le_trans dth3_re (R.le_trans (R.le_abs_self' _) (abs_re_le _)))⟩

/-- **`1/θ₃(0)`.** -/
abbrev dT' : Cx := inv (ellTh3 c0) dth3_ap

theorem dT_inv : Eqv (ellTh3 c0 * dT') (ofR (R.ofQ 1)) := mul_inv _ _

theorem dX0 : Eqv (dX c0) c0 :=
  CE.eqv [ofR R.pi] (e1 := .mul (.var 0) (.mul (.mul (.const (invSucc 1)) (.add (.const 1) (.neg .ci))) (.const 0)))
    (e2 := .const 0) (fun v => by cering0) (fun v => by cering0)

/-- `C θ₃(0) = θ₂(0)θ₄(0)`. -/
theorem dC_0 : Eqv (dCo * ellTh3 c0) (ellTh2 c0 * ellTh4 c0) := by
  have h := dH_eq c0
  have g0 : Eqv (dGau c0) (ofR (R.ofQ 1)) :=
    eqv_trans (exp_respects (CE.eqv [dA] (e1 := .mul (.var 0) (.mul (.const 0) (.const 0))) (e2 := .const 0)
      (fun v => by cering0) (fun v => by cering0))) exp_zero
  have t0 : Eqv (cmTh c0) (ellTh3 c0) := ellTh3_congr (CE.eqv [ofR R.pi] (e1 := .mul (.var 0) (.const 0))
    (e2 := .const 0) (fun v => by cering0) (fun v => by cering0))
  refine eqv_trans (mul_respects (eqv_refl _) (eqv_symm t0)) (eqv_trans (eqv_symm h) ?_)
  exact eqv_trans (mul_respects g0 (mul_respects (ellTh2_congr dX0) (ellTh4_congr dX0))) (one_mul_eqv _)

/-- `1/C = 2C/θ₃(0)²`. -/
abbrev dCo' : Cx := ofR (R.ofQ 2) * (dCo * (dT' * dT'))

theorem d_inv_alg {X t t' p a b : Cx} (hX : Eqv (X * t) p) (h4 : Eqv ((t * t) * (t * t)) (ofR (R.ofQ 2) * (a * b)))
    (hp : Eqv (a * b) (p * p)) (ht : Eqv (t * t') (ofR (R.ofQ 1))) :
    Eqv (X * (ofR (R.ofQ 2) * (X * (t' * t')))) (ofR (R.ofQ 1)) := by
  have one : Eqv ((t * t') * (t * t')) (ofR (R.ofQ 1)) := eqv_trans (mul_respects ht ht) (one_mul_eqv _)
  have s1 : Eqv (X * (ofR (R.ofQ 2) * (X * (t' * t')))) ((X * (ofR (R.ofQ 2) * (X * (t' * t')))) * ((t * t') * (t * t'))) :=
    eqv_symm (eqv_trans (mul_respects (eqv_refl _) one) (mul_one_eqv _))
  refine eqv_trans s1 (eqv_trans (CE.eqv [X, t, t']
    (e1 := .mul (.mul (.var 0) (.mul (.const 2) (.mul (.var 0) (.mul (.var 2) (.var 2))))) (.mul (.mul (.var 1) (.var 2)) (.mul (.var 1) (.var 2))))
    (e2 := .mul (.mul (.const 2) (.mul (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1)))) (.mul (.mul (.var 2) (.var 2)) (.mul (.var 2) (.var 2))))
    (fun v => by cering0) (fun v => by cering0)) ?_)
  refine eqv_trans (mul_respects (mul_respects (eqv_refl _) (eqv_trans (mul_respects hX hX) (eqv_symm hp))) (eqv_refl _)) ?_
  refine eqv_trans (mul_respects (eqv_symm h4) (eqv_refl _)) ?_
  refine eqv_trans (CE.eqv [t, t'] (e1 := .mul (.mul (.mul (.var 0) (.var 0)) (.mul (.var 0) (.var 0))) (.mul (.mul (.var 1) (.var 1)) (.mul (.var 1) (.var 1))))
    (e2 := .mul (.mul (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1))) (.mul (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1))))
    (fun v => by cering0) (fun v => by cering0)) ?_
  exact eqv_trans (mul_respects one one) (one_mul_eqv _)

/-- **`C · (1/C) = 1`.** -/
theorem dC_inv : Eqv (dCo * dCo') (ofR (R.ofQ 1)) :=
  d_inv_alg dC_0 elx_c34
    (CE.eqv [ellTh2 c0, ellTh4 c0] (e1 := .mul (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))
      (e2 := .mul (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1))) (fun v => by cering0) (fun v => by cering0))
    dT_inv

/-! ## Lattice forms -/

/-- **`θ₃(πw) = C⁻¹ dH(w)`.** -/
theorem dL3 (w : Cx) : Eqv (cmTh w) (dCo' * dH w) := by
  refine eqv_trans (eqv_symm (one_mul_eqv _)) (eqv_trans (mul_respects (eqv_symm (eqv_trans (mul_comm dCo' dCo) dC_inv)) (eqv_refl _)) ?_)
  refine eqv_trans (CE.eqv [dCo', dCo, cmTh w] (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2))
    (e2 := .mul (.var 0) (.mul (.var 1) (.var 2))) (fun v => by cering0) (fun v => by cering0)) ?_
  exact mul_respects (eqv_refl _) (eqv_symm (dH_eq w))

/-- The multiplier `g(w)`, with `s·g(w) = i q^{1/4} e^{iπw} C⁻¹ dGau(w + (1+i)/2)`. -/
abbrev dgm (w : Cx) : Cx := dU * (cI * (dCo' * (dGau (w + cmV) * (dQ' * exp (cI * (ofR R.pi * w))))))

theorem d_s_u : Eqv ((ofR (R.ofQ 1) + cI) * dU) (ofR (R.ofQ 1)) :=
  CE.eqv [] (e1 := .mul (.add (.const 1) .ci) (.mul (.const (invSucc 1)) (.add (.const 1) (.neg .ci))))
    (e2 := .const 1) (fun v => by cering0) (fun v => by cering0)

theorem d_g6a (a b c d e f : Cx) : Eqv (((-cI) * (c * d)) * (a * (b * ((-e) * f))))
    (cI * (a * (b * ((c * d) * (e * f))))) :=
  CE.eqv [a, b, c, d, e, f]
    (e1 := .mul (.mul (.neg .ci) (.mul (.var 2) (.var 3))) (.mul (.var 0) (.mul (.var 1) (.mul (.neg (.var 4)) (.var 5)))))
    (e2 := .mul .ci (.mul (.var 0) (.mul (.var 1) (.mul (.mul (.var 2) (.var 3)) (.mul (.var 4) (.var 5))))))
    (fun v => by cering0) (fun v => by cering0)

theorem d_g3sq (b c d : Cx) : Eqv ((b * b) * ((c * c) * (d * d))) ((b * (c * d)) * (b * (c * d))) :=
  CE.eqv [b, c, d] (e1 := .mul (.mul (.var 0) (.var 0)) (.mul (.mul (.var 1) (.var 1)) (.mul (.var 2) (.var 2))))
    (e2 := .mul (.mul (.var 0) (.mul (.var 1) (.var 2))) (.mul (.var 0) (.mul (.var 1) (.var 2))))
    (fun v => by cering0) (fun v => by cering0)

theorem d_g3b (a m p : Cx) : Eqv ((a * a) * ((cI * (m * m)) * p))
    (ofR (R.ofQ 2) * (((dU * (cI * (a * m))) * (dU * (cI * (a * m)))) * p)) :=
  CE.eqv [a, m, p]
    (e1 := .mul (.mul (.var 0) (.var 0)) (.mul (.mul .ci (.mul (.var 1) (.var 1))) (.var 2)))
    (e2 := .mul (.const 2) (.mul (.mul (.mul (.mul (.const (invSucc 1)) (.add (.const 1) (.neg .ci))) (.mul .ci (.mul (.var 0) (.var 1))))
        (.mul (.mul (.const (invSucc 1)) (.add (.const 1) (.neg .ci))) (.mul .ci (.mul (.var 0) (.var 1))))) (.var 2)))
    (fun v => by cering0) (fun v => by cering0)

theorem d_g6b (a b c d e f : Cx) : Eqv ((a * a) * ((cI * ((b * b) * ((c * c) * (d * d)))) * ((e * e) * (f * f))))
    (ofR (R.ofQ 2) * (((dU * (cI * (a * (b * (c * d))))) * (dU * (cI * (a * (b * (c * d)))))) * ((e * e) * (f * f)))) :=
  eqv_trans (mul_respects (eqv_refl _) (mul_respects (mul_respects (eqv_refl _) (d_g3sq b c d)) (eqv_refl _))) (d_g3b _ _ _)

theorem d_g5a (q q' e e' t : Cx) : Eqv (((-cI) * (q' * e)) * (cI * ((q * e') * t))) ((q * q') * ((e * e') * t)) :=
  CE.eqv [q, q', e, e', t]
    (e1 := .mul (.mul (.neg .ci) (.mul (.var 1) (.var 2))) (.mul .ci (.mul (.mul (.var 0) (.var 3)) (.var 4))))
    (e2 := .mul (.mul (.var 0) (.var 1)) (.mul (.mul (.var 2) (.var 3)) (.var 4)))
    (fun v => by cering0) (fun v => by cering0)

theorem d_g7 (u a b c d e f : Cx) : Eqv ((ofR (R.ofQ 1) + cI) * ((u * (cI * (a * (b * (c * d))))) * (e * f)))
    (((ofR (R.ofQ 1) + cI) * u) * (cI * (a * (b * ((c * d) * (e * f)))))) :=
  CE.eqv [u, a, b, c, d, e, f]
    (e1 := .mul (.add (.const 1) .ci) (.mul (.mul (.var 0) (.mul .ci (.mul (.var 1) (.mul (.var 2) (.mul (.var 3) (.var 4)))))) (.mul (.var 5) (.var 6))))
    (e2 := .mul (.mul (.add (.const 1) .ci) (.var 0)) (.mul .ci (.mul (.var 1) (.mul (.var 2) (.mul (.mul (.var 3) (.var 4)) (.mul (.var 5) (.var 6)))))))
    (fun v => by cering0) (fun v => by cering0)

/-- **`θ₁(πw) = s·g(w)·θ₁(πuw)θ₃(πuw)`.** -/
theorem dL1 (w : Cx) : Eqv (ellTh1 (ofR R.pi * w)) ((ofR (R.ofQ 1) + cI) * (dgm w * (ellTh1 (dX w) * ellTh3 (dX w)))) := by
  -- `θ₃(π(w + v)) = iE(πw)θ₁(πw)` and `= C⁻¹ dGau(w + v)·(−θ₁(x))θ₃(x)`
  have a1 : Eqv (cI * (ellE (ofR R.pi * w) * ellTh1 (ofR R.pi * w))) (dCo' * (dGau (w + cmV) * ((-ellTh1 (dX w)) * ellTh3 (dX w)))) := by
    refine eqv_trans (eqv_symm (eqv_trans (ellTh3_congr (cm_shiftV w)) (ellTh3_hRI _))) (eqv_trans (dL3 _) ?_)
    exact mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (mul_respects
      (eqv_trans (ellTh2_congr (dX_v w)) (ellTh2_hR _)) (eqv_trans (ellTh4_congr (dX_v w)) (ellTh4_hR _))))
  have ee : Eqv (exp (cI * (ofR R.pi * w)) * exp (ofZ (-1) * (cI * (ofR R.pi * w)))) (ofR (R.ofQ 1)) :=
    eqv_trans (mul_respects (eqv_refl _) (exp_respects (eqv_trans (mul_respects cm_ofZm1 (eqv_refl _))
      (CE.eqv [cI * (ofR R.pi * w)] (e1 := .mul (.neg (.const 1)) (.var 0)) (e2 := .neg (.var 0))
        (fun v => by cering0) (fun v => by cering0))))) (exp_mul_exp_neg' _)
  have b1 : Eqv (ellTh1 (ofR R.pi * w))
      (((-cI) * (dQ' * exp (cI * (ofR R.pi * w)))) * (cI * (ellE (ofR R.pi * w) * ellTh1 (ofR R.pi * w)))) := by
    refine eqv_symm (eqv_trans (d_g5a _ _ _ _ _) ?_)
    exact eqv_trans (mul_respects ellQ_inv (mul_respects ee (eqv_refl _))) (eqv_trans (one_mul_eqv _) (one_mul_eqv _))
  refine eqv_trans b1 (eqv_trans (mul_respects (eqv_refl _) a1) ?_)
  have su := d_s_u
  refine eqv_trans ?_ (eqv_symm (eqv_trans (d_g7 _ _ _ _ _ _ _) (eqv_trans (mul_respects su (eqv_refl _)) (one_mul_eqv _))))
  exact d_g6a _ _ _ _ _ _

theorem dGau_sq (w : Cx) :
    Eqv (dGau w * dGau w) (cI * ((dGau (w + cmV) * dGau (w + cmV)) * ((dQ' * dQ') * (exp (cI * (ofR R.pi * w)) * exp (cI * (ofR R.pi * w)))))) := by
  refine eqv_symm (eqv_trans (mul_respects d_I (mul_respects (d_e2 _ _) (mul_respects (mul_respects d_Q' d_Q') (eqv_refl _)))) ?_)
  refine eqv_trans (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (mul_respects (d_e2 _ _) (d_e2 _ _)))) ?_
  refine eqv_trans (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (d_e2 _ _))) ?_
  refine eqv_trans (mul_respects (eqv_refl _) (d_e2 _ _)) (eqv_trans (d_e2 _ _) (eqv_trans (exp_respects ?_) (eqv_symm (d_e2 _ _))))
  exact CE.eqv [ofR R.pi, w]
    (e1 := .add (.mul .ci (.mul (.var 0) (.const (invSucc 1))))
      (.add (.add (.mul (.neg (.mul (.var 0) (.mul (.const (invSucc 1)) (.add (.const 1) .ci))))
          (.mul (.add (.var 1) (.mul (.const (invSucc 1)) (.add (.const 1) .ci))) (.add (.var 1) (.mul (.const (invSucc 1)) (.add (.const 1) .ci)))))
        (.mul (.neg (.mul (.var 0) (.mul (.const (invSucc 1)) (.add (.const 1) .ci))))
          (.mul (.add (.var 1) (.mul (.const (invSucc 1)) (.add (.const 1) .ci))) (.add (.var 1) (.mul (.const (invSucc 1)) (.add (.const 1) .ci))))))
        (.add (.add (.neg (.mul (.var 0) (.const (invSucc 3)))) (.neg (.mul (.var 0) (.const (invSucc 3)))))
          (.add (.mul .ci (.mul (.var 0) (.var 1))) (.mul .ci (.mul (.var 0) (.var 1)))))))
    (e2 := .add (.mul (.neg (.mul (.var 0) (.mul (.const (invSucc 1)) (.add (.const 1) .ci)))) (.mul (.var 1) (.var 1)))
      (.mul (.neg (.mul (.var 0) (.mul (.const (invSucc 1)) (.add (.const 1) .ci)))) (.mul (.var 1) (.var 1))))
    (fun v => by cering0) (fun v => by cering0)

/-- **`θ₃(πw)² = 2g(w)²θ₂(πuw)²θ₄(πuw)²`.** -/
theorem dL3sq (w : Cx) : Eqv (cmTh w * cmTh w)
    (ofR (R.ofQ 2) * ((dgm w * dgm w) * ((ellTh2 (dX w) * ellTh2 (dX w)) * (ellTh4 (dX w) * ellTh4 (dX w))))) := by
  refine eqv_trans (mul_respects (dL3 w) (dL3 w)) ?_
  refine eqv_trans (CE.eqv [dCo', dGau w, ellTh2 (dX w), ellTh4 (dX w)]
    (e1 := .mul (.mul (.var 0) (.mul (.var 1) (.mul (.var 2) (.var 3)))) (.mul (.var 0) (.mul (.var 1) (.mul (.var 2) (.var 3)))))
    (e2 := .mul (.mul (.var 0) (.var 0)) (.mul (.mul (.var 1) (.var 1)) (.mul (.mul (.var 2) (.var 2)) (.mul (.var 3) (.var 3)))))
    (fun v => by cering0) (fun v => by cering0)) ?_
  refine eqv_trans (mul_respects (eqv_refl _) (mul_respects (dGau_sq w) (eqv_refl _))) ?_
  exact d_g6b _ _ _ _ _ _

/-! ## `EllDist` -/

theorem d_w (x : Cx) : Eqv (ofR R.pi * (ofR cmPinv * ((ofR (R.ofQ 1) + cI) * x))) ((ofR (R.ofQ 1) + cI) * x) :=
  cm_pz _

theorem d_xw (x : Cx) : Eqv (dX (ofR cmPinv * ((ofR (R.ofQ 1) + cI) * x))) x := by
  have e : Eqv (ofR R.pi * ofR cmPinv) (ofR (R.ofQ 1)) :=
    eqv_trans (eqv_symm (ofR_mul' _ _)) (ofR_respects (R.mul_inv R.pi R.piPB))
  refine eqv_trans (CE.eqv [ofR R.pi, ofR cmPinv, x]
    (e1 := .mul (.var 0) (.mul (.mul (.const (invSucc 1)) (.add (.const 1) (.neg .ci))) (.mul (.var 1) (.mul (.add (.const 1) .ci) (.var 2)))))
    (e2 := .mul (.mul (.var 0) (.var 1)) (.mul (.mul (.mul (.const (invSucc 1)) (.add (.const 1) (.neg .ci))) (.add (.const 1) .ci)) (.var 2)))
    (fun v => by cering0) (fun v => by cering0)) ?_
  refine eqv_trans (mul_respects e (mul_respects (eqv_trans (mul_comm _ _) d_s_u) (eqv_refl _))) ?_
  exact eqv_trans (one_mul_eqv _) (one_mul_eqv _)

/-- **The `(1+i)`-multiplication at `τ = i`** (θ-side): `θ₁((1+i)x) = (1+i)·g·θ₁(x)θ₃(x)` and
`θ₃((1+i)x)² = 2g²θ₂(x)²θ₄(x)²`. -/
theorem ellDist : EllDist := by
  intro x
  have hw := d_w x
  have hx := d_xw x
  refine ⟨dgm (ofR cmPinv * ((ofR (R.ofQ 1) + cI) * x)), ?_, ?_⟩
  · refine eqv_trans (ellTh1_congr (eqv_symm hw)) (eqv_trans (dL1 _) ?_)
    exact mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (mul_respects (ellTh1_congr hx) (ellTh3_congr hx)))
  · refine eqv_trans (mul_respects (ellTh3_congr (eqv_symm hw)) (ellTh3_congr (eqv_symm hw))) (eqv_trans (dL3sq _) ?_)
    exact mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (mul_respects
      (mul_respects (ellTh2_congr hx) (ellTh2_congr hx)) (mul_respects (ellTh4_congr hx) (ellTh4_congr hx))))

/-! ## ID3, unconditionally -/

/-- **ID3, strong form** (unconditional). -/
theorem ellX_ID3_uncond (z : Cx) :
    ∃ G : Cx, Eqv (ellXN ((ofR (R.ofQ 1) + cI) * z)) (G * (ellXN z * ellXN z + -(ellXD z * ellXD z))) ∧
      Eqv (ellXD ((ofR (R.ofQ 1) + cI) * z)) (G * ((ofR (R.ofQ 2) * cI) * (ellXN z * ellXD z))) :=
  ellX_ID3 ellDist z

/-- **ID3, multiplied** (unconditional): `X((1+i)z)·2iX(z) = X(z)² − 1`. -/
theorem ellX_ID3m_uncond (z : Cx) :
    Eqv (ellXN ((ofR (R.ofQ 1) + cI) * z) * ((ofR (R.ofQ 2) * cI) * (ellXN z * ellXD z)))
      (ellXD ((ofR (R.ofQ 1) + cI) * z) * (ellXN z * ellXN z + -(ellXD z * ellXD z))) :=
  ellX_ID3m ellDist z

/-- **ID3, value form** (unconditional). -/
theorem ellX_ID3v_uncond {z x y d : Cx} (hx : Eqv (ellXN z) (x * ellXD z))
    (hy : Eqv (ellXN ((ofR (R.ofQ 1) + cI) * z)) (y * ellXD ((ofR (R.ofQ 1) + cI) * z)))
    (hd : Eqv (ellXD ((ofR (R.ofQ 1) + cI) * z) * d) (ofR (R.ofQ 1))) :
    Eqv (y * ((ofR (R.ofQ 2) * cI) * x)) (x * x + -ofR (R.ofQ 1)) :=
  ellX_ID3v ellDist hx hy hd

end Cx

end TDLean.Constructive
