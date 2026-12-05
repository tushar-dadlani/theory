/-
  TDLean.Constructive.CxEllCM -- **the CM transformation law at `τ = i`** (`Cx.EllCM`), proved,
  hence **ID2 unconditionally** (route C, C3-5), choice-free.

  Lattice variable `z` (`x = πz`). Put `h(z) = e^{−πz²}θ₃(iπz)` (`Cx.cmH`, entire: `Cx.cmHE`).
  * `h(z + 1) = h(z)` (`Cx.cmH_1`: `θ₃(x + πτ) = q^{−1}e^{−2ix}θ₃(x)` at `x = iπz` against the Gaussian) and
    `h(z + i) = e^{π}e^{−2πiz}h(z)` (`Cx.cmH_i`: `π`-periodicity of `θ₃`), the multipliers of `θ₃(πz)`.
  * With `c = ∫₀¹ h` (`Cx.cmC`) and `∫₀¹ θ₃(πu) du = 1` (`Cx.cmTh_c0`), `G = h − cθ₃(π·)` has vanishing
    constant coefficient, so **`G ≡ 0`** by theta uniqueness (`Cx.eu_zero`): `h(z) = c·θ₃(πz)` (`Cx.cmH_eq`).
  * **`θ₃(iπz) = c e^{πz²}θ₃(πz)`** (`Cx.cm3_lat`), and at `z + (1+i)/2` with the mixed half shift
    `θ₃(x + π/2 + πτ/2) = iE(x)θ₁(x)`: **`θ₁(iπz) = i·c e^{πz²}θ₁(πz)`** (`Cx.cm1_lat`).
  * **`Cx.ellCM : EllCM`** (with `g = c·e^{x²/π}`), and the unconditional ID2:
    `Cx.ellX_ID2_uncond`, `Cx.ellX_ID2m_uncond` (`X(iz) = −X(z)`), `Cx.ellX_ID2v_uncond`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxEllThInt
import TDLean.Constructive.CxEllX3

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

namespace Cx

/-- `e^{−πz²}`. -/
abbrev cmGau (z : Cx) : Cx := exp (-(ofR R.pi * (z * z)))

/-- **`h(z) = e^{−πz²}θ₃(iπz)`.** -/
abbrev cmH (z : Cx) : Cx := cmGau z * ellTh3 (ofR R.pi * (cI * z))

def cmGauE := (Ent.compU (elExpEnt (ofR (R.ofQ 1)) eu_norm_one)
    ((linU (-(ofR R.pi)) (ofR (R.ofQ 0)) (R.le_of_eqv_of_le (norm_neg _) sh3_pi_le) zero_le_mq0).mul
      (linU (ofR (R.ofQ 1)) (ofR (R.ofQ 0)) eu_norm_one zero_le_mq0))).congrEl (G := cmGau) fun z =>
    exp_respects (CE.eqv [ofR R.pi, z]
      (e1 := .mul (.const 1) (.mul (.add (.mul (.neg (.var 0)) (.var 1)) (.const 0)) (.add (.mul (.const 1) (.var 1)) (.const 0))))
      (e2 := .neg (.mul (.var 0) (.mul (.var 1) (.var 1)))) (fun v => by cering) (fun v => by cering))

def cmThIE := (th3Ent.affine (ofR R.pi * cI) (ofR (R.ofQ 0)) (norm_le_cxM _) zero_le_mq0).congrEl
  (G := fun z => ellTh3 (ofR R.pi * (cI * z))) fun z => ellTh3_congr (CE.eqv [ofR R.pi, z]
    (e1 := .add (.mul (.mul (.var 0) .ci) (.var 1)) (.const 0)) (e2 := .mul (.var 0) (.mul .ci (.var 1)))
    (fun v => by cering) (fun v => by cering))

/-- **`h` is entire.** -/
def cmHE := (cmGauE.mul cmThIE).congrEl (G := cmH) fun _ => eqv_refl _

theorem cm_exp3 {A B C D : Cx} (h : Eqv (A + (B + C)) D) : Eqv (exp A * (exp B * exp C)) (exp D) :=
  eqv_trans (mul_respects (eqv_refl _) (eqv_symm (exp_add _ _))) (eqv_trans (eqv_symm (exp_add _ _)) (exp_respects h))

/-- **`h(z + 1) = h(z)`.** -/
theorem cmH_1 (z : Cx) : Eqv (cmH (z + ofR (R.ofQ 1))) (cmH z) := by
  have hT : Eqv (ellTh3 (ofR R.pi * (cI * (z + ofR (R.ofQ 1)))))
      ((exp (ofR R.pi) * exp (-ofR (R.ofQ 2) * (cI * (ofR R.pi * (cI * z))))) * ellTh3 (ofR R.pi * (cI * z))) := by
    refine eqv_trans (ellTh3_congr (CE.eqv [ofR R.pi, z] (e1 := .mul (.var 0) (.mul .ci (.add (.var 1) (.const 1))))
      (e2 := .add (.mul (.var 0) (.mul .ci (.var 1))) (.mul .ci (.var 0))) (fun v => by cering) (fun v => by cering)))
      (eqv_trans (ellTh3_pI _) ?_)
    exact mul_respects (mul_respects cmQW_exp (exp_respects (mul_respects cm_ofZm2 (eqv_refl _)))) (eqv_refl _)
  refine eqv_trans (mul_respects (eqv_refl _) hT) ?_
  refine eqv_trans (CE.eqv [cmGau (z + ofR (R.ofQ 1)), exp (ofR R.pi), exp (-ofR (R.ofQ 2) * (cI * (ofR R.pi * (cI * z)))),
      ellTh3 (ofR R.pi * (cI * z))]
    (e1 := .mul (.var 0) (.mul (.mul (.var 1) (.var 2)) (.var 3)))
    (e2 := .mul (.mul (.var 0) (.mul (.var 1) (.var 2))) (.var 3)) (fun v => by cering) (fun v => by cering)) ?_
  refine mul_respects (cm_exp3 ?_) (eqv_refl _)
  exact CE.eqv [ofR R.pi, z]
    (e1 := .add (.neg (.mul (.var 0) (.mul (.add (.var 1) (.const 1)) (.add (.var 1) (.const 1)))))
      (.add (.var 0) (.mul (.neg (.const 2)) (.mul .ci (.mul (.var 0) (.mul .ci (.var 1)))))))
    (e2 := .neg (.mul (.var 0) (.mul (.var 1) (.var 1)))) (fun v => by cering) (fun v => by cering)

/-- **`h(z + i) = e^{π}e^{−2πiz}h(z)`.** -/
theorem cmH_i (z : Cx) : Eqv (cmH (z + cI)) (cmQW * (exp (euK (-1) * z) * cmH z)) := by
  have hT : Eqv (ellTh3 (ofR R.pi * (cI * (z + cI)))) (ellTh3 (ofR R.pi * (cI * z))) :=
    eqv_symm (eqv_trans (ellTh3_congr (CE.eqv [ofR R.pi, z] (e1 := .mul (.var 0) (.mul .ci (.var 1)))
      (e2 := .add (.mul (.var 0) (.mul .ci (.add (.var 1) .ci))) (.var 0)) (fun v => by cering) (fun v => by cering)))
      (ellTh3_pR _))
  have hG : Eqv (cmQW * (exp (euK (-1) * z) * cmGau z)) (cmGau (z + cI)) := by
    refine eqv_trans (mul_respects cmQW_exp (eqv_refl _)) (cm_exp3 ?_)
    refine eqv_trans (add_respects (eqv_refl _) (add_respects (mul_respects (mul_respects cm_c2pi cm_ofZm1) (eqv_refl _))
      (eqv_refl _))) ?_
    exact CE.eqv [ofR R.pi, z]
      (e1 := .add (.var 0) (.add (.mul (.mul (.mul (.const 2) (.mul .ci (.var 0))) (.neg (.const 1))) (.var 1))
        (.neg (.mul (.var 0) (.mul (.var 1) (.var 1))))))
      (e2 := .neg (.mul (.var 0) (.mul (.add (.var 1) .ci) (.add (.var 1) .ci)))) (fun v => by cering) (fun v => by cering)
  refine eqv_trans (mul_respects (eqv_symm hG) hT) ?_
  exact CE.eqv [cmQW, exp (euK (-1) * z), cmGau z, ellTh3 (ofR R.pi * (cI * z))]
    (e1 := .mul (.mul (.var 0) (.mul (.var 1) (.var 2))) (.var 3))
    (e2 := .mul (.var 0) (.mul (.var 1) (.mul (.var 2) (.var 3)))) (fun v => by cering) (fun v => by cering)

/-! ## `h = c·θ₃(π·)` -/

/-- **`c = ∫₀¹ h`.** -/
abbrev cmC : Cx := elCoef cmHE 0

/-- `G = h − cθ₃(π·)`. -/
abbrev cmG (z : Cx) : Cx := cmH z + -cmC * cmTh z

def cmGE := cmHE.addU (cmThE.cmulE (-cmC))

/-- Linearity of the constant coefficient (generic, so that the kernel never unfolds the constants). -/
theorem cm_coef_lin {FA FA' FB FB' : Cx → Cx} (EA : Ent FA FA') (EB : Ent FB FB') (c : Cx) :
    Eqv (elCoef (EA.addU (EB.cmulE c)) 0) (elCoef EA 0 + c * elCoef EB 0) := by
  have hA := el_hpU EA 0
  have hB := uci_cmul c (el_hpU EB 0)
  exact eqv_trans (int01_add hA hB (el_hpU (EA.addU (EB.cmulE c)) 0))
    (add_respects (eqv_refl _) (int01_cmul _ (el_hpU EB 0) hB))

theorem cmG_1 (z : Cx) : Eqv (cmG (z + ofR (R.ofQ 1))) (cmG z) :=
  add_respects (cmH_1 z) (mul_respects (eqv_refl _) (cmTh_1 z))

theorem cmG_i (z : Cx) : Eqv (cmG (z + cI)) (cmQW * (exp (euK (-1) * z) * cmG z)) := by
  refine eqv_trans (add_respects (cmH_i z) (mul_respects (eqv_refl _) (cmTh_i z))) ?_
  exact CE.eqv [cmQW, exp (euK (-1) * z), cmH z, cmC, cmTh z]
    (e1 := .add (.mul (.var 0) (.mul (.var 1) (.var 2))) (.mul (.neg (.var 3)) (.mul (.var 0) (.mul (.var 1) (.var 4)))))
    (e2 := .mul (.var 0) (.mul (.var 1) (.add (.var 2) (.mul (.neg (.var 3)) (.var 4))))) (fun v => by cering) (fun v => by cering)

theorem cmG_c0 : Eqv (elCoef cmGE 0) (ofR (R.ofQ 0)) := by
  refine eqv_trans (cm_coef_lin cmHE cmThE (-cmC)) (eqv_trans (add_respects (eqv_refl _)
    (mul_respects (eqv_refl _) cmTh_c0)) ?_)
  exact CE.eqv [cmC] (e1 := .add (.var 0) (.mul (.neg (.var 0)) (.const 1))) (e2 := .const 0)
    (fun v => by cering) (fun v => by cering)

/-- **`h(z) = c·θ₃(πz)`** for every `z`. -/
theorem cmH_eq (z : Cx) : Eqv (cmH z) (cmC * cmTh z) := by
  have u := eu_zero cmGE cmQW_inv cmG_1 cmG_i cmG_c0 z
  refine eqv_trans ?_ (eqv_trans (add_respects u (eqv_refl _)) (zero_add' _))
  exact CE.eqv [cmH z, cmC, cmTh z] (e1 := .var 0)
    (e2 := .add (.add (.var 0) (.mul (.neg (.var 1)) (.var 2))) (.mul (.var 1) (.var 2)))
    (fun v => by cering) (fun v => by cering)

/-! ## CM for `θ₃` and `θ₁` (lattice variable) -/

/-- The multiplier `g = c e^{πz²}`. -/
abbrev cmg (z : Cx) : Cx := cmC * exp (ofR R.pi * (z * z))

/-- **`θ₃(iπz) = c e^{πz²} θ₃(πz)`.** -/
theorem cm3_lat (z : Cx) : Eqv (ellTh3 (ofR R.pi * (cI * z))) (cmg z * cmTh z) := by
  have e : Eqv (exp (ofR R.pi * (z * z)) * cmGau z) (ofR (R.ofQ 1)) := exp_mul_exp_neg' _
  have a1 : Eqv (ellTh3 (ofR R.pi * (cI * z))) (exp (ofR R.pi * (z * z)) * cmH z) :=
    eqv_trans (eqv_symm (one_mul_eqv _)) (eqv_trans (mul_respects (eqv_symm e) (eqv_refl _))
      (CE.eqv [exp (ofR R.pi * (z * z)), cmGau z, ellTh3 (ofR R.pi * (cI * z))]
        (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2)) (e2 := .mul (.var 0) (.mul (.var 1) (.var 2)))
        (fun v => by cering) (fun v => by cering)))
  refine eqv_trans a1 (eqv_trans (mul_respects (eqv_refl _) (cmH_eq z)) ?_)
  exact CE.eqv [exp (ofR R.pi * (z * z)), cmC, cmTh z] (e1 := .mul (.var 0) (.mul (.var 1) (.var 2)))
    (e2 := .mul (.mul (.var 1) (.var 0)) (.var 2)) (fun v => by cering) (fun v => by cering)

/-- `π/2 = π·½`. -/
theorem cm_h : Eqv (ofR R.piHalf) (ofR R.pi * ofR (R.ofQ (invSucc 1))) :=
  eqv_trans (CE.eqv [ofR R.piHalf] (e1 := .var 0) (e2 := .mul (.add (.var 0) (.var 0)) (.const (invSucc 1)))
    (fun v => by cering) (fun v => by cering)) (mul_respects (eqv_symm (ofR_add _ _)) (eqv_refl _))

/-- The half period `v = (1 + i)/2` of the lattice. -/
abbrev cmV : Cx := ofR (R.ofQ (invSucc 1)) * (ofR (R.ofQ 1) + cI)

theorem cm_shiftV (y : Cx) : Eqv (ofR R.pi * (y + cmV)) ((ofR R.pi * y + ellHI) + ellHR) := by
  refine eqv_symm (eqv_trans (add_respects (add_respects (eqv_refl _) (mul_respects (eqv_refl _) cm_h)) cm_h) ?_)
  exact CE.eqv [ofR R.pi, y]
    (e1 := .add (.add (.mul (.var 0) (.var 1)) (.mul .ci (.mul (.var 0) (.const (invSucc 1))))) (.mul (.var 0) (.const (invSucc 1))))
    (e2 := .mul (.var 0) (.add (.var 1) (.mul (.const (invSucc 1)) (.add (.const 1) .ci))))
    (fun v => by cering) (fun v => by cering)

/-- **Solving the shifted relation for `θ₁(iπz)`** (the three exponential factors cancel). -/
theorem cm_solve {A B C D Q Q' c L R0 : Cx} (hq : Eqv (Q * Q') (ofR (R.ofQ 1)))
    (h : Eqv (exp A * (cI * ((Q * exp B) * L))) (c * (cI * ((Q * exp C) * R0))))
    (hD : Eqv (-A + (-B + C)) D) : Eqv L (c * (exp D * R0)) := by
  have hA := exp_mul_exp_neg' A
  have hB := exp_mul_exp_neg' B
  have a1 : Eqv L (((-cI) * (Q' * (exp (-A) * exp (-B)))) * (exp A * (cI * ((Q * exp B) * L)))) := by
    refine eqv_symm (eqv_trans (CE.eqv [Q, Q', exp A, exp (-A), exp B, exp (-B), L]
      (e1 := .mul (.mul (.neg .ci) (.mul (.var 1) (.mul (.var 3) (.var 5)))) (.mul (.var 2) (.mul .ci (.mul (.mul (.var 0) (.var 4)) (.var 6)))))
      (e2 := .mul (.mul (.var 0) (.var 1)) (.mul (.mul (.var 2) (.var 3)) (.mul (.mul (.var 4) (.var 5)) (.var 6))))
      (fun v => by cering) (fun v => by cering)) ?_)
    refine eqv_trans (mul_respects hq (mul_respects hA (mul_respects hB (eqv_refl _)))) ?_
    exact eqv_trans (one_mul_eqv _) (eqv_trans (one_mul_eqv _) (one_mul_eqv _))
  refine eqv_trans a1 (eqv_trans (mul_respects (eqv_refl _) h) ?_)
  refine eqv_trans (CE.eqv [Q, Q', exp (-A), exp (-B), exp C, c, R0]
    (e1 := .mul (.mul (.neg .ci) (.mul (.var 1) (.mul (.var 2) (.var 3)))) (.mul (.var 5) (.mul .ci (.mul (.mul (.var 0) (.var 4)) (.var 6)))))
    (e2 := .mul (.var 5) (.mul (.mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.mul (.var 3) (.var 4)))) (.var 6)))
    (fun v => by cering) (fun v => by cering)) ?_
  refine mul_respects (eqv_refl _) (mul_respects (eqv_trans (mul_respects hq (cm_exp3 hD)) (one_mul_eqv _)) (eqv_refl _))

theorem ellQ_inv : Eqv (ellQ * gq (R.ofQ (invSucc 3)) 1) (ofR (R.ofQ 1)) :=
  eqv_trans (gq_mul _ _ _) (eqv_trans (gq_congr _ (by decide)) (gq_zero _))

/-- **`θ₁(iπz) = i·c e^{πz²} θ₁(πz)`.** -/
theorem cm1_lat (z : Cx) : Eqv (ellTh1 (ofR R.pi * (cI * z))) (cI * (cmg z * ellTh1 (ofR R.pi * z))) := by
  -- `h(z + v) = c θ₃(π(z + v))`, both sides through the mixed half shift
  have hz := cmH_eq (z + cmV)
  have lhs : Eqv (ellTh3 (ofR R.pi * (cI * (z + cmV))))
      (cI * (ellE (ofR R.pi * (cI * z)) * ellTh1 (ofR R.pi * (cI * z)))) := by
    refine eqv_trans (eqv_symm (ellTh3_pR _)) (eqv_trans (ellTh3_congr ?_) (ellTh3_hRI _))
    refine eqv_trans ?_ (eqv_symm (add_respects (add_respects (eqv_refl _) (mul_respects (eqv_refl _) cm_h)) cm_h))
    exact CE.eqv [ofR R.pi, z]
      (e1 := .add (.mul (.var 0) (.mul .ci (.add (.var 1) (.mul (.const (invSucc 1)) (.add (.const 1) .ci))))) (.var 0))
      (e2 := .add (.add (.mul (.var 0) (.mul .ci (.var 1))) (.mul .ci (.mul (.var 0) (.const (invSucc 1))))) (.mul (.var 0) (.const (invSucc 1))))
      (fun v => by cering) (fun v => by cering)
  have rhs : Eqv (cmTh (z + cmV)) (cI * (ellE (ofR R.pi * z) * ellTh1 (ofR R.pi * z))) :=
    eqv_trans (ellTh3_congr (cm_shiftV z)) (ellTh3_hRI _)
  have h := eqv_trans (eqv_symm (mul_respects (eqv_refl _) lhs)) (eqv_trans hz (mul_respects (eqv_refl _) rhs))
  -- `E(y) = Q e^{−iy}`
  have eE : ∀ y, Eqv (ellE y) (ellQ * exp (-ofR (R.ofQ 1) * (cI * y))) := fun y =>
    mul_respects (eqv_refl _) (exp_respects (mul_respects cm_ofZm1 (eqv_refl _)))
  have h' := eqv_trans (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (mul_respects (eqv_symm (eE _)) (eqv_refl _))))
    (eqv_trans h (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (mul_respects (eE _) (eqv_refl _)))))
  refine eqv_trans (cm_solve ellQ_inv h' (D := ofR R.pi * (z * z) + ofZ 1 * (cI * ellHR)) ?_) ?_
  · refine eqv_trans ?_ (add_respects (eqv_refl _) (mul_respects (eqv_symm ofZ_one) (mul_respects (eqv_refl _) (eqv_symm cm_h))))
    exact CE.eqv [ofR R.pi, z]
      (e1 := .add (.neg (.neg (.mul (.var 0) (.mul (.add (.var 1) (.mul (.const (invSucc 1)) (.add (.const 1) .ci)))
          (.add (.var 1) (.mul (.const (invSucc 1)) (.add (.const 1) .ci)))))))
        (.add (.neg (.mul (.neg (.const 1)) (.mul .ci (.mul (.var 0) (.mul .ci (.var 1))))))
          (.mul (.neg (.const 1)) (.mul .ci (.mul (.var 0) (.var 1))))))
      (e2 := .add (.mul (.var 0) (.mul (.var 1) (.var 1))) (.mul (.const 1) (.mul .ci (.mul (.var 0) (.const (invSucc 1))))))
      (fun v => by cering) (fun v => by cering)
  · refine eqv_trans (mul_respects (eqv_refl _) (mul_respects (eqv_trans (exp_add _ _) (mul_respects (eqv_refl _) ell_2i_cI))
      (eqv_refl _))) ?_
    exact CE.eqv [cmC, exp (ofR R.pi * (z * z)), ellTh1 (ofR R.pi * z)]
      (e1 := .mul (.var 0) (.mul (.mul (.var 1) .ci) (.var 2))) (e2 := .mul .ci (.mul (.mul (.var 0) (.var 1)) (.var 2)))
      (fun v => by cering) (fun v => by cering)

/-! ## `EllCM` -/

/-- `1/π`. -/
abbrev cmPinv : R := R.inv R.pi R.piPB

theorem cm_pz (x : Cx) : Eqv (ofR R.pi * (ofR cmPinv * x)) x := by
  have e : Eqv (ofR R.pi * ofR cmPinv) (ofR (R.ofQ 1)) :=
    eqv_trans (eqv_symm (ofR_mul' _ _)) (ofR_respects (R.mul_inv R.pi R.piPB))
  refine eqv_trans (CE.eqv [ofR R.pi, ofR cmPinv, x] (e1 := .mul (.var 0) (.mul (.var 1) (.var 2)))
    (e2 := .mul (.mul (.var 0) (.var 1)) (.var 2)) (fun v => by cering) (fun v => by cering)) ?_
  exact eqv_trans (mul_respects e (eqv_refl _)) (one_mul_eqv _)

/-- **The CM transformation law at `τ = i`** (θ-side): `θ₁(ix) = i·g·θ₁(x)`, `θ₃(ix) = g·θ₃(x)` with
`g = c·e^{x²/π}`. -/
theorem ellCM : EllCM := by
  intro x
  have hz := cm_pz x
  have hi : Eqv (cI * x) (ofR R.pi * (cI * (ofR cmPinv * x))) :=
    eqv_trans (mul_respects (eqv_refl _) (eqv_symm hz)) (CE.eqv [ofR R.pi, ofR cmPinv * x]
      (e1 := .mul .ci (.mul (.var 0) (.var 1))) (e2 := .mul (.var 0) (.mul .ci (.var 1)))
      (fun v => by cering) (fun v => by cering))
  refine ⟨cmg (ofR cmPinv * x), ?_, ?_⟩
  · exact eqv_trans (ellTh1_congr hi) (eqv_trans (cm1_lat _)
      (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (ellTh1_congr hz))))
  · exact eqv_trans (ellTh3_congr hi) (eqv_trans (cm3_lat _) (mul_respects (eqv_refl _) (ellTh3_congr hz)))

/-! ## ID2, unconditionally -/

/-- **ID2, strong form** (unconditional): `XN(iz) = G·XN(z)` and `XD(iz) = −G·XD(z)`. -/
theorem ellX_ID2_uncond (z : Cx) :
    ∃ G : Cx, Eqv (ellXN (cI * z)) (G * ellXN z) ∧ Eqv (ellXD (cI * z)) (-(G * ellXD z)) :=
  ellX_ID2 ellCM z

/-- **ID2, multiplied** (unconditional): `XN(iz)·XD(z) = −XN(z)·XD(iz)`, i.e. `X(iz) = −X(z)`. -/
theorem ellX_ID2m_uncond (z : Cx) :
    Eqv (ellXN (cI * z) * ellXD z) (-(ellXN z * ellXD (cI * z))) :=
  ellX_ID2m ellCM z

/-- **ID2, value form** (unconditional). -/
theorem ellX_ID2v_uncond {z x y d : Cx} (hx : Eqv (ellXN z) (x * ellXD z))
    (hy : Eqv (ellXN (cI * z)) (y * ellXD (cI * z))) (hd : Eqv (ellXD (cI * z) * d) (ofR (R.ofQ 1))) :
    Eqv y (-x) :=
  ellX_ID2v ellCM hx hy hd

end Cx

end TDLean.Constructive
