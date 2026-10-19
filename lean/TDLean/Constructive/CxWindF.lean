/-
  TDLean.Constructive.CxWindF -- **the winding number of a function** along the boundary of a
  rectangle, toward Rouché's theorem.

  * `Cx.HoloR r F F'`: `F` with derivative `F'` on `r`, both uniformly continuous and bounded there;
  * the total integrand `F'(z) · kern₀(F(z))` (`Cx.wF`), equal to `F'/F` wherever `|F| ≥ 1/m`, and
    uniformly continuous on `r` even when `F` has zeros inside (`Cx.HoloR.ucs`);
  * **integrality from the boundary alone**: if `|F| ≥ 1/(c+1)` on `∂r` (`Cx.BdLowF`), then
    `∮_{∂r} F'/F = 2πin` (`Cx.windI_int`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxRootSep

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- **A function with a derivative on `r`**, both uniformly continuous and bounded there. -/
structure HoloR (r : Rct) (F F' : Cx → Cx) where
  ωd : Nat → Nat
  ωF : Nat → Nat
  ωF' : Nat → Nat
  B : Nat
  B' : Nat
  der : HasDerivOnD r.In (fun z _ => F z) (fun z _ => F' z) ωd
  uF : UCS r.In F ωF
  uF' : UCS r.In F' ωF'
  bF : ∀ z, r.In z → R.Le (norm (F z)) (R.ofQ (mq B))
  bF' : ∀ z, r.In z → R.Le (norm (F' z)) (R.ofQ (mq B'))
  eF : ∀ {a b : Cx}, Eqv a b → Eqv (F a) (F b)
  eF' : ∀ {a b : Cx}, Eqv a b → Eqv (F' a) (F' b)

/-- The total integrand `F' · kern₀(F)`. -/
abbrev wF (F F' : Cx → Cx) (m : Nat) (z : Cx) : Cx := F' z * kern 0 0 m (F z)

theorem pbox_of_norm {u : Cx} {B : Nat} (h : R.Le (norm u) (R.ofQ (mq B))) : PBox 0 0 B u :=
  ⟨R.le_trans (R.le_of_eqv (R.abs_respects (RE.eqv [u.re] (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0)
      fun v => by qringc))) (R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv [R.abs u.re] (e1 := .var 0)
        (e2 := .add (.var 0) (.const 0)) fun v => by qr2)) (R.add_le_add (R.le_refl _) (R.abs_nonneg _))) h),
   R.le_trans (R.le_of_eqv (R.abs_respects (RE.eqv [u.im] (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0)
      fun v => by qringc))) (R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv [R.abs u.im] (e1 := .var 0)
        (e2 := .add (.const 0) (.var 0)) fun v => by qr2)) (R.add_le_add (R.abs_nonneg _) (R.le_refl _))) h)⟩

theorem ucs_kernF {D : Cx → Prop} {F : Cx → Cx} {ωF : Nat → Nat} (hF : UCS D F ωF) {B : Nat}
    (hb : ∀ z, D z → R.Le (norm (F z)) (R.ofQ (mq B))) (m : Nat) :
    UCS D (fun z => kern 0 0 m (F z)) (fun k => ωF (kL m B * (k + 1))) :=
  fun k z w hz hw h => kern_ucs 0 0 m B k _ _ (pbox_of_norm (hb z hz)) (pbox_of_norm (hb w hw)) (hF _ z w hz hw h)

/-- The integrand is uniformly continuous on `r`, the modulus as data. -/
def HoloR.ucs {r : Rct} {F F' : Cx → Cx} (h : HoloR r F F') (m : Nat) : {ω : Nat → Nat // UCS r.In (wF F F' m) ω} :=
  ⟨_, ucs_mul h.uF' (ucs_kernF h.uF h.bF m) h.bF' (fun z hz => kern_bd_box (pbox_of_norm (h.bF z hz)))⟩

/-- **`∮_{∂r} F'/F`**, with the total integrand. -/
abbrev windI {r : Rct} {F F' : Cx → Cx} (h : HoloR r F F') (m : Nat) {M : Nat} (hM : r.Bd M) : Cx :=
  rint (wF F F' m) r (h.ucs m).2 hM

/-- `|F| ≥ 1/(c+1)` on the four sides. -/
abbrev BdLowF (r : Rct) (F : Cx → Cx) (c : Nat) : Prop :=
  ∀ t : R, R.Le (R.ofQ (invSucc c)) (norm (F (hp r.y1 r.x1 r.x2 t))) ∧
    R.Le (R.ofQ (invSucc c)) (norm (F (hp r.y2 r.x1 r.x2 t))) ∧
    R.Le (R.ofQ (invSucc c)) (norm (F (vp r.x1 r.y1 r.y2 t))) ∧
    R.Le (R.ofQ (invSucc c)) (norm (F (vp r.x2 r.y1 r.y2 t)))

/-- `kern₀(u) = 1/u` where `|u| ≥ 1/(c+1)`, for `m ≥ 4c + 4`. -/
theorem kern0_inv {u : Cx} {c E' : Nat} (hE : 2 * (2 * c + 1) + 1 ≤ E') (h : R.Le (R.ofQ (invSucc c)) (norm u)) :
    Eqv (kern 0 0 (E' + 1) u) (inv u ⟨c, h⟩) :=
  eqv_trans (kern_eq_inv (far_dsq hE (far_of_norm h)) ⟨c, R.le_trans h (R.le_of_eqv (norm_respects (eqv_symm (wsub0 u))))⟩)
    (inv_resp (wsub0 u) _ _)

section W
variable {r : Rct} {F F' : Cx → Cx} (h : HoloR r F F') {c E' M : Nat} (hE : 2 * (2 * c + 1) + 1 ≤ E')
  (hM : r.Bd M) (hM1 : 1 ≤ M)
include hE hM1

theorem wfside_h {y : Q} (h1 : Q.Le r.y1 y) (h2 : Q.Le y r.y2)
    (hlow : ∀ t, R.Le (R.ofQ (invSucc c)) (norm (F (hp y r.x1 r.x2 t)))) :
    Eqv (exp (intI (fun t => wF F F' (E' + 1) (hp y r.x1 r.x2 t)) (hp_uci (h.ucs (E' + 1)).2 h1 h2 M) hM.x1 hM.x2) *
      F (hp y r.x1 r.x2 (R.ofQ r.x1))) (F (hp y r.x1 r.x2 (R.ofQ r.x2))) := by
  have hk : ∀ t, Eqv (wF F F' (E' + 1) (hp y r.x1 r.x2 t)) (F' (hp y r.x1 r.x2 t) * inv (F (hp y r.x1 r.x2 t)) ⟨c, hlow t⟩) :=
    fun t => mul_respects (eqv_refl _) (kern0_inv hE (hlow t))
  have e := exp_logderiv (γ := fun t => F (hp y r.x1 r.x2 t)) (γ' := fun t => F' (hp y r.x1 r.x2 t)) (c := c)
    (B := h.B) (B' := h.B') (hp_derivI h.der h.eF h1 h2) (fun _ _ e => h.eF (hp_resp y r.x1 r.x2 e)) hlow
    (fun t => h.bF _ (hp_in r h1 h2 t)) (fun t => h.bF' _ (hp_in r h1 h2 t))
    (uci_congr (hp_uci (h.ucs (E' + 1)).2 h1 h2 M) hk)
    (fun a b e => mul_respects (h.eF' (hp_resp y r.x1 r.x2 e)) (inv_resp (h.eF (hp_resp y r.x1 r.x2 e)) _ _))
    r.hx hM.x1 hM.x2 hM1
  exact eqv_trans (mul_respects (exp_respects (intI_congr _ _ _ _ _ _ hk)) (eqv_refl _)) e

theorem wfside_v {x : Q} (h1 : Q.Le r.x1 x) (h2 : Q.Le x r.x2)
    (hlow : ∀ t, R.Le (R.ofQ (invSucc c)) (norm (F (vp x r.y1 r.y2 t)))) :
    Eqv (exp (intI (fun t => wF F F' (E' + 1) (vp x r.y1 r.y2 t) * cI) (vp_uci (h.ucs (E' + 1)).2 h1 h2 M) hM.y1 hM.y2) *
      F (vp x r.y1 r.y2 (R.ofQ r.y1))) (F (vp x r.y1 r.y2 (R.ofQ r.y2))) := by
  have hk : ∀ t, Eqv (wF F F' (E' + 1) (vp x r.y1 r.y2 t) * cI)
      ((F' (vp x r.y1 r.y2 t) * cI) * inv (F (vp x r.y1 r.y2 t)) ⟨c, hlow t⟩) :=
    fun t => eqv_trans (mul_respects (mul_respects (eqv_refl _) (kern0_inv hE (hlow t))) (eqv_refl _)) (ci_alg _ _)
  have e := exp_logderiv (γ := fun t => F (vp x r.y1 r.y2 t)) (γ' := fun t => F' (vp x r.y1 r.y2 t) * cI) (c := c)
    (B := h.B) (B' := h.B') (vp_derivI h.der h.eF h1 h2) (fun _ _ e => h.eF (vp_resp x r.y1 r.y2 e)) hlow
    (fun t => h.bF _ (vp_in r h1 h2 t)) (fun t => R.le_trans (norm_mul_cI _) (h.bF' _ (vp_in r h1 h2 t)))
    (uci_congr (vp_uci (h.ucs (E' + 1)).2 h1 h2 M) hk)
    (fun a b e => mul_respects (mul_respects (h.eF' (vp_resp x r.y1 r.y2 e)) (eqv_refl cI))
      (inv_resp (h.eF (vp_resp x r.y1 r.y2 e)) _ _))
    r.hy hM.y1 hM.y2 hM1
  exact eqv_trans (mul_respects (exp_respects (intI_congr _ _ _ _ _ _ hk)) (eqv_refl _)) e

/-- **Integrality**: `∮_{∂r} F'/F = 2πin` when `|F| ≥ 1/(c+1)` on `∂r` -- zeros inside allowed. -/
theorem windI_int (hlow : BdLowF r F c) : ∃ n : Int, Eqv (windI h (E' + 1) hM) (c2pi * ofR (R.ofQ (ofInt n))) := by
  have lx := Q.le_of_lt r.hx
  have ly := Q.le_of_lt r.hy
  have Sb := wfside_h h hE hM hM1 (Q.le_refl r.y1) ly fun t => (hlow t).1
  have St := wfside_h h hE hM hM1 ly (Q.le_refl r.y2) fun t => (hlow t).2.1
  have Sr := wfside_v h hE hM hM1 lx (Q.le_refl r.x2) fun t => (hlow t).2.2.2
  have Sl := wfside_v h hE hM hM1 (Q.le_refl r.x1) lx fun t => (hlow t).2.2.1
  have c21 := h.eF (corner r lx (Q.le_refl _) (Q.le_refl _) ly)
  have c22 := h.eF (corner r lx (Q.le_refl _) ly (Q.le_refl _))
  have c11 := h.eF (corner r (Q.le_refl _) lx (Q.le_refl _) ly)
  have c12 := h.eF (corner r (Q.le_refl _) lx ly (Q.le_refl _))
  have T := tele4 Sb (eqv_trans (mul_respects (eqv_refl _) c21) Sr) (eqv_trans St c22)
    (eqv_trans (mul_respects (eqv_refl _) c11) (eqv_trans Sl (eqv_symm c12)))
  exact exp_one_int (cancel_apart ⟨c, (hlow _).1⟩ T)

end W

end Cx

end TDLean.Constructive
