/-
  TDLean.Millennium.BSDeMellin3 -- **the completed `L`-function at a general scale is entire and satisfies
  `Λ(2 − s) = ε Λ(s)`** (choice-free continuation, part 3): `BSDpMellin3` with the scale `log p` replaced by a
  `ScaleE` `ℓ` (`BSDeMellin1`):
  * **`mellinPE`**: on `Re w ≥ 3 + 1/(j+1)`, `∫_ℝ e^{wu} Ψ(u) du = e^{wℓ} β^{−w} Γ(w) Σ cₙ n^{−w}`;
  * **`ThetaFEPE sc ε c hc`**: `Φ(−u − ℓ) = ε e^{2u} Φ(u − ℓ)` (a hypothesis here), and **`foldPE`**;
  * **`LamPE sc ε c hc w = I(w) + ε I(2 − w)`**: **`LamP_holoE`**, **`LamP_symmE`**, **`LamP_eqE`**:
    `Λ(w) = e^{−w(lB − ℓ)} Γ(w) Σ cₙ n^{−w}` on `Re w ≥ 3 + 1/(j+1)` under `ThetaFEPE`;
  * **`LamP_continuationE`**: the three bundled.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDeMellin2

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q

set_option linter.unusedSimpArgs false

section LP

variable (sc : ScaleE) (c : Nat → Int) {B : Nat} (hc : CBd c B)

/-! ## The Mellin transform of `Ψ` -/

/-- The integrand `e^{wu} Ψ(u)`, as `e^{w log sc} Σ_m c(m+1) e^{w(u − log sc) − β(m+1)e^{u − log sc}}`. -/
abbrev FPE {j S : Nat} {w : Cx} (hσ : SigB j w) (hS : R.Le (norm w) (R.ofQ (mq S))) (u : R) : Cx :=
  exp (w * ofR (sc.ℓ)) * tsumF (thBc c w) (thBc_tpb hc hσ hS) (u + -sc.ℓ)

theorem FP_locucE {j S : Nat} {w : Cx} (hσ : SigB j w) (hS : R.Le (norm w) (R.ofQ (mq S))) :
    LocUC (FPE sc c hc hσ hS) (fun A k => ωS (thBcω c w) (dμ (2 * B * tbK j S) 0 (3 * (cxM (exp (w * ofR (sc.ℓ)))
      * (k + 1)) + 2)) (A + 2 ^ sc.J) (3 * (cxM (exp (w * ofR (sc.ℓ))) * (k + 1)) + 2)) := by
  have h := locuc_cmul (exp (w * ofR (sc.ℓ)))
    (locuc_shift (locuc_tsum (fun m => thBc_locuc c w m) (thBc_tpb hc hσ hS)) (sc.absn))
  exact fun A k x y hx hy hxy => h A k x y hx hy hxy

theorem FP_tdecayE {j S : Nat} {w : Cx} (hσ : SigB j w) (hS : R.Le (norm w) (R.ofQ (mq S))) :
    TDecay (FPE sc c hc hσ hS)
      (cxM (exp (w * ofR (sc.ℓ))) * (2 * B * tbK j S * (0 + 2) * ((2 ^ sc.J + 1) * (2 ^ sc.J + 1)))) :=
  tdecay_cmul _ (decay_shiftC (tdecay_tsum (thBc_tpb hc hσ hS)) (sc.absn))

/-- **The Mellin transform of `Ψ`**: `∫_ℝ e^{wu} Ψ(u) du = e^{w log sc} β^{−w} Γ(w) Σ cₙ n^{−w}`. -/
theorem mellinPE {j S : Nat} {w : Cx} (hσ : SigB j w) (hS : R.Le (norm w) (R.ofQ (mq S))) :
    Eqv (LInt (FPE sc c hc hσ hS) (FP_locucE sc c hc hσ hS) (FP_tdecayE sc c hc hσ hS))
      (exp (w * ofR (sc.ℓ)) * ((exp (-(w * ofR lB)) * Gam 1 S w (zstripB hσ) hS) * LB c hc hσ)) := by
  have hP := thBc_tpb hc hσ hS
  have hU := locuc_tsum (fun m => thBc_locuc c w m) hP
  have hD := tdecay_tsum hP
  have hU1 := locuc_shift hU (sc.absn)
  have hD1 := decay_shiftC hD (sc.absn)
  exact eqv_trans (LInt_cmul _ hU1 hD1 _ _) (mul_respects (eqv_refl _) (eqv_trans
    (LInt_shiftNeg hU hD (sc.h0) (sc.hJ) hU1 hD1) (mellinB hc hσ hS)))

theorem lP_algE (w : Cx) : Eqv (exp (-(w * ofR (lB + -sc.ℓ)))) (exp (w * ofR (sc.ℓ)) * exp (-(w * ofR lB))) :=
  eqv_trans (exp_respects (eqv_trans (neg_respects (mul_respects (eqv_refl _) (eqv_trans (ofR_add' _ _)
    (add_respects (eqv_refl _) (ofR_neg_eqv _)))))
    (CE.eqv [w, ofR lB, ofR (sc.ℓ)] (e1 := .neg (.mul (.var 0) (.add (.var 1) (.neg (.var 2)))))
      (e2 := .add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 0) (.var 1)))) (fun v => by cering)
      (fun v => by cering)))) (exp_add _ _)

end LP

/-! ## The fold, with root number `ε = ±1` -/

theorem shPb_algE (w : Cx) (L u : R) : Eqv (w * ofR L + w * ofR (u + -L)) (w * ofR u) :=
  eqv_trans (add_respects (eqv_refl _) (mul_respects (eqv_refl _) (eqv_trans (ofR_add' _ _)
    (add_respects (eqv_refl _) (ofR_neg_eqv _)))))
    (CE.eqv [w, ofR L, ofR u]
      (e1 := .add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.add (.var 2) (.neg (.var 1)))))
      (e2 := .mul (.var 0) (.var 2)) (fun v => by cering) (fun v => by cering))

theorem foldP_algE (w : Cx) (u L : R) :
    Eqv (w * ofR L + w * ofR (-u + -L) + ofR (R.ofQ (mq 2) * u)) ((two + -w) * ofR u) :=
  ⟨RE.eqv [w.re, w.im, u, L]
      (e1 := .add (.add (.add (.mul (.var 0) (.var 3)) (.neg (.mul (.var 1) (.const 0))))
        (.add (.mul (.var 0) (.add (.neg (.var 2)) (.neg (.var 3)))) (.neg (.mul (.var 1) (.const 0)))))
        (.mul (.const (mq 2)) (.var 2)))
      (e2 := .add (.mul (.add (.const (mq 2)) (.neg (.var 0))) (.var 2))
        (.neg (.mul (.add (.const 0) (.neg (.var 1))) (.const 0)))) fun v => by qrv,
   RE.eqv [w.re, w.im, u, L]
      (e1 := .add (.add (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.var 3)))
        (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.add (.neg (.var 2)) (.neg (.var 3))))))
        (.const 0))
      (e2 := .add (.mul (.add (.const (mq 2)) (.neg (.var 0))) (.const 0))
        (.mul (.add (.const 0) (.neg (.var 1))) (.var 2))) fun v => by qrv⟩

theorem foldP_rearrE (a b e d P : Cx) : Eqv (a * (b * (e * (d * P)))) (e * ((a * b * d) * P)) :=
  CE.eqv [a, b, e, d, P] (e1 := .mul (.var 0) (.mul (.var 1) (.mul (.var 2) (.mul (.var 3) (.var 4)))))
    (e2 := .mul (.var 2) (.mul (.mul (.mul (.var 0) (.var 1)) (.var 3)) (.var 4))) (fun v => by cering)
    (fun v => by cering)

section LPe

variable (sc : ScaleE) (ε : Int) (c : Nat → Int) {B : Nat} (hc : CBd c B)

/-- **The theta transformation with root number `ε`**, as a hypothesis: `Ψ(−u) = ε e^{2u} Ψ(u)`,
  `Ψ(u) = Φ(u − log sc)`. -/
abbrev ThetaFEPE : Prop :=
  ∀ u : R, Eqv (Phi c hc (-u + -sc.ℓ))
    (ofZ ε * (exp (ofR (R.ofQ (mq 2) * u)) * Phi c hc (u + -sc.ℓ)))

/-- **The fold**: under `Ψ(−u) = ε e^{2u}Ψ(u)`, for `Re w ≥ 3 + 1/(j+1)`,
  `∫_ℝ e^{wu} Ψ(u) du = I(w) + ε I(2 − w)`. -/
theorem foldPE (hΨ : ThetaFEPE sc ε c hc) {j S S' S'' : Nat} {w : Cx} (hσ : SigB j w)
    (hS : R.Le (norm w) (R.ofQ (mq S)))
    (hS' : R.Le (norm w) (R.ofQ (mq S'))) (hS'' : R.Le (norm (two + -w)) (R.ofQ (mq S''))) :
    Eqv (LInt (FPE sc c hc hσ hS) (FP_locucE sc c hc hσ hS) (FP_tdecayE sc c hc hσ hS))
      (IvPE sc c hc w hS' + ofZ ε * IvPE sc c hc (two + -w) hS'') := by
  have hP := thBc_tpb hc hσ hS
  unfold LInt
  refine add_respects (HInt_congr_nonneg _ _ _ _ fun u hu => ?_) (eqv_trans (HInt_congr_nonneg _ _
    (locuc_cmul (ofZ ε) (HvP_locucE sc c hc (two + -w) hS''))
    (rdecay_cmul' (ofZ ε) (HvP_rdecayE sc c hc (two + -w) hS'')) fun u hu => ?_)
    (HInt_cmul _ _ _ _ _))
  · refine eqv_trans (mul_respects (eqv_refl _) (tsumF_splitB hc hP (u + -sc.ℓ))) ?_
    refine eqv_trans (eqv_symm (mul_assoc _ _ _)) (eqv_trans (mul_respects (eqv_trans
      (eqv_symm (exp_add _ _)) (exp_respects (shPb_algE w (sc.ℓ) u))) (eqv_refl _)) ?_)
    exact eqv_symm (HvP_splitE sc hc w hS' hu)
  · refine eqv_trans (mul_respects (eqv_refl _) (tsumF_splitB hc hP (-u + -sc.ℓ))) ?_
    refine eqv_trans (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (hΨ u))) ?_
    refine eqv_trans (foldP_rearrE _ _ _ _ _) (mul_respects (eqv_refl _) ?_)
    refine eqv_trans (mul_respects (eqv_trans (mul_respects (eqv_symm (exp_add _ _)) (eqv_refl _))
      (eqv_trans (eqv_symm (exp_add _ _)) (exp_respects (foldP_algE w u (sc.ℓ))))) (eqv_refl _)) ?_
    exact eqv_symm (HvP_splitE sc hc (two + -w) hS'' hu)

/-! ## The completed `L`-function -/

/-- **`Λ(w) = I(w) + ε I(2 − w)`**, defined for every `w`. -/
def LamPE (w : Cx) : Cx := IvCPE sc c hc w + ofZ ε * IvCPE sc c hc (two + -w)

/-- **`Λ` is entire**: holomorphic on every disk `‖w‖ ≤ S`. -/
theorem LamP_holoE (S : Nat) : HoloOn (Ball S) (fun w _ => LamPE sc ε c hc w) :=
  holo_congr (holo_add (IvCP_holoE sc c hc S) (holo_mul (holo_const (ofZ ε) (norm_le_cxM _))
    (IvCP_refl_holoE sc c hc S))) fun _ _ => eqv_refl _

/-- **The functional equation `Λ(2 − w) = ε Λ(w)`** (root number `ε`, `ε² = 1`). -/
theorem LamP_symmE (hε : ε * ε = 1) (w : Cx) : Eqv (LamPE sc ε c hc (two + -w)) (ofZ ε * LamPE sc ε c hc w) := by
  have hEE : Eqv (ofZ ε * ofZ ε) (ofZ 1) := by
    refine eqv_trans (eqv_symm (ofZ_mul _ _)) ?_
    rw [hε]; exact eqv_refl _
  unfold LamPE
  refine eqv_trans (add_respects (eqv_refl _) (mul_respects (eqv_refl _) (IvCP_respectsE sc c hc (two_inv w)))) ?_
  generalize IvCPE sc c hc w = X
  generalize IvCPE sc c hc (two + -w) = Y
  refine eqv_trans ?_ (eqv_symm (CE.eqv [ofZ ε, X, Y] (e1 := .mul (.var 0) (.add (.var 1) (.mul (.var 0) (.var 2))))
    (e2 := .add (.mul (.var 0) (.var 1)) (.mul (.mul (.var 0) (.var 0)) (.var 2))) (fun v => by cering)
    (fun v => by cering)))
  refine eqv_trans ?_ (add_respects (eqv_refl _) (mul_respects (eqv_symm hEE) (eqv_refl _)))
  exact CE.eqv [ofZ ε, X, Y] (e1 := .add (.var 2) (.mul (.var 0) (.var 1)))
    (e2 := .add (.mul (.var 0) (.var 1)) (.mul (.const 1) (.var 2))) (fun v => by cering) (fun v => by cering)

/-- **`Λ` is the completed `L`-function on `Re w ≥ 3 + 1/(j+1)`**, given the theta transformation with root
  number `ε`: `Λ(w) = (√(32p²)/2π)^w Γ(w) Σ_{n≥1} cₙ n^{−w}`, `(√(32p²)/2π)^w = e^{−w(lB − log sc)}`. -/
theorem LamP_eqE (hΨ : ThetaFEPE sc ε c hc) {j S : Nat} {w : Cx} (hσ : SigB j w)
    (hS : R.Le (norm w) (R.ofQ (mq S))) :
    Eqv (LamPE sc ε c hc w)
      ((exp (-(w * ofR (lB + -sc.ℓ))) * Gam 1 S w (zstripB hσ) hS) * LB c hc hσ) := by
  refine eqv_trans (eqv_symm (foldPE sc ε c hc hΨ hσ hS (norm_le_cxM w) (norm_le_cxM (two + -w))))
    (eqv_trans (mellinPE sc c hc hσ hS) ?_)
  refine eqv_trans ?_ (mul_respects (mul_respects (eqv_symm (lP_algE sc w)) (eqv_refl _)) (eqv_refl _))
  exact CE.eqv [exp (w * ofR (sc.ℓ)), exp (-(w * ofR lB)), Gam 1 S w (zstripB hσ) hS, LB c hc hσ]
    (e1 := .mul (.var 0) (.mul (.mul (.var 1) (.var 2)) (.var 3)))
    (e2 := .mul (.mul (.mul (.var 0) (.var 1)) (.var 2)) (.var 3)) (fun v => by cering) (fun v => by cering)

/-- **The entire continuation and the functional equation, root number `ε`**: given
  `Ψ(−u) = ε e^{2u}Ψ(u)` for `Ψ(u) = Σ cₙ e^{−2πn eᵘ/√(32p²)}`, `Λ(w) = I(w) + ε I(2 − w)` is holomorphic on every
  disk, `Λ(2 − w) = ε Λ(w)`, and `Λ(w) = (√(32p²)/2π)^w Γ(w) Σ cₙ n^{−w}` on `Re w ≥ 3 + 1/(j+1)`. -/
theorem LamP_continuationE (hε : ε * ε = 1) (hΨ : ThetaFEPE sc ε c hc) :
    (∀ S : Nat, HoloOn (Ball S) (fun w _ => LamPE sc ε c hc w)) ∧
    (∀ w : Cx, Eqv (LamPE sc ε c hc (two + -w)) (ofZ ε * LamPE sc ε c hc w)) ∧
    ∀ {j S : Nat} {w : Cx} (hσ : SigB j w) (hS : R.Le (norm w) (R.ofQ (mq S))),
      Eqv (LamPE sc ε c hc w)
        ((exp (-(w * ofR (lB + -sc.ℓ))) * Gam 1 S w (zstripB hσ) hS) * LB c hc hσ) :=
  ⟨LamP_holoE sc ε c hc, LamP_symmE sc ε c hc hε, fun hσ hS => LamP_eqE sc ε c hc hΨ hσ hS⟩

end LPe

end TDLean.Millennium.BSD.MCx
