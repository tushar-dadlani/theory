/-
  TDLean.Millennium.BSDpMellin3 -- **BSD for `E_p : y² = x³ − p²x` (conductor `32p²`), root number `ε = ±1`: the
  completed `L`-function is entire and satisfies `Λ(2 − s) = ε Λ(s)`** (choice-free continuation, part 3), uniform
  in `p`.

  Generic in an integer table `c` with `|c(m+1)| ≤ B(m+1)` (`CBd`), with `Ψ(u) = Φ(u − log p)
  = Σ_{n≥1} cₙ e^{−2πn eᵘ/√(32p²)}` (`PsiP`, `BSDpMellin1`) and `I(v) = ∫_0^∞ e^{vu} Ψ(u) du` (`IvCP`,
  holomorphic on every disk, `BSDpMellin2`):
  * **`mellinP`**: on `Re w ≥ 3 + 1/(j+1)`, `∫_ℝ e^{wu} Ψ(u) du = e^{w log p} β^{−w} Γ(w) Σ cₙ n^{−w}`
    (`LInt_shiftNeg` moves `∫_ℝ` by `log p`, then `mellinB`);
  * **`foldP`**: if `Ψ(−u) = ε e^{2u} Ψ(u)` (`ThetaFEP p ε c hc`, a hypothesis here: the theta transformation with
    root number `ε`), then `∫_ℝ e^{wu} Ψ(u) du = I(w) + ε I(2 − w)`;
  * **`LamP p ε c hc w = I(w) + ε I(2 − w)`**: **`LamP_holo`** (entire, no hypothesis), **`LamP_symm`**
    (`Λ(2 − w) = ε Λ(w)` when `ε² = 1`, from the definition), and **`LamP_eq`**: under `ThetaFEP`,
    `Λ(w) = (√(32p²)/2π)^w Γ(w) Σ cₙ n^{−w}` on `Re w ≥ 3 + 1/(j+1)`, where `(√(32p²)/2π)^w = e^{−w(lB − log p)}`;
  * **`LamP_continuation`**: the three bundled.
  Nothing about zeros.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDpMellin2

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q

set_option linter.unusedSimpArgs false

section LP

variable (p : Nat) (c : Nat → Int) {B : Nat} (hc : CBd c B)

/-! ## The Mellin transform of `Ψ` -/

/-- The integrand `e^{wu} Ψ(u)`, as `e^{w log p} Σ_m c(m+1) e^{w(u − log p) − β(m+1)e^{u − log p}}`. -/
abbrev FP {j S : Nat} {w : Cx} (hσ : SigB j w) (hS : R.Le (norm w) (R.ofQ (mq S))) (u : R) : Cx :=
  exp (w * ofR (R.lnat (p - 1))) * tsumF (thBc c w) (thBc_tpb hc hσ hS) (u + -R.lnat (p - 1))

theorem FP_locuc {j S : Nat} {w : Cx} (hσ : SigB j w) (hS : R.Le (norm w) (R.ofQ (mq S))) :
    LocUC (FP p c hc hσ hS) (fun A k => ωS (thBcω c w) (dμ (2 * B * tbK j S) 0 (3 * (cxM (exp (w * ofR (R.lnat (p - 1))))
      * (k + 1)) + 2)) (A + 2 ^ (p - 1)) (3 * (cxM (exp (w * ofR (R.lnat (p - 1)))) * (k + 1)) + 2)) := by
  have h := locuc_cmul (exp (w * ofR (R.lnat (p - 1))))
    (locuc_shift (locuc_tsum (fun m => thBc_locuc c w m) (thBc_tpb hc hσ hS)) (lnat_abs_neg (p - 1)))
  exact fun A k x y hx hy hxy => h A k x y hx hy hxy

theorem FP_tdecay {j S : Nat} {w : Cx} (hσ : SigB j w) (hS : R.Le (norm w) (R.ofQ (mq S))) :
    TDecay (FP p c hc hσ hS)
      (cxM (exp (w * ofR (R.lnat (p - 1)))) * (2 * B * tbK j S * (0 + 2) * ((2 ^ (p - 1) + 1) * (2 ^ (p - 1) + 1)))) :=
  tdecay_cmul _ (decay_shiftC (tdecay_tsum (thBc_tpb hc hσ hS)) (lnat_abs_neg (p - 1)))

/-- **The Mellin transform of `Ψ`**: `∫_ℝ e^{wu} Ψ(u) du = e^{w log p} β^{−w} Γ(w) Σ cₙ n^{−w}`. -/
theorem mellinP {j S : Nat} {w : Cx} (hσ : SigB j w) (hS : R.Le (norm w) (R.ofQ (mq S))) :
    Eqv (LInt (FP p c hc hσ hS) (FP_locuc p c hc hσ hS) (FP_tdecay p c hc hσ hS))
      (exp (w * ofR (R.lnat (p - 1))) * ((exp (-(w * ofR lB)) * Gam 1 S w (zstripB hσ) hS) * LB c hc hσ)) := by
  have hP := thBc_tpb hc hσ hS
  have hU := locuc_tsum (fun m => thBc_locuc c w m) hP
  have hD := tdecay_tsum hP
  have hU1 := locuc_shift hU (lnat_abs_neg (p - 1))
  have hD1 := decay_shiftC hD (lnat_abs_neg (p - 1))
  exact eqv_trans (LInt_cmul _ hU1 hD1 _ _) (mul_respects (eqv_refl _) (eqv_trans
    (LInt_shiftNeg hU hD (R.lnat_nonneg (p - 1)) (lnat_le_pow (p - 1)) hU1 hD1) (mellinB hc hσ hS)))

theorem lP_alg (w : Cx) : Eqv (exp (-(w * ofR (lB + -R.lnat (p - 1))))) (exp (w * ofR (R.lnat (p - 1))) * exp (-(w * ofR lB))) :=
  eqv_trans (exp_respects (eqv_trans (neg_respects (mul_respects (eqv_refl _) (eqv_trans (ofR_add' _ _)
    (add_respects (eqv_refl _) (ofR_neg_eqv _)))))
    (CE.eqv [w, ofR lB, ofR (R.lnat (p - 1))] (e1 := .neg (.mul (.var 0) (.add (.var 1) (.neg (.var 2)))))
      (e2 := .add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 0) (.var 1)))) (fun v => by cering)
      (fun v => by cering)))) (exp_add _ _)

end LP

/-! ## The fold, with root number `ε = ±1` -/

theorem shPb_alg (w : Cx) (L u : R) : Eqv (w * ofR L + w * ofR (u + -L)) (w * ofR u) :=
  eqv_trans (add_respects (eqv_refl _) (mul_respects (eqv_refl _) (eqv_trans (ofR_add' _ _)
    (add_respects (eqv_refl _) (ofR_neg_eqv _)))))
    (CE.eqv [w, ofR L, ofR u]
      (e1 := .add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.add (.var 2) (.neg (.var 1)))))
      (e2 := .mul (.var 0) (.var 2)) (fun v => by cering) (fun v => by cering))

theorem foldP_alg (w : Cx) (u L : R) :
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

theorem foldP_rearr (a b e d P : Cx) : Eqv (a * (b * (e * (d * P)))) (e * ((a * b * d) * P)) :=
  CE.eqv [a, b, e, d, P] (e1 := .mul (.var 0) (.mul (.var 1) (.mul (.var 2) (.mul (.var 3) (.var 4)))))
    (e2 := .mul (.var 2) (.mul (.mul (.mul (.var 0) (.var 1)) (.var 3)) (.var 4))) (fun v => by cering)
    (fun v => by cering)

section LPe

variable (p : Nat) (ε : Int) (c : Nat → Int) {B : Nat} (hc : CBd c B)

/-- **The theta transformation with root number `ε`**, as a hypothesis: `Ψ(−u) = ε e^{2u} Ψ(u)`,
  `Ψ(u) = Φ(u − log p)`. -/
abbrev ThetaFEP : Prop :=
  ∀ u : R, Eqv (Phi c hc (-u + -R.lnat (p - 1)))
    (ofZ ε * (exp (ofR (R.ofQ (mq 2) * u)) * Phi c hc (u + -R.lnat (p - 1))))

/-- **The fold**: under `Ψ(−u) = ε e^{2u}Ψ(u)`, for `Re w ≥ 3 + 1/(j+1)`,
  `∫_ℝ e^{wu} Ψ(u) du = I(w) + ε I(2 − w)`. -/
theorem foldP (hΨ : ThetaFEP p ε c hc) {j S S' S'' : Nat} {w : Cx} (hσ : SigB j w)
    (hS : R.Le (norm w) (R.ofQ (mq S)))
    (hS' : R.Le (norm w) (R.ofQ (mq S'))) (hS'' : R.Le (norm (two + -w)) (R.ofQ (mq S''))) :
    Eqv (LInt (FP p c hc hσ hS) (FP_locuc p c hc hσ hS) (FP_tdecay p c hc hσ hS))
      (IvP p c hc w hS' + ofZ ε * IvP p c hc (two + -w) hS'') := by
  have hP := thBc_tpb hc hσ hS
  unfold LInt
  refine add_respects (HInt_congr_nonneg _ _ _ _ fun u hu => ?_) (eqv_trans (HInt_congr_nonneg _ _
    (locuc_cmul (ofZ ε) (HvP_locuc p c hc (two + -w) hS''))
    (rdecay_cmul' (ofZ ε) (HvP_rdecay p c hc (two + -w) hS'')) fun u hu => ?_)
    (HInt_cmul _ _ _ _ _))
  · refine eqv_trans (mul_respects (eqv_refl _) (tsumF_splitB hc hP (u + -R.lnat (p - 1)))) ?_
    refine eqv_trans (eqv_symm (mul_assoc _ _ _)) (eqv_trans (mul_respects (eqv_trans
      (eqv_symm (exp_add _ _)) (exp_respects (shPb_alg w (R.lnat (p - 1)) u))) (eqv_refl _)) ?_)
    exact eqv_symm (HvP_split p hc w hS' hu)
  · refine eqv_trans (mul_respects (eqv_refl _) (tsumF_splitB hc hP (-u + -R.lnat (p - 1)))) ?_
    refine eqv_trans (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (hΨ u))) ?_
    refine eqv_trans (foldP_rearr _ _ _ _ _) (mul_respects (eqv_refl _) ?_)
    refine eqv_trans (mul_respects (eqv_trans (mul_respects (eqv_symm (exp_add _ _)) (eqv_refl _))
      (eqv_trans (eqv_symm (exp_add _ _)) (exp_respects (foldP_alg w u (R.lnat (p - 1)))))) (eqv_refl _)) ?_
    exact eqv_symm (HvP_split p hc (two + -w) hS'' hu)

/-! ## The completed `L`-function -/

/-- **`Λ(w) = I(w) + ε I(2 − w)`**, defined for every `w`. -/
def LamP (w : Cx) : Cx := IvCP p c hc w + ofZ ε * IvCP p c hc (two + -w)

/-- **`Λ` is entire**: holomorphic on every disk `‖w‖ ≤ S`. -/
theorem LamP_holo (S : Nat) : HoloOn (Ball S) (fun w _ => LamP p ε c hc w) :=
  holo_congr (holo_add (IvCP_holo p c hc S) (holo_mul (holo_const (ofZ ε) (norm_le_cxM _))
    (IvCP_refl_holo p c hc S))) fun _ _ => eqv_refl _

/-- **The functional equation `Λ(2 − w) = ε Λ(w)`** (root number `ε`, `ε² = 1`). -/
theorem LamP_symm (hε : ε * ε = 1) (w : Cx) : Eqv (LamP p ε c hc (two + -w)) (ofZ ε * LamP p ε c hc w) := by
  have hEE : Eqv (ofZ ε * ofZ ε) (ofZ 1) := by
    refine eqv_trans (eqv_symm (ofZ_mul _ _)) ?_
    rw [hε]; exact eqv_refl _
  unfold LamP
  refine eqv_trans (add_respects (eqv_refl _) (mul_respects (eqv_refl _) (IvCP_respects p c hc (two_inv w)))) ?_
  generalize IvCP p c hc w = X
  generalize IvCP p c hc (two + -w) = Y
  refine eqv_trans ?_ (eqv_symm (CE.eqv [ofZ ε, X, Y] (e1 := .mul (.var 0) (.add (.var 1) (.mul (.var 0) (.var 2))))
    (e2 := .add (.mul (.var 0) (.var 1)) (.mul (.mul (.var 0) (.var 0)) (.var 2))) (fun v => by cering)
    (fun v => by cering)))
  refine eqv_trans ?_ (add_respects (eqv_refl _) (mul_respects (eqv_symm hEE) (eqv_refl _)))
  exact CE.eqv [ofZ ε, X, Y] (e1 := .add (.var 2) (.mul (.var 0) (.var 1)))
    (e2 := .add (.mul (.var 0) (.var 1)) (.mul (.const 1) (.var 2))) (fun v => by cering) (fun v => by cering)

/-- **`Λ` is the completed `L`-function on `Re w ≥ 3 + 1/(j+1)`**, given the theta transformation with root
  number `ε`: `Λ(w) = (√(32p²)/2π)^w Γ(w) Σ_{n≥1} cₙ n^{−w}`, `(√(32p²)/2π)^w = e^{−w(lB − log p)}`. -/
theorem LamP_eq (hΨ : ThetaFEP p ε c hc) {j S : Nat} {w : Cx} (hσ : SigB j w)
    (hS : R.Le (norm w) (R.ofQ (mq S))) :
    Eqv (LamP p ε c hc w)
      ((exp (-(w * ofR (lB + -R.lnat (p - 1)))) * Gam 1 S w (zstripB hσ) hS) * LB c hc hσ) := by
  refine eqv_trans (eqv_symm (foldP p ε c hc hΨ hσ hS (norm_le_cxM w) (norm_le_cxM (two + -w))))
    (eqv_trans (mellinP p c hc hσ hS) ?_)
  refine eqv_trans ?_ (mul_respects (mul_respects (eqv_symm (lP_alg p w)) (eqv_refl _)) (eqv_refl _))
  exact CE.eqv [exp (w * ofR (R.lnat (p - 1))), exp (-(w * ofR lB)), Gam 1 S w (zstripB hσ) hS, LB c hc hσ]
    (e1 := .mul (.var 0) (.mul (.mul (.var 1) (.var 2)) (.var 3)))
    (e2 := .mul (.mul (.mul (.var 0) (.var 1)) (.var 2)) (.var 3)) (fun v => by cering) (fun v => by cering)

/-- **The entire continuation and the functional equation, root number `ε`**: given
  `Ψ(−u) = ε e^{2u}Ψ(u)` for `Ψ(u) = Σ cₙ e^{−2πn eᵘ/√(32p²)}`, `Λ(w) = I(w) + ε I(2 − w)` is holomorphic on every
  disk, `Λ(2 − w) = ε Λ(w)`, and `Λ(w) = (√(32p²)/2π)^w Γ(w) Σ cₙ n^{−w}` on `Re w ≥ 3 + 1/(j+1)`. -/
theorem LamP_continuation (hε : ε * ε = 1) (hΨ : ThetaFEP p ε c hc) :
    (∀ S : Nat, HoloOn (Ball S) (fun w _ => LamP p ε c hc w)) ∧
    (∀ w : Cx, Eqv (LamP p ε c hc (two + -w)) (ofZ ε * LamP p ε c hc w)) ∧
    ∀ {j S : Nat} {w : Cx} (hσ : SigB j w) (hS : R.Le (norm w) (R.ofQ (mq S))),
      Eqv (LamP p ε c hc w)
        ((exp (-(w * ofR (lB + -R.lnat (p - 1)))) * Gam 1 S w (zstripB hσ) hS) * LB c hc hσ) :=
  ⟨LamP_holo p ε c hc, LamP_symm p ε c hc hε, fun hσ hS => LamP_eq p ε c hc hΨ hσ hS⟩

end LPe

end TDLean.Millennium.BSD.MCx
