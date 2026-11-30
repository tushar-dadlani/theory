/-
  TDLean.Millennium.BSD800Mellin3 -- **BSD, conductor 800, root number `−1`: the completed `L`-function is
  entire and odd under `s ↦ 2 − s`** (choice-free continuation, part 3).

  Generic in an integer table `c` with `|c(m+1)| ≤ B(m+1)` (`CBd`), with `Ψ(u) = Φ(u − log 5)
  = Σ_{n≥1} cₙ e^{−2πn eᵘ/√800}` (`Psi`, `BSD800Mellin1`) and `I₈(v) = ∫_0^∞ e^{vu} Ψ(u) du` (`IvC8`,
  holomorphic on every disk, `BSD800Mellin2`):
  * **`mellin8`**: on `Re w ≥ 3 + 1/(j+1)`, `∫_ℝ e^{wu} Ψ(u) du = e^{w log 5} β^{−w} Γ(w) Σ cₙ n^{−w}`
    (`LInt_shiftNeg` moves `∫_ℝ` by `log 5`, then `mellinB`);
  * **`fold8`**: if `Ψ(−u) = −e^{2u} Ψ(u)` (`ThetaFE8`, a hypothesis here: the theta transformation with root
    number `−1`), then `∫_ℝ e^{wu} Ψ(u) du = I₈(w) − I₈(2 − w)`;
  * **`Lam800 c w = I₈(w) − I₈(2 − w)`**: **`Lam800_holo`** (entire, no hypothesis), **`Lam800_symm`**
    (`Λ(2 − w) = −Λ(w)`, from the definition), and **`Lam800_eq`**: under `ThetaFE8`,
    `Λ(w) = (√800/2π)^w Γ(w) Σ cₙ n^{−w}` on `Re w ≥ 3 + 1/(j+1)`, where `(√800/2π)^w = e^{−w(lB − log 5)}`;
  * **`Lam800_continuation`**: the three bundled.
  Nothing about zeros.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSD800Mellin2

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q

set_option linter.unusedSimpArgs false

section L800

variable (c : Nat → Int) {B : Nat} (hc : CBd c B)

/-! ## The Mellin transform of `Ψ` -/

/-- The integrand `e^{wu} Ψ(u)`, as `e^{w log 5} Σ_m c(m+1) e^{w(u − log 5) − β(m+1)e^{u − log 5}}`. -/
abbrev F8 {j S : Nat} {w : Cx} (hσ : SigB j w) (hS : R.Le (norm w) (R.ofQ (mq S))) (u : R) : Cx :=
  exp (w * ofR (R.lnat 4)) * tsumF (thBc c w) (thBc_tpb hc hσ hS) (u + -R.lnat 4)

theorem F8_locuc {j S : Nat} {w : Cx} (hσ : SigB j w) (hS : R.Le (norm w) (R.ofQ (mq S))) :
    LocUC (F8 c hc hσ hS) (fun A k => ωS (thBcω c w) (dμ (2 * B * tbK j S) 0 (3 * (cxM (exp (w * ofR (R.lnat 4)))
      * (k + 1)) + 2)) (A + 2 ^ 4) (3 * (cxM (exp (w * ofR (R.lnat 4))) * (k + 1)) + 2)) := by
  have h := locuc_cmul (exp (w * ofR (R.lnat 4)))
    (locuc_shift (locuc_tsum (fun m => thBc_locuc c w m) (thBc_tpb hc hσ hS)) (lnat_abs_neg 4))
  exact fun A k x y hx hy hxy => h A k x y hx hy hxy

theorem F8_tdecay {j S : Nat} {w : Cx} (hσ : SigB j w) (hS : R.Le (norm w) (R.ofQ (mq S))) :
    TDecay (F8 c hc hσ hS)
      (cxM (exp (w * ofR (R.lnat 4))) * (2 * B * tbK j S * (0 + 2) * ((2 ^ 4 + 1) * (2 ^ 4 + 1)))) :=
  tdecay_cmul _ (decay_shiftC (tdecay_tsum (thBc_tpb hc hσ hS)) (lnat_abs_neg 4))

/-- **The Mellin transform of `Ψ`**: `∫_ℝ e^{wu} Ψ(u) du = e^{w log 5} β^{−w} Γ(w) Σ cₙ n^{−w}`. -/
theorem mellin8 {j S : Nat} {w : Cx} (hσ : SigB j w) (hS : R.Le (norm w) (R.ofQ (mq S))) :
    Eqv (LInt (F8 c hc hσ hS) (F8_locuc c hc hσ hS) (F8_tdecay c hc hσ hS))
      (exp (w * ofR (R.lnat 4)) * ((exp (-(w * ofR lB)) * Gam 1 S w (zstripB hσ) hS) * LB c hc hσ)) := by
  have hP := thBc_tpb hc hσ hS
  have hU := locuc_tsum (fun m => thBc_locuc c w m) hP
  have hD := tdecay_tsum hP
  have hU1 := locuc_shift hU (lnat_abs_neg 4)
  have hD1 := decay_shiftC hD (lnat_abs_neg 4)
  exact eqv_trans (LInt_cmul _ hU1 hD1 _ _) (mul_respects (eqv_refl _) (eqv_trans
    (LInt_shiftNeg hU hD (R.lnat_nonneg 4) (lnat_le_pow 4) hU1 hD1) (mellinB hc hσ hS)))

/-! ## The fold, with root number `−1` -/

/-- **The theta transformation with root number `−1`**, as a hypothesis: `Ψ(−u) = −e^{2u} Ψ(u)`. -/
abbrev ThetaFE8 : Prop :=
  ∀ u : R, Eqv (Phi c hc (-u + -R.lnat 4)) (-(exp (ofR (R.ofQ (mq 2) * u)) * Phi c hc (u + -R.lnat 4)))

theorem sh8b_alg (w : Cx) (L u : R) : Eqv (w * ofR L + w * ofR (u + -L)) (w * ofR u) :=
  eqv_trans (add_respects (eqv_refl _) (mul_respects (eqv_refl _) (eqv_trans (ofR_add' _ _)
    (add_respects (eqv_refl _) (ofR_neg_eqv _)))))
    (CE.eqv [w, ofR L, ofR u]
      (e1 := .add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.add (.var 2) (.neg (.var 1)))))
      (e2 := .mul (.var 0) (.var 2)) (fun v => by cering) (fun v => by cering))

theorem fold8_alg (w : Cx) (u L : R) :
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

theorem fold8_rearr (a b d P : Cx) : Eqv (a * (b * -(d * P))) (-((a * b * d) * P)) :=
  CE.eqv [a, b, d, P] (e1 := .mul (.var 0) (.mul (.var 1) (.neg (.mul (.var 2) (.var 3)))))
    (e2 := .neg (.mul (.mul (.mul (.var 0) (.var 1)) (.var 2)) (.var 3))) (fun v => by cering) (fun v => by cering)

/-- **The fold**: under `Ψ(−u) = −e^{2u}Ψ(u)`, for `Re w ≥ 3 + 1/(j+1)`,
  `∫_ℝ e^{wu} Ψ(u) du = I₈(w) − I₈(2 − w)`. -/
theorem fold8 (hΨ : ThetaFE8 c hc) {j S S' S'' : Nat} {w : Cx} (hσ : SigB j w) (hS : R.Le (norm w) (R.ofQ (mq S)))
    (hS' : R.Le (norm w) (R.ofQ (mq S'))) (hS'' : R.Le (norm (two + -w)) (R.ofQ (mq S''))) :
    Eqv (LInt (F8 c hc hσ hS) (F8_locuc c hc hσ hS) (F8_tdecay c hc hσ hS))
      (Iv8 c hc w hS' + -Iv8 c hc (two + -w) hS'') := by
  have hP := thBc_tpb hc hσ hS
  unfold LInt
  refine add_respects (HInt_congr_nonneg _ _ _ _ fun u hu => ?_) (eqv_trans (HInt_congr_nonneg _ _
    (locuc_negf (Hv8_locuc c hc (two + -w) hS'')) (rdecay_negf (Hv8_rdecay c hc (two + -w) hS''))
    fun u hu => ?_) (HInt_neg _ _ _ _))
  · refine eqv_trans (mul_respects (eqv_refl _) (tsumF_splitB hc hP (u + -R.lnat 4))) ?_
    refine eqv_trans (eqv_symm (mul_assoc _ _ _)) (eqv_trans (mul_respects (eqv_trans
      (eqv_symm (exp_add _ _)) (exp_respects (sh8b_alg w (R.lnat 4) u))) (eqv_refl _)) ?_)
    exact eqv_symm (Hv8_split hc w hS' hu)
  · refine eqv_trans (mul_respects (eqv_refl _) (tsumF_splitB hc hP (-u + -R.lnat 4))) ?_
    refine eqv_trans (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (hΨ u))) ?_
    refine eqv_trans (fold8_rearr _ _ _ _) (neg_respects ?_)
    refine eqv_trans (mul_respects (eqv_trans (mul_respects (eqv_symm (exp_add _ _)) (eqv_refl _))
      (eqv_trans (eqv_symm (exp_add _ _)) (exp_respects (fold8_alg w u (R.lnat 4))))) (eqv_refl _)) ?_
    exact eqv_symm (Hv8_split hc (two + -w) hS'' hu)

/-! ## The completed `L`-function -/

/-- **`Λ(w) = I₈(w) − I₈(2 − w)`**, defined for every `w`. -/
def Lam800 (w : Cx) : Cx := IvC8 c hc w + -IvC8 c hc (two + -w)

/-- **`Λ` is entire**: holomorphic on every disk `‖w‖ ≤ S`. -/
theorem Lam800_holo (S : Nat) : HoloOn (Ball S) (fun w _ => Lam800 c hc w) :=
  holo_congr (holo_add (IvC8_holo c hc S) (holo_neg (IvC8_refl_holo c hc S))) fun _ _ => eqv_refl _

/-- **The functional equation `Λ(2 − w) = −Λ(w)`** (root number `−1`). -/
theorem Lam800_symm (w : Cx) : Eqv (Lam800 c hc (two + -w)) (-(Lam800 c hc w)) :=
  eqv_trans (add_respects (eqv_refl _) (neg_respects (IvC8_respects c hc (two_inv w))))
    (CE.eqv [IvC8 c hc w, IvC8 c hc (two + -w)] (e1 := .add (.var 1) (.neg (.var 0)))
      (e2 := .neg (.add (.var 0) (.neg (.var 1)))) (fun v => by cering) (fun v => by cering))

theorem l800_alg (w : Cx) : Eqv (exp (-(w * ofR (lB + -R.lnat 4)))) (exp (w * ofR (R.lnat 4)) * exp (-(w * ofR lB))) :=
  eqv_trans (exp_respects (eqv_trans (neg_respects (mul_respects (eqv_refl _) (eqv_trans (ofR_add' _ _)
    (add_respects (eqv_refl _) (ofR_neg_eqv _)))))
    (CE.eqv [w, ofR lB, ofR (R.lnat 4)] (e1 := .neg (.mul (.var 0) (.add (.var 1) (.neg (.var 2)))))
      (e2 := .add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 0) (.var 1)))) (fun v => by cering)
      (fun v => by cering)))) (exp_add _ _)

/-- **`Λ` is the completed `L`-function on `Re w ≥ 3 + 1/(j+1)`**, given the theta transformation with root
  number `−1`: `Λ(w) = (√800/2π)^w Γ(w) Σ_{n≥1} cₙ n^{−w}`, `(√800/2π)^w = e^{−w(lB − log 5)}`. -/
theorem Lam800_eq (hΨ : ThetaFE8 c hc) {j S : Nat} {w : Cx} (hσ : SigB j w)
    (hS : R.Le (norm w) (R.ofQ (mq S))) :
    Eqv (Lam800 c hc w) ((exp (-(w * ofR (lB + -R.lnat 4))) * Gam 1 S w (zstripB hσ) hS) * LB c hc hσ) := by
  refine eqv_trans (eqv_symm (fold8 c hc hΨ hσ hS (norm_le_cxM w) (norm_le_cxM (two + -w))))
    (eqv_trans (mellin8 c hc hσ hS) ?_)
  refine eqv_trans ?_ (mul_respects (mul_respects (eqv_symm (l800_alg w)) (eqv_refl _)) (eqv_refl _))
  exact CE.eqv [exp (w * ofR (R.lnat 4)), exp (-(w * ofR lB)), Gam 1 S w (zstripB hσ) hS, LB c hc hσ]
    (e1 := .mul (.var 0) (.mul (.mul (.var 1) (.var 2)) (.var 3)))
    (e2 := .mul (.mul (.mul (.var 0) (.var 1)) (.var 2)) (.var 3)) (fun v => by cering) (fun v => by cering)

/-- **The entire continuation and the functional equation, root number `−1`**: given
  `Ψ(−u) = −e^{2u}Ψ(u)` for `Ψ(u) = Σ cₙ e^{−2πn eᵘ/√800}`, `Λ(w) = I₈(w) − I₈(2 − w)` is holomorphic on every
  disk, `Λ(2 − w) = −Λ(w)`, and `Λ(w) = (√800/2π)^w Γ(w) Σ cₙ n^{−w}` on `Re w ≥ 3 + 1/(j+1)`. -/
theorem Lam800_continuation (hΨ : ThetaFE8 c hc) :
    (∀ S : Nat, HoloOn (Ball S) (fun w _ => Lam800 c hc w)) ∧
    (∀ w : Cx, Eqv (Lam800 c hc (two + -w)) (-(Lam800 c hc w))) ∧
    ∀ {j S : Nat} {w : Cx} (hσ : SigB j w) (hS : R.Le (norm w) (R.ofQ (mq S))),
      Eqv (Lam800 c hc w) ((exp (-(w * ofR (lB + -R.lnat 4))) * Gam 1 S w (zstripB hσ) hS) * LB c hc hσ) :=
  ⟨Lam800_holo c hc, Lam800_symm c hc, fun hσ hS => Lam800_eq c hc hΨ hσ hS⟩

end L800

end TDLean.Millennium.BSD.MCx
