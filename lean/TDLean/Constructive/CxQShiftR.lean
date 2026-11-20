/-
  TDLean.Constructive.CxQShiftR -- **W1102: the shift function `Q(u) = gWArith (qAdm u)` is real**
  (move 16, option B, step 2, T1).

  On the right edge `rE t = 3/4 + it` put `z_t = wC·rE t + wD = 2t − i` (`Cx.qsZ`). Then:
  * `Cx.qs_edge_pt`: the edge integrand of `qAdm u` is `cos(u z_t)·G(t)` with `G = gedgeF S0.adm`
    (`ĝ(z_t)·ξ′/ξ(rE t)`);
  * `Cx.qr_cj_tfS`: `conj f̂(z) = f̂(z̄)` when `z̄²` is apart from `0` (from the closed form `z²f̂(z) = 2 − 2cos z`);
  * `Cx.qr_cj_cos`: `conj cos(u z) = cos(u z̄)` for real `u`;
  * **`Cx.qr_edge_conj`**: `conj (gedgeF (qAdm u) t) = gedgeF (qAdm u) (−t)` (`cj_Xi`, `cj_Xid`, `xiE_low` for the
    apartness of `ξ(rE t)`, evenness of the weight);
  * **`Cx.qsQ_im : Im gWArith (qAdm u) = 0`** (the line integral is `X + conj X`, `X` the half-line integral), and
    **`Cx.qsQ_real : gWArith (qAdm u) = qSh u`** as complex numbers.

  Nothing here is progress on RH.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxQShiftZ

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## The edge variable -/

/-- `z_t = wC·rE t + wD = 2t − i`. -/
abbrev qsZ (t : R) : Cx := wC * rE t + wD

/-- **The edge integrand of `qAdm u` is `cos(u z_t)·G(t)`.** -/
theorem qs_edge_pt (u t : R) :
    Eqv (gedgeF (qAdm u) t) (qsCos u (qsZ t) * gedgeF S0.adm t) :=
  mul_assoc _ _ _

theorem qr_z_im (t : R) : R.Eqv (qsZ t).im (R.ofQ (-1)) :=
  RE.eqv [t] (e1 := .add (.add (.mul (.const 0) (.var 0)) (.mul (.const (-mq 2)) (.const (invSucc 3 + invSucc 1))))
      (.const (invSucc 1))) (e2 := .const (-1)) fun v => by qrc

theorem qr_z_abs_im (t : R) : R.Le (R.ofQ (invSucc 0)) (R.abs (qsZ t).im) :=
  R.le_of_eqv (R.eqv_symm (R.eqv_trans (R.abs_respects (qr_z_im t))
    (RE.eqv [] (e1 := .abs (.const (-1))) (e2 := .const (invSucc 0)) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; decide)))

/-- `z_t` is apart from `0` (`|Im z_t| = 1`). -/
def qr_z_ap (t : R) : Apart0 (qsZ t) := ⟨0, R.le_trans (qr_z_abs_im t) (abs_im_le _)⟩

def qr_zc_ap (t : R) : Apart0 (conj (qsZ t)) :=
  ⟨0, R.le_of_le_of_eqv (R.le_trans (qr_z_abs_im t) (abs_im_le _)) (R.eqv_symm (norm_conj _))⟩

/-- `z_{−t} = −conj z_t`. -/
theorem qr_z_neg (t : R) : Eqv (qsZ (-t)) (-(conj (qsZ t))) :=
  ⟨RE.eqv [t]
      (e1 := .add (.add (.mul (.const 0) (.const (invSucc 3 + invSucc 1))) (.neg (.mul (.const (-mq 2)) (.neg (.var 0)))))
        (.const 0))
      (e2 := .neg (.add (.add (.mul (.const 0) (.const (invSucc 3 + invSucc 1))) (.neg (.mul (.const (-mq 2)) (.var 0))))
        (.const 0))) fun v => by qrc,
   RE.eqv [t]
      (e1 := .add (.add (.mul (.const 0) (.neg (.var 0))) (.mul (.const (-mq 2)) (.const (invSucc 3 + invSucc 1))))
        (.const (invSucc 1)))
      (e2 := .neg (.neg (.add (.add (.mul (.const 0) (.var 0)) (.mul (.const (-mq 2)) (.const (invSucc 3 + invSucc 1))))
        (.const (invSucc 1))))) fun v => by qrc⟩

/-! ## Conjugation of the weight -/

theorem qr_cj_cIm (u : R) : Eqv (conj (cIm u)) (-cIm u) :=
  ⟨RE.eqv [u] (e1 := .add (.mul (.const 0) (.var 0)) (.neg (.mul (.const 1) (.const 0))))
      (e2 := .neg (.add (.mul (.const 0) (.var 0)) (.neg (.mul (.const 1) (.const 0))))) fun v => by qrc,
   R.eqv_refl _⟩

theorem qr_cj_cI : Eqv (conj cI) (-cI) :=
  ⟨RE.eqv [] (e1 := .const 0) (e2 := .neg (.const 0)) fun v => by simp only [RE.ev]; unfold Q.Eqv; decide,
   R.eqv_refl _⟩

theorem qr_cj_ncI : Eqv (conj (-cI)) cI :=
  ⟨RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun v => by simp only [RE.ev]; unfold Q.Eqv; decide,
   RE.eqv [] (e1 := .neg (.neg (.const 1))) (e2 := .const 1) fun v => by simp only [RE.ev]; unfold Q.Eqv; decide⟩

theorem qr_cj_exp (c c' z : Cx) (hc : Eqv (conj c) c') : Eqv (conj (exp (c * z))) (exp (c' * conj z)) :=
  eqv_trans (conj_exp _) (exp_respects (eqv_trans (cj_mul c z) (mul_respects hc (eqv_refl _))))

theorem qr_cj_paE (c c' z : Cx) (hc : Eqv (conj c) c') : Eqv (conj (paE c z)) (paE c' (conj z)) :=
  eqv_trans (conj_respects (eqv_symm (paE_eqv c z))) (eqv_trans (qr_cj_exp c c' z hc) (paE_eqv _ _))

/-- **`conj cos(u z) = cos(u z̄)`** for real `u`. -/
theorem qr_nn (c : Cx) : Eqv (-(-c)) c :=
  CE.eqv [c] (e1 := .neg (.neg (.var 0))) (e2 := .var 0) (fun v => by cering) (fun v => by cering)

theorem qr_cj_cos (u : R) (z : Cx) : Eqv (conj (qsCos u z)) (qsCos u (conj z)) := by
  have h1 : Eqv (conj (paE (cIm u) z)) (paE (-cIm u) (conj z)) := qr_cj_paE (cIm u) (-cIm u) z (qr_cj_cIm u)
  have h2 : Eqv (conj (paE (-cIm u) z)) (paE (cIm u) (conj z)) :=
    qr_cj_paE (-cIm u) (cIm u) z (eqv_trans (cj_neg (cIm u)) (eqv_trans (neg_respects (qr_cj_cIm u)) (qr_nn (cIm u))))
  have h3 : Eqv (conj (paE (cIm u) z + paE (-cIm u) z)) (paE (cIm u) (conj z) + paE (-cIm u) (conj z)) :=
    eqv_trans (cj_add _ _) (eqv_trans (add_respects h1 h2) (add_comm' _ _))
  have h4 : Eqv (conj (ofR (R.ofQ (invSucc 1)))) (ofR (R.ofQ (invSucc 1))) := cj_ofR _
  exact eqv_trans (cj_mul (ofR (R.ofQ (invSucc 1))) (paE (cIm u) z + paE (-cIm u) z)) (mul_respects h4 h3)

theorem qr_cancel (b x y : Cx) (ab : Apart0 b) (h : Eqv (b * x) (b * y)) : Eqv x y := by
  have e : ∀ x : Cx, Eqv x ((b * x) * inv b ab) := fun x =>
    eqv_trans (mul_inv_mul x b ab) (CE.eqv [x, inv b ab, b] (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2))
      (e2 := .mul (.mul (.var 2) (.var 0)) (.var 1)) (fun v => by cering) (fun v => by cering))
  exact eqv_trans (e x) (eqv_trans (mul_respects h (eqv_refl _)) (eqv_symm (e y)))

theorem qr_sub_alg (X Y P N T : Cx) (h1 : Eqv (X + N + P) T) (h2 : Eqv (Y + P + N) T) : Eqv X Y := by
  have e : ∀ X : Cx, Eqv X ((X + N + P) + -N + -P) := fun X =>
    CE.eqv [X, N, P] (e1 := .var 0) (e2 := .add (.add (.add (.add (.var 0) (.var 1)) (.var 2)) (.neg (.var 1)))
      (.neg (.var 2))) (fun v => by cering) (fun v => by cering)
  refine eqv_trans (e X) (eqv_trans (add_respects (add_respects (eqv_trans h1 (eqv_symm h2)) (eqv_refl _))
    (eqv_refl _)) ?_)
  exact CE.eqv [Y, N, P] (e1 := .add (.add (.add (.add (.var 0) (.var 2)) (.var 1)) (.neg (.var 1))) (.neg (.var 2)))
    (e2 := .var 0) (fun v => by cering) (fun v => by cering)

/-- **`conj f̂(z) = f̂(z̄)`** when `z̄²` is apart from `0`. -/
theorem qr_cj_tfS (z : Cx) (a : Apart0 (conj z * conj z)) : Eqv (conj (tfS z)) (tfS (conj z)) := by
  have h0 := eqv_trans (conj_respects (tfS_closed z)) (cj_ofR _)
  have hx : Eqv (conj (z * z * tfS z)) (conj z * conj z * conj (tfS z)) :=
    eqv_trans (cj_mul _ _) (mul_respects (cj_mul _ _) (eqv_refl _))
  have hp := qr_cj_exp cI (-cI) z qr_cj_cI
  have hn := qr_cj_exp (-cI) cI z qr_cj_ncI
  have h1 : Eqv (conj z * conj z * conj (tfS z) + exp (-cI * conj z) + exp (cI * conj z)) (ofR (R.ofQ 2)) :=
    eqv_trans (eqv_symm (eqv_trans (cj_add _ _) (add_respects (eqv_trans (cj_add _ _) (add_respects hx hp)) hn))) h0
  exact qr_cancel _ _ _ a (qr_sub_alg _ _ _ _ _ h1 (tfS_closed (conj z)))

theorem qr_cj_tfH (z : Cx) (a : Apart0 (conj z * conj z)) : Eqv (conj (tfH z)) (tfH (conj z)) :=
  eqv_trans (cj_mul _ _) (mul_respects (qr_cj_tfS z a) (qr_cj_tfS z a))

/-- **`conj ((qAdm u)(rE t)) = (qAdm u)(rE (−t))`** (weight on the edge). -/
theorem qr_cj_adW (u t : R) : Eqv (conj (adW (qAdm u) (rE t))) (adW (qAdm u) (rE (-t))) := by
  have a : Apart0 (conj (qsZ t) * conj (qsZ t)) := sh_apart_mul (qr_zc_ap t) (qr_zc_ap t)
  have hS : Eqv (conj (spH S0.L (qsZ t))) (spH S0.L (conj (qsZ t))) :=
    eqv_trans (conj_respects (spH_S0_eq _)) (eqv_trans (qr_cj_tfH _ a) (eqv_symm (spH_S0_eq _)))
  have h1 : Eqv (conj (qsCos u (qsZ t) * spH S0.L (qsZ t))) ((qAdm u).H (conj (qsZ t))) :=
    eqv_trans (cj_mul _ _) (mul_respects (qr_cj_cos u _) hS)
  show Eqv (conj ((qAdm u).H (qsZ t))) ((qAdm u).H (qsZ (-t)))
  exact eqv_trans h1 (eqv_trans (eqv_symm ((qAdm u).even _)) ((qAdm u).ent.eF (eqv_symm (qr_z_neg t))))

/-! ## Conjugation of `ξ′/ξ` on the edge -/

/-- `ξ(rE t)` is apart from `0` (`xiE_low` at `A = bound t`). -/
def qr_xap (t : R) : Apart0 (Xi (rE t)) := ⟨cXE (R.bound t), xiE_low (R.abs_le_bound t)⟩

/-- **`conj (ξ′/ξ)(rE t) = (ξ′/ξ)(rE (−t))`**. -/
theorem qr_cj_split (t : R) : Eqv (conj (splitE t)) (splitE (-t)) := by
  have a' : Apart0 (conj (Xi (rE t))) := Apart0.congr (qr_xap (-t)) (eqv_symm (cj_Xi (rE t)))
  have e1 : Eqv (conj (splitE t)) (Xid (rE (-t)) * inv (conj (Xi (rE t))) a') :=
    eqv_trans (conj_respects (eqv_symm (xi_split t (qr_xap t))))
      (eqv_trans (cj_mul _ _) (mul_respects (cj_Xid _) (cj_inv _ _ a')))
  exact eqv_trans e1 (eqv_trans (mul_respects (eqv_refl _) (inv_respects (cj_Xi (rE t)) a' (qr_xap (-t))))
    (xi_split (-t) (qr_xap (-t))))

/-- **The edge integrand is conjugate-symmetric**: `conj (gedgeF (qAdm u) t) = gedgeF (qAdm u) (−t)`. -/
theorem qr_edge_conj (u t : R) : Eqv (conj (gedgeF (qAdm u) t)) (gedgeF (qAdm u) (-t)) :=
  eqv_trans (cj_mul _ _) (mul_respects (qr_cj_adW u t) (qr_cj_split t))

/-! ## Realness -/

theorem qr_im_alg (X : Cx) : R.Eqv (X + conj X).im (R.ofQ 0) :=
  RE.eqv [X.im] (e1 := .add (.var 0) (.neg (.var 0))) (e2 := .const 0) fun v => by qrc

/-- **`Im gWArith (qAdm u) = 0`.** -/
theorem qsQ_im (u : R) : R.Eqv (gWArith (qAdm u)).im (R.ofQ 0) := by
  have hU := (gedgeF_loc (qAdm u)).2
  have hD := (gedgeF_dec (qAdm u)).2
  have hc := cj_HInt hU (rdecay_of hD) (locuc_neg hU) (rdecay_neg hD) (fun t => qr_edge_conj u t)
  have hL : Eqv (LInt (gedgeF (qAdm u)) hU hD) (HInt (gedgeF (qAdm u)) hU (rdecay_of hD) +
      conj (HInt (gedgeF (qAdm u)) hU (rdecay_of hD))) :=
    add_respects (eqv_refl _) (eqv_symm hc)
  exact R.eqv_trans (R.eqv_symm (gedgeF_int (qAdm u)).2) (R.eqv_trans hL.2 (qr_im_alg _))

/-- **`gWArith (qAdm u) = qSh u`** as complex numbers. -/
theorem qsQ_real (u : R) : Eqv (gWArith (qAdm u)) (ofR (qSh u)) :=
  ⟨R.eqv_refl _, qsQ_im u⟩

end Cx

end TDLean.Constructive
