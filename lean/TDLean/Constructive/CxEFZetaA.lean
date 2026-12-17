/-
  TDLean.Constructive.CxEFZetaA -- **EF5d-ii: `ζ`'s model on a domain near a box**.

  On a domain `D` inside the clamp box of `η` and inside the zone of the model at height `T` (`Cx.ZoneJ`, with a
  general strip `Re s ≥ 1/(j+1)`):
  * `‖G − κp(· − c)‖ ≤ 1/A` (`Cx.model_D`, from `Cx.zm_G`);
  * `G = 1 + (s−1)η` has the derivative `G′` with the modulus `Cx.ωGT` (`Cx.GT_der_D`), and bounds;
  * at a point `x` whose `8/(m+1)`-neighbourhood lies in `D`: `‖G′(x) − κp′(x − c)‖ ≤ 8(m+1)/A` (`Cx.deriv_pt`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxEFShift
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- The zone of the model at height `T` (the strip comes from the clamp box). -/
structure ZoneJ (T : Nat) (w : Cx) : Prop where
  hu : R.Le (norm (w + -zcT T)) (R.ofQ (mq 4))
  hS6 : R.Le (norm w) (R.ofQ (mq (T + 6)))
  hk : R.Le (R.ofQ (invSucc 0)) (norm (w + -ofR (R.ofQ 1)))
  hσ : R.Le (R.ofQ 1 + R.ofQ (invSucc 15) + R.ofQ (invSucc 15)) (w.re + R.ofQ (mq 4))

/-- The modulus of the derivative of `G = 1 + (s−1)η`. -/
abbrev ωGT (j S Bs : Nat) : Nat → Nat := fun k =>
  0 + (0 + (eC j S * (Bs * (3 * (2 * k + 1) + 2 + 1) + 1) + (4 * j + 3)) +
    etaDB j S * (1 + 1) * (3 * (2 * k + 1) + 2 + 1))

section
variable (z T : Nat) {j S : Nat} {x0 y0 w : Q} (hw : Q.Le 0 w) (hbox : ∀ s, Box x0 y0 w s → EDom j S s)
  {D : Cx → Prop} (hDZ : ∀ s, D s → ZoneJ T s) (hDB : ∀ s, D s → Box x0 y0 w s)

include hDZ hDB in
/-- **The model on the domain.** -/
theorem model_D (s : Cx) (hs : D s) :
    R.Le (norm (GT hw hbox s + -Hp (zcT T) (κM z T) (zpT z T) s)) (R.ofQ (eM z T)) := by
  have hE := hbox s (hDB s hs)
  have zm := zm_G z T (hDZ s hs).hu (hDZ s hs).hS6 (hDZ s hs).hk (hDZ s hs).hσ hE.1 hE.2
  exact R.le_of_eqv_of_le (norm_respects (add_respects (add_respects (eqv_refl _) (mul_respects (eqv_refl _)
    (eta_eqv _ _ _ _ (clampSq_eqv (hDB s hs))))) (eqv_refl _))) zm

include hDB in
theorem eT_der_D :
    HasDerivOnD D (fun s _ => eT hw hbox s) (fun s _ => eTD hw hbox s) (fun k => eC j S * (k + 1) + (4 * j + 3)) := by
  intro k s h hs hsh hh
  have d := eta_hasDeriv j S k s h (hbox s (hDB s hs)) (hbox (s + h) (hDB _ hsh)) hh
  exact R.le_of_eqv_of_le (norm_respects (add_respects (add_respects
    (eta_eqv _ _ _ _ (clampSq_eqv (hDB _ hsh))) (neg_respects (eta_eqv _ _ _ _ (clampSq_eqv (hDB _ hs)))))
    (neg_respects (mul_respects (etaD_eqv _ _ _ _ (clampSq_eqv (hDB _ hs))) (eqv_refl h))))) d

include hDZ in
theorem sub1_D (s : Cx) (hs : D s) : R.Le (norm (s + -ofR (R.ofQ 1))) (R.ofQ (mq (T + 6 + 1))) :=
  bd_add (hDZ s hs).hS6 norm_mone_le

include hDZ hDB in
/-- **`G` has the derivative `G′` on the domain**, modulus `ωGT`. -/
theorem GT_der_D :
    HasDerivOnD D (fun s _ => GT hw hbox s) (fun s _ => GTD hw hbox s) (ωGT j S (T + 6 + 1)) := by
  have d := hasDerivOnD_congrG (addD (const_hasDerivOnD D (ofR (R.ofQ 1))) (mulD (sub1_hasDerivOnD D)
    (eT_der_D hw hbox hDB) (fun s hs => sub1_D T hDZ s hs) (fun _ _ => one_le_mq1) (fun s _ => eT_bd hw hbox s)
    (fun s _ => eTD_bd hw hbox s))) (fun _ _ => gd_alg _ _ _)
  exact d

include hDZ in
theorem GT_bd_D (s : Cx) (hs : D s) :
    R.Le (norm (GT hw hbox s)) (R.ofQ (mq (1 + (T + 6 + 1) * etaB j S))) :=
  bd_add one_le_mq1 (bd_mul (sub1_D T hDZ s hs) (eT_bd hw hbox s))

include hDZ in
theorem GTD_bd_D (s : Cx) (hs : D s) :
    R.Le (norm (GTD hw hbox s)) (R.ofQ (mq (etaB j S + (T + 6 + 1) * etaDB j S))) :=
  bd_add (eT_bd hw hbox s) (bd_mul (sub1_D T hDZ s hs) (eTD_bd hw hbox s))

theorem near_q (m : Nat) : Q.Le (mq 4 * rho m + (invSucc (32 * m + 31) + invSucc (32 * m + 31))) (mq 8 * rho m) := by
  unfold Q.Le mq ofInt rho invSucc; simp only [add_num, add_den, mul_num, mul_den]
  have h0 : (0 : Int) ≤ (m : Int) * m := Int.mul_nonneg (by omega) (by omega)
  have h1 : (0 : Int) ≤ (m : Int) * m * m := Int.mul_nonneg h0 (by omega)
  push_cast; revert h0 h1; iring_nf; intro h0 h1; omega

include hDZ hDB in
/-- **The model's derivative at a point** whose `8/(m+1)`-neighbourhood lies in the domain. -/
theorem deriv_pt {m : Nat} {x : Cx} (hxD : ∀ v, R.Le (norm (v + -x)) (R.ofQ (mq 8 * rho m)) → D v) :
    R.Le (norm (GTD hw hbox x + -Hp' (zcT T) (κM z T) (zpT z T) x))
      (R.ofQ (mq (2 * (1 * 2)) * mq (2 * (m + 1)) * invSucc (bpA z (T + 6) - 1))) := by
  have hq := norm_qa (32 * m + 31) x
  have hsub : ∀ v, DB (ctr (rqa (32 * m + 31) x).1 (rqa (32 * m + 31) x).2) m v → D v := fun v hv =>
    hxD v (R.le_trans (R.le_of_eqv (norm_respects (eftri_alg v (ctr (rqa (32 * m + 31) x).1 (rqa (32 * m + 31) x).2) x)))
      (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add hv (R.le_trans (R.le_of_eqv (norm_sub_comm _ _)) hq))
        (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (mq 4 * rho m))
          (.const (invSucc (32 * m + 31) + invSucc (32 * m + 31))))
          (e2 := .const (mq 4 * rho m + (invSucc (32 * m + 31) + invSucc (32 * m + 31)))) fun _ => Q.eqv_refl _))
          (R.ofQ_le (near_q m))))))
  have hG := hasDerivOnD_mono (D := D) (F := fun s _ => GT hw hbox s) (F' := fun s _ => GTD hw hbox s) hsub
    (GT_der_D T hw hbox hDZ hDB)
  exact deriv_err_pt hG (fun h => GT_resp hw hbox h) (fun h => GTD_resp hw hbox h)
    (fun v hv => GT_bd_D T hw hbox hDZ v (hsub v hv)) (fun v hv => GTD_bd_D T hw hbox hDZ v (hsub v hv))
    (zcT T) (Rc := 4) (fun v hv => (hDZ v (hsub v hv)).hu) (κM_bd z T) (zpT z T)
    (fun v hv => model_D z T hw hbox hDZ hDB v (hsub v (DS_sub _ m hv)))

end

end Cx

end TDLean.Constructive
