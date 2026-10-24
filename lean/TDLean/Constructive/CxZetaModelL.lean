/-
  TDLean.Constructive.CxZetaModelL -- **W340: EF10i, the model of `G` and `G′` on the pigeonhole budget**.

  `Cx.zmodel`, `Cx.zm_G`, `Cx.model_D`, `Cx.deriv_pt` redone for the model of `Cx.zeta_lowL`: centre `9/8 + iT`,
  `p = mon K_η (gpoly c N₀ D)` with the `CxBudgetPig` parameters at `F = Cx.FL T`, `z = z_K`, precision
  `1/A`, `A = Cx.bqA (FL T) z_K (T+6)`.
  * `Cx.zmodelL`: `‖(s − 1)ζ_E(s) − κp(s − c)‖ ≤ 1/A` on `‖s − c‖ ≤ 4`;
  * `Cx.model_DL`: `‖G − κp(· − c)‖ ≤ 1/A` for `G = 1 + (s−1)η` on a domain in the zone and the clamp box;
  * `Cx.deriv_ptL`: `‖G′(x) − κp′(x − c)‖ ≤ 8(m+1)/A` where the `8/(m+1)`-neighbourhood of `x` is in the domain.

  These are the `ε`, `ε′` of `Cx.logd_line` for the polynomial whose roots `Cx.zeta_lowL` controls.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxZetaLowL
import TDLean.Constructive.CxEFZetaA

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- The monic model polynomial of `Cx.zeta_lowL` (in `u = s − c`). -/
abbrev zpL (T : Nat) : List Cx :=
  mon (bqKη (FL T) (zK 7) (T + 6)) (gpoly (zcT T) (bqN0 (FL T) (zK 7) (T + 6)) (bqD (FL T) (zK 7) (T + 6)))
/-- Its scale `κ = 1/(K_η + 1)`. -/
abbrev κML (T : Nat) : Cx := ofR (R.ofQ (invSucc (bqKη (FL T) (zK 7) (T + 6))))
/-- Its precision `1/A`. -/
abbrev eML (T : Nat) : Q := invSucc (bqA (FL T) (zK 7) (T + 6) - 1)

theorem κML_bd (T : Nat) : R.Le (norm (κML T)) (R.ofQ (mq 1)) :=
  R.le_trans (R.le_of_eqv (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (R.ofQ_le (invSucc_nonneg _)))))
    (R.ofQ_le (Q.le_trans (invSucc_anti (Nat.zero_le _)) (by decide)))

/-- **The pigeonhole-budget model at height `T`**: `‖(s − 1)ζ_E(s) − κ p(s − c)‖ ≤ 1/A` on `‖s − c‖ ≤ 4`. -/
theorem zmodelL (T : Nat) {u : Cx} (hu : R.Le (norm u) (R.ofQ (mq 4)))
    (hS : R.Le (norm (zcT T + u)) (R.ofQ (mq (T + 6))))
    (hk : R.Le (R.ofQ (invSucc 0)) (norm (zcT T + u + -ofR (R.ofQ 1))))
    (hσ : R.Le (R.ofQ 1 + R.ofQ (invSucc 15) + R.ofQ (invSucc 15)) ((zcT T + u).re + R.ofQ (mq 4))) :
    R.Le (norm ((zcT T + u + -ofR (R.ofQ 1)) * zetaE (bqN0 (FL T) (zK 7) (T + 6)) (zcT T + u) ⟨0, hk⟩
        (emtail_dbound hS hk (Nat.add_le_add_right (bq_hN0 (FL T) (zK 7) (T + 6)) 2) (R.le_trans (R.le_of_eqv_of_le
          (RE.eqv [R.ofQ 1 + R.ofQ (invSucc 15)] (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by qringc)
          (R.add_le_add (R.le_refl _) (R.ofQ_le (invSucc_nonneg 15)))) hσ)) +
        -(ofR (R.ofQ (invSucc (bqKη (FL T) (zK 7) (T + 6)))) * peval (zpL T) u)))
      (R.ofQ (invSucc (bqA (FL T) (zK 7) (T + 6) - 1))) := by
  have hlen : (gpoly (zcT T) (bqN0 (FL T) (zK 7) (T + 6)) (bqD (FL T) (zK 7) (T + 6))).length = bqD (FL T) (zK 7) (T + 6) + 3 := gpoly_length _ _ _
  refine R.le_trans (zeta_taylor (Rr := 4) (D := bqD (FL T) (zK 7) (T + 6)) (Kη := bqKη (FL T) (zK 7) (T + 6)) (j := 15) (i := 15)
    (cle (a := 0) (b := σc) (fun _ => rfl) (fun _ => rfl) (by unfold σc Q.Le; decide))
    (cle (a := 0) (b := σc + -1) (fun _ => rfl) (fun _ => rfl) (by unfold σc Q.Le; decide))
    (cle (a := 0) (b := σc + 1) (fun _ => rfl) (fun _ => rfl) (by unfold σc Q.Le; decide))
    hu hS hk (Nat.add_le_add_right (bq_hN0 (FL T) (zK 7) (T + 6)) 2) hσ (bqk (FL T) (zK 7) (T + 6))) ?_
  rw [hlen]
  exact zErr_le (Nat.le_of_eq (bq_hr _ _ _)) (bq_hD _ _ _) (bq_hD2 _ _ _) (bq_hr1 _ _ _) (bq_hT5 _ _ _) (bq_hk _ _ _) (bq_hKη _ _ _)

/-- **The model of `G` at a point.** -/
theorem zm_GL (T : Nat) {j S : Nat} {a : Cx} (hau : R.Le (norm (a + -zcT T)) (R.ofQ (mq 4)))
    (haS : R.Le (norm a) (R.ofQ (mq (T + 6)))) (hak : R.Le (R.ofQ (invSucc 0)) (norm (a + -ofR (R.ofQ 1))))
    (haσ : R.Le (R.ofQ 1 + R.ofQ (invSucc 15) + R.ofQ (invSucc 15)) (a.re + R.ofQ (mq 4)))
    (hs : ZStrip j a) (hS : R.Le (norm a) (R.ofQ (mq S))) :
    R.Le (norm ((ofR (R.ofQ 1) + (a + -ofR (R.ofQ 1)) * eta j S a hs hS) +
      -(ofR (R.ofQ (invSucc (bqKη (FL T) (zK 7) (T + 6)))) * peval (zpL T) (a + -zcT T))))
      (R.ofQ (invSucc (bqA (FL T) (zK 7) (T + 6) - 1))) := by
  have e := ca_alg (zcT T) a
  have hS' : R.Le (norm (zcT T + (a + -zcT T))) (R.ofQ (mq (T + 6))) := R.le_of_eqv_of_le (norm_respects e) haS
  have hk' : R.Le (R.ofQ (invSucc 0)) (norm (zcT T + (a + -zcT T) + -ofR (R.ofQ 1))) :=
    R.le_of_le_of_eqv hak (norm_respects (add_respects (eqv_symm e) (eqv_refl _)))
  have hσ' : R.Le (R.ofQ 1 + R.ofQ (invSucc 15) + R.ofQ (invSucc 15)) ((zcT T + (a + -zcT T)).re + R.ofQ (mq 4)) :=
    R.le_of_le_of_eqv haσ (R.add_respects (eqv_symm e).1 (R.eqv_refl _))
  have hs' : ZStrip j (zcT T + (a + -zcT T)) := R.le_of_le_of_eqv hs (eqv_symm e).1
  have hSS : R.Le (norm (zcT T + (a + -zcT T))) (R.ofQ (mq S)) := R.le_of_eqv_of_le (norm_respects e) hS
  have m := zmodelL T hau hS' hk' hσ'
  have g := G_eq_E (S := S) hs' hSS ⟨0, hk'⟩ (emtail_dbound hS' hk' (Nat.add_le_add_right (bq_hN0 (FL T) (zK 7) (T + 6)) 2)
    (R.le_trans (R.le_of_eqv_of_le (RE.eqv [R.ofQ 1 + R.ofQ (invSucc 15)] (e1 := .var 0) (e2 := .add (.var 0) (.const 0))
      fun v => by qringc) (R.add_le_add (R.le_refl _) (R.ofQ_le (invSucc_nonneg 15)))) hσ'))
  have ge : Eqv (ofR (R.ofQ 1) + (zcT T + (a + -zcT T) + -ofR (R.ofQ 1)) * eta j S (zcT T + (a + -zcT T)) hs' hSS)
      (ofR (R.ofQ 1) + (a + -ofR (R.ofQ 1)) * eta j S a hs hS) :=
    add_respects (eqv_refl _) (mul_respects (add_respects e (eqv_refl _)) (eta_eqv _ _ _ _ e))
  exact R.le_of_eqv_of_le (norm_respects (add_respects (eqv_trans (eqv_symm ge) (eqv_symm g)) (eqv_refl _))) m

section
variable (T : Nat) {j S : Nat} {x0 y0 w : Q} (hw : Q.Le 0 w) (hbox : ∀ s, Box x0 y0 w s → EDom j S s)
  {D : Cx → Prop} (hDZ : ∀ s, D s → ZoneJ T s) (hDB : ∀ s, D s → Box x0 y0 w s)

include hDZ hDB in
/-- **The model on the domain.** -/
theorem model_DL (s : Cx) (hs : D s) :
    R.Le (norm (GT hw hbox s + -Hp (zcT T) (κML T) (zpL T) s)) (R.ofQ (eML T)) := by
  have hE := hbox s (hDB s hs)
  have zm := zm_GL T (hDZ s hs).hu (hDZ s hs).hS6 (hDZ s hs).hk (hDZ s hs).hσ hE.1 hE.2
  exact R.le_of_eqv_of_le (norm_respects (add_respects (add_respects (eqv_refl _) (mul_respects (eqv_refl _)
    (eta_eqv _ _ _ _ (clampSq_eqv (hDB s hs))))) (eqv_refl _))) zm

include hDZ hDB in
/-- **The model's derivative at a point** whose `8/(m+1)`-neighbourhood lies in the domain. -/
theorem deriv_ptL {m : Nat} {x : Cx} (hxD : ∀ v, R.Le (norm (v + -x)) (R.ofQ (mq 8 * rho m)) → D v) :
    R.Le (norm (GTD hw hbox x + -Hp' (zcT T) (κML T) (zpL T) x))
      (R.ofQ (mq (2 * (1 * 2)) * mq (2 * (m + 1)) * eML T)) := by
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
    (zcT T) (Rc := 4) (fun v hv => (hDZ v (hsub v hv)).hu) (κML_bd T) (zpL T)
    (fun v hv => model_DL T hw hbox hDZ hDB v (hsub v (DS_sub _ m hv)))

end

end Cx

end TDLean.Constructive
