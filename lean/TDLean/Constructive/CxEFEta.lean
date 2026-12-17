/-
  TDLean.Constructive.CxEFEta -- **EF5c: `G = (s − 1)ζ` with its derivative on a box in the critical strip**.

  For a box `r` inside the clamp box of `η` (`Cx.eT`, any strip `Re s ≥ 1/(j+1)`), `G = 1 + (s−1)η` and
  `G′ = η + (s−1)η′` form the data `Cx.HoloR r G G′` that the box formula needs (`Cx.holoGT_r`): the derivative
  from `η′ = dη/ds` on the whole strip (`Cx.eT_der_r`), and uniform continuity of `η′` from a local disc at a
  rational reading of each point (`Cx.eTD_ucs_r`: `Cx.etaD_holo` there, with a modulus independent of the centre).
  No lower bound on `|G|` is needed: the box contains zeros of `ζ`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxEFSep
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

section
variable {j S : Nat} {x0 y0 w : Q} (hw : Q.Le 0 w) (hbox : ∀ s, Box x0 y0 w s → EDom j S s)
  {r : Rct} (hrB : ∀ z, r.In z → Box x0 y0 w z)

include hrB in
/-- **`η′` is the derivative of the clamped `η`** on the box. -/
theorem eT_der_r :
    HasDerivOnD r.In (fun z _ => eT hw hbox z) (fun z _ => eTD hw hbox z) (fun k => eC j S * (k + 1) + (4 * j + 3)) := by
  intro k z h hz hzh hh
  have d := eta_hasDeriv j S k z h (hbox z (hrB z hz)) (hbox (z + h) (hrB _ hzh)) hh
  exact R.le_of_eqv_of_le (norm_respects (add_respects (add_respects
    (eta_eqv _ _ _ _ (clampSq_eqv (hrB _ hzh))) (neg_respects (eta_eqv _ _ _ _ (clampSq_eqv (hrB _ hz)))))
    (neg_respects (mul_respects (etaD_eqv _ _ _ _ (clampSq_eqv (hrB _ hz))) (eqv_refl h))))) d

/-- The modulus of continuity of `η′` on the box. -/
abbrev ωU (j S m : Nat) (k : Nat) : Nat :=
  (16 * m + 15) + dC (2 * (etaB j S * 2) * (m + 1) * (2 * 1 + 2)) (2 * m + 1) (2 * 1) * (0 + 1) +
    (eBSdd j S m + 1) * (k + 1)

theorem marg_q (m : Nat) :
    Q.Le (mq 4 * rho m + mq 4 * rho m + (invSucc (32 * m + 31) + invSucc (32 * m + 31))) (mq 3 * (mq 4 * rho m)) := by
  unfold Q.Le mq ofInt rho invSucc; simp only [add_num, add_den, mul_num, mul_den]
  have h0 : (0 : Int) ≤ (m : Int) * m := Int.mul_nonneg (by omega) (by omega)
  have h1 : (0 : Int) ≤ (m : Int) * m * m := Int.mul_nonneg h0 (by omega)
  have h2 : (0 : Int) ≤ (m : Int) * m * m * m := Int.mul_nonneg h1 (by omega)
  push_cast; revert h0 h1 h2; iring_nf; intro h0 h1 h2; omega

theorem d8_q (m : Nat) : Q.Le (invSucc (32 * m + 31) + invSucc (32 * m + 31) + invSucc (16 * m + 15))
    (invSucc (8 * m + 7)) := by
  unfold Q.Le invSucc; simp only [add_num, add_den]
  have h0 : (0 : Int) ≤ (m : Int) * m := Int.mul_nonneg (by omega) (by omega)
  have h1 : (0 : Int) ≤ (m : Int) * m * m := Int.mul_nonneg h0 (by omega)
  push_cast; revert h0 h1; iring_nf; intro h0 h1; omega

include hrB in
/-- **`η′` is uniformly continuous on the box**, from local discs at rational readings. -/
theorem eTD_ucs_r {m : Nat}
    (hmar : ∀ z, r.In z → ∀ s, R.Le (norm (s + -z)) (R.ofQ (mq 3 * (mq 4 * rho m))) → EDom j S s) :
    UCS r.In (eTD hw hbox) (ωU j S m) := by
  intro k z z' hz hz' hzz
  -- the local box at the reading of `z`
  have hq := norm_qa (32 * m + 31) z
  generalize hc : rqa (32 * m + 31) z = c at hq
  have hw' : Q.Le 0 (mq 4 * rho m) := Q.mul_nonneg (ofInt_nonneg 4) (invSucc_nonneg m)
  have hbox' : ∀ s, Box c.1 c.2 (mq 4 * rho m) s → EDom j S s := fun s hs =>
    hmar z hz s (R.le_trans (R.le_of_eqv (norm_respects (eftri_alg s (ctr c.1 c.2) z)))
      (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (R.add_le_add hs.1 hs.2)
        (R.le_trans (R.le_of_eqv (norm_sub_comm _ _)) hq)) (R.le_trans (R.le_of_eqv (RE.eqv []
          (e1 := .add (.add (.const (mq 4 * rho m)) (.const (mq 4 * rho m)))
            (.const (invSucc (32 * m + 31) + invSucc (32 * m + 31))))
          (e2 := .const (mq 4 * rho m + mq 4 * rho m + (invSucc (32 * m + 31) + invSucc (32 * m + 31))))
          fun _ => Q.eqv_refl _)) (R.ofQ_le (marg_q m))))))
  have hzz1 : R.Le (norm (z + -z')) (R.ofQ (invSucc (16 * m + 15))) :=
    R.le_trans hzz (R.ofQ_le (invSucc_anti (by unfold ωU; omega)))
  have hz8 : D8 (ctr c.1 c.2) m z := R.le_trans hq (R.ofQ_le (Q.le_trans (Q.le_trans
    (Q.le_add_of_nonneg_right (invSucc_nonneg (16 * m + 15))) (Q.le_refl _)) (d8_q m)))
  have hz8' : D8 (ctr c.1 c.2) m z' := by
    refine R.le_trans (R.le_of_eqv (norm_respects (eftri_alg z' z (ctr c.1 c.2))))
      (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (R.le_trans (R.le_of_eqv (norm_sub_comm _ _)) hzz1) hq)
        (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (invSucc (16 * m + 15)))
          (.const (invSucc (32 * m + 31) + invSucc (32 * m + 31))))
          (e2 := .const (invSucc (32 * m + 31) + invSucc (32 * m + 31) + invSucc (16 * m + 15)))
          fun v => by qrpr)) (R.ofQ_le (d8_q m)))))
  have hl := deriv_lip_dep (D8_respects (ctr c.1 c.2) m) (etaD_holo hw' hbox' (Q.le_refl _))
    (fun s hs => eSdd_bd hw' hbox' (Q.le_refl _) s hs) (fun h => eTD_resp hw' hbox' h) hz8 hz8'
    (R.le_trans hzz (R.ofQ_le (invSucc_anti (by unfold ωU; omega))))
  have ez : Eqv (eTD hw hbox z) (eTD hw' hbox' z) :=
    etaD_eqv _ _ _ _ (eqv_trans (clampSq_eqv (hrB z hz)) (eqv_symm (clampSq_eqv (DB_box (Q.le_refl _) (D8_DB hz8)))))
  have ez' : Eqv (eTD hw hbox z') (eTD hw' hbox' z') :=
    etaD_eqv _ _ _ _ (eqv_trans (clampSq_eqv (hrB z' hz')) (eqv_symm (clampSq_eqv (DB_box (Q.le_refl _) (D8_DB hz8')))))
  refine R.le_of_eqv_of_le (norm_respects (add_respects ez (neg_respects ez'))) (R.le_trans hl ?_)
  refine R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _) (R.le_trans hzz (R.ofQ_le (invSucc_anti
    (show (eBSdd j S m + 1) * (k + 1) ≤ ωU j S m k by unfold ωU; omega))))) ?_
  exact R.le_trans (R.le_of_eqv (RE.eqv []
    (e1 := .mul (.const (mq (eBSdd j S m + 1))) (.const (invSucc ((eBSdd j S m + 1) * (k + 1)))))
    (e2 := .const (ofInt ((eBSdd j S m + 1 : Nat) : Int) * invSucc ((eBSdd j S m + 1) * (k + 1))))
    fun _ => Q.eqv_refl _)) (R.ofQ_le (ofInt_mul_invSucc_le (Nat.le_succ _)))

include hrB in
/-- **`G = 1 + (s−1)η` and `G′` on the box, as `HoloR` data.** -/
theorem holoGT_r {M m : Nat} (hM : r.Bd M)
    (hmar : ∀ z, r.In z → ∀ s, R.Le (norm (s + -z)) (R.ofQ (mq 3 * (mq 4 * rho m))) → EDom j S s) :
    Nonempty (HoloR r (GT hw hbox) (GTD hw hbox)) := by
  have hS1 : ∀ z, r.In z → R.Le (norm (z + -ofR (R.ofQ 1))) (R.ofQ (mq (2 * M + 1))) :=
    fun z hz => bd_add (in_ballR hM hz) norm_mone_le
  have dT := eT_der_r hw hbox hrB
  have der := hasDerivOnD_congrG (addD (const_hasDerivOnD r.In (ofR (R.ofQ 1))) (mulD (sub1_hasDerivOnD r.In) dT
    (fun z hz => hS1 z hz) (fun _ _ => one_le_mq1) (fun z _ => eT_bd hw hbox z) (fun z _ => eTD_bd hw hbox z)))
    (fun z _ => gd_alg _ _ _)
  have bF : ∀ z, r.In z → R.Le (norm (GT hw hbox z)) (R.ofQ (mq (1 + (2 * M + 1) * etaB j S))) :=
    fun z hz => bd_add one_le_mq1 (bd_mul (hS1 z hz) (eT_bd hw hbox z))
  have bF' : ∀ z, r.In z → R.Le (norm (GTD hw hbox z)) (R.ofQ (mq (etaB j S + (2 * M + 1) * etaDB j S))) :=
    fun z hz => bd_add (eT_bd hw hbox z) (bd_mul (hS1 z hz) (eTD_bd hw hbox z))
  have eF : ∀ {a b : Cx}, Eqv a b → Eqv (GT hw hbox a) (GT hw hbox b) := fun h => GT_resp hw hbox h
  have eF' : ∀ {a b : Cx}, Eqv a b → Eqv (GTD hw hbox a) (GTD hw hbox b) := fun h => GTD_resp hw hbox h
  have hDe : ∀ {a b : Cx}, Eqv a b → r.In a → r.In b := fun h ha => Rct.In_respects h ha
  have uF := ucs_of_deriv hDe eF der (fun z hz => bF' z hz)
  have uT := ucs_of_deriv hDe (fun h => eT_resp hw hbox h) dT (fun z _ => eTD_bd hw hbox z)
  have u1 := ucs_of_deriv hDe (fun h => add_respects h (eqv_refl (-ofR (R.ofQ 1)))) (sub1_hasDerivOnD r.In)
    (fun _ _ => one_le_mq1)
  have uF' := ucs_add uT (ucs_mul u1 (eTD_ucs_r hw hbox hrB hmar) hS1 (fun z _ => eTD_bd hw hbox z))
  exact ⟨⟨_, _, _, _, _, der, uF, uF', bF, bF', eF, eF'⟩⟩

end

end Cx

end TDLean.Constructive
