/-
  TDLean.Constructive.CxWindWeight -- **the weighted argument principle** (Move 7, stage 1; W816).

  For a weight `h` holomorphic on a neighbourhood of the rectangle (`HoloR` data on the big square, as for `F`):
  * `Cx.wFh h F F' m z = h(z) · F'(z) · kern(F z)` and **`Cx.windh`** `= ∮_{∂r} h F'/F`;
  * `Cx.windh_mul`: the integral splits under `F = A·B` (as `Cx.wind1_mul`);
  * **`Cx.windh_lin`**: `∮ h(z)/(z − z*) dz = 2πi h(z*)`: `h − h(z*)` vanishes at `z*`, so `CxDivZero` factors it as
    `(z − z*)·Q` with `Q` holomorphic; `h/(z − z*) = h(z*)/(z − z*) + Q`, the first term is the winding number
    (`Cx.wind_lin`) and the second integrates to `0` (`Cx.rect_cauchy`);
  * **`Cx.windh_zero`**: `∮ h G'/G = 0` for `G` bounded below on all of `r` (`h G'/G` has a derivative);
  * `Cx.windh_div`, `Cx.windh_iter2`: one zero, then `n` zeros peeled off;
  * **`Cx.windh_exact`**: if the winding number of `F` is `2πi n` for `n` listed apart zeros `zᵢ` in `r`, then
    **`∮_{∂r} h F'/F = 2πi Σ_{i<n} h(zᵢ)`**. The instance for `ξ` is `Cx.windh_exact_xi`; the weights `h ≡ 1`
    (`Cx.windh_one`: the winding integral) and `h(z) = z − c₀` (`Cx.windh_lin0`: `Cx.wind1`) are the special cases.

  No polynomial approximation is needed: the division of `CxDivZero` works for any holomorphic `h`.
  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxMomentExact
import TDLean.Constructive.CxXiData

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## The weighted integrand -/

/-- **The weighted integrand** `h(z) · F′(z) · kern(F z)`. -/
def wFh (h F F' : Cx → Cx) (m : Nat) (z : Cx) : Cx := h z * wF F F' m z

/-- Its uniform continuity on the rectangle. -/
def ucs_wFh {r : Rct} {h h' F F' : Cx → Cx} (hH : HoloR r h h') (hF : HoloR r F F') (m : Nat) :
    {ω : Nat → Nat // UCS r.In (wFh h F F' m) ω} :=
  ⟨_, ucs_mul hH.uF (hF.ucs m).2 (fun z hz => hH.bF z hz) (fun z hz => wF_bd_r hF m hz)⟩

/-- **The weighted winding integral** `∮_{∂r} h F′/F`. -/
abbrev windh {r : Rct} {h h' F F' : Cx → Cx} (hH : HoloR r h h') (hF : HoloR r F F') (m : Nat) {M : Nat} (hM : r.Bd M) :
    Cx :=
  rint (wFh h F F' m) r (ucs_wFh hH hF m).2 hM

/-- The integral depends on the weight only through its values (not the holomorphy data). -/
theorem windh_congr {r : Rct} {h h' g g' F F' : Cx → Cx} (hH : HoloR r h h') (hG : HoloR r g g') (hF : HoloR r F F')
    (m : Nat) {M : Nat} (hM : r.Bd M) (e : ∀ z, r.In z → Eqv (h z) (g z)) :
    Eqv (windh hH hF m hM) (windh hG hF m hM) :=
  rint_congr_bd _ _ hM hM
    (fun y t hy => by
      rcases hy with rfl | rfl
      · exact mul_respects (e _ (hp_in r (Q.le_refl _) (Q.le_of_lt r.hy) t)) (eqv_refl _)
      · exact mul_respects (e _ (hp_in r (Q.le_of_lt r.hy) (Q.le_refl _) t)) (eqv_refl _))
    (fun x t hx => by
      rcases hx with rfl | rfl
      · exact mul_respects (e _ (vp_in r (Q.le_refl _) (Q.le_of_lt r.hx) t)) (eqv_refl _)
      · exact mul_respects (e _ (vp_in r (Q.le_of_lt r.hx) (Q.le_refl _) t)) (eqv_refl _))

/-- The weighted integral does not depend on the kernel index. -/
theorem windh_mod {r : Rct} {h h' F F' : Cx → Cx} (hH : HoloR r h h') (hF : HoloR r F F') {c E1 E2 M : Nat}
    (h1 : 2 * (2 * c + 1) + 1 ≤ E1) (h2 : 2 * (2 * c + 1) + 1 ≤ E2) (hM : r.Bd M) (hlow : BdLowF r F c) :
    Eqv (windh hH hF (E1 + 1) hM) (windh hH hF (E2 + 1) hM) :=
  have pt : ∀ z, R.Le (R.ofQ (invSucc c)) (norm (F z)) → Eqv (wFh h F F' (E1 + 1) z) (wFh h F F' (E2 + 1) z) := fun z hz =>
    mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (eqv_trans (kern0_inv h1 hz) (eqv_symm (kern0_inv h2 hz))))
  rint_congr_bd (ucs_wFh hH hF (E1 + 1)).2 (ucs_wFh hH hF (E2 + 1)).2 hM hM
    (fun y t hy => by
      rcases hy with rfl | rfl
      · exact pt _ (hlow t).1
      · exact pt _ (hlow t).2.1)
    (fun x t hx => by
      rcases hx with rfl | rfl
      · exact pt _ (hlow t).2.2.1
      · exact pt _ (hlow t).2.2.2)

/-! ## Splitting under a product -/

/-- `F = A·B` with all three bounded below on `∂r`: the weighted integral splits. -/
theorem windh_mul {r : Rct} {h h' F F' A A' B B' : Cx → Cx} (hH : HoloR r h h') (hF : HoloR r F F') (hA : HoloR r A A')
    (hB : HoloR r B B') {cA cB cF M : Nat} (hM : r.Bd M) (e : ∀ z, r.In z → Eqv (F z) (A z * B z))
    (e' : ∀ z, r.In z → Eqv (F' z) (A' z * B z + A z * B' z))
    (lA : BdLowF r A cA) (lB : BdLowF r B cB) (lF : BdLowF r F cF) :
    Eqv (windh hH hF (2 * (2 * cF + 1) + 1 + 1) hM)
      (windh hH hA (2 * (2 * cA + 1) + 1 + 1) hM + windh hH hB (2 * (2 * cB + 1) + 1 + 1) hM) := by
  have hS := ucs_add (ucs_wFh hH hA (2 * (2 * cA + 1) + 1 + 1)).2 (ucs_wFh hH hB (2 * (2 * cB + 1) + 1 + 1)).2
  have pt : ∀ z, r.In z → (R.Le (R.ofQ (invSucc cA)) (norm (A z)) ∧ R.Le (R.ofQ (invSucc cB)) (norm (B z)) ∧
      R.Le (R.ofQ (invSucc cF)) (norm (F z))) →
      Eqv (wFh h F F' (2 * (2 * cF + 1) + 1 + 1) z)
        (wFh h A A' (2 * (2 * cA + 1) + 1 + 1) z + wFh h B B' (2 * (2 * cB + 1) + 1 + 1) z) :=
    fun z hz h => eqv_trans (mul_respects (eqv_refl _)
      (wF_mul (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (e z hz) (e' z hz) h.1 h.2.1 h.2.2)) (mul_add _ _ _)
  refine eqv_trans (rint_congr_bd _ hS hM hM ?_ ?_) (rint_add _ _ hS hM)
  · intro y t hy
    rcases hy with rfl | rfl
    · exact pt _ (hp_in r (Q.le_refl _) (Q.le_of_lt r.hy) t) ⟨(lA t).1, (lB t).1, (lF t).1⟩
    · exact pt _ (hp_in r (Q.le_of_lt r.hy) (Q.le_refl _) t) ⟨(lA t).2.1, (lB t).2.1, (lF t).2.1⟩
  · intro x t hx
    rcases hx with rfl | rfl
    · exact pt _ (vp_in r (Q.le_refl _) (Q.le_of_lt r.hx) t) ⟨(lA t).2.2.1, (lB t).2.2.1, (lF t).2.2.1⟩
    · exact pt _ (vp_in r (Q.le_of_lt r.hx) (Q.le_refl _) t) ⟨(lA t).2.2.2, (lB t).2.2.2, (lF t).2.2.2⟩

/-! ## The weight minus a constant -/

theorem ww_subc_der_alg (H1 H0 D w a : Cx) : Eqv ((H1 + -a) + -(H0 + -a) + -(D * w)) (H1 + -H0 + -(D * w)) :=
  CE.eqv [H1, H0, D, w, a] (e1 := .add (.add (.add (.var 0) (.neg (.var 4))) (.neg (.add (.var 1) (.neg (.var 4)))))
      (.neg (.mul (.var 2) (.var 3))))
    (e2 := .add (.add (.var 0) (.neg (.var 1))) (.neg (.mul (.var 2) (.var 3)))) (fun v => by cering) (fun v => by cering)

theorem ww_subc_sub_alg (H1 H0 a : Cx) : Eqv ((H1 + -a) + -(H0 + -a)) (H1 + -H0) :=
  CE.eqv [H1, H0, a] (e1 := .add (.add (.var 0) (.neg (.var 2))) (.neg (.add (.var 1) (.neg (.var 2)))))
    (e2 := .add (.var 0) (.neg (.var 1))) (fun v => by cering) (fun v => by cering)

/-- **`h − a` keeps the holomorphy data of `h`.** -/
def HoloR.subcW {rB : Rct} {h h' : Cx → Cx} (hH : HoloR rB h h') (a : Cx) {Ba : Nat}
    (ha : R.Le (norm a) (R.ofQ (mq Ba))) : HoloR rB (fun z => h z + -a) h' :=
  ⟨hH.ωd, hH.ωF, hH.ωF', hH.B + Ba, hH.B',
    fun k z w hz hzw hw => R.le_of_eqv_of_le (norm_respects (ww_subc_der_alg _ _ _ _ _)) (hH.der k z w hz hzw hw),
    fun k a1 b h1 h2 hle => R.le_of_eqv_of_le (norm_respects (ww_subc_sub_alg _ _ _)) (hH.uF k a1 b h1 h2 hle),
    hH.uF', fun z hz => bd_add (hH.bF z hz) (bd_neg ha), hH.bF',
    fun e => add_respects (hH.eF e) (eqv_refl _), hH.eF'⟩

/-! ## The linear factor with a weight -/

/-- `H·(1·k) = A·(1·k) + Q` when `H − A = D·Q` and `D·k = 1`. -/
theorem lin_h_alg {H A D Qz k : Cx} (hA : Eqv (H + -A) (D * Qz)) (hk : Eqv (D * k) (ofR (R.ofQ 1))) :
    Eqv (H * (ofR (R.ofQ 1) * k)) (A * (ofR (R.ofQ 1) * k) + Qz) := by
  have e1 : Eqv (H * (ofR (R.ofQ 1) * k)) ((A + (H + -A)) * (ofR (R.ofQ 1) * k)) :=
    CE.eqv [H, A, k] (e1 := .mul (.var 0) (.mul (.const 1) (.var 2)))
      (e2 := .mul (.add (.var 1) (.add (.var 0) (.neg (.var 1)))) (.mul (.const 1) (.var 2))) (fun v => by cering) (fun v => by cering)
  have e2 : Eqv ((A + D * Qz) * (ofR (R.ofQ 1) * k)) (A * (ofR (R.ofQ 1) * k) + Qz * (D * k)) :=
    CE.eqv [A, D, Qz, k] (e1 := .mul (.add (.var 0) (.mul (.var 1) (.var 2))) (.mul (.const 1) (.var 3)))
      (e2 := .add (.mul (.var 0) (.mul (.const 1) (.var 3))) (.mul (.var 2) (.mul (.var 1) (.var 3))))
      (fun v => by cering) (fun v => by cering)
  have e3 : Eqv (Qz * ofR (R.ofQ 1)) Qz :=
    CE.eqv [Qz] (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0) (fun v => by cering) (fun v => by cering)
  exact eqv_trans e1 (eqv_trans (mul_respects (add_respects (eqv_refl _) hA) (eqv_refl _))
    (eqv_trans e2 (add_respects (eqv_refl _) (eqv_trans (mul_respects (eqv_refl _) hk) e3))))

theorem q_quarter_le (L : Nat) : Q.Le (mq (L + 1) * invSucc 3) (mq (4 * (L + 1))) := by
  unfold Q.Le mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; omega

section LinH
variable {r : Rct} {M : Nat} (hM : r.Bd M) {zs : Cx} (hzs : r.In zs) {px py : Q} {E0 : Nat}
  (hx1 : Q.Lt r.x1 (px + -invSucc E0)) (hx2 : Q.Lt (px + invSucc E0) r.x2)
  (hy1 : Q.Lt r.y1 (py + -invSucc E0)) (hy2 : Q.Lt (py + invSucc E0) r.y2)
  {δ : Q} {c' : Nat} (hδ : R.Le (norm (zs + -ctr px py)) (R.ofQ δ)) (hdc : Q.Le (δ + invSucc c') (invSucc E0))
  {rB : Rct} {h h' : Cx → Cx} (hHB : HoloR rB h h') (z0 : Cx) (L' : Nat)
  (hsub : ∀ z, R.Le (norm (z + -z0)) (R.ofQ (mq (4 * (L' + 1)))) → rB.In z)
  (hin : ∀ z, r.In z → R.Le (norm (z + -z0)) (R.ofQ (mq (L' + 1) * invSucc 3)))

include hsub hin hzs in
theorem zs_in_rB : rB.In zs := hsub zs (R.le_trans (hin zs hzs) (R.ofQ_le (q_quarter_le L')))

/-- The weight minus its value at `z*`, on the big square. -/
abbrev hsubB : HoloR rB (fun z => h z + -h zs) h' :=
  hHB.subcW (h zs) (hHB.bF zs (zs_in_rB hzs z0 L' hsub hin))

/-- The quotient `Q = (h − h(z*))/(z − z*)`. -/
abbrev Qh : Cx → Cx := Gq (hsubB hzs hHB z0 L' hsub hin) z0 L' hsub (hin zs hzs)

include hM hx1 hx2 hy1 hy2 hδ hdc hHB hsub hin in
/-- **`∮ h(z)/(z − z*) dz = 2πi h(z*)`.** -/
theorem windh_lin (hM1 : 1 ≤ M) (hpx : Q.Le (Q.abs px) (mq M)) (hpy : Q.Le (Q.abs py) (mq M)) (hHr : HoloR r h h') :
    Eqv (windh hHr (linHolo hM hzs) (2 * (2 * c' + 1) + 1 + 1) hM) (c2pi * h zs) := by
  have hQ := Gq_holo (hsubB hzs hHB z0 L' hsub hin) z0 L' hsub (hin zs hzs) hin
  have hQe : ∀ z, r.In z → Eqv (h z + -h zs) ((z + -zs) * Qh hzs hHB z0 L' hsub hin z) := fun z hz =>
    Gq_eq (hsubB hzs hHB z0 L' hsub hin) z0 L' hsub (hin zs hzs) (sub_self_zero (h zs)) (hin z hz)
  have lowA : BdLowF r (fun z => z + -zs) c' := lin_low hx1 hx2 hy1 hy2 hδ hdc
  have hU := ((linHolo hM hzs).ucs (2 * (2 * c' + 1) + 1 + 1)).2
  have hBw : ∀ z, r.In z → R.Le (norm (wF (fun z => z + -zs) (fun _ => ofR (R.ofQ 1)) (2 * (2 * c' + 1) + 1 + 1) z))
      (R.ofQ (mq ((linHolo hM hzs).B' * (2 * (linHolo hM hzs).B * ((2 * (2 * c' + 1) + 1 + 1) * (2 * (2 * c' + 1) + 1 + 1)))))) :=
    fun z hz => wF_bd_r (linHolo hM hzs) _ hz
  have hS2 := ucs_mul (ucs_const r.In (h zs)) hU (fun z _ => hHr.bF zs hzs) hBw
  have hS := ucs_add hS2 hQ.uF
  have pt : ∀ z, r.In z → R.Le (R.ofQ (invSucc c')) (norm (z + -zs)) →
      Eqv (wFh h (fun z => z + -zs) (fun _ => ofR (R.ofQ 1)) (2 * (2 * c' + 1) + 1 + 1) z)
        (h zs * wF (fun z => z + -zs) (fun _ => ofR (R.ofQ 1)) (2 * (2 * c' + 1) + 1 + 1) z + Qh hzs hHB z0 L' hsub hin z) := by
    intro z hz hl
    have a : Apart0 ((z + -zs) + -ctr 0 0) := ⟨c', R.le_trans hl (R.le_of_eqv (norm_respects (eqv_symm (wsub0 _))))⟩
    have hk := kern_eq_inv (dsq_of_far (invSucc_nonneg c') hl (hmG_mono (kg := c') (m := 2 * (2 * c' + 1) + 1 + 1) (by omega))) a
    have hone : Eqv ((z + -zs) * kern 0 0 (2 * (2 * c' + 1) + 1 + 1) (z + -zs)) (ofR (R.ofQ 1)) :=
      eqv_trans (mul_respects (eqv_symm (wsub0 _)) hk) (mul_inv _ a)
    exact lin_h_alg (hQe z hz) hone
  refine eqv_trans (rint_congr_bd _ hS hM hM ?_ ?_) ?_
  · intro y t hy
    rcases hy with rfl | rfl
    · exact pt _ (hp_in r (Q.le_refl _) (Q.le_of_lt r.hy) t) (lowA t).1
    · exact pt _ (hp_in r (Q.le_of_lt r.hy) (Q.le_refl _) t) (lowA t).2.1
  · intro x t hx
    rcases hx with rfl | rfl
    · exact pt _ (vp_in r (Q.le_refl _) (Q.le_of_lt r.hx) t) (lowA t).2.2.1
    · exact pt _ (vp_in r (Q.le_of_lt r.hx) (Q.le_refl _) t) (lowA t).2.2.2
  refine eqv_trans (rint_add hS2 hQ.uF hS hM) ?_
  have hC := rect_cauchy hQ.eF hQ.uF hQ.der hM1 r (fun z hz => hz) hM
  refine eqv_trans (add_respects (rint_cmul _ hU hS2 hM)
    (eqv_trans (rint_congr _ _ hM hM (fun _ _ => eqv_refl _)) hC)) ?_
  refine eqv_trans (add_respects (mul_respects (eqv_refl _)
    (wind_lin hM hzs hx1 hx2 hy1 hy2 hδ hdc hM1 hpx hpy (Nat.le_refl _))) (eqv_refl _)) ?_
  exact eqv_trans (eqv_symm (add_zero' _)) (mul_comm _ _)

end LinH

/-! ## A weighted integral with no zeros inside vanishes -/

section Zero
variable {rB : Rct} {G G' : Cx → Cx} (hB : HoloR rB G G') {m : Nat} {r : Rct}
  (hsub : ∀ z, r.In z → ∀ w, DB z m w → rB.In w) {K : Nat} (hlow : ∀ z, r.In z → R.Le (R.ofQ (invSucc K)) (norm (G z)))
  {h h' : Cx → Cx} (hHr : HoloR r h h')

include hB hsub hlow hHr

/-- **The derivative of `h G'/G` on `r`.** -/
theorem momh_hasDeriv :
    ∃ (D : (z : Cx) → r.In z → Cx) (ω : Nat → Nat),
      HasDerivOnD r.In (fun z hz => h z * (G' z * iG hlow z hz)) D ω := by
  have hG : HasDerivOnD r.In (fun z _ => G z) (fun z _ => G' z) hB.ωd :=
    fun k z w hz hzh hh => hB.der k z w (in_rB hsub z hz) (in_rB hsub _ hzh) hh
  have hI := invD (K := K) hG (fun z hz => hB.bF' z (in_rB hsub z hz)) hlow
  have h2 := deriv2_rect hB hsub
  have hP := mulD (BF := hB.B') (BF' := B2r hB.B m) (BG := 2 * (K + 1)) (BG' := hB.B' * (2 * (K + 1) * (2 * (K + 1)))) h2 hI
    (fun z hz => hB.bF' z (in_rB hsub z hz)) (fun z hz => G2r_bd hB hsub z hz)
    (fun z hz => norm_inv_le _ _)
    (fun z hz => bd_neg (nmul_mq (hB.bF' z (in_rB hsub z hz)) (nmul_mq (norm_inv_le _ ⟨K, hlow z hz⟩) (norm_inv_le _ ⟨K, hlow z hz⟩))))
  have hL := mulD (BF := hHr.B) (BF' := hHr.B') (BG := hB.B' * (2 * (K + 1)))
    (BG' := B2r hB.B m * (2 * (K + 1)) + hB.B' * (hB.B' * (2 * (K + 1) * (2 * (K + 1))))) hHr.der hP
    (fun z hz => hHr.bF z hz) (fun z hz => hHr.bF' z hz)
    (fun z hz => nmul_mq (hB.bF' z (in_rB hsub z hz)) (norm_inv_le _ ⟨K, hlow z hz⟩))
    (fun z hz => bd_add (nmul_mq (G2r_bd hB hsub z hz) (norm_inv_le _ ⟨K, hlow z hz⟩))
      (nmul_mq (hB.bF' z (in_rB hsub z hz))
        (bd_neg (nmul_mq (hB.bF' z (in_rB hsub z hz)) (nmul_mq (norm_inv_le _ ⟨K, hlow z hz⟩) (norm_inv_le _ ⟨K, hlow z hz⟩))))))
  exact ⟨_, _, hL⟩

/-- **`∮_{∂r} h G'/G = 0`** for `G` bounded below on all of `r`. -/
theorem windh_zero {M : Nat} (hM : r.Bd M) (hM1 : 1 ≤ M) (hG : HoloR r G G') :
    Eqv (windh hHr hG (mK K) hM) (ofR (R.ofQ 0)) := by
  obtain ⟨D, ω, hD⟩ := momh_hasDeriv hB hsub hlow hHr
  have hD' : HasDerivOnD r.In (fun z _ => wFh h G G' (mK K) z) D ω :=
    hasDerivOnD_congr hD (fun z hz => mul_respects (eqv_refl _) (mul_respects (eqv_refl _)
      (eqv_symm (kern0_inv (Nat.le_refl _) (hlow z hz)))))
  have hFe : ∀ {a b : Cx}, Eqv a b → Eqv (wFh h G G' (mK K) a) (wFh h G G' (mK K) b) := fun e =>
    mul_respects (hHr.eF e) (mul_respects (hG.eF' e) (kern_respects 0 0 _ (hG.eF e)))
  have hU := (ucs_wFh hHr hG (mK K)).2
  have hC := rect_cauchy hFe hU hD' hM1 r (fun z hz => hz) hM
  exact eqv_trans (rint_congr _ _ hM hM (fun _ _ => eqv_refl _)) hC

end Zero

/-! ## Peeling the zeros off -/

/-- **`∮ h F′/F = 2πi h(z*) + ∮ h G′/G`** for a zero `z*` of `F` and the quotient `G = F/(z − z*)`. -/
theorem windh_div {r rB : Rct} {F F' h h' : Cx → Cx} (hF : HoloR r F F') (hB : HoloR rB F F') (hHB : HoloR rB h h')
    (hHr : HoloR r h h') {z0 : Cx} {L' : Nat}
    (hin : ∀ z, r.In z → R.Le (norm (z + -z0)) (R.ofQ (mq (L' + 1) * invSucc 3)))
    (hsub : ∀ z, R.Le (norm (z + -z0)) (R.ofQ (mq (4 * (L' + 1)))) → rB.In z)
    {M : Nat} (hM : r.Bd M) (hM1 : 1 ≤ M) {zs : Cx} (hzs : r.In zs) (h0 : Eqv (F zs) (ofR (R.ofQ 0)))
    {px py : Q} {E0 : Nat} (hpx : Q.Le (Q.abs px) (mq M)) (hpy : Q.Le (Q.abs py) (mq M))
    (hx1 : Q.Lt r.x1 (px + -invSucc E0)) (hx2 : Q.Lt (px + invSucc E0) r.x2)
    (hy1 : Q.Lt r.y1 (py + -invSucc E0)) (hy2 : Q.Lt (py + invSucc E0) r.y2)
    {δ : Q} {c' : Nat} (hδ : R.Le (norm (zs + -ctr px py)) (R.ofQ δ))
    (hdc : Q.Le (δ + invSucc c') (invSucc E0)) {c : Nat} (hlow : BdLowF r F c) :
    Eqv (windh hHr hF (2 * (2 * c + 1) + 1 + 1) hM)
      (c2pi * h zs + windh hHr (Gq_holo hB z0 L' hsub (hin zs hzs) hin) (2 * (2 * ((2 * M + 2 * M) * (c + 1) + c) + 1) + 1 + 1) hM) :=
  eqv_trans (windh_mul hHr hF (linHolo hM hzs) (Gq_holo hB z0 L' hsub (hin zs hzs) hin) hM
    (fun z hz => Gq_eq hB z0 L' hsub (hin zs hzs) h0 (hin z hz))
    (fun z hz => Gq_eq' hB z0 L' hsub (hin zs hzs) hin hM hzs h0 hF hz)
    (lin_low hx1 hx2 hy1 hy2 hδ hdc) (Gq_low hB z0 L' hsub (hin zs hzs) hin hM hzs h0 hM1 hlow) hlow)
    (add_respects (windh_lin hM hzs hx1 hx2 hy1 hy2 hδ hdc hHB z0 L' hsub hin hM1 hpx hpy hHr) (eqv_refl _))

/-- `Σ_{i<n} h(zᵢ)`, in the order the zeros are peeled. -/
def sumW {r : Rct} {M : Nat} (h : Cx → Cx) : (Nat → ZPt r M) → Nat → Cx
  | _, 0 => ofR (R.ofQ 0)
  | zs, n + 1 => h (zs 0).z + sumW h (fun i => zs (i + 1)) n

/-- The big squares are nested. -/
theorem sq_mono (x0 y0 : Q) (n K : Nat) :
    ∀ z, (bigSq x0 y0 (4 * pw32 n K - 1)).In z → (bigSq x0 y0 (4 * pw32 (n + 1) K - 1)).In z := fun z hz =>
  hsub_sq x0 y0 (n + 1) K z (R.le_trans (hin_sq x0 y0 n K z hz) (R.ofQ_le (q_quarter_le _)))

/-- **The iteration with the weight.** -/
theorem windh_iter2 {r : Rct} {M : Nat} (hM : r.Bd M) (hM1 : 1 ≤ M) {x0 y0 : Q} {K : Nat}
    (hin : ∀ z, r.In z → R.Le (norm (z + -ctr x0 y0)) (R.ofQ (mq (K + 1) * invSucc 3))) {A : Nat}
    {h h' : Cx → Cx} (hHr : HoloR r h h') :
    ∀ (n : Nat) {F F' : Cx → Cx} (hF : HoloR r F F') (_hB : HoloR (bigSq x0 y0 (4 * pw32 n K - 1)) F F')
      (_hHB : HoloR (bigSq x0 y0 (4 * pw32 n K - 1)) h h')
      (zs : Nat → ZPt r M) (_h0s : ∀ i, i < n → Eqv (F (zs i).z) (ofR (R.ofQ 0)))
      (_hap : ∀ i j, i < n → j < n → i ≠ j → R.Le (R.ofQ (invSucc A)) (norm ((zs i).z + -(zs j).z)))
      {c : Nat} (hlow : BdLowF r F c),
      ∃ (G G' : Cx → Cx) (hG : HoloR r G G') (_hGB : HoloR (bigSq x0 y0 (4 * pw32 0 K - 1)) G G') (cG : Nat)
        (_lG : BdLowF r G cG),
        Eqv (windI hF (2 * (2 * c + 1) + 1 + 1) hM) (c2pi * ofR (R.ofQ (mq n)) + windI hG (2 * (2 * cG + 1) + 1 + 1) hM) ∧
        Eqv (windh hHr hF (2 * (2 * c + 1) + 1 + 1) hM)
          (c2pi * sumW h zs n + windh hHr hG (2 * (2 * cG + 1) + 1 + 1) hM)
  | 0, F, F', hF, hB, _, _, _, _, c, hlow =>
    ⟨F, F', hF, hB, c, hlow, zero_sum_alg _, zero_sum_alg _⟩
  | n + 1, F, F', hF, hB, hHB, zs, h0s, hap, c, hlow => by
    have hin' := hin_lift hin (n + 1)
    have hsub' := hsub_sq x0 y0 (n + 1) K
    have h00 := h0s 0 (Nat.succ_pos n)
    have e1 := windh_div hF hB hHB hHr hin' hsub' hM hM1 (zs 0).hz h00 (zs 0).hpx (zs 0).hpy (zs 0).hx1 (zs 0).hx2
      (zs 0).hy1 (zs 0).hy2 (zs 0).hδ (zs 0).hdc hlow
    have ew := wind_div hF hB hin' hsub' hM hM1 (zs 0).hz h00 (zs 0).hpx (zs 0).hpy (zs 0).hx1 (zs 0).hx2 (zs 0).hy1 (zs 0).hy2
      (zs 0).hδ (zs 0).hdc hlow
    have hG := Gq_holo hB (ctr x0 y0) (Lv (n + 1) K) hsub' (hin' _ (zs 0).hz) (hin_sq x0 y0 n K)
    have hHB' := hHB.restrict (sq_mono x0 y0 n K)
    have h0s' : ∀ i, i < n → Eqv (Gq hB (ctr x0 y0) (Lv (n + 1) K) hsub' (hin' _ (zs 0).hz) (zs (i + 1)).z) (ofR (R.ofQ 0)) :=
      fun i hi => zero_of_mul_apart ⟨A, hap (i + 1) 0 (by omega) (Nat.succ_pos n) (Nat.succ_ne_zero i)⟩
        (eqv_trans (eqv_symm (Gq_eq hB (ctr x0 y0) (Lv (n + 1) K) hsub' (hin' _ (zs 0).hz) h00 (hin' _ (zs (i + 1)).hz)))
          (h0s (i + 1) (by omega)))
    have hap' : ∀ i j, i < n → j < n → i ≠ j → R.Le (R.ofQ (invSucc A)) (norm ((zs (i + 1)).z + -(zs (j + 1)).z)) :=
      fun i j hi hj hij => hap (i + 1) (j + 1) (by omega) (by omega) (by omega)
    have hlow' := Gq_low hB (ctr x0 y0) (Lv (n + 1) K) hsub' (hin' _ (zs 0).hz) hin' hM (zs 0).hz h00 hM1 hlow
    obtain ⟨G, G', hG2, hGB, cG, lG, hw, hw1⟩ := windh_iter2 hM hM1 hin hHr n
      (Gq_holo hB (ctr x0 y0) (Lv (n + 1) K) hsub' (hin' _ (zs 0).hz) hin') hG hHB' (fun i => zs (i + 1)) h0s' hap' hlow'
    refine ⟨G, G', hG2, hGB, cG, lG, ?_, ?_⟩
    · exact eqv_trans ew (eqv_trans (add_respects (eqv_refl _) hw) (c2pi_succ_alg n _))
    · exact eqv_trans e1 (eqv_trans (add_respects (eqv_refl _) hw1) (sum_split_alg _ _ _))

/-- **The weighted argument principle.** If the winding number of `F` around `∂r` equals the number `n` of listed apart
  zeros, then `∮_{∂r} h F'/F dz = 2πi Σ_{i<n} h(zᵢ)` for every `h` holomorphic on the big square. -/
theorem windh_exact {r : Rct} {M : Nat} (hM : r.Bd M) (hM1 : 1 ≤ M) {x0 y0 : Q} {K : Nat}
    (hin : ∀ z, r.In z → R.Le (norm (z + -ctr x0 y0)) (R.ofQ (mq (K + 1) * invSucc 3))) {A : Nat}
    {h h' : Cx → Cx} (hHr : HoloR r h h') (n : Nat) {F F' : Cx → Cx} (hF : HoloR r F F')
    (hB : HoloR (bigSq x0 y0 (4 * pw32 n K - 1)) F F') (hHB : HoloR (bigSq x0 y0 (4 * pw32 n K - 1)) h h')
    (zs : Nat → ZPt r M) (h0s : ∀ i, i < n → Eqv (F (zs i).z) (ofR (R.ofQ 0)))
    (hap : ∀ i j, i < n → j < n → i ≠ j → R.Le (R.ofQ (invSucc A)) (norm ((zs i).z + -(zs j).z)))
    {c : Nat} (hlow : BdLowF r F c) (hn : Eqv (windI hF (2 * (2 * c + 1) + 1 + 1) hM) (c2pi * ofR (R.ofQ (mq n)))) :
    Eqv (windh hHr hF (2 * (2 * c + 1) + 1 + 1) hM) (c2pi * sumW h zs n) := by
  obtain ⟨G, G', hG, hGB, cG, lG, hw, hw1⟩ := windh_iter2 hM hM1 hin hHr n hF hB hHB zs h0s hap hlow
  have hz : Eqv (windI hG (2 * (2 * cG + 1) + 1 + 1) hM) (ofR (R.ofQ 0)) := cancel_left_alg (eqv_trans (eqv_symm hn) hw)
  have hz' : Eqv (windI hG (2 * (2 * (2 * cG + 1) + 1) + 1 + 1) hM) (c2pi * ofR (R.ofQ (mq 0))) :=
    eqv_trans (windI_mod hG (c := cG) (by omega) (Nat.le_refl _) hM lG) (eqv_trans hz c2pi_zero)
  obtain ⟨K', hK'⟩ := wind_zero_low hGB (ctr x0 y0) (Lv 0 K) (hsub_sq x0 y0 0 K) hG (hin_lift hin 0) (Nat.le_refl _)
    hM hM1 lG hz'
  have hlow2 : ∀ z, r.In z → R.Le (R.ofQ (invSucc (K' + cG))) (norm (G z)) := fun z hz =>
    R.le_trans (R.ofQ_le (invSucc_anti (Nat.le_add_right _ _))) (hK' z hz)
  have h0 := windh_zero hGB (db_bigSq hin) hlow2 hHr hM hM1 hG
  have hm := windh_mod hHr hG (c := cG) (E1 := 2 * (2 * cG + 1) + 1) (E2 := 2 * (2 * (K' + cG) + 1) + 1) (Nat.le_refl _)
    (by omega) hM lG
  exact eqv_trans hw1 (add_zero_r1 (eqv_trans hm h0))

/-! ## The special cases and the instance for `ξ` -/

/-- The constant weight `1`. -/
def holoOne (r : Rct) : HoloR r (fun _ => ofR (R.ofQ 1)) (fun _ => ofR (R.ofQ 0)) :=
  ⟨fun k => k, fun k => k, fun k => k, 1, 0,
    fun k z w _ _ _ => R.le_of_eqv_of_le (norm_zero_eqv (CE.eqv [w] (e1 := .add (.add (.const 1) (.neg (.const 1)))
        (.neg (.mul (.const 0) (.var 0)))) (e2 := .const 0) (fun v => by cering) (fun v => by cering)))
      (R.mul_nonneg (R.ofQ_le (invSucc_nonneg k)) (norm_nonneg w)),
    fun k _ _ _ _ _ => R.le_of_eqv_of_le (norm_zero_eqv one_sub_one_alg) (R.ofQ_le (invSucc_nonneg k)),
    fun k _ _ _ _ _ => R.le_of_eqv_of_le (norm_zero_eqv (sub_self_zero _)) (R.ofQ_le (invSucc_nonneg k)),
    fun _ _ => norm_one_le1, fun _ _ => R.le_of_eqv (norm_zero_eqv (eqv_refl _)),
    fun _ => eqv_refl _, fun _ => eqv_refl _⟩

/-- **`h ≡ 1`**: the weighted integral is the winding integral. -/
theorem windh_one {r : Rct} {F F' : Cx → Cx} (hF : HoloR r F F') (m : Nat) {M : Nat} (hM : r.Bd M) :
    Eqv (windh (holoOne r) hF m hM) (windI hF m hM) :=
  rint_congr _ _ hM hM (fun _ _ => one_mul_eqv _)

/-- The linear weight `z − c₀`. -/
def holoLin0 {r : Rct} {M : Nat} (hM : r.Bd M) (c0 : Cx) {Bc : Nat} (hc : R.Le (norm c0) (R.ofQ (mq Bc))) :
    HoloR r (fun z => z + -c0) (fun _ => ofR (R.ofQ 1)) :=
  ⟨fun k => k, fun k => k, fun k => k, M + M + Bc, 1,
    fun k z w _ _ _ => R.le_of_eqv_of_le (norm_zero_eqv (lin_der_alg z w c0))
      (R.mul_nonneg (R.ofQ_le (invSucc_nonneg k)) (norm_nonneg w)),
    fun _ z w _ _ hle => R.le_of_eqv_of_le (norm_respects (lin_sub_alg z w c0)) hle,
    fun k _ _ _ _ _ => R.le_of_eqv_of_le (norm_zero_eqv one_sub_one_alg) (R.ofQ_le (invSucc_nonneg k)),
    fun z hz => lin0_bd hM hc hz, fun _ _ => norm_one_le1,
    fun e => add_respects e (eqv_refl _), fun _ => eqv_refl _⟩

/-- **`h(z) = z − c₀`**: the weighted integral is the first moment `Cx.wind1`. -/
theorem windh_lin0 {r : Rct} {F F' : Cx → Cx} (hF : HoloR r F F') (m : Nat) {M : Nat} (hM : r.Bd M) (c0 : Cx) {Bc : Nat}
    (hc : R.Le (norm c0) (R.ofQ (mq Bc))) :
    Eqv (windh (holoLin0 hM c0 hc) hF m hM) (wind1 hF m hM c0 hc) :=
  rint_congr _ _ hM hM (fun _ _ => eqv_refl _)

/-- **The weighted argument principle for `ξ`**: `∮_{∂r} h ξ'/ξ = 2πi Σ_{i<n} h(ρᵢ)` when the `n` listed apart zeros
  `ρᵢ` exhaust the winding number. -/
theorem windh_exact_xi {r : Rct} {M : Nat} (hM : r.Bd M) (hM1 : 1 ≤ M) {x0 y0 : Q} {K : Nat}
    (hin : ∀ z, r.In z → R.Le (norm (z + -ctr x0 y0)) (R.ofQ (mq (K + 1) * invSucc 3))) {A : Nat}
    {h h' : Cx → Cx} (hHr : HoloR r h h') (n : Nat) {MB : Nat} (hMB : (bigSq x0 y0 (4 * pw32 n K - 1)).Bd MB)
    (hHB : HoloR (bigSq x0 y0 (4 * pw32 n K - 1)) h h')
    (zs : Nat → ZPt r M) (h0s : ∀ i, i < n → Eqv (Xi (zs i).z) (ofR (R.ofQ 0)))
    (hap : ∀ i j, i < n → j < n → i ≠ j → R.Le (R.ofQ (invSucc A)) (norm ((zs i).z + -(zs j).z)))
    {c : Nat} (hlow : BdLowF r Xi c)
    (hn : Eqv (windI (xiHolo hM) (2 * (2 * c + 1) + 1 + 1) hM) (c2pi * ofR (R.ofQ (mq n)))) :
    Eqv (windh hHr (xiHolo hM) (2 * (2 * c + 1) + 1 + 1) hM) (c2pi * sumW h zs n) :=
  windh_exact hM hM1 hin hHr n (xiHolo hM) (xiHolo hMB) hHB zs h0s hap hlow hn

end Cx

end TDLean.Constructive
