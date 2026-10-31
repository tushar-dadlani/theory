/-
  TDLean.Constructive.CxRgtWeightL -- **the weighted right side with edge-local lower bounds, and the bound of `W`**
  (W637, Turing's bound TB5, part 24).

  `Cx.rgt_weighted_bd` (W625) asked for `|ξ| ≥ 1/(c+1)` on the whole rectangle, although it uses the bound only on the
  right edge `x₂ + it` (through the sub-rectangles `[x₁, x₂] × [s, t]` and `Cx.rgt_xi_sub_g`); on Turing's rectangle
  `ξ` has zeros inside. `Cx.rgt_int_subL` and `Cx.rgt_weighted_bdL` ask for the bounds on the edge only (an edge point
  of a sub-rectangle is an edge point of the rectangle, `Cx.vp_clamp_eqv`).

  `Cx.w_diff_bd`: for the weighted right-side integrals of `ξ` and `G` with any kernel indices above their lower
  bounds (as they occur in `Cx.turing_moment_inst`),
    **`|∫_{y₁}^{y₂} (t − b) Re(ξ'/ξ)(x₂ + it) − ∫_{y₁}^{y₂} (t − b) Re(G'/G)(x₂ + it)| ≤ (|y₂ − b| + |y₁ − b| + |y₂ − y₁|)·4/2^n`**
  when `2x₂ ≥ n + 2` — the term `W` of Turing's bound is `O(2^{−n})`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxRgtWeight

namespace TDLean.Constructive

open Q

namespace Cx

/-- An edge point of the sub-rectangle `[x₁, x₂] × [s, t]` is an edge point of `r`. -/
theorem vp_clamp_eqv {x y1 y2 s t : Q} (h1 : Q.Le y1 s) (hst : Q.Lt s t) (h2 : Q.Le t y2) (τ : R) :
    Eqv (vp x y1 y2 (R.clampQ s t τ)) (vp x s t τ) :=
  ⟨R.eqv_refl _, R.clampQ_eqv (R.le_trans (R.ofQ_le h1) (R.clampQ_lo _ _ _))
    (R.le_trans (R.clampQ_hi (Q.le_of_lt hst) _) (R.ofQ_le h2))⟩

section
variable {j S kj : Nat} {rC r : Rct} (hC : ∀ w, rC.In w → GD j S w) {m : Nat}
  (hsub : ∀ z, r.In z → ∀ w, DB z m w → rC.In w) (hFDj : ∀ w, r.In w → FD j S kj w)
  {M : Nat} (hM : r.Bd M) {k : Nat} (h14 : Q.Le (invSucc 3) r.x2) (hk : Q.Le (invSucc k) (r.x2 + -invSucc 1))
  (hσ : Q.Le (mq sig0) (r.x2 + r.x2)) (E : Nat)

include hsub hFDj in
/-- **On every sub-rectangle, `∫ₛᵗ h = Ψ(t) − Ψ(s)`**, with lower bounds on the right edge only. -/
theorem rgt_int_subL (hM1 : 1 ≤ M) {c : Nat} (hE : 2 * (2 * c + 1) + 1 ≤ E)
    (hlowX : ∀ t, R.Le (R.ofQ (invSucc c)) (norm (Xi (vp r.x2 r.y1 r.y2 t))))
    (hlowG : ∀ t, R.Le (R.ofQ (invSucc c)) (norm (GmT hC (vp r.x2 r.y1 r.y2 t))))
    (he : Q.Le (invSucc 1) (r.x2 + -invSucc 1)) (hZ : Q.Le (mq Z0) r.x2)
    {s t : Q} (hs : Q.Le (Q.abs s) (mq M)) (ht : Q.Le (Q.abs t) (mq M)) (h1 : Q.Le r.y1 s) (hst : Q.Lt s t)
    (h2 : Q.Le t r.y2) :
    R.Eqv (R.integral (rgtH_uc hC hsub hM E) hs ht) (rgtPsi hM h14 hk hσ (R.ofQ t) + -rgtPsi hM h14 hk hσ (R.ofQ s)) := by
  have hx1 := Q.le_of_lt r.hx
  have hM' : (subR r s t hst).Bd M := ⟨hM.x1, hM.x2, hs, ht⟩
  have hsub' : ∀ z, (subR r s t hst).In z → ∀ w, DB z m w → rC.In w := fun z hz => hsub z (subR_in h1 h2 hz)
  have hFDj' : ∀ w, (subR r s t hst).In w → FD j S kj w := fun w hw => hFDj w (subR_in h1 h2 hw)
  have key := (rgt_xi_sub_g hC hsub' hFDj' hM' hM1 hE
    (fun τ => R.le_of_le_of_eqv (hlowX (R.clampQ s t τ)) (norm_respects (Xi_respects (vp_clamp_eqv h1 hst h2 τ))))
    (fun τ => R.le_of_le_of_eqv (hlowG (R.clampQ s t τ)) (norm_respects (GmT_resp hC (vp_clamp_eqv h1 hst h2 τ))))
    h14 hk he hZ hσ).2
  have uX := vp_uci ((xiHolo hM').ucs (E + 1)).2 (r := subR r s t hst) hx1 (Q.le_refl _) M
  have uG := vp_uci ((gfHolo hC hsub').ucs (E + 1)).2 (r := subR r s t hst) hx1 (Q.le_refl _) M
  have vq : ∀ q, Q.Le s q → Q.Le q t → Eqv (vp r.x2 s t (R.ofQ q)) (vp r.x2 r.y1 r.y2 (R.ofQ q)) := fun q hq1 hq2 =>
    ⟨R.eqv_refl _, R.eqv_trans (clamp_self hq1 hq2) (R.eqv_symm (clamp_self (Q.le_trans h1 hq1) (Q.le_trans hq2 h2)))⟩
  have eI := R.integral_sub_congr_on (imUCI uX) (imUCI uG) (rgtH_uc hC hsub hM E) (Q.le_of_lt hst) hs ht
    fun q hq1 hq2 => R.add_respects
      (R.eqv_trans (im_mul_cI _) (mul_respects (Xid_respects (vq q hq1 hq2))
        (kern_respects 0 0 _ (Xi_respects (vq q hq1 hq2)))).1)
      (R.neg_respects (R.eqv_trans (im_mul_cI _) (mul_respects (GmTD_resp hC (vq q hq1 hq2))
        (kern_respects 0 0 _ (GmT_resp hC (vq q hq1 hq2)))).1))
  have Ct := FD_cdom (vp_FD hM' hM'.x2 h14 hk (Q.le_of_lt hst) (Q.le_refl t))
  have Cs := FD_cdom (vp_FD hM' hM'.x2 h14 hk (Q.le_refl s) (Q.le_of_lt hst))
  have eΨt : R.Eqv (rgtPsi hM h14 hk hσ (R.ofQ t)) (zlogR hM' h14 hk hσ t (Q.le_of_lt hst) (Q.le_refl _)).im :=
    (lg_resp _ _ (zetaC_resp (FD_cdom (vpR_FD hM h14 hk (R.ofQ t))) Ct
      (add_respects (eqv_symm (vq t (Q.le_of_lt hst) (Q.le_refl t))) (eqv_symm (vq t (Q.le_of_lt hst) (Q.le_refl t)))))).2
  have eΨs : R.Eqv (rgtPsi hM h14 hk hσ (R.ofQ s)) (zlogR hM' h14 hk hσ s (Q.le_refl _) (Q.le_of_lt hst)).im :=
    (lg_resp _ _ (zetaC_resp (FD_cdom (vpR_FD hM h14 hk (R.ofQ s))) Cs
      (add_respects (eqv_symm (vq s (Q.le_refl s) (Q.le_of_lt hst))) (eqv_symm (vq s (Q.le_refl s) (Q.le_of_lt hst)))))).2
  refine R.eqv_trans eI (R.eqv_trans (R.eqv_trans (R.add_respects (R.eqv_symm (intI_im uX hs ht))
    (R.neg_respects (R.eqv_symm (intI_im uG hs ht)))) (R.eqv_trans (R.eqv_symm (im_add_neg _ _)) key)) ?_)
  exact R.eqv_trans (im_add_neg _ _) (R.add_respects (R.eqv_symm eΨt) (R.neg_respects (R.eqv_symm eΨs)))

include hsub hFDj h14 hk hσ in
/-- **The weighted right side is `O(2^{−n})`**, with lower bounds on the right edge only. -/
theorem rgt_weighted_bdL (hM1 : 1 ≤ M) {c : Nat} (hE : 2 * (2 * c + 1) + 1 ≤ E)
    (hlowX : ∀ t, R.Le (R.ofQ (invSucc c)) (norm (Xi (vp r.x2 r.y1 r.y2 t))))
    (hlowG : ∀ t, R.Le (R.ofQ (invSucc c)) (norm (GmT hC (vp r.x2 r.y1 r.y2 t))))
    (he : Q.Le (invSucc 1) (r.x2 + -invSucc 1)) (hZ : Q.Le (mq Z0) r.x2)
    {n : Nat} (hn : 2 ≤ n) (hσn : Q.Le (mq (2 + n)) (r.x2 + r.x2)) {b : Q} {Bb : Nat} (hb0 : Q.Le (Q.abs b) (mq Bb))
    {ωW : Nat → Nat} (hW : R.UCOn (fun x => (x + -R.ofQ b) * rgtH hC r E x) M ωW) :
    R.Le (R.abs (R.integral hW hM.y1 hM.y2))
      ((R.abs (R.ofQ r.y2 + -R.ofQ b) * (R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1))) +
        R.abs (R.ofQ r.y1 + -R.ofQ b) * (R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1)))) +
        (R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1))) * R.ofQ (Q.abs (r.y2 - r.y1))) := by
  have hD := R.hasDerivIQ_of_int_lt (rgtH_uc hC hsub hM E) hM.y1 hM.y2 (R.ofQ_le (ofInt_nonneg _))
    (fun y _ => rgtH_bd hC hsub hM E y) (fun _ _ e => rgtH_resp hC E e) (fun _ _ e => rgtPsi_resp hM h14 hk hσ e)
    (fun s t hs ht h1 hst h2 => rgt_int_subL hC hsub hFDj hM h14 hk hσ E hM1 hE hlowX hlowG he hZ hs ht h1 hst h2)
  exact R.integral_lin_weight_bd (rgtPsi_uc hM h14 hk hσ M) hW (Q.le_of_lt r.hy) hM.y1 hM.y2 hD
    (fun _ _ e => rgtPsi_resp hM h14 hk hσ e)
    (fun t h1 h2 => lin_bdQ hb0 (R.abs_ofQ_le (abs_between h1 h2 hM.y1 hM.y2)))
    (fun t _ _ => rgtH_bd hC hsub hM E (R.ofQ t))
    (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _))))
    (rgtPsi_bd hM h14 hk hσ hn hσn)

theorem w_lin_alg (x A B : R) : R.Eqv (x * A + -(x * B)) (x * (A + -B)) :=
  RE.eqv [x, A, B] (e1 := .add (.mul (.var 0) (.var 1)) (.neg (.mul (.var 0) (.var 2))))
    (e2 := .mul (.var 0) (.add (.var 1) (.neg (.var 2)))) fun v => by qringc

include hsub hFDj h14 hk hσ in
/-- **The term `W` of Turing's bound**: the weighted right sides of `ξ` and of `G` differ by `O(2^{−n})`. -/
theorem w_diff_bd (hM1 : 1 ≤ M) {cX cG E1 E2 : Nat} (hE1 : 2 * (2 * cX + 1) + 1 ≤ E1)
    (hE2 : 2 * (2 * cG + 1) + 1 ≤ E2)
    (hlowX : ∀ t, R.Le (R.ofQ (invSucc cX)) (norm (Xi (vp r.x2 r.y1 r.y2 t))))
    (hlowG : ∀ t, R.Le (R.ofQ (invSucc cG)) (norm (GmT hC (vp r.x2 r.y1 r.y2 t))))
    (he : Q.Le (invSucc 1) (r.x2 + -invSucc 1)) (hZ : Q.Le (mq Z0) r.x2)
    {n : Nat} (hn : 2 ≤ n) (hσn : Q.Le (mq (2 + n)) (r.x2 + r.x2)) {b : Q} {Bb : Nat} (hb0 : Q.Le (Q.abs b) (mq Bb))
    {ωX ωG : Nat → Nat}
    (hWX : R.UCOn (fun t => (t + -R.ofQ b) * (wF Xi Xid (E1 + 1) (vp r.x2 r.y1 r.y2 t)).re) M ωX)
    (hWG : R.UCOn (fun t => (t + -R.ofQ b) * (wF (GmT hC) (GmTD hC) (E2 + 1) (vp r.x2 r.y1 r.y2 t)).re) M ωG) :
    R.Le (R.abs (R.integral hWX hM.y1 hM.y2 + -R.integral hWG hM.y1 hM.y2))
      ((R.abs (R.ofQ r.y2 + -R.ofQ b) * (R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1))) +
        R.abs (R.ofQ r.y1 + -R.ofQ b) * (R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1)))) +
        (R.ofQ (mq 2) * R.ofQ (mq 2 * invSucc (2 ^ n - 1))) * R.ofQ (Q.abs (r.y2 - r.y1))) := by
  have hE : 2 * (2 * (cX + cG) + 1) + 1 ≤ 2 * (2 * (cX + cG) + 1) + 1 := Nat.le_refl _
  have hEX : 2 * (2 * cX + 1) + 1 ≤ 2 * (2 * (cX + cG) + 1) + 1 := by omega
  have hEG : 2 * (2 * cG + 1) + 1 ≤ 2 * (2 * (cX + cG) + 1) + 1 := by omega
  have lX : ∀ t, R.Le (R.ofQ (invSucc (cX + cG))) (norm (Xi (vp r.x2 r.y1 r.y2 t))) := fun t =>
    R.le_trans (R.ofQ_le (invSucc_anti (Nat.le_add_right _ _))) (hlowX t)
  have lG : ∀ t, R.Le (R.ofQ (invSucc (cX + cG))) (norm (GmT hC (vp r.x2 r.y1 r.y2 t))) := fun t =>
    R.le_trans (R.ofQ_le (invSucc_anti (Nat.le_add_left _ _))) (hlowG t)
  have hW := R.ucOn_mul (R.ucOn_lin b M) (rgtH_uc hC hsub hM (2 * (2 * (cX + cG) + 1) + 1))
    (fun x hx => lin_bdQ hb0 hx) (fun x _ => rgtH_bd hC hsub hM _ x)
  have hB := rgt_weighted_bdL hC hsub hFDj hM h14 hk hσ _ hM1 hE lX lG he hZ hn hσn hb0 hW
  have eq := R.integral_sub_congr_on hWX hWG hW (Q.le_of_lt r.hy) hM.y1 hM.y2 fun q _ _ =>
    R.eqv_trans (w_lin_alg _ _ _) (R.mul_respects (R.eqv_refl _) (R.add_respects
      (mul_respects (eqv_refl _) (eqv_trans (kern0_inv hE1 (hlowX (R.ofQ q)))
        (eqv_symm (kern0_inv hEX (hlowX (R.ofQ q)))))).1
      (R.neg_respects (mul_respects (eqv_refl _) (eqv_trans (kern0_inv hE2 (hlowG (R.ofQ q)))
        (eqv_symm (kern0_inv hEG (hlowG (R.ofQ q)))))).1)))
  exact R.le_of_eqv_of_le (R.abs_respects (R.eqv_symm eq)) hB

end

end Cx

end TDLean.Constructive
