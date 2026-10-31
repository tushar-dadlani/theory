/-
  TDLean.Constructive.CxGamLeft -- **`G = K e^{L}` everywhere, and the `Γ`-factor along the critical line** (W626,
  Turing's bound TB5, part 13).

  * **`G(w) = 2w(w − ½)π^{−w}Γ(w) = K e^{L(w)}`** with the continuous logarithm `L = Lxi` (`Cx.gm_ratio`): the proof of
    `Cx.xi_ratio` without the `ζ` factor (Stirling `Γ = K₀ e^{Sx}`, `w = e^{log w}`, `w − ½ = ū e^{log(u(w − ½))}`), so it
    holds on the critical line too, where `ξ/ζ` is undefined at the zeros of `ζ`;
  * the left edge `Re w = x₁` (`x₁ ≥ 1/6`) at heights `≥ max(Z₀, 1/(e'+1))`: strip domain (`Cx.vp_FDl`), `|w| ≥ Z₀`
    (`Cx.vp_Zl`), and `−i(w − ½)` in the log domain (`Cx.vp_LDmi`);
  * **`∫_{left} G'/G dw = L(x₁ + iy₂) − L(x₁ + iy₁)`** with the rotation `u = −i` (`Cx.gf_lft`, by `Cx.log_ratio_K` against
    the constant path `1`). On `x₁ = 1/4` its imaginary part is the change of `Im L(¼ + it)`, i.e. of `θ`, along the
    critical line.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxGamRight

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- **`G = K e^{L}`** on the strip domain, with no condition on `ζ`. -/
theorem gm_ratio {j S k e' S' j0 S0 : Nat} {u ub w w0 : Cx} (hu : Eqv (ub * u) (ofR (R.ofQ 1)))
    (hw : FD (2 * j + 1) S k w) (h2 : LD e' S' (u * (w + -hf))) (hZ : R.Le (R.ofQ (mq Z0)) (norm w))
    (hd0 : R.Le (R.ofQ (invSucc (2 * j0 + 1))) w0.re) (hS0 : R.Le (norm w0) (R.ofQ (mq S0)))
    (hZ0 : R.Le (R.ofQ (mq Z0)) (norm w0)) :
    Eqv (GFd (2 * j + 1) S w (FD_gd hw)) ((ofR (R.ofQ 2) * ub * (Gam (2 * j0 + 1) S0 w0 hd0 hS0 * exp (-Sx w0 hd0 hZ0))) *
      exp (Lxi u w ⟨hw.1, hw.2.1⟩ h2 hZ)) := by
  have hG := stirling_exp (j := j) (j0 := j0) hw.1 hd0 hw.2.1 hS0 hZ hZ0
  have e1 := Cx.exp_log w (R.posBound_of_ge (2 * j + 1) hw.1)
  have e2 := Cx.exp_log (u * (w + -hf)) (R.posBound_of_ge e' h2.1)
  have hH : Eqv (w + -hf) (ub * exp (lgD e' S' _ h2)) :=
    eqv_symm (eqv_trans (mul_respects (eqv_refl _) e2) (eqv_trans (uass_alg _ _ _)
      (eqv_trans (mul_respects hu (eqv_refl _)) (one_mul_eqv' _))))
  have hL : Eqv (exp (Lxi u w ⟨hw.1, hw.2.1⟩ h2 hZ))
      (((exp (lgD (2 * j + 1) S w ⟨hw.1, hw.2.1⟩) * exp (lgD e' S' _ h2)) * exp (-(w * ofR R.lpi))) *
        exp (Sx w hw.1 hZ)) :=
    eqv_trans (exp_add _ _) (mul_respects (eqv_trans (exp_add _ _) (mul_respects (exp_add _ _) (eqv_refl _)))
      (eqv_refl _))
  refine eqv_trans (mul_respects (mul_respects (eqv_refl _) (mul_respects (eqv_symm e1) hH))
    (mul_respects (eqv_refl _) hG)) (eqv_trans (rearr_alg _ _ _ _ _ _ _) ?_)
  exact mul_respects (eqv_refl _) (eqv_symm hL)

/-- `G` does not depend on the strip parameters. -/
theorem GFd_resp2 {j S j' S' : Nat} {a b : Cx} (ha : GD j S a) (hb : GD j' S' b) (e : Eqv a b) :
    Eqv (GFd j S a ha) (GFd j' S' b hb) :=
  mul_respects (mul_respects (eqv_refl _) (mul_respects e (add_respects e (eqv_refl _))))
    (mul_respects (exp_respects (neg_respects (mul_respects e (eqv_refl _)))) (Gam_resp e _ _ _ _))

/-! ## The left edge -/

section
variable {r : Rct} {M : Nat} (hM : r.Bd M)

include hM in
/-- A point of the left edge (`Re w = x₁ ≥ 1/6`, `Im w ≥ 1/(k+1)`) is in the strip domain. -/
theorem vp_FDl {k : Nat} (h6 : Q.Le (invSucc (2 * 2 + 1)) r.x1) (hk : Q.Le (invSucc k) r.y1) {s : Q}
    (h1 : Q.Le r.y1 s) (h2 : Q.Le s r.y2) : FD (2 * 2 + 1) (M + M) k (vp r.x1 r.y1 r.y2 (R.ofQ s)) :=
  ⟨pt_re_ge (vp_re_eqv r.x1 r.y1 r.y2 (R.ofQ s)) h6,
   ptq_norm (vp_re_eqv r.x1 r.y1 r.y2 (R.ofQ s)) (vp_im_eqv h1 h2) hM.x1 (abs_between h1 h2 hM.y1 hM.y2),
   pt_im_le_norm (ptq_half_im (z := vp r.x1 r.y1 r.y2 (R.ofQ s)) (vp_im_eqv h1 h2))
     (Q.le_trans (Q.le_trans hk h1) (le_abs_self s))⟩

theorem vp_Zl (hZ : Q.Le (mq Z0) r.y1) {s : Q} (h1 : Q.Le r.y1 s) (h2 : Q.Le s r.y2) :
    R.Le (R.ofQ (mq Z0)) (norm (vp r.x1 r.y1 r.y2 (R.ofQ s))) :=
  pt_im_le_norm (z := vp r.x1 r.y1 r.y2 (R.ofQ s)) (vp_im_eqv h1 h2) (Q.le_trans (Q.le_trans hZ h1) (le_abs_self s))

include hM in
/-- The left-edge rotation `−i(w − ½)` lands in the log domain. -/
theorem vp_LDmi {e : Nat} (he : Q.Le (invSucc e) r.y1) {s : Q} (h1 : Q.Le r.y1 s) (h2 : Q.Le s r.y2) :
    LD e (M + M + 1) (-cI * (vp r.x1 r.y1 r.y2 (R.ofQ s) + -hf)) :=
  ⟨R.le_trans (R.ofQ_le (Q.le_trans he h1))
     (R.le_of_eqv (R.eqv_symm (rot_mi_re (z := vp r.x1 r.y1 r.y2 (R.ofQ s)) (vp_im_eqv h1 h2)))),
   rot_norm norm_mcI_le1 (ptq_norm (vp_re_eqv r.x1 r.y1 r.y2 (R.ofQ s)) (vp_im_eqv h1 h2) hM.x1
     (abs_between h1 h2 hM.y1 hM.y2))⟩

/-- The change of `L` along the left edge. -/
abbrev dLL {k e : Nat} (h6 : Q.Le (invSucc (2 * 2 + 1)) r.x1) (hk : Q.Le (invSucc k) r.y1)
    (he : Q.Le (invSucc e) r.y1) (hZ : Q.Le (mq Z0) r.y1) : Cx :=
  Lxi (-cI) (vp r.x1 r.y1 r.y2 (R.ofQ r.y2))
      ⟨(vp_FDl hM h6 hk (Q.le_of_lt r.hy) (Q.le_refl _)).1, (vp_FDl hM h6 hk (Q.le_of_lt r.hy) (Q.le_refl _)).2.1⟩
      (vp_LDmi hM he (Q.le_of_lt r.hy) (Q.le_refl _)) (vp_Zl hZ (Q.le_of_lt r.hy) (Q.le_refl _)) +
    -Lxi (-cI) (vp r.x1 r.y1 r.y2 (R.ofQ r.y1))
      ⟨(vp_FDl hM h6 hk (Q.le_refl _) (Q.le_of_lt r.hy)).1, (vp_FDl hM h6 hk (Q.le_refl _) (Q.le_of_lt r.hy)).2.1⟩
      (vp_LDmi hM he (Q.le_refl _) (Q.le_of_lt r.hy)) (vp_Zl hZ (Q.le_refl _) (Q.le_of_lt r.hy))

/-- The left-edge integral of `g` (with the factor `i` of `dw`). -/
abbrev rLft {g : Cx → Cx} {ω : Nat → Nat} (hF : UCS r.In g ω) : Cx :=
  intI (fun t => g (vp r.x1 r.y1 r.y2 t) * cI) (vp_uci hF (Q.le_refl _) (Q.le_of_lt r.hx) M) hM.y1 hM.y2

end

section
variable {j S : Nat} {rC r : Rct} (hC : ∀ w, rC.In w → GD j S w) {m : Nat}
  (hsub : ∀ z, r.In z → ∀ w, DB z m w → rC.In w)

include hsub in
/-- **The left edge for `G`: `∫ G'/G dw = L(top) − L(bottom)`** with the rotation `−i`. -/
theorem gf_lft {M : Nat} (hM : r.Bd M) (hM1 : 1 ≤ M) {c E' : Nat} (hE : 2 * (2 * c + 1) + 1 ≤ E')
    (hlow : ∀ t, R.Le (R.ofQ (invSucc c)) (norm (GmT hC (vp r.x1 r.y1 r.y2 t))))
    {k e : Nat} (h6 : Q.Le (invSucc (2 * 2 + 1)) r.x1) (hk : Q.Le (invSucc k) r.y1)
    (he : Q.Le (invSucc e) r.y1) (hZ : Q.Le (mq Z0) r.y1) :
    Eqv (rLft hM ((gfHolo hC hsub).ucs (E' + 1)).2) (dLL hM h6 hk he hZ) := by
  have hx1 := Q.le_of_lt r.hx
  have hk' : ∀ t, Eqv (wF (GmT hC) (GmTD hC) (E' + 1) (vp r.x1 r.y1 r.y2 t) * cI)
      ((GmTD hC (vp r.x1 r.y1 r.y2 t) * cI) * inv (GmT hC (vp r.x1 r.y1 r.y2 t)) ⟨c, hlow t⟩) :=
    fun t => eqv_trans (mul_respects (mul_respects (eqv_refl _) (kern0_inv hE (hlow t))) (eqv_refl _)) (ci_alg _ _)
  have hgu1 := uci_congr (vp_uci ((gfHolo hC hsub).ucs (E' + 1)).2 (Q.le_refl _) hx1 M) hk'
  have FDs := fun (s : Q) (h1 : Q.Le r.y1 s) (h2 : Q.Le s r.y2) => vp_FDl hM h6 hk h1 h2
  have P := log_ratio_K (γ1 := fun t => GmT hC (vp r.x1 r.y1 r.y2 t))
    (γ1' := fun t => GmTD hC (vp r.x1 r.y1 r.y2 t) * cI)
    (B1 := (gfHolo hC hsub).B) (B1' := (gfHolo hC hsub).B') (B2 := 1) (B2' := 0)
    ((vp_derivI (gfHolo hC hsub).der (gfHolo hC hsub).eF (Q.le_refl _) hx1).sub (Q.le_refl _) (Q.le_refl _))
    (fun _ _ e => (gfHolo hC hsub).eF (vp_resp _ _ _ e)) hlow
    (fun t => (gfHolo hC hsub).bF _ (vp_in r (Q.le_refl _) hx1 t))
    (fun t => R.le_trans (norm_mul_cI _) ((gfHolo hC hsub).bF' _ (vp_in r (Q.le_refl _) hx1 t))) hgu1
    (fun _ _ e => mul_respects (mul_respects ((gfHolo hC hsub).eF' (vp_resp _ _ _ e)) (eqv_refl cI))
      (inv_resp ((gfHolo hC hsub).eF (vp_resp _ _ _ e)) _ _))
    (one_derivI r.y1 r.y2) (fun _ _ _ => eqv_refl _) one_low (fun _ => one_le_mq1) (fun _ => norm_zero_le0)
    (zero_uci M) (fun _ _ _ => eqv_refl _) r.hy hM.y1 hM.y2 hM1
    (fun s h1 h2 => Lxi (-cI) (vp r.x1 r.y1 r.y2 (R.ofQ s)) ⟨(FDs s h1 h2).1, (FDs s h1 h2).2.1⟩
      (vp_LDmi hM he h1 h2) (vp_Zl hZ h1 h2))
    (fun s t h1 h2 h3 h4 hst => Lxi_respects (vp_resp _ _ _ (R.ofQ_eqv hst)) _ _ _ _ _ _)
    (W0 := LW3 2 (M + M) e (M + M + 1)) ?_ (BL := BLx 2 (M + M) e (M + M + 1))
    (fun s h1 h2 => Lxi_bd (by omega) (by omega) _ _ _)
    ((ofR (R.ofQ 2) * cI * (Gam (2 * 0 + 1) Z0 (ofR (R.ofQ (mq Z0))) w0_re w0_norm *
      exp (-Sx (ofR (R.ofQ (mq Z0))) w0_re w0_Z)))) ?_
  · have h0 : Eqv (intI _ (zero_uci M) hM.y1 hM.y2) (ofR (R.ofQ 0)) :=
      eqv_trans (intI_congr _ (uciC (ofR (R.ofQ 0)) M) _ _ hM.y1 hM.y2 fun t => zmul_alg _)
        (eqv_trans (intI_const (ofR (R.ofQ 0)) hM1 hM.y1 hM.y2) (zmul_alg _))
    refine eqv_trans (intI_congr _ hgu1 _ _ hM.y1 hM.y2 hk') (eqv_trans (of_sub_eqv P) ?_)
    exact eqv_trans (add_respects h0 (eqv_refl _)) (zero_add' _)
  · intro s t h1 h2 h3 h4 hst
    have hd : R.Le (norm (vp r.x1 r.y1 r.y2 (R.ofQ t) + -vp r.x1 r.y1 r.y2 (R.ofQ s)))
        (R.ofQ (invSucc (LW3 2 (M + M) e (M + M + 1)))) :=
      R.le_trans (norm_vp_sub _ _ _ _ _) (R.le_trans (R.le_of_eqv (R.eqv_trans (R.abs_respects
        (R.eqv_symm (ofQ_sub _ _))) (R.abs_ofQ_eqv _))) (R.ofQ_le hst))
    exact R.le_trans (Lxi_close3 norm_mcI_le1 ⟨(FDs t h3 h4).1, (FDs t h3 h4).2.1⟩ ⟨(FDs s h1 h2).1, (FDs s h1 h2).2.1⟩
      (vp_LDmi hM he h3 h4) (vp_LDmi hM he h1 h2) (vp_Zl hZ h3 h4) (vp_Zl hZ h1 h2) hd)
      (R.ofQ_le (invSucc_anti (by decide)))
  · intro s h1 h2
    have hin := vp_in r (Q.le_refl _) hx1 (R.ofQ s)
    exact eqv_trans (mul_respects (eqv_refl _) (inv_one_eqv _)) (eqv_trans (mul_one_eqv _)
      (eqv_trans (GFd_resp2 _ (FD_gd (FDs s h1 h2)) (clRB_eqv (rB_sub_rC hsub hin)))
        (gm_ratio unit_mi_alg (FDs s h1 h2) (vp_LDmi hM he h1 h2) (vp_Zl hZ h1 h2) w0_re w0_norm w0_Z)))

end

end Cx

end TDLean.Constructive
