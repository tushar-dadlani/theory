/-
  TDLean.Constructive.CxGamSideH -- **the `Γ`-factor along a horizontal side: `∫ G'/G = L(b) − L(a)`** (W630, Turing's
  bound TB5, part 17).

  For `G = K e^{L}` (`Cx.gm_ratio`, any rotation `u` of `w − ½` into the log domain) and a horizontal segment
  `Im w = y`, `Re w ∈ [a, b]` inside the rectangle, `Cx.log_ratio_K` against the constant path `1` gives
  **`∫ₐᵇ G'/G (t + iy) dt = L(b + iy) − L(a + iy)`** (`Cx.gf_side_h`), the `G`-analogue of `Cx.xi_side_h` with no `ζ` term.
  On the bottom side of Turing's rectangle (rotation `−i`, `Im w = y₁ > 0`) its imaginary part is
  `Im L(x₂ + iy₁) − Im L(¼ + iy₁) = Im L(x₂ + iy₁) − Θ(y₁)`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxGamLeft

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

section
variable {jC SC : Nat} {rC r : Rct} (hC : ∀ w, rC.In w → GD jC SC w) {m : Nat}
  (hsub : ∀ z, r.In z → ∀ w, DB z m w → rC.In w)

include hsub in
/-- **`∫ₐᵇ G'/G (t + iy) dt = L(b + iy) − L(a + iy)`** along a horizontal segment, for any rotation `u`. -/
theorem gf_side_h {M : Nat} (hM1 : 1 ≤ M) {c E' : Nat} (hE : 2 * (2 * c + 1) + 1 ≤ E')
    {y : Q} (hy1 : Q.Le r.y1 y) (hy2 : Q.Le y r.y2)
    (hlow : ∀ t, R.Le (R.ofQ (invSucc c)) (norm (GmT hC (hp y r.x1 r.x2 t))))
    {a b : Q} (hxa : Q.Le r.x1 a) (hab : Q.Lt a b) (hxb : Q.Le b r.x2) (ha : Q.Le (Q.abs a) (mq M))
    (hb : Q.Le (Q.abs b) (mq M))
    {j S k e' S' : Nat} {u ub : Cx} (hu : Eqv (ub * u) (ofR (R.ofQ 1)))
    (hU : R.Le (norm u) (R.ofQ (mq 1))) (hS1 : 1 ≤ S) (hS1' : 1 ≤ S')
    (hw : ∀ s : Q, Q.Le a s → Q.Le s b → FD (2 * j + 1) S k (hp y r.x1 r.x2 (R.ofQ s)))
    (hw2 : ∀ s : Q, Q.Le a s → Q.Le s b → LD e' S' (u * (hp y r.x1 r.x2 (R.ofQ s) + -hf)))
    (hwZ : ∀ s : Q, Q.Le a s → Q.Le s b → R.Le (R.ofQ (mq Z0)) (norm (hp y r.x1 r.x2 (R.ofQ s)))) :
    Eqv (intI (fun t => wF (GmT hC) (GmTD hC) (E' + 1) (hp y r.x1 r.x2 t))
        (hp_uci ((gfHolo hC hsub).ucs (E' + 1)).2 hy1 hy2 M) ha hb)
      (Lxi u (hp y r.x1 r.x2 (R.ofQ b)) ⟨(hw b (Q.le_of_lt hab) (Q.le_refl b)).1, (hw b (Q.le_of_lt hab) (Q.le_refl b)).2.1⟩
          (hw2 b (Q.le_of_lt hab) (Q.le_refl b)) (hwZ b (Q.le_of_lt hab) (Q.le_refl b)) +
        -Lxi u (hp y r.x1 r.x2 (R.ofQ a)) ⟨(hw a (Q.le_refl a) (Q.le_of_lt hab)).1, (hw a (Q.le_refl a) (Q.le_of_lt hab)).2.1⟩
          (hw2 a (Q.le_refl a) (Q.le_of_lt hab)) (hwZ a (Q.le_refl a) (Q.le_of_lt hab))) := by
  have hk : ∀ t, Eqv (wF (GmT hC) (GmTD hC) (E' + 1) (hp y r.x1 r.x2 t))
      (GmTD hC (hp y r.x1 r.x2 t) * inv (GmT hC (hp y r.x1 r.x2 t)) ⟨c, hlow t⟩) :=
    fun t => mul_respects (eqv_refl _) (kern0_inv hE (hlow t))
  have hgu1 := uci_congr (hp_uci ((gfHolo hC hsub).ucs (E' + 1)).2 hy1 hy2 M) hk
  have P := log_ratio_K (γ1 := fun t => GmT hC (hp y r.x1 r.x2 t)) (γ1' := fun t => GmTD hC (hp y r.x1 r.x2 t))
    (B1 := (gfHolo hC hsub).B) (B1' := (gfHolo hC hsub).B') (B2 := 1) (B2' := 0)
    ((hp_derivI (gfHolo hC hsub).der (gfHolo hC hsub).eF hy1 hy2).sub hxa hxb)
    (fun _ _ e => (gfHolo hC hsub).eF (hp_resp _ _ _ e)) hlow
    (fun t => (gfHolo hC hsub).bF _ (hp_in r hy1 hy2 t)) (fun t => (gfHolo hC hsub).bF' _ (hp_in r hy1 hy2 t)) hgu1
    (fun _ _ e => mul_respects ((gfHolo hC hsub).eF' (hp_resp _ _ _ e)) (inv_resp ((gfHolo hC hsub).eF (hp_resp _ _ _ e)) _ _))
    (one_derivI a b) (fun _ _ _ => eqv_refl _) one_low (fun _ => one_le_mq1) (fun _ => norm_zero_le0)
    (zero_uci M) (fun _ _ _ => eqv_refl _) hab ha hb hM1
    (fun s h1 h2 => Lxi u (hp y r.x1 r.x2 (R.ofQ s)) ⟨(hw s h1 h2).1, (hw s h1 h2).2.1⟩ (hw2 s h1 h2) (hwZ s h1 h2))
    (fun s t h1 h2 h3 h4 hst => Lxi_respects (hp_resp _ _ _ (R.ofQ_eqv hst)) _ _ _ _ _ _)
    (W0 := LW3 j S e' S') ?_ (BL := BLx j S e' S') (fun s h1 h2 => Lxi_bd hS1 hS1' _ _ _)
    ((ofR (R.ofQ 2) * ub * (Gam (2 * 0 + 1) Z0 (ofR (R.ofQ (mq Z0))) w0_re w0_norm *
      exp (-Sx (ofR (R.ofQ (mq Z0))) w0_re w0_Z)))) ?_
  · have h0 : Eqv (intI _ (zero_uci M) ha hb) (ofR (R.ofQ 0)) :=
      eqv_trans (intI_congr _ (uciC (ofR (R.ofQ 0)) M) _ _ ha hb fun t => zmul_alg _)
        (eqv_trans (intI_const (ofR (R.ofQ 0)) hM1 ha hb) (zmul_alg _))
    refine eqv_trans (intI_congr _ hgu1 _ _ ha hb hk) (eqv_trans (of_sub_eqv P) ?_)
    exact eqv_trans (add_respects h0 (eqv_refl _)) (zero_add' _)
  · intro s t h1 h2 h3 h4 hst
    have hd : R.Le (norm (hp y r.x1 r.x2 (R.ofQ t) + -hp y r.x1 r.x2 (R.ofQ s))) (R.ofQ (invSucc (LW3 j S e' S'))) :=
      R.le_trans (norm_hp_sub _ _ _ _ _) (R.le_trans (R.le_of_eqv (R.eqv_trans (R.abs_respects
        (R.eqv_symm (ofQ_sub _ _))) (R.abs_ofQ_eqv _))) (R.ofQ_le hst))
    exact R.le_trans (Lxi_close3 hU ⟨(hw t h3 h4).1, (hw t h3 h4).2.1⟩ ⟨(hw s h1 h2).1, (hw s h1 h2).2.1⟩
      (hw2 t h3 h4) (hw2 s h1 h2) (hwZ t h3 h4) (hwZ s h1 h2) hd) (R.ofQ_le (invSucc_anti (by decide)))
  · intro s h1 h2
    have hin := hp_in r hy1 hy2 (R.ofQ s)
    exact eqv_trans (mul_respects (eqv_refl _) (inv_one_eqv _)) (eqv_trans (mul_one_eqv _)
      (eqv_trans (GFd_resp2 _ (FD_gd (hw s h1 h2)) (clRB_eqv (rB_sub_rC hsub hin)))
        (gm_ratio hu (hw s h1 h2) (hw2 s h1 h2) (hwZ s h1 h2) w0_re w0_norm w0_Z)))

end

end Cx

end TDLean.Constructive
