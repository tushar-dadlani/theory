/-
  TDLean.Constructive.CxCountSides -- **the exact zero count of `ξ` from its continuous logarithm** (W576b).

  On the symmetric rectangle `[1/2 − x₂, x₂] × [−Y, Y]` in `w = s/2` the count `n = (1/2πi)∮ ξ'/ξ` is read off
  the three right-half sides through the logarithm `L` of W576a (`Cx.Lxa`), by the derivative-free
  `Cx.log_ratio_K`: each side integral is `L(end) − L(start)`, the bottom side is the conjugate of the top side
  (`L_bot = conj L_top`, from `cj_Xi`), and the right side is folded at `Im w = 0`, where `L` is real. The
  corners at `Re w = x₂` cancel up to the rotation by `π/2` between the two branches of `log(w − ½)`
  (`R.arctan_add_inv`), and what remains is the top-left corner `w = 1/4 + iY`:

    **`π n = 2 Im L(1/4 + iY) + π`**, with `Im L(1/4 + iY) = π/2 + B(2Y) + arg ζ(1/2 + 2iY)`

  (`B` the phase of W570/W572, `arg ζ` the principal argument, legitimate because `Re ζ > 0` on the top side).
  Nothing asymptotic remains: at `Y = 103/4` the count is `n = 20`, i.e. `N(51.5) = 10` (W576c).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxCountLog
import TDLean.Constructive.CxRightHalf
import TDLean.Constructive.CxXiSide
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

namespace Cx

/-! ## `L` respects equality -/

theorem wk_resp {w w' : Cx} (h : Eqv w w') (k : Nat) : Eqv (wk w k) (wk w' k) := add_respects h (eqv_refl _)

theorem rk_resp {j : Nat} {w w' : Cx} (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re)
    (hd' : R.Le (R.ofQ (invSucc (2 * j + 1))) w'.re) (h : Eqv w w') (k : Nat) : Eqv (rk w hd k) (rk w' hd' k) :=
  eqv_trans (rk_eqv hd k) (eqv_trans (rS_resp _ _ (wk_resp h k)) (eqv_symm (rk_eqv hd' k)))

theorem rhoA_resp {j : Nat} {w w' : Cx} (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re)
    (hd' : R.Le (R.ofQ (invSucc (2 * j + 1))) w'.re) (h : Eqv w w') : Eqv (rhoA hd) (rhoA hd') :=
  dLim_congr _ _ fun k => rk_resp hd hd' h k

theorem phk_resp {j : Nat} {w w' : Cx} (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re)
    (hd' : R.Le (R.ofQ (invSucc (2 * j + 1))) w'.re) (h : Eqv w w') : Eqv (phk w hd 0) (phk w' hd' 0) :=
  add_respects (mul_respects (add_respects (wk_resp h 0) (eqv_refl _)) (log_resp _ _ (wk_resp h 0)))
    (neg_respects (wk_resp h 0))

/-- **`L` respects equality of the point** (any data, any indices). -/
theorem Lxa_resp {j S e' S' e3 S3 k e'' S'' e3' S3' k' : Nat} {u w w' : Cx} (h : Eqv w w') (hw : FD (2 * j + 1) S k w)
    (hw' : FD (2 * j + 1) S k' w') (h2 : LD e' S' (u * (w + -hf))) (h2' : LD e'' S'' (u * (w' + -hf)))
    (hζ : LD e3 S3 (zetaC (2 * j + 1) (S + S) (w + w) (FD_cdom hw).1.1 (FD_cdom hw).1.2 ⟨k, (FD_cdom hw).2⟩))
    (hζ' : LD e3' S3' (zetaC (2 * j + 1) (S + S) (w' + w') (FD_cdom hw').1.1 (FD_cdom hw').1.2 ⟨k', (FD_cdom hw').2⟩)) :
    Eqv (Lxa u w hw h2 hζ) (Lxa u w' hw' h2' hζ') :=
  add_respects (add_respects (add_respects (add_respects (log_resp _ _ h)
    (log_resp _ _ (mul_respects (eqv_refl _) (add_respects h (eqv_refl _)))))
    (neg_respects (mul_respects h (eqv_refl _))))
    (add_respects (phk_resp hw.1 hw'.1 h) (rhoA_resp hw.1 hw'.1 h)))
    (log_resp _ _ (zetaC_eqv2 (add_respects h h) _ _ _ _ _ _))

/-! ## Path data on the right side, for every parameter -/

/-- `FD` along the whole vertical line `Re w = x` of the rectangle (clamped). -/
theorem vpc_FD {r : Rct} {M : Nat} (hM : r.Bd M) {x : Q} (hxM : Q.Le (Q.abs x) (mq M)) {k : Nat}
    (h14 : Q.Le (invSucc 3) x) (hk : Q.Le (invSucc k) (x + -invSucc 1)) (t : R) :
    FD (2 * 1 + 1) (M + M) k (vp x r.y1 r.y2 t) :=
  ⟨pt_re_ge (vp_re_eqv x r.y1 r.y2 t) h14,
   R.le_trans (R.add_le_add (R.le_trans (R.le_of_eqv (R.abs_ofQ_eqv x)) (R.ofQ_le hxM))
     (clamp_abs_le hM.y1 hM.y2 (Q.le_of_lt r.hy) t)) (R.le_of_eqv (mq_addR _ _)),
   pt_re_le_norm (ptq_half_re (vp_re_eqv x r.y1 r.y2 t)) hk⟩

/-- `LD` of `1·(w − ½)` along the vertical line. -/
theorem vpc_LD1 {r : Rct} {M : Nat} (hM : r.Bd M) {x : Q} (hxM : Q.Le (Q.abs x) (mq M)) (h14 : Q.Le (invSucc 3) x)
    {e k : Nat} (hk : Q.Le (invSucc k) (x + -invSucc 1)) (he : Q.Le (invSucc e) (x + -invSucc 1)) (t : R) :
    LD e (M + M + 1) (ofR (R.ofQ 1) * (vp x r.y1 r.y2 t + -hf)) :=
  ⟨R.le_trans (R.ofQ_le he) (R.le_of_eqv (R.eqv_symm (rot_1_re (vp_re_eqv x r.y1 r.y2 t)))),
   rot_norm one_le_mq1 (vpc_FD hM hxM h14 hk t).2.1⟩

/-! ## A side integral as a difference of logarithms -/

/-- **A horizontal side**: if `ξ(γ(s)) = K e^{L s}` along the side `Im w = y`, `Re w ∈ [a, b]`, with `L`
  uniformly continuous and bounded, then `∫_a^b ξ'/ξ = L b − L a` (no derivative of `L` is needed). -/
theorem side_log_h {r : Rct} {M : Nat} (hM : r.Bd M) (hM1 : 1 ≤ M) {c E' : Nat} (hE : 2 * (2 * c + 1) + 1 ≤ E')
    {y : Q} (hy1 : Q.Le r.y1 y) (hy2 : Q.Le y r.y2)
    (hlow : ∀ t, R.Le (R.ofQ (invSucc c)) (norm (Xi (hp y r.x1 r.x2 t))))
    {a b : Q} (hxa : Q.Le r.x1 a) (hab : Q.Lt a b) (hxb : Q.Le b r.x2) (ha : Q.Le (Q.abs a) (mq M))
    (hb : Q.Le (Q.abs b) (mq M))
    (L : Q → Cx) (hLe : ∀ s t, Q.Eqv s t → Eqv (L s) (L t))
    {W0 : Nat} (hL : ∀ s t, Q.Le a s → Q.Le s b → Q.Le a t → Q.Le t b → Q.Le (Q.abs (t - s)) (invSucc W0) →
      R.Le (norm (L t + -L s)) (R.ofQ (invSucc 1)))
    {BL : Nat} (hLB : ∀ s, Q.Le a s → Q.Le s b → R.Le (norm (L s)) (R.ofQ (mq BL))) (K : Cx)
    (hK : ∀ s, Q.Le a s → Q.Le s b → Eqv (Xi (hp y r.x1 r.x2 (R.ofQ s))) (K * exp (L s))) :
    Eqv (intI (fun t => wF Xi Xid (E' + 1) (hp y r.x1 r.x2 t)) (hp_uci ((xiHolo hM).ucs (E' + 1)).2 hy1 hy2 M) ha hb)
      (L b + -L a) := by
  have hk' : ∀ t, Eqv (wF Xi Xid (E' + 1) (hp y r.x1 r.x2 t))
      (Xid (hp y r.x1 r.x2 t) * inv (Xi (hp y r.x1 r.x2 t)) ⟨c, hlow t⟩) :=
    fun t => mul_respects (eqv_refl _) (kern0_inv hE (hlow t))
  have hgu1 := uci_congr (hp_uci ((xiHolo hM).ucs (E' + 1)).2 hy1 hy2 M) hk'
  have P := log_ratio_K (γ1 := fun t => Xi (hp y r.x1 r.x2 t)) (γ1' := fun t => Xid (hp y r.x1 r.x2 t))
    (B1 := (xiHolo hM).B) (B1' := (xiHolo hM).B') (B2 := 1) (B2' := 0)
    ((hp_derivI (xiHolo hM).der (xiHolo hM).eF hy1 hy2).sub hxa hxb)
    (fun _ _ e => Xi_respects (hp_resp _ _ _ e)) hlow
    (fun t => (xiHolo hM).bF _ (hp_in r hy1 hy2 t)) (fun t => (xiHolo hM).bF' _ (hp_in r hy1 hy2 t)) hgu1
    (fun _ _ e => mul_respects (Xid_respects (hp_resp _ _ _ e)) (inv_resp (Xi_respects (hp_resp _ _ _ e)) _ _))
    (one_derivI a b) (fun _ _ _ => eqv_refl _) one_low (fun _ => one_le_mq1) (fun _ => norm_zero_le0)
    (zero_uci M) (fun _ _ _ => eqv_refl _) hab ha hb hM1
    (fun s _ _ => L s) (fun s t _ _ _ _ hst => hLe s t hst) (W0 := W0)
    (fun s t h1 h2 h3 h4 hst => hL s t h1 h2 h3 h4 hst) (BL := BL) (fun s h1 h2 => hLB s h1 h2) K
    (fun s h1 h2 => eqv_trans (mul_respects (eqv_refl _) (inv_one_eqv _)) (eqv_trans (mul_one_eqv _) (hK s h1 h2)))
  have h0 : Eqv (intI _ (zero_uci M) ha hb) (ofR (R.ofQ 0)) :=
    eqv_trans (intI_congr _ (uciC (ofR (R.ofQ 0)) M) _ _ ha hb fun t => zmul_alg _)
      (eqv_trans (intI_const (ofR (R.ofQ 0)) hM1 ha hb) (zmul_alg _))
  refine eqv_trans (intI_congr _ hgu1 _ _ ha hb hk') (eqv_trans (of_sub_eqv P) ?_)
  exact eqv_trans (add_respects h0 (eqv_refl _)) (zero_add' _)

/-- **A vertical side**: `∫_a^b ξ'/ξ · i = L b − L a` along `Re w = x`, `Im w ∈ [a, b]`. -/
theorem side_log_v {r : Rct} {M : Nat} (hM : r.Bd M) (hM1 : 1 ≤ M) {c E' : Nat} (hE : 2 * (2 * c + 1) + 1 ≤ E')
    {x : Q} (hx1 : Q.Le r.x1 x) (hx2 : Q.Le x r.x2)
    (hlow : ∀ t, R.Le (R.ofQ (invSucc c)) (norm (Xi (vp x r.y1 r.y2 t))))
    {a b : Q} (hya : Q.Le r.y1 a) (hab : Q.Lt a b) (hyb : Q.Le b r.y2) (ha : Q.Le (Q.abs a) (mq M))
    (hb : Q.Le (Q.abs b) (mq M))
    (L : Q → Cx) (hLe : ∀ s t, Q.Eqv s t → Eqv (L s) (L t))
    {W0 : Nat} (hL : ∀ s t, Q.Le a s → Q.Le s b → Q.Le a t → Q.Le t b → Q.Le (Q.abs (t - s)) (invSucc W0) →
      R.Le (norm (L t + -L s)) (R.ofQ (invSucc 1)))
    {BL : Nat} (hLB : ∀ s, Q.Le a s → Q.Le s b → R.Le (norm (L s)) (R.ofQ (mq BL))) (K : Cx)
    (hK : ∀ s, Q.Le a s → Q.Le s b → Eqv (Xi (vp x r.y1 r.y2 (R.ofQ s))) (K * exp (L s))) :
    Eqv (intI (fun t => wF Xi Xid (E' + 1) (vp x r.y1 r.y2 t) * cI) (vp_uci ((xiHolo hM).ucs (E' + 1)).2 hx1 hx2 M) ha hb)
      (L b + -L a) := by
  have hk' : ∀ t, Eqv (wF Xi Xid (E' + 1) (vp x r.y1 r.y2 t) * cI)
      ((Xid (vp x r.y1 r.y2 t) * cI) * inv (Xi (vp x r.y1 r.y2 t)) ⟨c, hlow t⟩) :=
    fun t => eqv_trans (mul_respects (mul_respects (eqv_refl _) (kern0_inv hE (hlow t))) (eqv_refl _)) (ci_alg _ _)
  have hgu1 := uci_congr (vp_uci ((xiHolo hM).ucs (E' + 1)).2 hx1 hx2 M) hk'
  have P := log_ratio_K (γ1 := fun t => Xi (vp x r.y1 r.y2 t)) (γ1' := fun t => Xid (vp x r.y1 r.y2 t) * cI)
    (B1 := (xiHolo hM).B) (B1' := (xiHolo hM).B') (B2 := 1) (B2' := 0)
    ((vp_derivI (xiHolo hM).der (xiHolo hM).eF hx1 hx2).sub hya hyb)
    (fun _ _ e => Xi_respects (vp_resp _ _ _ e)) hlow
    (fun t => (xiHolo hM).bF _ (vp_in r hx1 hx2 t))
    (fun t => R.le_trans (norm_mul_cI _) ((xiHolo hM).bF' _ (vp_in r hx1 hx2 t))) hgu1
    (fun _ _ e => mul_respects (mul_respects (Xid_respects (vp_resp _ _ _ e)) (eqv_refl cI))
      (inv_resp (Xi_respects (vp_resp _ _ _ e)) _ _))
    (one_derivI a b) (fun _ _ _ => eqv_refl _) one_low (fun _ => one_le_mq1) (fun _ => norm_zero_le0)
    (zero_uci M) (fun _ _ _ => eqv_refl _) hab ha hb hM1
    (fun s _ _ => L s) (fun s t _ _ _ _ hst => hLe s t hst) (W0 := W0)
    (fun s t h1 h2 h3 h4 hst => hL s t h1 h2 h3 h4 hst) (BL := BL) (fun s h1 h2 => hLB s h1 h2) K
    (fun s h1 h2 => eqv_trans (mul_respects (eqv_refl _) (inv_one_eqv _)) (eqv_trans (mul_one_eqv _) (hK s h1 h2)))
  have h0 : Eqv (intI _ (zero_uci M) ha hb) (ofR (R.ofQ 0)) :=
    eqv_trans (intI_congr _ (uciC (ofR (R.ofQ 0)) M) _ _ ha hb fun t => zmul_alg _)
      (eqv_trans (intI_const (ofR (R.ofQ 0)) hM1 ha hb) (zmul_alg _))
  refine eqv_trans (intI_congr _ hgu1 _ _ ha hb hk') (eqv_trans (of_sub_eqv P) ?_)
  exact eqv_trans (add_respects h0 (eqv_refl _)) (zero_add' _)

/-! ## `L` at special points -/

/-- **`L` is real on the real axis** (rotation `u = 1`). -/
theorem Lxa_real_im {j S e' S' e3 S3 k : Nat} {w : Cx} (hw : FD (2 * j + 1) S k w)
    (h2 : LD e' S' (ofR (R.ofQ 1) * (w + -hf)))
    (hζ : LD e3 S3 (zetaC (2 * j + 1) (S + S) (w + w) (FD_cdom hw).1.1 (FD_cdom hw).1.2 ⟨k, (FD_cdom hw).2⟩))
    (h0 : R.Eqv w.im (R.ofQ 0)) : R.Eqv (Lxa (ofR (R.ofQ 1)) w hw h2 hζ).im (R.ofQ 0) := by
  have z0 : ∀ (x : R) (hx : R.PosBound x) (y : R), R.Eqv y (R.ofQ 0) → R.Eqv (R.arctan (y * R.inv x hx)) (R.ofQ 0) :=
    fun x hx y hy => R.eqv_trans (R.arctan_respects (R.eqv_trans (R.mul_respects hy (R.eqv_refl _))
      (RE.eqv [R.inv x hx] (e1 := .mul (.const 0) (.var 0)) (e2 := .const 0) fun v => by qringc))) R.arctan_zero
  have i1 : R.Eqv (lgD (2 * j + 1) S w ⟨hw.1, hw.2.1⟩).im (R.ofQ 0) := z0 _ _ _ h0
  have i2 : R.Eqv (lgD e' S' (ofR (R.ofQ 1) * (w + -hf)) h2).im (R.ofQ 0) :=
    z0 _ _ _ (R.eqv_trans (RE.eqv [w.re, w.im] (e1 := .add (.mul (.const 1) (.add (.var 1) (.neg (.const 0))))
      (.mul (.const 0) (.add (.var 0) (.neg (.const qhalf))))) (e2 := .var 1) fun v => by qringc) h0)
  have i3 : R.Eqv (-(w * ofR R.lpi)).im (R.ofQ 0) :=
    R.eqv_trans (RE.eqv [w.re, w.im, R.lpi] (e1 := .neg (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.var 2))))
      (e2 := .neg (.mul (.var 1) (.var 2))) fun v => by qringc) (R.eqv_trans (R.neg_respects
      (R.eqv_trans (R.mul_respects h0 (R.eqv_refl _)) (RE.eqv [R.lpi] (e1 := .mul (.const 0) (.var 0))
      (e2 := .const 0) fun v => by qringc))) (RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0)
      fun v => by simp only [RE.ev]; unfold Q.Eqv; simp [show (0 : Q).num = 0 from rfl]))
  have i4 := phk0_im_real hw.1 h0
  have i5 : R.Eqv (rhoA hw.1).im (R.ofQ 0) := dLim_im_zero (rkS_dbound hw.1) fun n => rk_im_real hw.1 h0 n
  have hζ0 := zetaC_im_real (FD_cdom hw) (R.eqv_trans (R.add_respects h0 h0)
    (RE.eqv [] (e1 := .add (.const 0) (.const 0)) (e2 := .const 0) fun v => by simp only [RE.ev]; decide))
  have i6 : R.Eqv (lgD e3 S3 _ hζ).im (R.ofQ 0) := z0 _ _ _ hζ0
  show R.Eqv (((((lgD (2 * j + 1) S w ⟨hw.1, hw.2.1⟩).im + (lgD e' S' (ofR (R.ofQ 1) * (w + -hf)) h2).im) +
    (-(w * ofR R.lpi)).im) + ((phk w hw.1 0).im + (rhoA hw.1).im)) + (lgD e3 S3 _ hζ).im) (R.ofQ 0)
  exact R.eqv_trans (R.add_respects (R.add_respects (R.add_respects (R.add_respects i1 i2) i3) (R.add_respects i4 i5)) i6)
    (RE.eqv [] (e1 := .add (.add (.add (.add (.const 0) (.const 0)) (.const 0)) (.add (.const 0) (.const 0))) (.const 0))
      (e2 := .const 0) fun v => by simp only [RE.ev]; decide)

/-- **The rotation between the two branches of `log(w − ½)`**: at a point with `Im w ≥ 1/(kT+1)` (in the log
  domain of both `u = 1` and `u = −i`), `Im L₁(w) = Im L_{−i}(w') + π/2` for `w' = w`. -/
theorem Lxa_rot_im {j S e' S' e'' S'' e3 S3 k e3' S3' k' : Nat} {w w' : Cx} (h : Eqv w w') (hw : FD (2 * j + 1) S k w)
    (hw' : FD (2 * j + 1) S k' w') (h2 : LD e' S' (ofR (R.ofQ 1) * (w + -hf))) (h2' : LD e'' S'' (-cI * (w' + -hf)))
    (hζ : LD e3 S3 (zetaC (2 * j + 1) (S + S) (w + w) (FD_cdom hw).1.1 (FD_cdom hw).1.2 ⟨k, (FD_cdom hw).2⟩))
    (hζ' : LD e3' S3' (zetaC (2 * j + 1) (S + S) (w' + w') (FD_cdom hw').1.1 (FD_cdom hw').1.2 ⟨k', (FD_cdom hw').2⟩))
    {kT : Nat} (him : R.Le (R.ofQ (invSucc kT)) w.im) :
    R.Eqv (Lxa (ofR (R.ofQ 1)) w hw h2 hζ).im ((Lxa (-cI) w' hw' h2' hζ').im + R.piHalf) := by
  have h2'' : LD e'' S'' (-cI * (w + -hf)) :=
    LD_respects (mul_respects (eqv_refl _) (add_respects (eqv_symm h) (eqv_refl _))) h2'
  have eL := Lxa_resp (eqv_symm h) hw' hw h2' h2'' hζ' hζ
  refine R.eqv_trans ?_ (R.add_respects (R.eqv_symm eL.2) (R.eqv_refl _))
  have pa : R.PosBound (w + -hf).re := R.posBound_of_ge e' (R.le_trans h2.1 (R.le_of_eqv (RE.eqv
    [(w + -hf).re, (w + -hf).im] (e1 := .add (.mul (.const 1) (.var 0)) (.neg (.mul (.const 0) (.var 1))))
    (e2 := .var 0) fun v => by qringc)))
  have pb : R.PosBound (w + -hf).im := R.posBound_of_ge kT (R.le_trans him (R.le_of_eqv (RE.eqv [w.im]
    (e1 := .var 0) (e2 := .add (.var 0) (.neg (.const 0))) fun v => by qringc)))
  have hrot := R.arctan_add_inv pa pb
  have i2 : R.Eqv (lgD e' S' (ofR (R.ofQ 1) * (w + -hf)) h2).im
      (R.arctan ((w + -hf).im * R.inv (w + -hf).re pa)) :=
    R.arctan_respects (R.mul_respects (RE.eqv [(w + -hf).re, (w + -hf).im]
      (e1 := .add (.mul (.const 1) (.var 1)) (.mul (.const 0) (.var 0))) (e2 := .var 1) fun v => by qringc)
      (R.inv_resp _ _ (RE.eqv [(w + -hf).re, (w + -hf).im]
        (e1 := .add (.mul (.const 1) (.var 0)) (.neg (.mul (.const 0) (.var 1)))) (e2 := .var 0) fun v => by qringc)))
  have e_im : R.Eqv (-cI * (w + -hf)).im (-(w + -hf).re) :=
    RE.eqv [(w + -hf).re, (w + -hf).im] (e1 := .add (.mul (.neg (.const 0)) (.var 1)) (.mul (.neg (.const 1)) (.var 0)))
      (e2 := .neg (.var 0)) fun v => by qringc
  have e_re : R.Eqv (-cI * (w + -hf)).re (w + -hf).im :=
    RE.eqv [(w + -hf).re, (w + -hf).im]
      (e1 := .add (.mul (.neg (.const 0)) (.var 0)) (.neg (.mul (.neg (.const 1)) (.var 1)))) (e2 := .var 1)
      fun v => by qringc
  have i2' : R.Eqv (lgD e'' S'' (-cI * (w + -hf)) h2'').im
      (-R.arctan ((w + -hf).re * R.inv (w + -hf).im pb)) :=
    R.eqv_trans (R.arctan_respects (R.mul_respects e_im (R.inv_resp _ pb e_re)))
      (R.eqv_trans (R.arctan_respects (RE.eqv [(w + -hf).re, R.inv (w + -hf).im pb]
        (e1 := .mul (.neg (.var 0)) (.var 1)) (e2 := .neg (.mul (.var 0) (.var 1))) fun v => by qringc))
        (R.arctan_neg (Nat.succ_pos _) (R.abs_le_bound1 _)))
  show R.Eqv (((((lgD (2 * j + 1) S w ⟨hw.1, hw.2.1⟩).im + (lgD e' S' (ofR (R.ofQ 1) * (w + -hf)) h2).im) +
      (-(w * ofR R.lpi)).im) + ((phk w hw.1 0).im + (rhoA hw.1).im)) + (lgD e3 S3 _ hζ).im)
    ((((((lgD (2 * j + 1) S w ⟨hw.1, hw.2.1⟩).im + (lgD e'' S'' (-cI * (w + -hf)) h2'').im) +
      (-(w * ofR R.lpi)).im) + ((phk w hw.1 0).im + (rhoA hw.1).im)) + (lgD e3 S3 _ hζ).im) + R.piHalf)
  refine R.eqv_trans (R.add_respects (R.add_respects (R.add_respects (R.add_respects (R.eqv_refl _) i2)
    (R.eqv_refl _)) (R.eqv_refl _)) (R.eqv_refl _)) ?_
  refine R.eqv_symm (R.eqv_trans (R.add_respects (R.add_respects (R.add_respects (R.add_respects
    (R.add_respects (R.eqv_refl _) i2') (R.eqv_refl _)) (R.eqv_refl _)) (R.eqv_refl _)) (R.eqv_refl _)) ?_)
  refine R.eqv_trans (R.add_respects (R.eqv_refl _) (R.eqv_symm hrot)) ?_
  exact RE.eqv [(lgD (2 * j + 1) S w ⟨hw.1, hw.2.1⟩).im, R.arctan ((w + -hf).re * R.inv (w + -hf).im pb),
      (-(w * ofR R.lpi)).im, (phk w hw.1 0).im, (rhoA hw.1).im, (lgD e3 S3 _ hζ).im,
      R.arctan ((w + -hf).im * R.inv (w + -hf).re pa)]
    (e1 := .add (.add (.add (.add (.add (.var 0) (.neg (.var 1))) (.var 2)) (.add (.var 3) (.var 4))) (.var 5))
      (.add (.var 6) (.var 1)))
    (e2 := .add (.add (.add (.add (.var 0) (.var 6)) (.var 2)) (.add (.var 3) (.var 4))) (.var 5))
    fun v => by qringc

/-- **`Im L` at the top-left corner `w = 1/4 + iy`** (rotation `u = −i`, `j = 1`):
  `π/2 + B(2y) + arg ζ(1/2 + 2iy)`, `B` the phase of W570. -/
theorem Lxa_top_im {S e' S' e3 S3 k : Nat} {w : Cx} {y : Q} (hw : FD (2 * 1 + 1) S k w)
    (h2 : LD e' S' (-cI * (w + -hf)))
    (hζ : LD e3 S3 (zetaC (2 * 1 + 1) (S + S) (w + w) (FD_cdom hw).1.1 (FD_cdom hw).1.2 ⟨k, (FD_cdom hw).2⟩))
    (hre : R.Eqv w.re (R.ofQ (invSucc 3))) (him : R.Eqv w.im (R.ofQ y)) {kT : Nat} (hy : Q.Le (invSucc kT) y) :
    R.Eqv (Lxa (-cI) w hw h2 hζ).im ((R.piHalf + (phE (R.ofQ (y + y))).im) +
      R.arctan ((zetaC (2 * 1 + 1) (S + S) (w + w) (FD_cdom hw).1.1 (FD_cdom hw).1.2 ⟨k, (FD_cdom hw).2⟩).im *
        R.inv (zetaC (2 * 1 + 1) (S + S) (w + w) (FD_cdom hw).1.1 (FD_cdom hw).1.2 ⟨k, (FD_cdom hw).2⟩).re
          (R.posBound_of_ge e3 hζ.1))) := by
  have pa : R.PosBound w.re := R.posBound_of_ge (2 * 1 + 1) hw.1
  have pb : R.PosBound w.im := R.posBound_of_ge kT (R.le_trans (R.ofQ_le hy) (R.le_of_eqv (R.eqv_symm him)))
  have hrot := R.arctan_add_inv pa pb
  have i1 : R.Eqv (lgD (2 * 1 + 1) S w ⟨hw.1, hw.2.1⟩).im (R.arctan (w.im * R.inv w.re pa)) :=
    R.arctan_respects (R.mul_respects (R.eqv_refl _) (R.inv_resp _ _ (R.eqv_refl _)))
  have i2 : R.Eqv (lgD e' S' (-cI * (w + -hf)) h2).im (R.arctan (w.re * R.inv w.im pb)) := by
    refine R.arctan_respects (R.mul_respects ?_ (R.inv_resp _ _ (RE.eqv [w.re, w.im]
      (e1 := .add (.mul (.neg (.const 0)) (.add (.var 0) (.neg (.const qhalf))))
        (.neg (.mul (.neg (.const 1)) (.add (.var 1) (.neg (.const 0)))))) (e2 := .var 1) fun v => by qringc)))
    refine R.eqv_trans (RE.eqv [w.re, w.im]
      (e1 := .add (.mul (.neg (.const 0)) (.add (.var 1) (.neg (.const 0))))
        (.mul (.neg (.const 1)) (.add (.var 0) (.neg (.const qhalf))))) (e2 := .add (.const qhalf) (.neg (.var 0)))
      fun v => by qringc) ?_
    exact R.eqv_trans (R.add_respects (R.eqv_refl _) (R.neg_respects hre)) (R.eqv_trans (RE.eqv []
      (e1 := .add (.const qhalf) (.neg (.const (invSucc 3)))) (e2 := .const (invSucc 3))
      fun v => by simp only [RE.ev]; decide) (R.eqv_symm hre))
  have ew : Eqv (wLine (R.ofQ (y + y))) w :=
    ⟨R.eqv_symm hre, R.eqv_trans (R.eqv_trans (R.eqv_symm (ofQ_mul2 _ _)) (R.ofQ_eqv (by
      unfold Q.Eqv invSucc; simp only [mul_num, mul_den, add_num, add_den]; push_cast; iring))) (R.eqv_symm him)⟩
  have i3 : R.Eqv (-(w * ofR R.lpi)).im (-(wLine (R.ofQ (y + y)) * ofR R.lpi)).im :=
    (neg_respects (mul_respects (eqv_symm ew) (eqv_refl _))).2
  have i4 : R.Eqv (phk w hw.1 0).im (phk (wLine (R.ofQ (y + y))) (wLine_hd (R.ofQ (y + y))) 0).im :=
    (phk_resp hw.1 (wLine_hd (R.ofQ (y + y))) (eqv_symm ew)).2
  have i5 : R.Eqv (rhoA hw.1).im (rhoA (wLine_hd (R.ofQ (y + y)))).im :=
    (rhoA_resp hw.1 (wLine_hd (R.ofQ (y + y))) (eqv_symm ew)).2
  show R.Eqv (((((lgD (2 * 1 + 1) S w ⟨hw.1, hw.2.1⟩).im + (lgD e' S' (-cI * (w + -hf)) h2).im) +
      (-(w * ofR R.lpi)).im) + ((phk w hw.1 0).im + (rhoA hw.1).im)) + (lgD e3 S3 _ hζ).im)
    ((R.piHalf + ((-(wLine (R.ofQ (y + y)) * ofR R.lpi)).im +
      ((phk (wLine (R.ofQ (y + y))) (wLine_hd (R.ofQ (y + y))) 0).im + (rhoA (wLine_hd (R.ofQ (y + y)))).im))) + (lgD e3 S3 _ hζ).im)
  refine R.eqv_trans (R.add_respects (R.add_respects (R.add_respects (R.add_respects i1 i2) i3)
    (R.add_respects i4 i5)) (R.eqv_refl _)) ?_
  refine R.eqv_trans (R.add_respects (R.add_respects (R.add_respects hrot (R.eqv_refl _)) (R.eqv_refl _))
    (R.eqv_refl _)) ?_
  exact R.add_respects (RE.eqv [R.piHalf, (-(wLine (R.ofQ (y + y)) * ofR R.lpi)).im,
      (phk (wLine (R.ofQ (y + y))) (wLine_hd (R.ofQ (y + y))) 0).im + (rhoA (wLine_hd (R.ofQ (y + y)))).im]
    (e1 := .add (.add (.var 0) (.var 1)) (.var 2)) (e2 := .add (.var 0) (.add (.var 1) (.var 2)))
    fun v => by qringc) (R.eqv_refl _)

/-! ## The exact count -/

theorem c2pi_im' (x : R) : R.Eqv (c2pi * ofR x).im ((R.ofQ 2 * R.pi) * x) :=
  RE.eqv [R.pi, x] (e1 := .add (.mul (.const 0) (.const 0)) (.mul (.mul (.const 2) (.var 0)) (.var 1)))
    (e2 := .mul (.mul (.const 2) (.var 0)) (.var 1)) fun v => by qringc

theorem conj_sub_norm (a b : Cx) : R.Eqv (norm (conj a + -conj b)) (norm (a + -b)) :=
  R.eqv_trans (norm_respects (eqv_symm (conj_add' a (-b)))) (norm_conj _)


/-- The logarithm of `ξ` along the top side `Im w = y₂`, parametrised by `Re w`. -/
abbrev LTop {r : Rct} {M : Nat} (hM : r.Bd M) (hc : Q.Le (Q.abs (invSucc 3)) (mq M)) (h4x : Q.Le (invSucc 3) r.x2)
    {kT e' : Nat} (hkT : Q.Le (invSucc kT) (Q.abs r.y2)) (heT : Q.Le (invSucc e') r.y2) {S3 : Nat}
    (hζ : ∀ t, LD 1 S3 (zetaC (2 * 1 + 1) (M + M + (M + M)) (hp r.y2 (invSucc 3) r.x2 t + hp r.y2 (invSucc 3) r.x2 t)
      (FD_cdom (hpc_FD hM hM.y2 hkT hc h4x t)).1.1 (FD_cdom (hpc_FD hM hM.y2 hkT hc h4x t)).1.2
      ⟨kT, (FD_cdom (hpc_FD hM hM.y2 hkT hc h4x t)).2⟩)) (s : Q) : Cx :=
  Lxa (-cI) (hp r.y2 (invSucc 3) r.x2 (R.ofQ s)) (hpc_FD hM hM.y2 hkT hc h4x _) (hpc_LDmi hM hM.y2 heT hc h4x _) (hζ _)

/-- The logarithm of `ξ` along the right side `Re w = x₂`, parametrised by `Im w`. -/
abbrev LRgt {r : Rct} {M : Nat} (hM : r.Bd M) (h4x : Q.Le (invSucc 3) r.x2) {kR : Nat}
    (hkR : Q.Le (invSucc kR) (r.x2 + -invSucc 1)) (heR : Q.Le (invSucc 1) (r.x2 + -invSucc 1)) {S3 : Nat}
    (hζ : ∀ t, LD 3 S3 (zetaC (2 * 1 + 1) (M + M + (M + M)) (vp r.x2 r.y1 r.y2 t + vp r.x2 r.y1 r.y2 t)
      (FD_cdom (vpc_FD hM hM.x2 h4x hkR t)).1.1 (FD_cdom (vpc_FD hM hM.x2 h4x hkR t)).1.2
      ⟨kR, (FD_cdom (vpc_FD hM hM.x2 h4x hkR t)).2⟩)) (s : Q) : Cx :=
  Lxa (ofR (R.ofQ 1)) (vp r.x2 r.y1 r.y2 (R.ofQ s)) (vpc_FD hM hM.x2 h4x hkR _) (vpc_LD1 hM hM.x2 h4x hkR heR _) (hζ _)

/-- **Backlund's exact count.** On the symmetric rectangle `[1/2 − x₂, x₂] × [−Y, Y]` (`w = s/2`, `Y = y₂`,
  `x₂ ≥ 1`) with `|ξ| ≥ 1/(c+1)` on the boundary and `Re ζ(2w) ≥ 1/2` on the top side:
  `(1/2πi)∮ ξ'/ξ = n` with **`n π = 2(π/2 + B(2Y) + arg ζ(1/2 + 2iY)) + π`**, i.e.
  `n = 2 + (2/π)(B(T) + arg ζ(1/2 + iT))`, `T = 2Y`. -/
theorem count_formula {r : Rct} {M : Nat} (hM : r.Bd M) (hM1 : 1 ≤ M) (c : Nat) (hlow : BdLowF r Xi c)
    (hc : Q.Le (Q.abs (invSucc 3)) (mq M)) (h1s : Q.Lt r.x1 (invSucc 3)) (h2 : Q.Lt (invSucc 3) r.x2)
    (hx : Q.Eqv (r.x1 + r.x2) (invSucc 1)) (hy : Q.Eqv (r.y1 + r.y2) 0) (hy1 : Q.Eqv r.y1 (-r.y2))
    (hy1' : Q.Eqv (-r.y1) r.y2) (hy0 : Q.Lt 0 r.y2) (hy10 : Q.Lt r.y1 0)
    {kT e' : Nat} (hkT : Q.Le (invSucc kT) (Q.abs r.y2)) (heT : Q.Le (invSucc e') r.y2)
    {kR : Nat} (hkR : Q.Le (invSucc kR) (r.x2 + -invSucc 1)) (heR : Q.Le (invSucc 1) (r.x2 + -invSucc 1))
    (h2x : Q.Le (mq 2) (r.x2 + r.x2)) {S3 : Nat}
    (hζT : ∀ t, LD 1 S3 (zetaC (2 * 1 + 1) (M + M + (M + M))
      (hp r.y2 (invSucc 3) r.x2 t + hp r.y2 (invSucc 3) r.x2 t)
      (FD_cdom (hpc_FD hM hM.y2 hkT hc (Q.le_of_lt h2) t)).1.1 (FD_cdom (hpc_FD hM hM.y2 hkT hc (Q.le_of_lt h2) t)).1.2
      ⟨kT, (FD_cdom (hpc_FD hM hM.y2 hkT hc (Q.le_of_lt h2) t)).2⟩)) (hS3 : 1 ≤ S3) :
    ∃ n : Int, Eqv (xiCount hM c) (c2pi * ofR (R.ofQ (ofInt n))) ∧
      R.Eqv (R.ofQ (ofInt n) * R.pi) (R.ofQ 2 * ((R.piHalf + (phE (R.ofQ (r.y2 + r.y2))).im) +
        R.arctan ((zetaC (2 * 1 + 1) (M + M + (M + M))
          (hp r.y2 (invSucc 3) r.x2 (R.ofQ (invSucc 3)) + hp r.y2 (invSucc 3) r.x2 (R.ofQ (invSucc 3)))
          (FD_cdom (hpc_FD hM hM.y2 hkT hc (Q.le_of_lt h2) _)).1.1 (FD_cdom (hpc_FD hM hM.y2 hkT hc (Q.le_of_lt h2) _)).1.2
          ⟨kT, (FD_cdom (hpc_FD hM hM.y2 hkT hc (Q.le_of_lt h2) _)).2⟩).im *
          R.inv (zetaC (2 * 1 + 1) (M + M + (M + M))
          (hp r.y2 (invSucc 3) r.x2 (R.ofQ (invSucc 3)) + hp r.y2 (invSucc 3) r.x2 (R.ofQ (invSucc 3)))
          (FD_cdom (hpc_FD hM hM.y2 hkT hc (Q.le_of_lt h2) _)).1.1 (FD_cdom (hpc_FD hM hM.y2 hkT hc (Q.le_of_lt h2) _)).1.2
          ⟨kT, (FD_cdom (hpc_FD hM hM.y2 hkT hc (Q.le_of_lt h2) _)).2⟩).re
          (R.posBound_of_ge 1 (hζT (R.ofQ (invSucc 3))).1))) + R.pi) := by
  have hS1 : 1 ≤ M + M := by omega
  have hS1' : 1 ≤ M + M + 1 := by omega
  obtain ⟨n, hn⟩ := xi_count_int hM hM1 hlow
  refine ⟨n, hn, ?_⟩
  have hR := xiCount_right hM c hx hy hc h1s h2
  -- the domain data of `log ζ(2w)` on the top and right sides
  have hreR : ∀ t, R.Le (R.ofQ (mq 2)) (vp r.x2 r.y1 r.y2 t + vp r.x2 r.y1 r.y2 t).re :=
    fun t => R.le_trans (R.ofQ_le h2x) (R.le_of_eqv (R.eqv_symm R.ofQ_add))
  have hζR : ∀ t, LD 3 (2 * (kR + 1) + etaB (2 * 1 + 1) (M + M + (M + M))) (zetaC (2 * 1 + 1) (M + M + (M + M))
      (vp r.x2 r.y1 r.y2 t + vp r.x2 r.y1 r.y2 t)
      (FD_cdom (vpc_FD hM hM.x2 (Q.le_of_lt h2) hkR t)).1.1 (FD_cdom (vpc_FD hM hM.x2 (Q.le_of_lt h2) hkR t)).1.2
      ⟨kR, (FD_cdom (vpc_FD hM hM.x2 (Q.le_of_lt h2) hkR t)).2⟩) :=
    fun t => ⟨zeta_re_ge2 (FD_cdom (vpc_FD hM hM.x2 (Q.le_of_lt h2) hkR t)) (hreR t), zetaC_norm_le (FD_cdom (vpc_FD hM hM.x2 (Q.le_of_lt h2) hkR t))⟩
  have LT_resp : ∀ s t, Q.Eqv s t → Eqv (LTop hM hc (Q.le_of_lt h2) hkT heT hζT s) (LTop hM hc (Q.le_of_lt h2) hkT heT hζT t) :=
    fun s t h => Lxa_resp (hp_resp _ _ _ (R.ofQ_eqv h)) (hpc_FD hM hM.y2 hkT hc (Q.le_of_lt h2) _) (hpc_FD hM hM.y2 hkT hc (Q.le_of_lt h2) _)
      (hpc_LDmi hM hM.y2 heT hc (Q.le_of_lt h2) _) (hpc_LDmi hM hM.y2 heT hc (Q.le_of_lt h2) _) (hζT _) (hζT _)
  have LR_resp : ∀ s t, Q.Eqv s t → Eqv (LRgt hM (Q.le_of_lt h2) hkR heR hζR s) (LRgt hM (Q.le_of_lt h2) hkR heR hζR t) :=
    fun s t h => Lxa_resp (vp_resp _ _ _ (R.ofQ_eqv h)) (vpc_FD hM hM.x2 (Q.le_of_lt h2) hkR _) (vpc_FD hM hM.x2 (Q.le_of_lt h2) hkR _)
      (vpc_LD1 hM hM.x2 (Q.le_of_lt h2) hkR heR _) (vpc_LD1 hM hM.x2 (Q.le_of_lt h2) hkR heR _) (hζR _) (hζR _)
  have LT_close : ∀ s t, Q.Le (Q.abs (t - s)) (invSucc (LxaW 1 (M + M) e' (M + M + 1) 1 S3 kT)) → R.Le (norm (LTop hM hc (Q.le_of_lt h2) hkT heT hζT t + -LTop hM hc (Q.le_of_lt h2) hkT heT hζT s)) (R.ofQ (invSucc 1)) :=
    fun s t hst => Lxa_close norm_mcI_le1 (hpc_FD hM hM.y2 hkT hc (Q.le_of_lt h2) _) (hpc_FD hM hM.y2 hkT hc (Q.le_of_lt h2) _)
      (hpc_LDmi hM hM.y2 heT hc (Q.le_of_lt h2) _) (hpc_LDmi hM hM.y2 heT hc (Q.le_of_lt h2) _) (hζT _) (hζT _) (R.le_trans (norm_hp_sub _ _ _ _ _)
      (R.le_trans (R.le_of_eqv (R.eqv_trans (R.abs_respects (R.eqv_symm (ofQ_sub _ _))) (R.abs_ofQ_eqv _)))
        (R.ofQ_le hst)))
  have LR_close : ∀ s t, Q.Le (Q.abs (t - s)) (invSucc (LxaW 1 (M + M) 1 (M + M + 1) 3
      (2 * (kR + 1) + etaB (2 * 1 + 1) (M + M + (M + M))) kR)) → R.Le (norm (LRgt hM (Q.le_of_lt h2) hkR heR hζR t + -LRgt hM (Q.le_of_lt h2) hkR heR hζR s)) (R.ofQ (invSucc 1)) :=
    fun s t hst => Lxa_close one_le_mq1 (vpc_FD hM hM.x2 (Q.le_of_lt h2) hkR _) (vpc_FD hM hM.x2 (Q.le_of_lt h2) hkR _)
      (vpc_LD1 hM hM.x2 (Q.le_of_lt h2) hkR heR _) (vpc_LD1 hM hM.x2 (Q.le_of_lt h2) hkR heR _) (hζR _) (hζR _) (R.le_trans (norm_vp_sub _ _ _ _ _)
      (R.le_trans (R.le_of_eqv (R.eqv_trans (R.abs_respects (R.eqv_symm (ofQ_sub _ _))) (R.abs_ofQ_eqv _)))
        (R.ofQ_le hst)))
  have LT_bd : ∀ s, R.Le (norm (LTop hM hc (Q.le_of_lt h2) hkT heT hζT s)) (R.ofQ (mq (BLa 1 (M + M) e' (M + M + 1) 1 S3))) :=
    fun s => Lxa_bd hS1 hS1' hS3 (hpc_FD hM hM.y2 hkT hc (Q.le_of_lt h2) _) (hpc_LDmi hM hM.y2 heT hc (Q.le_of_lt h2) _) (hζT _)
  have LR_bd : ∀ s, R.Le (norm (LRgt hM (Q.le_of_lt h2) hkR heR hζR s)) (R.ofQ (mq (BLa 1 (M + M) 1 (M + M + 1) 3
      (2 * (kR + 1) + etaB (2 * 1 + 1) (M + M + (M + M)))))) :=
    fun s => Lxa_bd hS1 hS1' (by omega) (vpc_FD hM hM.x2 (Q.le_of_lt h2) hkR _) (vpc_LD1 hM hM.x2 (Q.le_of_lt h2) hkR heR _) (hζR _)
  have KT_log : ∀ s, Q.Le (invSucc 3) s → Q.Le s r.x2 →
      Eqv (Xi (hp r.y2 r.x1 r.x2 (R.ofQ s))) (((ofR (R.ofQ 2) * cI) * stirC) * exp (LTop hM hc (Q.le_of_lt h2) hkT heT hζT s)) :=
    fun s hs1 hs2 => eqv_trans (Xi_respects (⟨R.eqv_trans (clamp_self (Q.le_trans (Q.le_of_lt h1s) hs1) hs2)
      (R.eqv_symm (clamp_self hs1 hs2)), R.eqv_refl _⟩ :
        Eqv (hp r.y2 r.x1 r.x2 (R.ofQ s)) (hp r.y2 (invSucc 3) r.x2 (R.ofQ s)))) (xi_log unit_mi_alg
        (hpc_FD hM hM.y2 hkT hc (Q.le_of_lt h2) (R.ofQ s)) (hpc_LDmi hM hM.y2 heT hc (Q.le_of_lt h2) (R.ofQ s)) (hζT (R.ofQ s)))
  have KR_log : ∀ s, Eqv (Xi (vp r.x2 r.y1 r.y2 (R.ofQ s))) (((ofR (R.ofQ 2) * ofR (R.ofQ 1)) * stirC) * exp (LRgt hM (Q.le_of_lt h2) hkR heR hζR s)) :=
    fun s => xi_log one11_alg (vpc_FD hM hM.x2 (Q.le_of_lt h2) hkR _) (vpc_LD1 hM hM.x2 (Q.le_of_lt h2) hkR heR _) (hζR _)
  -- the top side
  have hT := side_log_h hM hM1 (Nat.le_refl _) (Q.le_of_lt r.hy) (Q.le_refl _) (fun t => (hlow t).2.1) (Q.le_of_lt h1s) h2
    (Q.le_refl _) hc hM.x2 (LTop hM hc (Q.le_of_lt h2) hkT heT hζT) LT_resp (fun s t _ _ _ _ hst => LT_close s t hst) (fun s _ _ => LT_bd s) _
    KT_log
  -- the bottom side, conjugate of the top side
  have hpB : ∀ t, Eqv (hp r.y1 r.x1 r.x2 t) (conj (hp r.y2 r.x1 r.x2 t)) :=
    fun t => eqv_trans (⟨R.eqv_refl _, R.ofQ_eqv hy1⟩ : Eqv (hp r.y1 r.x1 r.x2 t) (hp (-r.y2) r.x1 r.x2 t))
      (hp_conj r.y2 r.x1 r.x2 t)
  have hB := side_log_h hM hM1 (Nat.le_refl _) (Q.le_refl _) (Q.le_of_lt r.hy) (fun t => (hlow t).1) (Q.le_of_lt h1s) h2
    (Q.le_refl _) hc hM.x2 (fun s => conj (LTop hM hc (Q.le_of_lt h2) hkT heT hζT s)) (fun s t h => conj_resp (LT_resp s t h))
    (fun s t _ _ _ _ hst => R.le_of_eqv_of_le (conj_sub_norm _ _) (LT_close s t hst))
    (fun s _ _ => R.le_of_eqv_of_le (norm_conj _) (LT_bd s)) (conj (((ofR (R.ofQ 2) * cI) * stirC)))
    (fun s hs1 hs2 => eqv_trans (Xi_respects (hpB _)) (eqv_trans (eqv_symm (cj_Xi _))
      (eqv_trans (conj_resp (KT_log s hs1 hs2)) (eqv_trans (conj_mul' _ _)
        (mul_respects (eqv_refl _) (conj_exp _))))))
  -- the right side, split at `Im w = 0`
  have h0M : Q.Le (Q.abs 0) (mq M) :=
    Q.le_trans (Q.le_of_eqv_of_le (by decide : Q.Eqv 0 (Q.abs 0)) (Q.le_refl (0 : Q))) (ofInt_nonneg _)
  -- the right side, upper half `[0, y₂]`
  have hRu := side_log_v hM hM1 (Nat.le_refl _) (Q.le_of_lt r.hx) (Q.le_refl _) (fun t => (hlow t).2.2.2) (Q.le_of_lt hy10) hy0
    (Q.le_refl _) h0M hM.y2 (LRgt hM (Q.le_of_lt h2) hkR heR hζR) LR_resp (fun s t _ _ _ _ hst => LR_close s t hst)
    (fun s _ _ => LR_bd s) _ (fun s _ _ => KR_log s)
  -- the right side, lower half `[y₁, 0]`: the conjugate of the upper half
  have hvp : ∀ s, Q.Le r.y1 s → Q.Le s 0 →
      Eqv (vp r.x2 r.y1 r.y2 (R.ofQ s)) (conj (vp r.x2 r.y1 r.y2 (R.ofQ (-s)))) := fun s hs1 hs2 =>
    ⟨R.eqv_refl _, R.eqv_trans (clamp_self hs1 (Q.le_trans hs2 (Q.le_of_lt hy0)))
      (R.eqv_trans (RE.eqv [] (e1 := .const s) (e2 := .neg (.const (-s))) fun v => by qrpr)
        (R.neg_respects (R.eqv_symm (clamp_self
          (Q.le_trans (Q.le_of_lt hy10) (Q.le_of_eqv_of_le (by decide) (Q.neg_le_neg' hs2)))
          (Q.le_of_le_of_eqv (Q.neg_le_neg' hs1) hy1')))))⟩
  have habs : ∀ s t : Q, Q.Eqv (Q.abs (t - s)) (Q.abs ((-t) - (-s))) := fun s t =>
    Q.eqv_symm (Q.eqv_trans (Q.abs_respects (by
      unfold Q.Eqv; simp only [Q.sub_def, add_num, add_den, neg_num, neg_den]; push_cast; iring)) (Q.abs_neg (t - s)))
  have hRl := side_log_v hM hM1 (Nat.le_refl _) (Q.le_of_lt r.hx) (Q.le_refl _) (fun t => (hlow t).2.2.2) (Q.le_refl _) hy10
    (Q.le_of_lt hy0) hM.y1 h0M (fun s => conj (LRgt hM (Q.le_of_lt h2) hkR heR hζR (-s)))
    (fun s t h => conj_resp (LR_resp _ _ (Q.neg_respects h)))
    (fun s t _ _ _ _ hst => R.le_of_eqv_of_le (conj_sub_norm _ _) (LR_close (-s) (-t) (Q.le_of_eqv_of_le (habs s t) hst)))
    (fun s _ _ => R.le_of_eqv_of_le (norm_conj _) (LR_bd _)) (conj ((ofR (R.ofQ 2) * ofR (R.ofQ 1)) * stirC))
    (fun s hs1 hs2 => eqv_trans (Xi_respects (hvp s hs1 hs2)) (eqv_trans (eqv_symm (cj_Xi _))
      (eqv_trans (conj_resp (KR_log (-s))) (eqv_trans (conj_mul' _ _) (mul_respects (eqv_refl _) (conj_exp _))))))
  -- split the right side at `Im w = 0`
  have hsplit := intI_split (vp_uci ((xiHolo hM).ucs (2 * (2 * c + 1) + 1 + 1)).2 (Q.le_of_lt r.hx) (Q.le_refl _) M)
    (fun x y e => mul_respects (wXi_respects _ (vp_resp _ _ _ e)) (eqv_refl _)) (c := 0) hM.y1 h0M hM.y2 hy10 hy0
  -- the imaginary parts
  have eLR0 : Eqv (LRgt hM (Q.le_of_lt h2) hkR heR hζR (-0)) (LRgt hM (Q.le_of_lt h2) hkR heR hζR 0) := LR_resp _ _ (by decide)
  have eLRy : Eqv (LRgt hM (Q.le_of_lt h2) hkR heR hζR (-r.y1)) (LRgt hM (Q.le_of_lt h2) hkR heR hζR r.y2) := LR_resp _ _ hy1'
  have hrot : R.Eqv (LRgt hM (Q.le_of_lt h2) hkR heR hζR r.y2).im ((LTop hM hc (Q.le_of_lt h2) hkT heT hζT r.x2).im + R.piHalf) :=
    Lxa_rot_im (⟨R.eqv_symm (clamp_self (Q.le_of_lt h2) (Q.le_refl _)), clamp_self (Q.le_of_lt r.hy) (Q.le_refl _)⟩ :
        Eqv (vp r.x2 r.y1 r.y2 (R.ofQ r.y2)) (hp r.y2 (invSucc 3) r.x2 (R.ofQ r.x2)))
      (vpc_FD hM hM.x2 (Q.le_of_lt h2) hkR _) (hpc_FD hM hM.y2 hkT hc (Q.le_of_lt h2) _) (vpc_LD1 hM hM.x2 (Q.le_of_lt h2) hkR heR _)
      (hpc_LDmi hM hM.y2 heT hc (Q.le_of_lt h2) _) (hζR _) (hζT _)
      (R.le_trans (R.ofQ_le heT) (R.le_of_eqv (R.eqv_symm (clamp_self (Q.le_of_lt r.hy) (Q.le_refl _)))))
  have hreal : R.Eqv (LRgt hM (Q.le_of_lt h2) hkR heR hζR 0).im (R.ofQ 0) :=
    Lxa_real_im (vpc_FD hM hM.x2 (Q.le_of_lt h2) hkR _) (vpc_LD1 hM hM.x2 (Q.le_of_lt h2) hkR heR _) (hζR _)
      (clamp_self (Q.le_of_lt hy10) (Q.le_of_lt hy0))
  have htop : R.Eqv (LTop hM hc (Q.le_of_lt h2) hkT heT hζT (invSucc 3)).im
      ((R.piHalf + (phE (R.ofQ (r.y2 + r.y2))).im) +
        R.arctan ((zetaC (2 * 1 + 1) (M + M + (M + M))
          (hp r.y2 (invSucc 3) r.x2 (R.ofQ (invSucc 3)) + hp r.y2 (invSucc 3) r.x2 (R.ofQ (invSucc 3)))
          (FD_cdom (hpc_FD hM hM.y2 hkT hc (Q.le_of_lt h2) _)).1.1 (FD_cdom (hpc_FD hM hM.y2 hkT hc (Q.le_of_lt h2) _)).1.2
          ⟨kT, (FD_cdom (hpc_FD hM hM.y2 hkT hc (Q.le_of_lt h2) _)).2⟩).im *
          R.inv (zetaC (2 * 1 + 1) (M + M + (M + M))
          (hp r.y2 (invSucc 3) r.x2 (R.ofQ (invSucc 3)) + hp r.y2 (invSucc 3) r.x2 (R.ofQ (invSucc 3)))
          (FD_cdom (hpc_FD hM hM.y2 hkT hc (Q.le_of_lt h2) _)).1.1 (FD_cdom (hpc_FD hM hM.y2 hkT hc (Q.le_of_lt h2) _)).1.2
          ⟨kT, (FD_cdom (hpc_FD hM hM.y2 hkT hc (Q.le_of_lt h2) _)).2⟩).re
          (R.posBound_of_ge 1 (hζT (R.ofQ (invSucc 3))).1))) :=
    Lxa_top_im (hpc_FD hM hM.y2 hkT hc (Q.le_of_lt h2) (R.ofQ (invSucc 3))) (hpc_LDmi hM hM.y2 heT hc (Q.le_of_lt h2) _)
      (hζT _) (clamp_self (Q.le_refl _) (Q.le_of_lt h2)) (R.eqv_refl _) heT
  -- `Im ∮ = 2(Im B + Im Rg − Im T)`
  have e1 : R.Eqv ((R.ofQ 2 * R.pi) * R.ofQ (ofInt n)) (xiCount hM c).im := R.eqv_symm (R.eqv_trans hn.2 (c2pi_im' _))
  have e2 := hR.2
  try dsimp only at hB hRl
  generalize hTT : LTop hM hc (Q.le_of_lt h2) hkT heT hζT r.x2 = Lx2 at hT hB hrot
  generalize hT4 : LTop hM hc (Q.le_of_lt h2) hkT heT hζT (invSucc 3) = L14 at hT hB htop
  generalize hRy : LRgt hM (Q.le_of_lt h2) hkR heR hζR r.y2 = Ly at hRu hrot eLRy
  generalize hR0 : LRgt hM (Q.le_of_lt h2) hkR heR hζR 0 = L0 at hRu hreal eLR0
  have eB : R.Eqv (rBotR ((xiHolo hM).ucs (2 * (2 * c + 1) + 1 + 1)).2 hM hc).im (-Lx2.im + -(-L14.im)) := hB.2
  have eT : R.Eqv (rTopR ((xiHolo hM).ucs (2 * (2 * c + 1) + 1 + 1)).2 hM hc).im (Lx2.im + -L14.im) := hT.2
  have eRl : R.Eqv (intI _ (vp_uci ((xiHolo hM).ucs (2 * (2 * c + 1) + 1 + 1)).2 (Q.le_of_lt r.hx) (Q.le_refl _) M) hM.y1 h0M).im
      (-L0.im + -(-Ly.im)) :=
    R.eqv_trans hRl.2 (R.add_respects (R.neg_respects eLR0.2) (R.neg_respects (R.neg_respects eLRy.2)))
  have eRu : R.Eqv (intI _ (vp_uci ((xiHolo hM).ucs (2 * (2 * c + 1) + 1 + 1)).2 (Q.le_of_lt r.hx) (Q.le_refl _) M) h0M hM.y2).im
      (Ly.im + -L0.im) := hRu.2
  have eRg : R.Eqv (rRgt ((xiHolo hM).ucs (2 * (2 * c + 1) + 1 + 1)).2 hM).im ((-L0.im + -(-Ly.im)) + (Ly.im + -L0.im)) :=
    R.eqv_trans hsplit.2 (R.add_respects eRl eRu)
  have eX : R.Eqv (xiCount hM c).im
      ((((-Lx2.im + -(-L14.im)) + ((-L0.im + -(-Ly.im)) + (Ly.im + -L0.im))) + -(Lx2.im + -L14.im)) +
       (((-Lx2.im + -(-L14.im)) + ((-L0.im + -(-Ly.im)) + (Ly.im + -L0.im))) + -(Lx2.im + -L14.im))) :=
    R.eqv_trans e2 (R.add_respects (R.add_respects (R.add_respects eB eRg) (R.neg_respects eT))
      (R.add_respects (R.add_respects eB eRg) (R.neg_respects eT)))
  have eS : R.Eqv ((((-Lx2.im + -(-L14.im)) + ((-L0.im + -(-Ly.im)) + (Ly.im + -L0.im))) + -(Lx2.im + -L14.im)) +
       (((-Lx2.im + -(-L14.im)) + ((-L0.im + -(-Ly.im)) + (Ly.im + -L0.im))) + -(Lx2.im + -L14.im)))
      (R.ofQ 4 * L14.im + R.ofQ 4 * R.piHalf) := by
    refine R.eqv_trans (RE.eqv [Lx2.im, L14.im, L0.im, Ly.im]
      (e1 := .add (.add (.add (.add (.neg (.var 0)) (.neg (.neg (.var 1)))) (.add (.add (.neg (.var 2)) (.neg (.neg (.var 3))))
        (.add (.var 3) (.neg (.var 2))))) (.neg (.add (.var 0) (.neg (.var 1)))))
        (.add (.add (.add (.neg (.var 0)) (.neg (.neg (.var 1)))) (.add (.add (.neg (.var 2)) (.neg (.neg (.var 3))))
        (.add (.var 3) (.neg (.var 2))))) (.neg (.add (.var 0) (.neg (.var 1))))))
      (e2 := .add (.add (.mul (.const (mq 4)) (.var 1)) (.mul (.const (mq 4)) (.add (.var 3) (.neg (.var 0)))))
        (.mul (.neg (.const (mq 4))) (.var 2))) fun v => by qrpr) ?_
    refine R.eqv_trans (R.add_respects (R.add_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _)
      (R.add_respects hrot (R.eqv_refl _)))) (R.mul_respects (R.eqv_refl _) hreal)) ?_
    exact RE.eqv [L14.im, Lx2.im, R.piHalf]
      (e1 := .add (.add (.mul (.const (mq 4)) (.var 0)) (.mul (.const (mq 4)) (.add (.add (.var 1) (.var 2)) (.neg (.var 1)))))
        (.mul (.neg (.const (mq 4))) (.const 0)))
      (e2 := .add (.mul (.const (mq 4)) (.var 0)) (.mul (.const (mq 4)) (.var 2))) fun v => by qrpr
  have eN : R.Eqv ((R.ofQ 2 * R.pi) * R.ofQ (ofInt n)) (R.ofQ 4 * L14.im + R.ofQ 4 * R.piHalf) :=
    R.eqv_trans e1 (R.eqv_trans eX eS)
  have ePi : R.Eqv R.pi (R.piHalf + R.piHalf) := R.eqv_refl _
  refine R.eqv_trans (RE.eqv [R.pi, R.ofQ (ofInt n)] (e1 := .mul (.var 1) (.var 0))
    (e2 := .mul (.const (invSucc 1)) (.mul (.mul (.const (mq 2)) (.var 0)) (.var 1))) fun v => by qrpr) ?_
  refine R.eqv_trans (R.mul_respects (R.eqv_refl _) eN) ?_
  refine R.eqv_trans (RE.eqv [L14.im, R.piHalf] (e1 := .mul (.const (invSucc 1)) (.add (.mul (.const (mq 4)) (.var 0))
    (.mul (.const (mq 4)) (.var 1)))) (e2 := .add (.mul (.const 2) (.var 0)) (.add (.var 1) (.var 1))) fun v => by qrpr) ?_
  exact R.add_respects (R.mul_respects (R.eqv_refl _) htop) (R.eqv_symm ePi)

end Cx

end TDLean.Constructive
