/-
  TDLean.Constructive.CxRightRegion -- **the region facts for the right half of the contour**, so that
  `Cx.xi_side_h` / `Cx.xi_side_v` apply with explicit rotations.

  For a point with rational coordinates `(p, q)`: the strip `Re w ≥ 1/4`, norm bounds, `|w − ½| ≥ |q|` or
  `≥ p − ½`, `‖w‖ ≥ Z₀` from `|q| ≥ Z₀` or `p ≥ Z₀`, and the rotations into the log domain:
  `i(w − ½)` on the bottom (`Re = −q`), `−i(w − ½)` on the top (`Re = q`), `w − ½` on the right
  (`Re = p − ½`). Specialised to the sides `hp y`, `vp x` (`Cx.hp_FD`, `Cx.vp_FD`, `Cx.hp_LDi`, `Cx.hp_LDmi`,
  `Cx.vp_LD1`, …) and to the Stirling base point `w₀ = Z₀` (`Cx.w0Z`); then **the three sides of the right
  half as `ζ` plus `ΔL`** with only rational hypotheses on the rectangle and the `ζ` path data left
  (`Cx.xi_bot_R`, `Cx.xi_top_R`, `Cx.xi_rgt`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxRightHalf

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem unit_i_alg : Eqv (-cI * cI) (ofR (R.ofQ 1)) :=
  ⟨RE.eqv []
    (e1 := (.add (.mul (.neg (.const 0)) (.const 0)) (.neg (.mul (.neg (.const 1)) (.const 1)))))
    (e2 := (.const 1)) fun v => by first | qr2 | qrh2 | qringc,
  RE.eqv []
    (e1 := (.add (.mul (.neg (.const 0)) (.const 1)) (.mul (.neg (.const 1)) (.const 0))))
    (e2 := (.const 0)) fun v => by first | qr2 | qrh2 | qringc⟩

theorem unit_mi_alg : Eqv (cI * -cI) (ofR (R.ofQ 1)) :=
  ⟨RE.eqv []
    (e1 := (.add (.mul (.const 0) (.neg (.const 0))) (.neg (.mul (.const 1) (.neg (.const 1))))))
    (e2 := (.const 1)) fun v => by first | qr2 | qrh2 | qringc,
  RE.eqv []
    (e1 := (.add (.mul (.const 0) (.neg (.const 1))) (.mul (.const 1) (.neg (.const 0)))))
    (e2 := (.const 0)) fun v => by first | qr2 | qrh2 | qringc⟩

section Pt
variable {z : Cx} {p q : Q} (hre : R.Eqv z.re (R.ofQ p)) (him : R.Eqv z.im (R.ofQ q))

include hre in
theorem pt_re_ge {c : Q} (h : Q.Le c p) : R.Le (R.ofQ c) z.re := R.le_trans (R.ofQ_le h) (R.le_of_eqv (R.eqv_symm hre))

include hre him in
theorem ptq_norm {A B : Nat} (hp : Q.Le (Q.abs p) (mq A)) (hq : Q.Le (Q.abs q) (mq B)) :
    R.Le (norm z) (R.ofQ (mq (A + B))) := by
  change R.Le (R.abs z.re + R.abs z.im) _
  exact R.le_trans (R.add_le_add (R.le_trans (R.le_of_eqv (R.eqv_trans (R.abs_respects hre) (R.abs_ofQ_eqv p)))
    (R.ofQ_le hp)) (R.le_trans (R.le_of_eqv (R.eqv_trans (R.abs_respects him) (R.abs_ofQ_eqv q))) (R.ofQ_le hq)))
    (R.le_of_eqv (mq_addR _ _))

include him in
theorem pt_im_le_norm {c : Q} (h : Q.Le c (Q.abs q)) : R.Le (R.ofQ c) (norm z) :=
  R.le_trans (R.ofQ_le h) (R.le_trans (R.le_of_eqv (R.eqv_symm (R.eqv_trans (R.abs_respects him) (R.abs_ofQ_eqv q))))
    (abs_im_le z))

include hre in
theorem pt_re_le_norm {c : Q} (h : Q.Le c p) : R.Le (R.ofQ c) (norm z) :=
  R.le_trans (pt_re_ge hre h) (R.le_trans (R.le_abs_self' _) (abs_re_le z))

include hre in
theorem ptq_half_re : R.Eqv (z + -hf).re (R.ofQ (p + -invSucc 1)) :=
  R.eqv_trans (R.add_respects hre (R.eqv_refl _)) (R.eqv_symm (ofQ_sub _ _))

include him in
theorem ptq_half_im : R.Eqv (z + -hf).im (R.ofQ q) :=
  R.eqv_trans (R.add_respects him (R.eqv_refl _)) (RE.eqv [] (e1 := .add (.const q) (.neg (.const 0)))
    (e2 := .const q) fun v => by first | qr2 | qrh2 | qringc)

include him in
theorem rot_i_re : R.Eqv (cI * (z + -hf)).re (R.ofQ (-q)) :=
  R.eqv_trans (RE.eqv [(z + -hf).re, (z + -hf).im] (e1 := .add (.mul (.const 0) (.var 0)) (.neg (.mul (.const 1) (.var 1))))
    (e2 := .neg (.var 1)) fun v => by first | qr2 | qrh2 | qringc)
    (R.eqv_trans (R.neg_respects (ptq_half_im him)) (RE.eqv [] (e1 := .neg (.const q)) (e2 := .const (-q)) fun _ => Q.eqv_refl _))

include him in
theorem rot_mi_re : R.Eqv (-cI * (z + -hf)).re (R.ofQ q) :=
  R.eqv_trans (RE.eqv [(z + -hf).re, (z + -hf).im] (e1 := .add (.mul (.neg (.const 0)) (.var 0)) (.neg (.mul (.neg (.const 1)) (.var 1))))
    (e2 := .var 1) fun v => by first | qr2 | qrh2 | qringc) (ptq_half_im him)

include hre in
theorem rot_1_re : R.Eqv (ofR (R.ofQ 1) * (z + -hf)).re (R.ofQ (p + -invSucc 1)) :=
  R.eqv_trans (RE.eqv [(z + -hf).re, (z + -hf).im] (e1 := .add (.mul (.const 1) (.var 0)) (.neg (.mul (.const 0) (.var 1))))
    (e2 := .var 0) fun v => by first | qr2 | qrh2 | qringc) (ptq_half_re hre)

end Pt

theorem norm_hf_le1 : R.Le (norm hf) (R.ofQ (mq 1)) :=
  R.le_of_eqv_of_le (R.eqv_trans (norm_ofR _) (R.abs_ofQ_eqv _)) (R.ofQ_le (by unfold Q.Le Q.abs mq ofInt invSucc; decide))

theorem norm_cI_le1 : R.Le (norm cI) (R.ofQ (mq 1)) :=
  R.le_of_eqv (RE.eqv [] (e1 := .add (.abs (.const 0)) (.abs (.const 1))) (e2 := .const (mq 1)) fun v => by
    simp only [RE.ev]; unfold Q.Eqv; decide)

theorem norm_mcI_le1 : R.Le (norm (-cI)) (R.ofQ (mq 1)) := R.le_of_eqv_of_le (norm_neg _) norm_cI_le1

theorem rot_norm {u z : Cx} {S : Nat} (hU : R.Le (norm u) (R.ofQ (mq 1))) (hz : R.Le (norm z) (R.ofQ (mq S))) :
    R.Le (norm (u * (z + -hf))) (R.ofQ (mq (S + 1))) :=
  R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 hU (R.le_trans (norm_add_le _ _) (R.add_le_add hz
    (R.le_of_eqv_of_le (norm_neg _) norm_hf_le1))) (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _))
    (R.le_of_eqv (R.eqv_trans (R.mul_respects (R.eqv_refl _) (mq_addR _ _)) (RE.eqv []
      (e1 := .mul (.const (mq 1)) (.const (mq (S + 1)))) (e2 := .const (mq (S + 1))) fun v => by qringc))))

/-! ## The sides -/

theorem hp_re_eqv {y a b s : Q} (h1 : Q.Le a s) (h2 : Q.Le s b) : R.Eqv (hp y a b (R.ofQ s)).re (R.ofQ s) :=
  clamp_self h1 h2

theorem vp_re_eqv (x a b : Q) (t : R) : R.Eqv (vp x a b t).re (R.ofQ x) := R.eqv_refl _

theorem hp_im_eqv (y a b : Q) (t : R) : R.Eqv (hp y a b t).im (R.ofQ y) := R.eqv_refl _

theorem vp_im_eqv {x a b s : Q} (h1 : Q.Le a s) (h2 : Q.Le s b) : R.Eqv (vp x a b (R.ofQ s)).im (R.ofQ s) :=
  clamp_self h1 h2

/-- A point of a horizontal side right of `1/4` is in the strip domain. -/
theorem hp_FD {r : Rct} {M : Nat} (hM : r.Bd M) {y : Q} (hyM : Q.Le (Q.abs y) (mq M)) {k : Nat}
    (hk : Q.Le (invSucc k) (Q.abs y)) {s : Q} (h14 : Q.Le (invSucc 3) s) (h1 : Q.Le r.x1 s) (h2 : Q.Le s r.x2) :
    FD (2 * 1 + 1) (M + M) k (hp y r.x1 r.x2 (R.ofQ s)) :=
  ⟨pt_re_ge (hp_re_eqv h1 h2) h14, ptq_norm (hp_re_eqv h1 h2) (R.eqv_refl _) (abs_between h1 h2 hM.x1 hM.x2) hyM,
   pt_im_le_norm (ptq_half_im (z := hp y r.x1 r.x2 (R.ofQ s)) (R.eqv_refl _)) hk⟩

theorem hp_Z {y a b s : Q} (hZ : Q.Le (mq Z0) (Q.abs y)) : R.Le (R.ofQ (mq Z0)) (norm (hp y a b (R.ofQ s))) :=
  pt_im_le_norm (z := hp y a b (R.ofQ s)) (R.eqv_refl _) hZ

/-- The bottom rotation `i(w − ½)`. -/
theorem hp_LDi {r : Rct} {M : Nat} (hM : r.Bd M) {y : Q} (hyM : Q.Le (Q.abs y) (mq M)) {e : Nat}
    (he : Q.Le (invSucc e) (-y)) {s : Q} (h1 : Q.Le r.x1 s) (h2 : Q.Le s r.x2) :
    LD e (M + M + 1) (cI * (hp y r.x1 r.x2 (R.ofQ s) + -hf)) :=
  ⟨R.le_trans (R.ofQ_le he) (R.le_of_eqv (R.eqv_symm (rot_i_re (z := hp y r.x1 r.x2 (R.ofQ s)) (R.eqv_refl _)))),
   rot_norm norm_cI_le1 (ptq_norm (hp_re_eqv h1 h2) (R.eqv_refl _) (abs_between h1 h2 hM.x1 hM.x2) hyM)⟩

/-- The top rotation `−i(w − ½)`. -/
theorem hp_LDmi {r : Rct} {M : Nat} (hM : r.Bd M) {y : Q} (hyM : Q.Le (Q.abs y) (mq M)) {e : Nat}
    (he : Q.Le (invSucc e) y) {s : Q} (h1 : Q.Le r.x1 s) (h2 : Q.Le s r.x2) :
    LD e (M + M + 1) (-cI * (hp y r.x1 r.x2 (R.ofQ s) + -hf)) :=
  ⟨R.le_trans (R.ofQ_le he) (R.le_of_eqv (R.eqv_symm (rot_mi_re (z := hp y r.x1 r.x2 (R.ofQ s)) (R.eqv_refl _)))),
   rot_norm norm_mcI_le1 (ptq_norm (hp_re_eqv h1 h2) (R.eqv_refl _) (abs_between h1 h2 hM.x1 hM.x2) hyM)⟩

/-- A point of the right side is in the strip domain. -/
theorem vp_FD {r : Rct} {M : Nat} (hM : r.Bd M) {x : Q} (hxM : Q.Le (Q.abs x) (mq M)) {k : Nat}
    (h14 : Q.Le (invSucc 3) x) (hk : Q.Le (invSucc k) (x + -invSucc 1)) {s : Q} (h1 : Q.Le r.y1 s) (h2 : Q.Le s r.y2) :
    FD (2 * 1 + 1) (M + M) k (vp x r.y1 r.y2 (R.ofQ s)) :=
  ⟨pt_re_ge (vp_re_eqv x r.y1 r.y2 (R.ofQ s)) h14,
   ptq_norm (vp_re_eqv x r.y1 r.y2 (R.ofQ s)) (vp_im_eqv h1 h2) hxM (abs_between h1 h2 hM.y1 hM.y2),
   pt_re_le_norm (ptq_half_re (vp_re_eqv x r.y1 r.y2 (R.ofQ s))) hk⟩

theorem vp_Z {x a b s : Q} (hZ : Q.Le (mq Z0) x) : R.Le (R.ofQ (mq Z0)) (norm (vp x a b (R.ofQ s))) :=
  pt_re_le_norm (vp_re_eqv x a b (R.ofQ s)) hZ

/-- The right side needs no rotation. -/
theorem vp_LD1 {r : Rct} {M : Nat} (hM : r.Bd M) {x : Q} (hxM : Q.Le (Q.abs x) (mq M)) {e : Nat}
    (he : Q.Le (invSucc e) (x + -invSucc 1)) {s : Q} (h1 : Q.Le r.y1 s) (h2 : Q.Le s r.y2) :
    LD e (M + M + 1) (ofR (R.ofQ 1) * (vp x r.y1 r.y2 (R.ofQ s) + -hf)) :=
  ⟨R.le_trans (R.ofQ_le he) (R.le_of_eqv (R.eqv_symm (rot_1_re (vp_re_eqv x r.y1 r.y2 (R.ofQ s))))),
   rot_norm one_le_mq1 (ptq_norm (vp_re_eqv x r.y1 r.y2 (R.ofQ s)) (vp_im_eqv h1 h2) hxM (abs_between h1 h2 hM.y1 hM.y2))⟩

/-! ## The Stirling base point `w₀ = Z₀` -/

theorem Z0_pos : 1 ≤ Z0 := by unfold Z0; omega

theorem w0_re : R.Le (R.ofQ (invSucc (2 * 0 + 1))) (ofR (R.ofQ (mq Z0))).re :=
  R.ofQ_le (Q.le_trans (invSucc_le_one _) (ofInt_le (Int.ofNat_le.mpr Z0_pos)))

theorem w0_norm : R.Le (norm (ofR (R.ofQ (mq Z0)))) (R.ofQ (mq Z0)) := norm_ofQ_le Z0

theorem w0_Z : R.Le (R.ofQ (mq Z0)) (norm (ofR (R.ofQ (mq Z0)))) :=
  R.le_of_eqv (R.eqv_symm (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (R.ofQ_le (ofInt_nonneg _)))))

/-! ## The three sides of the right half -/

/-- `ΔL` along the bottom right of `1/4` (rotation `i`). -/
abbrev dLB {r : Rct} {M : Nat} (hM : r.Bd M) {k e' : Nat} (hk : Q.Le (invSucc k) (Q.abs r.y1))
    (he : Q.Le (invSucc e') (-r.y1)) (hZ : Q.Le (mq Z0) (Q.abs r.y1)) (h14 : Q.Le r.x1 (invSucc 3))
    (h2 : Q.Lt (invSucc 3) r.x2) : Cx :=
  Lxi cI (hp r.y1 r.x1 r.x2 (R.ofQ r.x2))
      ⟨(hp_FD hM hM.y1 hk (Q.le_of_lt h2) (Q.le_of_lt r.hx) (Q.le_refl _)).1,
        (hp_FD hM hM.y1 hk (Q.le_of_lt h2) (Q.le_of_lt r.hx) (Q.le_refl _)).2.1⟩
      (hp_LDi hM hM.y1 he (Q.le_of_lt r.hx) (Q.le_refl _)) (hp_Z hZ) +
    -Lxi cI (hp r.y1 r.x1 r.x2 (R.ofQ (invSucc 3)))
      ⟨(hp_FD hM hM.y1 hk (Q.le_refl _) h14 (Q.le_of_lt h2)).1, (hp_FD hM hM.y1 hk (Q.le_refl _) h14 (Q.le_of_lt h2)).2.1⟩
      (hp_LDi hM hM.y1 he h14 (Q.le_of_lt h2)) (hp_Z hZ)

/-- `ΔL` along the top right of `1/4` (rotation `−i`). -/
abbrev dLT {r : Rct} {M : Nat} (hM : r.Bd M) {k e' : Nat} (hk : Q.Le (invSucc k) (Q.abs r.y2))
    (he : Q.Le (invSucc e') r.y2) (hZ : Q.Le (mq Z0) (Q.abs r.y2)) (h14 : Q.Le r.x1 (invSucc 3))
    (h2 : Q.Lt (invSucc 3) r.x2) : Cx :=
  Lxi (-cI) (hp r.y2 r.x1 r.x2 (R.ofQ r.x2))
      ⟨(hp_FD hM hM.y2 hk (Q.le_of_lt h2) (Q.le_of_lt r.hx) (Q.le_refl _)).1,
        (hp_FD hM hM.y2 hk (Q.le_of_lt h2) (Q.le_of_lt r.hx) (Q.le_refl _)).2.1⟩
      (hp_LDmi hM hM.y2 he (Q.le_of_lt r.hx) (Q.le_refl _)) (hp_Z hZ) +
    -Lxi (-cI) (hp r.y2 r.x1 r.x2 (R.ofQ (invSucc 3)))
      ⟨(hp_FD hM hM.y2 hk (Q.le_refl _) h14 (Q.le_of_lt h2)).1, (hp_FD hM hM.y2 hk (Q.le_refl _) h14 (Q.le_of_lt h2)).2.1⟩
      (hp_LDmi hM hM.y2 he h14 (Q.le_of_lt h2)) (hp_Z hZ)

/-- `ΔL` along the right side (no rotation). -/
abbrev dLR {r : Rct} {M : Nat} (hM : r.Bd M) {k e' : Nat} (h14 : Q.Le (invSucc 3) r.x2)
    (hk : Q.Le (invSucc k) (r.x2 + -invSucc 1)) (he : Q.Le (invSucc e') (r.x2 + -invSucc 1))
    (hZ : Q.Le (mq Z0) r.x2) : Cx :=
  Lxi (ofR (R.ofQ 1)) (vp r.x2 r.y1 r.y2 (R.ofQ r.y2))
      ⟨(vp_FD hM hM.x2 h14 hk (Q.le_of_lt r.hy) (Q.le_refl _)).1, (vp_FD hM hM.x2 h14 hk (Q.le_of_lt r.hy) (Q.le_refl _)).2.1⟩
      (vp_LD1 hM hM.x2 he (Q.le_of_lt r.hy) (Q.le_refl _)) (vp_Z hZ) +
    -Lxi (ofR (R.ofQ 1)) (vp r.x2 r.y1 r.y2 (R.ofQ r.y1))
      ⟨(vp_FD hM hM.x2 h14 hk (Q.le_refl _) (Q.le_of_lt r.hy)).1, (vp_FD hM hM.x2 h14 hk (Q.le_refl _) (Q.le_of_lt r.hy)).2.1⟩
      (vp_LD1 hM hM.x2 he (Q.le_refl _) (Q.le_of_lt r.hy)) (vp_Z hZ)

/-- **The bottom right of `1/4`: `∫ ξ'/ξ = ∫ ζ'/ζ + ΔL`.** -/
theorem xi_bot_R {r : Rct} {M : Nat} (hM : r.Bd M) (hM1 : 1 ≤ M) {c E' : Nat} (hE : 2 * (2 * c + 1) + 1 ≤ E')
    (hlow : ∀ t, R.Le (R.ofQ (invSucc c)) (norm (Xi (hp r.y1 r.x1 r.x2 t))))
    (hc : Q.Le (Q.abs (invSucc 3)) (mq M)) (h14 : Q.Le r.x1 (invSucc 3)) (h2 : Q.Lt (invSucc 3) r.x2)
    {k e' : Nat} (hk : Q.Le (invSucc k) (Q.abs r.y1)) (he : Q.Le (invSucc e') (-r.y1)) (hZ : Q.Le (mq Z0) (Q.abs r.y1))
    {γ2 γ2' : R → Cx} {ωd2 ωg2 : Nat → Nat} {c2 B2 B2' : Nat}
    (hd2 : HasDerivI γ2 γ2' (invSucc 3) r.x2 ωd2) (hγe2 : ∀ x y, R.Eqv x y → Eqv (γ2 x) (γ2 y))
    (hlow2 : ∀ t, R.Le (R.ofQ (invSucc c2)) (norm (γ2 t)))
    (hB2 : ∀ t, R.Le (norm (γ2 t)) (R.ofQ (mq B2))) (hB2' : ∀ t, R.Le (norm (γ2' t)) (R.ofQ (mq B2')))
    (hgu2 : UCI (fun t => γ2' t * inv (γ2 t) ⟨c2, hlow2 t⟩) M ωg2)
    (hge2 : ∀ x y, R.Eqv x y → Eqv (γ2' x * inv (γ2 x) ⟨c2, hlow2 x⟩) (γ2' y * inv (γ2 y) ⟨c2, hlow2 y⟩))
    (hZt : ∀ (s : Q) (h1 : Q.Le (invSucc 3) s) (h2' : Q.Le s r.x2), Eqv (γ2 (R.ofQ s))
      (zetaC (2 * 1 + 1) ((M + M) + (M + M)) (hp r.y1 r.x1 r.x2 (R.ofQ s) + hp r.y1 r.x1 r.x2 (R.ofQ s))
        (FD_cdom (hp_FD hM hM.y1 hk h1 (Q.le_trans h14 h1) h2')).1.1 (FD_cdom (hp_FD hM hM.y1 hk h1 (Q.le_trans h14 h1) h2')).1.2
        ⟨k, (FD_cdom (hp_FD hM hM.y1 hk h1 (Q.le_trans h14 h1) h2')).2⟩)) :
    Eqv (rBotR ((xiHolo hM).ucs (E' + 1)).2 hM hc) (intI _ hgu2 hc hM.x2 + dLB hM hk he hZ h14 h2) :=
  xi_side_h hM hM1 hE (Q.le_refl _) (Q.le_of_lt r.hy) hlow h14 h2 (Q.le_refl _) hc hM.x2
    hd2 hγe2 hlow2 hB2 hB2' hgu2 hge2 (j := 1) (S := M + M) (u := cI) (ub := -cI) (j0 := 0) (S0 := Z0)
    unit_i_alg norm_cI_le1 (by omega) (by omega) w0_re w0_norm w0_Z
    (fun s h1 h2' => hp_FD hM hM.y1 hk h1 (Q.le_trans h14 h1) h2')
    (fun s h1 h2' => hp_LDi hM hM.y1 he (Q.le_trans h14 h1) h2') (fun _ _ _ => hp_Z hZ) hZt

/-- **The top right of `1/4`: `∫ ξ'/ξ = ∫ ζ'/ζ + ΔL`.** -/
theorem xi_top_R {r : Rct} {M : Nat} (hM : r.Bd M) (hM1 : 1 ≤ M) {c E' : Nat} (hE : 2 * (2 * c + 1) + 1 ≤ E')
    (hlow : ∀ t, R.Le (R.ofQ (invSucc c)) (norm (Xi (hp r.y2 r.x1 r.x2 t))))
    (hc : Q.Le (Q.abs (invSucc 3)) (mq M)) (h14 : Q.Le r.x1 (invSucc 3)) (h2 : Q.Lt (invSucc 3) r.x2)
    {k e' : Nat} (hk : Q.Le (invSucc k) (Q.abs r.y2)) (he : Q.Le (invSucc e') r.y2) (hZ : Q.Le (mq Z0) (Q.abs r.y2))
    {γ2 γ2' : R → Cx} {ωd2 ωg2 : Nat → Nat} {c2 B2 B2' : Nat}
    (hd2 : HasDerivI γ2 γ2' (invSucc 3) r.x2 ωd2) (hγe2 : ∀ x y, R.Eqv x y → Eqv (γ2 x) (γ2 y))
    (hlow2 : ∀ t, R.Le (R.ofQ (invSucc c2)) (norm (γ2 t)))
    (hB2 : ∀ t, R.Le (norm (γ2 t)) (R.ofQ (mq B2))) (hB2' : ∀ t, R.Le (norm (γ2' t)) (R.ofQ (mq B2')))
    (hgu2 : UCI (fun t => γ2' t * inv (γ2 t) ⟨c2, hlow2 t⟩) M ωg2)
    (hge2 : ∀ x y, R.Eqv x y → Eqv (γ2' x * inv (γ2 x) ⟨c2, hlow2 x⟩) (γ2' y * inv (γ2 y) ⟨c2, hlow2 y⟩))
    (hZt : ∀ (s : Q) (h1 : Q.Le (invSucc 3) s) (h2' : Q.Le s r.x2), Eqv (γ2 (R.ofQ s))
      (zetaC (2 * 1 + 1) ((M + M) + (M + M)) (hp r.y2 r.x1 r.x2 (R.ofQ s) + hp r.y2 r.x1 r.x2 (R.ofQ s))
        (FD_cdom (hp_FD hM hM.y2 hk h1 (Q.le_trans h14 h1) h2')).1.1 (FD_cdom (hp_FD hM hM.y2 hk h1 (Q.le_trans h14 h1) h2')).1.2
        ⟨k, (FD_cdom (hp_FD hM hM.y2 hk h1 (Q.le_trans h14 h1) h2')).2⟩)) :
    Eqv (rTopR ((xiHolo hM).ucs (E' + 1)).2 hM hc) (intI _ hgu2 hc hM.x2 + dLT hM hk he hZ h14 h2) :=
  xi_side_h hM hM1 hE (Q.le_of_lt r.hy) (Q.le_refl _) hlow h14 h2 (Q.le_refl _) hc hM.x2
    hd2 hγe2 hlow2 hB2 hB2' hgu2 hge2 (j := 1) (S := M + M) (u := -cI) (ub := cI) (j0 := 0) (S0 := Z0)
    unit_mi_alg norm_mcI_le1 (by omega) (by omega) w0_re w0_norm w0_Z
    (fun s h1 h2' => hp_FD hM hM.y2 hk h1 (Q.le_trans h14 h1) h2')
    (fun s h1 h2' => hp_LDmi hM hM.y2 he (Q.le_trans h14 h1) h2') (fun _ _ _ => hp_Z hZ) hZt

/-- **The right side: `∫ ξ'/ξ = ∫ ζ'/ζ + ΔL`.** -/
theorem xi_rgt {r : Rct} {M : Nat} (hM : r.Bd M) (hM1 : 1 ≤ M) {c E' : Nat} (hE : 2 * (2 * c + 1) + 1 ≤ E')
    (hlow : ∀ t, R.Le (R.ofQ (invSucc c)) (norm (Xi (vp r.x2 r.y1 r.y2 t))))
    {k e' : Nat} (h14 : Q.Le (invSucc 3) r.x2) (hk : Q.Le (invSucc k) (r.x2 + -invSucc 1))
    (he : Q.Le (invSucc e') (r.x2 + -invSucc 1)) (hZ : Q.Le (mq Z0) r.x2)
    {γ2 γ2' : R → Cx} {ωd2 ωg2 : Nat → Nat} {c2 B2 B2' : Nat}
    (hd2 : HasDerivI γ2 γ2' r.y1 r.y2 ωd2) (hγe2 : ∀ x y, R.Eqv x y → Eqv (γ2 x) (γ2 y))
    (hlow2 : ∀ t, R.Le (R.ofQ (invSucc c2)) (norm (γ2 t)))
    (hB2 : ∀ t, R.Le (norm (γ2 t)) (R.ofQ (mq B2))) (hB2' : ∀ t, R.Le (norm (γ2' t)) (R.ofQ (mq B2')))
    (hgu2 : UCI (fun t => γ2' t * inv (γ2 t) ⟨c2, hlow2 t⟩) M ωg2)
    (hge2 : ∀ x y, R.Eqv x y → Eqv (γ2' x * inv (γ2 x) ⟨c2, hlow2 x⟩) (γ2' y * inv (γ2 y) ⟨c2, hlow2 y⟩))
    (hZt : ∀ (s : Q) (h1 : Q.Le r.y1 s) (h2' : Q.Le s r.y2), Eqv (γ2 (R.ofQ s))
      (zetaC (2 * 1 + 1) ((M + M) + (M + M)) (vp r.x2 r.y1 r.y2 (R.ofQ s) + vp r.x2 r.y1 r.y2 (R.ofQ s))
        (FD_cdom (vp_FD hM hM.x2 h14 hk h1 h2')).1.1 (FD_cdom (vp_FD hM hM.x2 h14 hk h1 h2')).1.2
        ⟨k, (FD_cdom (vp_FD hM hM.x2 h14 hk h1 h2')).2⟩)) :
    Eqv (rRgt ((xiHolo hM).ucs (E' + 1)).2 hM) (intI _ hgu2 hM.y1 hM.y2 + dLR hM h14 hk he hZ) :=
  xi_side_v hM hM1 hE (Q.le_of_lt r.hx) (Q.le_refl _) hlow (Q.le_refl _) r.hy (Q.le_refl _) hM.y1 hM.y2
    hd2 hγe2 hlow2 hB2 hB2' hgu2 hge2 (j := 1) (S := M + M) (u := ofR (R.ofQ 1)) (ub := ofR (R.ofQ 1)) (j0 := 0)
    (S0 := Z0) one11_alg one_le_mq1 (by omega) (by omega) w0_re w0_norm w0_Z
    (fun s h1 h2' => vp_FD hM hM.x2 h14 hk h1 h2') (fun s h1 h2' => vp_LD1 hM hM.x2 he h1 h2') (fun _ _ _ => vp_Z hZ) hZt

/-- **The zero count of `ξ` through `ζ` and Stirling**: `(1/2πi)·2πi N = 2(∫_B ζ'/ζ + ΔL_B + ∫_R ζ'/ζ + ΔL_R
  − ∫_T ζ'/ζ − ΔL_T)` on the right half of the symmetric contour, with `L = log w + log(u(w − ½)) − w log π + Sx(w)`. -/
theorem xiCount_zeta {r : Rct} {M : Nat} (hM : r.Bd M) (hM1 : 1 ≤ M) (c : Nat)
    (hx : Q.Eqv (r.x1 + r.x2) (invSucc 1)) (hy : Q.Eqv (r.y1 + r.y2) 0)
    (hlow : BdLowF r Xi c)
    (hc : Q.Le (Q.abs (invSucc 3)) (mq M)) (h1s : Q.Lt r.x1 (invSucc 3)) (h2 : Q.Lt (invSucc 3) r.x2)
    {k e' : Nat} (hkB : Q.Le (invSucc k) (Q.abs r.y1)) (heB : Q.Le (invSucc e') (-r.y1)) (hZB : Q.Le (mq Z0) (Q.abs r.y1))
    (hkT : Q.Le (invSucc k) (Q.abs r.y2)) (heT : Q.Le (invSucc e') r.y2) (hZT : Q.Le (mq Z0) (Q.abs r.y2))
    (hkR : Q.Le (invSucc k) (r.x2 + -invSucc 1)) (heR : Q.Le (invSucc e') (r.x2 + -invSucc 1)) (hZR : Q.Le (mq Z0) r.x2)
    {γB γB' : R → Cx} {ωdB ωgB : Nat → Nat} {cB BB BB' : Nat}
    (hdB : HasDerivI γB γB' (invSucc 3) r.x2 ωdB) (hγeB : ∀ x y, R.Eqv x y → Eqv (γB x) (γB y))
    (hlowB : ∀ t, R.Le (R.ofQ (invSucc cB)) (norm (γB t)))
    (hBB : ∀ t, R.Le (norm (γB t)) (R.ofQ (mq BB))) (hBB' : ∀ t, R.Le (norm (γB' t)) (R.ofQ (mq BB')))
    (hguB : UCI (fun t => γB' t * inv (γB t) ⟨cB, hlowB t⟩) M ωgB)
    (hgeB : ∀ x y, R.Eqv x y → Eqv (γB' x * inv (γB x) ⟨cB, hlowB x⟩) (γB' y * inv (γB y) ⟨cB, hlowB y⟩))
    (hzB : ∀ (s : Q) (h1 : Q.Le (invSucc 3) s) (h2' : Q.Le s r.x2), Eqv (γB (R.ofQ s))
      (zetaC (2 * 1 + 1) ((M + M) + (M + M)) (hp r.y1 r.x1 r.x2 (R.ofQ s) + hp r.y1 r.x1 r.x2 (R.ofQ s))
        (FD_cdom (hp_FD hM hM.y1 hkB h1 (Q.le_trans (Q.le_of_lt h1s) h1) h2')).1.1 (FD_cdom (hp_FD hM hM.y1 hkB h1 (Q.le_trans (Q.le_of_lt h1s) h1) h2')).1.2 ⟨k, (FD_cdom (hp_FD hM hM.y1 hkB h1 (Q.le_trans (Q.le_of_lt h1s) h1) h2')).2⟩))
    {γT γT' : R → Cx} {ωdT ωgT : Nat → Nat} {cT BT BT' : Nat}
    (hdT : HasDerivI γT γT' (invSucc 3) r.x2 ωdT) (hγeT : ∀ x y, R.Eqv x y → Eqv (γT x) (γT y))
    (hlowT : ∀ t, R.Le (R.ofQ (invSucc cT)) (norm (γT t)))
    (hBT : ∀ t, R.Le (norm (γT t)) (R.ofQ (mq BT))) (hBT' : ∀ t, R.Le (norm (γT' t)) (R.ofQ (mq BT')))
    (hguT : UCI (fun t => γT' t * inv (γT t) ⟨cT, hlowT t⟩) M ωgT)
    (hgeT : ∀ x y, R.Eqv x y → Eqv (γT' x * inv (γT x) ⟨cT, hlowT x⟩) (γT' y * inv (γT y) ⟨cT, hlowT y⟩))
    (hzT : ∀ (s : Q) (h1 : Q.Le (invSucc 3) s) (h2' : Q.Le s r.x2), Eqv (γT (R.ofQ s))
      (zetaC (2 * 1 + 1) ((M + M) + (M + M)) (hp r.y2 r.x1 r.x2 (R.ofQ s) + hp r.y2 r.x1 r.x2 (R.ofQ s))
        (FD_cdom (hp_FD hM hM.y2 hkT h1 (Q.le_trans (Q.le_of_lt h1s) h1) h2')).1.1 (FD_cdom (hp_FD hM hM.y2 hkT h1 (Q.le_trans (Q.le_of_lt h1s) h1) h2')).1.2 ⟨k, (FD_cdom (hp_FD hM hM.y2 hkT h1 (Q.le_trans (Q.le_of_lt h1s) h1) h2')).2⟩))
    {γR γR' : R → Cx} {ωdR ωgR : Nat → Nat} {cR BR BR' : Nat}
    (hdR : HasDerivI γR γR' r.y1 r.y2 ωdR) (hγeR : ∀ x y, R.Eqv x y → Eqv (γR x) (γR y))
    (hlowR : ∀ t, R.Le (R.ofQ (invSucc cR)) (norm (γR t)))
    (hBR : ∀ t, R.Le (norm (γR t)) (R.ofQ (mq BR))) (hBR' : ∀ t, R.Le (norm (γR' t)) (R.ofQ (mq BR')))
    (hguR : UCI (fun t => γR' t * inv (γR t) ⟨cR, hlowR t⟩) M ωgR)
    (hgeR : ∀ x y, R.Eqv x y → Eqv (γR' x * inv (γR x) ⟨cR, hlowR x⟩) (γR' y * inv (γR y) ⟨cR, hlowR y⟩))
    (hzR : ∀ (s : Q) (h1 : Q.Le r.y1 s) (h2' : Q.Le s r.y2), Eqv (γR (R.ofQ s))
      (zetaC (2 * 1 + 1) ((M + M) + (M + M)) (vp r.x2 r.y1 r.y2 (R.ofQ s) + vp r.x2 r.y1 r.y2 (R.ofQ s))
        (FD_cdom (vp_FD hM hM.x2 (Q.le_of_lt h2) hkR h1 h2')).1.1 (FD_cdom (vp_FD hM hM.x2 (Q.le_of_lt h2) hkR h1 h2')).1.2 ⟨k, (FD_cdom (vp_FD hM hM.x2 (Q.le_of_lt h2) hkR h1 h2')).2⟩)) :
    Eqv (xiCount hM c)
      (((intI _ hguB hc hM.x2 + dLB hM hkB heB hZB (Q.le_of_lt h1s) h2) + (intI _ hguR hM.y1 hM.y2 + dLR hM (Q.le_of_lt h2) hkR heR hZR) +
          -(intI _ hguT hc hM.x2 + dLT hM hkT heT hZT (Q.le_of_lt h1s) h2)) +
        ((intI _ hguB hc hM.x2 + dLB hM hkB heB hZB (Q.le_of_lt h1s) h2) + (intI _ hguR hM.y1 hM.y2 + dLR hM (Q.le_of_lt h2) hkR heR hZR) +
          -(intI _ hguT hc hM.x2 + dLT hM hkT heT hZT (Q.le_of_lt h1s) h2))) := by
  have eB := xi_bot_R hM hM1 (Nat.le_refl _) (fun t => (hlow t).1) hc (Q.le_of_lt h1s) h2 hkB heB hZB
    hdB hγeB hlowB hBB hBB' hguB hgeB hzB
  have eT := xi_top_R hM hM1 (Nat.le_refl _) (fun t => (hlow t).2.1) hc (Q.le_of_lt h1s) h2 hkT heT hZT
    hdT hγeT hlowT hBT hBT' hguT hgeT hzT
  have eR := xi_rgt hM hM1 (Nat.le_refl _) (fun t => (hlow t).2.2.2) (Q.le_of_lt h2) hkR heR hZR
    hdR hγeR hlowR hBR hBR' hguR hgeR hzR
  have E : Eqv ((rBotR ((xiHolo hM).ucs (2 * (2 * c + 1) + 1 + 1)).2 hM hc + rRgt ((xiHolo hM).ucs (2 * (2 * c + 1) + 1 + 1)).2 hM) +
      -rTopR ((xiHolo hM).ucs (2 * (2 * c + 1) + 1 + 1)).2 hM hc)
      ((intI _ hguB hc hM.x2 + dLB hM hkB heB hZB (Q.le_of_lt h1s) h2) + (intI _ hguR hM.y1 hM.y2 + dLR hM (Q.le_of_lt h2) hkR heR hZR) +
          -(intI _ hguT hc hM.x2 + dLT hM hkT heT hZT (Q.le_of_lt h1s) h2)) :=
    add_respects (add_respects eB eR) (neg_respects eT)
  exact eqv_trans (xiCount_right hM c hx hy hc h1s h2) (add_respects E E)

end Cx

end TDLean.Constructive
