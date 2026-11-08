/-
  TDLean.PureReal.CRightRegion308 -- **H188: the sides of the right half of the contour in the strip domain, with no
  axioms at all** (the parts of `TDLean.Constructive.CxRightRegion` the height-308 chain uses).

  Points with rational coordinates (`C.pt_re_ge`, `C.ptq_norm`, `C.pt_im_le_norm`, ...); a horizontal side right of
  `1/4` lies in the strip domain (`C.hp_FD`, `C.hp_Z`) with the rotation `−i(w − ½)` in the log domain (`C.hp_LDmi`);
  the right side lies there with no rotation (`C.vp_FD`, `C.vp_Z`, `C.vp_LD1`); the Stirling base point `w₀ = Z₀`
  (`C.w0_re`, `C.w0_norm`, `C.w0_Z`); and `ΔL` along the right side (`C.dLR`).

  Guards: `TDLean/Audit/PureRealWave228.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CRightHalf308
import TDLean.PureReal.CWindVal308

set_option Elab.async false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

theorem unit_mi_alg : Eqv (I * -I) (ofR (R.ofQ 1)) :=
  ⟨RE.eqvQ [] (e1 := .add (.mul (.const 0) (.neg (.const 0))) (.neg (.mul (.const 1) (.neg (.const 1))))) (e2 := .const 1)
      (by decide +kernel),
    RE.eqvQ [] (e1 := .add (.mul (.const 0) (.neg (.const 1))) (.mul (.const 1) (.neg (.const 0)))) (e2 := .const 0)
      (by decide +kernel)⟩

section Pt
variable {z : C} {p q : Q} (hre : R.Eqv z.re (R.ofQ p)) (him : R.Eqv z.im (R.ofQ q))

include hre in
theorem pt_re_ge {c : Q} (h : Q.Le c p) : R.Le (R.ofQ c) z.re := R.le_trans (R.ofQ_le h) (R.le_of_eqv (R.eqv_symm hre))

include hre him in
theorem ptq_norm {A B : Nat} (hp : Q.Le (Q.abs p) (qn A)) (hq : Q.Le (Q.abs q) (qn B)) :
    R.Le (n1 z) (R.ofQ (qn (A + B))) := by
  show R.Le (R.abs z.re + R.abs z.im) _
  exact R.le_trans (R.add_le_add (R.le_trans (R.le_of_eqv (R.eqv_trans (R.abs_respects hre) (R.abs_ofQ_eqv p)))
    (R.ofQ_le hp)) (R.le_trans (R.le_of_eqv (R.eqv_trans (R.abs_respects him) (R.abs_ofQ_eqv q))) (R.ofQ_le hq)))
    (R.le_of_eqv (mq_addR _ _))

include him in
theorem pt_im_le_norm {c : Q} (h : Q.Le c (Q.abs q)) : R.Le (R.ofQ c) (n1 z) :=
  R.le_trans (R.ofQ_le h) (R.le_trans (R.le_of_eqv (R.eqv_symm (R.eqv_trans (R.abs_respects him) (R.abs_ofQ_eqv q))))
    (abs_im_le z))

include hre in
theorem pt_re_le_norm {c : Q} (h : Q.Le c p) : R.Le (R.ofQ c) (n1 z) :=
  R.le_trans (pt_re_ge hre h) (R.le_trans (R.le_abs_self' _) (abs_re_le z))

include hre in
theorem ptq_half_re : R.Eqv (z + -hf).re (R.ofQ (p + -invSucc 1)) :=
  R.eqv_trans (R.add_respects hre (R.eqv_refl _)) (R.eqv_symm (ofQ_sub _ _))

include him in
theorem ptq_half_im : R.Eqv (z + -hf).im (R.ofQ q) :=
  R.eqv_trans (R.add_respects him (R.eqv_refl _)) (RE.eqv [] (e1 := .add (.const q) (.neg (.const 0)))
    (e2 := .const q) fun _ => by show Q.Eqv (q + -0) q; generalize q = a; pring)

include him in
theorem rot_mi_re : R.Eqv (-I * (z + -hf)).re (R.ofQ q) :=
  R.eqv_trans (RE.eqv [(z + -hf).re, (z + -hf).im] (e1 := .add (.mul (.neg (.const 0)) (.var 0)) (.neg (.mul (.neg (.const 1)) (.var 1))))
    (e2 := .var 1) fun v => by show Q.Eqv (-0 * v 0 + -(-1 * v 1)) (v 1); generalize v 0 = a; generalize v 1 = b; pring)
    (ptq_half_im him)

include hre in
theorem rot_1_re : R.Eqv (ofR (R.ofQ 1) * (z + -hf)).re (R.ofQ (p + -invSucc 1)) :=
  R.eqv_trans (RE.eqv [(z + -hf).re, (z + -hf).im] (e1 := .add (.mul (.const 1) (.var 0)) (.neg (.mul (.const 0) (.var 1))))
    (e2 := .var 0) fun v => by show Q.Eqv (1 * v 0 + -(0 * v 1)) (v 0); generalize v 0 = a; generalize v 1 = b; pring)
    (ptq_half_re hre)

end Pt

theorem norm_hf_le1 : R.Le (n1 hf) (R.ofQ (qn 1)) :=
  R.le_of_eqv_of_le (R.eqv_trans (n1_ofR _) (R.abs_ofQ_eqv _)) (R.ofQ_le (by decide))

theorem norm_cI_le1 : R.Le (n1 I) (R.ofQ (qn 1)) :=
  R.le_of_eqv (show R.Eqv (R.abs (R.ofQ 0) + R.abs (R.ofQ 1)) (R.ofQ (qn 1)) from
    R.eqv_trans (R.add_respects (R.abs_ofQ_eqv 0) (R.abs_ofQ_eqv 1)) (R.eqv_trans R.ofQ_add (R.ofQ_eqv (by decide))))

theorem norm_mcI_le1 : R.Le (n1 (-I)) (R.ofQ (qn 1)) := R.le_of_eqv_of_le (n1_neg _) norm_cI_le1

theorem qn1_mul (S : Nat) : Q.Eqv (qn 1 * qn (S + 1)) (qn (S + 1)) := by pring

theorem rot_norm {u z : C} {S : Nat} (hU : R.Le (n1 u) (R.ofQ (qn 1))) (hz : R.Le (n1 z) (R.ofQ (qn S))) :
    R.Le (n1 (u * (z + -hf))) (R.ofQ (qn (S + 1))) :=
  R.le_trans (n1_mul_le _ _) (R.le_trans (rmul_le2 hU (R.le_trans (n1_add_le _ _) (R.add_le_add hz
    (R.le_of_eqv_of_le (n1_neg _) norm_hf_le1))) (R.ofQ_le (Q.ofNat_nonneg _)) (n1_nonneg _))
    (R.le_of_eqv (R.eqv_trans (R.mul_respects (R.eqv_refl _) (mq_addR _ _)) (R.eqv_trans (R.ofQ_mulE _ _)
      (R.ofQ_eqv (qn1_mul S))))))

/-! ### The sides -/

theorem hp_re_eqv {y a b s : Q} (h1 : Q.Le a s) (h2 : Q.Le s b) : R.Eqv (hp y a b (R.ofQ s)).re (R.ofQ s) :=
  clamp_self h1 h2

theorem vp_re_eqv (x a b : Q) (t : R) : R.Eqv (vp x a b t).re (R.ofQ x) := R.eqv_refl _

theorem hp_im_eqv (y a b : Q) (t : R) : R.Eqv (hp y a b t).im (R.ofQ y) := R.eqv_refl _

theorem vp_im_eqv {x a b s : Q} (h1 : Q.Le a s) (h2 : Q.Le s b) : R.Eqv (vp x a b (R.ofQ s)).im (R.ofQ s) :=
  clamp_self h1 h2

/-- A point of a horizontal side right of `1/4` is in the strip domain. -/
theorem hp_FD {r : Rct} {M : Nat} (hM : r.Bd M) {y : Q} (hyM : Q.Le (Q.abs y) (qn M)) {k : Nat}
    (hk : Q.Le (invSucc k) (Q.abs y)) {s : Q} (h14 : Q.Le (invSucc 3) s) (h1 : Q.Le r.x1 s) (h2 : Q.Le s r.x2) :
    FD (2 * 1 + 1) (M + M) k (hp y r.x1 r.x2 (R.ofQ s)) :=
  ⟨pt_re_ge (hp_re_eqv h1 h2) h14, ptq_norm (hp_re_eqv h1 h2) (R.eqv_refl _) (abs_between h1 h2 hM.x1 hM.x2) hyM,
   pt_im_le_norm (ptq_half_im (z := hp y r.x1 r.x2 (R.ofQ s)) (R.eqv_refl _)) hk⟩

theorem hp_Z {y a b s : Q} (hZ : Q.Le (qn Z0) (Q.abs y)) : R.Le (R.ofQ (qn Z0)) (n1 (hp y a b (R.ofQ s))) :=
  pt_im_le_norm (z := hp y a b (R.ofQ s)) (R.eqv_refl _) hZ

/-- The top rotation `−i(w − ½)`. -/
theorem hp_LDmi {r : Rct} {M : Nat} (hM : r.Bd M) {y : Q} (hyM : Q.Le (Q.abs y) (qn M)) {e : Nat}
    (he : Q.Le (invSucc e) y) {s : Q} (h1 : Q.Le r.x1 s) (h2 : Q.Le s r.x2) :
    LD e (M + M + 1) (-I * (hp y r.x1 r.x2 (R.ofQ s) + -hf)) :=
  ⟨R.le_trans (R.ofQ_le he) (R.le_of_eqv (R.eqv_symm (rot_mi_re (z := hp y r.x1 r.x2 (R.ofQ s)) (R.eqv_refl _)))),
   rot_norm norm_mcI_le1 (ptq_norm (hp_re_eqv h1 h2) (R.eqv_refl _) (abs_between h1 h2 hM.x1 hM.x2) hyM)⟩

/-- A point of the right side is in the strip domain. -/
theorem vp_FD {r : Rct} {M : Nat} (hM : r.Bd M) {x : Q} (hxM : Q.Le (Q.abs x) (qn M)) {k : Nat}
    (h14 : Q.Le (invSucc 3) x) (hk : Q.Le (invSucc k) (x + -invSucc 1)) {s : Q} (h1 : Q.Le r.y1 s) (h2 : Q.Le s r.y2) :
    FD (2 * 1 + 1) (M + M) k (vp x r.y1 r.y2 (R.ofQ s)) :=
  ⟨pt_re_ge (vp_re_eqv x r.y1 r.y2 (R.ofQ s)) h14,
   ptq_norm (vp_re_eqv x r.y1 r.y2 (R.ofQ s)) (vp_im_eqv h1 h2) hxM (abs_between h1 h2 hM.y1 hM.y2),
   pt_re_le_norm (ptq_half_re (vp_re_eqv x r.y1 r.y2 (R.ofQ s))) hk⟩

theorem vp_Z {x a b s : Q} (hZ : Q.Le (qn Z0) x) : R.Le (R.ofQ (qn Z0)) (n1 (vp x a b (R.ofQ s))) :=
  pt_re_le_norm (vp_re_eqv x a b (R.ofQ s)) hZ

/-- The right side needs no rotation. -/
theorem vp_LD1 {r : Rct} {M : Nat} (hM : r.Bd M) {x : Q} (hxM : Q.Le (Q.abs x) (qn M)) {e : Nat}
    (he : Q.Le (invSucc e) (x + -invSucc 1)) {s : Q} (h1 : Q.Le r.y1 s) (h2 : Q.Le s r.y2) :
    LD e (M + M + 1) (ofR (R.ofQ 1) * (vp x r.y1 r.y2 (R.ofQ s) + -hf)) :=
  ⟨R.le_trans (R.ofQ_le he) (R.le_of_eqv (R.eqv_symm (rot_1_re (vp_re_eqv x r.y1 r.y2 (R.ofQ s))))),
   rot_norm one_le_mq1 (ptq_norm (vp_re_eqv x r.y1 r.y2 (R.ofQ s)) (vp_im_eqv h1 h2) hxM (abs_between h1 h2 hM.y1 hM.y2))⟩

/-! ### The Stirling base point `w₀ = Z₀` -/

theorem Z0_pos : 1 ≤ Z0 := show 1 ≤ 8 * l1pK + 8 from Nat.le_trans (by decide : 1 ≤ 8) (Nat.le_add_left 8 (8 * l1pK))

theorem w0_re : R.Le (R.ofQ (invSucc (2 * 0 + 1))) (ofR (R.ofQ (qn Z0))).re :=
  R.ofQ_le (Q.le_trans (Q.invSucc_le_one _) (Q.le_trans (by decide : Q.Le 1 (qn 1)) (qn_le_of Z0_pos)))

theorem w0_norm : R.Le (n1 (ofR (R.ofQ (qn Z0)))) (R.ofQ (qn Z0)) := norm_ofQ_le Z0

theorem w0_Z : R.Le (R.ofQ (qn Z0)) (n1 (ofR (R.ofQ (qn Z0)))) :=
  R.le_of_eqv (R.eqv_symm (R.eqv_trans (n1_ofR _) (R.abs_of_nonneg' (R.ofQ_le (Q.ofNat_nonneg _)))))

/-- `ΔL` along the right side (no rotation). -/
abbrev dLR {r : Rct} {M : Nat} (hM : r.Bd M) {k e' : Nat} (h14 : Q.Le (invSucc 3) r.x2)
    (hk : Q.Le (invSucc k) (r.x2 + -invSucc 1)) (he : Q.Le (invSucc e') (r.x2 + -invSucc 1))
    (hZ : Q.Le (qn Z0) r.x2) : C :=
  Lxi (ofR (R.ofQ 1)) (vp r.x2 r.y1 r.y2 (R.ofQ r.y2))
      ⟨(vp_FD hM hM.x2 h14 hk (Q.le_of_lt' r.hy) (Q.le_refl _)).1, (vp_FD hM hM.x2 h14 hk (Q.le_of_lt' r.hy) (Q.le_refl _)).2.1⟩
      (vp_LD1 hM hM.x2 he (Q.le_of_lt' r.hy) (Q.le_refl _)) (vp_Z hZ) +
    -Lxi (ofR (R.ofQ 1)) (vp r.x2 r.y1 r.y2 (R.ofQ r.y1))
      ⟨(vp_FD hM hM.x2 h14 hk (Q.le_refl _) (Q.le_of_lt' r.hy)).1, (vp_FD hM hM.x2 h14 hk (Q.le_refl _) (Q.le_of_lt' r.hy)).2.1⟩
      (vp_LD1 hM hM.x2 he (Q.le_refl _) (Q.le_of_lt' r.hy)) (vp_Z hZ)

end C

end TDLean.PureReal
