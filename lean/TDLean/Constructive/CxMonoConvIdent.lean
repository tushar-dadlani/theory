/-
  TDLean.Constructive.CxMonoConvIdent -- **under the monotonicity form, `ξ` has no exact zero right of the line**
  (reformulation (one direction); RH stays open).

  Coordinate `w = s/2` of `Cx.Xi`; the critical line is `Re w = 1/4`. Let `ξ(w₀) = 0` with `Re w₀ ≥ 1/4 + 1/(n+1)`.
  * `Cx.mono_zero_left`: `Cx.XiMono` at `w₀` with `γ = 1/(j+1)` gives `|ξ(w₀ − γ)| ≤ |ξ(w₀)| = 0`. So `ξ` vanishes at
    the points `w₀ − 1/(j+1)`, `j ≥ n` (`Cx.mono_seg`).
  * `Cx.xi_ident`: the identity theorem on a disc (`Cx.ident_disc`, W586) for `ξ`, here with the direction `−1`
    (`Cx.dir_neg`). So `ξ = 0` on the disc `‖z − w₀‖ ≤ r`, `r = 1/(4(n+3)+4)`.
  * `Cx.mono_chain`: the discs with centres `w₀ + k r`. The points `c_{k+1} − 1/(j+1)` lie in the disc around `c_k`,
    so the identity theorem carries the zero set to the right, one radius per step. `Cx.XiMono` is used only at the
    first disc.
  * `Cx.xi_nz_right`: `ξ(w) ≠ 0` for `Re w ≥ 1` (`Re ζ(2w) ≥ 1/4` there, `Cx.xi_low_W`).
  * **`Cx.mono_xi_nozero`**: `XiMono`, `Re w ≥ 1/4 + 1/(m+1)` and `ξ(w) = 0` are contradictory: after `4(m+3)+4`
    steps the chain reaches `w₀ + 1`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxMonoDef
import TDLean.Constructive.CxIdentThm
import TDLean.Constructive.CxXiData
import TDLean.Constructive.CxXiLowWide
import TDLean.Constructive.CxZetaLineZero
import TDLean.Constructive.CxHoloUniform
import TDLean.Constructive.CxRouchePoly

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## The direction `−1` -/

/-- The direction `−1`. -/
abbrev dNeg : Cx := ofR (R.ofQ (-1))

theorem norm_dNeg_mul (a : Cx) : R.Eqv (norm (dNeg * a)) (norm a) := by
  change R.Eqv (R.abs (R.ofQ (-1) * a.re + -(R.ofQ 0 * a.im)) + R.abs (R.ofQ (-1) * a.im + R.ofQ 0 * a.re))
    (R.abs a.re + R.abs a.im)
  exact R.add_respects
    (R.eqv_trans (R.abs_respects (RE.eqv [a.re, a.im] (e1 := .add (.mul (.const (-1)) (.var 0)) (.neg (.mul (.const 0) (.var 1))))
      (e2 := .neg (.var 0)) fun v => by simp only [RE.ev]; qeq)) (R.abs_neg_eqv _))
    (R.eqv_trans (R.abs_respects (RE.eqv [a.re, a.im] (e1 := .add (.mul (.const (-1)) (.var 1)) (.mul (.const 0) (.var 0)))
      (e2 := .neg (.var 1)) fun v => by simp only [RE.ev]; qeq)) (R.abs_neg_eqv _))

/-- `‖(−1)ⁿ a‖ = ‖a‖`. -/
theorem norm_dNeg_pow_mul (a : Cx) : ∀ n, R.Eqv (norm (pow dNeg n * a)) (norm a)
  | 0 => norm_respects (one_mul_eqv' a)
  | n + 1 => R.eqv_trans (norm_respects (mul_assoc3 _ _ _))
      (R.eqv_trans (norm_dNeg_pow_mul (dNeg * a) n) (norm_dNeg_mul a))

/-- The direction `−1` is admissible in `Cx.ident_disc`. -/
theorem dir_neg : ∀ (a : Cx) (n : Nat), R.Eqv (norm (pow dNeg n * a)) (norm a) := fun a n => norm_dNeg_pow_mul a n

theorem norm_dNeg_le : R.Le (norm dNeg) (R.ofQ 1) :=
  R.le_of_eqv (R.eqv_trans (norm_ofR _) (R.eqv_trans (R.abs_ofQ_eqv _) (R.ofQ_eqv (by decide))))

/-- `w − 1/(j+1)` is the segment point of direction `−1`. -/
theorem seg_neg (w : Cx) (j : Nat) : Eqv (w + -ofR (R.ofQ (invSucc j))) (segPt w dNeg j) :=
  ⟨RE.eqv [w.re] (e1 := .add (.var 0) (.neg (.const (invSucc j))))
      (e2 := .add (.var 0) (.add (.mul (.const (-1)) (.const (invSucc j))) (.neg (.mul (.const 0) (.const 0)))))
      fun v => by simp only [RE.ev]; qeq,
   RE.eqv [w.im] (e1 := .add (.var 0) (.neg (.const 0)))
      (e2 := .add (.var 0) (.add (.mul (.const (-1)) (.const 0)) (.mul (.const 0) (.const (invSucc j)))))
      fun v => by simp only [RE.ev]; qeq⟩

/-! ## The monotonicity form at a zero -/

/-- **A zero moves left under the monotonicity form**: `ξ(w) = 0`, `γ > 0`, `Re w ≥ 1/4 + γ/2` ⇒ `ξ(w − γ) = 0`. -/
theorem mono_zero_left (hM : XiMono) {w : Cx} {γ : Q} (hγ : Q.Lt 0 γ)
    (hw : R.Le (R.ofQ (invSucc 3 + γ * invSucc 1)) w.re) (h0 : Eqv (Xi w) (ofR (R.ofQ 0))) :
    Eqv (Xi (w + -ofR (R.ofQ γ))) (ofR (R.ofQ 0)) := by
  have h1 : R.Le (normSq (Xi (w + -ofR (R.ofQ γ)))) (normSq (Xi w)) := hM γ hγ w hw
  have e0 : R.Eqv (normSq (Xi w)) (R.ofQ 0) :=
    R.eqv_trans (normSq_respects h0) (RE.eqv [] (e1 := .add (.mul (.const 0) (.const 0)) (.mul (.const 0) (.const 0)))
      (e2 := .const 0) fun v => by simp only [RE.ev]; decide)
  exact eqv_zero_of_normSq (R.le_antisymm (R.le_trans h1 (R.le_of_eqv e0)) (normSq_nonneg _))

theorem mnG_le {n j : Nat} (hj : n ≤ j) : Q.Le (invSucc j * invSucc 1) (invSucc n) := by
  unfold Q.Le invSucc; simp only [mul_num, mul_den]; push_cast; omega

/-- The zeros at the segment points `w − 1/(j+1)`, `j ≥ n`, of a zero `w` with `Re w ≥ 1/4 + 1/(n+1)`. -/
theorem mono_seg (hM : XiMono) {w : Cx} {n : Nat} (hre : R.Le (R.ofQ (invSucc 3 + invSucc n)) w.re)
    (h0 : Eqv (Xi w) (ofR (R.ofQ 0))) {j : Nat} (hj : n ≤ j) : Eqv (Xi (segPt w dNeg j)) (ofR (R.ofQ 0)) := by
  have hq : Q.Le (invSucc 3 + invSucc j * invSucc 1) (invSucc 3 + invSucc n) := qadd_l _ (mnG_le hj)
  have hz : Eqv (Xi (w + -ofR (R.ofQ (invSucc j)))) (ofR (R.ofQ 0)) :=
    mono_zero_left hM (invSucc_pos' j) (R.le_trans (R.ofQ_le hq) hre) h0
  exact eqv_trans (Xi_respects (eqv_symm (seg_neg w j))) hz

/-! ## The identity theorem for `ξ` -/

theorem mcRho4_le (m : Nat) : Q.Le (mq 4 * rho m) (mq 4) := by
  unfold Q.Le rho mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; omega

/-- A Taylor disc of any index around a point of `‖w‖ ≤ S` lies in `‖w‖ ≤ S + 4`. -/
theorem db_ball4 {S m : Nat} {z0 w : Cx} (h0 : Ball S z0) (hw : DB z0 m w) : Ball (S + 4) w :=
  R.le_trans (R.le_of_eqv (norm_respects (bk3 w z0))) (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add hw h0)
    (R.le_trans (R.add_le_add (R.ofQ_le (mcRho4_le m)) (R.le_refl _))
      (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (mq 4)) (.const (mq S))) (e2 := .const (mq (S + 4))) fun v => by
        simp only [RE.ev]; qeq)))))

/-- **The identity theorem for `ξ` on a disc**: zeros at the points `z₀ + d/(j+1)`, `j ≥ 4m+3`, give `ξ = 0` on
  `‖z − z₀‖ ≤ 1/(4m+4)`. -/
theorem xi_ident {S m : Nat} {z0 : Cx} (hz0 : Ball S z0) {d : Cx}
    (hd : ∀ (a : Cx) (n : Nat), R.Eqv (norm (pow d n * a)) (norm a)) (hd1 : R.Le (norm d) (R.ofQ 1))
    (h0 : ∀ j, 4 * m + 3 ≤ j → Eqv (Xi (segPt z0 d j)) (ofR (R.ofQ 0)))
    {z : Cx} (hz4 : R.Le (norm (z + -z0)) (R.ofQ (invSucc (4 * m + 3)))) : Eqv (Xi z) (ofR (R.ofQ 0)) := by
  have hb : ∀ w, DB z0 m w → Ball (S + 4) w := fun w hw => db_ball4 hz0 hw
  have hF : HasDerivOnD (DB z0 m) (fun w _ => Xi w) (fun w _ => Xid w) (Xi_hasDeriv (S + 4)).1 :=
    fun n a h ha hah hh => (Xi_hasDeriv (S + 4)).2 n a h (hb _ ha) (hb _ hah) hh
  have hBF : ∀ w, DB z0 m w → R.Le (norm (Xi w)) (R.ofQ (mq (XB (S + 4)))) := fun _ ha => Xi_bd (hb _ ha)
  have hBF' : ∀ w, DB z0 m w → R.Le (norm (Xid w)) (R.ofQ (mq (XB' (S + 4)))) := fun _ ha => Xid_bd (hb _ ha)
  have hFuc : ∀ k a b, DS z0 m a → DS z0 m b →
      R.Le (norm (a + -b)) (R.ofQ (invSucc ((Xi_hasDeriv (S + 4)).1 0 + (XB' (S + 4) + 1) * (k + 1)))) →
      R.Le (norm (Xi a + -Xi b)) (R.ofQ (invSucc k)) := fun k a b ha hb' hab =>
    Xi_ucs (S + 4) k a b (hb _ (DS_sub z0 m ha)) (hb _ (DS_sub z0 m hb')) hab
  have hFB : ∀ w, DS z0 m w → R.Le (norm (Xi w)) (R.ofQ (mq (XB (S + 4)))) := fun _ ha => Xi_bd (hb _ (DS_sub z0 m ha))
  exact ident_disc (F := Xi) (F' := Xid) hF (fun e => Xi_respects e) (fun e => Xid_respects e) hBF hBF' hFuc hFB
    hd hd1 h0 hz4

/-! ## The chain of discs to the right -/

/-- The centres `w + k r`, `r = 1/(4m+4)`. -/
abbrev mnC (w : Cx) (m k : Nat) : Cx := w + ofR (R.ofQ (mq k * invSucc (4 * m + 3)))

theorem mnC_ball {S m k : Nat} {w : Cx} (hw : Ball S w) (hk : k ≤ 4 * m + 4) : Ball (S + 1) (mnC w m k) := by
  have hq : Q.Le (mq k * invSucc (4 * m + 3)) (mq 1) := Q.le_trans (qms_le hk) (Q.le_of_eqv (by qeq))
  have h1 : R.Le (norm (ofR (R.ofQ (mq k * invSucc (4 * m + 3))))) (R.ofQ (mq 1)) :=
    R.le_of_eqv_of_le (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (R.ofQ_le (qms_nonneg _ _)))) (R.ofQ_le hq)
  exact R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add hw h1)
    (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (mq S)) (.const (mq 1))) (e2 := .const (mq (S + 1))) fun v => by
      simp only [RE.ev]; qeq)))

theorem mnR_nonneg {m j : Nat} (hj : 4 * m + 3 ≤ j) : Q.Le 0 (invSucc (4 * m + 3) + -invSucc j) := by
  unfold Q.Le invSucc
  simp only [add_num, add_den, neg_num, neg_den, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]
  push_cast; omega

theorem mnR_le (m j : Nat) : Q.Le (invSucc (4 * m + 3) + -invSucc j) (invSucc (4 * m + 3)) :=
  Q.le_trans (qadd_l _ (qneg_nonpos (invSucc_nonneg j))) (Q.le_of_eqv (by qeq))

/-- The segment point `c_{k+1} − 1/(j+1)` seen from `c_k`. -/
theorem mnC_shift (w : Cx) (m k j : Nat) :
    Eqv (segPt (mnC w m (k + 1)) dNeg j + -mnC w m k) (ofR (R.ofQ (invSucc (4 * m + 3) + -invSucc j))) :=
  ⟨RE.eqv [w.re]
      (e1 := .add (.add (.add (.var 0) (.const (mq (k + 1) * invSucc (4 * m + 3))))
        (.add (.mul (.const (-1)) (.const (invSucc j))) (.neg (.mul (.const 0) (.const 0)))))
        (.neg (.add (.var 0) (.const (mq k * invSucc (4 * m + 3))))))
      (e2 := .const (invSucc (4 * m + 3) + -invSucc j)) fun v => by simp only [RE.ev]; qeq,
   RE.eqv [w.im]
      (e1 := .add (.add (.add (.var 0) (.const 0))
        (.add (.mul (.const (-1)) (.const 0)) (.mul (.const 0) (.const (invSucc j)))))
        (.neg (.add (.var 0) (.const 0))))
      (e2 := .const 0) fun v => by simp only [RE.ev]; qeq⟩

/-- The segment points of the next centre lie in the disc of the present one. -/
theorem mnC_shift_norm (w : Cx) {m j : Nat} (hj : 4 * m + 3 ≤ j) (k : Nat) :
    R.Le (norm (segPt (mnC w m (k + 1)) dNeg j + -mnC w m k)) (R.ofQ (invSucc (4 * m + 3))) :=
  R.le_of_eqv_of_le (norm_respects (mnC_shift w m k j))
    (R.le_of_eqv_of_le (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (R.ofQ_le (mnR_nonneg hj)))) (R.ofQ_le (mnR_le m j)))

theorem mnC_zero (w : Cx) (m : Nat) : Eqv (mnC w m 0) w :=
  ⟨RE.eqv [w.re] (e1 := .add (.var 0) (.const (mq 0 * invSucc (4 * m + 3)))) (e2 := .var 0)
      fun v => by simp only [RE.ev]; qeq,
   RE.eqv [w.im] (e1 := .add (.var 0) (.const 0)) (e2 := .var 0) fun v => by simp only [RE.ev]; qeq⟩

/-- **The chain**: under the monotonicity form, a zero `w` with `Re w ≥ 1/4 + 1/(n+1)` makes `ξ` vanish on the discs
  of radius `r = 1/(4(n+3)+4)` around `w + k r`, `k ≤ 4(n+3)+4`. -/
theorem mono_chain (hM : XiMono) {S n : Nat} {w : Cx} (hS : Ball S w)
    (hre : R.Le (R.ofQ (invSucc 3 + invSucc n)) w.re) (h0 : Eqv (Xi w) (ofR (R.ofQ 0))) :
    ∀ k, k ≤ 4 * (n + 3) + 4 → ∀ z, R.Le (norm (z + -mnC w (n + 3) k)) (R.ofQ (invSucc (4 * (n + 3) + 3))) →
      Eqv (Xi z) (ofR (R.ofQ 0)) := by
  intro k
  induction k with
  | zero =>
    intro _ z hz
    have hz' : R.Le (norm (z + -w)) (R.ofQ (invSucc (4 * (n + 3) + 3))) :=
      R.le_of_eqv_of_le (norm_respects (add_respects (eqv_refl z) (neg_respects (eqv_symm (mnC_zero w (n + 3)))))) hz
    have hseg : ∀ j, 4 * (n + 3) + 3 ≤ j → Eqv (Xi (segPt w dNeg j)) (ofR (R.ofQ 0)) :=
      fun j hj => mono_seg hM hre h0 (by omega)
    exact xi_ident hS dir_neg norm_dNeg_le hseg hz'
  | succ k ih =>
    intro hk z hz
    have ihk := ih (by omega)
    have hseg : ∀ j, 4 * (n + 3) + 3 ≤ j → Eqv (Xi (segPt (mnC w (n + 3) (k + 1)) dNeg j)) (ofR (R.ofQ 0)) :=
      fun j hj => ihk _ (mnC_shift_norm w hj k)
    exact xi_ident (mnC_ball hS hk) dir_neg norm_dNeg_le hseg hz

/-! ## No zero for `Re w ≥ 1` -/

/-- **`ξ(w) ≠ 0` for `Re w ≥ 1`** (that is `Re s ≥ 2`), from `Re ζ(2w) ≥ 1/4`. -/
theorem xi_nz_right {S : Nat} {w : Cx} (h1 : R.Le (R.ofQ 1) w.re) (hS : R.Le (norm w) (R.ofQ (mq S)))
    (h0 : Eqv (Xi w) (ofR (R.ofQ 0))) : False := by
  have e : R.Eqv (R.ofQ (invSucc 1)) (R.ofQ 1 + -R.ofQ (invSucc 1)) :=
    RE.eqv [] (e1 := .const (invSucc 1)) (e2 := .add (.const 1) (.neg (.const (invSucc 1)))) fun v => by
      simp only [RE.ev]; decide
  have hre : R.Le (R.ofQ (invSucc 1)) (w + -hf).re := R.le_of_eqv_of_le e (R.add_le_add h1 (R.le_refl _))
  have hk : R.Le (R.ofQ (invSucc 1)) (norm (w + -hf)) := R.le_trans hre (re_le_norm (w + -hf))
  have fd : FD 3 S 1 w := ⟨R.le_trans (R.ofQ_le (by decide)) h1, hS, hk⟩
  have C := FD_cdom fd
  have h2 : R.Le (R.ofQ (mq 2)) (w + w).re :=
    R.le_of_eqv_of_le (RE.eqv [] (e1 := .const (mq 2)) (e2 := .add (.const 1) (.const 1)) fun v => by
      simp only [RE.ev]; decide) (R.add_le_add h1 h1)
  have hl := xi_low_W fd ⟨zeta_re_ge2 C h2, zetaC_norm_le C⟩
    (expE_lowN (w := w) (N := S) (R.le_trans (R.ofQ_le (by decide)) h1) (R.le_trans (re_le_norm w) hS))
    (Nat.le_refl _) (Nat.le_refl _)
  exact not_le_zero_inv _ hl (R.le_of_eqv (norm_zero_eqv h0))

/-! ## No exact zero right of the line -/

/-- **Under the monotonicity form, `ξ` has no exact zero with `Re w ≥ 1/4 + 1/(m+1)`** (in `s = 2w`:
  `Re s ≥ 1/2 + 2/(m+1)`). -/
theorem mono_xi_nozero (hM : XiMono) (w : Cx) (m : Nat) (hre : R.Le (R.ofQ (invSucc 3 + invSucc m)) w.re) :
    Eqv (Xi w) (ofR (R.ofQ 0)) → False := by
  intro h0
  have hS : Ball (R.bound (norm w)) w := le_bound_mq (norm w)
  have hz : Eqv (Xi (mnC w (m + 3) (4 * (m + 3) + 4))) (ofR (R.ofQ 0)) :=
    mono_chain hM hS hre h0 _ (Nat.le_refl _) _
      (R.le_trans (R.le_of_eqv (norm_zero_eqv (sub_self_zero _))) (R.ofQ_le (invSucc_nonneg _)))
  have hb : Ball (R.bound (norm w) + 1) (mnC w (m + 3) (4 * (m + 3) + 4)) := mnC_ball hS (Nat.le_refl _)
  have hw0 : R.Le (R.ofQ 0) w.re :=
    R.le_trans (R.ofQ_le (Q.add_nonneg (invSucc_nonneg 3) (invSucc_nonneg m))) hre
  have e : R.Eqv (R.ofQ 1) (R.ofQ 0 + R.ofQ (mq (4 * (m + 3) + 4) * invSucc (4 * (m + 3) + 3))) :=
    RE.eqv [] (e1 := .const 1) (e2 := .add (.const 0) (.const (mq (4 * (m + 3) + 4) * invSucc (4 * (m + 3) + 3))))
      fun v => by simp only [RE.ev]; qeq
  have h1 : R.Le (R.ofQ 1) (mnC w (m + 3) (4 * (m + 3) + 4)).re :=
    R.le_of_eqv_of_le e (R.add_le_add hw0 (R.le_refl _))
  exact xi_nz_right h1 hb hz

end Cx

end TDLean.Constructive
