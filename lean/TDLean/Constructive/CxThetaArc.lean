/-
  TDLean.Constructive.CxThetaArc -- **the theta functional equation on the arc** (W586, RS3b, part 3):
  `ψ(e^{−iy}) = e^{iy/2} ψ(e^{iy}) + (e^{iy/2} − 1)/2` for `0 ≤ y ≤ φ`, i.e. `Θ(iy) = 0`.

  `Θ` (`Cx.ThF`) vanishes on the real axis (`Cx.ThF_real`) and is holomorphic on the box; the identity
  theorem `Cx.ident_disc` on the disc `DB (i y₀) m` needs `Θ = 0` at the points `i y₀ + d/(j+1)`, `d ∈ {1, −i}`.
  Chain along the imaginary axis with centres `i k r₀`, `r₀ = 1/(4m+4)`: the disc at `0` from the real
  axis (`d = 1`), the disc at `i(k+1) r₀` from the previous disc (`d = −i`: the points `i((k+1)r₀ − 1/(j+1))`
  lie within `r₀` of `i k r₀`) -- `Cx.disc_zero`, `Cx.chain_zero`. The discs cover the segment: for
  `0 ≤ y ≤ (k+1) r₀` cotransitivity decides `y > k r₀` (disc `k+1`) or `y < (k+1) r₀` (induction) --
  `Cx.cover_zero`. Finally **`Cx.theta_fe_arc`**.

  The parameters: the box `|Re u| ≤ 1`, `|Im u| ≤ b` with `Re e^u ≥ 1/(Kk+1)` there (`Cx.BoxLow`), the
  disc radius `4/(m+1) ≤ 1`, and `(K+1) r₀ + 4/(m+1) ≤ b` so that every disc of the chain lies in the box.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxThetaCFE
import TDLean.Constructive.CxZPtGen
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

section Chain
variable {b : Q} {Kk : Nat} (hB : BoxLow b Kk) (hb : Q.Le 0 b) {Bb : Nat} (hbB : Q.Le b (mq Bb)) {m : Nat}
  (hm : Q.Le (mq 4 * rho m) 1)

/-- `DS ⊆ DB`. -/
theorem DS_DB {z0 : Cx} {m : Nat} {w : Cx} (h : DS z0 m w) : DB z0 m w :=
  R.le_trans h (R.ofQ_le (Q.mul_le_mul (ofInt_nonneg 3) (ofInt_le (by decide)) (invSucc_nonneg m) (Q.le_refl _)))

include hB hb hbB hm in
/-- **One disc**: if `Θ` vanishes at the points `i y₀ + d/(j+1)` (`j ≥ 4m+3`), it vanishes on
  `‖z − i y₀‖ ≤ 1/(4m+4)`. -/
theorem disc_zero {y0 : Q} (hy : Q.Le (Q.abs y0 + mq 4 * rho m) b) {d : Cx}
    (hd : ∀ (a : Cx) (n : Nat), R.Eqv (norm (pow d n * a)) (norm a)) (hd1 : R.Le (norm d) (R.ofQ 1))
    (h0 : ∀ j, 4 * m + 3 ≤ j → Eqv (ThF b hB hb (segPt (ctrI y0) d j)) (ofR (R.ofQ 0)))
    {z : Cx} (hz : R.Le (norm (z + -ctrI y0)) (R.ofQ (invSucc (4 * m + 3)))) : Eqv (ThF b hB hb z) (ofR (R.ofQ 0)) := by
  obtain ⟨ωD, hD⟩ := ThF_deriv hB hb hbB
  obtain ⟨ωU, hU⟩ := ThF_ucs hB hb hbB
  have hsub : ∀ w, DB (ctrI y0) m w → BoxS b w := fun w hw => DBi_box hm hy hw
  have hF := hasDerivOnD_mono hsub hD
  exact ident_disc (BS := BTh Kk) hF (ThF_respects b hB hb) (ThF'_respects b hB hb) (fun w hw => ThF_bd hB hb (hsub w hw))
    (fun w hw => ThF'_bd hB hb (hsub w hw))
    (fun k z w hz hw h => hU k z w (hsub z (DS_DB hz)) (hsub w (DS_DB hw)) h)
    (fun w hw => ThF_bd hB hb (hsub w (DS_DB hw))) hd hd1 h0 hz

/-- Shifting a strict inequality of rationals by a constant. -/
def ltQ_shift (c : Q) {a b : Q} (h : R.Lt (R.ofQ a) (R.ofQ b)) : R.Lt (R.ofQ (c + a)) (R.ofQ (c + b)) :=
  ⟨h.n, by
    have w : Q.Lt (a + (invSucc h.n + invSucc h.n)) b := h.witness
    show Q.Lt ((c + a) + (invSucc h.n + invSucc h.n)) (c + b)
    have e1 : Q.Eqv ((c + a) + (invSucc h.n + invSucc h.n)) ((a + (invSucc h.n + invSucc h.n)) + c) := by
      generalize invSucc h.n = s; qeq
    have e2 : Q.Eqv (b + c) (c + b) := by qeq
    exact Q.lt_of_le_of_lt (Q.le_of_eqv e1) (Q.lt_of_lt_of_le (Q.add_lt_add_of_lt_of_le w (Q.le_refl c)) (Q.le_of_eqv e2))⟩

/-- The centre `i k r₀`. -/
abbrev yK (m k : Nat) : Q := mq k * invSucc (4 * m + 3)

theorem yK_nonneg (m k : Nat) : Q.Le 0 (yK m k) := Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _)

theorem yK_mono {m k K : Nat} (h : k ≤ K) : Q.Le (yK m k) (yK m K) :=
  Q.mul_le_mul (ofInt_nonneg _) (ofInt_le (Int.ofNat_le.mpr h)) (invSucc_nonneg _) (Q.le_refl _)

/-- The disc at `i k r₀` lies in the box when `k ≤ K` and `(K) r₀ + 4/(m+1) ≤ b`. -/
theorem yK_box {m k K : Nat} (hk : k ≤ K) {b : Q} (hK : Q.Le (yK m K + mq 4 * rho m) b) :
    Q.Le (Q.abs (yK m k) + mq 4 * rho m) b :=
  Q.le_trans (Q.add_le_add (Q.le_of_eqv_of_le (Q.abs_of_nonneg (yK_nonneg m k)) (yK_mono hk)) (Q.le_refl _)) hK

/-! ## The directions `1` and `−i` -/

theorem norm_negcI_pow_mul (a : Cx) : ∀ n, R.Eqv (norm (pow (-cI) n * a)) (norm a)
  | 0 => norm_respects (one_mul_eqv' a)
  | n + 1 => by
    have e : Eqv (pow (-cI) (n + 1) * a) (pow (-cI) n * (-cI * a)) := mul_assoc3 _ _ _
    refine R.eqv_trans (norm_respects e) (R.eqv_trans (norm_negcI_pow_mul (-cI * a) n) ?_)
    refine R.eqv_trans (norm_respects (⟨RE.eqv [a.re, a.im] (e1 := .add (.mul (.neg (.const 0)) (.var 0)) (.neg (.mul (.neg (.const 1)) (.var 1))))
      (e2 := .neg (.add (.mul (.const 0) (.var 0)) (.neg (.mul (.const 1) (.var 1))))) fun v => by simp only [RE.ev]; qeq,
      RE.eqv [a.re, a.im] (e1 := .add (.mul (.neg (.const 0)) (.var 1)) (.mul (.neg (.const 1)) (.var 0)))
      (e2 := .neg (.add (.mul (.const 0) (.var 1)) (.mul (.const 1) (.var 0)))) fun v => by simp only [RE.ev]; qeq⟩ :
      Eqv (-cI * a) (-(cI * a)))) (R.eqv_trans (norm_neg _) (norm_abs_cI_mul a))

theorem norm_negcI_le : R.Le (norm (-cI)) (R.ofQ 1) := R.le_of_eqv_of_le (norm_neg _) norm_cI_le

/-- The point `i y₀ + 1/(j+1)` is the real point `(1/(j+1), 0)` when `y₀ = 0`. -/
theorem segPt_real (j : Nat) : Eqv (segPt (ctrI 0) (ofR (R.ofQ 1)) j) ⟨R.ofQ (invSucc j), R.ofQ 0⟩ :=
  ⟨RE.eqv [] (e1 := .add (.const 0) (.add (.mul (.const 1) (.const (invSucc j))) (.neg (.mul (.const 0) (.const 0)))))
      (e2 := .const (invSucc j)) fun v => by simp only [RE.ev]; qeq,
   RE.eqv [] (e1 := .add (.const 0) (.add (.mul (.const 1) (.const 0)) (.mul (.const 0) (.const (invSucc j)))))
      (e2 := .const 0) fun v => by simp only [RE.ev]; qeq⟩

/-- The point `i y₀ − i/(j+1)` is `(0, y₀ − 1/(j+1))`. -/
theorem segPt_down (y0 : Q) (j : Nat) : Eqv (segPt (ctrI y0) (-cI) j) ⟨R.ofQ 0, R.ofQ (y0 + -invSucc j)⟩ :=
  ⟨RE.eqv [] (e1 := .add (.const 0) (.add (.mul (.neg (.const 0)) (.const (invSucc j))) (.neg (.mul (.neg (.const 1)) (.const 0)))))
      (e2 := .const 0) fun v => by simp only [RE.ev]; qeq,
   RE.eqv [] (e1 := .add (.const y0) (.add (.mul (.neg (.const 0)) (.const 0)) (.mul (.neg (.const 1)) (.const (invSucc j)))))
      (e2 := .const (y0 + -invSucc j)) fun v => by simp only [RE.ev]; qeq⟩

/-- `‖(0, y) − i y₀‖ = |y − y₀|`. -/
theorem norm_vert (y : R) (y0 : Q) : R.Eqv (norm ((⟨R.ofQ 0, y⟩ : Cx) + -ctrI y0)) (R.abs (y + -R.ofQ y0)) := by
  show R.Eqv (R.abs (R.ofQ 0 + -R.ofQ 0) + R.abs (y + -R.ofQ y0)) (R.abs (y + -R.ofQ y0))
  refine R.eqv_trans (R.add_respects (R.eqv_trans (R.abs_respects (R.add_neg_eqv _)) R.abs_zero_eqv) (R.eqv_refl _)) ?_
  exact RE.eqv [R.abs (y + -R.ofQ y0)] (e1 := .add (.const 0) (.var 0)) (e2 := .var 0) fun v => by simp only [RE.ev]; qeq

include hB hb hbB hm in
/-- **The chain**: `Θ = 0` on every disc `‖z − i k r₀‖ ≤ r₀`, `k ≤ K`. -/
theorem chain_zero {K : Nat} (hK : Q.Le (yK m K + mq 4 * rho m) b) :
    ∀ k, k ≤ K → ∀ z, R.Le (norm (z + -ctrI (yK m k))) (R.ofQ (invSucc (4 * m + 3))) →
      Eqv (ThF b hB hb z) (ofR (R.ofQ 0)) := by
  intro k
  induction k with
  | zero =>
    intro _ z hz
    refine disc_zero hB hb hbB hm (yK_box (Nat.zero_le K) hK) dir_one rs_norm_one_le (fun j hj => ?_) hz
    have e : Eqv (segPt (ctrI (yK m 0)) (ofR (R.ofQ 1)) j) ⟨R.ofQ (invSucc j), R.ofQ 0⟩ :=
      eqv_trans (add_respects (⟨R.eqv_refl _, R.ofQ_eqv (by qeq)⟩ : Eqv (ctrI (yK m 0)) (ctrI 0)) (eqv_refl _)) (segPt_real j)
    refine eqv_trans (ThF_respects b hB hb e) (ThF_real hB hb ?_)
    exact R.le_of_eqv_of_le (R.eqv_trans (R.abs_ofQ_eqv _) (R.ofQ_eqv (Q.abs_of_nonneg (invSucc_nonneg j)))) (R.ofQ_le (invSucc_le_one j))
  | succ k ih =>
    intro hk z hz
    refine disc_zero hB hb hbB hm (yK_box hk hK) (fun a n => norm_negcI_pow_mul a n) norm_negcI_le (fun j hj => ?_) hz
    -- the point `i((k+1) r₀ − 1/(j+1))` lies in the disc at `i k r₀`
    have hj' : Q.Le (invSucc j) (invSucc (4 * m + 3)) := invSucc_anti hj
    have hdist : R.Le (norm ((⟨R.ofQ 0, R.ofQ (yK m (k + 1) + -invSucc j)⟩ : Cx) + -ctrI (yK m k))) (R.ofQ (invSucc (4 * m + 3))) := by
      refine R.le_of_eqv_of_le (norm_vert _ _) ?_
      have e : R.Eqv (R.ofQ (yK m (k + 1) + -invSucc j) + -R.ofQ (yK m k)) (R.ofQ (invSucc (4 * m + 3) + -invSucc j)) := by
        refine R.eqv_trans (R.add_respects (R.eqv_refl _) (negq' _)) (R.eqv_trans R.ofQ_add (R.ofQ_eqv ?_))
        unfold yK; generalize invSucc (4 * m + 3) = r; generalize invSucc j = q
        unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, mq, ofInt, Int.natCast_add]; push_cast; iring
      refine R.le_of_eqv_of_le (R.abs_respects e) (R.le_of_eqv_of_le (R.abs_ofQ_eqv _) (R.ofQ_le ?_))
      have hnn : Q.Le 0 (invSucc (4 * m + 3) + -invSucc j) :=
        Q.le_of_eqv_of_le (by generalize invSucc (4 * m + 3) = r; qeq : Q.Eqv (invSucc (4 * m + 3) + -invSucc (4 * m + 3)) 0)
          (Q.add_le_add (Q.le_refl _) (Q.neg_le_neg' hj'))
      have hle : Q.Le (invSucc (4 * m + 3) + -invSucc j) (invSucc (4 * m + 3)) :=
        Q.le_of_le_of_eqv (Q.add_le_add (Q.le_refl _) (Q.neg_le_neg' (invSucc_nonneg j)))
          (by generalize invSucc (4 * m + 3) = r; qeq)
      exact Q.le_of_eqv_of_le (Q.eqv_symm (Q.abs_of_nonneg hnn)) hle
    exact eqv_trans (ThF_respects b hB hb (segPt_down _ j)) (ih (Nat.le_of_succ_le hk) _ hdist)

/-! ## The cover -/

include hB hb hbB hm in
/-- **`Θ(iy) = 0` for `0 ≤ y ≤ (k+1) r₀`**, `k + 1 ≤ K`. -/
theorem cover_zero {K : Nat} (hK : Q.Le (yK m K + mq 4 * rho m) b) :
    ∀ k, k + 1 ≤ K → ∀ y : R, R.Le (R.ofQ 0) y → R.Le y (R.ofQ (yK m (k + 1))) →
      Eqv (ThF b hB hb ⟨R.ofQ 0, y⟩) (ofR (R.ofQ 0)) := by
  intro k
  induction k with
  | zero =>
    intro hk y hy0 hy1
    refine chain_zero hB hb hbB hm hK 0 (Nat.zero_le _) _ (R.le_of_eqv_of_le (norm_vert y _) ?_)
    have e : R.Eqv (R.abs (y + -R.ofQ (yK m 0))) y := by
      have e0 : R.Eqv (-R.ofQ (yK m 0)) (R.ofQ 0) :=
        R.eqv_trans (negq' _) (R.ofQ_eqv (by qeq : Q.Eqv (-(mq 0 * invSucc (4 * m + 3))) 0))
      exact R.eqv_trans (R.abs_respects (R.eqv_trans (R.add_respects (R.eqv_refl _) e0) (R.add_zero0 _))) (R.abs_of_nonneg hy0)
    exact R.le_of_eqv_of_le e (R.le_of_le_of_eqv hy1 (R.ofQ_eqv (by unfold yK; qeq)))
  | succ k ih =>
    intro hk y hy0 hy1
    -- cotransitivity at `k r₀ + 1/(8m+8) < (k+1) r₀`
    have hlt := ltQ_shift (yK m k) (ltQ_margin (4 * m + 3))
    have eK : Q.Eqv (yK m k + invSucc (4 * m + 3)) (yK m (k + 1)) := by
      unfold yK; generalize invSucc (4 * m + 3) = r
      unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt, Int.natCast_add]; push_cast; iring
    rcases hlt.cotrans y with hA | hB'
    · -- `y > k r₀` and `y ≤ (k+2) r₀`: the disc at `i(k+1) r₀`
      refine chain_zero hB hb hbB hm hK (k + 1) (Nat.le_of_succ_le hk) _ (R.le_of_eqv_of_le (norm_vert y _) ?_)
      refine R.abs_le_of_both ?_ ?_
      · -- `y − (k+1) r₀ ≤ r₀`
        refine R.le_trans (R.add_le_add hy1 (R.le_refl _)) (R.le_of_eqv (R.eqv_trans (R.add_respects (R.eqv_refl _) (negq' _))
          (R.eqv_trans R.ofQ_add (R.ofQ_eqv ?_))))
        unfold yK; generalize invSucc (4 * m + 3) = r
        unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, mq, ofInt, Int.natCast_add]; push_cast; iring
      · -- `(k+1) r₀ − y ≤ r₀` from `y ≥ k r₀`
        have hyk : R.Le (R.ofQ (yK m k)) y :=
          R.le_trans (R.ofQ_le (Q.le_of_le_of_eqv (Q.add_le_add (Q.le_refl _) (invSucc_nonneg _)) (Q.eqv_refl _) |>
            fun h => Q.le_of_eqv_of_le (by generalize yK m k = c; qeq : Q.Eqv (yK m k + 0) (yK m k)) h)) (R.le_of_lt hA)
        have h1 : R.Le (-(y + -R.ofQ (yK m (k + 1)))) (-(R.ofQ (yK m k) + -R.ofQ (yK m (k + 1)))) :=
          R.neg_le_neg (R.add_le_add hyk (R.le_refl _))
        refine R.le_trans h1 (R.le_of_eqv ?_)
        refine R.eqv_trans (R.neg_respects (R.eqv_trans (R.add_respects (R.eqv_refl _) (negq' _)) R.ofQ_add))
          (R.eqv_trans (negq' _) (R.ofQ_eqv ?_))
        unfold yK; generalize invSucc (4 * m + 3) = r
        unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, mq, ofInt, Int.natCast_add]; push_cast; iring
    · exact ih (Nat.le_of_succ_le hk) y hy0 (R.le_of_le_of_eqv (R.le_of_lt hB') (R.ofQ_eqv eK))


/-! ## The functional equation on the arc -/

include hB hb hbB hm in
/-- **The theta functional equation on the arc**: for `0 ≤ y ≤ φ` (with `φ ≤ (K+1) r₀` and
  `(K+1) r₀ + 4/(m+1) ≤ b`), `Θ(iy) = 0`. -/
theorem ThF_arc {K : Nat} (hK : Q.Le (yK m (K + 1) + mq 4 * rho m) b) {φ : Q} (hφK : Q.Le φ (yK m (K + 1)))
    {y : R} (hy0 : R.Le (R.ofQ 0) y) (hy1 : R.Le y (R.ofQ φ)) : Eqv (ThF b hB hb ⟨R.ofQ 0, y⟩) (ofR (R.ofQ 0)) :=
  cover_zero hB hb hbB hm hK K (Nat.le_refl _) y hy0 (R.le_trans hy1 (R.ofQ_le hφK))

/-- Unfolding `Θ(z) = 0` on the box: **`Ψ(−z) = e^{z/2} Ψ(z) + (e^{z/2} − 1)/2`**. -/
theorem theta_fe_of_ThF {z : Cx} (hz : BoxS b z) (h0 : Eqv (ThF b hB hb z) (ofR (R.ofQ 0))) :
    Eqv (Psi Kk (-z) (hB _ (BoxS_neg hz))) (exp (hf * z) * Psi Kk z (hB _ hz) + hf * (exp (hf * z) + -ofR (R.ofQ 1))) := by
  have ec := clTh_on hz
  have e1 : Eqv (Psi Kk (-clTh b z) (negclTh_DK hB hb z)) (Psi Kk (-z) (hB _ (BoxS_neg hz))) := Psi_respects (neg_respects ec) _ _
  have e2 : Eqv (exp (hf * clTh b z) * Psi Kk (clTh b z) (clTh_DK hB hb z)) (exp (hf * z) * Psi Kk z (hB _ hz)) :=
    mul_respects (exp_respects (mul_respects (eqv_refl _) ec)) (Psi_respects ec _ _)
  have e3 : Eqv (hf * (exp (hf * clTh b z) + -ofR (R.ofQ 1))) (hf * (exp (hf * z) + -ofR (R.ofQ 1))) :=
    mul_respects (eqv_refl _) (add_respects (exp_respects (mul_respects (eqv_refl _) ec)) (eqv_refl _))
  have h := eqv_trans (eqv_symm (add_respects (add_respects e1 (neg_respects e2)) (neg_respects e3))) h0
  -- `A − B − C = 0 ⇒ A = B + C`
  generalize Psi Kk (-z) (hB _ (BoxS_neg hz)) = A at h ⊢
  generalize exp (hf * z) * Psi Kk z (hB _ hz) = B at h ⊢
  generalize hf * (exp (hf * z) + -ofR (R.ofQ 1)) = C at h ⊢
  have e : Eqv A ((A + -B + -C) + (B + C)) :=
    ⟨RE.eqv [A.re, B.re, C.re] (e1 := .var 0) (e2 := .add (.add (.add (.var 0) (.neg (.var 1))) (.neg (.var 2))) (.add (.var 1) (.var 2)))
        fun v => by qring,
     RE.eqv [A.im, B.im, C.im] (e1 := .var 0) (e2 := .add (.add (.add (.var 0) (.neg (.var 1))) (.neg (.var 2))) (.add (.var 1) (.var 2)))
        fun v => by qring⟩
  exact eqv_trans e (eqv_trans (add_respects h (eqv_refl _)) (zero_add' _))

/-- The point `(0, y)` lies in the box for `0 ≤ y ≤ φ ≤ b`. -/
theorem box_vert {b φ : Q} (hφb : Q.Le φ b) {y : R} (hy0 : R.Le (R.ofQ 0) y) (hy1 : R.Le y (R.ofQ φ)) :
    BoxS b ⟨R.ofQ 0, y⟩ :=
  ⟨R.le_of_eqv_of_le R.abs_zero_eqv (R.ofQ_le (by decide)), R.le_of_eqv_of_le (R.abs_of_nonneg hy0) (R.le_trans hy1 (R.ofQ_le hφb))⟩

include hB hb hbB hm in
/-- **`ψ(e^{−iy}) = e^{iy/2} ψ(e^{iy}) + (e^{iy/2} − 1)/2` for `0 ≤ y ≤ φ`.** -/
theorem theta_fe_arc {K : Nat} (hK : Q.Le (yK m (K + 1) + mq 4 * rho m) b) {φ : Q} (hφK : Q.Le φ (yK m (K + 1)))
    {y : R} (hy0 : R.Le (R.ofQ 0) y) (hy1 : R.Le y (R.ofQ φ)) (hz : BoxS b ⟨R.ofQ 0, y⟩) :
    Eqv (Psi Kk (-⟨R.ofQ 0, y⟩) (hB _ (BoxS_neg hz)))
      (exp (hf * ⟨R.ofQ 0, y⟩) * Psi Kk ⟨R.ofQ 0, y⟩ (hB _ hz) + hf * (exp (hf * ⟨R.ofQ 0, y⟩) + -ofR (R.ofQ 1))) :=
  theta_fe_of_ThF hB hb hz (ThF_arc hB hb hbB hm hK hφK hy0 hy1)

end Chain

end Cx

end TDLean.Constructive
