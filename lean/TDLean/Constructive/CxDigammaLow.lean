/-
  TDLean.Constructive.CxDigammaLow -- **certified lower bounds for `Re ψ` and `Im ψ` at moderate points.**

  `ψ = Γ′/Γ`. `Cx.psi_line_low` (W772) bounds `Re ψ` from below on the line `¼ + it/2`, `t ≥ 100`, where Stirling's
  series applies directly. Here the point `w` may be small: the recurrence `ψ(w) = ψ(w + N) − Σ_{k<N} 1/(w + k)`
  (`Cx.psi_shiftA`) moves it to `z = w + N` with `Re z` large, where Stirling's series is sharp.

  * `Cx.rhoA_im_bd'`, `Cx.rhoS_sharp'`, `Cx.rho_ratio_sharp'`: the sharp bounds of Stirling's series `ρ` for
    `Re w ≥ Y + 1` (the versions in `CxStirAll`, `CxSpeiserSign` ask for `Im w ≥ Y + 1`).
  * **`Cx.psi_far`**: for `Re z ≥ Y + 6`, `‖ψ(z) − φ′(z)‖ ≤ 8(m+1)/(A+1)`, `φ′(z) = log z − 1/(2z)`, once
    `4·rhoBd Y·Eb ≤ 1/(A+1)` and `e^{4·rhoBd Y} ≤ Eb`.
  * **`Cx.psi_re_low`**: for `x1 ≤ Re w ≤ x2`, `y1 ≤ |Im w|`, `x1 ≥ ¼`:
    `Re ψ(w) ≥ cLog − 2/(Y+6) − 8(m+1)/(A+1) − Σ_{k<N} U_k`, `U_k ≥ (x2+k)/((x1+k)² + y1²)`, under the rational
    check `Cx.psiReOK` (`e^{cLog} ≤ Y + 6 ≤ x1 + N` and the Stirling condition). The sum is the computable rational
    `Cx.psiSumU`, rounded up.
  * **`Cx.psi_im_low`**: for `x1 ≤ Re w ≤ x2`, `0 ≤ y1 ≤ Im w ≤ y2`, `x1 ≥ ¼`:
    `Im ψ(w) ≥ Σ_{k<N} V_k − 8(m+1)/(A+1)`, `V_k ≤ y1/((x2+k)² + y2²)` (`Cx.psiSumV`, rounded down), using
    `Im φ′(z) ≥ 0` for `Im z ≥ 0`.
  * `Cx.psi_shift_far`: the common core, `ψ(w) = X − Σ_{k<N} 1/(w+k)` with `‖X − φ′(w+N)‖ ≤ 8(m+1)/(A+1)`, under the
    rational check `Cx.psiFarOK`; `Cx.inv_re_ub`, `Cx.inv_im_lb`, `Cx.sumI_re_le`, `Cx.sumI_im_ge`: the terms and sums.
  * Instances (`N = 300`, box radius `4`, i.e. `m = 0`; each kernel check takes about a second):
    **`Cx.psi_re_one`**: `Re ψ(w) ≥ −0.62` for `Re w = 1`, any `Im w` (the bound computed is `≈ −0.6007`; the true
    minimum over the line is `ψ(1) = −γ ≈ −0.5772`);
    **`Cx.psi_im_q`**: `Im ψ(w) ≥ 1` for `¼ ≤ Re w ≤ 1`, `Im w = 103/4` (the bound computed is `≈ 1.4475`).

  These are bounds for `Γ′/Γ` only. Nothing here concerns the zeros of `ζ`, and nothing here is progress on RH.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxSpeiserSign
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Stirling's series for `Re w ≥ Y + 1` -/

section Im

variable {j : Nat} {w : Cx}

theorem rk_im_of_sq (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re) (k : Nat) {Y' : Nat}
    (hX : R.Le (R.ofQ (mq (Y' + 1)) * R.ofQ (mq (Y' + 1))) (normSq (wk w k))) :
    R.Le (R.abs (rk w hd k).im) (R.ofQ (invSucc 11 * (invSucc Y' * invSucc Y'))) := by
  have h := rk_im_X hd k hX
  refine R.le_cancel (inv_sq_cancel Y') (R.le_trans h (R.le_of_eqv ?_))
  exact RE.eqv [] (e1 := .const (invSucc 11)) (e2 := .mul (.mul (.const (mq (Y' + 1))) (.const (mq (Y' + 1))))
    (.const (invSucc 11 * (invSucc Y' * invSucc Y')))) fun _ => by qrh2

/-- `|Im r(w+k)| ≤ (1/12)/Y²` when `Re w ≥ Y ≥ 1`. -/
theorem rk_im_Yre (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re) {Y' : Nat} (hRe : R.Le (R.ofQ (mq (Y' + 1))) w.re) (k : Nat) :
    R.Le (R.abs (rk w hd k).im) (R.ofQ (invSucc 11 * (invSucc Y' * invSucc Y'))) := by
  have hY0 : R.Le (R.ofQ 0) (R.ofQ (mq (Y' + 1))) := R.ofQ_le (ofInt_nonneg _)
  have hre : R.Le (R.ofQ (mq (Y' + 1))) (wk w k).re := by
    show R.Le _ (w.re + R.ofQ (mq k))
    exact R.le_trans hRe (R.le_trans (R.le_of_eqv (R.eqv_symm (R.add_zero0 _))) (R.add_le_add (R.le_refl _) (R.ofQ_le (ofInt_nonneg _))))
  exact rk_im_of_sq hd k (R.le_trans (rmul_le2 hre hre (R.le_trans hY0 hre) hY0) (re_sq_le _))

/-- The assembly of the head and the tail, for the imaginary part. -/
theorem rhoA_im_bd_of (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re) {Y' : Nat}
    (hhd : ∀ k, R.Le (R.abs (rk w hd k).im) (R.ofQ (invSucc 11 * (invSucc Y' * invSucc Y')))) :
    R.Le (R.abs (rhoA hd).im) (R.ofQ (rhoBd Y')) := by
  have hA : R.Le (R.ofQ 0) (R.ofQ (invSucc 11 * (invSucc Y' * invSucc Y'))) :=
    R.ofQ_le (Q.mul_nonneg (invSucc_nonneg _) (Q.mul_nonneg (invSucc_nonneg _) (invSucc_nonneg _)))
  have hB : R.Le (R.ofQ 0) (R.ofQ (invSucc 11 * invSucc Y')) := R.ofQ_le (Q.mul_nonneg (invSucc_nonneg _) (invSucc_nonneg _))
  have hhead : ∀ M, M ≤ Y' + 1 → R.Le (R.sumR (fun k => R.abs (rk w hd k).im) M)
      (R.ofQ (mq (Y' + 2)) * R.ofQ (invSucc 11 * (invSucc Y' * invSucc Y'))) := fun M hM => by
    refine R.le_trans (R.sumR_le fun i _ => hhd i) (R.le_trans (R.le_of_eqv (R.sumR_constR _ M)) ?_)
    exact R.mul_le_mul_nonneg (mq_cast_le (by omega)) hA
  show R.Le (R.abs (dLim (rk w hd) (rkS_dbound hd)).im) _
  refine dLim_im_le_part (rkS_dbound hd) fun M => ?_
  have eG : R.Eqv (R.ofQ (rhoBd Y')) (R.ofQ (mq (Y' + 2)) * R.ofQ (invSucc 11 * (invSucc Y' * invSucc Y')) + R.ofQ (invSucc 11 * invSucc Y')) :=
    RE.eqv [] (e1 := .const (rhoBd Y')) (e2 := .add (.mul (.const (mq (Y' + 2))) (.const (invSucc 11 * (invSucc Y' * invSucc Y'))))
      (.const (invSucc 11 * invSucc Y'))) fun _ => by unfold rhoBd; qrh2
  refine R.le_of_le_of_eqv ?_ (R.eqv_symm eG)
  rcases Nat.lt_or_ge M (Y' + 2) with hM | hM
  · exact R.le_trans (hhead M (by omega)) (ss_le_add_nn hB)
  · obtain ⟨q, rfl⟩ : ∃ q, M = (Y' + 1) + (q + 1) := ⟨M - (Y' + 2), by omega⟩
    refine R.le_of_eqv_of_le (R.sumR_split _ (Y' + 1) q) (R.add_le_add (hhead _ (Nat.le_refl _)) ?_)
    refine R.le_trans (R.sumR_le (c := fun i => R.ofQ (invSucc 11) * R.ofQ (invSucc (Y' + 1 + i) * invSucc (Y' + 1 + i))) fun i _ => ?_)
      (R.le_trans (R.le_of_eqv (R.sumR_smul (R.ofQ (invSucc 11)) (fun i => R.ofQ (invSucc (Y' + 1 + i) * invSucc (Y' + 1 + i))) q)) ?_)
    · rw [show Y' + 1 + 1 + i = Y' + 1 + i + 1 by omega]
      exact R.le_trans (rk_im_k hd (Y' + 1 + i)) (R.le_of_eqv (RE.eqv []
        (e1 := .const (invSucc 11 * (invSucc (Y' + 1 + i) * invSucc (Y' + 1 + i))))
        (e2 := .mul (.const (invSucc 11)) (.const (invSucc (Y' + 1 + i) * invSucc (Y' + 1 + i)))) fun _ => Q.eqv_refl _))
    · refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 11)) (R.le_trans (ss_le_add_nn (R.ofQ_le (invSucc_nonneg _))) (qsq_tail Y' q))) ?_
      exact R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (invSucc 11)) (.const (invSucc Y'))) (e2 := .const (invSucc 11 * invSucc Y')) fun _ => Q.eqv_refl _)

/-- **`|Im ρ(w)| ≤ (1/12)((Y+2)/Y² + 1/Y)`** for `Re w ≥ Y + 1` (`Y = Y' + 1`). -/
theorem rhoA_im_bd' (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re) {Y' : Nat} (hRe : R.Le (R.ofQ (mq (Y' + 1))) w.re) :
    R.Le (R.abs (rhoA hd).im) (R.ofQ (rhoBd Y')) :=
  rhoA_im_bd_of hd (rk_im_Yre hd hRe)

end Im

/-- `‖ρ(w)‖ ≤ 2·(1/12)((Y+2)/Y² + 1/Y)` for `Re w ≥ Y + 1`. -/
theorem rhoS_sharp' {j Y : Nat} {w : Cx} (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re)
    (hZ : R.Le (R.ofQ (mq Z0)) (norm w)) (hRe : R.Le (R.ofQ (mq (Y + 1))) w.re) :
    R.Le (norm (rhoS w hd hZ)) (R.ofQ (rhoBd Y + rhoBd Y)) :=
  R.le_trans (R.le_of_eqv (norm_respects (rhoS_eqv_A hd hZ)))
    (R.le_trans (R.add_le_add (rhoA_re_bd' hd hRe) (rhoA_im_bd' hd hRe)) (R.le_of_eqv R.ofQ_add))

/-- `‖e^{ρ(z) − ρ(w)} − 1‖ ≤ 1/(A+1)` for `Re z, Re w ≥ Y + 1`, under a rational check. -/
theorem rho_ratio_sharp' {j S Y A : Nat} {Eb : Q} {z w : Cx} (hz : SD j S z) (hw : SD j S w)
    (hRz : R.Le (R.ofQ (mq (Y + 1))) z.re) (hRw : R.Le (R.ofQ (mq (Y + 1))) w.re)
    (hE : R.Le (R.exp (R.ofQ (rhoBd Y + rhoBd Y + (rhoBd Y + rhoBd Y)))) (R.ofQ Eb))
    (hA : Q.Le ((rhoBd Y + rhoBd Y + (rhoBd Y + rhoBd Y)) * Eb) (invSucc A)) :
    R.Le (norm (exp (-rhoS (j := j) w hw.1.1 hw.2) * exp (rhoS (j := j) z hz.1.1 hz.2) + -ofR (R.ofQ 1)))
      (R.ofQ (invSucc A)) :=
  R.le_trans (R.le_of_eqv (norm_respects (add_respects (eqv_symm (exp_add _ _)) (eqv_refl _))))
    (R.le_trans (exp_near_one (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add
      (R.le_of_eqv_of_le (norm_neg _) (rhoS_sharp' _ _ hRw)) (rhoS_sharp' _ _ hRz)) (R.le_of_eqv R.ofQ_add))) hE)
      (R.ofQ_le hA))

/-! ## The box around a far point, and `ψ − φ′` there -/

/-- The box of radius `4/(m+1)` around `z`, `Re z ≥ Y + 6`, lies in Stirling's region and in `Re s ≥ Y + 1`. -/
theorem far_box {j Y Sz m : Nat} {z : Cx} (hY : Z0 ≤ Y + 1) (hRe : R.Le (R.ofQ (mq (Y + 6))) z.re)
    (hSz : R.Le (norm z) (R.ofQ (mq Sz))) :
    ∀ s, Box (rqa (32 * m + 31) z).1 (rqa (32 * m + 31) z).2 (mq 4 * rho m) s →
      SD j (Sz + 10) s ∧ R.Le (R.ofQ (mq (Y + 1))) s.re := by
  intro s hb
  have hre := R.near_tri hb.1 (abs_seq z.re (32 * m + 31))
  have h4 : Q.Le (mq 4 * rho m) (mq 4) := by
    unfold Q.Le rho mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; omega
  have hq5 : Q.Le (mq 4 * rho m + invSucc (32 * m + 31)) (mq 5) :=
    Q.le_trans (Q.add_le_add h4 (invSucc_le_one _)) (by decide)
  have hq10 : Q.Le (mq 4 * rho m + mq 4 * rho m + (invSucc (32 * m + 31) + invSucc (32 * m + 31))) (mq 10) :=
    Q.le_trans (Q.add_le_add (Q.add_le_add h4 h4) (Q.add_le_add (invSucc_le_one _) (invSucc_le_one _))) (by decide)
  have hd := R.le_trans (box_near hb) (R.ofQ_le hq10)
  have h2 : R.Le (R.ofQ (mq (Y + 1))) s.re :=
    R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (mq (Y + 1)))
      (e2 := .add (.const (mq (Y + 6))) (.neg (.const (mq 5)))) fun v => by qrpr))
      (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.ofQ_le hq5))))
      (R.sub_le_of_near hre hRe)
  have h1 : R.Le (R.ofQ (invSucc (2 * j + 1))) s.re :=
    R.le_trans (R.ofQ_le (Q.le_trans (invSucc_le_one _) (by
      unfold Q.Le mq ofInt; simp only [show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; omega))) h2
  refine ⟨⟨⟨h1, ?_⟩, R.le_trans (mq_cast_le hY) (R.le_trans h2 (R.le_trans (R.le_abs_self' _) (abs_re_le s)))⟩, h2⟩
  exact R.le_trans (R.le_of_eqv_of_le (norm_respects (sz_alg s z)) (norm_add_le _ _))
    (R.le_trans (R.add_le_add hd hSz) (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (mq 10)) (.const (mq Sz)))
      (e2 := .const (mq (Sz + 10))) fun v => by qrpr)))

/-- **`‖ψ(z) − φ′(z)‖ ≤ 8(m+1)/(A+1)` for `Re z ≥ Y + 6`**, under the rational check on Stirling's series. -/
theorem psi_far {j Y Sz m A : Nat} {Eb : Q} {z : Cx} (hY : Z0 ≤ Y + 1) (hRe : R.Le (R.ofQ (mq (Y + 6))) z.re)
    (hSz : R.Le (norm z) (R.ofQ (mq Sz)))
    (hE : R.Le (R.exp (R.ofQ (rhoBd Y + rhoBd Y + (rhoBd Y + rhoBd Y)))) (R.ofQ Eb))
    (hA : Q.Le ((rhoBd Y + rhoBd Y + (rhoBd Y + rhoBd Y)) * Eb) (invSucc A))
    (hz : SD j (Sz + 10) z) (ag : Apart0 (Gam (2 * j + 1) (Sz + 10) z hz.1.1 hz.1.2)) :
    R.Le (norm (GamD (2 * j + 1) (Sz + 10) z hz.1.1 hz.1.2 * inv _ ag + -phDD j (Sz + 10) z hz))
      (R.ofQ (mq (2 * (1 * 2)) * mq (2 * (m + 1)) * invSucc A)) :=
  psi_stir_sharp (m := m) (A := A) hz (fun s hs => (far_box hY hRe hSz s hs).1) ag (apart_exp (norm_le_bd _))
    (fun s hs hb => rho_ratio_sharp' (Y := Y) hs hz (far_box (j := j) hY hRe hSz s hb).2
      (far_box (j := j) hY hRe hSz z (box_self m z)).2 hE hA) (by omega)

/-- `Re log z ≥ c` once `e^c ≤ q ≤ Re z`. -/
theorem lg_re_low' {e S : Nat} {z : Cx} (hz : LD e S z) {c q : Q} (hc : R.Le (R.exp (R.ofQ c)) (R.ofQ q))
    (hq : Q.Le 0 q) (hq2 : R.Le (R.ofQ q * R.ofQ q) (z.re * z.re)) : R.Le (R.ofQ c) (lgD e S z hz).re := by
  refine R.le_of_exp_le (R.le_of_sq_le_pos (R.expPosBound _) (R.exp_nonneg _) ?_)
  have h2 := R.exp_half_log_sq ((R.posBound_of_ge e hz.1).sumSq z.im)
  have h3 : R.Le (z.re * z.re) (z.re * z.re + z.im * z.im) :=
    R.le_trans (R.le_of_eqv (RE.eqv [z.re * z.re] (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by qringc))
      (R.add_le_add (R.le_refl _) (R.mul_self_nonneg _))
  exact R.le_trans (rmul_le2 hc hc (R.ofQ_le hq) (R.exp_nonneg _)) (R.le_trans hq2 (R.le_trans h3
    (R.le_of_eqv (R.eqv_symm h2))))

/-! ## Reciprocals of positive reals between rationals -/

theorem dgl_qinv_mul {c : Q} (h : 0 < c.num) : Q.Eqv (c * qinvS c) 1 := by
  unfold qinvS; rw [dif_pos h]; unfold Q.Eqv
  simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]
  push_cast; rw [Int.toNat_of_nonneg (Int.le_of_lt h)]; iring

theorem dgl_qinv_nonneg (c : Q) : Q.Le 0 (qinvS c) := by
  unfold qinvS; split
  · unfold Q.Le; simp only [show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; omega
  · exact Q.le_refl _

/-- `1/x ≤ 1/c` for `0 < c ≤ x`. -/
theorem rinv_le_q {x : R} (hx : R.PosBound x) {c : Q} (hc : R.Le (R.ofQ c) x) (h1 : Q.Eqv (c * qinvS c) 1) :
    R.Le (R.inv x hx) (R.ofQ (qinvS c)) :=
  R.le_of_mul_le_mul_pos hx (R.le_trans (R.le_of_eqv (R.mul_inv x hx)) (R.le_trans (R.le_of_eqv (R.eqv_trans
    (R.ofQ_eqv (Q.eqv_symm h1)) (ofQ_mul2 _ _))) (R.mul_le_mul_nonneg hc (R.ofQ_le (dgl_qinv_nonneg c)))))

/-- `1/c ≤ 1/x` for `0 < x ≤ c`. -/
theorem q_le_rinv {x : R} (hx : R.PosBound x) {c : Q} (hc : R.Le x (R.ofQ c)) (h1 : Q.Eqv (c * qinvS c) 1) :
    R.Le (R.ofQ (qinvS c)) (R.inv x hx) :=
  R.le_of_mul_le_mul_pos hx (R.le_trans (R.mul_le_mul_nonneg hc (R.ofQ_le (dgl_qinv_nonneg c)))
    (R.le_of_eqv (R.eqv_trans (R.eqv_symm (ofQ_mul2 _ _)) (R.eqv_trans (R.ofQ_eqv h1) (R.eqv_symm (R.mul_inv x hx))))))

theorem dgl_num_pos {a y : Q} (ha : Q.Le (invSucc 3) a) : 0 < (a * a + y * y).num :=
  Q.num_pos_of_ge (c := 15) (Q.le_trans (Q.le_trans (show Q.Le (invSucc 15) (invSucc 3 * invSucc 3) by decide)
    (Q.mul_le_mul (invSucc_nonneg 3) ha (invSucc_nonneg 3) ha)) (Q.le_add_of_nonneg_right (Q.mul_self_nonneg y)))

theorem dgl_sq_const (u y : Q) : R.Eqv (R.ofQ (u * u + y * y)) (R.ofQ u * R.ofQ u + R.ofQ y * R.ofQ y) :=
  RE.eqv [] (e1 := .const (u * u + y * y)) (e2 := .add (.mul (.const u) (.const u)) (.mul (.const y) (.const y)))
    fun _ => Q.eqv_refl _

/-- **`Re (1/p) ≤ u2/(u1² + y²)`** for `¼ ≤ u1 ≤ Re p ≤ u2`, `0 ≤ y ≤ |Im p|`. -/
theorem inv_re_ub {p : Cx} (a : Apart0 p) {u1 u2 y : Q} (hu : Q.Le (invSucc 3) u1) (hy : Q.Le 0 y)
    (h1 : R.Le (R.ofQ u1) p.re) (h2 : R.Le p.re (R.ofQ u2)) (h3 : R.Le (R.ofQ y) (R.abs p.im)) :
    R.Le (inv p a).re (R.ofQ (u2 * qinvS (u1 * u1 + y * y))) := by
  have hu0 : R.Le (R.ofQ 0) (R.ofQ u1) := R.ofQ_le (Q.le_trans (invSucc_nonneg 3) hu)
  have hn : R.Le (R.ofQ (u1 * u1 + y * y)) (normSq p) :=
    R.le_trans (R.le_of_eqv (dgl_sq_const u1 y))
      (R.add_le_add (rmul_le2 h1 h1 (R.le_trans hu0 h1) hu0) (sq_le_of_abs (R.ofQ_le hy) h3))
  have hi := rinv_le_q (normSqPB a) hn (dgl_qinv_mul (dgl_num_pos hu))
  show R.Le (p.re * R.inv (normSq p) (normSqPB a)) _
  exact R.le_trans (rmul_le2 h2 hi (R.le_trans hu0 (R.le_trans h1 h2)) (R.inv_nonneg _ _))
    (R.le_of_eqv (R.eqv_symm (ofQ_mul2 _ _)))

/-- **`−Im (1/p) ≥ y1/(u2² + y2²)`** for `¼ ≤ u1 ≤ Re p ≤ u2`, `0 ≤ y1 ≤ Im p ≤ y2`. -/
theorem inv_im_lb {p : Cx} (a : Apart0 p) {u1 u2 y1 y2 : Q} (hu : Q.Le (invSucc 3) u1) (hy : Q.Le 0 y1)
    (h1 : R.Le (R.ofQ u1) p.re) (h2 : R.Le p.re (R.ofQ u2)) (h3 : R.Le (R.ofQ y1) p.im) (h4 : R.Le p.im (R.ofQ y2)) :
    R.Le (R.ofQ (y1 * qinvS (u2 * u2 + y2 * y2))) (-(inv p a).im) := by
  have hu0 : R.Le (R.ofQ 0) (R.ofQ u1) := R.ofQ_le (Q.le_trans (invSucc_nonneg 3) hu)
  have hy0 : R.Le (R.ofQ 0) (R.ofQ y1) := R.ofQ_le hy
  have hu2 : Q.Le (invSucc 3) u2 := Q.le_trans hu (R.ofQ_le_reflect (R.le_trans h1 h2))
  have hn : R.Le (normSq p) (R.ofQ (u2 * u2 + y2 * y2)) :=
    R.le_trans (R.add_le_add (rmul_le2 h2 h2 (R.le_trans (R.le_trans hu0 h1) h2) (R.le_trans hu0 h1))
      (rmul_le2 h4 h4 (R.le_trans (R.le_trans hy0 h3) h4) (R.le_trans hy0 h3))) (R.le_of_eqv (R.eqv_symm (dgl_sq_const u2 y2)))
  have hi := q_le_rinv (normSqPB a) hn (dgl_qinv_mul (dgl_num_pos hu2))
  show R.Le _ (-(-(p.im * R.inv (normSq p) (normSqPB a))))
  exact R.le_trans (R.le_of_eqv (ofQ_mul2 _ _)) (R.le_trans (rmul_le2 h3 hi (R.le_trans hy0 h3)
    (R.ofQ_le (dgl_qinv_nonneg _))) (R.le_of_eqv (R.eqv_symm (R.neg_neg_eqv _))))

/-! ## The computable sums -/

/-- An upper bound of `(x2+k)/((x1+k)² + y1²)`, rounded up to denominator `2^P`. -/
def psiU (P : Nat) (x1 x2 y1 : Q) (k : Nat) : Q :=
  rup P ((x2 + mq k) * qinvS ((x1 + mq k) * (x1 + mq k) + y1 * y1))

/-- An upper bound of `Σ_{k<N} (x2+k)/((x1+k)² + y1²)`. -/
def psiSumU (P : Nat) (x1 x2 y1 : Q) : Nat → Q
  | 0 => 0
  | N + 1 => rup P (psiSumU P x1 x2 y1 N + psiU P x1 x2 y1 N)

/-- A lower bound of `y1/((x2+k)² + y2²)`, rounded down to denominator `2^P`. -/
def psiV (P : Nat) (x2 y1 y2 : Q) (k : Nat) : Q :=
  rdn P (y1 * qinvS ((x2 + mq k) * (x2 + mq k) + y2 * y2))

/-- A lower bound of `Σ_{k<N} y1/((x2+k)² + y2²)`. -/
def psiSumV (P : Nat) (x2 y1 y2 : Q) : Nat → Q
  | 0 => 0
  | N + 1 => rdn P (psiSumV P x2 y1 y2 N + psiV P x2 y1 y2 N)

theorem shift_re_lo {w : Cx} {x : Q} (h : R.Le (R.ofQ x) w.re) (k : Nat) :
    R.Le (R.ofQ (x + mq k)) (w + ofR (R.ofQ (mq k))).re :=
  R.le_trans (R.le_of_eqv (R.eqv_symm R.ofQ_add)) (R.add_le_add h (R.le_refl _))

theorem shift_re_hi {w : Cx} {x : Q} (h : R.Le w.re (R.ofQ x)) (k : Nat) :
    R.Le (w + ofR (R.ofQ (mq k))).re (R.ofQ (x + mq k)) :=
  R.le_trans (R.add_le_add h (R.le_refl _)) (R.le_of_eqv R.ofQ_add)

theorem shift_im (w : Cx) (k : Nat) : R.Eqv (w + ofR (R.ofQ (mq k))).im w.im := R.add_zero0 _

/-- **`Re Σ_{k<N} 1/(w+k) ≤ psiSumU`**. -/
theorem sumI_re_le {w : Cx} (hs : ZStrip 3 w) {P : Nat} {x1 x2 y1 : Q} (hx : Q.Le (invSucc 3) x1) (hy : Q.Le 0 y1)
    (h1 : R.Le (R.ofQ x1) w.re) (h2 : R.Le w.re (R.ofQ x2)) (h3 : R.Le (R.ofQ y1) (R.abs w.im)) :
    ∀ N, R.Le (sumI hs N).re (R.ofQ (psiSumU P x1 x2 y1 N))
  | 0 => R.le_refl _
  | N + 1 => by
    have ht := inv_re_ub (apart_of_re (zs_shift hs (ofInt_nonneg N)))
      (Q.le_trans hx (Q.le_add_of_nonneg_right (ofInt_nonneg N))) hy (shift_re_lo h1 N) (shift_re_hi h2 N)
      (R.le_trans h3 (R.le_of_eqv (R.abs_respects (R.eqv_symm (shift_im w N)))))
    show R.Le ((sumI hs N).re + _) _
    exact R.le_trans (R.add_le_add (sumI_re_le hs hx hy h1 h2 h3 N) (R.le_trans ht (R.ofQ_le (rup_ge P _))))
      (R.le_trans (R.le_of_eqv R.ofQ_add) (R.ofQ_le (rup_ge P _)))

/-- **`−Im Σ_{k<N} 1/(w+k) ≥ psiSumV`**. -/
theorem sumI_im_ge {w : Cx} (hs : ZStrip 3 w) {P : Nat} {x1 x2 y1 y2 : Q} (hx : Q.Le (invSucc 3) x1) (hy : Q.Le 0 y1)
    (h1 : R.Le (R.ofQ x1) w.re) (h2 : R.Le w.re (R.ofQ x2)) (h3 : R.Le (R.ofQ y1) w.im) (h4 : R.Le w.im (R.ofQ y2)) :
    ∀ N, R.Le (R.ofQ (psiSumV P x2 y1 y2 N)) (-(sumI hs N).im)
  | 0 => R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .neg (.const 0)) fun _ => by show Q.Eqv 0 (-0); decide)
  | N + 1 => by
    have ht := inv_im_lb (apart_of_re (zs_shift hs (ofInt_nonneg N)))
      (Q.le_trans hx (Q.le_add_of_nonneg_right (ofInt_nonneg N))) hy (shift_re_lo h1 N) (shift_re_hi h2 N)
      (R.le_trans h3 (R.le_of_eqv (R.eqv_symm (shift_im w N))))
      (R.le_trans (R.le_of_eqv (shift_im w N)) h4)
    show R.Le _ (-((sumI hs N).im + _))
    refine R.le_trans (R.ofQ_le (rdn_le P _)) (R.le_trans (R.le_of_eqv (R.eqv_symm R.ofQ_add)) ?_)
    refine R.le_trans (R.add_le_add (sumI_im_ge hs hx hy h1 h2 h3 h4 N) (R.le_trans (R.ofQ_le (rdn_le P _)) ht)) ?_
    exact R.le_of_eqv (RE.eqv [(sumI hs N).im, (inv (w + ofR (R.ofQ (mq N))) (apart_of_re (zs_shift hs (ofInt_nonneg N)))).im]
      (e1 := .add (.neg (.var 0)) (.neg (.var 1))) (e2 := .neg (.add (.var 0) (.var 1))) fun v => by qringc)

/-! ## The shift to Stirling's region -/

/-- The rational check on the Stirling side: `x1 ≥ ¼`, `Y + 1 ≥ 48`, `Y + 6 ≤ x1 + N`, `4·rhoBd Y ≤ 1/64` and
  `4·rhoBd Y·(127/125) ≤ 1/(A+1)`. -/
def psiFarOK (x1 : Q) (N Y A : Nat) : Bool :=
  decide (Q.Le (invSucc 3) x1) && decide (Z0 ≤ Y + 1) && decide (Q.Le (mq (Y + 6)) (x1 + mq N)) &&
  decide (Q.Le (rhoBd Y + rhoBd Y + (rhoBd Y + rhoBd Y)) (invSucc 63)) &&
  decide (Q.Le ((rhoBd Y + rhoBd Y + (rhoBd Y + rhoBd Y)) * ⟨127, 125, by decide⟩) (invSucc A))

/-- **`ψ(w) = X − Σ_{k<N} 1/(w+k)` with `‖X − φ′(w+N)‖ ≤ 8(m+1)/(A+1)`** (`X = ψ(w+N)`), for `Re w ≥ x1`. -/
theorem psi_shift_far {N Y m A : Nat} {x1 : Q} (hOK : psiFarOK x1 N Y A = true) {j S : Nat} {w : Cx}
    (h1 : ZStrip j w) (h2 : R.Le (norm w) (R.ofQ (mq S))) (a : Apart0 (Gam j S w h1 h2))
    (hx1 : R.Le (R.ofQ x1) w.re) :
    ∃ (hs : ZStrip 3 w) (hz : SD 1 (S + N + 10) (w + ofR (R.ofQ (mq N)))) (X : Cx),
      R.Le (R.ofQ (mq (Y + 6))) (w + ofR (R.ofQ (mq N))).re ∧
      R.Le (norm (X + -phDD 1 (S + N + 10) _ hz)) (R.ofQ (mq (2 * (1 * 2)) * mq (2 * (m + 1)) * invSucc A)) ∧
      Eqv (GamD j S w h1 h2 * inv _ a) (X + -sumI hs N) := by
  simp only [psiFarOK, Bool.and_eq_true, decide_eq_true_eq] at hOK
  obtain ⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩ := hOK
  have hs : ZStrip 3 w := R.le_trans (R.ofQ_le c1) hx1
  have hRe : R.Le (R.ofQ (mq (Y + 6))) (w + ofR (R.ofQ (mq N))).re := R.le_trans (R.ofQ_le c3) (shift_re_lo hx1 N)
  have hSz : R.Le (norm (w + ofR (R.ofQ (mq N)))) (R.ofQ (mq (S + N))) := bd_add h2 (norm_mq_le N)
  have hz : SD 1 (S + N + 10) (w + ofR (R.ofQ (mq N))) := (far_box (j := 1) (m := m) c2 hRe hSz _ (box_self m _)).1
  have hS' : S + N ≤ S + N + 10 := by omega
  have sh := psi_shiftA (S := S + N + 10) (S0 := S) hs h2 N hS'
  have ag : Apart0 (Gam (2 * 1 + 1) (S + N + 10) (w + ofR (R.ofQ (mq N))) hz.1.1 hz.1.2) :=
    (gaA (zs_shift hs (ofInt_nonneg N)) (R.le_trans (bd_add h2 (norm_mq_le N)) (mq_cast_le hS'))).congr
      (Gam_resp (eqv_refl _) _ _ _ _)
  have ps := psi_far (j := 1) (m := m) (A := A) c2 hRe hSz (R.le_trans (R.exp_mono (R.ofQ_le c4)) exp64_le) c5 hz ag
  have eA : Eqv (GamD j S w h1 h2 * inv _ a)
      (GamD 3 (S + N + 10) w hs (R.le_trans h2 (mq_cast_le (Nat.le_trans (Nat.le_add_right S N) hS'))) *
        inv _ (gaA hs (R.le_trans h2 (mq_cast_le (Nat.le_trans (Nat.le_add_right S N) hS'))))) :=
    mul_respects (GamD_resp (eqv_refl _) _ _ _ _) (inv_resp (Gam_resp (eqv_refl _) _ _ _ _) _ _)
  have eP : Eqv (GamD 3 (S + N + 10) (w + ofR (R.ofQ (mq N))) (zs_shift hs (ofInt_nonneg N))
        (R.le_trans (bd_add h2 (norm_mq_le N)) (mq_cast_le hS')) *
        inv _ (gaA (zs_shift hs (ofInt_nonneg N)) (R.le_trans (bd_add h2 (norm_mq_le N)) (mq_cast_le hS'))))
      (GamD (2 * 1 + 1) (S + N + 10) (w + ofR (R.ofQ (mq N))) hz.1.1 hz.1.2 * inv _ ag) :=
    mul_respects (GamD_resp (eqv_refl _) _ _ _ _) (inv_resp (Gam_resp (eqv_refl _) _ _ _ _) _ _)
  exact ⟨hs, hz, _, hRe, ps, eqv_trans eA (eqv_trans (eqv_symm (dgas_alg _ (sumI hs N)))
    (add_respects (eqv_trans (eqv_symm sh) eP) (eqv_refl _)))⟩

/-! ## The real part -/

/-- The rational check for `Cx.psi_re_low`: the Stirling side, `y1 ≥ 0`, and `e^{cLog} ≤ Y + 6`. -/
def psiReOK (x1 y1 cLog : Q) (N Y A : Nat) : Bool :=
  psiFarOK x1 N Y A && decide (Q.Le 0 y1) && expOK cLog (kE cLog) && decide (Q.Le (expHi cLog (kE cLog)) (mq (Y + 6)))

/-- The lower bound `cLog − 2/(Y+6) − 8(m+1)/(A+1) − Σ_{k<N} U_k`. -/
def psiReLow (P : Nat) (x1 x2 y1 cLog : Q) (N Y m A : Nat) : Q :=
  cLog + -(mq 2 * invSucc (Y + 5)) + -(mq (2 * (1 * 2)) * mq (2 * (m + 1)) * invSucc A) + -(psiSumU P x1 x2 y1 N)

/-- **A lower bound of `Re ψ(w)`** for `x1 ≤ Re w ≤ x2`, `y1 ≤ |Im w|`, by shifting `w` to `w + N`. -/
theorem psi_re_low {P N Y m A : Nat} {x1 x2 y1 cLog : Q} (hOK : psiReOK x1 y1 cLog N Y A = true) {j S : Nat} {w : Cx}
    (h1 : ZStrip j w) (h2 : R.Le (norm w) (R.ofQ (mq S))) (a : Apart0 (Gam j S w h1 h2))
    (hx1 : R.Le (R.ofQ x1) w.re) (hx2 : R.Le w.re (R.ofQ x2)) (hy1 : R.Le (R.ofQ y1) (R.abs w.im)) :
    R.Le (R.ofQ (psiReLow P x1 x2 y1 cLog N Y m A)) (GamD j S w h1 h2 * inv _ a).re := by
  simp only [psiReOK, Bool.and_eq_true, decide_eq_true_eq] at hOK
  obtain ⟨⟨⟨c0, c6⟩, c7⟩, c8⟩ := hOK
  obtain ⟨hs, hz, X, hRe, ps, ew⟩ := psi_shift_far (m := m) c0 h1 h2 a hx1
  have c1 : Q.Le (invSucc 3) x1 := by
    simp only [psiFarOK, Bool.and_eq_true, decide_eq_true_eq] at c0; exact c0.1.1.1.1
  have hY0 : R.Le (R.ofQ 0) (R.ofQ (mq (Y + 6))) := R.ofQ_le (ofInt_nonneg _)
  have hlg : R.Le (R.ofQ cLog) (lgD (2 * 1 + 1) (S + N + 10) _ hz.1).re :=
    lg_re_low' hz.1 (R.le_trans (expEnc_spec c7).2 (R.ofQ_le c8)) (ofInt_nonneg _)
      (rmul_le2 hRe hRe (R.le_trans hY0 hRe) hY0)
  have hB : R.Le (R.ofQ (mq (Y + 5 + 1))) (norm (w + ofR (R.ofQ (mq N)))) :=
    R.le_trans hRe (R.le_trans (R.le_abs_self' _) (abs_re_le _))
  have hph := R.le_trans (R.add_le_add hlg (R.le_refl (-R.ofQ (mq 2 * invSucc (Y + 5))))) (phDD_re_low hz hB)
  have hψ := R.sub_le_of_near (re_sub_near ps) hph
  have hsum := sumI_re_le hs (P := P) c1 c6 hx1 hx2 hy1 N
  refine R.le_trans ?_ (R.le_of_eqv (R.eqv_symm ew.1))
  show R.Le _ (X.re + -(sumI hs N).re)
  exact R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (psiReLow P x1 x2 y1 cLog N Y m A))
    (e2 := .add (.add (.add (.const cLog) (.neg (.const (mq 2 * invSucc (Y + 5)))))
      (.neg (.const (mq (2 * (1 * 2)) * mq (2 * (m + 1)) * invSucc A)))) (.neg (.const (psiSumU P x1 x2 y1 N))))
    fun _ => Q.eqv_refl _)) (R.add_le_add hψ (R.neg_le_neg hsum))

/-! ## The imaginary part -/

/-- `|Im a − Im b| ≤ d` from `‖a − b‖ ≤ d`. -/
theorem im_sub_near {a b : Cx} {d : Q} (h : R.Le (norm (a + -b)) (R.ofQ d)) :
    R.Le (R.abs (a.im + -b.im)) (R.ofQ d) := R.le_trans (abs_im_le (a + -b)) h

/-- **`Im φ′(w) ≥ 0`** for `Im w ≥ 0`: `Im φ′(w) = arg w + Im w/(2|w|²)`. -/
theorem phDD_im_nonneg {j S : Nat} {w : Cx} (hw : SD j S w) (h0 : R.Le (R.ofQ 0) w.im) :
    R.Le (R.ofQ 0) (phDD j S w hw).im := by
  have e := ss_ph (lgD (2 * j + 1) S w hw.1) w (ofR (R.ofQ qhalf)) (inv w (apart_of_re hw.1.1)) (mul_inv _ _)
  refine R.le_trans ?_ (R.le_of_eqv (R.eqv_symm e.2))
  have hL : R.Le (R.ofQ 0) (lgD (2 * j + 1) S w hw.1).im := R.arctan_nonneg (R.div_nonneg _ h0)
  have hI : R.Le (R.ofQ 0) (-(ofR (R.ofQ qhalf) * inv w (apart_of_re hw.1.1)).im) := by
    refine R.le_trans (R.mul_nonneg (R.ofQ_le (show Q.Le 0 qhalf by unfold qhalf Q.Le; decide))
      (R.div_nonneg (normSqPB (apart_of_re hw.1.1)) h0)) (R.le_of_eqv ?_)
    exact RE.eqv [w.im, R.inv (normSq w) (normSqPB (apart_of_re hw.1.1)), (inv w (apart_of_re hw.1.1)).re]
      (e1 := .mul (.const qhalf) (.mul (.var 0) (.var 1)))
      (e2 := .neg (.add (.mul (.const qhalf) (.neg (.mul (.var 0) (.var 1)))) (.mul (.const 0) (.var 2))))
      fun v => by qringc
  exact R.add_nonneg' hL hI

/-- The rational check for `Cx.psi_im_low`: the Stirling side and `y1 ≥ 0`. -/
def psiImOK (x1 y1 : Q) (N Y A : Nat) : Bool := psiFarOK x1 N Y A && decide (Q.Le 0 y1)

/-- The lower bound `Σ_{k<N} V_k − 8(m+1)/(A+1)`. -/
def psiImLow (P : Nat) (x2 y1 y2 : Q) (N m A : Nat) : Q :=
  0 + -(mq (2 * (1 * 2)) * mq (2 * (m + 1)) * invSucc A) + psiSumV P x2 y1 y2 N

/-- **A lower bound of `Im ψ(w)`** for `x1 ≤ Re w ≤ x2`, `0 ≤ y1 ≤ Im w ≤ y2`, by shifting `w` to `w + N`. -/
theorem psi_im_low {P N Y m A : Nat} {x1 x2 y1 y2 : Q} (hOK : psiImOK x1 y1 N Y A = true) {j S : Nat} {w : Cx}
    (h1 : ZStrip j w) (h2 : R.Le (norm w) (R.ofQ (mq S))) (a : Apart0 (Gam j S w h1 h2))
    (hx1 : R.Le (R.ofQ x1) w.re) (hx2 : R.Le w.re (R.ofQ x2)) (hy1 : R.Le (R.ofQ y1) w.im)
    (hy2 : R.Le w.im (R.ofQ y2)) :
    R.Le (R.ofQ (psiImLow P x2 y1 y2 N m A)) (GamD j S w h1 h2 * inv _ a).im := by
  simp only [psiImOK, Bool.and_eq_true, decide_eq_true_eq] at hOK
  obtain ⟨c0, c6⟩ := hOK
  obtain ⟨hs, hz, X, hRe, ps, ew⟩ := psi_shift_far (m := m) c0 h1 h2 a hx1
  have c1 : Q.Le (invSucc 3) x1 := by
    simp only [psiFarOK, Bool.and_eq_true, decide_eq_true_eq] at c0; exact c0.1.1.1.1
  have hz0 : R.Le (R.ofQ 0) (w + ofR (R.ofQ (mq N))).im :=
    R.le_trans (R.le_trans (R.ofQ_le c6) hy1) (R.le_of_eqv (R.eqv_symm (shift_im w N)))
  have hψ := R.sub_le_of_near (im_sub_near ps) (phDD_im_nonneg hz hz0)
  have hsum := sumI_im_ge hs (P := P) c1 c6 hx1 hx2 hy1 hy2 N
  refine R.le_trans ?_ (R.le_of_eqv (R.eqv_symm ew.2))
  show R.Le _ (X.im + -(sumI hs N).im)
  exact R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (psiImLow P x2 y1 y2 N m A))
    (e2 := .add (.add (.const 0) (.neg (.const (mq (2 * (1 * 2)) * mq (2 * (m + 1)) * invSucc A))))
      (.const (psiSumV P x2 y1 y2 N))) fun _ => Q.eqv_refl _)) (R.add_le_add hψ hsum)

/-! ## Two instances -/

/-- The check for `Re w = 1`: `N = 300`, `Y = 295`, `A = 435`, `e^{5.707} ≤ 301`. -/
theorem psiReOK_one : psiReOK 1 0 ⟨5707, 1000, by decide⟩ 300 295 435 = true := by decide +kernel

/-- `5.707 − 2/301 − 8/436 − Σ_{k<300} 1/(1+k) ≥ −0.62` (the value is `≈ −0.6007`). -/
theorem psiReLow_one : Q.Le (-⟨62, 100, by decide⟩) (psiReLow 40 1 1 0 ⟨5707, 1000, by decide⟩ 300 295 0 435) := by
  decide +kernel

/-- **`Re ψ(w) ≥ −0.62` on the line `Re w = 1`** (no condition on `Im w`). -/
theorem psi_re_one {j S : Nat} {w : Cx} (h1 : ZStrip j w) (h2 : R.Le (norm w) (R.ofQ (mq S)))
    (a : Apart0 (Gam j S w h1 h2)) (hx1 : R.Le (R.ofQ 1) w.re) (hx2 : R.Le w.re (R.ofQ 1)) :
    R.Le (R.ofQ (-⟨62, 100, by decide⟩)) (GamD j S w h1 h2 * inv _ a).re :=
  R.le_trans (R.ofQ_le psiReLow_one) (psi_re_low psiReOK_one h1 h2 a hx1 hx2 (R.abs_nonneg _))

/-- The check for `¼ ≤ Re w ≤ 1`: `N = 300`, `Y = 294`, `A = 433`. -/
theorem psiImOK_q : psiImOK (invSucc 3) ⟨103, 4, by decide⟩ 300 294 433 = true := by decide +kernel

/-- `Σ_{k<300} (103/4)/((1+k)² + (103/4)²) − 8/434 ≥ 1` (the value is `≈ 1.4475`). -/
theorem psiImLow_q : Q.Le 1 (psiImLow 40 1 ⟨103, 4, by decide⟩ ⟨103, 4, by decide⟩ 300 0 433) := by
  decide +kernel

/-- **`Im ψ(w) ≥ 1` for `¼ ≤ Re w ≤ 1`, `Im w = 103/4`.** -/
theorem psi_im_q {j S : Nat} {w : Cx} (h1 : ZStrip j w) (h2 : R.Le (norm w) (R.ofQ (mq S)))
    (a : Apart0 (Gam j S w h1 h2)) (hx1 : R.Le (R.ofQ (invSucc 3)) w.re) (hx2 : R.Le w.re (R.ofQ 1))
    (hy1 : R.Le (R.ofQ ⟨103, 4, by decide⟩) w.im) (hy2 : R.Le w.im (R.ofQ ⟨103, 4, by decide⟩)) :
    R.Le (R.ofQ 1) (GamD j S w h1 h2 * inv _ a).im :=
  R.le_trans (R.ofQ_le psiImLow_q) (psi_im_low psiImOK_q h1 h2 a hx1 hx2 hy1 hy2)

end Cx

end TDLean.Constructive

