/-
  TDLean.Constructive.CxStirAll -- **Stirling's series for every `w`**: `Γ(w) = C · exp(φ(w) + ρ(w))` on
  `Re w ≥ 1/(2j+2)`, with no size restriction on `w`, and `|Im ρ(w)| ≤ (1/12)((Y+2)/Y² + 1/Y)` for `Im w ≥ Y + 1`.

  With the sharp bound `|z|²‖r(z)‖ ≤ 1/6` (`Cx.rS_norm_sharp`) the terms `r(w+k)` of the Stirling series satisfy
  `‖r(w+k)‖ ≤ (2j+2)²/(k+1)²` (`Cx.rkS_dbound`), so **`ρ(w) = Σ_k r(w+k)`** converges for every `w` with
  `Re w ≥ 1/(2j+2)` (`Cx.rhoA`) -- `Cx.rhoS` needed `‖w‖ ≥ Z₀ = 38484936`. Its imaginary part is bounded by
  `Σ_k 1/(12|w+k|²)` with `|w+k|² ≥ max((Im w)², k²)`: **`|Im ρ(w)| ≤ (1/12)((Y+2)/Y² + 1/Y)`** when `Im w ≥ Y + 1`
  (`Cx.rhoA_im_bd`; about `0.012` at `Im w = 15`). Since `Π_{k ≤ M}(w+k) = exp Σ log(w+k)` (`Cx.Pp_exp`), the
  telescoping `Cx.tel_sum`, the shift `Γ(w + Z₀) = Π · Γ(w)` (`Cx.gam_pp`) and Stirling at `w + Z₀` (`Cx.stirling`)
  give **`Γ(w) = C · exp(φ(w) + ρ(w))`** for every `w` (`Cx.stirling_all`), `C = Γ(Z₀+1)e^{−Sx(Z₀+1)}` the constant of
  `Cx.gam_low`. This is the continuous logarithm of `Γ` that the phase of `Z(t)` needs.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxStirSharp
import TDLean.Constructive.CxStirling
import TDLean.Constructive.CxGamShift
import TDLean.Constructive.CxGamLow
import TDLean.Constructive.CxPoisson3
import TDLean.Constructive.CxFubini
import TDLean.Constructive.CxKnDesc
import TDLean.Constructive.CxEMSharp

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem stir_exp_alg (P r f Rs : Cx) :
    Eqv ((P + r) + -((P + -f) + -Rs))
      (f + (Rs + r)) :=
  ⟨RE.eqv [(P).re, (P).im, (r).re, (r).im, (f).re, (f).im, (Rs).re, (Rs).im]
      (e1 := (.add (.add (.var 0) (.var 2)) (.neg (.add (.add (.var 0) (.neg (.var 4))) (.neg (.var 6))))))
      (e2 := (.add (.var 4) (.add (.var 6) (.var 2))))
      fun v => by qrh2,
    RE.eqv [(P).re, (P).im, (r).re, (r).im, (f).re, (f).im, (Rs).re, (Rs).im]
      (e1 := (.add (.add (.var 1) (.var 3)) (.neg (.add (.add (.var 1) (.neg (.var 5))) (.neg (.var 7))))))
      (e2 := (.add (.var 5) (.add (.var 7) (.var 3))))
      fun v => by qrh2⟩

theorem stir_lcomm_alg (a b c : Cx) :
    Eqv (a * (b * c))
      (b * (c * a)) :=
  ⟨RE.eqv [(a).re, (a).im, (b).re, (b).im, (c).re, (c).im]
      (e1 := (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5))))) (.neg (.mul (.var 1) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))))))
      (e2 := (.add (.mul (.var 2) (.add (.mul (.var 4) (.var 0)) (.neg (.mul (.var 5) (.var 1))))) (.neg (.mul (.var 3) (.add (.mul (.var 4) (.var 1)) (.mul (.var 5) (.var 0)))))))
      fun v => by qrh2,
    RE.eqv [(a).re, (a).im, (b).re, (b).im, (c).re, (c).im]
      (e1 := (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))) (.mul (.var 1) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))))))
      (e2 := (.add (.mul (.var 2) (.add (.mul (.var 4) (.var 1)) (.mul (.var 5) (.var 0)))) (.mul (.var 3) (.add (.mul (.var 4) (.var 0)) (.neg (.mul (.var 5) (.var 1)))))))
      fun v => by qrh2⟩

theorem wk_wk_alg (w : Cx) (a b : Nat) :
    Eqv ((w + ofR (R.ofQ (mq a))) + ofR (R.ofQ (mq b)))
      (w + ofR (R.ofQ (mq (a + b)))) :=
  ⟨RE.eqv [(w).re, (w).im]
      (e1 := (.add (.add (.var 0) (.const (mq a))) (.const (mq b))))
      (e2 := (.add (.var 0) (.const (mq (a + b)))))
      fun v => by qrh2,
    RE.eqv [(w).re, (w).im]
      (e1 := (.add (.add (.var 1) (.const 0)) (.const 0)))
      (e2 := (.add (.var 1) (.const 0)))
      fun v => by qrh2⟩


/-- `r` respects `≈` in `z`. -/
theorem rS_resp {e e' : Nat} {z z' : Cx} (hz : R.Le (R.ofQ (invSucc e)) z.re) (hz' : R.Le (R.ofQ (invSucc e')) z'.re)
    (h : Eqv z z') : Eqv (rS z hz) (rS z' hz') :=
  add_respects (mul_respects (add_respects h (eqv_refl _)) (add_respects (log_resp _ _ (add_respects h (eqv_refl _)))
    (neg_respects (log_resp _ _ h)))) (eqv_refl _)

theorem wk_wk (w : Cx) (a b : Nat) : Eqv (wk (wk w a) b) (wk w (a + b)) := wk_wk_alg w a b

/-- `|Im (dLim f)| ≤ G` from `Σ_k |Im f_k| ≤ G` for every partial sum. -/
theorem dLim_im_le_part {f : Nat → Cx} {K j : Nat} (hf : DBound f K j) {G : R}
    (h : ∀ M, R.Le (R.sumR (fun k => R.abs (f k).im) M) G) : R.Le (R.abs (dLim f hf).im) G := by
  refine R.le_of_le_add_small (c := 2) fun k => ?_
  have e := dLim_spec hf k (dμ K j k) (Nat.le_refl _)
  have e1 : R.Eqv (dLim f hf).im ((dsum f (dμ K j k)).im + -(dsum f (dμ K j k) + -dLim f hf).im) :=
    RE.eqv [(dsum f (dμ K j k)).im, (dLim f hf).im] (e1 := .var 1) (e2 := .add (.var 0) (.neg (.add (.var 0) (.neg (.var 1)))))
      fun v => by qrh2
  refine R.le_of_eqv_of_le (R.abs_respects e1) (R.le_trans (R.abs_add_le _ _) (R.add_le_add ?_ ?_))
  · exact R.le_of_eqv_of_le (R.abs_respects (dsum_im f _)) (R.le_trans (R.abs_sumR_le _ _) (h _))
  · exact R.le_of_eqv_of_le (R.abs_neg_eqv _) (R.le_trans (abs_im_le _) (R.le_of_le_of_eqv e (two_k_eqv k)))

section All

variable {j : Nat} {w : Cx}

/-- `Re(w + k) ≥ (k+1)/(2j+2)`. -/
theorem wk_re_ge (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re) (k : Nat) :
    R.Le (R.ofQ (mq (k + 1) * invSucc (2 * j + 1))) (wk w k).re := by
  show R.Le _ (w.re + R.ofQ (mq k))
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (mq (k + 1) * invSucc (2 * j + 1)))
    (e2 := .add (.const (invSucc (2 * j + 1))) (.mul (.const (mq k)) (.const (invSucc (2 * j + 1))))) fun _ => by qrh2)) ?_
  refine R.add_le_add hd ?_
  exact R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg k)) (R.ofQ_le (invSucc_le_one' _)))
    (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq k)) (.const 1)) (e2 := .const (mq k)) fun _ => by qrh2))

/-- `|w + k|² ≥ ((k+1)/(2j+2))²`. -/
theorem wk_normSq_ge (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re) (k : Nat) :
    R.Le (R.ofQ ((mq (k + 1) * invSucc (2 * j + 1)) * (mq (k + 1) * invSucc (2 * j + 1)))) (normSq (wk w k)) := by
  have h := wk_re_ge hd k
  have h0 : R.Le (R.ofQ 0) (R.ofQ (mq (k + 1) * invSucc (2 * j + 1))) :=
    R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _))
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const ((mq (k + 1) * invSucc (2 * j + 1)) * (mq (k + 1) * invSucc (2 * j + 1))))
    (e2 := .mul (.const (mq (k + 1) * invSucc (2 * j + 1))) (.const (mq (k + 1) * invSucc (2 * j + 1)))) fun _ => Q.eqv_refl _)) ?_
  exact R.le_trans (rmul_le2 h h (R.le_trans h0 h) h0) (re_sq_le _)

/-- **The sharp `DBound` of the Stirling series**: `‖r(w+k)‖ ≤ (2j+2)²/(k+1)²`. -/
theorem rkS_dbound (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re) : DBound (rk w hd) ((2 * j + 2) * (2 * j + 2)) 0 := fun k => by
  have hr := rS_norm_sharp (re_shift hd k) (norm_le_cxM (wk w k))
  have hN := wk_normSq_ge hd k
  have h1k : Q.Le 1 (mq (k + 1)) := by
    unfold Q.Le mq ofInt; simp only [show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; omega
  have hδ : R.Le (R.ofQ (invSucc (2 * j + 1))) (R.ofQ (mq (k + 1) * invSucc (2 * j + 1))) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc (2 * j + 1))) (e2 := .const (1 * invSucc (2 * j + 1)))
      fun _ => by qrh2)) (R.ofQ_le (Q.mul_le_mul one_nonneg h1k (invSucc_nonneg _) (Q.le_refl _)))
  have hc : R.Le (R.ofQ (invSucc (4 * j * j + 8 * j + 3)))
      (R.ofQ ((mq (k + 1) * invSucc (2 * j + 1)) * (mq (k + 1) * invSucc (2 * j + 1)))) := by
    refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc (4 * j * j + 8 * j + 3)))
      (e2 := .mul (.const (invSucc (2 * j + 1))) (.const (invSucc (2 * j + 1)))) fun _ => by qrh2)) ?_
    refine R.le_trans (rmul_le2 hδ hδ (R.le_trans (R.ofQ_le (invSucc_nonneg _)) hδ) (R.ofQ_le (invSucc_nonneg _))) (R.le_of_eqv ?_)
    exact RE.eqv [] (e1 := .mul (.const (mq (k + 1) * invSucc (2 * j + 1))) (.const (mq (k + 1) * invSucc (2 * j + 1))))
      (e2 := .const ((mq (k + 1) * invSucc (2 * j + 1)) * (mq (k + 1) * invSucc (2 * j + 1)))) fun _ => Q.eqv_refl _
  have h1 : R.Le (R.ofQ ((mq (k + 1) * invSucc (2 * j + 1)) * (mq (k + 1) * invSucc (2 * j + 1))) * norm (rk w hd k))
      (R.ofQ ((mq (k + 1) * invSucc (2 * j + 1)) * (mq (k + 1) * invSucc (2 * j + 1))) *
        (R.ofQ (mq ((2 * j + 2) * (2 * j + 2))) * R.ofQ (invSucc k * invSucc k))) := by
    refine R.le_trans (R.mul_le_mul_nonneg hN (norm_nonneg _)) (R.le_trans (R.le_of_eqv_of_le
      (R.mul_respects (R.eqv_refl _) (norm_respects (rk_eqv hd k))) hr) ?_)
    refine R.le_trans (R.ofQ_le (by decide : Q.Le (invSucc 5) 1)) (R.le_of_eqv ?_)
    exact RE.eqv [] (e1 := .const 1) (e2 := .mul (.const ((mq (k + 1) * invSucc (2 * j + 1)) * (mq (k + 1) * invSucc (2 * j + 1))))
      (.mul (.const (mq ((2 * j + 2) * (2 * j + 2)))) (.const (invSucc k * invSucc k)))) fun _ => by qrh2
  exact R.le_trans (R.le_cancel hc h1) (R.le_of_eqv (R.mul_respects (R.eqv_refl _) (inv_sq_rpow k)))

/-- **The Stirling series for every `w`**: `ρ(w) = Σ_{k ≥ 0} r(w + k)` on `Re w ≥ 1/(2j+2)`. -/
def rhoA (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re) : Cx := dLim (rk w hd) (rkS_dbound hd)

/-- `X²·|Im r(w+k)| ≤ 1/12` whenever `X² ≤ |w+k|²`. -/
theorem rk_im_X (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re) (k : Nat) {X : R}
    (hX : R.Le (X * X) (normSq (wk w k))) : R.Le (X * X * R.abs (rk w hd k).im) (R.ofQ (invSucc 11)) := by
  have h := rS_im_sharp (re_shift hd k) (norm_le_cxM (wk w k))
  have hn0 := normSq_nonneg (wk w k)
  have e : R.Eqv (normSq (wk w k) * R.abs (rk w hd k).im) (R.abs (normSq (wk w k) * (rS (wk w k) (re_shift hd k)).im)) :=
    R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.abs_respects (rk_eqv hd k).2))
      (R.eqv_symm (R.eqv_trans (R.abs_mul_eqv _ _) (R.mul_respects (R.abs_of_nonneg hn0) (R.eqv_refl _))))
  exact R.le_trans (R.mul_le_mul_nonneg hX (R.abs_nonneg _)) (R.le_of_eqv_of_le e h)

/-- `|Im r(w+k)| ≤ (1/12)/Y²` when `Im w ≥ Y ≥ 1`. -/
theorem rk_im_Y (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re) {Y' : Nat} (hIm : R.Le (R.ofQ (mq (Y' + 1))) w.im) (k : Nat) :
    R.Le (R.abs (rk w hd k).im) (R.ofQ (invSucc 11 * (invSucc Y' * invSucc Y'))) := by
  have hY0 : R.Le (R.ofQ 0) (R.ofQ (mq (Y' + 1))) := R.ofQ_le (ofInt_nonneg _)
  have hX : R.Le (R.ofQ (mq (Y' + 1)) * R.ofQ (mq (Y' + 1))) (normSq (wk w k)) := by
    have hi : R.Eqv (wk w k).im w.im := RE.eqv [w.im] (e1 := .add (.var 0) (.const 0)) (e2 := .var 0) fun v => by qrh2
    refine R.le_trans (rmul_le2 hIm hIm (R.le_trans hY0 hIm) hY0) (R.le_trans (R.le_of_eqv (R.mul_respects (R.eqv_symm hi) (R.eqv_symm hi))) (im_sq_le _))
  have h := rk_im_X hd k hX
  have hc : R.Le (R.ofQ (invSucc 0)) (R.ofQ (mq (Y' + 1)) * R.ofQ (mq (Y' + 1))) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc 0)) (e2 := .mul (.const 1) (.const 1)) fun _ => by qrh2))
      (rmul_le2 (R.ofQ_le (by unfold Q.Le mq ofInt; simp only [show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; omega))
        (R.ofQ_le (by unfold Q.Le mq ofInt; simp only [show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; omega))
        hY0 (R.ofQ_le (by decide)))
  refine R.le_cancel hc (R.le_trans h (R.le_of_eqv ?_))
  exact RE.eqv [] (e1 := .const (invSucc 11)) (e2 := .mul (.mul (.const (mq (Y' + 1))) (.const (mq (Y' + 1))))
    (.const (invSucc 11 * (invSucc Y' * invSucc Y')))) fun _ => by qrh2

/-- `|Im r(w + (m+1))| ≤ (1/12)/(m+1)²` (from `|w + k| ≥ k`, `Re w ≥ 0`). -/
theorem rk_im_k (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re) (m : Nat) :
    R.Le (R.abs (rk w hd (m + 1)).im) (R.ofQ (invSucc 11 * (invSucc m * invSucc m))) := by
  have h0 : R.Le (R.ofQ 0) w.re := R.le_trans (R.ofQ_le (invSucc_nonneg _)) hd
  have hm0 : R.Le (R.ofQ 0) (R.ofQ (mq (m + 1))) := R.ofQ_le (ofInt_nonneg _)
  have hre : R.Le (R.ofQ (mq (m + 1))) (wk w (m + 1)).re := by
    show R.Le _ (w.re + R.ofQ (mq (m + 1)))
    exact R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (mq (m + 1))) (e2 := .add (.const 0) (.const (mq (m + 1)))) fun _ => by qrh2))
      (R.add_le_add h0 (R.le_refl _))
  have hX : R.Le (R.ofQ (mq (m + 1)) * R.ofQ (mq (m + 1))) (normSq (wk w (m + 1))) :=
    R.le_trans (rmul_le2 hre hre (R.le_trans hm0 hre) hm0) (re_sq_le _)
  have h := rk_im_X hd (m + 1) hX
  have hc : R.Le (R.ofQ (invSucc 0)) (R.ofQ (mq (m + 1)) * R.ofQ (mq (m + 1))) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc 0)) (e2 := .mul (.const 1) (.const 1)) fun _ => by qrh2))
      (rmul_le2 (R.ofQ_le (by unfold Q.Le mq ofInt; simp only [show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; omega))
        (R.ofQ_le (by unfold Q.Le mq ofInt; simp only [show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; omega))
        hm0 (R.ofQ_le (by decide)))
  refine R.le_cancel hc (R.le_trans h (R.le_of_eqv ?_))
  exact RE.eqv [] (e1 := .const (invSucc 11)) (e2 := .mul (.mul (.const (mq (m + 1))) (.const (mq (m + 1))))
    (.const (invSucc 11 * (invSucc m * invSucc m)))) fun _ => by qrh2

/-- The bound on the imaginary part of the series: `(1/12)((Y'+2)/(Y'+1)² + 1/(Y'+1))`. -/
abbrev rhoBd (Y' : Nat) : Q := invSucc 11 * (mq (Y' + 2) * (invSucc Y' * invSucc Y') + invSucc Y')

/-- **`|Im ρ(w)| ≤ (1/12)((Y+2)/Y² + 1/Y)`** for `Im w ≥ Y + 1` (`Y = Y' + 1`). -/
theorem rhoA_im_bd (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re) {Y' : Nat} (hIm : R.Le (R.ofQ (mq (Y' + 1))) w.im) :
    R.Le (R.abs (rhoA hd).im) (R.ofQ (rhoBd Y')) := by
  have hA : R.Le (R.ofQ 0) (R.ofQ (invSucc 11 * (invSucc Y' * invSucc Y'))) :=
    R.ofQ_le (Q.mul_nonneg (invSucc_nonneg _) (Q.mul_nonneg (invSucc_nonneg _) (invSucc_nonneg _)))
  have hB : R.Le (R.ofQ 0) (R.ofQ (invSucc 11 * invSucc Y')) := R.ofQ_le (Q.mul_nonneg (invSucc_nonneg _) (invSucc_nonneg _))
  -- the head `k ≤ Y'+1` costs at most `(Y'+2)·A`
  have hhead : ∀ M, M ≤ Y' + 1 → R.Le (R.sumR (fun k => R.abs (rk w hd k).im) M)
      (R.ofQ (mq (Y' + 2)) * R.ofQ (invSucc 11 * (invSucc Y' * invSucc Y'))) := fun M hM => by
    refine R.le_trans (R.sumR_le fun i _ => rk_im_Y hd hIm i) (R.le_trans (R.le_of_eqv (R.sumR_constR _ M)) ?_)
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
    -- the tail `k = Y' + 1 + 1 + i`: `|Im r_k| ≤ (1/12)/(Y'+1+i+1)²`, summing to `≤ (1/12)/(Y'+1)`
    refine R.le_trans (R.sumR_le (c := fun i => R.ofQ (invSucc 11) * R.ofQ (invSucc (Y' + 1 + i) * invSucc (Y' + 1 + i))) fun i _ => ?_)
      (R.le_trans (R.le_of_eqv (R.sumR_smul (R.ofQ (invSucc 11)) (fun i => R.ofQ (invSucc (Y' + 1 + i) * invSucc (Y' + 1 + i))) q)) ?_)
    · rw [show Y' + 1 + 1 + i = Y' + 1 + i + 1 by omega]
      exact R.le_trans (rk_im_k hd (Y' + 1 + i)) (R.le_of_eqv (RE.eqv []
        (e1 := .const (invSucc 11 * (invSucc (Y' + 1 + i) * invSucc (Y' + 1 + i))))
        (e2 := .mul (.const (invSucc 11)) (.const (invSucc (Y' + 1 + i) * invSucc (Y' + 1 + i)))) fun _ => Q.eqv_refl _))
    · refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 11)) (R.le_trans (ss_le_add_nn (R.ofQ_le (invSucc_nonneg _))) (qsq_tail Y' q))) ?_
      exact R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (invSucc 11)) (.const (invSucc Y'))) (e2 := .const (invSucc 11 * invSucc Y')) fun _ => Q.eqv_refl _)

/-! ## Stirling's formula for every `w` -/

/-- `Π_{k ≤ M}(w + k) = exp(Σ_{k ≤ M} log(w + k))`. -/
theorem Pp_exp (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re) : ∀ M, Eqv (Pp (M + 1) w) (exp (dsum (lzk w hd) M))
  | 0 => eqv_trans (one_mul_eqv' _) (eqv_symm (Cx.exp_log _ _))
  | M + 1 => eqv_trans (mul_respects (Pp_exp hd M) (eqv_symm (Cx.exp_log _ _))) (eqv_symm (exp_add _ _))

theorem phk_shift (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re) (M : Nat) :
    Eqv (phk (wk w (M + 1)) (re_shift hd (M + 1)) 0) (phk w hd (M + 1)) :=
  add_respects (mul_respects (add_respects (wk_zero _) (eqv_refl _)) (log_resp _ _ (wk_zero _))) (neg_respects (wk_zero _))

theorem rk_shift (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re) (M i : Nat) :
    Eqv (rk (wk w (M + 1)) (re_shift hd (M + 1)) i) (rk w hd (M + 1 + i)) :=
  eqv_trans (rk_eqv _ i) (eqv_trans (rS_resp _ _ (wk_wk w (M + 1) i)) (eqv_symm (rk_eqv hd _)))

/-- `ρ(w) = Σ_{k ≤ M} r(w+k) + ρ_old(w + M + 1)` once `‖w + M + 1‖ ≥ Z₀`. -/
theorem rhoA_split (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re) (M : Nat) (hZ : R.Le (R.ofQ (mq Z0)) (norm (wk w (M + 1)))) :
    Eqv (rhoA hd) (dsum (rk w hd) M + rhoS (wk w (M + 1)) (re_shift hd (M + 1)) hZ) := by
  show Eqv (dLim (rk w hd) (rkS_dbound hd)) _
  refine eqv_trans (dLim_shiftM (rkS_dbound hd) (M + 1)) (add_respects (eqv_symm (dsum_esum _ M)) ?_)
  exact dLim_congr _ _ fun i => eqv_symm (rk_shift hd M i)


theorem stir_e1 (G D : Cx) : Eqv G (exp (-D) * (exp D * G)) :=
  eqv_symm (eqv_trans (eqv_symm (mul_assoc _ _ _)) (eqv_trans (mul_respects (eqv_trans (mul_comm' (exp (-D)) (exp D))
    (exp_mul_exp_neg' D)) (eqv_refl G)) (one_mul_eqv' G)))

theorem stir_e3 (G C X : Cx) (h : Eqv (G * exp (-X)) C) : Eqv G (C * exp X) :=
  eqv_trans (eqv_symm (mul_one_eqv G)) (eqv_trans (mul_respects (eqv_refl G) (eqv_symm (eqv_trans (mul_comm' (exp (-X)) (exp X))
    (exp_mul_exp_neg' X)))) (eqv_trans (eqv_symm (mul_assoc G (exp (-X)) (exp X))) (mul_respects h (eqv_refl (exp X)))))

theorem stir_e4 (C X D : Cx) : Eqv (exp (-D) * (C * exp X)) (C * exp (X + -D)) :=
  eqv_trans (stir_lcomm_alg _ _ _) (mul_respects (eqv_refl C) (eqv_symm (exp_add X (-D))))

/-- The Stirling constant `C = Γ(Z₀+1) e^{−Sx(Z₀+1)}` (the reference point of `Cx.gam_low`). -/
abbrev stirC : Cx :=
  Gam (2 * 1 + 1) (Z0 + 1) (gpt Z0) (gpt_re_ge (2 * 1 + 1) Z0) (gpt_norm_le Z0) *
    exp (-Sx (gpt Z0) (gpt_re_ge (2 * 1 + 1) Z0) (R.le_trans (mq_cast_le (Nat.le_succ _)) (gpt_norm_ge _)))

/-- `M₀ + 1 = Z₀`. -/
abbrev stM0 : Nat := 8 * lgK 1 2 + 7

theorem Z0_le_M0 : Z0 ≤ stM0 + 1 := by unfold Z0 stM0; omega

/-- **Stirling's formula for every `w`**: `Γ(w) = C · exp(φ(w) + ρ(w))` on `Re w ≥ 1/(2j+2)`, `‖w‖ ≤ S`. -/
theorem stirling_all (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re) {S : Nat} (hS : R.Le (norm w) (R.ofQ (mq S))) :
    Eqv (Gam (2 * j + 1) S w hd hS) (stirC * exp (phk w hd 0 + rhoA hd)) := by
  have h0 : R.Le (R.ofQ 0) w.re := R.le_trans (R.ofQ_le (invSucc_nonneg _)) hd
  have hd' : R.Le (R.ofQ (invSucc (2 * j + 1))) (wk w (stM0 + 1)).re := re_shift hd (stM0 + 1)
  have hS' : R.Le (norm (wk w (stM0 + 1))) (R.ofQ (mq (S + (stM0 + 1)))) := norm_shN_le hS (stM0 + 1)
  have hZ' : R.Le (R.ofQ (mq Z0)) (norm (wk w (stM0 + 1))) :=
    R.le_trans (mq_cast_le Z0_le_M0) (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (mq (stM0 + 1)))
      (e2 := .add (.const 0) (.const (mq (stM0 + 1)))) fun _ => by qrh2))
      (R.le_trans (R.add_le_add h0 (R.le_refl _)) (norm_wk_re w (stM0 + 1))))
  have h1 := gam_pp hd hS (stM0 + 1) (shN_re_ge hd (stM0 + 1)) (norm_shN_le hS (stM0 + 1))
  have hPp := Pp_exp hd stM0
  have hst := stirling hd' (gpt_re_ge (2 * 1 + 1) Z0) hS' (gpt_norm_le Z0) hZ' (R.le_trans (mq_cast_le (Nat.le_succ _)) (gpt_norm_ge _))
  -- `Γ(w') = exp(D)·Γ(w)` and `Γ(w') = C·exp(Sx w')`
  have e2 : Eqv (exp (dsum (lzk w hd) stM0) * Gam (2 * j + 1) S w hd hS)
      (Gam (2 * j + 1) (S + (stM0 + 1)) (wk w (stM0 + 1)) hd' hS') :=
    eqv_symm (eqv_trans h1 (mul_respects hPp (eqv_refl _)))
  have e3 : Eqv (Gam (2 * j + 1) (S + (stM0 + 1)) (wk w (stM0 + 1)) hd' hS') (stirC * exp (Sx (wk w (stM0 + 1)) hd' hZ')) :=
    stir_e3 _ _ _ hst
  have e1 : Eqv (Gam (2 * j + 1) S w hd hS) (exp (-dsum (lzk w hd) stM0) * (exp (dsum (lzk w hd) stM0) * Gam (2 * j + 1) S w hd hS)) :=
    stir_e1 _ _
  have e4 : Eqv (exp (-dsum (lzk w hd) stM0) * (stirC * exp (Sx (wk w (stM0 + 1)) hd' hZ')))
      (stirC * exp (Sx (wk w (stM0 + 1)) hd' hZ' + -dsum (lzk w hd) stM0)) :=
    stir_e4 _ _ _
  have e5 : Eqv (Sx (wk w (stM0 + 1)) hd' hZ' + -dsum (lzk w hd) stM0) (phk w hd 0 + rhoA hd) :=
    eqv_trans (add_respects (add_respects (phk_shift hd stM0) (eqv_refl _)) (neg_respects (tel_sum hd stM0)))
      (eqv_trans (stir_exp_alg _ _ _ _) (add_respects (eqv_refl _) (eqv_symm (rhoA_split hd stM0 hZ'))))
  exact eqv_trans e1 (eqv_trans (mul_respects (eqv_refl _) (eqv_trans e2 e3)) (eqv_trans e4 (mul_respects (eqv_refl _) (exp_respects e5))))


end All

end Cx

end TDLean.Constructive
