/-
  TDLean.PureReal.CStirAll308 -- **H207: Stirling's series for every `w`, with no axioms at all** (the parts of
  `TDLean.Constructive.CxStirAll` the height-308 chain uses): with the sharp `|z|²‖r(z)‖ ≤ 1/6` (`C.rS_norm_sharp`)
  the terms of the Stirling series satisfy `‖r(w+k)‖ ≤ (2j+2)²/(k+1)²` (`C.rkS_dbound`), so `ρ(w) = Σ_k r(w+k)`
  converges for every `w` with `Re w ≥ 1/(2j+2)` (`C.rhoA`), with `|Im ρ(w)| ≤ (1/12)((Y+2)/Y² + 1/Y)` for
  `Im w ≥ Y + 1` (`C.rhoA_im_bd`), and **`Γ(w) = C · exp(φ(w) + ρ(w))`** for every such `w` (`C.stirling_all`).

  Guards: `TDLean/Audit/PureRealWave247.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CStirSharp308
import TDLean.PureReal.CGamLow
import TDLean.PureReal.CGammaLeft
import TDLean.PureReal.CPoisson3
import TDLean.PureReal.CKnDesc308
import TDLean.PureReal.CEuler
import TDLean.PureReal.CLine
import TDLean.PureReal.CLogHolo
import TDLean.PureReal.CXiIVT

set_option Elab.async false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

set_option linter.unusedSimpArgs false

namespace C

theorem nat_ex_add {a b : Nat} (h : a ≤ b) : ∃ k, b = a + k := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | step _ ih => obtain ⟨k, hk⟩ := ih; exact ⟨k + 1, congrArg Nat.succ hk⟩

theorem dsum_imS (f : Nat → C) : ∀ N, R.Eqv (dsum f N).im (R.sumR (fun i => (f i).im) N)
  | 0 => R.eqv_refl _
  | N + 1 => R.add_respects (dsum_imS f N) (R.eqv_refl _)

theorem qsq_stepS (k : Nat) : Q.Le (invSucc (k + 1) * invSucc (k + 1) + invSucc (k + 1)) (invSucc k) :=
  Q.le_trans (Q.le_of_eqv (show Q.Eqv (invSucc (k + 1) * invSucc (k + 1) + invSucc (k + 1))
      ((invSucc (k + 1) * invSucc (k + 1) + invSucc (k + 1)) + 0) by pring))
    (Q.le_trans (Q.add_le_add (Q.le_refl _) (Q.mul_nonneg (Q.invSucc_nonneg k) (Q.mul_nonneg (Q.invSucc_nonneg _) (Q.invSucc_nonneg _))))
      (Q.le_of_eqv (show Q.Eqv (invSucc (k + 1) * invSucc (k + 1) + invSucc (k + 1) + invSucc k * (invSucc (k + 1) * invSucc (k + 1)))
        (invSucc k) by pring)))

theorem qsq_tailS (N0 : Nat) : ∀ M, R.Le (R.sumR (fun m => R.ofQ (invSucc (N0 + 1 + m) * invSucc (N0 + 1 + m))) M +
    R.ofQ (invSucc (N0 + 1 + M))) (R.ofQ (invSucc N0))
  | 0 => R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (invSucc (N0 + 1 + 0) * invSucc (N0 + 1 + 0)))
      (.const (invSucc (N0 + 1 + 0)))) (e2 := .const (invSucc (N0 + 1) * invSucc (N0 + 1) + invSucc (N0 + 1))) fun _ => Q.eqv_refl' _))
      (R.ofQ_le (qsq_stepS N0))
  | M + 1 => by
    have ih := qsq_tailS N0 M
    have st := R.ofQ_le (qsq_stepS (N0 + 1 + M))
    refine R.le_trans ?_ ih
    show R.Le (R.sumR (fun m => R.ofQ (invSucc (N0 + 1 + m) * invSucc (N0 + 1 + m))) M +
      R.ofQ (invSucc (N0 + 1 + (M + 1)) * invSucc (N0 + 1 + (M + 1))) + R.ofQ (invSucc (N0 + 1 + (M + 1)))) _
    refine R.le_trans (R.le_of_eqv ?_) (R.add_le_add (R.le_refl _) st)
    exact RE.eqv [R.sumR (fun m => R.ofQ (invSucc (N0 + 1 + m) * invSucc (N0 + 1 + m))) M]
      (e1 := .add (.add (.var 0) (.const (invSucc (N0 + 1 + (M + 1)) * invSucc (N0 + 1 + (M + 1)))))
        (.const (invSucc (N0 + 1 + (M + 1)))))
      (e2 := .add (.var 0) (.const (invSucc (N0 + 1 + (M + 1)) * invSucc (N0 + 1 + (M + 1)) + invSucc (N0 + 1 + (M + 1)))))
      fun _ => by show Q.Eqv (_ + _ + _) (_ + (_ + _)); pring

theorem R.le_cancelS {c : Nat} {X P Q' : R} (hX : R.Le (R.ofQ (invSucc c)) X) (h : R.Le (X * Q') (X * P)) :
    R.Le Q' P := by
  have hm := R.mul_invC hX
  have hi : R.Le (R.ofQ 0) (R.invC c X) := R.inv_nonneg _
  have e : ∀ Y : R, R.Eqv Y (R.invC c X * (X * Y)) := fun Y =>
    R.eqv_trans (RE.eqvQ [Y] (e1 := .var 0) (e2 := .mul (.const 1) (.var 0)) (by decide +kernel))
      (R.eqv_trans (R.mul_respects (R.eqv_symm hm) (R.eqv_refl _)) (RE.eqvQ [X, R.invC c X, Y]
        (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2)) (e2 := .mul (.var 1) (.mul (.var 0) (.var 2))) (by decide +kernel)))
  exact R.le_of_eqv_of_le (e Q') (R.le_of_le_of_eqv (R.mul_le_mul_left hi h) (R.eqv_symm (e P)))

theorem one_le_qnS (n : Nat) : Q.Le 1 (qn (n + 1)) :=
  Q.le_trans (show Q.Le 1 (qn 1) by decide) (Q.ofZ_le (Z.ofNat_le (Nat.succ_le_succ (Nat.zero_le n))))

theorem stir_exp_alg (P r f Rs : C) :
    Eqv ((P + r) + -((P + -f) + -Rs))
      (f + (Rs + r)) :=
  ⟨RE.eqvQ [(P).re, (P).im, (r).re, (r).im, (f).re, (f).im, (Rs).re, (Rs).im]
      (e1 := (.add (.add (.var 0) (.var 2)) (.neg (.add (.add (.var 0) (.neg (.var 4))) (.neg (.var 6))))))
      (e2 := (.add (.var 4) (.add (.var 6) (.var 2))))
      (by decide +kernel),
    RE.eqvQ [(P).re, (P).im, (r).re, (r).im, (f).re, (f).im, (Rs).re, (Rs).im]
      (e1 := (.add (.add (.var 1) (.var 3)) (.neg (.add (.add (.var 1) (.neg (.var 5))) (.neg (.var 7))))))
      (e2 := (.add (.var 5) (.add (.var 7) (.var 3))))
      (by decide +kernel)⟩

theorem stir_lcomm_alg (a b c : C) :
    Eqv (a * (b * c))
      (b * (c * a)) :=
  ⟨RE.eqvQ [(a).re, (a).im, (b).re, (b).im, (c).re, (c).im]
      (e1 := (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5))))) (.neg (.mul (.var 1) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))))))
      (e2 := (.add (.mul (.var 2) (.add (.mul (.var 4) (.var 0)) (.neg (.mul (.var 5) (.var 1))))) (.neg (.mul (.var 3) (.add (.mul (.var 4) (.var 1)) (.mul (.var 5) (.var 0)))))))
      (by decide +kernel),
    RE.eqvQ [(a).re, (a).im, (b).re, (b).im, (c).re, (c).im]
      (e1 := (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))) (.mul (.var 1) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))))))
      (e2 := (.add (.mul (.var 2) (.add (.mul (.var 4) (.var 1)) (.mul (.var 5) (.var 0)))) (.mul (.var 3) (.add (.mul (.var 4) (.var 0)) (.neg (.mul (.var 5) (.var 1)))))))
      (by decide +kernel)⟩

theorem sa_re1 (v0 : Q) (a b : Nat) :
    Q.Eqv (((v0) + (qn a)) + (qn b)) ((v0) + (qn (a + b))) := by pring

theorem wk_wk_alg (w : C) (a b : Nat) :
    Eqv ((w + ofR (R.ofQ (qn a))) + ofR (R.ofQ (qn b)))
      (w + ofR (R.ofQ (qn (a + b)))) :=
  ⟨RE.eqv [(w).re, (w).im]
      (e1 := (.add (.add (.var 0) (.const (qn a))) (.const (qn b))))
      (e2 := (.add (.var 0) (.const (qn (a + b)))))
      fun v => sa_re1 (v 0) a b,
    RE.eqvQ [(w).re, (w).im]
      (e1 := (.add (.add (.var 1) (.const 0)) (.const 0)))
      (e2 := (.add (.var 1) (.const 0)))
      (by decide +kernel)⟩


/-- `r` respects `≈` in `z`. -/
theorem rS_resp {e e' : Nat} {z z' : C} (hz : R.Le (R.ofQ (invSucc e)) z.re) (hz' : R.Le (R.ofQ (invSucc e')) z'.re)
    (h : Eqv z z') : Eqv (rS z hz) (rS z' hz') :=
  add_respects (mul_respects (add_respects h (eqv_refl _)) (add_respects (log_resp _ _ (add_respects h (eqv_refl _)))
    (neg_respects (log_resp _ _ h)))) (eqv_refl _)

theorem wk_wk (w : C) (a b : Nat) : Eqv (wk (wk w a) b) (wk w (a + b)) := wk_wk_alg w a b

/-- `|Im (dLim f)| ≤ G` from `Σ_k |Im f_k| ≤ G` for every partial sum. -/
theorem dLim_im_le_part {f : Nat → C} {K j : Nat} (hf : DBound f K j) {G : R}
    (h : ∀ M, R.Le (R.sumR (fun k => R.abs (f k).im) M) G) : R.Le (R.abs (dLim f hf).im) G := by
  refine R.le_of_le_add_small (c := 2) fun k => ?_
  have e := dLim_spec hf k (dμ K j k) (Nat.le_refl _)
  have e1 : R.Eqv (dLim f hf).im ((dsum f (dμ K j k)).im + -(dsum f (dμ K j k) + -dLim f hf).im) :=
    RE.eqvQ [(dsum f (dμ K j k)).im, (dLim f hf).im] (e1 := .var 1) (e2 := .add (.var 0) (.neg (.add (.var 0) (.neg (.var 1)))))
      (by decide +kernel)
  refine R.le_of_eqv_of_le (R.abs_respects e1) (R.le_trans (R.abs_add_le _ _) (R.add_le_add ?_ ?_))
  · exact R.le_of_eqv_of_le (R.abs_respects (dsum_imS f _)) (R.le_trans (R.abs_sumR_le _ _) (h _))
  · exact R.le_of_eqv_of_le (R.abs_neg_eqv _) (R.le_trans (abs_im_le _) (R.le_of_le_of_eqv e (two_k_eqv k)))

section All

variable {j : Nat} {w : C}

/-- `Re(w + k) ≥ (k+1)/(2j+2)`. -/
theorem sa_re2  (k : Nat) :
    Q.Eqv ((qn k) * (1)) (qn k) := by pring

theorem wk_re_ge (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re) (k : Nat) :
    R.Le (R.ofQ (qn (k + 1) * invSucc (2 * j + 1))) (wk w k).re := by
  show R.Le _ (w.re + R.ofQ (qn k))
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (qn (k + 1) * invSucc (2 * j + 1)))
    (e2 := .add (.const (invSucc (2 * j + 1))) (.mul (.const (qn k)) (.const (invSucc (2 * j + 1))))) fun v => by show Q.Eqv (qn (k + 1) * invSucc (2 * j + 1)) ((invSucc (2 * j + 1)) + ((qn k) * (invSucc (2 * j + 1)))); pring)) ?_
  refine R.add_le_add hd ?_
  exact R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg k)) (R.ofQ_le (Q.invSucc_le_one _)))
    (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (qn k)) (.const 1)) (e2 := .const (qn k)) fun v => sa_re2 k))

/-- `|w + k|² ≥ ((k+1)/(2j+2))²`. -/
theorem wk_normSq_ge (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re) (k : Nat) :
    R.Le (R.ofQ ((qn (k + 1) * invSucc (2 * j + 1)) * (qn (k + 1) * invSucc (2 * j + 1)))) (normSq (wk w k)) := by
  have h := wk_re_ge hd k
  have h0 : R.Le (R.ofQ 0) (R.ofQ (qn (k + 1) * invSucc (2 * j + 1))) :=
    R.ofQ_le (Q.mul_nonneg (Q.ofNat_nonneg _) (Q.invSucc_nonneg _))
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const ((qn (k + 1) * invSucc (2 * j + 1)) * (qn (k + 1) * invSucc (2 * j + 1))))
    (e2 := .mul (.const (qn (k + 1) * invSucc (2 * j + 1))) (.const (qn (k + 1) * invSucc (2 * j + 1)))) fun _ => Q.eqv_refl' _)) ?_
  exact R.le_trans (rmul_le2 h h (R.le_trans h0 h) h0) (re_sq_le _)

/-- **The sharp `DBound` of the Stirling series**: `‖r(w+k)‖ ≤ (2j+2)²/(k+1)²`. -/
theorem rkS_dbound (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re) : DBound (rk w hd) ((2 * j + 2) * (2 * j + 2)) 0 := fun k => by
  have hr := rS_norm_sharp (re_shift hd k) (n1_le_cxM (wk w k))
  have hN := wk_normSq_ge hd k
  have h1k : Q.Le 1 (qn (k + 1)) := one_le_qnS k
  have hδ : R.Le (R.ofQ (invSucc (2 * j + 1))) (R.ofQ (qn (k + 1) * invSucc (2 * j + 1))) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc (2 * j + 1))) (e2 := .const (1 * invSucc (2 * j + 1)))
      fun v => by show Q.Eqv (invSucc (2 * j + 1)) (1 * invSucc (2 * j + 1)); pring)) (R.ofQ_le (Q.mul_le_mul (show Q.Le 0 1 by decide) h1k (Q.invSucc_nonneg _) (Q.le_refl _)))
  have hc : R.Le (R.ofQ (invSucc (4 * j * j + 8 * j + 3)))
      (R.ofQ ((qn (k + 1) * invSucc (2 * j + 1)) * (qn (k + 1) * invSucc (2 * j + 1)))) := by
    refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc (4 * j * j + 8 * j + 3)))
      (e2 := .mul (.const (invSucc (2 * j + 1))) (.const (invSucc (2 * j + 1)))) fun v => by show Q.Eqv (invSucc (4 * j * j + 8 * j + 3)) ((invSucc (2 * j + 1)) * (invSucc (2 * j + 1))); pring)) ?_
    refine R.le_trans (rmul_le2 hδ hδ (R.le_trans (R.ofQ_le (Q.invSucc_nonneg _)) hδ) (R.ofQ_le (Q.invSucc_nonneg _))) (R.le_of_eqv ?_)
    exact RE.eqv [] (e1 := .mul (.const (qn (k + 1) * invSucc (2 * j + 1))) (.const (qn (k + 1) * invSucc (2 * j + 1))))
      (e2 := .const ((qn (k + 1) * invSucc (2 * j + 1)) * (qn (k + 1) * invSucc (2 * j + 1)))) fun _ => Q.eqv_refl' _
  have h1 : R.Le (R.ofQ ((qn (k + 1) * invSucc (2 * j + 1)) * (qn (k + 1) * invSucc (2 * j + 1))) * n1 (rk w hd k))
      (R.ofQ ((qn (k + 1) * invSucc (2 * j + 1)) * (qn (k + 1) * invSucc (2 * j + 1))) *
        (R.ofQ (qn ((2 * j + 2) * (2 * j + 2))) * R.ofQ (invSucc k * invSucc k))) := by
    refine R.le_trans (R.mul_le_mul_right_r hN (n1_nonneg _)) (R.le_trans (R.le_of_eqv_of_le
      (R.mul_respects (R.eqv_refl _) (n1_respects (rk_eqv hd k))) hr) ?_)
    refine R.le_trans (R.ofQ_le (by decide : Q.Le (invSucc 5) 1)) (R.le_of_eqv ?_)
    exact RE.eqv [] (e1 := .const 1) (e2 := .mul (.const ((qn (k + 1) * invSucc (2 * j + 1)) * (qn (k + 1) * invSucc (2 * j + 1))))
      (.mul (.const (qn ((2 * j + 2) * (2 * j + 2)))) (.const (invSucc k * invSucc k)))) fun v => by show Q.Eqv (1) (((qn (k + 1) * invSucc (2 * j + 1)) * (qn (k + 1) * invSucc (2 * j + 1))) * ((qn ((2 * j + 2) * (2 * j + 2))) * (invSucc k * invSucc k))); pring
  exact R.le_trans (R.le_cancelS hc h1) (R.le_of_eqv (R.mul_respects (R.eqv_refl _) (inv_sq_rpow k)))

/-- **The Stirling series for every `w`**: `ρ(w) = Σ_{k ≥ 0} r(w + k)` on `Re w ≥ 1/(2j+2)`. -/
def rhoA (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re) : C := dLim (rk w hd) (rkS_dbound hd)

/-- `X²·|Im r(w+k)| ≤ 1/12` whenever `X² ≤ |w+k|²`. -/
theorem rk_im_X (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re) (k : Nat) {X : R}
    (hX : R.Le (X * X) (normSq (wk w k))) : R.Le (X * X * R.abs (rk w hd k).im) (R.ofQ (invSucc 11)) := by
  have h := rS_im_sharp (re_shift hd k) (n1_le_cxM (wk w k))
  have hn0 := normSq_nonneg (wk w k)
  have e : R.Eqv (normSq (wk w k) * R.abs (rk w hd k).im) (R.abs (normSq (wk w k) * (rS (wk w k) (re_shift hd k)).im)) :=
    R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.abs_respects (rk_eqv hd k).2))
      (R.eqv_symm (R.eqv_trans (R.abs_mul_eqv _ _) (R.mul_respects (R.abs_of_nonneg' hn0) (R.eqv_refl _))))
  exact R.le_trans (R.mul_le_mul_right_r hX (R.abs_nonneg _)) (R.le_of_eqv_of_le e h)

/-- `|Im r(w+k)| ≤ (1/12)/Y²` when `Im w ≥ Y ≥ 1`. -/
theorem sa_re3  (Y' : Nat) :
    Q.Eqv (invSucc 11) (((qn (Y' + 1)) * (qn (Y' + 1))) * (invSucc 11 * (invSucc Y' * invSucc Y'))) := by pring

theorem rk_im_Y (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re) {Y' : Nat} (hIm : R.Le (R.ofQ (qn (Y' + 1))) w.im) (k : Nat) :
    R.Le (R.abs (rk w hd k).im) (R.ofQ (invSucc 11 * (invSucc Y' * invSucc Y'))) := by
  have hY0 : R.Le (R.ofQ 0) (R.ofQ (qn (Y' + 1))) := R.ofQ_le (Q.ofNat_nonneg _)
  have hX : R.Le (R.ofQ (qn (Y' + 1)) * R.ofQ (qn (Y' + 1))) (normSq (wk w k)) := by
    have hi : R.Eqv (wk w k).im w.im := RE.eqvQ [w.im] (e1 := .add (.var 0) (.const 0)) (e2 := .var 0) (by decide +kernel)
    refine R.le_trans (rmul_le2 hIm hIm (R.le_trans hY0 hIm) hY0) (R.le_trans (R.le_of_eqv (R.mul_respects (R.eqv_symm hi) (R.eqv_symm hi))) (im_sq_le _))
  have h := rk_im_X hd k hX
  have hc : R.Le (R.ofQ (invSucc 0)) (R.ofQ (qn (Y' + 1)) * R.ofQ (qn (Y' + 1))) :=
    R.le_trans (R.le_of_eqv (RE.eqvQ [] (e1 := .const (invSucc 0)) (e2 := .mul (.const 1) (.const 1)) (by decide +kernel)))
      (rmul_le2 (R.ofQ_le (one_le_qnS Y'))
        (R.ofQ_le (one_le_qnS Y'))
        hY0 (R.ofQ_le (by decide)))
  refine R.le_cancelS hc (R.le_trans h (R.le_of_eqv ?_))
  exact RE.eqv [] (e1 := .const (invSucc 11)) (e2 := .mul (.mul (.const (qn (Y' + 1))) (.const (qn (Y' + 1))))
    (.const (invSucc 11 * (invSucc Y' * invSucc Y')))) fun v => sa_re3 Y'

/-- `|Im r(w + (m+1))| ≤ (1/12)/(m+1)²` (from `|w + k| ≥ k`, `Re w ≥ 0`). -/
theorem sa_re4  (m : Nat) :
    Q.Eqv (qn (m + 1)) ((0) + (qn (m + 1))) := by pring

theorem sa_re5  (m : Nat) :
    Q.Eqv (invSucc 11) (((qn (m + 1)) * (qn (m + 1))) * (invSucc 11 * (invSucc m * invSucc m))) := by pring

theorem rk_im_k (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re) (m : Nat) :
    R.Le (R.abs (rk w hd (m + 1)).im) (R.ofQ (invSucc 11 * (invSucc m * invSucc m))) := by
  have h0 : R.Le (R.ofQ 0) w.re := R.le_trans (R.ofQ_le (Q.invSucc_nonneg _)) hd
  have hm0 : R.Le (R.ofQ 0) (R.ofQ (qn (m + 1))) := R.ofQ_le (Q.ofNat_nonneg _)
  have hre : R.Le (R.ofQ (qn (m + 1))) (wk w (m + 1)).re := by
    show R.Le _ (w.re + R.ofQ (qn (m + 1)))
    exact R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (qn (m + 1))) (e2 := .add (.const 0) (.const (qn (m + 1)))) fun v => sa_re4 m))
      (R.add_le_add h0 (R.le_refl _))
  have hX : R.Le (R.ofQ (qn (m + 1)) * R.ofQ (qn (m + 1))) (normSq (wk w (m + 1))) :=
    R.le_trans (rmul_le2 hre hre (R.le_trans hm0 hre) hm0) (re_sq_le _)
  have h := rk_im_X hd (m + 1) hX
  have hc : R.Le (R.ofQ (invSucc 0)) (R.ofQ (qn (m + 1)) * R.ofQ (qn (m + 1))) :=
    R.le_trans (R.le_of_eqv (RE.eqvQ [] (e1 := .const (invSucc 0)) (e2 := .mul (.const 1) (.const 1)) (by decide +kernel)))
      (rmul_le2 (R.ofQ_le (one_le_qnS m))
        (R.ofQ_le (one_le_qnS m))
        hm0 (R.ofQ_le (by decide)))
  refine R.le_cancelS hc (R.le_trans h (R.le_of_eqv ?_))
  exact RE.eqv [] (e1 := .const (invSucc 11)) (e2 := .mul (.mul (.const (qn (m + 1))) (.const (qn (m + 1))))
    (.const (invSucc 11 * (invSucc m * invSucc m)))) fun v => sa_re5 m

/-- The bound on the imaginary part of the series: `(1/12)((Y'+2)/(Y'+1)² + 1/(Y'+1))`. -/
abbrev rhoBd (Y' : Nat) : Q := invSucc 11 * (qn (Y' + 2) * (invSucc Y' * invSucc Y') + invSucc Y')

/-- **`|Im ρ(w)| ≤ (1/12)((Y+2)/Y² + 1/Y)`** for `Im w ≥ Y + 1` (`Y = Y' + 1`). -/
theorem sa_re6  (Y' : Nat) :
    Q.Eqv (rhoBd Y') (((qn (Y' + 2)) * (invSucc 11 * (invSucc Y' * invSucc Y'))) + (invSucc 11 * invSucc Y')) := by pring

theorem rhoA_im_bd (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re) {Y' : Nat} (hIm : R.Le (R.ofQ (qn (Y' + 1))) w.im) :
    R.Le (R.abs (rhoA hd).im) (R.ofQ (rhoBd Y')) := by
  have hA : R.Le (R.ofQ 0) (R.ofQ (invSucc 11 * (invSucc Y' * invSucc Y'))) :=
    R.ofQ_le (Q.mul_nonneg (Q.invSucc_nonneg _) (Q.mul_nonneg (Q.invSucc_nonneg _) (Q.invSucc_nonneg _)))
  have hB : R.Le (R.ofQ 0) (R.ofQ (invSucc 11 * invSucc Y')) := R.ofQ_le (Q.mul_nonneg (Q.invSucc_nonneg _) (Q.invSucc_nonneg _))
  -- the head `k ≤ Y'+1` costs at most `(Y'+2)·A`
  have hhead : ∀ M, M ≤ Y' + 1 → R.Le (R.sumR (fun k => R.abs (rk w hd k).im) M)
      (R.ofQ (qn (Y' + 2)) * R.ofQ (invSucc 11 * (invSucc Y' * invSucc Y'))) := fun M hM => by
    refine R.le_trans (R.sumR_le fun i _ => rk_im_Y hd hIm i) (R.le_trans (R.le_of_eqv (R.sumR_constRK _ M)) ?_)
    exact R.mul_le_mul_right_r (mq_cast_le (Nat.succ_le_succ hM)) hA
  show R.Le (R.abs (dLim (rk w hd) (rkS_dbound hd)).im) _
  refine dLim_im_le_part (rkS_dbound hd) fun M => ?_
  have eG : R.Eqv (R.ofQ (rhoBd Y')) (R.ofQ (qn (Y' + 2)) * R.ofQ (invSucc 11 * (invSucc Y' * invSucc Y')) + R.ofQ (invSucc 11 * invSucc Y')) :=
    RE.eqv [] (e1 := .const (rhoBd Y')) (e2 := .add (.mul (.const (qn (Y' + 2))) (.const (invSucc 11 * (invSucc Y' * invSucc Y'))))
      (.const (invSucc 11 * invSucc Y'))) fun v => sa_re6 Y'
  refine R.le_of_le_of_eqv ?_ (R.eqv_symm eG)
  rcases Nat.lt_or_ge M (Y' + 2) with hM | hM
  · exact R.le_trans (hhead M (Nat.le_of_lt_succ hM)) (ss_le_add_nn hB)
  · obtain ⟨q, hq⟩ : ∃ q, M = (Y' + 1) + (q + 1) := by
      obtain ⟨k, hk⟩ := nat_ex_add hM
      exact ⟨k, hk.trans (Nat.succ_add (Y' + 1) k)⟩
    subst hq
    refine R.le_of_eqv_of_le (R.sumR_split _ (Y' + 1) q) (R.add_le_add (hhead _ (Nat.le_refl _)) ?_)
    -- the tail `k = Y' + 1 + 1 + i`: `|Im r_k| ≤ (1/12)/(Y'+1+i+1)²`, summing to `≤ (1/12)/(Y'+1)`
    refine R.le_trans (R.sumR_le (c := fun i => R.ofQ (invSucc 11) * R.ofQ (invSucc (Y' + 1 + i) * invSucc (Y' + 1 + i))) fun i _ => ?_)
      (R.le_trans (R.le_of_eqv (R.sumR_smul (R.ofQ (invSucc 11)) (fun i => R.ofQ (invSucc (Y' + 1 + i) * invSucc (Y' + 1 + i))) q)) ?_)
    · rw [show Y' + 1 + 1 + i = Y' + 1 + i + 1 from Nat.succ_add (Y' + 1) i]
      exact R.le_trans (rk_im_k hd (Y' + 1 + i)) (R.le_of_eqv (RE.eqv []
        (e1 := .const (invSucc 11 * (invSucc (Y' + 1 + i) * invSucc (Y' + 1 + i))))
        (e2 := .mul (.const (invSucc 11)) (.const (invSucc (Y' + 1 + i) * invSucc (Y' + 1 + i)))) fun _ => Q.eqv_refl' _))
    · refine R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.invSucc_nonneg 11)) (R.le_trans (ss_le_add_nn (R.ofQ_le (Q.invSucc_nonneg _))) (qsq_tailS Y' q))) ?_
      exact R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (invSucc 11)) (.const (invSucc Y'))) (e2 := .const (invSucc 11 * invSucc Y')) fun _ => Q.eqv_refl' _)

/-! ## Stirling's formula for every `w` -/

/-- `Π_{k ≤ M}(w + k) = exp(Σ_{k ≤ M} log(w + k))`. -/
theorem Pp_exp (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re) : ∀ M, Eqv (Pp (M + 1) w) (cexp (dsum (lzk w hd) M))
  | 0 => eqv_trans (one_mul_eqv' _) (eqv_symm (C.exp_log _ _))
  | M + 1 => eqv_trans (mul_respects (Pp_exp hd M) (eqv_symm (C.exp_log _ _))) (eqv_symm (cexp_add _ _))

theorem phk_shift (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re) (M : Nat) :
    Eqv (phk (wk w (M + 1)) (re_shift hd (M + 1)) 0) (phk w hd (M + 1)) :=
  add_respects (mul_respects (add_respects (wk_zero _) (eqv_refl _)) (log_resp _ _ (wk_zero _))) (neg_respects (wk_zero _))

theorem rk_shift (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re) (M i : Nat) :
    Eqv (rk (wk w (M + 1)) (re_shift hd (M + 1)) i) (rk w hd (M + 1 + i)) :=
  eqv_trans (rk_eqv _ i) (eqv_trans (rS_resp _ _ (wk_wk w (M + 1) i)) (eqv_symm (rk_eqv hd _)))

/-- `ρ(w) = Σ_{k ≤ M} r(w+k) + ρ_old(w + M + 1)` once `‖w + M + 1‖ ≥ Z₀`. -/
theorem rhoA_split (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re) (M : Nat) (hZ : R.Le (R.ofQ (qn Z0)) (n1 (wk w (M + 1)))) :
    Eqv (rhoA hd) (dsum (rk w hd) M + rhoS (wk w (M + 1)) (re_shift hd (M + 1)) hZ) := by
  show Eqv (dLim (rk w hd) (rkS_dbound hd)) _
  refine eqv_trans (dLim_shiftM (rkS_dbound hd) (M + 1)) (add_respects (eqv_symm (dsum_esum _ M)) ?_)
  exact dLim_congr _ _ fun i => eqv_symm (rk_shift hd M i)


theorem stir_e1 (G D : C) : Eqv G (cexp (-D) * (cexp D * G)) :=
  eqv_symm (eqv_trans (eqv_symm (mul_assoc _ _ _)) (eqv_trans (mul_respects (eqv_trans (mul_comm' (cexp (-D)) (cexp D))
    (exp_mul_exp_neg' D)) (eqv_refl G)) (one_mul_eqv' G)))

theorem stir_e3 (G Cc X : C) (h : Eqv (G * cexp (-X)) Cc) : Eqv G (Cc * cexp X) :=
  eqv_trans (eqv_symm (mul_one_eqv G)) (eqv_trans (mul_respects (eqv_refl G) (eqv_symm (eqv_trans (mul_comm' (cexp (-X)) (cexp X))
    (exp_mul_exp_neg' X)))) (eqv_trans (eqv_symm (mul_assoc G (cexp (-X)) (cexp X))) (mul_respects h (eqv_refl (cexp X)))))

theorem stir_e4 (Cc X D : C) : Eqv (cexp (-D) * (Cc * cexp X)) (Cc * cexp (X + -D)) :=
  eqv_trans (stir_lcomm_alg _ _ _) (mul_respects (eqv_refl Cc) (eqv_symm (cexp_add X (-D))))

/-- The Stirling constant `C = Γ(Z₀+1) e^{−Sx(Z₀+1)}` (the reference point of `C.gam_low`). -/
abbrev stirC : C :=
  Gam (2 * 1 + 1) (Z0 + 1) (gpt Z0) (gpt_re_ge (2 * 1 + 1) Z0) (gpt_norm_le Z0) *
    cexp (-Sx (gpt Z0) (gpt_re_ge (2 * 1 + 1) Z0) (R.le_trans (mq_cast_le (Nat.le_succ _)) (gpt_norm_ge _)))

/-- `M₀ + 1 = Z₀`. -/
abbrev stM0 : Nat := 8 * l1pK + 7

theorem Z0_le_M0 : Z0 ≤ stM0 + 1 := by decide

/-- **Stirling's formula for every `w`**: `Γ(w) = C · exp(φ(w) + ρ(w))` on `Re w ≥ 1/(2j+2)`, `‖w‖ ≤ S`. -/
theorem sa_re7  :
    Q.Eqv (qn (stM0 + 1)) ((0) + (qn (stM0 + 1))) := by pring

theorem stirling_all (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re) {S : Nat} (hS : R.Le (n1 w) (R.ofQ (qn S))) :
    Eqv (Gam (2 * j + 1) S w hd hS) (stirC * cexp (phk w hd 0 + rhoA hd)) := by
  have h0 : R.Le (R.ofQ 0) w.re := R.le_trans (R.ofQ_le (Q.invSucc_nonneg _)) hd
  have hd' : R.Le (R.ofQ (invSucc (2 * j + 1))) (wk w (stM0 + 1)).re := re_shift hd (stM0 + 1)
  have hS' : R.Le (n1 (wk w (stM0 + 1))) (R.ofQ (qn (S + (stM0 + 1)))) := norm_shN_le hS (stM0 + 1)
  have hZ' : R.Le (R.ofQ (qn Z0)) (n1 (wk w (stM0 + 1))) :=
    R.le_trans (mq_cast_le Z0_le_M0) (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (qn (stM0 + 1)))
      (e2 := .add (.const 0) (.const (qn (stM0 + 1)))) fun v => sa_re7 ))
      (R.le_trans (R.add_le_add h0 (R.le_refl _)) (norm_wk_re w (stM0 + 1))))
  have h1 := gam_pp hd hS (stM0 + 1) (shN_re_ge hd (stM0 + 1)) (norm_shN_le hS (stM0 + 1))
  have hPp := Pp_exp hd stM0
  have hst := stirling hd' (gpt_re_ge (2 * 1 + 1) Z0) hS' (gpt_norm_le Z0) hZ' (R.le_trans (mq_cast_le (Nat.le_succ _)) (gpt_norm_ge _))
  -- `Γ(w') = exp(D)·Γ(w)` and `Γ(w') = C·exp(Sx w')`
  have e2 : Eqv (cexp (dsum (lzk w hd) stM0) * Gam (2 * j + 1) S w hd hS)
      (Gam (2 * j + 1) (S + (stM0 + 1)) (wk w (stM0 + 1)) hd' hS') :=
    eqv_symm (eqv_trans h1 (mul_respects hPp (eqv_refl _)))
  have e3 : Eqv (Gam (2 * j + 1) (S + (stM0 + 1)) (wk w (stM0 + 1)) hd' hS') (stirC * cexp (Sx (wk w (stM0 + 1)) hd' hZ')) :=
    stir_e3 _ _ _ hst
  have e1 : Eqv (Gam (2 * j + 1) S w hd hS) (cexp (-dsum (lzk w hd) stM0) * (cexp (dsum (lzk w hd) stM0) * Gam (2 * j + 1) S w hd hS)) :=
    stir_e1 _ _
  have e4 : Eqv (cexp (-dsum (lzk w hd) stM0) * (stirC * cexp (Sx (wk w (stM0 + 1)) hd' hZ')))
      (stirC * cexp (Sx (wk w (stM0 + 1)) hd' hZ' + -dsum (lzk w hd) stM0)) :=
    stir_e4 _ _ _
  have e5 : Eqv (Sx (wk w (stM0 + 1)) hd' hZ' + -dsum (lzk w hd) stM0) (phk w hd 0 + rhoA hd) :=
    eqv_trans (add_respects (add_respects (phk_shift hd stM0) (eqv_refl _)) (neg_respects (tel_sum hd stM0)))
      (eqv_trans (stir_exp_alg _ _ _ _) (add_respects (eqv_refl _) (eqv_symm (rhoA_split hd stM0 hZ'))))
  exact eqv_trans e1 (eqv_trans (mul_respects (eqv_refl _) (eqv_trans e2 e3)) (eqv_trans e4 (mul_respects (eqv_refl _) (cexp_respects e5))))


end All

end C

end TDLean.PureReal
