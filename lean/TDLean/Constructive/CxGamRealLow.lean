/-
  TDLean.Constructive.CxGamRealLow -- **`Γ(b) ≥ e^{−e_B(1)}` for real `b > 0`** (practical Turing constants, part 26:
  the functional-equation route for `K₁`, step 5a).

  `Γ(b) = Σₙ ∫ e^{bu − e^u} du` over unit intervals (`Cx.Gam`); for real `b ≥ 0` every piece has a nonnegative real part
  (`Cx.gR_re_nonneg`, `Cx.gL_re_nonneg`) and the piece over `[0, 1]` is at least `e^{−e}` (`Cx.gR0_re_ge`), so
  **`Re Γ(b) ≥ 1/(2e_B(e_B 1) + 1)`** (`Cx.gam_real_low`), a constant of a few bits where `Cx.gam_low_all` has about
  `2^{550}` (it works at every height through a shift of `Z₀ = 48`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxTheta1
import TDLean.Constructive.CxHardyPos
import TDLean.Constructive.CxDigammaBd
import TDLean.Constructive.CxGamma
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem gu_in (b u : R) : Eqv (ofR b * ofR u + -ofR (R.exp u)) (ofR (b * u + -R.exp u)) :=
  ⟨RE.eqv [b, u, R.exp u]
      (e1 := .add (.add (.mul (.var 0) (.var 1)) (.neg (.mul (.const 0) (.const 0)))) (.neg (.var 2)))
      (e2 := .add (.mul (.var 0) (.var 1)) (.neg (.var 2))) fun v => by qringc,
    RE.eqv [b, u] (e1 := .add (.add (.mul (.var 0) (.const 0)) (.mul (.const 0) (.var 1))) (.neg (.const 0)))
      (e2 := .const 0) fun v => by qringc⟩

/-- `e^{bu − e^u}` is real for real `b`. -/
theorem gu_ofR (b u : R) : Eqv (gu (ofR b) u) (ofR (R.exp (b * u + -R.exp u))) := by
  show Eqv (exp (ofR b * ofR u + -ofR (R.exp u))) _
  exact eqv_trans (exp_respects (gu_in b u)) (exp_ofR _)

theorem gu_re (b u : R) : R.Eqv (gu (ofR b) u).re (R.exp (b * u + -R.exp u)) := (gu_ofR b u).1



/-- The pieces of `Γ(b)` on `u ≥ 0` have nonnegative real parts. -/
theorem gR_re_nonneg {b : R} (hb0 : R.Le (R.ofQ 0) b) (n : Nat) : R.Le (R.ofQ 0) (gR (ofR b) n).re := by
  have h := intI_re_ge (phi_uc (ofR b) _ (argR_abs n)) (Nat.le_refl 1) q_abs0 q_abs1 (by unfold Q.Le; decide)
    (c := R.ofQ 0) (C := R.exp (b * R.ofQ (mq (n + 1))))
    (fun y _ _ => R.le_of_le_of_eqv (R.exp_nonneg _) (R.eqv_symm (gu_re b _)))
    (fun y _ _ => by
      refine R.le_of_eqv_of_le (gu_re b _) (R.exp_mono ?_)
      have hu : R.Le (R.ofQ (mq n) + R.clampQ 0 1 y) (R.ofQ (mq (n + 1))) :=
        R.le_trans (R.add_le_add (R.le_refl _) (clamp01_hi y)) (R.le_of_eqv (RE.eqv []
          (e1 := .add (.const (mq n)) (.const 1)) (e2 := .const (mq (n + 1))) fun v => by
            simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [add_num, add_den,
              show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring))
      refine R.le_trans (R.add_le_add (R.mul_le_mul_left' hb0 hu) (R.neg_le_neg (R.exp_nonneg _)))
        (R.le_of_eqv (RE.eqv [b * R.ofQ (mq (n + 1))] (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0)
          fun v => by qringc)))
  exact R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .mul (.const 0) (.const (Q.abs (1 - 0))))
    fun v => by simp only [RE.ev]; unfold Q.Eqv Q.abs; decide)) h

/-- The pieces of `Γ(b)` on `u ≤ 0` have nonnegative real parts. -/
theorem gL_re_nonneg {b : R} (hb0 : R.Le (R.ofQ 0) b) (n : Nat) : R.Le (R.ofQ 0) (gL (ofR b) n).re := by
  have h := intI_re_ge (phi_uc (ofR b) _ (argL_abs n)) (Nat.le_refl 1) q_abs0 q_abs1 (by unfold Q.Le; decide)
    (c := R.ofQ 0) (C := R.exp (R.ofQ 0))
    (fun y _ _ => R.le_of_le_of_eqv (R.exp_nonneg _) (R.eqv_symm (gu_re b _)))
    (fun y _ _ => by
      refine R.le_of_eqv_of_le (gu_re b _) (R.exp_mono ?_)
      have hu : R.Le (-R.ofQ (mq (n + 1)) + R.clampQ 0 1 y) (R.ofQ 0) :=
        R.le_trans (R.add_le_add (R.le_refl _) (clamp01_hi y)) (R.le_of_eqv_of_le (RE.eqv []
          (e1 := .add (.neg (.const (mq (n + 1)))) (.const 1)) (e2 := .neg (.const (mq n))) fun v => by
            simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [add_num, add_den, neg_num, neg_den,
              show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring)
          (R.le_trans (R.neg_le_neg (R.ofQ_le (ofInt_nonneg n))) (R.le_of_eqv (RE.eqv []
            (e1 := .neg (.const 0)) (e2 := .const 0) fun v => by simp only [RE.ev]; decide))))
      have hbu := R.mul_le_mul_left' hb0 hu
      refine R.le_trans (R.add_le_add hbu (R.neg_le_neg (R.exp_nonneg _))) (R.le_of_eqv (RE.eqv [b]
        (e1 := .add (.mul (.var 0) (.const 0)) (.neg (.const 0))) (e2 := .const 0) fun v => by qringc)))
  exact R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .mul (.const 0) (.const (Q.abs (1 - 0))))
    fun v => by simp only [RE.ev]; unfold Q.Eqv Q.abs; decide)) h

/-- **The piece over `[0, 1]`**: `Re ∫₀¹ e^{bu − e^u} du ≥ e^{−e_B(1)}`. -/
theorem gR0_re_ge {b : R} (hb0 : R.Le (R.ofQ 0) b) :
    R.Le (R.exp (-R.ofQ (mq (eB 1)))) (gR (ofR b) 0).re := by
  have h := intI_re_ge (phi_uc (ofR b) _ (argR_abs 0)) (Nat.le_refl 1) q_abs0 q_abs1 (by unfold Q.Le; decide)
    (c := R.exp (-R.ofQ (mq (eB 1)))) (C := R.exp (b * R.ofQ (mq (0 + 1))))
    (fun y _ _ => by
      refine R.le_of_le_of_eqv (R.exp_mono ?_) (R.eqv_symm (gu_re b _))
      have hu0 : R.Le (R.ofQ 0) (R.ofQ (mq 0) + R.clampQ 0 1 y) :=
        R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .add (.const (mq 0)) (.const 0)) fun v => by
          simp only [RE.ev]; unfold Q.Eqv mq ofInt; decide)) (R.add_le_add (R.le_refl _) (clamp01_lo y))
      have hu1 : R.Le (R.ofQ (mq 0) + R.clampQ 0 1 y) (R.ofQ (mq 1)) :=
        R.le_trans (R.add_le_add (R.le_refl _) (clamp01_hi y)) (R.le_of_eqv (RE.eqv []
          (e1 := .add (.const (mq 0)) (.const 1)) (e2 := .const (mq 1)) fun v => by
            simp only [RE.ev]; unfold Q.Eqv mq ofInt; decide))
      have he : R.Le (R.exp (R.ofQ (mq 0) + R.clampQ 0 1 y)) (R.ofQ (mq (eB 1))) :=
        R.le_trans (R.exp_mono hu1) (R.le_trans (R.le_abs_self' _) (R.abs_le_bound _))
      refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const (mq (eB 1))))
        (e2 := .add (.const 0) (.neg (.const (mq (eB 1))))) fun v => by qringc))
        (R.add_le_add (R.le_trans (R.le_of_eqv (RE.eqv [b] (e1 := .const 0) (e2 := .mul (.var 0) (.const 0))
          fun v => by qringc)) (R.mul_le_mul_left' hb0 hu0)) (R.neg_le_neg he)))
    (fun y _ _ => by
      refine R.le_of_eqv_of_le (gu_re b _) (R.exp_mono ?_)
      have hu : R.Le (R.ofQ (mq 0) + R.clampQ 0 1 y) (R.ofQ (mq (0 + 1))) :=
        R.le_trans (R.add_le_add (R.le_refl _) (clamp01_hi y)) (R.le_of_eqv (RE.eqv []
          (e1 := .add (.const (mq 0)) (.const 1)) (e2 := .const (mq (0 + 1))) fun v => by
            simp only [RE.ev]; unfold Q.Eqv mq ofInt; decide))
      refine R.le_trans (R.add_le_add (R.mul_le_mul_left' hb0 hu) (R.neg_le_neg (R.exp_nonneg _)))
        (R.le_of_eqv (RE.eqv [b * R.ofQ (mq (0 + 1))] (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0)
          fun v => by qringc)))
  have hq : Q.Eqv (Q.abs (1 - 0)) 1 := by unfold Q.Eqv Q.abs; decide
  exact R.le_trans (R.le_of_eqv (R.eqv_symm (R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.ofQ_eqv hq))
    (RE.eqv [R.exp (-R.ofQ (mq (eB 1)))] (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0) fun v => by qringc)))) h

theorem dsum_re_ge0 {f : Nat → Cx} (h0 : ∀ n, R.Le (R.ofQ 0) (f n).re) : ∀ N, R.Le (f 0).re (dsum f N).re
  | 0 => R.le_refl _
  | N + 1 => R.le_trans (R.le_of_eqv (RE.eqv [(f 0).re] (e1 := .var 0) (e2 := .add (.var 0) (.const 0))
      fun v => by qringc)) (R.add_le_add (dsum_re_ge0 h0 N) (h0 (N + 1)))

/-- `e^{−x} ≥ 1/(2e_B(B) + 1)` for `0 ≤ x ≤ B`, rational. -/
theorem exp_negq_low (B : Nat) : R.Le (R.ofQ (invSucc (2 * eB B))) (R.exp (-R.ofQ (mq B))) := by
  have h := exp_neg_low (B := B) (z := ofR (R.ofQ (mq B))) (R.le_of_eqv_of_le (R.eqv_trans (norm_ofR _)
    (R.abs_of_nonneg (R.ofQ_le (ofInt_nonneg _)))) (R.le_refl _))
  refine R.le_trans h (R.le_of_eqv ?_)
  have e : Eqv (exp (-ofR (R.ofQ (mq B)))) (ofR (R.exp (-R.ofQ (mq B)))) :=
    eqv_trans (exp_respects ⟨R.eqv_refl _, RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0)
      fun v => by simp only [RE.ev]; decide⟩) (exp_ofR _)
  exact R.eqv_trans (norm_respects e) (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (R.exp_nonneg _)))

/-- **`Re Γ(b) ≥ 1/(2e_B(e_B 1) + 1)` for real `b > 0`.** -/
theorem gam_real_low {j S : Nat} {b : R} (hb0 : R.Le (R.ofQ 0) b) (hs : ZStrip j (ofR b))
    (hS : R.Le (norm (ofR b)) (R.ofQ (mq S))) :
    R.Le (R.ofQ (invSucc (2 * eB (eB 1)))) (Gam j S (ofR b) hs hS).re := by
  have h1 := dLim_re_ge (gR_bound hS) (c := (gR (ofR b) 0).re) 0 (fun N _ => dsum_re_ge0 (gR_re_nonneg hb0) N)
  have h2 := dLim_re_ge (gL_bound hs) (c := R.ofQ 0) 0 (fun N _ => R.le_trans (gL_re_nonneg hb0 0)
    (dsum_re_ge0 (gL_re_nonneg hb0) N))
  have h3 := R.le_trans (exp_negq_low (eB 1)) (R.le_trans (gR0_re_ge hb0) h1)
  exact R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc (2 * eB (eB 1))))
    (e2 := .add (.const (invSucc (2 * eB (eB 1)))) (.const 0)) fun v => by qringc)) (R.add_le_add h3 h2)

end Cx

end TDLean.Constructive
