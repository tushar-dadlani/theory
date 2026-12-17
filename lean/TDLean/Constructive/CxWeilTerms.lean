/-
  TDLean.Constructive.CxWeilTerms -- **W866: the `log π` term and the pole term of the Weil explicit formula**
  (move 7, stage 3, items 3–4).

  On the right edge `w = rE t = 3/4 + it`:

  * **`Cx.wInt0`** `= ∫_ℝ tfW(3/4 + it) dt`, and **`Cx.wInt0_val`**: `wInt0 = π·g(0) = 2π/3` (from `Cx.prime_line` at
    `n = 1`, i.e. `Cx.spline_ft` at `u = 0`; `g(0) = 2/3` for the cubic B-spline `g = f ∗ f̃`, `Cx.gSpl_zero`);
  * **`Cx.wLogPi`** `= −log π · wInt0`, and **`Cx.wLogPi_val`**: `wLogPi = −(2π/3)·log π`;
  * **`Cx.wPole`** `= ∫_ℝ tfW(3/4 + it)·(1/w + 1/(w − 1/2)) dt` (`w = 3/4 + it`), a named line integral with its
    continuity and decay data (`Cx.pol_loc`, `Cx.pol_dec`). Its evaluation by residues (`π·(h(i/2) + h(−i/2))`) is not
    done here.

  Nothing here is progress on RH.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxWeilPsi
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## The spline at `0` -/

theorem mneg_resp {a b : R} (h : R.Eqv a b) : R.Eqv (mneg a) (mneg b) :=
  R.mul_respects (R.add_respects h (R.neg_respects (R.abs_respects h))) (R.eqv_refl _)

theorem spCub_resp {a b : R} (h : R.Eqv a b) : R.Eqv (spCub a) (spCub b) :=
  R.mul_respects (R.neg_respects (R.mul_respects (R.mul_respects h h) h)) (R.eqv_refl _)

theorem gSpl_resp {u v : R} (h : R.Eqv u v) : R.Eqv (gSpl u) (gSpl v) := by
  have s : ∀ c : Q, R.Eqv (spCub (mneg (u + R.ofQ c))) (spCub (mneg (v + R.ofQ c))) := fun c =>
    spCub_resp (mneg_resp (R.add_respects h (R.eqv_refl _)))
  exact R.add_respects (R.add_respects (R.add_respects (R.add_respects
    (R.mul_respects (R.eqv_refl _) (spCub_resp (mneg_resp h))) (R.mul_respects (R.eqv_refl _) (s 1)))
    (R.mul_respects (R.eqv_refl _) (s (-1)))) (s (mq 2))) (s (-mq 2))

/-- **`g(0) = 2/3`.** -/
theorem gSpl_zero : R.Eqv (gSpl (R.ofQ 0)) (R.ofQ (mq 2 * invSucc 2)) :=
  RE.eqv []
    (e1 := .add (.add (.add (.add
      (.mul (.const (mq 6)) (.mul (.neg (.mul (.mul
        (.mul (.add (.const 0) (.neg (.abs (.const 0)))) (.const (invSucc 1)))
        (.mul (.add (.const 0) (.neg (.abs (.const 0)))) (.const (invSucc 1))))
        (.mul (.add (.const 0) (.neg (.abs (.const 0)))) (.const (invSucc 1))))) (.const (invSucc 5))))
      (.mul (.const (-mq 4)) (.mul (.neg (.mul (.mul
        (.mul (.add (.add (.const 0) (.const 1)) (.neg (.abs (.add (.const 0) (.const 1))))) (.const (invSucc 1)))
        (.mul (.add (.add (.const 0) (.const 1)) (.neg (.abs (.add (.const 0) (.const 1))))) (.const (invSucc 1))))
        (.mul (.add (.add (.const 0) (.const 1)) (.neg (.abs (.add (.const 0) (.const 1))))) (.const (invSucc 1)))))
        (.const (invSucc 5)))))
      (.mul (.const (-mq 4)) (.mul (.neg (.mul (.mul
        (.mul (.add (.add (.const 0) (.const (-1))) (.neg (.abs (.add (.const 0) (.const (-1)))))) (.const (invSucc 1)))
        (.mul (.add (.add (.const 0) (.const (-1))) (.neg (.abs (.add (.const 0) (.const (-1)))))) (.const (invSucc 1))))
        (.mul (.add (.add (.const 0) (.const (-1))) (.neg (.abs (.add (.const 0) (.const (-1)))))) (.const (invSucc 1)))))
        (.const (invSucc 5)))))
      (.mul (.neg (.mul (.mul
        (.mul (.add (.add (.const 0) (.const (mq 2))) (.neg (.abs (.add (.const 0) (.const (mq 2)))))) (.const (invSucc 1)))
        (.mul (.add (.add (.const 0) (.const (mq 2))) (.neg (.abs (.add (.const 0) (.const (mq 2)))))) (.const (invSucc 1))))
        (.mul (.add (.add (.const 0) (.const (mq 2))) (.neg (.abs (.add (.const 0) (.const (mq 2)))))) (.const (invSucc 1)))))
        (.const (invSucc 5))))
      (.mul (.neg (.mul (.mul
        (.mul (.add (.add (.const 0) (.const (-mq 2))) (.neg (.abs (.add (.const 0) (.const (-mq 2)))))) (.const (invSucc 1)))
        (.mul (.add (.add (.const 0) (.const (-mq 2))) (.neg (.abs (.add (.const 0) (.const (-mq 2)))))) (.const (invSucc 1))))
        (.mul (.add (.add (.const 0) (.const (-mq 2))) (.neg (.abs (.add (.const 0) (.const (-mq 2)))))) (.const (invSucc 1)))))
        (.const (invSucc 5))))
    (e2 := .const (mq 2 * invSucc 2)) fun v => by simp only [RE.ev]; decide

/-! ## `∫ tfW` on the right edge -/

theorem npow_zeroW (s : Cx) : Eqv (npow s 0) (ofR (R.ofQ 1)) :=
  eqv_trans (exp_respects (eqv_trans (neg_respects (mul_respects (eqv_refl s) (ofR_respects R.lnat_zero)))
    (CE.eqv [s] (e1 := .neg (.mul (.var 0) (.const 0))) (e2 := .const 0) (fun v => by cering) (fun v => by cering))))
    exp_zero

def w0_loc : (ω : Nat → Nat → Nat) ×' LocUC (fun t => tfW (rE t)) ω := ⟨_, locuc_rE_ent tfWEnt⟩

theorem w0_dec : TDecay (fun t => tfW (rE t)) CW := fun n u hu =>
  R.le_trans (tfW_rE_bd hu) (R.le_of_eqv (R.eqv_trans
    (RE.eqv [] (e1 := .const (mq CW * (invSucc n * invSucc n))) (e2 := .mul (.const (mq CW)) (.const (invSucc n * invSucc n)))
      fun v => by simp only [RE.ev]; exact Q.eqv_refl _)
    (R.mul_respects (R.eqv_refl _) (R.eqv_symm (r2_eqv n)))))

/-- **`∫_ℝ tfW(3/4 + it) dt`.** -/
def wInt0 : Cx := LInt (fun t => tfW (rE t)) w0_loc.2 w0_dec

theorem w1_pt (t : R) : Eqv (tfW (rE t)) (tfW (rE t) * npow (rE t + rE t) 0) :=
  eqv_symm (eqv_trans (mul_respects (eqv_refl _) (npow_zeroW _)) (mul_one_eqv _))

theorem w0_alg (E h X : R) (hE : R.Eqv E (R.ofQ 1)) (hX : R.Eqv X (R.ofQ (mq 2) * R.pi * R.ofQ (mq 2 * invSucc 2))) :
    R.Eqv (E * (h * X)) (h * (R.ofQ (mq 2) * R.pi * R.ofQ (mq 2 * invSucc 2))) :=
  R.eqv_trans (R.mul_respects hE (R.mul_respects (R.eqv_refl h) hX))
    (RE.eqv [h, R.ofQ (mq 2) * R.pi * R.ofQ (mq 2 * invSucc 2)] (e1 := .mul (.const 1) (.mul (.var 0) (.var 1)))
      (e2 := .mul (.var 0) (.var 1)) fun v => by qrc)

/-- **`∫_ℝ tfW(3/4 + it) dt = ½·2π·g(0) = 2π/3`.** -/
theorem wInt0_val : Eqv wInt0 (ofR (R.ofQ (invSucc 1) * (R.ofQ (mq 2) * R.pi * R.ofQ (mq 2 * invSucc 2)))) := by
  have hU := locuc_congr w1_pt w0_loc.2
  have hD := decay_congr w1_pt w0_dec
  have c1 := LInt_congr w0_loc.2 w0_dec hU hD w1_pt
  refine eqv_trans c1 (eqv_trans (prime_line 0 hU hD) ?_)
  refine eqv_trans (mul_respects (eqv_refl _) (ofR_mulc _ _)) (eqv_trans (ofR_mulc _ _) (ofR_respects ?_))
  refine w0_alg _ _ _ ?_ (R.mul_respects (R.eqv_refl _) (R.eqv_trans (gSpl_resp R.lnat_zero) gSpl_zero))
  refine R.eqv_trans (R.exp_respects ?_) R.exp_zero
  exact R.eqv_trans (R.neg_respects (R.mul_respects R.lnat_zero (R.eqv_refl _)))
    (RE.eqv [] (e1 := .neg (.mul (.const 0) (.const (invSucc 1)))) (e2 := .const 0) fun v => by
      simp only [RE.ev]; decide)

/-- **The `log π` term**: `wLogPi = −log π·∫_ℝ tfW(3/4 + it) dt`. -/
def wLogPi : Cx := -(ofR R.lpi * wInt0)

/-- **`wLogPi = −(2π/3)·log π`.** -/
theorem wLogPi_val :
    Eqv wLogPi (-(ofR R.lpi * ofR (R.ofQ (invSucc 1) * (R.ofQ (mq 2) * R.pi * R.ofQ (mq 2 * invSucc 2))))) :=
  neg_respects (mul_respects (eqv_refl _) wInt0_val)

/-! ## The pole term -/

def pol_loc : (ω : Nat → Nat → Nat) ×' LocUC (fun t => tfW (rE t) * polE t) ω :=
  ⟨_, locuc_mul (locuc_rE_ent tfWEnt) polE_loc tfW_rE_bd0 polE_bd⟩

theorem pol_dec : TDecay (fun t => tfW (rE t) * polE t) (CW * 16) := fun n u hu =>
  R.le_trans (R.le_trans (norm_mul_le _ _) (rmul_le2 (tfW_rE_bd hu) (polE_bd u)
    (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _) (Q.mul_nonneg (invSucc_nonneg _) (invSucc_nonneg _)))) (norm_nonneg _)))
    (R.le_of_eqv (R.eqv_trans
      (RE.eqv [] (e1 := .mul (.const (mq CW * (invSucc n * invSucc n))) (.const (mq 16)))
        (e2 := .mul (.const (mq (CW * 16))) (.const (invSucc n * invSucc n))) fun v => by
          simp only [RE.ev]; generalize CW = c; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]; push_cast; iring)
      (R.mul_respects (R.eqv_refl _) (R.eqv_symm (r2_eqv n)))))

/-- **The pole term**: `wPole = ∫_ℝ tfW(3/4 + it)·(1/w + 1/(w − 1/2)) dt`, `w = 3/4 + it`. -/
def wPole : Cx := LInt (fun t => tfW (rE t) * polE t) pol_loc.2 pol_dec

end Cx

end TDLean.Constructive
