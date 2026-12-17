/-
  TDLean.Constructive.CxLiGauss -- **W1056: a Gaussian damping factor for the Li contour**
  (move 14, L4, towards RH ⇒ λ_n ≥ 0).

  In `w = s/2` the factor is `φ_C(w) = exp(c·(w − 1/4)²)`, `c = 1/(C+1)`. On the critical line `w = 1/4 + it` it is
  the positive real number `e^{−ct²} ≤ 1`; on a horizontal line `Im w = y` it decays like `e^{−cy²}`; near `w = 1/2`
  it is within `3c` of `1`; it is symmetric under `w ↦ 1/2 − w`.

  * `Cx.dpEnt C : Ent (dpPhi C) (dpPhi' C)` (an entire function with explicit data, via the chain rule `Cx.compD`);
  * `Cx.dpK_re`: `Re (c(w − 1/4)²) = c((x − 1/4)² − y²)`; `Cx.dpPhi_norm`: `‖φ(w)‖ ≤ 2 e^{Re c(w−1/4)²}`;
  * `Cx.dpPhi_line`: `φ(1/4 + it) = e^{−ct²}` (real), `Cx.dpline_nonneg`, `Cx.dpline_le1`;
  * `Cx.dpPhi_symm`: `φ(1/2 − w) = φ(w)`;
  * `Cx.dpPhi_near1`: `‖φ(w) − 1‖ ≤ 3c` when `‖w − 1/4‖ ≤ 1`.

  RH is open; nothing here bears on it. Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxLiRead
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Definitions -/

/-- `1/4`. -/
abbrev dpq4 : Cx := ctr (invSucc 3) 0

/-- `w − 1/4`. -/
abbrev dpU (w : Cx) : Cx := w + -dpq4

/-- `c = 1/(C+1)`. -/
abbrev dpc (C : Nat) : Cx := ofR (R.ofQ (invSucc C))

/-- The exponent `c·(w − 1/4)²`. -/
def dpK (C : Nat) (w : Cx) : Cx := dpc C * (dpU w * dpU w)

/-- **The damping factor** `φ_C(w) = exp(c·(w − 1/4)²)`. -/
def dpPhi (C : Nat) (w : Cx) : Cx := exp (dpK C w)

/-- Its derivative `φ_C(w)·2c(w − 1/4)`. -/
def dpPhi' (C : Nat) (w : Cx) : Cx := exp (dpK C w) * (dpc C * (dpU w + dpU w))

theorem dpK_respects (C : Nat) {a b : Cx} (e : Eqv a b) : Eqv (dpK C a) (dpK C b) :=
  mul_respects (eqv_refl _) (mul_respects (add_respects e (eqv_refl _)) (add_respects e (eqv_refl _)))

theorem dpPhi_respects (C : Nat) {a b : Cx} (e : Eqv a b) : Eqv (dpPhi C a) (dpPhi C b) :=
  exp_respects (dpK_respects C e)

theorem dpPhi'_respects (C : Nat) {a b : Cx} (e : Eqv a b) : Eqv (dpPhi' C a) (dpPhi' C b) :=
  mul_respects (exp_respects (dpK_respects C e)) (mul_respects (eqv_refl _)
    (add_respects (add_respects e (eqv_refl _)) (add_respects e (eqv_refl _))))

/-! ## Bounds on a disk -/

theorem norm_gc (C : Nat) : R.Le (norm (dpc C)) (R.ofQ (mq 1)) :=
  norm_ofQ_le1 (invSucc_nonneg C) (invSucc_le_one C)

theorem norm_gq4 : R.Le (norm dpq4) (R.ofQ (mq 1)) :=
  norm_ofQ_le1 (q := invSucc 3) (by decide) (by decide)

theorem dpU_bd {S : Nat} {w : Cx} (hw : Ball S w) : R.Le (norm (dpU w)) (R.ofQ (mq (S + 1))) :=
  bd_add hw (bd_neg norm_gq4)

/-- The bound of the exponent on `‖w‖ ≤ S`. -/
abbrev dpBK (S : Nat) : Nat := 1 * ((S + 1) * (S + 1))

theorem dpK_bd (C : Nat) {S : Nat} {w : Cx} (hw : Ball S w) : R.Le (norm (dpK C w)) (R.ofQ (mq (dpBK S))) :=
  bd_mul (norm_gc C) (bd_mul (dpU_bd hw) (dpU_bd hw))

theorem dpG_bd (C : Nat) {S : Nat} {w : Cx} (hw : Ball S w) :
    R.Le (norm (dpc C * (dpU w + dpU w))) (R.ofQ (mq (1 * (S + 1 + (S + 1))))) :=
  bd_mul (norm_gc C) (bd_add (dpU_bd hw) (dpU_bd hw))

theorem dpK_der_alg (c z h q : Cx) :
    Eqv (c * ((z + h + -q) * (z + h + -q)) + -(c * ((z + -q) * (z + -q))) + -(c * ((z + -q) + (z + -q)) * h))
      (c * h * h) :=
  CE.eqv [c, z, h, q]
    (e1 := .add (.add (.mul (.var 0) (.mul (.add (.add (.var 1) (.var 2)) (.neg (.var 3)))
        (.add (.add (.var 1) (.var 2)) (.neg (.var 3)))))
      (.neg (.mul (.var 0) (.mul (.add (.var 1) (.neg (.var 3))) (.add (.var 1) (.neg (.var 3)))))))
      (.neg (.mul (.mul (.var 0) (.add (.add (.var 1) (.neg (.var 3))) (.add (.var 1) (.neg (.var 3))))) (.var 2))))
    (e2 := .mul (.mul (.var 0) (.var 2)) (.var 2)) (fun v => by cering) (fun v => by cering)

theorem dp_small {a h : Cx} {k : Nat} (ha : R.Le (norm a) (R.ofQ (mq 1))) (hh : R.Le (norm h) (R.ofQ (invSucc k))) :
    R.Le (norm (a * h * h)) (R.ofQ (invSucc k) * norm h) := by
  have h1 : R.Le (norm (a * h)) (R.ofQ (invSucc k)) :=
    R.le_trans (norm_mul_le_of ha) (R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg 1) hh) (R.le_of_eqv
      (RE.eqv [] (e1 := .mul (.const (mq 1)) (.const (invSucc k))) (e2 := .const (invSucc k)) fun v => by qr2)))
  exact R.le_trans (norm_mul_le _ _) (R.mul_le_mul_nonneg h1 (norm_nonneg h))

/-- The exponent is differentiable with derivative `2c(w − 1/4)` (modulus `k ↦ k`). -/
theorem dpK_der (C S : Nat) :
    HasDerivOnD (Ball S) (fun z _ => dpK C z) (fun z _ => dpc C * (dpU z + dpU z)) (fun k => k) := by
  intro k z h _ _ hh
  exact R.le_of_eqv_of_le (norm_respects (dpK_der_alg (dpc C) z h dpq4)) (dp_small (norm_gc C) hh)

/-- The bound used in the chain rule. -/
abbrev dpB (S : Nat) : Nat := 2 * eB (dpBK S) + 1 * (S + 1 + (S + 1))

theorem dpPhi_der (C S : Nat) :
    HasDerivOnD (Ball S) (fun z _ => dpPhi C z) (fun z _ => dpPhi' C z)
      (fun k => (fun k => k) (dpB S * (2 * k + 1 + 1)) +
        (dpB S + 1) * (expC (dpBK S) * ((dpB S + 1) * (2 * k + 1 + 1) + 1) + 1)) :=
  compD (E := fun y => R.Le (norm y) (R.ofQ (mq (dpBK S))))
    (fun e ha => R.le_of_eqv_of_le (norm_respects (eqv_symm e)) ha) (exp_hasDerivOnD (dpBK S))
    (fun e => exp_respects e) (dpK_der C S) (fun z hz => dpK_bd C hz)
    (fun z hz => R.le_mq_up (norm_exp_ball (dpK_bd C hz)) (Nat.le_add_right _ _))
    (fun z hz => R.le_mq_up (dpG_bd C hz) (Nat.le_add_left _ _))

/-- **`φ_C` is entire**, with explicit data. -/
def dpEnt (C : Nat) : Ent (dpPhi C) (dpPhi' C) where
  ω S := fun k => (fun k => k) (dpB S * (2 * k + 1 + 1)) +
    (dpB S + 1) * (expC (dpBK S) * ((dpB S + 1) * (2 * k + 1 + 1) + 1) + 1)
  B S := 2 * eB (dpBK S)
  B' S := 2 * eB (dpBK S) * (1 * (S + 1 + (S + 1)))
  der S := dpPhi_der C S
  bF S w hw := norm_exp_ball (dpK_bd C hw)
  bF' S w hw := bd_mul (norm_exp_ball (dpK_bd C hw)) (dpG_bd C hw)
  eF e := dpPhi_respects C e
  eF' e := dpPhi'_respects C e

/-! ## The real part of the exponent, and the size of `φ` -/

/-- `Re (c(w − 1/4)²) = c((x − 1/4)² − y²)`. -/
theorem dpK_re (C : Nat) (x y : R) :
    R.Eqv (dpK C ⟨x, y⟩).re
      (R.ofQ (invSucc C) * ((x + -R.ofQ (invSucc 3)) * (x + -R.ofQ (invSucc 3)) + -(y * y))) :=
  RE.eqv [x, y]
    (e1 := .add (.mul (.const (invSucc C))
        (.add (.mul (.add (.var 0) (.neg (.const (invSucc 3)))) (.add (.var 0) (.neg (.const (invSucc 3)))))
          (.neg (.mul (.add (.var 1) (.neg (.const 0))) (.add (.var 1) (.neg (.const 0)))))))
      (.neg (.mul (.const 0)
        (.add (.mul (.add (.var 0) (.neg (.const (invSucc 3)))) (.add (.var 1) (.neg (.const 0))))
          (.mul (.add (.var 1) (.neg (.const 0))) (.add (.var 0) (.neg (.const (invSucc 3)))))))))
    (e2 := .mul (.const (invSucc C)) (.add (.mul (.add (.var 0) (.neg (.const (invSucc 3))))
      (.add (.var 0) (.neg (.const (invSucc 3))))) (.neg (.mul (.var 1) (.var 1))))) fun v => by qrc

/-- **`‖φ(w)‖ ≤ 2 e^{Re c(w − 1/4)²}`.** -/
theorem dpPhi_norm (C : Nat) (w : Cx) : R.Le (norm (dpPhi C w)) (R.ofQ (mq 2) * R.exp (dpK C w).re) :=
  norm_exp_le2 _

/-! ## On the critical line -/

theorem dpK_line (C : Nat) (t : R) :
    Eqv (dpK C ⟨R.ofQ (invSucc 3), t⟩) (ofR (-(R.ofQ (invSucc C) * (t * t)))) :=
  ⟨R.eqv_trans (dpK_re C _ t) (RE.eqv [t]
      (e1 := .mul (.const (invSucc C)) (.add (.mul (.add (.const (invSucc 3)) (.neg (.const (invSucc 3))))
        (.add (.const (invSucc 3)) (.neg (.const (invSucc 3))))) (.neg (.mul (.var 0) (.var 0)))))
      (e2 := .neg (.mul (.const (invSucc C)) (.mul (.var 0) (.var 0)))) fun v => by qrc),
   RE.eqv [t]
    (e1 := .add (.mul (.const (invSucc C))
        (.add (.mul (.add (.const (invSucc 3)) (.neg (.const (invSucc 3)))) (.add (.var 0) (.neg (.const 0))))
          (.mul (.add (.var 0) (.neg (.const 0))) (.add (.const (invSucc 3)) (.neg (.const (invSucc 3)))))))
      (.mul (.const 0)
        (.add (.mul (.add (.const (invSucc 3)) (.neg (.const (invSucc 3)))) (.add (.const (invSucc 3)) (.neg (.const (invSucc 3)))))
          (.neg (.mul (.add (.var 0) (.neg (.const 0))) (.add (.var 0) (.neg (.const 0))))))))
    (e2 := .const 0) fun v => by qrc⟩

/-- The value on the line, `e^{−ct²}`. -/
abbrev dpLine (C : Nat) (t : R) : R := R.exp (-(R.ofQ (invSucc C) * (t * t)))

/-- **On the critical line `φ(1/4 + it) = e^{−ct²}`, a real number.** -/
theorem dpPhi_line (C : Nat) (t : R) : Eqv (dpPhi C ⟨R.ofQ (invSucc 3), t⟩) (ofR (dpLine C t)) :=
  eqv_trans (exp_respects (dpK_line C t)) (exp_ofR _)

theorem dpline_nonneg (C : Nat) (t : R) : R.Le (R.ofQ 0) (dpLine C t) := R.exp_nonneg _

theorem dpline_le1 (C : Nat) (t : R) : R.Le (dpLine C t) (R.ofQ 1) := by
  have h : R.Le (-(R.ofQ (invSucc C) * (t * t))) (R.ofQ 0) := by
    have h0 : R.Le (R.ofQ 0) (R.ofQ (invSucc C) * (t * t)) :=
      R.mul_nonneg (R.ofQ_le (invSucc_nonneg C)) (R.le_trans (R.le_of_eqv (RE.eqv []
        (e1 := .const 0) (e2 := .const 0) fun _ => Q.eqv_refl _)) (R.mul_self_nonneg t))
    exact R.le_trans (R.neg_le_neg h0) (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0)
      fun _ => by simp only [RE.ev]; decide))
  exact R.le_trans (R.exp_mono h) (R.le_of_eqv R.exp_zero)

/-! ## Symmetry and the value near `w = 1/2` -/

/-- **`φ(1/2 − w) = φ(w)`.** -/
theorem dpPhi_symm (C : Nat) (w : Cx) : Eqv (dpPhi C (hf + -w)) (dpPhi C w) :=
  exp_respects (CE.eqv [w]
    (e1 := .mul (.const (invSucc C)) (.mul (.add (.add (.const (invSucc 1)) (.neg (.var 0))) (.neg (.const (invSucc 3))))
      (.add (.add (.const (invSucc 1)) (.neg (.var 0))) (.neg (.const (invSucc 3))))))
    (e2 := .mul (.const (invSucc C)) (.mul (.add (.var 0) (.neg (.const (invSucc 3))))
      (.add (.var 0) (.neg (.const (invSucc 3)))))) (fun v => by cering) (fun v => by cering))

/-- **`‖φ(w) − 1‖ ≤ 3c` for `‖w − 1/4‖ ≤ 1`.** -/
theorem dpPhi_near1 (C : Nat) {w : Cx} (hw : R.Le (norm (dpU w)) (R.ofQ (mq 1))) :
    R.Le (norm (dpPhi C w + -ofR (R.ofQ 1))) (R.ofQ (mq 3 * invSucc C)) := by
  have hK : R.Le (norm (dpK C w)) (R.ofQ (invSucc C)) := by
    refine R.le_trans (norm_mul_le _ _) (R.le_trans (R.mul_le_mul_nonneg (R.le_of_eqv (R.eqv_trans (norm_ofR _)
      (R.abs_of_nonneg (R.ofQ_le (invSucc_nonneg C))))) (norm_nonneg _)) ?_)
    refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg C)) (bd_mul hw hw)) (R.le_of_eqv ?_)
    exact RE.eqv [] (e1 := .mul (.const (invSucc C)) (.const (mq (1 * 1)))) (e2 := .const (invSucc C))
      fun v => by simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]; push_cast; iring
  have hK1 : R.Le (norm (dpK C w)) (R.ofQ (mq 1)) := R.le_trans hK (R.ofQ_le (invSucc_le_one C))
  have he : R.Le (R.exp (norm (dpK C w))) (R.ofQ (mq 3)) := R.le_trans (R.exp_mono hK1) e_le3
  refine R.le_trans (exp_rem0 _) (R.le_trans (R.mul_le_mul_nonneg hK (R.exp_nonneg _)) ?_)
  refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg C)) he) (R.le_of_eqv ?_)
  exact RE.eqv [] (e1 := .mul (.const (invSucc C)) (.const (mq 3))) (e2 := .const (mq 3 * invSucc C))
    fun v => by simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den]; iring

end Cx

end TDLean.Constructive
