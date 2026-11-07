/-
  TDLean.PureReal.CRoot308 -- **H161: logarithms of all nonzero complex numbers, and exact roots, with no axioms at
  all** (the parts of `TDLean.Constructive.CxRoot` the height-308 chain uses).

  For `w` apart from `0` (`‖w‖ ≥ 1/(k+1)`), a rational approximation decides a quadrant `m = quad w k ∈ {0, 1, 2, 3}`
  with `Re(i^{−m} w) ≥ 1/(8k+8)` (`C.quad_spec`, decided by `if` on rational comparisons); then
  `glog w = log(i^{−m} w) + i·mπ/2` satisfies `exp (glog w) = w` (`C.exp_glog`), and `croot w n = exp(glog w/(n+1))`
  satisfies `croot^(n+1) = w` (`C.croot_pow`); `|zᵐ|² = (|z|²)ᵐ` (`C.normSq_pow`).

  Guards: `TDLean/Audit/PureRealWave201.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CPoly308
import TDLean.PureReal.CLogC
import TDLean.PureReal.CLog1p
import TDLean.PureReal.CTrig308

set_option Elab.async false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

/-- The quadrant: `0` (`Re w > 0`), `1` (`Im w > 0`), `2` (`Re w < 0`), `3` (`Im w < 0`). -/
def quad (w : C) (k : Nat) : Nat :=
  if Q.Le (invSucc (4 * k + 3)) (w.re.seq (8 * k + 7)) then 0
  else if Q.Le (w.re.seq (8 * k + 7)) (-invSucc (4 * k + 3)) then 2
  else if Q.Le (invSucc (4 * k + 3)) (w.im.seq (8 * k + 7)) then 1
  else 3

/-- The rotation `i^{−m}`. -/
def rotC : Nat → C
  | 0 => ofR (R.ofQ 1)
  | 1 => -I
  | 2 => -ofR (R.ofQ 1)
  | _ => I

/-- The phase `mπ/2`. -/
def phase : Nat → R
  | 0 => R.ofQ 0
  | 1 => R.piHalf
  | 2 => R.pi
  | _ => R.pi + R.piHalf

theorem rot_re0 (w : C) : R.Eqv (rotC 0 * w).re w.re :=
  RE.eqvQ [w.re, w.im] (e1 := .add (.mul (.const 1) (.var 0)) (.neg (.mul (.const 0) (.var 1))))
    (e2 := .var 0) (by decide +kernel)
theorem rot_re1 (w : C) : R.Eqv (rotC 1 * w).re w.im :=
  RE.eqvQ [w.re, w.im] (e1 := .add (.mul (.neg (.const 0)) (.var 0)) (.neg (.mul (.neg (.const 1)) (.var 1))))
    (e2 := .var 1) (by decide +kernel)
theorem rot_re2 (w : C) : R.Eqv (rotC 2 * w).re (-w.re) :=
  RE.eqvQ [w.re, w.im] (e1 := .add (.mul (.neg (.const 1)) (.var 0)) (.neg (.mul (.neg (.const 0)) (.var 1))))
    (e2 := .neg (.var 0)) (by decide +kernel)
theorem rot_re3 (w : C) : R.Eqv (rotC 3 * w).re (-w.im) :=
  RE.eqvQ [w.re, w.im] (e1 := .add (.mul (.const 0) (.var 0)) (.neg (.mul (.const 1) (.var 1))))
    (e2 := .neg (.var 1)) (by decide +kernel)

theorem qe4_alg (k : Nat) : Q.Eqv (invSucc (4 * k + 3)) (invSucc (8 * k + 7) + invSucc (8 * k + 7)) := by pring
theorem qe1_alg' (k : Nat) : Q.Eqv (invSucc k) (qn 8 * invSucc (8 * k + 7)) := by pring

theorem q_e4 (k : Nat) : R.Eqv (R.ofQ (invSucc (4 * k + 3))) (R.ofQ (invSucc (8 * k + 7)) + R.ofQ (invSucc (8 * k + 7))) :=
  RE.eqv [] (e1 := .const (invSucc (4 * k + 3))) (e2 := .add (.const (invSucc (8 * k + 7))) (.const (invSucc (8 * k + 7))))
    fun _ => qe4_alg k

theorem q_e1 (k : Nat) : R.Eqv (R.ofQ (invSucc k)) (R.ofQ (qn 8) * R.ofQ (invSucc (8 * k + 7))) :=
  RE.eqv [] (e1 := .const (invSucc k)) (e2 := .mul (.const (qn 8)) (.const (invSucc (8 * k + 7)))) fun _ => qe1_alg' k

theorem e8_pos (k : Nat) (h : R.Le (R.ofQ (invSucc (8 * k + 7))) (R.ofQ 0)) : False :=
  Q.not_lt_of_le (R.le_of_ofQ_le h) (Q.invSucc_pos _)

theorem qnot_le {a b : Q} (h : ¬ Q.Le a b) : Q.Le b a := Q.le_of_lt (Q.lt_of_not_le h)

theorem qs_alg1 (x : Q) : Q.Eqv (x + x + -x) x := by pring
theorem qs_alg2 (x : Q) : Q.Eqv (-(-(x + x) + x)) x := by pring
theorem qs_alg3 (q e : Q) : Q.Eqv (-(q + -e)) (-q + e) := by pring
theorem qs_alg4 (e : Q) : Q.Eqv (e + e + e) (qn 3 * e) := by pring
theorem qs_alg5 (E : Q) : Q.Eqv (-(-E)) E := by pring
theorem qs_alg6 (e y : Q) : Q.Eqv (qn 3 * e + -y + -(qn 3 * e)) (-y) := by pring
theorem qs_alg7 (e : Q) : Q.Eqv e (e + 0) := by pring
theorem qs_alg8 : Q.Eqv 0 (qn 4 * 0) := by pring
theorem qs_alg9 (e : Q) : Q.Eqv (e + qn 4 * e) (qn 8 * e + -(qn 3 * e)) := by pring
theorem qs_alg10 (e : Q) : Q.Eqv (e + e) (qn 8 * e + -(qn 6 * e)) := by pring
theorem qs_alg11 (e : Q) : Q.Eqv (qn 3 * e + qn 3 * e + -(qn 6 * e)) 0 := by pring
theorem qs_alg12 : Q.Eqv 0 (-0) := by pring

/-- **The quadrant is good**: `Re(i^{−m} w) ≥ 1/(8k+8)`. -/
theorem quad_spec {w : C} {k : Nat} (hk : R.Le (R.ofQ (invSucc k)) (n1 w)) :
    R.Le (R.ofQ (invSucc (8 * k + 7))) (rotC (quad w k) * w).re := by
  have hx1 := R.lower_seq w.re (8 * k + 7)
  have hx2 := R.upper_seq w.re (8 * k + 7)
  have hy1 := R.lower_seq w.im (8 * k + 7)
  have hy2 := R.upper_seq w.im (8 * k + 7)
  have h4 := q_e4 k
  have h1 := q_e1 k
  unfold quad
  cases Q.decLe (invSucc (4 * k + 3)) (w.re.seq (8 * k + 7)) with
  | isTrue hA =>
    rw [if_pos hA]
    refine R.le_trans ?_ (R.le_of_eqv (R.eqv_symm (rot_re0 w)))
    refine R.le_trans ?_ (R.le_trans (R.add_le_add (R.ofQ_le hA) (R.le_refl _)) hx1)
    refine R.le_of_eqv (R.eqv_symm (R.eqv_trans (R.add_respects h4 (R.eqv_refl _)) ?_))
    exact RE.eqv [R.ofQ (invSucc (8 * k + 7))] (e1 := .add (.add (.var 0) (.var 0)) (.neg (.var 0)))
      (e2 := .var 0) fun v => qs_alg1 (v 0)
  | isFalse hA =>
  rw [if_neg hA]
  cases Q.decLe (w.re.seq (8 * k + 7)) (-invSucc (4 * k + 3)) with
  | isTrue hB =>
    rw [if_pos hB]
    refine R.le_trans ?_ (R.le_of_eqv (R.eqv_symm (rot_re2 w)))
    refine R.le_trans ?_ (R.neg_le_neg (R.le_trans hx2 (R.add_le_add (R.ofQ_le hB) (R.le_refl _))))
    refine R.le_of_eqv (R.eqv_symm ?_)
    refine R.eqv_trans (R.neg_respects (R.add_respects (RE.eqv [] (e1 := .const (-invSucc (4 * k + 3)))
      (e2 := .neg (.const (invSucc (4 * k + 3)))) fun _ => Q.eqv_refl' _) (R.eqv_refl _))) ?_
    refine R.eqv_trans (R.neg_respects (R.add_respects (R.neg_respects h4) (R.eqv_refl _))) ?_
    exact RE.eqv [R.ofQ (invSucc (8 * k + 7))] (e1 := .neg (.add (.neg (.add (.var 0) (.var 0))) (.var 0)))
      (e2 := .var 0) fun v => qs_alg2 (v 0)
  | isFalse hB =>
  rw [if_neg hB]
  cases Q.decLe (invSucc (4 * k + 3)) (w.im.seq (8 * k + 7)) with
  | isTrue hC =>
    rw [if_pos hC]
    refine R.le_trans ?_ (R.le_of_eqv (R.eqv_symm (rot_re1 w)))
    refine R.le_trans ?_ (R.le_trans (R.add_le_add (R.ofQ_le hC) (R.le_refl _)) hy1)
    refine R.le_of_eqv (R.eqv_symm (R.eqv_trans (R.add_respects h4 (R.eqv_refl _)) ?_))
    exact RE.eqv [R.ofQ (invSucc (8 * k + 7))] (e1 := .add (.add (.var 0) (.var 0)) (.neg (.var 0)))
      (e2 := .var 0) fun v => qs_alg1 (v 0)
  | isFalse hC =>
  rw [if_neg hC]
  refine R.le_trans ?_ (R.le_of_eqv (R.eqv_symm (rot_re3 w)))
  have hqA : R.Le (R.ofQ (w.re.seq (8 * k + 7))) (R.ofQ (invSucc (4 * k + 3))) := R.ofQ_le (qnot_le hA)
  have hqB : R.Le (-R.ofQ (invSucc (4 * k + 3))) (R.ofQ (w.re.seq (8 * k + 7))) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const (invSucc (4 * k + 3))))
      (e2 := .const (-invSucc (4 * k + 3))) fun _ => Q.eqv_refl' _)) (R.ofQ_le (qnot_le hB))
  have hqC : R.Le (R.ofQ (w.im.seq (8 * k + 7))) (R.ofQ (invSucc (4 * k + 3))) := R.ofQ_le (qnot_le hC)
  have hpos : R.Le (R.ofQ (invSucc (8 * k + 7))) (R.ofQ 0) → False := e8_pos k
  have he0 : R.Le (R.ofQ 0) (R.ofQ (invSucc (8 * k + 7))) := R.ofQ_le (Q.invSucc_nonneg _)
  change R.Le _ (R.abs w.re + R.abs w.im) at hk
  generalize R.ofQ (w.re.seq (8 * k + 7)) = q at hx1 hx2 hqA hqB
  generalize R.ofQ (w.im.seq (8 * k + 7)) = r at hy1 hy2 hqC
  generalize R.ofQ (invSucc (8 * k + 7)) = e at hx1 hx2 hy1 hy2 h4 h1 he0 hpos ⊢
  generalize R.ofQ (invSucc (4 * k + 3)) = E at h4 hqA hqB hqC
  generalize R.ofQ (invSucc k) = ε at hk h1
  generalize w.re = x at hx1 hx2 hk
  generalize w.im = y at hy1 hy2 hk ⊢
  have e3 : R.Eqv (e + e + e) (R.ofQ (qn 3) * e) :=
    RE.eqv [e] (e1 := .add (.add (.var 0) (.var 0)) (.var 0)) (e2 := .mul (.const (qn 3)) (.var 0)) fun v => qs_alg4 (v 0)
  have hx : R.Le (R.abs x) (R.ofQ (qn 3) * e) := by
    refine R.abs_le_of_both' (R.le_trans hx2 (R.le_trans (R.add_le_add hqA (R.le_refl _)) (R.le_of_eqv ?_)))
      (R.le_trans (R.neg_le_neg hx1) (R.le_trans (R.le_of_eqv (RE.eqv [q, e]
        (e1 := .neg (.add (.var 0) (.neg (.var 1)))) (e2 := .add (.neg (.var 0)) (.var 1)) fun v => qs_alg3 (v 0) (v 1)))
        (R.le_trans (R.add_le_add (R.neg_le_neg hqB) (R.le_refl _)) (R.le_of_eqv ?_))))
    · exact R.eqv_trans (R.add_respects h4 (R.eqv_refl _)) e3
    · exact R.eqv_trans (R.add_respects (RE.eqv [E] (e1 := .neg (.neg (.var 0))) (e2 := .var 0) fun v => qs_alg5 (v 0))
        (R.eqv_refl _)) (R.eqv_trans (R.add_respects h4 (R.eqv_refl _)) e3)
  have hyu : R.Le y (R.ofQ (qn 3) * e) :=
    R.le_trans hy2 (R.le_trans (R.add_le_add hqC (R.le_refl _)) (R.le_of_eqv (R.eqv_trans (R.add_respects h4
      (R.eqv_refl _)) e3)))
  have hk' : R.Le (R.ofQ (qn 8) * e) (R.ofQ (qn 3) * e + R.abs y) :=
    R.le_trans (R.le_of_eqv (R.eqv_symm h1)) (R.le_trans hk (R.add_le_add hx (R.le_refl _)))
  refine R.le_cases y (fun hy0 => ?_) (fun hy0 => ?_)
  · have hay : R.Eqv (R.abs y) (-y) := R.eqv_trans (R.eqv_symm (R.abs_neg_eqv y))
      (R.abs_of_nonneg' (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .neg (.const 0)) fun _ => qs_alg12))
        (R.neg_le_neg hy0)))
    have h5 : R.Le (R.ofQ (qn 8) * e) (R.ofQ (qn 3) * e + -y) := R.le_trans hk' (R.add_le_add (R.le_refl _) (R.le_of_eqv hay))
    refine R.le_trans ?_ (R.le_trans (R.add_le_add h5 (R.le_refl (-(R.ofQ (qn 3) * e)))) (R.le_of_eqv
      (RE.eqv [e, y] (e1 := .add (.add (.mul (.const (qn 3)) (.var 0)) (.neg (.var 1))) (.neg (.mul (.const (qn 3)) (.var 0))))
        (e2 := .neg (.var 1)) fun v => qs_alg6 (v 0) (v 1))))
    refine R.le_trans (R.le_of_eqv (RE.eqv [e] (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => qs_alg7 (v 0)))
      (R.le_trans (R.add_le_add (R.le_refl e) (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0)
        (e2 := .mul (.const (qn 4)) (.const 0)) fun _ => qs_alg8)) (R.mul_le_mul_left' (R.ofQ_le (Q.ofNat_nonneg 4)) he0)))
        (R.le_of_eqv (RE.eqv [e] (e1 := .add (.var 0) (.mul (.const (qn 4)) (.var 0)))
          (e2 := .add (.mul (.const (qn 8)) (.var 0)) (.neg (.mul (.const (qn 3)) (.var 0)))) fun v => qs_alg9 (v 0))))
  · exfalso
    have hay : R.Eqv (R.abs y) y := R.abs_of_nonneg' hy0
    have h6 : R.Le (R.ofQ (qn 8) * e) (R.ofQ (qn 3) * e + R.ofQ (qn 3) * e) :=
      R.le_trans hk' (R.add_le_add (R.le_refl _) (R.le_trans (R.le_of_eqv hay) hyu))
    refine hpos (R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv [e] (e1 := .var 0) (e2 := .add (.var 0) (.const 0))
      fun v => qs_alg7 (v 0))) (R.add_le_add (R.le_refl e) he0)) (R.le_trans (R.le_of_eqv (RE.eqv [e]
        (e1 := .add (.var 0) (.var 0)) (e2 := .add (.mul (.const (qn 8)) (.var 0)) (.neg (.mul (.const (qn 6)) (.var 0))))
        fun v => qs_alg10 (v 0))) (R.le_trans (R.add_le_add h6 (R.le_refl _)) (R.le_of_eqv (RE.eqv [e]
          (e1 := .add (.add (.mul (.const (qn 3)) (.var 0)) (.mul (.const (qn 3)) (.var 0)))
            (.neg (.mul (.const (qn 6)) (.var 0)))) (e2 := .const 0) fun v => qs_alg11 (v 0))))))

def r1L : CE := .mul .I (.neg .I)
theorem r1_alg : Eqv (I * -I) (ofR (R.ofQ 1)) := by
  have e : Eqv (r1L.toC []) ((CE.ofQ 1).toC []) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e
theorem r0_alg : Eqv (ofR (R.ofQ 1) * ofR (R.ofQ 1)) (ofR (R.ofQ 1)) := by
  have e : Eqv ((CE.mul (.ofQ 1) (.ofQ 1)).toC []) ((CE.ofQ 1).toC []) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e
def rmL : CE := .mul (.var 0) (.neg (.ofQ 1))
def rmR : CE := .add (.ofQ 1) (.neg (.add (.var 0) (.ofQ 1)))
theorem rm_alg (E : C) : Eqv (E * -ofR (R.ofQ 1)) (ofR (R.ofQ 1) + -(E + ofR (R.ofQ 1))) := by
  have e : Eqv (rmL.toC [E]) (rmR.toC [E]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e
theorem r10_alg : Eqv (ofR (R.ofQ 1) + -ofR (R.ofQ 0)) (ofR (R.ofQ 1)) := by
  have e : Eqv ((CE.add (.ofQ 1) (.neg (.ofQ 0))).toC []) ((CE.ofQ 1).toC []) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e
theorem ri_alg : Eqv (I * I) (-ofR (R.ofQ 1)) := by
  have e : Eqv ((CE.mul .I .I).toC []) ((CE.neg (.ofQ 1)).toC []) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e
def raL : CE := .mul (.mul (.var 0) (.var 1)) (.var 2)
def raR : CE := .mul (.var 0) (.mul (.var 1) (.var 2))
theorem ra_alg (E F J : C) : Eqv ((E * F) * J) (E * (F * J)) := by
  have e : Eqv (raL.toC [E, F, J]) (raR.toC [E, F, J]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e
def rwR : CE := .mul (.var 1) (.mul (.var 2) (.var 0))
theorem rw_alg (r w E : C) : Eqv ((r * w) * E) (w * (E * r)) := by
  have e : Eqv (raL.toC [r, w, E]) (rwR.toC [r, w, E]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e
theorem ph3_alg (a b : R) : Eqv (⟨R.ofQ 0, a + b⟩ : C) ((⟨R.ofQ 0, a⟩ : C) + ⟨R.ofQ 0, b⟩) :=
  ⟨RE.eqvQ [a, b] (e1 := .const 0) (e2 := .add (.const 0) (.const 0)) (by decide +kernel),
   RE.eqvQ [a, b] (e1 := .add (.var 0) (.var 1)) (e2 := .add (.var 0) (.var 1)) (by decide +kernel)⟩

theorem eI_half : Eqv (cexp ⟨R.ofQ 0, R.piHalf⟩) I :=
  eqv_trans (cexp_I_mul _) ⟨R.cos_piHalf, R.sin_piHalf⟩

theorem eI_pi_add_one : Eqv (cexp ⟨R.ofQ 0, R.pi⟩ + ofR (R.ofQ 1)) (ofR (R.ofQ 0)) :=
  eqv_trans (add_respects (cexp_I_mul _) (eqv_refl _)) cis_pi_add_one

theorem eI_pi_neg1 (h : Eqv (cexp ⟨R.ofQ 0, R.pi⟩ + ofR (R.ofQ 1)) (ofR (R.ofQ 0))) :
    Eqv (cexp ⟨R.ofQ 0, R.pi⟩ * -ofR (R.ofQ 1)) (ofR (R.ofQ 1)) :=
  eqv_trans (rm_alg _) (eqv_trans (add_respects (eqv_refl _) (neg_respects h)) r10_alg)

/-- **`e^{i mπ/2} · i^{−m} = 1`.** -/
theorem phase_rot : ∀ m : Nat, Eqv (cexp ⟨R.ofQ 0, phase m⟩ * rotC m) (ofR (R.ofQ 1))
  | 0 => eqv_trans (mul_respects cexp_zero (eqv_refl _)) r0_alg
  | 1 => eqv_trans (mul_respects eI_half (eqv_refl _)) r1_alg
  | 2 => eI_pi_neg1 eI_pi_add_one
  | n + 3 => by
    show Eqv (cexp ⟨R.ofQ 0, R.pi + R.piHalf⟩ * I) (ofR (R.ofQ 1))
    refine eqv_trans (mul_respects (eqv_trans (cexp_respects (ph3_alg _ _)) (cexp_add _ _)) (eqv_refl _)) ?_
    refine eqv_trans (ra_alg _ _ _) (eqv_trans (mul_respects (eqv_refl _) (eqv_trans (mul_respects eI_half
      (eqv_refl _)) ri_alg)) (eI_pi_neg1 eI_pi_add_one))

/-- **A logarithm of every `w` apart from `0`.** -/
def glog (w : C) (k : Nat) (hk : R.Le (R.ofQ (invSucc k)) (n1 w)) : C :=
  log (rotC (quad w k) * w) (R.posBound_of_ge (8 * k + 7) (quad_spec hk)) + ⟨R.ofQ 0, phase (quad w k)⟩

/-- **`exp (glog w) = w`.** -/
theorem exp_glog (w : C) (k : Nat) (hk : R.Le (R.ofQ (invSucc k)) (n1 w)) : Eqv (cexp (glog w k hk)) w :=
  eqv_trans (cexp_add _ _) (eqv_trans (mul_respects (exp_log _ _) (eqv_refl _)) (eqv_trans (rw_alg _ _ _)
    (eqv_trans (mul_respects (eqv_refl _) (phase_rot _)) (mul_one_eqv _))))

theorem pz_alg (z : C) : Eqv (ofR (R.ofQ (qn 0)) * z) (ofR (R.ofQ 0)) :=
  ⟨RE.eqvQ [z.re, z.im] (e1 := .add (.mul (.const (qn 0)) (.var 0)) (.neg (.mul (.const 0) (.var 1)))) (e2 := .const 0)
    (by decide +kernel),
   RE.eqvQ [z.re, z.im] (e1 := .add (.mul (.const (qn 0)) (.var 1)) (.mul (.const 0) (.var 0))) (e2 := .const 0)
    (by decide +kernel)⟩

theorem ps_alg1 (m : Nat) (a b : Q) : Q.Eqv (qn m * a + -(0 * b) + a) (qn (m + 1) * a + -(0 * b)) := by pring
theorem ps_alg2 (m : Nat) (a b : Q) : Q.Eqv (qn m * b + 0 * a + b) (qn (m + 1) * b + 0 * a) := by pring

theorem ps_alg (z : C) (m : Nat) : Eqv (ofR (R.ofQ (qn m)) * z + z) (ofR (R.ofQ (qn (m + 1))) * z) :=
  ⟨RE.eqv [z.re, z.im]
      (e1 := .add (.add (.mul (.const (qn m)) (.var 0)) (.neg (.mul (.const 0) (.var 1)))) (.var 0))
      (e2 := .add (.mul (.const (qn (m + 1))) (.var 0)) (.neg (.mul (.const 0) (.var 1)))) fun v => ps_alg1 m (v 0) (v 1),
   RE.eqv [z.re, z.im]
      (e1 := .add (.add (.mul (.const (qn m)) (.var 1)) (.mul (.const 0) (.var 0))) (.var 1))
      (e2 := .add (.mul (.const (qn (m + 1))) (.var 1)) (.mul (.const 0) (.var 0))) fun v => ps_alg2 m (v 0) (v 1)⟩

theorem pr_alg1 (n : Nat) (a b : Q) :
    Q.Eqv (qn (n + 1) * (a * invSucc n + -(b * 0)) + -(0 * (a * 0 + b * invSucc n))) a := by pring
theorem pr_alg2 (n : Nat) (a b : Q) :
    Q.Eqv (qn (n + 1) * (a * 0 + b * invSucc n) + 0 * (a * invSucc n + -(b * 0))) b := by pring

theorem pr_alg (g : C) (n : Nat) : Eqv (ofR (R.ofQ (qn (n + 1))) * (g * ofR (R.ofQ (invSucc n)))) g :=
  ⟨RE.eqv [g.re, g.im]
      (e1 := .add (.mul (.const (qn (n + 1))) (.add (.mul (.var 0) (.const (invSucc n))) (.neg (.mul (.var 1) (.const 0)))))
        (.neg (.mul (.const 0) (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.const (invSucc n)))))))
      (e2 := .var 0) fun v => pr_alg1 n (v 0) (v 1),
   RE.eqv [g.re, g.im]
      (e1 := .add (.mul (.const (qn (n + 1))) (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.const (invSucc n)))))
        (.mul (.const 0) (.add (.mul (.var 0) (.const (invSucc n))) (.neg (.mul (.var 1) (.const 0))))))
      (e2 := .var 1) fun v => pr_alg2 n (v 0) (v 1)⟩

/-- **`(e^z)^m = e^{mz}`.** -/
theorem pow_exp (z : C) : ∀ m, Eqv (pow (cexp z) m) (cexp (ofR (R.ofQ (qn m)) * z))
  | 0 => eqv_symm (eqv_trans (cexp_respects (pz_alg z)) cexp_zero)
  | m + 1 => eqv_trans (mul_respects (pow_exp z m) (eqv_refl _)) (eqv_trans (eqv_symm (cexp_add _ _))
      (cexp_respects (ps_alg z m)))

/-- **The `(n+1)`-th root** `exp(glog w/(n+1))`. -/
def croot (w : C) (k : Nat) (hk : R.Le (R.ofQ (invSucc k)) (n1 w)) (n : Nat) : C :=
  cexp (glog w k hk * ofR (R.ofQ (invSucc n)))

/-- **`croot^(n+1) = w`.** -/
theorem croot_pow (w : C) (k : Nat) (hk : R.Le (R.ofQ (invSucc k)) (n1 w)) (n : Nat) :
    Eqv (pow (croot w k hk n) (n + 1)) w :=
  eqv_trans (pow_exp _ (n + 1)) (eqv_trans (cexp_respects (pr_alg _ n)) (exp_glog w k hk))

/-- `|zᵐ|² = (|z|²)ᵐ`. -/
theorem normSq_pow (z : C) : ∀ m, R.Eqv (normSq (pow z m)) (R.pw (normSq z) m)
  | 0 => RE.eqvQ [] (e1 := .add (.mul (.const 1) (.const 1)) (.mul (.const 0) (.const 0))) (e2 := .const 1)
      (by decide +kernel)
  | m + 1 => R.eqv_trans (normSq_mul _ _) (R.mul_respects (normSq_pow z m) (R.eqv_refl _))

end C

end TDLean.PureReal
