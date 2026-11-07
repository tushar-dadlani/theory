/-
  TDLean.PureReal.CPolyQ -- **H131: polynomials with complex rational coefficients, with no axioms at all** (the parts
  of `TDLean.Constructive.CxPolyQ` the RH chain uses): a polynomial is a list `[c₀, c₁, …]` of pairs of rationals,
  evaluated by Horner (`C.evalP`); `+`, scaling, products, the Taylor shift `p(u₀ + v)` (`C.shiftP`), conjugation and
  `u ↦ −u`, each with its evaluation lemma; the coefficient operations are reduced by the checked normal form
  `Q.normC`. On `‖v‖ ≤ r`: `‖p(v)‖ ≤ B(p, r)` (**`C.evalP_bound`**) and `‖p(v)‖ ≥ ‖c₀‖ − r·B(p', r)`
  (**`C.evalP_lower`**). Norms are `n1 = |re| + |im|`.

  Guards: `TDLean/Audit/PureRealWave171.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CThetaBall
import TDLean.PureReal.ZCertN

set_option Elab.async false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)


namespace C

/-- A complex rational. -/
abbrev CQ := Q × Q
abbrev cqc (c : CQ) : C := cq c.1 c.2

/-- Normalised rational operations. -/
abbrev qcAdd (a b : CQ) : CQ := (Q.normC (a.1 + b.1), Q.normC (a.2 + b.2))
abbrev qcMul (a b : CQ) : CQ := (Q.normC (a.1 * b.1 + -(a.2 * b.2)), Q.normC (a.1 * b.2 + a.2 * b.1))
abbrev qcNeg (a : CQ) : CQ := (-a.1, -a.2)
abbrev qcConj (a : CQ) : CQ := (a.1, -a.2)
abbrev qcNrm (a : CQ) : Q := Q.abs a.1 + Q.abs a.2
abbrev qc0 : CQ := (0, 0)

theorem cq_respects {a a' b b' : Q} (ha : Q.Eqv a a') (hb : Q.Eqv b b') : Eqv (cq a b) (cq a' b') :=
  ⟨R.ofQ_eqv ha, R.ofQ_eqv hb⟩

theorem pq_re1 (a c : Q) :
    Q.Eqv (a + c) ((a) + (c)) := by pring

theorem pq_re2 (b d : Q) :
    Q.Eqv (b + d) ((b) + (d)) := by pring

theorem cq_add_alg (a b c d : Q) : Eqv (cq (a + c) (b + d)) (cq a b + cq c d) :=
  ⟨RE.eqv []
      (e1 := (.const (a + c)))
      (e2 := (.add (.const a) (.const c)))
      fun v => pq_re1 a c,
    RE.eqv []
      (e1 := (.const (b + d)))
      (e2 := (.add (.const b) (.const d)))
      fun v => pq_re2 b d⟩

theorem pq_re3 (a c b d : Q) :
    Q.Eqv (a * c + -(b * d)) (((a) * (c)) + (-((b) * (d)))) := by pring

theorem pq_re4 (a d b c : Q) :
    Q.Eqv (a * d + b * c) (((a) * (d)) + ((b) * (c))) := by pring

theorem cq_mul_alg (a b c d : Q) : Eqv (cq (a * c + -(b * d)) (a * d + b * c)) (cq a b * cq c d) :=
  ⟨RE.eqv []
      (e1 := (.const (a * c + -(b * d))))
      (e2 := (.add (.mul (.const a) (.const c)) (.neg (.mul (.const b) (.const d)))))
      fun v => pq_re3 a c b d,
    RE.eqv []
      (e1 := (.const (a * d + b * c)))
      (e2 := (.add (.mul (.const a) (.const d)) (.mul (.const b) (.const c))))
      fun v => pq_re4 a d b c⟩

theorem pq_re5 (a : Q) :
    Q.Eqv (-a) (-(a)) := by pring

theorem pq_re6 (b : Q) :
    Q.Eqv (-b) (-(b)) := by pring

theorem cq_neg_alg (a b : Q) : Eqv (cq (-a) (-b)) (-cq a b) :=
  ⟨RE.eqv []
      (e1 := (.const (-a)))
      (e2 := (.neg (.const a)))
      fun v => pq_re5 a,
    RE.eqv []
      (e1 := (.const (-b)))
      (e2 := (.neg (.const b)))
      fun v => pq_re6 b⟩

theorem qcAdd_spec (a b : CQ) : Eqv (cqc (qcAdd a b)) (cqc a + cqc b) :=
  eqv_trans (cq_respects (Q.normC_eqv _) (Q.normC_eqv _)) (cq_add_alg _ _ _ _)

theorem qcMul_spec (a b : CQ) : Eqv (cqc (qcMul a b)) (cqc a * cqc b) :=
  eqv_trans (cq_respects (Q.normC_eqv _) (Q.normC_eqv _)) (cq_mul_alg _ _ _ _)

theorem qcNeg_spec (a : CQ) : Eqv (cqc (qcNeg a)) (-cqc a) := cq_neg_alg _ _

theorem qcConj_spec (a : CQ) : Eqv (cqc (qcConj a)) (conj (cqc a)) :=
  ⟨R.eqv_refl _, RE.eqv [] (e1 := .const (-a.2)) (e2 := .neg (.const a.2)) fun _ => Q.eqv_refl' _⟩

theorem conj_add_mul (c u P : C) : Eqv (conj (c + u * P)) (conj c + conj u * conj P) :=
  ⟨RE.eqvQ [(c).re, (c).im, (u).re, (u).im, (P).re, (P).im]
      (e1 := (.add (.var 0) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5))))))
      (e2 := (.add (.var 0) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.neg (.var 3)) (.neg (.var 5)))))))
      (by decide +kernel),
    RE.eqvQ [(c).re, (c).im, (u).re, (u).im, (P).re, (P).im]
      (e1 := (.neg (.add (.var 1) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4))))))
      (e2 := (.add (.neg (.var 1)) (.add (.mul (.var 2) (.neg (.var 5))) (.mul (.neg (.var 3)) (.var 4)))))
      (by decide +kernel)⟩

/-! ## Polynomials -/

/-- **Horner evaluation** of `[c₀, c₁, …]`. -/
def evalP : List CQ → C → C
  | [], _ => ofR (R.ofQ 0)
  | c :: cs, u => cqc c + u * evalP cs u

def addP : List CQ → List CQ → List CQ
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => qcAdd a b :: addP p q

def scaleP (c : CQ) : List CQ → List CQ
  | [] => []
  | a :: p => qcMul c a :: scaleP c p

def mulP : List CQ → List CQ → List CQ
  | [], _ => []
  | c :: p, q => addP (scaleP c q) (qc0 :: mulP p q)

def negP : List CQ → List CQ
  | [] => []
  | a :: p => qcNeg a :: negP p

def conjP : List CQ → List CQ
  | [] => []
  | a :: p => qcConj a :: conjP p

/-- `p(−u)`: alternate signs. -/
def negArgP : List CQ → List CQ
  | [] => []
  | a :: p => a :: negP (negArgP p)

/-- **The Taylor shift**: the coefficients of `v ↦ p(u₀ + v)`. -/
def shiftP (u0 : CQ) : List CQ → List CQ
  | [] => []
  | c :: cs => addP [c] (addP (scaleP u0 (shiftP u0 cs)) (qc0 :: shiftP u0 cs))

theorem evadd_alg (a b u P Q : C) : Eqv ((a + u * P) + (b + u * Q)) ((a + b) + u * (P + Q)) :=
  ⟨RE.eqvQ [(a).re, (a).im, (b).re, (b).im, (u).re, (u).im, (P).re, (P).im, (Q).re, (Q).im]
      (e1 := (.add (.add (.var 0) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7))))) (.add (.var 2) (.add (.mul (.var 4) (.var 8)) (.neg (.mul (.var 5) (.var 9)))))))
      (e2 := (.add (.add (.var 0) (.var 2)) (.add (.mul (.var 4) (.add (.var 6) (.var 8))) (.neg (.mul (.var 5) (.add (.var 7) (.var 9)))))))
      (by decide +kernel),
    RE.eqvQ [(a).re, (a).im, (b).re, (b).im, (u).re, (u).im, (P).re, (P).im, (Q).re, (Q).im]
      (e1 := (.add (.add (.var 1) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6)))) (.add (.var 3) (.add (.mul (.var 4) (.var 9)) (.mul (.var 5) (.var 8))))))
      (e2 := (.add (.add (.var 1) (.var 3)) (.add (.mul (.var 4) (.add (.var 7) (.var 9))) (.mul (.var 5) (.add (.var 6) (.var 8))))))
      (by decide +kernel)⟩

theorem addz_alg (c : C) : Eqv (c + ofR (R.ofQ 0)) c :=
  ⟨RE.eqvQ [(c).re, (c).im]
      (e1 := (.add (.var 0) (.const 0)))
      (e2 := (.var 0))
      (by decide +kernel),
    RE.eqvQ [(c).re, (c).im]
      (e1 := (.add (.var 1) (.const 0)))
      (e2 := (.var 1))
      (by decide +kernel)⟩

theorem zadd_alg (X : C) : Eqv (ofR (R.ofQ 0) + X) X :=
  ⟨RE.eqvQ [(X).re, (X).im]
      (e1 := (.add (.const 0) (.var 0)))
      (e2 := (.var 0))
      (by decide +kernel),
    RE.eqvQ [(X).re, (X).im]
      (e1 := (.add (.const 0) (.var 1)))
      (e2 := (.var 1))
      (by decide +kernel)⟩

theorem evalP_add : ∀ (p q : List CQ) (u : C), Eqv (evalP (addP p q) u) (evalP p u + evalP q u)
  | [], q, u => eqv_symm (zadd_alg _)
  | a :: p, [], u => eqv_symm (addz_alg _)
  | a :: p, b :: q, u => eqv_trans (add_respects (qcAdd_spec a b) (mul_respects (eqv_refl u) (evalP_add p q u)))
      (eqv_symm (evadd_alg _ _ _ _ _))

theorem evsc_alg (c a u P : C) : Eqv (c * (a + u * P)) (c * a + u * (c * P)) :=
  ⟨RE.eqvQ [(c).re, (c).im, (a).re, (a).im, (u).re, (u).im, (P).re, (P).im]
      (e1 := (.add (.mul (.var 0) (.add (.var 2) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7)))))) (.neg (.mul (.var 1) (.add (.var 3) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6))))))))
      (e2 := (.add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.add (.mul (.var 4) (.add (.mul (.var 0) (.var 6)) (.neg (.mul (.var 1) (.var 7))))) (.neg (.mul (.var 5) (.add (.mul (.var 0) (.var 7)) (.mul (.var 1) (.var 6))))))))
      (by decide +kernel),
    RE.eqvQ [(c).re, (c).im, (a).re, (a).im, (u).re, (u).im, (P).re, (P).im]
      (e1 := (.add (.mul (.var 0) (.add (.var 3) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6))))) (.mul (.var 1) (.add (.var 2) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7))))))))
      (e2 := (.add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.add (.mul (.var 4) (.add (.mul (.var 0) (.var 7)) (.mul (.var 1) (.var 6)))) (.mul (.var 5) (.add (.mul (.var 0) (.var 6)) (.neg (.mul (.var 1) (.var 7))))))))
      (by decide +kernel)⟩

theorem mul_zero_alg (c : C) : Eqv (c * ofR (R.ofQ 0)) (ofR (R.ofQ 0)) :=
  eqv_trans (mul_comm' _ _) (mul_zero_r c)

theorem evalP_scale (c : CQ) : ∀ (p : List CQ) (u : C), Eqv (evalP (scaleP c p) u) (cqc c * evalP p u)
  | [], u => eqv_symm (mul_zero_alg _)
  | a :: p, u => eqv_trans (add_respects (qcMul_spec c a) (mul_respects (eqv_refl u) (evalP_scale c p u)))
      (eqv_symm (evsc_alg _ _ _ _))

theorem evalP_zcons (p : List CQ) (u : C) : Eqv (evalP (qc0 :: p) u) (u * evalP p u) :=
  zadd_alg _

theorem evmul_alg (c u P Q : C) : Eqv ((c + u * P) * Q) (c * Q + u * (P * Q)) :=
  ⟨RE.eqvQ [(c).re, (c).im, (u).re, (u).im, (P).re, (P).im, (Q).re, (Q).im]
      (e1 := (.add (.mul (.add (.var 0) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5))))) (.var 6)) (.neg (.mul (.add (.var 1) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))) (.var 7)))))
      (e2 := (.add (.add (.mul (.var 0) (.var 6)) (.neg (.mul (.var 1) (.var 7)))) (.add (.mul (.var 2) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7))))) (.neg (.mul (.var 3) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6))))))))
      (by decide +kernel),
    RE.eqvQ [(c).re, (c).im, (u).re, (u).im, (P).re, (P).im, (Q).re, (Q).im]
      (e1 := (.add (.mul (.add (.var 0) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5))))) (.var 7)) (.mul (.add (.var 1) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))) (.var 6))))
      (e2 := (.add (.add (.mul (.var 0) (.var 7)) (.mul (.var 1) (.var 6))) (.add (.mul (.var 2) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6)))) (.mul (.var 3) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7))))))))
      (by decide +kernel)⟩

theorem zero_mul_alg (Q : C) : Eqv (ofR (R.ofQ 0) * Q) (ofR (R.ofQ 0)) := mul_zero_r Q

/-- **`(pq)(u) = p(u) q(u)`.** -/
theorem evalP_mul : ∀ (p q : List CQ) (u : C), Eqv (evalP (mulP p q) u) (evalP p u * evalP q u)
  | [], q, u => eqv_symm (zero_mul_alg _)
  | c :: p, q, u => eqv_trans (evalP_add _ _ u) (eqv_trans (add_respects (evalP_scale c q u)
      (eqv_trans (evalP_zcons _ u) (mul_respects (eqv_refl u) (evalP_mul p q u)))) (eqv_symm (evmul_alg _ _ _ _)))

theorem negsum_alg (c u P : C) : Eqv ((-c) + u * (-P)) (-(c + u * P)) :=
  ⟨RE.eqvQ [(c).re, (c).im, (u).re, (u).im, (P).re, (P).im]
      (e1 := (.add (.neg (.var 0)) (.add (.mul (.var 2) (.neg (.var 4))) (.neg (.mul (.var 3) (.neg (.var 5)))))))
      (e2 := (.neg (.add (.var 0) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))))))
      (by decide +kernel),
    RE.eqvQ [(c).re, (c).im, (u).re, (u).im, (P).re, (P).im]
      (e1 := (.add (.neg (.var 1)) (.add (.mul (.var 2) (.neg (.var 5))) (.mul (.var 3) (.neg (.var 4))))))
      (e2 := (.neg (.add (.var 1) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4))))))
      (by decide +kernel)⟩

theorem evalP_neg : ∀ (p : List CQ) (u : C), Eqv (evalP (negP p) u) (-evalP p u)
  | [], _ => ⟨RE.eqv [] (e1 := .const 0) (e2 := .neg (.const 0)) fun _ => show Q.Eqv 0 (-0) by decide,
      RE.eqv [] (e1 := .const 0) (e2 := .neg (.const 0)) fun _ => show Q.Eqv 0 (-0) by decide⟩
  | a :: p, u => by
    show Eqv (cqc (qcNeg a) + u * evalP (negP p) u) (-(cqc a + u * evalP p u))
    exact eqv_trans (add_respects (qcNeg_spec a) (mul_respects (eqv_refl u) (evalP_neg p u))) (negsum_alg _ _ _)

theorem evneg_alg (c u P : C) : Eqv (c + (-u) * P) (c + u * (-P)) :=
  ⟨RE.eqvQ [(c).re, (c).im, (u).re, (u).im, (P).re, (P).im]
      (e1 := (.add (.var 0) (.add (.mul (.neg (.var 2)) (.var 4)) (.neg (.mul (.neg (.var 3)) (.var 5))))))
      (e2 := (.add (.var 0) (.add (.mul (.var 2) (.neg (.var 4))) (.neg (.mul (.var 3) (.neg (.var 5)))))))
      (by decide +kernel),
    RE.eqvQ [(c).re, (c).im, (u).re, (u).im, (P).re, (P).im]
      (e1 := (.add (.var 1) (.add (.mul (.neg (.var 2)) (.var 5)) (.mul (.neg (.var 3)) (.var 4)))))
      (e2 := (.add (.var 1) (.add (.mul (.var 2) (.neg (.var 5))) (.mul (.var 3) (.neg (.var 4))))))
      (by decide +kernel)⟩

/-- **`p(−u)`.** -/
theorem evalP_negArg : ∀ (p : List CQ) (u : C), Eqv (evalP p (-u)) (evalP (negArgP p) u)
  | [], u => eqv_refl _
  | a :: p, u => eqv_trans (add_respects (eqv_refl _) (mul_respects (eqv_refl _) (evalP_negArg p u)))
      (eqv_trans (evneg_alg _ _ _) (add_respects (eqv_refl _) (mul_respects (eqv_refl _)
        (eqv_symm (evalP_neg _ u)))))

/-- **`conj p(u) = p̄(ū)`.** -/
theorem evalP_conj : ∀ (p : List CQ) (u : C), Eqv (conj (evalP p u)) (evalP (conjP p) (conj u))
  | [], _ => ⟨R.eqv_refl _, RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun _ => show Q.Eqv (-0) 0 by decide⟩
  | a :: p, u => eqv_trans (conj_add_mul _ _ _) (add_respects (eqv_symm (qcConj_spec a))
      (mul_respects (eqv_refl _) (evalP_conj p u)))

theorem evsh_alg (c U v E : C) : Eqv (c + (U * E + (ofR (R.ofQ 0) + v * E))) (c + (U + v) * E) :=
  ⟨RE.eqvQ [(c).re, (c).im, (U).re, (U).im, (v).re, (v).im, (E).re, (E).im]
      (e1 := (.add (.var 0) (.add (.add (.mul (.var 2) (.var 6)) (.neg (.mul (.var 3) (.var 7)))) (.add (.const 0) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7))))))))
      (e2 := (.add (.var 0) (.add (.mul (.add (.var 2) (.var 4)) (.var 6)) (.neg (.mul (.add (.var 3) (.var 5)) (.var 7))))))
      (by decide +kernel),
    RE.eqvQ [(c).re, (c).im, (U).re, (U).im, (v).re, (v).im, (E).re, (E).im]
      (e1 := (.add (.var 1) (.add (.add (.mul (.var 2) (.var 7)) (.mul (.var 3) (.var 6))) (.add (.const 0) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6)))))))
      (e2 := (.add (.var 1) (.add (.mul (.add (.var 2) (.var 4)) (.var 7)) (.mul (.add (.var 3) (.var 5)) (.var 6)))))
      (by decide +kernel)⟩

/-- **The Taylor shift**: `p(u₀ + v)` from the shifted coefficients. -/
theorem evalP_shift (u0 : CQ) : ∀ (p : List CQ) (v : C), Eqv (evalP (shiftP u0 p) v) (evalP p (cqc u0 + v))
  | [], v => eqv_refl _
  | c :: cs, v => by
    refine eqv_trans (evalP_add _ _ v) ?_
    refine eqv_trans (add_respects (eqv_trans (add_respects (eqv_refl _) (mul_zero_alg v)) (addz_alg _))
      (eqv_trans (evalP_add _ _ v) (add_respects (evalP_scale u0 _ v) (eqv_refl _)))) ?_
    refine eqv_trans (evsh_alg _ _ _ _) ?_
    exact add_respects (eqv_refl _) (mul_respects (eqv_refl _) (evalP_shift u0 cs v))

/-! ## Bounds on a ball -/

/-- Horner bound `B(c :: p, r) = ‖c‖ + r·B(p, r)`. -/
def bndP (r : Q) : List CQ → Q
  | [] => 0
  | c :: cs => qcNrm c + r * bndP r cs

theorem norm_cqc (c : CQ) : R.Le (n1 (cqc c)) (R.ofQ (qcNrm c)) := norm_cq c.1 c.2

/-- **`‖p(v)‖ ≤ B(p, r)`** for `‖v‖ ≤ r`. -/
theorem evalP_bound {r : Q} {v : C} (hv : R.Le (n1 v) (R.ofQ r)) :
    ∀ p : List CQ, R.Le (n1 (evalP p v)) (R.ofQ (bndP r p))
  | [] => R.le_of_eqv_of_le (R.eqv_trans (n1_ofR _) (R.abs_of_nonneg' (R.le_refl _))) (R.le_refl _)
  | c :: cs => normAddB (norm_cqc c) (normMulB hv (evalP_bound hv cs))

theorem lower_alg (c X : C) : Eqv c ((c + X) + -X) :=
  ⟨RE.eqvQ [(c).re, (c).im, (X).re, (X).im]
      (e1 := (.var 0))
      (e2 := (.add (.add (.var 0) (.var 2)) (.neg (.var 2))))
      (by decide +kernel),
    RE.eqvQ [(c).re, (c).im, (X).re, (X).im]
      (e1 := (.var 1))
      (e2 := (.add (.add (.var 1) (.var 3)) (.neg (.var 3))))
      (by decide +kernel)⟩

theorem norm_cqc_ge (c : CQ) : R.Le (R.ofQ (qcNrm c)) (n1 (cqc c)) :=
  R.le_of_eqv (RE.eqv [] (e1 := .const (qcNrm c)) (e2 := .add (.abs (.const c.1)) (.abs (.const c.2)))
    fun _ => Q.eqv_refl' _)

/-- **`‖p(v)‖ ≥ ‖c₀‖ − r·B(p', r)`** for `‖v‖ ≤ r`. -/
theorem pq_re7 (v0 B : Q) :
    Q.Eqv (((v0) + (B)) + (-(B))) (v0) := by pring

theorem evalP_lower {r : Q} {v : C} (hv : R.Le (n1 v) (R.ofQ r)) (c : CQ) (cs : List CQ) :
    R.Le (R.ofQ (qcNrm c + -(r * bndP r cs))) (n1 (evalP (c :: cs) v)) := by
  have hx := normMulB hv (evalP_bound hv cs)
  have t := R.le_trans (norm_cqc_ge c) (R.le_of_eqv_of_le (n1_respects (lower_alg (cqc c) (v * evalP cs v)))
    (R.le_trans (n1_add_le _ _) (R.add_le_add (R.le_refl _) (R.le_of_eqv_of_le (n1_neg _) hx))))
  -- `‖c‖ ≤ ‖p(v)‖ + r B` ⇒ `‖c‖ − r B ≤ ‖p(v)‖`
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (qcNrm c + -(r * bndP r cs)))
    (e2 := .add (.const (qcNrm c)) (.neg (.const (r * bndP r cs)))) fun _ => Q.eqv_refl' _))
    (R.le_trans (R.add_le_add t (R.le_refl _)) (R.le_of_eqv ?_))
  exact RE.eqv [n1 (evalP (c :: cs) v)] (e1 := .add (.add (.var 0) (.const (r * bndP r cs))) (.neg (.const (r * bndP r cs))))
    (e2 := .var 0) fun v => pq_re7 (v 0) (r * bndP r cs)

end C

end TDLean.PureReal
