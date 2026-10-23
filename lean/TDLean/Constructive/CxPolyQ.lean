/-
  TDLean.Constructive.CxPolyQ -- **W282 (part a): polynomials with complex rational coefficients**, for
  the non-vanishing tiles of `ξ`.

  A polynomial is a list `[c₀, c₁, …]` of pairs of rationals, evaluated by Horner (`Cx.evalP`). The
  coefficient operations are rational and normalised (`Q.norm`), so the kernel computes them quickly:
  `+`, scaling, products (`Cx.addP`, `Cx.scaleP`, `Cx.mulP`), the **Taylor shift** `p(u₀ + v)`
  (`Cx.shiftP`), conjugation and `u ↦ −u` (`Cx.conjP`, `Cx.negArgP`), each with its evaluation lemma.
  On `‖v‖ ≤ r`: `‖p(v)‖ ≤ B(p, r)` (`Cx.evalP_bound`, Horner) and
  **`‖p(v)‖ ≥ ‖c₀‖ − r·B(p', r)`** (`Cx.evalP_lower`), which with the Taylor shift gives a lower bound
  of `|p|` on a whole ball from rational arithmetic alone.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxThetaBall

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- A complex rational. -/
abbrev CQ := Q × Q
abbrev cqc (c : CQ) : Cx := cq c.1 c.2

/-- Normalised rational operations. -/
abbrev qcAdd (a b : CQ) : CQ := (Q.norm (a.1 + b.1), Q.norm (a.2 + b.2))
abbrev qcMul (a b : CQ) : CQ := (Q.norm (a.1 * b.1 + -(a.2 * b.2)), Q.norm (a.1 * b.2 + a.2 * b.1))
abbrev qcNeg (a : CQ) : CQ := (-a.1, -a.2)
abbrev qcConj (a : CQ) : CQ := (a.1, -a.2)
abbrev qcNrm (a : CQ) : Q := Q.abs a.1 + Q.abs a.2
abbrev qc0 : CQ := (0, 0)

theorem cq_respects {a a' b b' : Q} (ha : Q.Eqv a a') (hb : Q.Eqv b b') : Eqv (cq a b) (cq a' b') :=
  ⟨R.ofQ_eqv ha, R.ofQ_eqv hb⟩

theorem cq_add_alg (a b c d : Q) : Eqv (cq (a + c) (b + d)) (cq a b + cq c d) :=
  ⟨RE.eqv []
      (e1 := (.const (a + c)))
      (e2 := (.add (.const a) (.const c)))
      fun v => by qrc,
    RE.eqv []
      (e1 := (.const (b + d)))
      (e2 := (.add (.const b) (.const d)))
      fun v => by qrc⟩

theorem cq_mul_alg (a b c d : Q) : Eqv (cq (a * c + -(b * d)) (a * d + b * c)) (cq a b * cq c d) :=
  ⟨RE.eqv []
      (e1 := (.const (a * c + -(b * d))))
      (e2 := (.add (.mul (.const a) (.const c)) (.neg (.mul (.const b) (.const d)))))
      fun v => by qrc,
    RE.eqv []
      (e1 := (.const (a * d + b * c)))
      (e2 := (.add (.mul (.const a) (.const d)) (.mul (.const b) (.const c))))
      fun v => by qrc⟩

theorem cq_neg_alg (a b : Q) : Eqv (cq (-a) (-b)) (-cq a b) :=
  ⟨RE.eqv []
      (e1 := (.const (-a)))
      (e2 := (.neg (.const a)))
      fun v => by qrc,
    RE.eqv []
      (e1 := (.const (-b)))
      (e2 := (.neg (.const b)))
      fun v => by qrc⟩

theorem qcAdd_spec (a b : CQ) : Eqv (cqc (qcAdd a b)) (cqc a + cqc b) :=
  eqv_trans (cq_respects (Q.norm_eqv _) (Q.norm_eqv _)) (cq_add_alg _ _ _ _)

theorem qcMul_spec (a b : CQ) : Eqv (cqc (qcMul a b)) (cqc a * cqc b) :=
  eqv_trans (cq_respects (Q.norm_eqv _) (Q.norm_eqv _)) (cq_mul_alg _ _ _ _)

theorem qcNeg_spec (a : CQ) : Eqv (cqc (qcNeg a)) (-cqc a) := cq_neg_alg _ _

theorem qcConj_spec (a : CQ) : Eqv (cqc (qcConj a)) (conj (cqc a)) :=
  ⟨R.eqv_refl _, RE.eqv [] (e1 := .const (-a.2)) (e2 := .neg (.const a.2)) fun _ => Q.eqv_refl _⟩

theorem conj_add_mul (c u P : Cx) : Eqv (conj (c + u * P)) (conj c + conj u * conj P) :=
  ⟨RE.eqv [(c).re, (c).im, (u).re, (u).im, (P).re, (P).im]
      (e1 := (.add (.var 0) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5))))))
      (e2 := (.add (.var 0) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.neg (.var 3)) (.neg (.var 5)))))))
      fun v => by qrc,
    RE.eqv [(c).re, (c).im, (u).re, (u).im, (P).re, (P).im]
      (e1 := (.neg (.add (.var 1) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4))))))
      (e2 := (.add (.neg (.var 1)) (.add (.mul (.var 2) (.neg (.var 5))) (.mul (.neg (.var 3)) (.var 4)))))
      fun v => by qrc⟩

/-! ## Polynomials -/

/-- **Horner evaluation** of `[c₀, c₁, …]`. -/
def evalP : List CQ → Cx → Cx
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

theorem evadd_alg (a b u P Q : Cx) : Eqv ((a + u * P) + (b + u * Q)) ((a + b) + u * (P + Q)) :=
  ⟨RE.eqv [(a).re, (a).im, (b).re, (b).im, (u).re, (u).im, (P).re, (P).im, (Q).re, (Q).im]
      (e1 := (.add (.add (.var 0) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7))))) (.add (.var 2) (.add (.mul (.var 4) (.var 8)) (.neg (.mul (.var 5) (.var 9)))))))
      (e2 := (.add (.add (.var 0) (.var 2)) (.add (.mul (.var 4) (.add (.var 6) (.var 8))) (.neg (.mul (.var 5) (.add (.var 7) (.var 9)))))))
      fun v => by qrc,
    RE.eqv [(a).re, (a).im, (b).re, (b).im, (u).re, (u).im, (P).re, (P).im, (Q).re, (Q).im]
      (e1 := (.add (.add (.var 1) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6)))) (.add (.var 3) (.add (.mul (.var 4) (.var 9)) (.mul (.var 5) (.var 8))))))
      (e2 := (.add (.add (.var 1) (.var 3)) (.add (.mul (.var 4) (.add (.var 7) (.var 9))) (.mul (.var 5) (.add (.var 6) (.var 8))))))
      fun v => by qrc⟩

theorem addz_alg (c : Cx) : Eqv (c + ofR (R.ofQ 0)) c :=
  ⟨RE.eqv [(c).re, (c).im]
      (e1 := (.add (.var 0) (.const 0)))
      (e2 := (.var 0))
      fun v => by qrc,
    RE.eqv [(c).re, (c).im]
      (e1 := (.add (.var 1) (.const 0)))
      (e2 := (.var 1))
      fun v => by qrc⟩

theorem zadd_alg (X : Cx) : Eqv (ofR (R.ofQ 0) + X) X :=
  ⟨RE.eqv [(X).re, (X).im]
      (e1 := (.add (.const 0) (.var 0)))
      (e2 := (.var 0))
      fun v => by qrc,
    RE.eqv [(X).re, (X).im]
      (e1 := (.add (.const 0) (.var 1)))
      (e2 := (.var 1))
      fun v => by qrc⟩

theorem evalP_add : ∀ (p q : List CQ) (u : Cx), Eqv (evalP (addP p q) u) (evalP p u + evalP q u)
  | [], q, u => eqv_symm (zadd_alg _)
  | a :: p, [], u => eqv_symm (addz_alg _)
  | a :: p, b :: q, u => eqv_trans (add_respects (qcAdd_spec a b) (mul_respects (eqv_refl u) (evalP_add p q u)))
      (eqv_symm (evadd_alg _ _ _ _ _))

theorem evsc_alg (c a u P : Cx) : Eqv (c * (a + u * P)) (c * a + u * (c * P)) :=
  ⟨RE.eqv [(c).re, (c).im, (a).re, (a).im, (u).re, (u).im, (P).re, (P).im]
      (e1 := (.add (.mul (.var 0) (.add (.var 2) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7)))))) (.neg (.mul (.var 1) (.add (.var 3) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6))))))))
      (e2 := (.add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.add (.mul (.var 4) (.add (.mul (.var 0) (.var 6)) (.neg (.mul (.var 1) (.var 7))))) (.neg (.mul (.var 5) (.add (.mul (.var 0) (.var 7)) (.mul (.var 1) (.var 6))))))))
      fun v => by qrc,
    RE.eqv [(c).re, (c).im, (a).re, (a).im, (u).re, (u).im, (P).re, (P).im]
      (e1 := (.add (.mul (.var 0) (.add (.var 3) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6))))) (.mul (.var 1) (.add (.var 2) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7))))))))
      (e2 := (.add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.add (.mul (.var 4) (.add (.mul (.var 0) (.var 7)) (.mul (.var 1) (.var 6)))) (.mul (.var 5) (.add (.mul (.var 0) (.var 6)) (.neg (.mul (.var 1) (.var 7))))))))
      fun v => by qrc⟩

theorem mul_zero_alg (c : Cx) : Eqv (c * ofR (R.ofQ 0)) (ofR (R.ofQ 0)) :=
  eqv_trans (mul_comm' _ _) (mul_zero_r c)

theorem evalP_scale (c : CQ) : ∀ (p : List CQ) (u : Cx), Eqv (evalP (scaleP c p) u) (cqc c * evalP p u)
  | [], u => eqv_symm (mul_zero_alg _)
  | a :: p, u => eqv_trans (add_respects (qcMul_spec c a) (mul_respects (eqv_refl u) (evalP_scale c p u)))
      (eqv_symm (evsc_alg _ _ _ _))

theorem evalP_zcons (p : List CQ) (u : Cx) : Eqv (evalP (qc0 :: p) u) (u * evalP p u) :=
  zadd_alg _

theorem evmul_alg (c u P Q : Cx) : Eqv ((c + u * P) * Q) (c * Q + u * (P * Q)) :=
  ⟨RE.eqv [(c).re, (c).im, (u).re, (u).im, (P).re, (P).im, (Q).re, (Q).im]
      (e1 := (.add (.mul (.add (.var 0) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5))))) (.var 6)) (.neg (.mul (.add (.var 1) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))) (.var 7)))))
      (e2 := (.add (.add (.mul (.var 0) (.var 6)) (.neg (.mul (.var 1) (.var 7)))) (.add (.mul (.var 2) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7))))) (.neg (.mul (.var 3) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6))))))))
      fun v => by qrc,
    RE.eqv [(c).re, (c).im, (u).re, (u).im, (P).re, (P).im, (Q).re, (Q).im]
      (e1 := (.add (.mul (.add (.var 0) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5))))) (.var 7)) (.mul (.add (.var 1) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))) (.var 6))))
      (e2 := (.add (.add (.mul (.var 0) (.var 7)) (.mul (.var 1) (.var 6))) (.add (.mul (.var 2) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6)))) (.mul (.var 3) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7))))))))
      fun v => by qrc⟩

theorem zero_mul_alg (Q : Cx) : Eqv (ofR (R.ofQ 0) * Q) (ofR (R.ofQ 0)) := mul_zero_r Q

/-- **`(pq)(u) = p(u) q(u)`.** -/
theorem evalP_mul : ∀ (p q : List CQ) (u : Cx), Eqv (evalP (mulP p q) u) (evalP p u * evalP q u)
  | [], q, u => eqv_symm (zero_mul_alg _)
  | c :: p, q, u => eqv_trans (evalP_add _ _ u) (eqv_trans (add_respects (evalP_scale c q u)
      (eqv_trans (evalP_zcons _ u) (mul_respects (eqv_refl u) (evalP_mul p q u)))) (eqv_symm (evmul_alg _ _ _ _)))

theorem negsum_alg (c u P : Cx) : Eqv ((-c) + u * (-P)) (-(c + u * P)) :=
  ⟨RE.eqv [(c).re, (c).im, (u).re, (u).im, (P).re, (P).im]
      (e1 := (.add (.neg (.var 0)) (.add (.mul (.var 2) (.neg (.var 4))) (.neg (.mul (.var 3) (.neg (.var 5)))))))
      (e2 := (.neg (.add (.var 0) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))))))
      fun v => by qrc,
    RE.eqv [(c).re, (c).im, (u).re, (u).im, (P).re, (P).im]
      (e1 := (.add (.neg (.var 1)) (.add (.mul (.var 2) (.neg (.var 5))) (.mul (.var 3) (.neg (.var 4))))))
      (e2 := (.neg (.add (.var 1) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4))))))
      fun v => by qrc⟩

theorem evalP_neg : ∀ (p : List CQ) (u : Cx), Eqv (evalP (negP p) u) (-evalP p u)
  | [], _ => ⟨RE.eqv [] (e1 := .const 0) (e2 := .neg (.const 0)) fun _ => show Q.Eqv 0 (-0) by decide,
      RE.eqv [] (e1 := .const 0) (e2 := .neg (.const 0)) fun _ => show Q.Eqv 0 (-0) by decide⟩
  | a :: p, u => by
    show Eqv (cqc (qcNeg a) + u * evalP (negP p) u) (-(cqc a + u * evalP p u))
    exact eqv_trans (add_respects (qcNeg_spec a) (mul_respects (eqv_refl u) (evalP_neg p u))) (negsum_alg _ _ _)

theorem evneg_alg (c u P : Cx) : Eqv (c + (-u) * P) (c + u * (-P)) :=
  ⟨RE.eqv [(c).re, (c).im, (u).re, (u).im, (P).re, (P).im]
      (e1 := (.add (.var 0) (.add (.mul (.neg (.var 2)) (.var 4)) (.neg (.mul (.neg (.var 3)) (.var 5))))))
      (e2 := (.add (.var 0) (.add (.mul (.var 2) (.neg (.var 4))) (.neg (.mul (.var 3) (.neg (.var 5)))))))
      fun v => by qrc,
    RE.eqv [(c).re, (c).im, (u).re, (u).im, (P).re, (P).im]
      (e1 := (.add (.var 1) (.add (.mul (.neg (.var 2)) (.var 5)) (.mul (.neg (.var 3)) (.var 4)))))
      (e2 := (.add (.var 1) (.add (.mul (.var 2) (.neg (.var 5))) (.mul (.var 3) (.neg (.var 4))))))
      fun v => by qrc⟩

/-- **`p(−u)`.** -/
theorem evalP_negArg : ∀ (p : List CQ) (u : Cx), Eqv (evalP p (-u)) (evalP (negArgP p) u)
  | [], u => eqv_refl _
  | a :: p, u => eqv_trans (add_respects (eqv_refl _) (mul_respects (eqv_refl _) (evalP_negArg p u)))
      (eqv_trans (evneg_alg _ _ _) (add_respects (eqv_refl _) (mul_respects (eqv_refl _)
        (eqv_symm (evalP_neg _ u)))))

/-- **`conj p(u) = p̄(ū)`.** -/
theorem evalP_conj : ∀ (p : List CQ) (u : Cx), Eqv (conj (evalP p u)) (evalP (conjP p) (conj u))
  | [], _ => ⟨R.eqv_refl _, RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun _ => show Q.Eqv (-0) 0 by decide⟩
  | a :: p, u => eqv_trans (conj_add_mul _ _ _) (add_respects (eqv_symm (qcConj_spec a))
      (mul_respects (eqv_refl _) (evalP_conj p u)))

theorem evsh_alg (c U v E : Cx) : Eqv (c + (U * E + (ofR (R.ofQ 0) + v * E))) (c + (U + v) * E) :=
  ⟨RE.eqv [(c).re, (c).im, (U).re, (U).im, (v).re, (v).im, (E).re, (E).im]
      (e1 := (.add (.var 0) (.add (.add (.mul (.var 2) (.var 6)) (.neg (.mul (.var 3) (.var 7)))) (.add (.const 0) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7))))))))
      (e2 := (.add (.var 0) (.add (.mul (.add (.var 2) (.var 4)) (.var 6)) (.neg (.mul (.add (.var 3) (.var 5)) (.var 7))))))
      fun v => by qrc,
    RE.eqv [(c).re, (c).im, (U).re, (U).im, (v).re, (v).im, (E).re, (E).im]
      (e1 := (.add (.var 1) (.add (.add (.mul (.var 2) (.var 7)) (.mul (.var 3) (.var 6))) (.add (.const 0) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6)))))))
      (e2 := (.add (.var 1) (.add (.mul (.add (.var 2) (.var 4)) (.var 7)) (.mul (.add (.var 3) (.var 5)) (.var 6)))))
      fun v => by qrc⟩

/-- **The Taylor shift**: `p(u₀ + v)` from the shifted coefficients. -/
theorem evalP_shift (u0 : CQ) : ∀ (p : List CQ) (v : Cx), Eqv (evalP (shiftP u0 p) v) (evalP p (cqc u0 + v))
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

theorem norm_cqc (c : CQ) : R.Le (norm (cqc c)) (R.ofQ (qcNrm c)) := norm_cq c.1 c.2

/-- **`‖p(v)‖ ≤ B(p, r)`** for `‖v‖ ≤ r`. -/
theorem evalP_bound {r : Q} {v : Cx} (hv : R.Le (norm v) (R.ofQ r)) :
    ∀ p : List CQ, R.Le (norm (evalP p v)) (R.ofQ (bndP r p))
  | [] => R.le_of_eqv_of_le (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (R.le_refl _))) (R.le_refl _)
  | c :: cs => normAddB (norm_cqc c) (normMulB hv (evalP_bound hv cs))

theorem lower_alg (c X : Cx) : Eqv c ((c + X) + -X) :=
  ⟨RE.eqv [(c).re, (c).im, (X).re, (X).im]
      (e1 := (.var 0))
      (e2 := (.add (.add (.var 0) (.var 2)) (.neg (.var 2))))
      fun v => by qrc,
    RE.eqv [(c).re, (c).im, (X).re, (X).im]
      (e1 := (.var 1))
      (e2 := (.add (.add (.var 1) (.var 3)) (.neg (.var 3))))
      fun v => by qrc⟩

theorem norm_cqc_ge (c : CQ) : R.Le (R.ofQ (qcNrm c)) (norm (cqc c)) :=
  R.le_of_eqv (RE.eqv [] (e1 := .const (qcNrm c)) (e2 := .add (.abs (.const c.1)) (.abs (.const c.2)))
    fun _ => Q.eqv_refl _)

/-- **`‖p(v)‖ ≥ ‖c₀‖ − r·B(p', r)`** for `‖v‖ ≤ r`. -/
theorem evalP_lower {r : Q} {v : Cx} (hv : R.Le (norm v) (R.ofQ r)) (c : CQ) (cs : List CQ) :
    R.Le (R.ofQ (qcNrm c + -(r * bndP r cs))) (norm (evalP (c :: cs) v)) := by
  have hx := normMulB hv (evalP_bound hv cs)
  have t := R.le_trans (norm_cqc_ge c) (R.le_of_eqv_of_le (norm_respects (lower_alg (cqc c) (v * evalP cs v)))
    (R.le_trans (norm_add_le _ _) (R.add_le_add (R.le_refl _) (R.le_of_eqv_of_le (norm_neg _) hx))))
  -- `‖c‖ ≤ ‖p(v)‖ + r B` ⇒ `‖c‖ − r B ≤ ‖p(v)‖`
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (qcNrm c + -(r * bndP r cs)))
    (e2 := .add (.const (qcNrm c)) (.neg (.const (r * bndP r cs)))) fun _ => Q.eqv_refl _))
    (R.le_trans (R.add_le_add t (R.le_refl _)) (R.le_of_eqv ?_))
  exact RE.eqv [norm (evalP (c :: cs) v)] (e1 := .add (.add (.var 0) (.const (r * bndP r cs))) (.neg (.const (r * bndP r cs))))
    (e2 := .var 0) fun v => by qrc

end Cx

end TDLean.Constructive
