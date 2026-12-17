/-
  TDLean.Constructive.CxPWLClass -- **W934: piecewise-linear test functions and their spectral weights**
  (move 11, Weil positivity for all test functions of small support).

  A continuous, compactly supported, piecewise-linear `f` with knots `x_k` and slope jumps `a_k`
  (`f'' = Σ a_k δ_{x_k}`, `Σ a_k = 0`, `Σ a_k x_k = 0`) has `z²f̂(z) = −Σ a_k e^{−i x_k z}`, so
  `z⁴|f̂|²(z) = Σ_k a_k² + Σ_{k<l} a_k a_l (e^{iλ_{kl} z} + e^{−iλ_{kl} z})` with `λ_{kl} = x_l − x_k`. Here:
  * `Cx.pwlPr K`: the pair list `(x_l − x_k, a_k a_l)` of a knot list `K = [(x_k, a_k)]`;
  * **`Cx.pwl_m2`**: `Σ c λ² = (Σa)(Σax²) − (Σax)²`, so the pair list is a `Cx.Spec` when `Σa = Σax = 0`;
  * **`Cx.pwl_z4`**: `z⁴ H(z) = E₊(z) E₋(z) − (Σa)²` with `E_± = Σ a_k e^{±iλ...}` (all `z`);
  * `Cx.PWL a`: knot lists with `Σa = Σax = 0` and knots in `[−a, a]`; `Cx.PWL.spec`, **`Cx.PWL.freq`**
    (every frequency `|λ| ≤ 2a`);
  * **`Cx.pwl_re_nonneg`**: `Re H(x) ≥ 0` for every real `x` (from `x⁴ H(x) = |E₊(x)|²` off `0`, and continuity
    at `0`, `Cx.ent_re_nonneg`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxSpecHatDiv
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

/-- `cering`, or a plain evaluation when the goal is closed by `simp`. -/
macro "pwcer" : tactic => `(tactic| first | cering | (simp only [CE.ri, RE.ev]; done) | (simp only [CE.ri, RE.ev]; unfold Q.Eqv; decide))

namespace Cx

/-! ## The pair list and its moments -/

/-- The pair list `(x_l − x_k, a_k a_l)`, `k < l`, of a knot list `[(x_k, a_k)]`. -/
def pwlPr : List (Q × Q) → List (Q × Q)
  | [] => []
  | p :: K => K.map (fun q => (q.1 + -p.1, p.2 * q.2)) ++ pwlPr K

/-- `Σ a_k`. -/
def pwlS0 : List (Q × Q) → Cx
  | [] => ofR (R.ofQ 0)
  | p :: K => ofR (R.ofQ p.2) + pwlS0 K

/-- `Σ a_k x_k`. -/
def pwlS1 : List (Q × Q) → Cx
  | [] => ofR (R.ofQ 0)
  | p :: K => ofR (R.ofQ p.2) * ofR (R.ofQ p.1) + pwlS1 K

/-- `Σ a_k x_k²`. -/
def pwlS2 : List (Q × Q) → Cx
  | [] => ofR (R.ofQ 0)
  | p :: K => ofR (R.ofQ p.2) * ofR (R.ofQ p.1) * ofR (R.ofQ p.1) + pwlS2 K

/-- `Σ a_k²`. -/
def pwlSq : List (Q × Q) → Cx
  | [] => ofR (R.ofQ 0)
  | p :: K => ofR (R.ofQ p.2) * ofR (R.ofQ p.2) + pwlSq K

theorem pwl_cq (a b : Q) : Eqv (ofR (R.ofQ (a * b))) (ofR (R.ofQ a) * ofR (R.ofQ b)) :=
  CE.eqv [] (e1 := .const (a * b)) (e2 := .mul (.const a) (.const b)) (fun v => by pwcer) (fun v => by pwcer)

theorem pwl_sq (a b : Q) : Eqv (ofR (R.ofQ (a + -b))) (ofR (R.ofQ a) + -ofR (R.ofQ b)) :=
  ⟨RE.eqv [] (e1 := .const (a + -b)) (e2 := .add (.const a) (.neg (.const b))) fun v => Q.eqv_refl _,
    RE.eqv [] (e1 := .const 0) (e2 := .add (.const 0) (.neg (.const 0))) fun v => by simp only [RE.ev]; decide⟩

theorem spM2_app : ∀ L1 L2 : List (Q × Q), Eqv (spM2 (L1 ++ L2)) (spM2 L1 + spM2 L2)
  | [], L2 => CE.eqv [spM2 L2] (e1 := .var 0) (e2 := .add (.const 0) (.var 0)) (fun v => by pwcer) (fun v => by pwcer)
  | p :: L1, L2 => by
    show Eqv (ofR (R.ofQ p.2) * ofR (R.ofQ p.1) * ofR (R.ofQ p.1) + spM2 (L1 ++ L2)) _
    refine eqv_trans (add_respects (eqv_refl _) (spM2_app L1 L2)) ?_
    exact CE.eqv [ofR (R.ofQ p.2) * ofR (R.ofQ p.1) * ofR (R.ofQ p.1), spM2 L1, spM2 L2]
      (e1 := .add (.var 0) (.add (.var 1) (.var 2))) (e2 := .add (.add (.var 0) (.var 1)) (.var 2))
      (fun v => by pwcer) (fun v => by pwcer)

theorem spM0_app : ∀ L1 L2 : List (Q × Q), Eqv (spM0 (L1 ++ L2)) (spM0 L1 + spM0 L2)
  | [], L2 => CE.eqv [spM0 L2] (e1 := .var 0) (e2 := .add (.const 0) (.var 0)) (fun v => by pwcer) (fun v => by pwcer)
  | p :: L1, L2 => by
    show Eqv (ofR (R.ofQ p.2) + spM0 (L1 ++ L2)) _
    refine eqv_trans (add_respects (eqv_refl _) (spM0_app L1 L2)) ?_
    exact CE.eqv [ofR (R.ofQ p.2), spM0 L1, spM0 L2]
      (e1 := .add (.var 0) (.add (.var 1) (.var 2))) (e2 := .add (.add (.var 0) (.var 1)) (.var 2))
      (fun v => by pwcer) (fun v => by pwcer)

theorem spXs_app (z : Cx) : ∀ L1 L2 : List (Q × Q), Eqv (spXs (L1 ++ L2) z) (spXs L1 z + spXs L2 z)
  | [], L2 => CE.eqv [spXs L2 z] (e1 := .var 0) (e2 := .add (.const 0) (.var 0)) (fun v => by pwcer) (fun v => by pwcer)
  | p :: L1, L2 => by
    show Eqv (spX p.1 p.2 z + spXs (L1 ++ L2) z) _
    refine eqv_trans (add_respects (eqv_refl _) (spXs_app z L1 L2)) ?_
    exact CE.eqv [spX p.1 p.2 z, spXs L1 z, spXs L2 z]
      (e1 := .add (.var 0) (.add (.var 1) (.var 2))) (e2 := .add (.add (.var 0) (.var 1)) (.var 2))
      (fun v => by pwcer) (fun v => by pwcer)

/-- The second moment of one row of the pair list. -/
theorem spM2_row (p : Q × Q) : ∀ K : List (Q × Q),
    Eqv (spM2 (K.map (fun q => (q.1 + -p.1, p.2 * q.2))))
      (ofR (R.ofQ p.2) * pwlS2 K + -(ofR (R.ofQ (mq 2)) * ofR (R.ofQ p.2) * ofR (R.ofQ p.1) * pwlS1 K) +
        ofR (R.ofQ p.2) * ofR (R.ofQ p.1) * ofR (R.ofQ p.1) * pwlS0 K)
  | [] => CE.eqv [ofR (R.ofQ p.2), ofR (R.ofQ p.1)] (e1 := .const 0)
      (e2 := .add (.add (.mul (.var 0) (.const 0)) (.neg (.mul (.mul (.mul (.const (mq 2)) (.var 0)) (.var 1)) (.const 0))))
        (.mul (.mul (.mul (.var 0) (.var 1)) (.var 1)) (.const 0))) (fun v => by pwcer) (fun v => by pwcer)
  | q :: K => by
    show Eqv (ofR (R.ofQ (p.2 * q.2)) * ofR (R.ofQ (q.1 + -p.1)) * ofR (R.ofQ (q.1 + -p.1)) +
      spM2 (K.map (fun q => (q.1 + -p.1, p.2 * q.2)))) _
    refine eqv_trans (add_respects (mul_respects (mul_respects (pwl_cq _ _) (pwl_sq _ _)) (pwl_sq _ _))
      (spM2_row p K)) ?_
    show Eqv _ (ofR (R.ofQ p.2) * (ofR (R.ofQ q.2) * ofR (R.ofQ q.1) * ofR (R.ofQ q.1) + pwlS2 K) +
      -(ofR (R.ofQ (mq 2)) * ofR (R.ofQ p.2) * ofR (R.ofQ p.1) * (ofR (R.ofQ q.2) * ofR (R.ofQ q.1) + pwlS1 K)) +
      ofR (R.ofQ p.2) * ofR (R.ofQ p.1) * ofR (R.ofQ p.1) * (ofR (R.ofQ q.2) + pwlS0 K))
    exact CE.eqv [ofR (R.ofQ p.2), ofR (R.ofQ p.1), ofR (R.ofQ q.2), ofR (R.ofQ q.1), pwlS0 K, pwlS1 K, pwlS2 K]
      (e1 := .add (.mul (.mul (.mul (.var 0) (.var 2)) (.add (.var 3) (.neg (.var 1)))) (.add (.var 3) (.neg (.var 1))))
        (.add (.add (.mul (.var 0) (.var 6)) (.neg (.mul (.mul (.mul (.const (mq 2)) (.var 0)) (.var 1)) (.var 5))))
          (.mul (.mul (.mul (.var 0) (.var 1)) (.var 1)) (.var 4))))
      (e2 := .add (.add (.mul (.var 0) (.add (.mul (.mul (.var 2) (.var 3)) (.var 3)) (.var 6)))
          (.neg (.mul (.mul (.mul (.const (mq 2)) (.var 0)) (.var 1)) (.add (.mul (.var 2) (.var 3)) (.var 5)))))
        (.mul (.mul (.mul (.var 0) (.var 1)) (.var 1)) (.add (.var 2) (.var 4))))
      (fun v => by pwcer) (fun v => by pwcer)

/-- **The second moment of the pair list**: `Σ_{k<l} a_k a_l (x_l − x_k)² = (Σa)(Σax²) − (Σax)²`. -/
theorem pwl_m2 : ∀ K : List (Q × Q), Eqv (spM2 (pwlPr K)) (pwlS0 K * pwlS2 K + -(pwlS1 K * pwlS1 K))
  | [] => CE.eqv [] (e1 := .const 0) (e2 := .add (.mul (.const 0) (.const 0)) (.neg (.mul (.const 0) (.const 0))))
      (fun v => by pwcer) (fun v => by pwcer)
  | p :: K => by
    show Eqv (spM2 (K.map (fun q => (q.1 + -p.1, p.2 * q.2)) ++ pwlPr K)) ((ofR (R.ofQ p.2) + pwlS0 K) *
      (ofR (R.ofQ p.2) * ofR (R.ofQ p.1) * ofR (R.ofQ p.1) + pwlS2 K) +
      -((ofR (R.ofQ p.2) * ofR (R.ofQ p.1) + pwlS1 K) * (ofR (R.ofQ p.2) * ofR (R.ofQ p.1) + pwlS1 K)))
    refine eqv_trans (spM2_app _ _) (eqv_trans (add_respects (spM2_row p K) (pwl_m2 K)) ?_)
    exact CE.eqv [ofR (R.ofQ p.2), ofR (R.ofQ p.1), pwlS0 K, pwlS1 K, pwlS2 K]
      (e1 := .add (.add (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.mul (.mul (.const (mq 2)) (.var 0)) (.var 1)) (.var 3))))
          (.mul (.mul (.mul (.var 0) (.var 1)) (.var 1)) (.var 2)))
        (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 3)))))
      (e2 := .add (.mul (.add (.var 0) (.var 2)) (.add (.mul (.mul (.var 0) (.var 1)) (.var 1)) (.var 4)))
        (.neg (.mul (.add (.mul (.var 0) (.var 1)) (.var 3)) (.add (.mul (.var 0) (.var 1)) (.var 3)))))
      (fun v => by pwcer) (fun v => by pwcer)

/-- The zeroth moment of one row. -/
theorem spM0_row (p : Q × Q) : ∀ K : List (Q × Q),
    Eqv (spM0 (K.map (fun q => (q.1 + -p.1, p.2 * q.2)))) (ofR (R.ofQ p.2) * pwlS0 K)
  | [] => CE.eqv [ofR (R.ofQ p.2)] (e1 := .const 0) (e2 := .mul (.var 0) (.const 0)) (fun v => by pwcer) (fun v => by pwcer)
  | q :: K => by
    show Eqv (ofR (R.ofQ (p.2 * q.2)) + spM0 (K.map (fun q => (q.1 + -p.1, p.2 * q.2))))
      (ofR (R.ofQ p.2) * (ofR (R.ofQ q.2) + pwlS0 K))
    refine eqv_trans (add_respects (pwl_cq _ _) (spM0_row p K)) ?_
    exact CE.eqv [ofR (R.ofQ p.2), ofR (R.ofQ q.2), pwlS0 K]
      (e1 := .add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 2))) (e2 := .mul (.var 0) (.add (.var 1) (.var 2)))
      (fun v => by pwcer) (fun v => by pwcer)

/-- **`2Σ_{k<l} a_k a_l + Σ a_k² = (Σ a_k)²`.** -/
theorem pwl_m0 : ∀ K : List (Q × Q),
    Eqv (spM0 (pwlPr K) * ofR (R.ofQ (mq 2)) + pwlSq K) (pwlS0 K * pwlS0 K)
  | [] => CE.eqv [] (e1 := .add (.mul (.const 0) (.const (mq 2))) (.const 0)) (e2 := .mul (.const 0) (.const 0))
      (fun v => by pwcer) (fun v => by pwcer)
  | p :: K => by
    show Eqv (spM0 (K.map (fun q => (q.1 + -p.1, p.2 * q.2)) ++ pwlPr K) * ofR (R.ofQ (mq 2)) +
      (ofR (R.ofQ p.2) * ofR (R.ofQ p.2) + pwlSq K)) ((ofR (R.ofQ p.2) + pwlS0 K) * (ofR (R.ofQ p.2) + pwlS0 K))
    have h := pwl_m0 K
    refine eqv_trans (add_respects (mul_respects (eqv_trans (spM0_app _ _) (add_respects (spM0_row p K) (eqv_refl _)))
      (eqv_refl _)) (eqv_refl _)) ?_
    refine eqv_trans (CE.eqv [ofR (R.ofQ p.2), pwlS0 K, spM0 (pwlPr K), pwlSq K]
      (e1 := .add (.mul (.add (.mul (.var 0) (.var 1)) (.var 2)) (.const (mq 2))) (.add (.mul (.var 0) (.var 0)) (.var 3)))
      (e2 := .add (.add (.mul (.var 0) (.var 0)) (.mul (.mul (.const (mq 2)) (.var 0)) (.var 1)))
        (.add (.mul (.var 2) (.const (mq 2))) (.var 3)))
      (fun v => by pwcer) (fun v => by pwcer)) (eqv_trans (add_respects (eqv_refl _) h) ?_)
    exact CE.eqv [ofR (R.ofQ p.2), pwlS0 K]
      (e1 := .add (.add (.mul (.var 0) (.var 0)) (.mul (.mul (.const (mq 2)) (.var 0)) (.var 1))) (.mul (.var 1) (.var 1)))
      (e2 := .mul (.add (.var 0) (.var 1)) (.add (.var 0) (.var 1)))
      (fun v => by pwcer) (fun v => by pwcer)

/-! ## The exponential side -/

/-- `E₊(z) = Σ a_k e^{i x_k z}`. -/
def pwlEp : List (Q × Q) → Cx → Cx
  | [], _ => ofR (R.ofQ 0)
  | p :: K, z => ofR (R.ofQ p.2) * exp (spFr p.1 * z) + pwlEp K z

/-- `E₋(z) = Σ a_k e^{−i x_k z}`. -/
def pwlEm : List (Q × Q) → Cx → Cx
  | [], _ => ofR (R.ofQ 0)
  | p :: K, z => ofR (R.ofQ p.2) * exp (-spFr p.1 * z) + pwlEm K z

theorem pwl_expd (a b : Q) (z : Cx) : Eqv (exp (spFr (a + -b) * z)) (exp (spFr a * z) * exp (-spFr b * z)) := by
  refine eqv_trans (exp_respects ?_) (exp_add _ _)
  refine eqv_trans (mul_respects (mul_respects (eqv_refl cI) (pwl_sq a b)) (eqv_refl z)) ?_
  exact CE.eqv [ofR (R.ofQ a), ofR (R.ofQ b), z] (e1 := .mul (.mul .ci (.add (.var 0) (.neg (.var 1)))) (.var 2))
    (e2 := .add (.mul (.mul .ci (.var 0)) (.var 2)) (.mul (.neg (.mul .ci (.var 1))) (.var 2)))
    (fun v => by pwcer) (fun v => by pwcer)

theorem pwl_expd' (a b : Q) (z : Cx) : Eqv (exp (-spFr (a + -b) * z)) (exp (-spFr a * z) * exp (spFr b * z)) := by
  refine eqv_trans (exp_respects ?_) (exp_add _ _)
  refine eqv_trans (mul_respects (neg_respects (mul_respects (eqv_refl cI) (pwl_sq a b))) (eqv_refl z)) ?_
  exact CE.eqv [ofR (R.ofQ a), ofR (R.ofQ b), z] (e1 := .mul (.neg (.mul .ci (.add (.var 0) (.neg (.var 1))))) (.var 2))
    (e2 := .add (.mul (.neg (.mul .ci (.var 0))) (.var 2)) (.mul (.mul .ci (.var 1)) (.var 2)))
    (fun v => by pwcer) (fun v => by pwcer)

theorem pwl_exppm (a : Q) (z : Cx) : Eqv (exp (spFr a * z) * exp (-spFr a * z)) (ofR (R.ofQ 1)) := by
  refine eqv_trans (eqv_symm (exp_add _ _)) (eqv_trans (exp_respects ?_) exp_zero)
  exact CE.eqv [ofR (R.ofQ a), z] (e1 := .add (.mul (.mul .ci (.var 0)) (.var 1)) (.mul (.neg (.mul .ci (.var 0))) (.var 1)))
    (e2 := .const 0) (fun v => by pwcer) (fun v => by pwcer)

/-- The exponential side of one row of the pair list. -/
theorem spXs_row (p : Q × Q) (z : Cx) : ∀ K : List (Q × Q),
    Eqv (spXs (K.map (fun q => (q.1 + -p.1, p.2 * q.2))) z)
      (ofR (R.ofQ p.2) * exp (-spFr p.1 * z) * pwlEp K z + ofR (R.ofQ p.2) * exp (spFr p.1 * z) * pwlEm K z)
  | [] => CE.eqv [ofR (R.ofQ p.2), exp (-spFr p.1 * z), exp (spFr p.1 * z)] (e1 := .const 0)
      (e2 := .add (.mul (.mul (.var 0) (.var 1)) (.const 0)) (.mul (.mul (.var 0) (.var 2)) (.const 0)))
      (fun v => by pwcer) (fun v => by pwcer)
  | q :: K => by
    show Eqv (ofR (R.ofQ (p.2 * q.2)) * (exp (spFr (q.1 + -p.1) * z) + exp (-spFr (q.1 + -p.1) * z)) +
      spXs (K.map (fun q => (q.1 + -p.1, p.2 * q.2))) z)
      (ofR (R.ofQ p.2) * exp (-spFr p.1 * z) * (ofR (R.ofQ q.2) * exp (spFr q.1 * z) + pwlEp K z) +
        ofR (R.ofQ p.2) * exp (spFr p.1 * z) * (ofR (R.ofQ q.2) * exp (-spFr q.1 * z) + pwlEm K z))
    refine eqv_trans (add_respects (mul_respects (pwl_cq _ _) (add_respects (pwl_expd _ _ z) (pwl_expd' _ _ z)))
      (spXs_row p z K)) ?_
    exact CE.eqv [ofR (R.ofQ p.2), ofR (R.ofQ q.2), exp (spFr q.1 * z), exp (-spFr p.1 * z), exp (-spFr q.1 * z),
        exp (spFr p.1 * z), pwlEp K z, pwlEm K z]
      (e1 := .add (.mul (.mul (.var 0) (.var 1)) (.add (.mul (.var 2) (.var 3)) (.mul (.var 4) (.var 5))))
        (.add (.mul (.mul (.var 0) (.var 3)) (.var 6)) (.mul (.mul (.var 0) (.var 5)) (.var 7))))
      (e2 := .add (.mul (.mul (.var 0) (.var 3)) (.add (.mul (.var 1) (.var 2)) (.var 6)))
        (.mul (.mul (.var 0) (.var 5)) (.add (.mul (.var 1) (.var 4)) (.var 7))))
      (fun v => by pwcer) (fun v => by pwcer)

/-- **`Σ_{k<l} a_k a_l (e^{iλz} + e^{−iλz}) + Σ a_k² = E₊(z) E₋(z)`.** -/
theorem pwl_xs (z : Cx) : ∀ K : List (Q × Q), Eqv (spXs (pwlPr K) z + pwlSq K) (pwlEp K z * pwlEm K z)
  | [] => CE.eqv [] (e1 := .add (.const 0) (.const 0)) (e2 := .mul (.const 0) (.const 0))
      (fun v => by pwcer) (fun v => by pwcer)
  | p :: K => by
    show Eqv (spXs (K.map (fun q => (q.1 + -p.1, p.2 * q.2)) ++ pwlPr K) z + (ofR (R.ofQ p.2) * ofR (R.ofQ p.2) + pwlSq K))
      ((ofR (R.ofQ p.2) * exp (spFr p.1 * z) + pwlEp K z) * (ofR (R.ofQ p.2) * exp (-spFr p.1 * z) + pwlEm K z))
    refine eqv_trans (add_respects (eqv_trans (spXs_app z _ _) (add_respects (spXs_row p z K) (eqv_refl _))) (eqv_refl _)) ?_
    refine eqv_trans (CE.eqv [ofR (R.ofQ p.2), exp (spFr p.1 * z), exp (-spFr p.1 * z), pwlEp K z, pwlEm K z,
        spXs (pwlPr K) z, pwlSq K]
      (e1 := .add (.add (.add (.mul (.mul (.var 0) (.var 2)) (.var 3)) (.mul (.mul (.var 0) (.var 1)) (.var 4))) (.var 5))
        (.add (.mul (.var 0) (.var 0)) (.var 6)))
      (e2 := .add (.add (.add (.mul (.mul (.var 0) (.var 0)) (.const 1)) (.mul (.mul (.var 0) (.var 1)) (.var 4)))
        (.mul (.mul (.var 0) (.var 2)) (.var 3))) (.add (.var 5) (.var 6)))
      (fun v => by pwcer) (fun v => by pwcer)) ?_
    refine eqv_trans (add_respects (add_respects (add_respects (mul_respects (eqv_refl _) (eqv_symm (pwl_exppm p.1 z)))
      (eqv_refl _)) (eqv_refl _)) (pwl_xs z K)) ?_
    exact CE.eqv [ofR (R.ofQ p.2), exp (spFr p.1 * z), exp (-spFr p.1 * z), pwlEp K z, pwlEm K z]
      (e1 := .add (.add (.add (.mul (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 2))) (.mul (.mul (.var 0) (.var 1)) (.var 4)))
        (.mul (.mul (.var 0) (.var 2)) (.var 3))) (.mul (.var 3) (.var 4)))
      (e2 := .mul (.add (.mul (.var 0) (.var 1)) (.var 3)) (.add (.mul (.var 0) (.var 2)) (.var 4)))
      (fun v => by pwcer) (fun v => by pwcer)

/-- **`z⁴ H(z) = E₊(z)E₋(z) − (Σa)² + z²((Σa)(Σax²) − (Σax)²)`** for the pair list of any knot list. -/
theorem pwl_z4 (K : List (Q × Q)) (z : Cx) :
    Eqv (z * z * z * z * spH (pwlPr K) z)
      (pwlEp K z * pwlEm K z + -(pwlS0 K * pwlS0 K) + z * z * (pwlS0 K * pwlS2 K + -(pwlS1 K * pwlS1 K))) := by
  refine eqv_trans (spH_closed _ z) (eqv_trans (add_respects (eqv_refl _) (mul_respects (eqv_refl _) (pwl_m2 K))) ?_)
  refine eqv_trans (CE.eqv [spXs (pwlPr K) z, pwlSq K, spM0 (pwlPr K), z * z * (pwlS0 K * pwlS2 K + -(pwlS1 K * pwlS1 K))]
    (e1 := .add (.add (.var 0) (.neg (.mul (.var 2) (.const (mq 2))))) (.var 3))
    (e2 := .add (.add (.add (.var 0) (.var 1)) (.neg (.add (.mul (.var 2) (.const (mq 2))) (.var 1)))) (.var 3))
    (fun v => by pwcer) (fun v => by pwcer)) ?_
  exact add_respects (add_respects (pwl_xs z K) (neg_respects (pwl_m0 K))) (eqv_refl _)

/-! ## The class -/

/-- **A piecewise-linear test function supported in `[−a, a]`**: knots `x_k` with slope jumps `a_k`,
`Σ a_k = 0`, `Σ a_k x_k = 0` (so `f` vanishes outside its knots), `|x_k| ≤ a`. -/
structure PWL (a : Q) where
  K : List (Q × Q)
  s0 : Eqv (pwlS0 K) (ofR (R.ofQ 0))
  s1 : Eqv (pwlS1 K) (ofR (R.ofQ 0))
  sup : ∀ p, p ∈ K → Q.Le (Q.abs p.1) a

theorem pwl_m2_zero {a : Q} (f : PWL a) : Eqv (spM2 (pwlPr f.K)) (ofR (R.ofQ 0)) := by
  refine eqv_trans (pwl_m2 f.K) (eqv_trans (add_respects (mul_respects f.s0 (eqv_refl _))
    (neg_respects (mul_respects f.s1 f.s1))) ?_)
  exact CE.eqv [pwlS2 f.K] (e1 := .add (.mul (.const 0) (.var 0)) (.neg (.mul (.const 0) (.const 0)))) (e2 := .const 0)
    (fun v => by pwcer) (fun v => by pwcer)

/-- **The spectral weight `|f̂|²` of a piecewise-linear `f`.** -/
def PWL.spec {a : Q} (f : PWL a) : Spec := ⟨pwlPr f.K, pwl_m2_zero f⟩

/-- **`z⁴ |f̂|²(z) = E₊(z)E₋(z)`** for every `z`. -/
theorem PWL.z4 {a : Q} (f : PWL a) (z : Cx) :
    Eqv (z * z * z * z * spH f.spec.L z) (pwlEp f.K z * pwlEm f.K z) := by
  refine eqv_trans (pwl_z4 f.K z) ?_
  refine eqv_trans (add_respects (add_respects (eqv_refl _) (neg_respects (mul_respects f.s0 f.s0)))
    (mul_respects (eqv_refl _) (add_respects (mul_respects f.s0 (eqv_refl _)) (neg_respects (mul_respects f.s1 f.s1))))) ?_
  exact CE.eqv [pwlEp f.K z * pwlEm f.K z, z, pwlS2 f.K]
    (e1 := .add (.add (.var 0) (.neg (.mul (.const 0) (.const 0))))
      (.mul (.mul (.var 1) (.var 1)) (.add (.mul (.const 0) (.var 2)) (.neg (.mul (.const 0) (.const 0))))))
    (e2 := .var 0) (fun v => by pwcer) (fun v => by pwcer)

/-- Frequencies of the pair list of a knot list in `[−a, a]` lie in `[−2a, 2a]`. -/
theorem pwl_freq (a : Q) : ∀ K : List (Q × Q), (∀ p, p ∈ K → Q.Le (Q.abs p.1) a) →
    ∀ q, q ∈ pwlPr K → Q.Le (Q.abs q.1) (a + a)
  | [], _, q, hq => absurd hq (List.not_mem_nil)
  | p :: K, h, q, hq => by
    rcases List.mem_append.1 hq with h1 | h2
    · obtain ⟨r, hr, e⟩ := List.mem_map.1 h1
      rw [← e]
      exact Q.le_trans (Q.abs_add_le _ _) (Q.add_le_add (h r (List.Mem.tail _ hr))
        (Q.le_trans (Q.le_of_eqv (Q.abs_neg _)) (h p (List.Mem.head _))))
    · exact pwl_freq a K (fun r hr => h r (List.Mem.tail _ hr)) q h2

/-- **Every frequency of `|f̂|²` is at most `2a` in size.** -/
theorem PWL.freq {a : Q} (f : PWL a) : ∀ q, q ∈ f.spec.L → Q.Le (Q.abs q.1) (a + a) :=
  pwl_freq a f.K f.sup


theorem pwl_nsq (z : Cx) : R.Le (R.ofQ 0) (normSq z) :=
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .add (.const 0) (.const 0)) fun _ => by
    show Q.Eqv 0 (0 + 0); decide)) (R.add_le_add (R.mul_self_nonneg _) (R.mul_self_nonneg _))

/-! ## Nonnegativity on the real line -/

theorem pwl_conj_exp (w : Cx) : Eqv (conj (exp w)) (exp (conj w)) :=
  ⟨R.mul_respects (R.eqv_refl _) (R.eqv_symm (R.cos_neg _)),
   R.eqv_trans (R.eqv_symm (RE.eqv [R.exp w.re, R.sin w.im] (e1 := .mul (.var 0) (.neg (.var 1)))
      (e2 := .neg (.mul (.var 0) (.var 1))) fun _ => by qrc))
    (R.mul_respects (R.eqv_refl _) (R.eqv_symm (R.sin_neg _)))⟩

theorem pwl_conj_ofR (t : R) : Eqv (conj (ofR t)) (ofR t) :=
  ⟨R.eqv_refl _, RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun v => by simp only [RE.ev]; decide⟩

theorem pwl_argc (x : Q) (t : R) : Eqv (-spFr x * ofR t) (conj (spFr x * ofR t)) := by
  refine eqv_symm (eqv_trans (CE.eqv [ofR t] (e1 := .conj (.mul (.mul .ci (.const x)) (.var 0)))
    (e2 := .mul (.conj (.mul .ci (.const x))) (.conj (.var 0))) (fun v => by pwcer) (fun v => by pwcer)) ?_)
  refine mul_respects ?_ (pwl_conj_ofR t)
  exact ⟨RE.eqv [] (e1 := .add (.mul (.const 0) (.const x)) (.neg (.mul (.const 1) (.const 0))))
    (e2 := .neg (.add (.mul (.const 0) (.const x)) (.neg (.mul (.const 1) (.const 0))))) fun v => by qrc, R.eqv_refl _⟩

/-- **On the real line `E₋ = conj E₊`.** -/
theorem pwl_em_conj (t : R) : ∀ K : List (Q × Q), Eqv (pwlEm K (ofR t)) (conj (pwlEp K (ofR t)))
  | [] => CE.eqv [] (e1 := .const 0) (e2 := .conj (.const 0)) (fun v => by pwcer) (fun v => by pwcer)
  | p :: K => by
    show Eqv (ofR (R.ofQ p.2) * exp (-spFr p.1 * ofR t) + pwlEm K (ofR t))
      (conj (ofR (R.ofQ p.2) * exp (spFr p.1 * ofR t) + pwlEp K (ofR t)))
    refine eqv_trans (add_respects (mul_respects (eqv_refl _) (eqv_trans (exp_respects (pwl_argc p.1 t))
      (eqv_symm (pwl_conj_exp _)))) (pwl_em_conj t K)) ?_
    exact CE.eqv [exp (spFr p.1 * ofR t), pwlEp K (ofR t)]
      (e1 := .add (.mul (.const p.2) (.conj (.var 0))) (.conj (.var 1)))
      (e2 := .conj (.add (.mul (.const p.2) (.var 0)) (.var 1))) (fun v => by pwcer) (fun v => by pwcer)

/-- **`x⁴ · Re |f̂|²(x) = |E₊(x)|²`** on the real line. -/
theorem PWL.re_x4 {a : Q} (f : PWL a) (t : R) :
    R.Eqv ((t * t * t * t) * (spH f.spec.L (ofR t)).re) (normSq (pwlEp f.K (ofR t))) := by
  have h := eqv_trans (f.z4 (ofR t)) (eqv_trans (mul_respects (eqv_refl _) (pwl_em_conj t f.K)) (mul_conj _))
  refine R.eqv_trans ?_ h.1
  exact RE.eqv [t, (spH f.spec.L (ofR t)).re, (spH f.spec.L (ofR t)).im]
    (e1 := .mul (.mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.var 0)) (.var 1))
    (e2 := (.add (.mul (.add (.mul (.add (.mul (.add (.mul (.var 0) (.var 0)) (.neg (.mul (.const 0) (.const 0)))) (.var 0)) (.neg (.mul (.add (.mul (.var 0) (.const 0)) (.mul (.const 0) (.var 0))) (.const 0)))) (.var 0)) (.neg (.mul (.add (.mul (.add (.mul (.var 0) (.var 0)) (.neg (.mul (.const 0) (.const 0)))) (.const 0)) (.mul (.add (.mul (.var 0) (.const 0)) (.mul (.const 0) (.var 0))) (.var 0))) (.const 0)))) (.var 1)) (.neg (.mul (.add (.mul (.add (.mul (.add (.mul (.var 0) (.var 0)) (.neg (.mul (.const 0) (.const 0)))) (.var 0)) (.neg (.mul (.add (.mul (.var 0) (.const 0)) (.mul (.const 0) (.var 0))) (.const 0)))) (.const 0)) (.mul (.add (.mul (.add (.mul (.var 0) (.var 0)) (.neg (.mul (.const 0) (.const 0)))) (.const 0)) (.mul (.add (.mul (.var 0) (.const 0)) (.mul (.const 0) (.var 0))) (.var 0))) (.var 0))) (.var 2))))) fun v => by qrc

theorem pwl_sq_ge {t : R} {j : Nat} (h : R.Le (R.ofQ (invSucc j)) (R.abs t)) :
    R.Le (R.ofQ (invSucc j * invSucc j)) (t * t) := by
  have i0 := R.ofQ_le (invSucc_nonneg j)
  have a := rmul_le2 h h (R.abs_nonneg t) i0
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc j * invSucc j))
    (e2 := .mul (.const (invSucc j)) (.const (invSucc j))) fun v => Q.eqv_refl _)) (R.le_trans a (R.le_of_eqv ?_))
  exact R.eqv_trans (R.eqv_symm (R.abs_mul_eqv t t)) (R.abs_of_nonneg (R.mul_self_nonneg t))

/-- **Off `0`, `Re |f̂|²(x) ≥ 0`.** -/
theorem PWL.re_off {a : Q} (f : PWL a) {t : R} {j : Nat} (h : R.Le (R.ofQ (invSucc j)) (R.abs t)) :
    R.Le (R.ofQ 0) (spH f.spec.L (ofR t)).re := by
  have s2 := pwl_sq_ge h
  have i2 : Q.Le 0 (invSucc j * invSucc j) := Q.mul_nonneg (invSucc_nonneg j) (invSucc_nonneg j)
  have s4 := rmul_le2 s2 s2 (R.mul_self_nonneg t) (R.ofQ_le i2)
  have q1 : Q.Le (invSucc ((j + 1) * (j + 1))) (invSucc j * invSucc j) := invSucc_mul_ge j j
  have q2 : Q.Le (invSucc (((j + 1) * (j + 1) + 1) * ((j + 1) * (j + 1) + 1)))
      (invSucc ((j + 1) * (j + 1)) * invSucc ((j + 1) * (j + 1))) := invSucc_mul_ge _ _
  have q3 : Q.Le (invSucc ((j + 1) * (j + 1)) * invSucc ((j + 1) * (j + 1))) ((invSucc j * invSucc j) * (invSucc j * invSucc j)) :=
    Q.mul_le_mul (invSucc_nonneg _) q1 (invSucc_nonneg _) q1
  have w4 : R.Le (R.ofQ (invSucc (((j + 1) * (j + 1) + 1) * ((j + 1) * (j + 1) + 1)))) (t * t * t * t) := by
    refine R.le_trans (R.ofQ_le (Q.le_trans q2 q3)) (R.le_trans (R.le_of_eqv (RE.eqv []
      (e1 := .const (invSucc j * invSucc j * (invSucc j * invSucc j)))
      (e2 := .mul (.const (invSucc j * invSucc j)) (.const (invSucc j * invSucc j))) fun v => Q.eqv_refl _)) (R.le_trans s4 ?_))
    exact R.le_of_eqv (RE.eqv [t] (e1 := .mul (.mul (.var 0) (.var 0)) (.mul (.var 0) (.var 0)))
      (e2 := .mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.var 0)) fun v => by qrc)
  have pb := R.posBound_of_ge _ w4
  refine R.nonneg_of_mul_pos pb (R.le_trans (pwl_nsq (pwlEp f.K (ofR t))) (R.le_of_eqv ?_))
  exact R.eqv_trans (R.eqv_symm (f.re_x4 t)) (RE.eqv [t * t * t * t, (spH f.spec.L (ofR t)).re]
    (e1 := .mul (.var 0) (.var 1)) (e2 := .mul (.var 1) (.var 0)) fun v => by qrc)


/-! ## Continuity at `0` -/

theorem pwl_q3 (M : Nat) : Q.Eqv (invSucc (4 * M + 3) + invSucc (8 * M + 7) + invSucc (8 * M + 7)) (invSucc (2 * M + 1)) := by
  unfold Q.Eqv invSucc; simp only [add_num, add_den, Int.natCast_mul]; push_cast; iring

/-- The step: `Re F(t) ≥ Re F(t') − 1/(k+1)` for nearby points in a disk. -/
theorem pwl_re_step {F F' : Cx → Cx} (E : Ent F F') (k : Nat) {z w : Cx} (hz : Ball 2 z) (hw : Ball 2 w)
    (hzw : R.Le (norm (z + -w)) (R.ofQ (invSucc (E.ωu 2 k)))) (h0 : R.Le (R.ofQ 0) (F w).re) :
    R.Le (R.ofQ 0) ((F z).re + R.ofQ (invSucc k)) := by
  have u := E.uc 2 k z w hz hw hzw
  have r : R.Le (-(F z + -F w).re) (R.ofQ (invSucc k)) :=
    R.le_trans (R.le_trans (R.le_abs_self' _) (R.le_of_eqv (R.abs_neg_eqv _))) (R.le_trans (abs_re_le _) u)
  -- `(F w).re ≤ (F z).re + 1/(k+1)`
  have r2 : R.Le (F w).re ((F z).re + R.ofQ (invSucc k)) := by
    refine R.le_trans (R.le_of_eqv (RE.eqv [(F z).re, (F w).re] (e1 := .var 1)
      (e2 := .add (.var 0) (.neg (.add (.var 0) (.neg (.var 1))))) fun v => by qrc)) (R.add_le_add (R.le_refl _) r)
  exact R.le_trans h0 r2

/-- **An entire function whose real part is `≥ 0` on the real line away from `0` has `Re ≥ 0` on the whole real
line.** -/
theorem pwl_ent_nn {F F' : Cx → Cx} (E : Ent F F')
    (h : ∀ (t : R) (j : Nat), R.Le (R.ofQ (invSucc j)) (R.abs t) → R.Le (R.ofQ 0) (F (ofR t)).re) (t : R) :
    R.Le (R.ofQ 0) (F (ofR t)).re := by
  refine R.le_of_le_add_small (c := 1) fun k => ?_
  have hc1 : R.Eqv (R.ofQ (invSucc k)) (R.ofQ (ofInt ((1 : Nat) : Int) * invSucc k)) :=
    RE.eqv [] (e1 := .const (invSucc k)) (e2 := .const (ofInt ((1 : Nat) : Int) * invSucc k)) fun v => by qrc
  refine R.le_trans ?_ (R.le_of_eqv (R.add_respects (R.eqv_refl _) hc1))
  have i0 : ∀ n, R.Le (R.ofQ 0) (R.ofQ (invSucc n)) := fun n => R.ofQ_le (invSucc_nonneg n)
  rcases shDich (R.abs t) (invSucc (4 * E.ωu 2 k + 3)) (8 * E.ωu 2 k + 7) with hs | hl
  · have ht : R.Le (R.abs t) (R.ofQ (invSucc (2 * E.ωu 2 k + 1))) := R.le_trans hs (R.ofQ_le (Q.le_of_eqv (pwl_q3 _)))
    have hh := sh_half (E.ωu 2 k)
    -- the shifted point
    have d : R.Le (R.ofQ (invSucc (E.ωu 2 k))) (R.abs (t + R.ofQ (invSucc (E.ωu 2 k))) + R.abs t) := by
      refine R.le_trans (R.le_of_eqv (R.eqv_symm (R.abs_of_nonneg (i0 _)))) (R.le_trans (R.le_of_eqv (R.abs_respects
        (RE.eqv [t] (e1 := .const (invSucc (E.ωu 2 k))) (e2 := .add (.add (.var 0) (.const (invSucc (E.ωu 2 k)))) (.neg (.var 0)))
          fun v => by qrc))) (R.le_trans (R.abs_add_le _ _) (R.add_le_add (R.le_refl _) (R.le_of_eqv (R.abs_neg_eqv t)))))
    have ht' : R.Le (R.ofQ (invSucc (2 * E.ωu 2 k + 1))) (R.abs (t + R.ofQ (invSucc (E.ωu 2 k)))) := by
      have d2 := R.le_trans (R.le_of_eqv hh) (R.le_trans d (R.add_le_add (R.le_refl _) ht))
      generalize R.abs (t + R.ofQ (invSucc (E.ωu 2 k))) = X at d2 ⊢
      generalize R.ofQ (invSucc (2 * E.ωu 2 k + 1)) = b at d2 ⊢
      have := R.add_le_add d2 (R.le_refl (-b))
      exact R.le_trans (R.le_of_eqv (RE.eqv [b] (e1 := .var 0) (e2 := .add (.add (.var 0) (.var 0)) (.neg (.var 0)))
        fun v => by qrc)) (R.le_trans this (R.le_of_eqv (RE.eqv [X, b] (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 1)))
        (e2 := .var 0) fun v => by qrc)))
    have h0 := h _ _ ht'
    have one : R.Le (R.ofQ (invSucc (2 * E.ωu 2 k + 1))) (R.ofQ (mq 1)) := R.ofQ_le (Q.le_trans (invSucc_le_one _) (by decide))
    have bz : Ball 2 (ofR t) := R.le_trans (R.le_of_eqv (norm_ofR t)) (R.le_trans ht (R.le_trans one
      (R.ofQ_le (by decide))))
    have bw : Ball 2 (ofR (t + R.ofQ (invSucc (E.ωu 2 k)))) := by
      refine R.le_trans (R.le_of_eqv (norm_ofR _)) (R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add
        (R.le_trans ht one) (R.le_trans (R.le_of_eqv (R.abs_of_nonneg (i0 _))) (R.ofQ_le (Q.le_trans (invSucc_le_one _)
          (show Q.Le 1 (mq 1) by decide))))) (R.le_of_eqv ?_)))
      exact RE.eqv [] (e1 := .add (.const (mq 1)) (.const (mq 1))) (e2 := .const (mq 2)) fun v => by simp only [RE.ev]; decide
    have dzw : R.Le (norm (ofR t + -ofR (t + R.ofQ (invSucc (E.ωu 2 k))))) (R.ofQ (invSucc (E.ωu 2 k))) := by
      have e : Eqv (ofR t + -ofR (t + R.ofQ (invSucc (E.ωu 2 k)))) (ofR (-R.ofQ (invSucc (E.ωu 2 k)))) :=
        ⟨RE.eqv [t] (e1 := .add (.var 0) (.neg (.add (.var 0) (.const (invSucc (E.ωu 2 k))))))
          (e2 := .neg (.const (invSucc (E.ωu 2 k)))) fun v => by qrc,
         RE.eqv [] (e1 := .add (.const 0) (.neg (.const 0))) (e2 := .const 0) fun v => by simp only [RE.ev]; decide⟩
      exact R.le_trans (R.le_of_eqv (R.eqv_trans (norm_respects e) (R.eqv_trans (norm_ofR _) (R.eqv_trans (R.abs_neg_eqv _)
        (R.abs_of_nonneg (i0 _)))))) (R.le_refl _)
    exact pwl_re_step E k bz bw dzw h0
  · exact R.le_trans (h t _ hl) (R.le_trans (R.le_of_eqv (RE.eqv [(F (ofR t)).re] (e1 := .var 0)
      (e2 := .add (.var 0) (.const 0)) fun v => by qrc)) (R.add_le_add (R.le_refl _) (i0 k)))

/-- **`Re |f̂|²(x) ≥ 0` for every real `x`.** -/
theorem PWL.re_nonneg {a : Q} (f : PWL a) (t : R) : R.Le (R.ofQ 0) (spH f.spec.L (ofR t)).re :=
  pwl_ent_nn (spHEnt f.spec.L) (fun _ _ h => f.re_off h) t


end Cx

end TDLean.Constructive
