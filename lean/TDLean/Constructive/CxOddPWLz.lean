/-
  TDLean.Constructive.CxOddPWLz -- **W1140: the mean-zero piecewise-linear class and `|f̂|² = z·H₅`**
  (move 16, H2 option A: Weil positivity on mean-zero test functions).

  For a knot list `K = [(x_k, a_k)]` with `Σa = Σax = 0` (`Cx.PWL`), `∫f = ½Σa_k x_k²`, and the spectral weight
  `H = |f̂|² = Σ_{k<l} a_k a_l λ⁴(S₄(iλz) + S₄(−iλz))` has `H(0) = (Σ c λ⁴)/12 = (Σa x²)²/4`. Here:
  * `Cx.rsS5` (`S₅(w) = Σ wⁿ/(n+5)!`, entire), **`Cx.rs_s4_head`**: `S₄(w) = 1/24 + w S₅(w)`;
  * `Cx.spH5` (entire, `Cx.spH5E`) and **`Cx.spH_z5`**: `H(z) = (Σ c λ⁴)(2/24) + z·H₅(z)` for every spectral list;
  * **`Cx.pwl_m4`**: `Σ_{k<l} a_k a_l (x_l − x_k)⁴ = S₀S₄ − 4S₁S₃ + 3S₂²` (`S_j = Σ a x^j`);
  * the class: `Cx.PWL.MZ f` (`Σ a x² = 0`, i.e. `∫ f = 0`), its Boolean test `Cx.pwlMZB` (`Cx.pwl_mzB`);
  * **`Cx.PWL.h5`**: for `f ∈ PWL a` with `∫f = 0`, `H(z) = z·H₅(z)` for every `z`;
  * **`Cx.odd_z5`**: `‖z⁵ H₅(z) e^{ibz}‖ ≤ K₀` on `Im z ≥ 0` when `2a ≤ b` (from `Cx.pu_z4`), and the oddness
    `Cx.spH5_odd` (`H₅(−z) = −H₅(z)`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxPWUp
import TDLean.Constructive.CxQPoly

namespace TDLean.Constructive

open Q

/-- `cering`/`pwcer` with `iring` as the closer (used only when the `QP.qcheck` normal form does not apply). -/
macro "ceringP" : tactic =>
  `(tactic| (simp only [CE.ri, RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
    mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
    show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl,
    show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl]; iring))
macro "pwcerR" : tactic => `(tactic| first | exact QP.qcheck_sound (by decide +kernel) _ | ceringP | (simp only [CE.ri, RE.ev]; done) | (simp only [CE.ri, RE.ev]; unfold Q.Eqv; decide))

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## `S₅` and `S₄(w) = 1/24 + w S₅(w)` -/

/-- The coefficients `1/(n+5)!`. -/
abbrev rsS5c : Nat → Cx := rstl rsS4c

theorem rsS5_exp : ExpCoeffs rsS5c 1 := expC_rstl rsS4_exp

/-- `S₅(w) = Σ wⁿ/(n+5)!`. -/
def rsS5 (w : Cx) : Cx := psum rsS5c 1 rsS5_exp w

/-- **`S₅` is entire.** -/
def rsS5Ent : Ent rsS5 (psum (dCoeffs rsS5c) 1 (dCoeffs_exp rsS5_exp)) := psumEnt rsS5_exp

/-- **`S₄(w) = S₄(0) + w S₅(w)`.** -/
theorem rs_s4_head (w : Cx) : Eqv (rsS4 w) (rsS4c 0 + w * rsS5 w) := rs_head rsS4_exp w

/-- `‖S₅(w)‖ ≤ Cbd 1 + 2` for `‖w‖ ≤ 1`. -/
theorem rsS5_bd {w : Cx} (hw : R.Le (norm w) (R.ofQ (mq 1))) : R.Le (norm (rsS5 w)) (R.ofQ (mq (1 * Cbd 1 + 2))) :=
  psum_norm rsS5_exp hw

/-! ## `H = (Σcλ⁴)/12 + z H₅` -/

/-- One term of `H₅`: `cλ⁴·iλ(S₅(iλz) − S₅(−iλz))`. -/
def spP5 (l c : Q) (z : Cx) : Cx :=
  spK l c * (spFr l * (rsS5 (spFr l * z + ofR (R.ofQ 0)) + ofR (R.ofQ (-1)) * rsS5 (-spFr l * z + ofR (R.ofQ 0))))

/-- One term is entire. -/
def spP5Ent (l c : Q) :=
  (Ent.cst (spK l c) (spK_bd l c)).mul ((Ent.cst (spFr l) (spFr_bd l)).mul
    ((rsS5Ent.affine (spFr l) (ofR (R.ofQ 0)) (spFr_bd l) norm_ofR0).add
      ((Ent.cst (ofR (R.ofQ (-1))) (spq_bd (-1))).mul (rsS5Ent.affine (-spFr l) (ofR (R.ofQ 0)) (bd_neg (spFr_bd l)) norm_ofR0))))

/-- **One term**: `cλ⁴(S₄(iλz) + S₄(−iλz)) = cλ⁴(2/24) + z·(cλ⁴·iλ(S₅(iλz) − S₅(−iλz)))`. -/
theorem spP_z5 (l c : Q) (z : Cx) : Eqv (spP l c z) (spK l c * (rsS4c 0 + rsS4c 0) + z * spP5 l c z) := by
  show Eqv (spK l c * (rsS4 (spFr l * z + ofR (R.ofQ 0)) + rsS4 (-spFr l * z + ofR (R.ofQ 0)))) _
  refine eqv_trans (mul_respects (eqv_refl _) (add_respects (rs_s4_head _) (rs_s4_head _))) ?_
  show Eqv _ (spK l c * (rsS4c 0 + rsS4c 0) + z * (spK l c * (cI * ofR (R.ofQ l) *
    (rsS5 (spFr l * z + ofR (R.ofQ 0)) + ofR (R.ofQ (-1)) * rsS5 (-spFr l * z + ofR (R.ofQ 0))))))
  exact CE.eqv [spK l c, rsS4c 0, ofR (R.ofQ l), z, rsS5 (spFr l * z + ofR (R.ofQ 0)), rsS5 (-spFr l * z + ofR (R.ofQ 0))]
    (e1 := .mul (.var 0) (.add (.add (.var 1) (.mul (.add (.mul (.mul .ci (.var 2)) (.var 3)) (.const 0)) (.var 4)))
      (.add (.var 1) (.mul (.add (.mul (.neg (.mul .ci (.var 2))) (.var 3)) (.const 0)) (.var 5)))))
    (e2 := .add (.mul (.var 0) (.add (.var 1) (.var 1)))
      (.mul (.var 3) (.mul (.var 0) (.mul (.mul .ci (.var 2)) (.add (.var 4) (.mul (.const (-1)) (.var 5)))))))
    (fun v => by pwcerR) (fun v => by pwcerR)

/-- **`H₅ = Σ cλ⁴·iλ(S₅(iλz) − S₅(−iλz))`.** -/
def spH5 : List (Q × Q) → Cx → Cx
  | [], _ => ofR (R.ofQ 0)
  | p :: L, z => spP5 p.1 p.2 z + spH5 L z

/-- **`H₅` is entire.** -/
def spH5E : (L : List (Q × Q)) → (F' : Cx → Cx) × Ent (spH5 L) F'
  | [] => ⟨_, Ent.cst (ofR (R.ofQ 0)) norm_ofR0⟩
  | p :: L => ⟨_, (spP5Ent p.1 p.2).add (spH5E L).2⟩

/-- `Σ c λ⁴`. -/
def spM4 : List (Q × Q) → Cx
  | [] => ofR (R.ofQ 0)
  | p :: L => spK p.1 p.2 + spM4 L

/-- **`H(z) = (Σ cλ⁴)·(2/24) + z·H₅(z)`.** -/
theorem spH_z5 : ∀ (L : List (Q × Q)) (z : Cx), Eqv (spH L z) (spM4 L * (rsS4c 0 + rsS4c 0) + z * spH5 L z)
  | [], z => CE.eqv [rsS4c 0, z] (e1 := .const 0) (e2 := .add (.mul (.const 0) (.add (.var 0) (.var 0))) (.mul (.var 1) (.const 0)))
      (fun v => by pwcerR) (fun v => by pwcerR)
  | p :: L, z => by
    show Eqv (spP p.1 p.2 z + spH L z) ((spK p.1 p.2 + spM4 L) * (rsS4c 0 + rsS4c 0) + z * (spP5 p.1 p.2 z + spH5 L z))
    refine eqv_trans (add_respects (spP_z5 p.1 p.2 z) (spH_z5 L z)) ?_
    exact CE.eqv [spK p.1 p.2, rsS4c 0, z, spP5 p.1 p.2 z, spM4 L, spH5 L z]
      (e1 := .add (.add (.mul (.var 0) (.add (.var 1) (.var 1))) (.mul (.var 2) (.var 3)))
        (.add (.mul (.var 4) (.add (.var 1) (.var 1))) (.mul (.var 2) (.var 5))))
      (e2 := .add (.mul (.add (.var 0) (.var 4)) (.add (.var 1) (.var 1))) (.mul (.var 2) (.add (.var 3) (.var 5))))
      (fun v => by pwcerR) (fun v => by pwcerR)

theorem spP5_odd (l c : Q) (z : Cx) : Eqv (spP5 l c (-z)) (-spP5 l c z) := by
  have h1 : Eqv (rsS5 (spFr l * -z + ofR (R.ofQ 0))) (rsS5 (-spFr l * z + ofR (R.ofQ 0))) := rsS5Ent.eF (sp_arg1 z _)
  have h2 : Eqv (rsS5 (-spFr l * -z + ofR (R.ofQ 0))) (rsS5 (spFr l * z + ofR (R.ofQ 0))) := rsS5Ent.eF (sp_arg2 z _)
  show Eqv (spK l c * (spFr l * (rsS5 (spFr l * -z + ofR (R.ofQ 0)) + ofR (R.ofQ (-1)) * rsS5 (-spFr l * -z + ofR (R.ofQ 0))))) _
  refine eqv_trans (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (add_respects h1 (mul_respects (eqv_refl _) h2)))) ?_
  show Eqv _ (-(spK l c * (cI * ofR (R.ofQ l) * (rsS5 (spFr l * z + ofR (R.ofQ 0)) +
    ofR (R.ofQ (-1)) * rsS5 (-spFr l * z + ofR (R.ofQ 0))))))
  exact CE.eqv [spK l c, ofR (R.ofQ l), rsS5 (spFr l * z + ofR (R.ofQ 0)), rsS5 (-spFr l * z + ofR (R.ofQ 0))]
    (e1 := .mul (.var 0) (.mul (.mul .ci (.var 1)) (.add (.var 3) (.mul (.const (-1)) (.var 2)))))
    (e2 := .neg (.mul (.var 0) (.mul (.mul .ci (.var 1)) (.add (.var 2) (.mul (.const (-1)) (.var 3))))))
    (fun v => by pwcerR) (fun v => by pwcerR)

/-- **`H₅` is odd.** -/
theorem spH5_odd : ∀ (L : List (Q × Q)) (z : Cx), Eqv (spH5 L (-z)) (-spH5 L z)
  | [], _ => CE.eqv [] (e1 := .const 0) (e2 := .neg (.const 0)) (fun v => by pwcerR) (fun v => by pwcerR)
  | p :: L, z => by
    refine eqv_trans (add_respects (spP5_odd p.1 p.2 z) (spH5_odd L z)) ?_
    exact CE.eqv [spP5 p.1 p.2 z, spH5 L z] (e1 := .add (.neg (.var 0)) (.neg (.var 1))) (e2 := .neg (.add (.var 0) (.var 1)))
      (fun v => by pwcerR) (fun v => by pwcerR)

/-! ## The fourth moment of the pair list -/

/-- `Σ a_k x_k³`. -/
def pwlS3 : List (Q × Q) → Cx
  | [] => ofR (R.ofQ 0)
  | p :: K => ofR (R.ofQ p.2) * ofR (R.ofQ p.1) * ofR (R.ofQ p.1) * ofR (R.ofQ p.1) + pwlS3 K

/-- `Σ a_k x_k⁴`. -/
def pwlS4 : List (Q × Q) → Cx
  | [] => ofR (R.ofQ 0)
  | p :: K => ofR (R.ofQ p.2) * ofR (R.ofQ p.1) * ofR (R.ofQ p.1) * ofR (R.ofQ p.1) * ofR (R.ofQ p.1) + pwlS4 K

theorem spM4_app : ∀ L1 L2 : List (Q × Q), Eqv (spM4 (L1 ++ L2)) (spM4 L1 + spM4 L2)
  | [], L2 => CE.eqv [spM4 L2] (e1 := .var 0) (e2 := .add (.const 0) (.var 0)) (fun v => by pwcerR) (fun v => by pwcerR)
  | p :: L1, L2 => by
    show Eqv (spK p.1 p.2 + spM4 (L1 ++ L2)) _
    refine eqv_trans (add_respects (eqv_refl _) (spM4_app L1 L2)) ?_
    exact CE.eqv [spK p.1 p.2, spM4 L1, spM4 L2]
      (e1 := .add (.var 0) (.add (.var 1) (.var 2))) (e2 := .add (.add (.var 0) (.var 1)) (.var 2))
      (fun v => by pwcerR) (fun v => by pwcerR)

set_option maxHeartbeats 4000000 in
/-- The fourth moment of one row. -/
theorem spM4_row (p : Q × Q) : ∀ K : List (Q × Q),
    Eqv (spM4 (K.map (fun q => (q.1 + -p.1, p.2 * q.2))))
      (ofR (R.ofQ p.2) * (pwlS4 K + -(ofR (R.ofQ (mq 4)) * ofR (R.ofQ p.1) * pwlS3 K) +
        ofR (R.ofQ (mq 6)) * ofR (R.ofQ p.1) * ofR (R.ofQ p.1) * pwlS2 K +
        -(ofR (R.ofQ (mq 4)) * ofR (R.ofQ p.1) * ofR (R.ofQ p.1) * ofR (R.ofQ p.1) * pwlS1 K) +
        ofR (R.ofQ p.1) * ofR (R.ofQ p.1) * ofR (R.ofQ p.1) * ofR (R.ofQ p.1) * pwlS0 K))
  | [] => CE.eqv [ofR (R.ofQ p.2), ofR (R.ofQ p.1)] (e1 := .const 0)
      (e2 := .mul (.var 0) (.add (.add (.add (.add (.const 0) (.neg (.mul (.mul (.const (mq 4)) (.var 1)) (.const 0))))
        (.mul (.mul (.mul (.const (mq 6)) (.var 1)) (.var 1)) (.const 0)))
        (.neg (.mul (.mul (.mul (.mul (.const (mq 4)) (.var 1)) (.var 1)) (.var 1)) (.const 0))))
        (.mul (.mul (.mul (.mul (.var 1) (.var 1)) (.var 1)) (.var 1)) (.const 0))))
      (fun v => by pwcerR) (fun v => by pwcerR)
  | q :: K => by
    show Eqv (ofR (R.ofQ (p.2 * q.2)) * (ofR (R.ofQ (q.1 + -p.1)) * ofR (R.ofQ (q.1 + -p.1)) * ofR (R.ofQ (q.1 + -p.1)) *
      ofR (R.ofQ (q.1 + -p.1))) + spM4 (K.map (fun q => (q.1 + -p.1, p.2 * q.2)))) _
    refine eqv_trans (add_respects (mul_respects (pwl_cq _ _) (mul_respects (mul_respects (mul_respects (pwl_sq _ _)
      (pwl_sq _ _)) (pwl_sq _ _)) (pwl_sq _ _))) (spM4_row p K)) ?_
    show Eqv _ (ofR (R.ofQ p.2) *
      ((ofR (R.ofQ q.2) * ofR (R.ofQ q.1) * ofR (R.ofQ q.1) * ofR (R.ofQ q.1) * ofR (R.ofQ q.1) + pwlS4 K) +
        -(ofR (R.ofQ (mq 4)) * ofR (R.ofQ p.1) * (ofR (R.ofQ q.2) * ofR (R.ofQ q.1) * ofR (R.ofQ q.1) * ofR (R.ofQ q.1) + pwlS3 K)) +
        ofR (R.ofQ (mq 6)) * ofR (R.ofQ p.1) * ofR (R.ofQ p.1) * (ofR (R.ofQ q.2) * ofR (R.ofQ q.1) * ofR (R.ofQ q.1) + pwlS2 K) +
        -(ofR (R.ofQ (mq 4)) * ofR (R.ofQ p.1) * ofR (R.ofQ p.1) * ofR (R.ofQ p.1) * (ofR (R.ofQ q.2) * ofR (R.ofQ q.1) + pwlS1 K)) +
        ofR (R.ofQ p.1) * ofR (R.ofQ p.1) * ofR (R.ofQ p.1) * ofR (R.ofQ p.1) * (ofR (R.ofQ q.2) + pwlS0 K)))
    exact CE.eqv [ofR (R.ofQ p.2), ofR (R.ofQ p.1), ofR (R.ofQ q.2), ofR (R.ofQ q.1), pwlS0 K, pwlS1 K, pwlS2 K, pwlS3 K, pwlS4 K]
      (e1 := .add (.mul (.mul (.var 0) (.var 2)) (.mul (.mul (.mul (.add (.var 3) (.neg (.var 1))) (.add (.var 3) (.neg (.var 1))))
          (.add (.var 3) (.neg (.var 1)))) (.add (.var 3) (.neg (.var 1)))))
        (.mul (.var 0) (.add (.add (.add (.add (.var 8) (.neg (.mul (.mul (.const (mq 4)) (.var 1)) (.var 7))))
          (.mul (.mul (.mul (.const (mq 6)) (.var 1)) (.var 1)) (.var 6)))
          (.neg (.mul (.mul (.mul (.mul (.const (mq 4)) (.var 1)) (.var 1)) (.var 1)) (.var 5))))
          (.mul (.mul (.mul (.mul (.var 1) (.var 1)) (.var 1)) (.var 1)) (.var 4)))))
      (e2 := .mul (.var 0) (.add (.add (.add (.add
          (.add (.mul (.mul (.mul (.mul (.var 2) (.var 3)) (.var 3)) (.var 3)) (.var 3)) (.var 8))
          (.neg (.mul (.mul (.const (mq 4)) (.var 1)) (.add (.mul (.mul (.mul (.var 2) (.var 3)) (.var 3)) (.var 3)) (.var 7)))))
          (.mul (.mul (.mul (.const (mq 6)) (.var 1)) (.var 1)) (.add (.mul (.mul (.var 2) (.var 3)) (.var 3)) (.var 6))))
          (.neg (.mul (.mul (.mul (.mul (.const (mq 4)) (.var 1)) (.var 1)) (.var 1)) (.add (.mul (.var 2) (.var 3)) (.var 5)))))
          (.mul (.mul (.mul (.mul (.var 1) (.var 1)) (.var 1)) (.var 1)) (.add (.var 2) (.var 4)))))
      (fun v => by pwcerR) (fun v => by pwcerR)

set_option maxHeartbeats 4000000 in
/-- **The fourth moment of the pair list**: `Σ_{k<l} a_k a_l (x_l − x_k)⁴ = S₀S₄ − 4S₁S₃ + 3S₂²`. -/
theorem pwl_m4 : ∀ K : List (Q × Q),
    Eqv (spM4 (pwlPr K)) (pwlS0 K * pwlS4 K + -(ofR (R.ofQ (mq 4)) * pwlS1 K * pwlS3 K) + ofR (R.ofQ (mq 3)) * pwlS2 K * pwlS2 K)
  | [] => CE.eqv [] (e1 := .const 0) (e2 := .add (.add (.mul (.const 0) (.const 0)) (.neg (.mul (.mul (.const (mq 4)) (.const 0))
      (.const 0)))) (.mul (.mul (.const (mq 3)) (.const 0)) (.const 0))) (fun v => by pwcerR) (fun v => by pwcerR)
  | p :: K => by
    show Eqv (spM4 (K.map (fun q => (q.1 + -p.1, p.2 * q.2)) ++ pwlPr K))
      ((ofR (R.ofQ p.2) + pwlS0 K) * (ofR (R.ofQ p.2) * ofR (R.ofQ p.1) * ofR (R.ofQ p.1) * ofR (R.ofQ p.1) * ofR (R.ofQ p.1) + pwlS4 K) +
        -(ofR (R.ofQ (mq 4)) * (ofR (R.ofQ p.2) * ofR (R.ofQ p.1) + pwlS1 K) *
          (ofR (R.ofQ p.2) * ofR (R.ofQ p.1) * ofR (R.ofQ p.1) * ofR (R.ofQ p.1) + pwlS3 K)) +
        ofR (R.ofQ (mq 3)) * (ofR (R.ofQ p.2) * ofR (R.ofQ p.1) * ofR (R.ofQ p.1) + pwlS2 K) *
          (ofR (R.ofQ p.2) * ofR (R.ofQ p.1) * ofR (R.ofQ p.1) + pwlS2 K))
    refine eqv_trans (spM4_app _ _) (eqv_trans (add_respects (spM4_row p K) (pwl_m4 K)) ?_)
    exact CE.eqv [ofR (R.ofQ p.2), ofR (R.ofQ p.1), pwlS0 K, pwlS1 K, pwlS2 K, pwlS3 K, pwlS4 K]
      (e1 := .add (.mul (.var 0) (.add (.add (.add (.add (.var 6) (.neg (.mul (.mul (.const (mq 4)) (.var 1)) (.var 5))))
          (.mul (.mul (.mul (.const (mq 6)) (.var 1)) (.var 1)) (.var 4)))
          (.neg (.mul (.mul (.mul (.mul (.const (mq 4)) (.var 1)) (.var 1)) (.var 1)) (.var 3))))
          (.mul (.mul (.mul (.mul (.var 1) (.var 1)) (.var 1)) (.var 1)) (.var 2))))
        (.add (.add (.mul (.var 2) (.var 6)) (.neg (.mul (.mul (.const (mq 4)) (.var 3)) (.var 5))))
          (.mul (.mul (.const (mq 3)) (.var 4)) (.var 4))))
      (e2 := .add (.add (.mul (.add (.var 0) (.var 2)) (.add (.mul (.mul (.mul (.mul (.var 0) (.var 1)) (.var 1)) (.var 1)) (.var 1)) (.var 6)))
          (.neg (.mul (.mul (.const (mq 4)) (.add (.mul (.var 0) (.var 1)) (.var 3)))
            (.add (.mul (.mul (.mul (.var 0) (.var 1)) (.var 1)) (.var 1)) (.var 5)))))
        (.mul (.mul (.const (mq 3)) (.add (.mul (.mul (.var 0) (.var 1)) (.var 1)) (.var 4)))
          (.add (.mul (.mul (.var 0) (.var 1)) (.var 1)) (.var 4))))
      (fun v => by pwcerR) (fun v => by pwcerR)

/-! ## The mean-zero class -/

/-- **`∫ f = 0`**: `Σ a_k x_k² = 0` (`∫ f = ½ Σ a_k x_k²` for `f'' = Σ a_k δ_{x_k}`). -/
abbrev PWL.MZ {a : Q} (f : PWL a) : Prop := Eqv (pwlS2 f.K) (ofR (R.ofQ 0))

/-- `Σ a_k x_k²` in `Q`. -/
def pwlS2q : List (Q × Q) → Q
  | [] => 0
  | p :: K => p.2 * p.1 * p.1 + pwlS2q K

theorem pwl_s2q : ∀ K : List (Q × Q), Eqv (pwlS2 K) (ofR (R.ofQ (pwlS2q K)))
  | [] => eqv_refl _
  | p :: K => by
    show Eqv (ofR (R.ofQ p.2) * ofR (R.ofQ p.1) * ofR (R.ofQ p.1) + pwlS2 K) (ofR (R.ofQ (p.2 * p.1 * p.1 + pwlS2q K)))
    refine eqv_trans (add_respects (eqv_refl _) (pwl_s2q K)) ?_
    exact CE.eqv [] (e1 := .add (.mul (.mul (.const p.2) (.const p.1)) (.const p.1)) (.const (pwlS2q K)))
      (e2 := .const (p.2 * p.1 * p.1 + pwlS2q K)) (fun v => by pwcerR) (fun v => by pwcerR)

/-- The Boolean test of the class. -/
def pwlMZB (K : List (Q × Q)) : Bool := decide ((pwlS2q K).num = 0)

theorem pwl_mzB {a : Q} (f : PWL a) (h : pwlMZB f.K = true) : f.MZ := by
  have h0 : (pwlS2q f.K).num = 0 := of_decide_eq_true h
  refine eqv_trans (pwl_s2q f.K) (CE.eqv [] (e1 := .const (pwlS2q f.K)) (e2 := .const 0) (fun v => ?_) (fun v => by pwcerR))
  simp only [CE.ri, RE.ev]; unfold Q.Eqv; rw [h0, Int.zero_mul, show (0 : Q).num = 0 from rfl, Int.zero_mul]

/-- **The fourth moment vanishes on the class.** -/
theorem PWL.m4 {a : Q} (f : PWL a) (hz : f.MZ) : Eqv (spM4 f.spec.L) (ofR (R.ofQ 0)) := by
  refine eqv_trans (pwl_m4 f.K) (eqv_trans (add_respects (add_respects (mul_respects f.s0 (eqv_refl _))
    (neg_respects (mul_respects (mul_respects (eqv_refl _) f.s1) (eqv_refl _)))) (mul_respects (mul_respects (eqv_refl _) hz) hz)) ?_)
  exact CE.eqv [pwlS3 f.K, pwlS4 f.K] (e1 := .add (.add (.mul (.const 0) (.var 1)) (.neg (.mul (.mul (.const (mq 4)) (.const 0)) (.var 0))))
    (.mul (.mul (.const (mq 3)) (.const 0)) (.const 0))) (e2 := .const 0) (fun v => by pwcerR) (fun v => by pwcerR)

/-- **`|f̂|² = z·H₅`** for a mean-zero `f`. -/
theorem PWL.h5 {a : Q} (f : PWL a) (hz : f.MZ) (z : Cx) : Eqv (spH f.spec.L z) (z * spH5 f.spec.L z) := by
  refine eqv_trans (spH_z5 f.spec.L z) (eqv_trans (add_respects (mul_respects (f.m4 hz) (eqv_refl _)) (eqv_refl _)) ?_)
  exact CE.eqv [rsS4c 0, z * spH5 f.spec.L z] (e1 := .add (.mul (.const 0) (.add (.var 0) (.var 0))) (.var 1)) (e2 := .var 1)
    (fun v => by pwcerR) (fun v => by pwcerR)

/-- **`‖z⁵ H₅(z) e^{ibz}‖ ≤ K₀`** on the closed upper half-plane, for mean-zero `f` and `2a ≤ b`. -/
theorem odd_z5 {a : Q} (f : PWL a) (hz : f.MZ) {b : Q} (hb : Q.Le 0 b) (hab : Q.Le (a + a) b) {z : Cx}
    (hy : R.Le (R.ofQ 0) z.im) :
    R.Le (norm (z * z * z * z * z * (spH5 f.spec.L z * exp (spFr b * z)))) (R.ofQ (mq (puK0 f.spec.L))) := by
  have hfr : ∀ q, q ∈ f.spec.L → Q.Le (Q.abs q.1) b := fun q hq => Q.le_trans (f.freq q hq) hab
  have e : Eqv (z * z * z * z * z * (spH5 f.spec.L z * exp (spFr b * z)))
      (z * z * z * z * (spH f.spec.L z * exp (spFr b * z))) := by
    refine eqv_trans ?_ (mul_respects (eqv_refl _) (mul_respects (eqv_symm (f.h5 hz z)) (eqv_refl _)))
    exact CE.eqv [z, spH5 f.spec.L z, exp (spFr b * z)]
      (e1 := .mul (.mul (.mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.mul (.var 1) (.var 2)))
      (e2 := .mul (.mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.var 0)) (.mul (.mul (.var 0) (.var 1)) (.var 2)))
      (fun v => by pwcerR) (fun v => by pwcerR)
  exact R.le_of_eqv_of_le (norm_respects e) (pu_z4 f.spec hb hfr hy)

end Cx

end TDLean.Constructive
