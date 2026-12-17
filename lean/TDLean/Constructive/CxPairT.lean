/-
  TDLean.Constructive.CxPairT -- **D8 (Selberg): the terms of `|K|²`**.

  On the line `u = x − θ + iy`, the kernel's θ-terms are `v = c·e^{u/4}e^{−λₙeᵘ}`.  Their pair products are
  explicit exponentials in `x`:
  **`v·v̄′ = cc′e^{−(θ+θ′)/4}·e^{x/2}exp(−z eˣ)`**, `z = (α + α′)cos y + i(α − α′)sin y`, `α = e^{Lₙ − θ}`
  (`Cx.pair_prod`).  So `Re z ≥ 0` and `Im z = (α − α′)sin y`; the diagonal `α = α′` is real.
  The integration by parts of W501 holds for any weight `e^{cx}`, `0 ≤ c ≤ 1` (`Cx.ibp_bd_gen`), which covers the
  ε-weighted integrand `e^{−εx/2}·e^{x/2}exp(−zeˣ)` (`Cx.wv_eE`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxSpace
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem conj_exp (w : Cx) : Eqv (conj (exp w)) (exp (conj w)) :=
  ⟨R.mul_respects (R.eqv_refl _) (R.eqv_symm (R.cos_neg _)),
   R.eqv_trans (R.eqv_symm (RE.eqv [R.exp w.re, R.sin w.im] (e1 := .mul (.var 0) (.neg (.var 1)))
      (e2 := .neg (.mul (.var 0) (.var 1))) fun _ => by simp only [RE.ev]; qeqA))
    (R.mul_respects (R.eqv_refl _) (R.eqv_symm (R.sin_neg _)))⟩

theorem conj_exp' (a b : R) : Eqv (conj (exp ⟨a, b⟩)) (exp ⟨a, -b⟩) := conj_exp _

/-- `e^{u/4}e^{−λₙeᵘ}` on `u = r + iy` as one exponential. -/
theorem tm4_line (n : Nat) (r y : R) :
    Eqv (eq4 ⟨r, y⟩ * tmC n ⟨r, y⟩)
      (exp ⟨R.ofQ (invSucc 3) * r + -(R.exp (R.Lm n + r) * R.cos y), R.ofQ (invSucc 3) * y + -(R.exp (R.Lm n + r) * R.sin y)⟩) := by
  refine eqv_trans (eqv_symm (exp_add _ _)) (exp_respects ?_)
  have hE := R.exp_add (R.Lm n) r
  refine ⟨R.eqv_trans ?_ (R.add_respects (R.eqv_refl _) (R.neg_respects (R.mul_respects (R.eqv_symm hE) (R.eqv_refl _)))),
    R.eqv_trans ?_ (R.add_respects (R.eqv_refl _) (R.neg_respects (R.mul_respects (R.eqv_symm hE) (R.eqv_refl _))))⟩
  · exact RE.eqv [r, y, R.exp (R.Lm n), R.exp r, R.cos y, R.sin y]
      (e1 := .add (.add (.mul (.const (invSucc 3)) (.var 0)) (.neg (.mul (.const 0) (.var 1))))
        (.add (.mul (.neg (.var 2)) (.mul (.var 3) (.var 4))) (.neg (.mul (.neg (.const 0)) (.mul (.var 3) (.var 5))))))
      (e2 := .add (.mul (.const (invSucc 3)) (.var 0)) (.neg (.mul (.mul (.var 2) (.var 3)) (.var 4)))) fun _ => by
        simp only [RE.ev]; qeqA
  · exact RE.eqv [r, y, R.exp (R.Lm n), R.exp r, R.cos y, R.sin y]
      (e1 := .add (.add (.mul (.const (invSucc 3)) (.var 1)) (.mul (.const 0) (.var 0)))
        (.add (.mul (.neg (.var 2)) (.mul (.var 3) (.var 5))) (.mul (.neg (.const 0)) (.mul (.var 3) (.var 4)))))
      (e2 := .add (.mul (.const (invSucc 3)) (.var 1)) (.neg (.mul (.mul (.var 2) (.var 3)) (.var 5)))) fun _ => by
        simp only [RE.ev]; qeqA

/-- The frequency `α = e^{Lₙ − θ}`. -/
abbrev alF (n : Nat) (θ : R) : R := R.exp (R.Lm n + -θ)

/-- `z = (α + α′)cos y + i(α − α′)sin y`. -/
abbrev zPr (n n' : Nat) (θ θ' y : R) : Cx :=
  ⟨(alF n θ + alF n' θ') * R.cos y, (alF n θ + -alF n' θ') * R.sin y⟩

/-- The θ-term `c·e^{u/4}e^{−λₙeᵘ}` at `u = x − θ + iy`. -/
abbrev vTm (c θ : R) (n : Nat) (y x : R) : Cx := ofR c * (eq4 ⟨x + -θ, y⟩ * tmC n ⟨x + -θ, y⟩)

theorem exp_split3 (a b x : R) : R.Eqv (R.exp (a + (b + x))) (R.exp (a + b) * R.exp x) :=
  R.eqv_trans (R.exp_respects (RE.eqv [a, b, x] (e1 := .add (.var 0) (.add (.var 1) (.var 2)))
    (e2 := .add (.add (.var 0) (.var 1)) (.var 2)) fun _ => by simp only [RE.ev]; qeqA)) (R.exp_add _ _)

theorem ofRmul2 {a b : R} : Eqv (ofR a * ofR b) (ofR (a * b)) :=
  ⟨RE.eqv [a, b] (e1 := .add (.mul (.var 0) (.var 1)) (.neg (.mul (.const 0) (.const 0)))) (e2 := .mul (.var 0) (.var 1))
    fun _ => by simp only [RE.ev]; qeqA,
   RE.eqv [a, b] (e1 := .add (.mul (.var 0) (.const 0)) (.mul (.const 0) (.var 1))) (e2 := .const 0)
    fun _ => by simp only [RE.ev]; qeqA⟩

/-- **`v·v̄′ = cc′e^{−(θ+θ′)/4}·e^{x/2}exp(−zeˣ)`.** -/
theorem pair_prod (c c' θ θ' y x : R) (n n' : Nat) :
    Eqv (vTm c θ n y x * conj (vTm c' θ' n' y x))
      (ofR (c * c' * R.exp (-(R.ofQ (invSucc 3) * (θ + θ')))) * eE cph (-zPr n n' θ θ' y) x) := by
  -- both sides as `ofR(·) * exp(·)`
  have h1 : Eqv (vTm c θ n y x * conj (vTm c' θ' n' y x))
      (ofR (c * c') * (exp ⟨R.ofQ (invSucc 3) * (x + -θ) + -(R.exp (R.Lm n + (x + -θ)) * R.cos y),
        R.ofQ (invSucc 3) * y + -(R.exp (R.Lm n + (x + -θ)) * R.sin y)⟩ *
        exp ⟨R.ofQ (invSucc 3) * (x + -θ') + -(R.exp (R.Lm n' + (x + -θ')) * R.cos y),
          -(R.ofQ (invSucc 3) * y + -(R.exp (R.Lm n' + (x + -θ')) * R.sin y))⟩)) := by
    refine eqv_trans (mul_respects (mul_respects (eqv_refl _) (tm4_line n _ _))
      (eqv_trans (conj_mul' _ _) (mul_respects ⟨R.eqv_refl _, RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun _ => by
        simp only [RE.ev]; first | decide | (unfold Q.Eqv; decide) | qeqA⟩
        (eqv_trans (conj_resp (tm4_line n' _ _)) (conj_exp' _ _))))) ?_
    generalize exp ⟨R.ofQ (invSucc 3) * (x + -θ) + -(R.exp (R.Lm n + (x + -θ)) * R.cos y),
        R.ofQ (invSucc 3) * y + -(R.exp (R.Lm n + (x + -θ)) * R.sin y)⟩ = P
    generalize exp ⟨R.ofQ (invSucc 3) * (x + -θ') + -(R.exp (R.Lm n' + (x + -θ')) * R.cos y),
          -(R.ofQ (invSucc 3) * y + -(R.exp (R.Lm n' + (x + -θ')) * R.sin y))⟩ = P'
    exact ⟨RE.eqv [c, c', P.re, P.im, P'.re, P'.im]
        (e1 := .add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.const 0) (.var 3)))) (.add (.mul (.var 1) (.var 4)) (.neg (.mul (.const 0) (.var 5)))))
          (.neg (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.const 0) (.var 2))) (.add (.mul (.var 1) (.var 5)) (.mul (.const 0) (.var 4))))))
        (e2 := .add (.mul (.mul (.var 0) (.var 1)) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))))
          (.neg (.mul (.const 0) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))))) fun _ => by simp only [RE.ev]; qeqA,
      RE.eqv [c, c', P.re, P.im, P'.re, P'.im]
        (e1 := .add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.const 0) (.var 3)))) (.add (.mul (.var 1) (.var 5)) (.mul (.const 0) (.var 4))))
          (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.const 0) (.var 2))) (.add (.mul (.var 1) (.var 4)) (.neg (.mul (.const 0) (.var 5))))))
        (e2 := .add (.mul (.mul (.var 0) (.var 1)) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4))))
          (.mul (.const 0) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))))) fun _ => by simp only [RE.ev]; qeqA⟩
  refine eqv_trans h1 (eqv_trans (mul_respects (eqv_refl _) (eqv_symm (exp_add _ _))) ?_)
  -- the exponent
  have hR : Eqv (eE cph (-zPr n n' θ θ' y) x)
      (exp ⟨R.ofQ (invSucc 1) * x + -((alF n θ + alF n' θ') * R.cos y * R.exp x),
        -((alF n θ + -alF n' θ') * R.sin y * R.exp x)⟩) :=
    exp_respects (eqv_trans (add_respects (eqv_refl _) (mul_respects (eqv_refl _) (exp_ofR x)))
      ⟨RE.eqv [x, (alF n θ + alF n' θ') * R.cos y, (alF n θ + -alF n' θ') * R.sin y, R.exp x]
        (e1 := .add (.add (.mul (.const (invSucc 1)) (.var 0)) (.neg (.mul (.const 0) (.const 0))))
          (.add (.mul (.neg (.var 1)) (.var 3)) (.neg (.mul (.neg (.var 2)) (.const 0)))))
        (e2 := .add (.mul (.const (invSucc 1)) (.var 0)) (.neg (.mul (.var 1) (.var 3)))) fun _ => by simp only [RE.ev]; qeqA,
       RE.eqv [x, (alF n θ + alF n' θ') * R.cos y, (alF n θ + -alF n' θ') * R.sin y, R.exp x]
        (e1 := .add (.add (.mul (.const (invSucc 1)) (.const 0)) (.mul (.const 0) (.var 0)))
          (.add (.mul (.neg (.var 1)) (.const 0)) (.mul (.neg (.var 2)) (.var 3))))
        (e2 := .neg (.mul (.var 2) (.var 3))) fun _ => by simp only [RE.ev]; qeqA⟩)
  have hA : R.Eqv (R.exp (R.Lm n + (x + -θ))) (alF n θ * R.exp x) := R.eqv_trans (R.exp_respects (RE.eqv [R.Lm n, x, θ]
    (e1 := .add (.var 0) (.add (.var 1) (.neg (.var 2)))) (e2 := .add (.add (.var 0) (.neg (.var 2))) (.var 1)) fun _ => by
      simp only [RE.ev]; qeqA)) (R.exp_add _ _)
  have hA' : R.Eqv (R.exp (R.Lm n' + (x + -θ'))) (alF n' θ' * R.exp x) := R.eqv_trans (R.exp_respects (RE.eqv [R.Lm n', x, θ']
    (e1 := .add (.var 0) (.add (.var 1) (.neg (.var 2)))) (e2 := .add (.add (.var 0) (.neg (.var 2))) (.var 1)) fun _ => by
      simp only [RE.ev]; qeqA)) (R.exp_add _ _)
  refine eqv_trans ?_ (mul_respects (eqv_refl _) (eqv_symm hR))
  -- `ofR(cc′)·exp(w) = ofR(cc′e^{−(θ+θ′)/4})·exp(w + (θ+θ′)/4)`
  refine eqv_trans (mul_respects (eqv_refl _) (exp_respects (show Eqv _ (ofR (-(R.ofQ (invSucc 3) * (θ + θ'))) +
    ⟨R.ofQ (invSucc 1) * x + -((alF n θ + alF n' θ') * R.cos y * R.exp x), -((alF n θ + -alF n' θ') * R.sin y * R.exp x)⟩) from
      ⟨R.eqv_trans (R.add_respects (R.add_respects (R.eqv_refl _) (R.neg_respects (R.mul_respects hA (R.eqv_refl _))))
        (R.add_respects (R.eqv_refl _) (R.neg_respects (R.mul_respects hA' (R.eqv_refl _))))) (RE.eqv [x, θ, θ', alF n θ, alF n' θ', R.exp x, R.cos y]
          (e1 := .add (.add (.mul (.const (invSucc 3)) (.add (.var 0) (.neg (.var 1)))) (.neg (.mul (.mul (.var 3) (.var 5)) (.var 6))))
            (.add (.mul (.const (invSucc 3)) (.add (.var 0) (.neg (.var 2)))) (.neg (.mul (.mul (.var 4) (.var 5)) (.var 6)))))
          (e2 := .add (.neg (.mul (.const (invSucc 3)) (.add (.var 1) (.var 2))))
            (.add (.mul (.const (invSucc 1)) (.var 0)) (.neg (.mul (.mul (.add (.var 3) (.var 4)) (.var 6)) (.var 5))))) fun _ => by
              simp only [RE.ev]; qeqA),
       R.eqv_trans (R.add_respects (R.add_respects (R.eqv_refl _) (R.neg_respects (R.mul_respects hA (R.eqv_refl _))))
        (R.neg_respects (R.add_respects (R.eqv_refl _) (R.neg_respects (R.mul_respects hA' (R.eqv_refl _))))))
          (RE.eqv [y, alF n θ, alF n' θ', R.exp x, R.sin y]
          (e1 := .add (.add (.mul (.const (invSucc 3)) (.var 0)) (.neg (.mul (.mul (.var 1) (.var 3)) (.var 4))))
            (.neg (.add (.mul (.const (invSucc 3)) (.var 0)) (.neg (.mul (.mul (.var 2) (.var 3)) (.var 4))))))
          (e2 := .add (.const 0) (.neg (.mul (.mul (.add (.var 1) (.neg (.var 2))) (.var 4)) (.var 3)))) fun _ => by
            simp only [RE.ev]; qeqA)⟩))) ?_
  refine eqv_trans (mul_respects (eqv_refl _) (eqv_trans (exp_add _ _) (mul_respects (exp_ofR _) (eqv_refl _)))) ?_
  generalize exp ⟨R.ofQ (invSucc 1) * x + -((alF n θ + alF n' θ') * R.cos y * R.exp x), -((alF n θ + -alF n' θ') * R.sin y * R.exp x)⟩ = W
  exact eqv_trans (eqv_symm (mul_assoc _ _ _)) (mul_respects ofRmul2 (eqv_refl _))

/-! ## Integration by parts with weight `e^{qx}` -/

theorem cparam_eqv (q : Q) : Eqv (ofR (R.ofQ (q + -1)) + ofR (R.ofQ 1)) (ofR (R.ofQ q)) :=
  ⟨RE.eqv [] (e1 := .add (.const (q + -1)) (.const 1)) (e2 := .const q) fun _ => by simp only [RE.ev]; qeqA,
   RE.eqv [] (e1 := .add (.const 0) (.const 0)) (e2 := .const 0) fun _ => by
     simp only [RE.ev]; first | decide | (unfold Q.Eqv; decide) | qeqA⟩

theorem eE_cresp {c c' : Cx} (h : Eqv c c') (a : Cx) (x : R) : Eqv (eE c a x) (eE c' a x) :=
  exp_respects (add_respects (mul_respects h (eqv_refl _)) (eqv_refl _))

/-- **`z∫ₐᵇe^{qx}e^{−zeˣ} = (q−1)∫ₐᵇE − (E(b) − E(a))`**, `E = e^{(q−1)x}e^{−zeˣ}`. -/
theorem ibp_eq_gen (z : Cx) (q : Q) {M : Nat} (hM : 1 ≤ M) {a b : Q} (ha : Q.Le (Q.abs a) (mq M)) (hb : Q.Le (Q.abs b) (mq M))
    {ω0 ω1 : Nat → Nat} (h0 : UCI (eE (ofR (R.ofQ (q + -1))) (-z)) M ω0) (h1 : UCI (eE (ofR (R.ofQ q)) (-z)) M ω1) :
    Eqv (z * intI (eE (ofR (R.ofQ q)) (-z)) h1 ha hb)
      (ofR (R.ofQ (q + -1)) * intI (eE (ofR (R.ofQ (q + -1))) (-z)) h0 ha hb +
        -(eE (ofR (R.ofQ (q + -1))) (-z) (R.ofQ b) + -eE (ofR (R.ofQ (q + -1))) (-z) (R.ofQ a))) := by
  obtain ⟨ωD, hD⟩ := eE_hasDerivRM (ofR (R.ofQ (q + -1))) (-z) M
  have u0 := uci_cmul (ofR (R.ofQ (q + -1))) h0
  have u1 := uci_cmul (-z) h1
  have uS := uci_add u0 u1
  have dE : ∀ x, Eqv (eE (ofR (R.ofQ (q + -1))) (-z) x * eKdv (ofR (R.ofQ (q + -1))) (-z) (ofR x))
      (ofR (R.ofQ (q + -1)) * eE (ofR (R.ofQ (q + -1))) (-z) x + -z * eE (ofR (R.ofQ q)) (-z) x) := fun x =>
    eqv_trans (eE_deriv_gen _ _ x) (add_respects (eqv_refl _) (mul_respects (eqv_refl _) (eE_cresp (cparam_eqv q) _ x)))
  have uD : UCI (fun x => eE (ofR (R.ofQ (q + -1))) (-z) x * eKdv (ofR (R.ofQ (q + -1))) (-z) (ofR x)) M _ :=
    uci_congr uS (fun x => eqv_symm (dE x))
  have F := intI_ftc uD hD (eE_resp _ (-z)) hM ha hb
  have L : Eqv (intI _ uD ha hb) (ofR (R.ofQ (q + -1)) * intI _ h0 ha hb + -z * intI _ h1 ha hb) :=
    eqv_trans (intI_congr uD uS ha hb ha hb dE)
      (eqv_trans (intI_add u0 u1 uS ha hb) (add_respects (intI_cmul _ h0 u0 ha hb) (intI_cmul (-z) h1 u1 ha hb)))
  have e := eqv_trans (eqv_symm L) F
  generalize intI (eE (ofR (R.ofQ q)) (-z)) h1 ha hb = I1 at e ⊢
  generalize ofR (R.ofQ (q + -1)) * intI (eE (ofR (R.ofQ (q + -1))) (-z)) h0 ha hb = J at e ⊢
  generalize eE (ofR (R.ofQ (q + -1))) (-z) (R.ofQ b) + -eE (ofR (R.ofQ (q + -1))) (-z) (R.ofQ a) = D at e ⊢
  refine eqv_trans ?_ (add_respects (eqv_refl J) (neg_respects e))
  exact ⟨RE.eqv [z.re, z.im, I1.re, I1.im, J.re]
      (e1 := .add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3))))
      (e2 := .add (.var 4) (.neg (.add (.var 4) (.add (.mul (.neg (.var 0)) (.var 2)) (.neg (.mul (.neg (.var 1)) (.var 3)))))))
      fun _ => by qring,
    RE.eqv [z.re, z.im, I1.re, I1.im, J.im]
      (e1 := .add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2)))
      (e2 := .add (.var 4) (.neg (.add (.var 4) (.add (.mul (.neg (.var 0)) (.var 3)) (.mul (.neg (.var 1)) (.var 2))))))
      fun _ => by qring⟩

/-- `‖e^{(q−1)x}e^{−zeˣ}‖ ≤ 2` for `x ≥ 0`, `q ≤ 1`, `Re z ≥ 0`. -/
theorem eEq_norm {z : Cx} (hz : R.Le (R.ofQ 0) z.re) {q : Q} (hq : Q.Le q 1) {x : R} (hx : R.Le (R.ofQ 0) x) :
    R.Le (norm (eE (ofR (R.ofQ (q + -1))) (-z) x)) (R.ofQ (mq 2)) := by
  have e : Eqv (eKf (ofR (R.ofQ (q + -1))) (-z) (ofR x)) (ofR (R.ofQ (q + -1)) * ofR x + -z * ofR (R.exp x)) :=
    add_respects (eqv_refl _) (mul_respects (eqv_refl _) (exp_ofR x))
  have hre : R.Le (eKf (ofR (R.ofQ (q + -1))) (-z) (ofR x)).re (R.ofQ 0) := by
    refine R.le_trans (R.le_of_eqv e.1) ?_
    have hq1 : Q.Le 0 (1 + -q) := by
      unfold Q.Le at hq ⊢; simp only [add_num, add_den, neg_num, neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl,
        show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl] at hq ⊢; push_cast at hq ⊢; omega
    have hP : R.Le (R.ofQ 0) (R.ofQ (1 + -q) * x + z.re * R.exp x) :=
      R.add_nonneg' (R.mul_nonneg (R.ofQ_le hq1) hx) (R.mul_nonneg hz (R.exp_nonneg x))
    refine R.le_trans (R.le_of_eqv (RE.eqv [x, z.re, z.im, R.exp x]
      (e1 := .add (.add (.mul (.const (q + -1)) (.var 0)) (.neg (.mul (.const 0) (.const 0))))
        (.add (.mul (.neg (.var 1)) (.var 3)) (.neg (.mul (.neg (.var 2)) (.const 0)))))
      (e2 := .neg (.add (.mul (.const (1 + -q)) (.var 0)) (.mul (.var 1) (.var 3)))) fun _ => by simp only [RE.ev]; qeqA))
      (R.le_trans (R.neg_le_neg hP) (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun _ => by
        simp only [RE.ev]; first | decide | (unfold Q.Eqv; decide) | qeqA)))
  refine R.le_trans (norm_exp_le2 _) (R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg 2)
    (R.le_trans (R.exp_mono hre) (R.le_of_eqv R.exp_zero))) (R.le_of_eqv ?_))
  exact RE.eqv [] (e1 := .mul (.const (mq 2)) (.const 1)) (e2 := .const (mq 2)) fun _ => by
    simp only [RE.ev]; first | decide | (unfold Q.Eqv; decide) | (unfold Q.Eqv mq ofInt; decide) | qeqA

/-- **`‖z∫ₐᵇe^{qx}e^{−zeˣ}‖ ≤ 4 + 4(b − a)`** for `0 ≤ q ≤ 1`, `Re z ≥ 0`, `0 ≤ a ≤ b`. -/
theorem ibp_bd_gen {z : Cx} (hz : R.Le (R.ofQ 0) z.re) {q : Q} (hq0 : Q.Le 0 q) (hq : Q.Le q 1) {M : Nat} (hM : 1 ≤ M)
    {a b : Q} (ha : Q.Le (Q.abs a) (mq M)) (hb : Q.Le (Q.abs b) (mq M)) (ha0 : Q.Le 0 a) (hab : Q.Le a b)
    {ω1 : Nat → Nat} (h1 : UCI (eE (ofR (R.ofQ q)) (-z)) M ω1) :
    R.Le (norm (z * intI (eE (ofR (R.ofQ q)) (-z)) h1 ha hb)) (R.ofQ (mq 4) + R.ofQ (mq 4) * R.ofQ (Q.abs (b - a))) := by
  obtain ⟨ω0, h0⟩ := eE_uci (ofR (R.ofQ (q + -1))) (-z) hM
  have hpos : ∀ y, R.Le (R.ofQ a) y → R.Le (R.ofQ 0) y := fun y hy => R.le_trans (R.ofQ_le ha0) hy
  have hI := intI_bound_on h0 ha hb hab (mq_nn 2) (fun y hy _ => eEq_norm hz hq (hpos y hy))
  have hEb := eEq_norm hz hq (hpos _ (R.ofQ_le hab))
  have hEa := eEq_norm hz hq (hpos _ (R.le_refl _))
  have hc : R.Le (norm (ofR (R.ofQ (q + -1)))) (R.ofQ 1) := by
    refine R.le_of_eqv_of_le (norm_ofR _) (R.abs_le_of_both (R.ofQ_le ?_) (R.le_of_eqv_of_le (RE.eqv []
      (e1 := .neg (.const (q + -1))) (e2 := .const (-(q + -1))) fun _ => Q.eqv_refl _) (R.ofQ_le ?_)))
    · unfold Q.Le at hq ⊢; simp only [add_num, add_den, neg_num, neg_den, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl] at hq ⊢; push_cast at hq ⊢; omega
    · unfold Q.Le at hq0 ⊢; simp only [add_num, add_den, neg_num, neg_den, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl] at hq0 ⊢; push_cast at hq0 ⊢; omega
  refine R.le_of_eqv_of_le (norm_respects (ibp_eq_gen z q hM ha hb h0 h1)) (R.le_trans (norm_add_le _ _)
    (R.le_trans (R.add_le_add (R.le_trans (norm_mul_le _ _) (R.mul_le_mul_nonneg hc (norm_nonneg _)))
      (R.le_of_eqv_of_le (norm_neg _) (R.le_trans (norm_add_le _ _) (R.add_le_add (R.le_refl _)
        (R.le_of_eqv_of_le (norm_neg _) (R.le_refl _)))))) ?_))
  refine R.le_trans (R.add_le_add (R.le_trans (R.le_of_eqv (RE.eqv [norm (intI _ h0 ha hb)] (e1 := .mul (.const 1) (.var 0))
    (e2 := .var 0) fun _ => by simp only [RE.ev]; qeqA)) hI) (R.add_le_add hEb hEa)) (R.le_of_eqv ?_)
  exact RE.eqv [R.ofQ (Q.abs (b - a))]
    (e1 := .add (.add (.mul (.const (mq 2)) (.var 0)) (.mul (.const (mq 2)) (.var 0))) (.add (.const (mq 2)) (.const (mq 2))))
    (e2 := .add (.const (mq 4)) (.mul (.const (mq 4)) (.var 0))) fun _ => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [add_num, add_den, mul_num, mul_den]; push_cast; iring

/-- **The ε-weight**: `e^{−εx/2}·e^{x/2}e^{−zeˣ} = e^{(1−ε)x/2}e^{−zeˣ}`. -/
theorem wv_eE (e : Nat) (z : Cx) (x : R) :
    Eqv (ofR (wv e x) * eE cph (-z) x) (eE (ofR (R.ofQ (invSucc 1 + -hqe e))) (-z) x) := by
  refine eqv_trans (mul_respects (eqv_symm (exp_ofR _)) (eqv_refl _)) (eqv_trans (eqv_symm (exp_add _ _)) (exp_respects ?_))
  exact ⟨RE.eqv [x, (-z * exp (ofR x)).re] (e1 := .add (.mul (.const (-(hqe e))) (.var 0))
      (.add (.add (.mul (.const (invSucc 1)) (.var 0)) (.neg (.mul (.const 0) (.const 0)))) (.var 1)))
      (e2 := .add (.add (.mul (.const (invSucc 1 + -hqe e)) (.var 0)) (.neg (.mul (.const 0) (.const 0)))) (.var 1)) fun _ => by
        simp only [RE.ev]; qeqA,
    RE.eqv [x, (-z * exp (ofR x)).im] (e1 := .add (.const 0)
      (.add (.add (.mul (.const (invSucc 1)) (.const 0)) (.mul (.const 0) (.var 0))) (.var 1)))
      (e2 := .add (.add (.mul (.const (invSucc 1 + -hqe e)) (.const 0)) (.mul (.const 0) (.var 0))) (.var 1)) fun _ => by
        simp only [RE.ev]; qeqA⟩

end Cx

end TDLean.Constructive
