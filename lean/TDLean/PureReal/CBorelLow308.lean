/-
  TDLean.PureReal.CBorelLow308 -- **H354: a lower bound for root-free products by Borel–Carathéodory, with no axioms
  at all** (the parts of `TDLean.Constructive.CxBorelLow` that the Hurwitz chain uses): for `h(u) = Π_{b∈B}(1 − ub)`,
  `h e^{−g} = Π Φ_K(ub)` with `g = Σ_b S_K(ub)` (`C.phiL_eq`), the product of the factor errors (`C.phiL_err`), the
  coefficients of `g` (`C.gLs_poly`), `Re g ≤ λ₀ + 2` from `‖h‖ ≤ e^{λ₀}` (`C.re_gL_le`), and **`C.borel_low`**:
  `‖h(x)‖ ≥ e^{−4(λ₀+2)(n+1)}/4` when `‖h‖ ≤ e^{λ₀}` at the `2^m` samples of a circle and `‖x‖ ≤ θR₀`.

  Guards: `TDLean/Audit/PureRealWave454.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CBorelCoef308
import TDLean.PureReal.CKnData308

set_option Elab.async false
set_option autoImplicit false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

theorem bl_4 (A P E1 E2 : C) : Eqv ((A * P) * (E1 * E2)) ((A * E1) * (P * E2)) :=
  ⟨RE.eqvQ [A.re, A.im, P.re, P.im, E1.re, E1.im, E2.re, E2.im]
    (e1 := (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7))))) (.neg (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6)))))))
    (e2 := (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.add (.mul (.var 2) (.var 6)) (.neg (.mul (.var 3) (.var 7))))) (.neg (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.add (.mul (.var 2) (.var 7)) (.mul (.var 3) (.var 6))))))) (by decide +kernel),
  RE.eqvQ [A.re, A.im, P.re, P.im, E1.re, E1.im, E2.re, E2.im]
    (e1 := (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6)))) (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7)))))))
    (e2 := (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.add (.mul (.var 2) (.var 7)) (.mul (.var 3) (.var 6)))) (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.add (.mul (.var 2) (.var 6)) (.neg (.mul (.var 3) (.var 7))))))) (by decide +kernel)⟩
theorem bl_negadd (S G : C) : Eqv (-(S + G)) (-S + -G) :=
  ⟨RE.eqvQ [S.re, S.im, G.re, G.im]
    (e1 := (.neg (.add (.var 0) (.var 2))))
    (e2 := (.add (.neg (.var 0)) (.neg (.var 2)))) (by decide +kernel),
  RE.eqvQ [S.re, S.im, G.re, G.im]
    (e1 := (.neg (.add (.var 1) (.var 3))))
    (e2 := (.add (.neg (.var 1)) (.neg (.var 3)))) (by decide +kernel)⟩
theorem bl_1m (E : C) : Eqv (ofR (R.ofQ 1) * E) E :=
  ⟨RE.eqvQ [E.re, E.im]
    (e1 := (.add (.mul (.const 1) (.var 0)) (.neg (.mul (.const 0) (.var 1)))))
    (e2 := (.var 0)) (by decide +kernel),
  RE.eqvQ [E.re, E.im]
    (e1 := (.add (.mul (.const 1) (.var 1)) (.mul (.const 0) (.var 0))))
    (e2 := (.var 1)) (by decide +kernel)⟩
theorem bl_lp (L P : C) : Eqv (L * P + -ofR (R.ofQ 1)) ((L + -ofR (R.ofQ 1)) * P + (P + -ofR (R.ofQ 1))) :=
  ⟨RE.eqvQ [L.re, L.im, P.re, P.im]
    (e1 := (.add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.neg (.const 1))))
    (e2 := (.add (.add (.mul (.add (.var 0) (.neg (.const 1))) (.var 2)) (.neg (.mul (.add (.var 1) (.neg (.const 0))) (.var 3)))) (.add (.var 2) (.neg (.const 1))))) (by decide +kernel),
  RE.eqvQ [L.re, L.im, P.re, P.im]
    (e1 := (.add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.neg (.const 0))))
    (e2 := (.add (.add (.mul (.add (.var 0) (.neg (.const 1))) (.var 3)) (.mul (.add (.var 1) (.neg (.const 0))) (.var 2))) (.add (.var 3) (.neg (.const 0))))) (by decide +kernel)⟩
theorem bl_one (P : C) : Eqv (ofR (R.ofQ 1)) (P + -(P + -ofR (R.ofQ 1))) :=
  ⟨RE.eqvQ [P.re, P.im]
    (e1 := (.const 1))
    (e2 := (.add (.var 0) (.neg (.add (.var 0) (.neg (.const 1)))))) (by decide +kernel),
  RE.eqvQ [P.re, P.im]
    (e1 := (.const 0))
    (e2 := (.add (.var 1) (.neg (.add (.var 1) (.neg (.const 0)))))) (by decide +kernel)⟩
theorem bl_term (i U Bp : C) : Eqv (-(i * (U * Bp))) (-(i * Bp) * U) :=
  ⟨RE.eqvQ [i.re, i.im, U.re, U.im, Bp.re, Bp.im]
    (e1 := (.neg (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5))))) (.neg (.mul (.var 1) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4))))))))
    (e2 := (.add (.mul (.neg (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5))))) (.var 2)) (.neg (.mul (.neg (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4)))) (.var 3))))) (by decide +kernel),
  RE.eqvQ [i.re, i.im, U.re, U.im, Bp.re, Bp.im]
    (e1 := (.neg (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))) (.mul (.var 1) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5))))))))
    (e2 := (.add (.mul (.neg (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5))))) (.var 3)) (.mul (.neg (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4)))) (.var 2)))) (by decide +kernel)⟩
theorem bl_z1 (X : C) : Eqv (ofR (R.ofQ 0) + ofR (R.ofQ 0) * X) (ofR (R.ofQ 0)) :=
  ⟨RE.eqvQ [X.re, X.im]
    (e1 := (.add (.const 0) (.add (.mul (.const 0) (.var 0)) (.neg (.mul (.const 0) (.var 1))))))
    (e2 := (.const 0)) (by decide +kernel),
  RE.eqvQ [X.re, X.im]
    (e1 := (.add (.const 0) (.add (.mul (.const 0) (.var 1)) (.mul (.const 0) (.var 0)))))
    (e2 := (.const 0)) (by decide +kernel)⟩
theorem bl_dist (a b U : C) : Eqv (a * U + b * U) ((a + b) * U) :=
  ⟨RE.eqvQ [a.re, a.im, U.re, U.im, b.re, b.im]
    (e1 := (.add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.add (.mul (.var 4) (.var 2)) (.neg (.mul (.var 5) (.var 3))))))
    (e2 := (.add (.mul (.add (.var 0) (.var 4)) (.var 2)) (.neg (.mul (.add (.var 1) (.var 5)) (.var 3))))) (by decide +kernel),
  RE.eqvQ [a.re, a.im, U.re, U.im, b.re, b.im]
    (e1 := (.add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.add (.mul (.var 4) (.var 3)) (.mul (.var 5) (.var 2)))))
    (e2 := (.add (.mul (.add (.var 0) (.var 4)) (.var 3)) (.mul (.add (.var 1) (.var 5)) (.var 2)))) (by decide +kernel)⟩
theorem bl_0add (A : C) : Eqv (ofR (R.ofQ 0) + A) A :=
  ⟨RE.eqvQ [A.re, A.im]
    (e1 := (.add (.const 0) (.var 0)))
    (e2 := (.var 0)) (by decide +kernel),
  RE.eqvQ [A.re, A.im]
    (e1 := (.add (.const 0) (.var 1)))
    (e2 := (.var 1)) (by decide +kernel)⟩
theorem bl_inv (P E F : C) : Eqv (P * (F * E)) ((P * F) * E) :=
  ⟨RE.eqvQ [P.re, P.im, F.re, F.im, E.re, E.im]
    (e1 := (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5))))) (.neg (.mul (.var 1) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))))))
    (e2 := (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 4)) (.neg (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 5))))) (by decide +kernel),
  RE.eqvQ [P.re, P.im, F.re, F.im, E.re, E.im]
    (e1 := (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))) (.mul (.var 1) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))))))
    (e2 := (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 5)) (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 4)))) (by decide +kernel)⟩
theorem bl_negneg (G : C) : Eqv (-G + G) (ofR (R.ofQ 0)) :=
  ⟨RE.eqvQ [G.re, G.im]
    (e1 := (.add (.neg (.var 0)) (.var 0)))
    (e2 := (.const 0)) (by decide +kernel),
  RE.eqvQ [G.re, G.im]
    (e1 := (.add (.neg (.var 1)) (.var 1)))
    (e2 := (.const 0)) (by decide +kernel)⟩
theorem bl_split (P : C) : Eqv P ((P + -ofR (R.ofQ 1)) + ofR (R.ofQ 1)) :=
  ⟨RE.eqvQ [P.re, P.im]
    (e1 := (.var 0))
    (e2 := (.add (.add (.var 0) (.neg (.const 1))) (.const 1))) (by decide +kernel),
  RE.eqvQ [P.re, P.im]
    (e1 := (.var 1))
    (e2 := (.add (.add (.var 1) (.neg (.const 0))) (.const 0))) (by decide +kernel)⟩

/-- `Π_{b ∈ B} (1 − ub)`. -/
def prodLB : List C → C → C
  | [], _ => ofR (R.ofQ 1)
  | b :: B, u => (ofR (R.ofQ 1) + -(u * b)) * prodLB B u

/-- `Σ_{b ∈ B} S_K(ub)`. -/
def gLs (K : Nat) : List C → C → C
  | [], _ => ofR (R.ofQ 0)
  | b :: B, u => lS K (u * b) + gLs K B u

/-- `Π_{b ∈ B} Φ_K(ub)`. -/
def phiL (K : Nat) : List C → C → C
  | [], _ => ofR (R.ofQ 1)
  | b :: B, u => lPhi K (u * b) * phiL K B u

theorem exp_neg_zero : Eqv (cexp (-ofR (R.ofQ 0))) (ofR (R.ofQ 1)) := eqv_trans (cexp_respects lp_nz) cexp_zero

/-- **`h e^{−g} = Π Φ_K(ub)`**. -/
theorem phiL_eq (K : Nat) : ∀ (B : List C) (u : C), Eqv (prodLB B u * cexp (-(gLs K B u))) (phiL K B u)
  | [], _ => eqv_trans (mul_respects (eqv_refl _) exp_neg_zero) (bl_1m _)
  | b :: B, u => eqv_trans (mul_respects (eqv_refl _) (eqv_trans (cexp_respects (bl_negadd _ _)) (cexp_add _ _)))
      (eqv_trans (bl_4 _ _ _ _) (mul_respects (eqv_refl _) (phiL_eq K B u)))

/-- **`‖Π Φ_K(ub) − 1‖ ≤ (1 + ε)^{|B|} − 1`** when each factor is within `ε` of `1`. -/
theorem phiL_err {K : Nat} {u : C} {ε : R} (hε : R.Le (R.ofQ 0) ε) : ∀ (B : List C),
    (∀ b, b ∈ B → R.Le (n1 (lPhi K (u * b) + -ofR (R.ofQ 1))) ε) →
    R.Le (n1 (phiL K B u + -ofR (R.ofQ 1))) (R.pw (R.ofQ 1 + ε) B.length + -R.ofQ 1)
  | [], _ => R.le_of_eqv_of_le (R.eqv_trans (n1_respects ru_1m1) (R.eqv_trans (n1_ofR _)
      (R.abs_of_nonneg' (R.le_refl _)))) (R.le_of_eqv (RE.eqvQ [] (e1 := .const 0)
      (e2 := .add (.const 1) (.neg (.const 1))) (by decide +kernel)))
  | b :: B, h => by
    have ih := phiL_err hε B (fun b' hb' => h b' (List.mem_cons_of_mem _ hb'))
    have hb := h b List.mem_cons_self
    have hP : R.Le (n1 (phiL K B u)) (R.pw (R.ofQ 1 + ε) B.length) :=
      R.le_of_eqv_of_le (n1_respects (bl_split _)) (R.le_trans (n1_add_le _ _)
        (R.le_of_le_of_eqv (R.add_le_add ih (R.le_of_eqv n1_ofR_one)) (RE.eqvQ [R.pw (R.ofQ 1 + ε) B.length]
          (e1 := .add (.add (.var 0) (.neg (.const 1))) (.const 1)) (e2 := .var 0) (by decide +kernel))))
    refine R.le_of_eqv_of_le (n1_respects (bl_lp _ _)) (R.le_trans (n1_add_le _ _) (R.le_trans
      (R.add_le_add (R.le_trans (n1_mul_le _ _) (rmul_le2 hb hP hε (n1_nonneg _))) ih) (R.le_of_eqv ?_)))
    show R.Eqv _ (R.pw (R.ofQ 1 + ε) B.length * (R.ofQ 1 + ε) + -R.ofQ 1)
    exact RE.eqvQ [ε, R.pw (R.ofQ 1 + ε) B.length] (e1 := .add (.mul (.var 0) (.var 1)) (.add (.var 1) (.neg (.const 1))))
      (e2 := .add (.mul (.var 1) (.add (.const 1) (.var 0))) (.neg (.const 1))) (by decide +kernel)

/-- The coefficients of `S_K(ub)` in `u`. -/
def lc (b : C) : Nat → C
  | 0 => ofR (R.ofQ 0)
  | k + 1 => -(ofR (R.ofQ (invSucc k)) * pow b (k + 1))

/-- The coefficients of `g = Σ_b S_K(ub)`. -/
def aB : List C → Nat → C
  | [], _ => ofR (R.ofQ 0)
  | b :: B, k => lc b k + aB B k

theorem lS_poly (u b : C) : ∀ K, Eqv (lS K (u * b)) (esum (fun k => lc b k * pow u k) (K + 1))
  | 0 => eqv_symm (bl_z1 _)
  | K + 1 => add_respects (lS_poly u b K) (eqv_trans (neg_respects (mul_respects (eqv_refl _) (pow_mul _ _ _)))
      (bl_term _ _ _))

theorem aB_zero : ∀ B, Eqv (aB B 0) (ofR (R.ofQ 0))
  | [] => eqv_refl _
  | _ :: B => eqv_trans (bl_0add _) (aB_zero B)

theorem gLs_poly (K : Nat) (u : C) : ∀ B, Eqv (gLs K B u) (esum (fun k => aB B k * pow u k) (K + 1))
  | [] => eqv_symm (esum_zero_of (fun k _ => zero_mul_eqv _))
  | b :: B => eqv_trans (add_respects (lS_poly u b K) (gLs_poly K u B)) (eqv_trans (eqv_symm (esum_add2 _ _ _))
      (esum_respects' (fun k _ => bl_dist _ _ _)))

theorem phi_half {P : C} (h : R.Le (n1 (P + -ofR (R.ofQ 1))) (R.ofQ (invSucc 1))) :
    R.Le (R.ofQ (invSucc 1)) (n1 P) := by
  have e : R.Le (R.ofQ 1) (n1 P + R.ofQ (invSucc 1)) :=
    R.le_of_eqv_of_le (R.eqv_symm n1_ofR_one) (R.le_of_eqv_of_le (n1_respects (bl_one P))
      (R.le_trans (n1_add_le _ _) (R.add_le_add (R.le_refl _) (R.le_of_eqv_of_le (n1_neg _) h))))
  exact R.le_of_sub_nonneg (R.le_of_le_of_eqv (R.sub_nonneg e) (RE.eqvQ [n1 P]
    (e1 := .add (.add (.var 0) (.const (invSucc 1))) (.neg (.const 1)))
    (e2 := .add (.var 0) (.neg (.const (invSucc 1)))) (by decide +kernel)))

theorem exp_three_ge : R.Le (R.ofQ 8) (R.exp (R.ofQ 3)) := by
  have h1 : R.Le (R.ofQ 2) (R.exp (R.ofQ 1)) := R.le_of_eqv_of_le (RE.eqvQ [] (e1 := .const 2)
    (e2 := .add (.const 1) (.const 1)) (by decide +kernel)) (R.one_add_le_exp (R.ofQ_le (by decide)))
  have h0 : R.Le (R.ofQ 0) (R.ofQ 2) := R.ofQ_le (by unfold Q.Le; decide)
  have h2 := rmul_le2 (rmul_le2 h1 h1 (R.exp_nonneg _) h0) h1 (R.mul_nonneg (R.exp_nonneg _) (R.exp_nonneg _)) h0
  refine R.le_of_eqv_of_le (RE.eqvQ [] (e1 := .const 8) (e2 := .mul (.mul (.const 2) (.const 2)) (.const 2))
    (by decide +kernel)) (R.le_of_le_of_eqv h2 ?_)
  exact R.eqv_trans (R.mul_respects (R.eqv_symm (R.exp_add _ _)) (R.eqv_refl _)) (R.eqv_trans (R.eqv_symm (R.exp_add _ _))
    (R.exp_respects (RE.eqvQ [] (e1 := .add (.add (.const 1) (.const 1)) (.const 1)) (e2 := .const 3)
      (by decide +kernel))))

/-- **`Re g ≤ λ₀ + 2`** where `‖h‖ ≤ e^{λ₀}` and `h e^{−g}` is within `1/2` of `1`. -/
theorem zbl_re1 (v0 : Q) :
    Q.Eqv ((invSucc 1) * ((qn 2) * (v0))) (v0) := by pring

theorem re_gL_le {K : Nat} {B : List C} {u : C} {lam0 : R}
    (hph : R.Le (n1 (phiL K B u + -ofR (R.ofQ 1))) (R.ofQ (invSucc 1)))
    (hpr : R.Le (n1 (prodLB B u)) (R.exp lam0)) : R.Le (gLs K B u).re (lam0 + R.ofQ 2) := by
  have hE : Eqv (cexp (-(gLs K B u)) * cexp (gLs K B u)) (ofR (R.ofQ 1)) :=
    eqv_trans (eqv_symm (cexp_add _ _)) (eqv_trans (cexp_respects (bl_negneg _)) cexp_zero)
  have h1 : Eqv (prodLB B u) (phiL K B u * cexp (gLs K B u)) :=
    eqv_trans (ru_m1 _) (eqv_trans (mul_respects (eqv_refl _) (eqv_symm hE)) (eqv_trans (bl_inv _ _ _)
      (mul_respects (phiL_eq K B u) (eqv_refl _))))
  have h2 : R.Eqv (normSq (prodLB B u)) (normSq (phiL K B u) * R.exp ((gLs K B u).re + (gLs K B u).re)) :=
    R.eqv_trans (normSq_respects h1) (R.eqv_trans (normSq_mul _ _) (R.mul_respects (R.eqv_refl _) (normSq_exp _)))
  have h3 : R.Le (normSq (prodLB B u)) (R.exp (lam0 + lam0)) :=
    R.le_trans (normSq_le_norm_sq _) (R.le_of_le_of_eqv (rmul_le2 hpr hpr (R.exp_nonneg _) (n1_nonneg _))
      (R.eqv_symm (R.exp_add _ _)))
  have h4 := phi_half hph
  have h5 : R.Le (R.ofQ (invSucc 7)) (normSq (phiL K B u)) := by
    have q := R.le_trans (rmul_le2 h4 h4 (R.le_trans (R.ofQ_le (Q.invSucc_nonneg 1)) h4) (R.ofQ_le (Q.invSucc_nonneg 1)))
      (norm_sq_le_two (phiL K B u))
    have q2 := R.mul_le_mul_left (R.ofQ_le (Q.invSucc_nonneg 1)) q
    exact R.le_of_eqv_of_le (RE.eqvQ [] (e1 := .const (invSucc 7))
      (e2 := .mul (.const (invSucc 1)) (.mul (.const (invSucc 1)) (.const (invSucc 1)))) (by decide +kernel))
      (R.le_of_le_of_eqv q2 (RE.eqv [normSq (phiL K B u)] (e1 := .mul (.const (invSucc 1)) (.mul (.const (qn 2)) (.var 0)))
        (e2 := .var 0) fun v => zbl_re1 (v 0)))
  have hX := R.exp_nonneg ((gLs K B u).re + (gLs K B u).re)
  have h6 : R.Le (R.ofQ (invSucc 7) * R.exp ((gLs K B u).re + (gLs K B u).re)) (R.exp (lam0 + lam0)) :=
    R.le_trans (R.mul_le_mul_right_r h5 hX) (R.le_of_eqv_of_le (R.eqv_symm h2) h3)
  have h7 : R.Le (R.exp ((gLs K B u).re + (gLs K B u).re)) (R.exp (R.ofQ 3 + (lam0 + lam0))) := by
    refine R.le_of_eqv_of_le (RE.eqvQ [R.exp ((gLs K B u).re + (gLs K B u).re)] (e1 := .var 0)
      (e2 := .mul (.const 8) (.mul (.const (invSucc 7)) (.var 0))) (by decide +kernel))
      (R.le_trans (R.mul_le_mul_left (R.ofQ_le (by decide)) h6) ?_)
    exact R.le_of_le_of_eqv (R.mul_le_mul_right_r exp_three_ge (R.exp_nonneg _)) (R.eqv_symm (R.exp_add _ _))
  have h8 := R.le_of_exp_le h7
  refine R.le_of_eqv_of_le (RE.eqvQ [(gLs K B u).re] (e1 := .var 0)
    (e2 := .mul (.const (invSucc 1)) (.add (.var 0) (.var 0))) (by decide +kernel))
    (R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.invSucc_nonneg 1)) h8) (R.le_of_le_of_eqv
      (R.le_trans (R.le_of_eqv (RE.eqvQ [lam0] (e1 := .mul (.const (invSucc 1)) (.add (.const 3) (.add (.var 0) (.var 0))))
        (e2 := .add (.add (.var 0) (.const 2)) (.neg (.const (invSucc 1)))) (by decide +kernel)))
        (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.ofQ_le (Q.invSucc_nonneg 1)))))
      (RE.eqvQ [lam0] (e1 := .add (.add (.var 0) (.const 2)) (.neg (.const 0))) (e2 := .add (.var 0) (.const 2))
        (by decide +kernel))))

/-- `Σ_{k=1}^{K} xᵏ`. -/
def gsR (x : R) : Nat → R
  | 0 => R.ofQ 0
  | k + 1 => gsR x k + R.pw x (k + 1)

theorem zbl_re2 (v0 : Q) (n : Nat) :
    Q.Eqv ((invSucc n) * (0)) ((v0) + (-((1) * (v0)))) := by pring

theorem zbl_re3 (v0 v1 : Q) (n : Nat) :
    Q.Eqv ((invSucc n) * ((v0) + (v1))) (((invSucc n) * (v0)) + ((invSucc n) * (v1))) := by pring

theorem zbl_re4 (v0 v1 : Q) (n : Nat) :
    Q.Eqv (((v0) + (-(v1))) + ((invSucc n) * (v1))) ((((v0) + (-(v1))) + (-((v1) * (v0)))) + ((v1) * ((v0) + (invSucc n)))) := by pring

theorem gs_small {x : R} {n : Nat} (hx0 : R.Le (R.ofQ 0) x) (h1 : R.Le (x + R.ofQ (invSucc n)) (R.ofQ 1)) : ∀ K,
    R.Le (R.ofQ (invSucc n) * gsR x K) (x + -R.pw x (K + 1))
  | 0 => R.le_of_eqv (RE.eqv [x] (e1 := .mul (.const (invSucc n)) (.const 0))
      (e2 := .add (.var 0) (.neg (.mul (.const 1) (.var 0)))) fun v => zbl_re2 (v 0) n)
  | K + 1 => by
    have P0 := R.pw_nonneg hx0 (K + 1)
    have H : R.Le (R.pw x (K + 1) * (x + R.ofQ (invSucc n))) (R.pw x (K + 1) * R.ofQ 1) := R.mul_le_mul_left P0 h1
    have ih := gs_small hx0 h1 K
    refine R.le_trans (R.le_of_eqv (RE.eqv [gsR x K, R.pw x (K + 1)]
      (e1 := .mul (.const (invSucc n)) (.add (.var 0) (.var 1)))
      (e2 := .add (.mul (.const (invSucc n)) (.var 0)) (.mul (.const (invSucc n)) (.var 1))) fun v => zbl_re3 (v 0) (v 1) n)) ?_
    refine R.le_trans (R.add_le_add ih (R.le_refl _)) ?_
    refine R.le_trans (R.le_of_eqv (RE.eqv [x, R.pw x (K + 1)]
      (e1 := .add (.add (.var 0) (.neg (.var 1))) (.mul (.const (invSucc n)) (.var 1)))
      (e2 := .add (.add (.add (.var 0) (.neg (.var 1))) (.neg (.mul (.var 1) (.var 0))))
        (.mul (.var 1) (.add (.var 0) (.const (invSucc n))))) fun v => zbl_re4 (v 0) (v 1) n)) ?_
    refine R.le_trans (R.add_le_add (R.le_refl _) H) (R.le_of_eqv ?_)
    exact RE.eqvQ [x, R.pw x (K + 1)]
      (e1 := .add (.add (.add (.var 0) (.neg (.var 1))) (.neg (.mul (.var 1) (.var 0)))) (.mul (.var 1) (.const 1)))
      (e2 := .add (.var 0) (.neg (.mul (.var 1) (.var 0)))) (by decide +kernel)

theorem zbl_re5 (v0 : Q) (n : Nat) :
    Q.Eqv (v0) ((qn (n + 1)) * ((invSucc n) * (v0))) := by pring

theorem zbl_re6  (n : Nat) :
    Q.Eqv ((qn (n + 1)) * (1)) (qn (n + 1)) := by pring

theorem gs_bd {x : R} {n : Nat} (hx0 : R.Le (R.ofQ 0) x) (h1 : R.Le (x + R.ofQ (invSucc n)) (R.ofQ 1)) (K : Nat) :
    R.Le (gsR x K) (R.ofQ (qn (n + 1))) := by
  have hs := gs_small hx0 h1 K
  have hw1 : R.Le (x + -R.pw x (K + 1)) (R.ofQ 1) :=
    R.le_trans (R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.pw_nonneg hx0 (K + 1))))
      (R.le_of_eqv (RE.eqvQ [x] (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .add (.var 0) (.const 0))
        (by decide +kernel)))) (R.le_trans (R.add_le_add (R.le_refl _) (R.ofQ_le (Q.invSucc_nonneg n))) h1)
  refine R.le_of_eqv_of_le (RE.eqv [gsR x K] (e1 := .var 0)
    (e2 := .mul (.const (qn (n + 1))) (.mul (.const (invSucc n)) (.var 0))) fun v => zbl_re5 (v 0) n)
    (R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) (R.le_trans hs hw1)) (R.le_of_eqv
      (RE.eqv [] (e1 := .mul (.const (qn (n + 1))) (.const 1)) (e2 := .const (qn (n + 1))) fun v => zbl_re6 n)))

theorem norm_mul_pow_ofR (z : C) {r : R} (hr : R.Le (R.ofQ 0) r) (k : Nat) :
    R.Eqv (n1 (z * pow (ofR r) k)) (n1 z * R.pw r k) :=
  R.eqv_trans (n1_respects (eqv_trans (mul_respects (eqv_refl _) (pow_ofR r k)) (mul_comm _ _)))
    (R.eqv_trans (norm_ofR_mulE _ _) (R.eqv_trans (R.mul_respects (R.abs_of_nonneg' (R.pw_nonneg hr k)) (R.eqv_refl _))
      (R.mul_comm _ _)))

/-- **`‖g(x)‖ ≤ C Σ_{k≤K} θᵏ`** from `‖a_k R₀ᵏ‖ ≤ C` and `‖x‖ ≤ θR₀`. -/
theorem gLs_bd {K : Nat} {B : List C} {x : C} {θ R0 C : R} (hθ : R.Le (R.ofQ 0) θ) (hR0 : R.Le (R.ofQ 0) R0)
    (hC : R.Le (R.ofQ 0) C) (hx : R.Le (n1 x) (θ * R0))
    (hcoef : ∀ l, 1 ≤ l → l ≤ K → R.Le (n1 (aB B l * pow (ofR R0) l)) C) :
    R.Le (n1 (gLs K B x)) (C * gsR θ K) := by
  have key : ∀ K', K' ≤ K → R.Le (n1 (esum (fun k => aB B k * pow x k) (K' + 1))) (C * gsR θ K') := by
    intro K'
    induction K' with
    | zero => intro _; exact R.le_of_eqv_of_le (R.eqv_trans (n1_respects (eqv_trans (add_respects (eqv_refl _)
        (eqv_trans (mul_respects (aB_zero B) (eqv_refl _)) (zero_mul_eqv _))) (bl_0add _)))
        (R.eqv_trans (n1_ofR _) (R.abs_of_nonneg' (R.le_refl _)))) (R.le_of_eqv (RE.eqvQ [C] (e1 := .const 0)
          (e2 := .mul (.var 0) (.const 0)) (by decide +kernel)))
    | succ K' ih =>
      intro hK'
      have hl := hcoef (K' + 1) (Nat.le_add_left 1 K') hK'
      have ht : R.Le (n1 (aB B (K' + 1) * pow x (K' + 1))) (C * R.pw θ (K' + 1)) := by
        refine R.le_trans (n1_mul_le _ _) (R.le_trans (R.mul_le_mul_left (n1_nonneg _)
          (R.le_trans (n1_pow_le_pw _ _) (R.pw_mono (n1_nonneg _) hx _))) ?_)
        refine R.le_of_eqv_of_le (R.mul_respects (R.eqv_refl _) (R.pw_mul _ _ _)) ?_
        refine R.le_of_eqv_of_le (RE.eqvQ [n1 (aB B (K' + 1)), R.pw θ (K' + 1), R.pw R0 (K' + 1)]
          (e1 := .mul (.var 0) (.mul (.var 1) (.var 2))) (e2 := .mul (.mul (.var 0) (.var 2)) (.var 1))
          (by decide +kernel)) ?_
        refine R.le_of_le_of_eqv (R.mul_le_mul_right_r (R.le_of_eqv_of_le (R.eqv_symm (norm_mul_pow_ofR _ hR0 _)) hl)
          (R.pw_nonneg hθ _)) (R.eqv_refl _)
      exact R.le_trans (n1_add_le _ _) (R.le_of_le_of_eqv (R.add_le_add (ih (Nat.le_of_succ_le hK')) ht)
        (RE.eqvQ [C, gsR θ K', R.pw θ (K' + 1)] (e1 := .add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 2)))
          (e2 := .mul (.var 0) (.add (.var 1) (.var 2))) (by decide +kernel)))
  exact R.le_of_eqv_of_le (n1_respects (gLs_poly K x B)) (key K (Nat.le_refl _))

/-- The per-factor error of `C.lPhi_err`. -/
abbrev lεQ (mq_ : Nat) (q : Q) (K : Nat) : Q :=
  qn (2 * eB (mq_ + 1)) * qpw q (K + 1) + qn (2 * eB (mq_ + 1)) * qpw q (K + 1)

theorem phiL_half {K mq_ : Nat} {q : Q} {B : List C} {u : C} (hq0 : Q.Le 0 q)
    (hq : R.Le (R.ofQ q + R.ofQ (invSucc mq_)) (R.ofQ 1))
    (hε : R.Le (R.pw (R.ofQ 1 + R.ofQ (lεQ mq_ q K)) B.length + -R.ofQ 1) (R.ofQ (invSucc 1)))
    (hb : ∀ b, b ∈ B → R.Le (n1 (u * b)) (R.ofQ q)) :
    R.Le (n1 (phiL K B u + -ofR (R.ofQ 1))) (R.ofQ (invSucc 1)) :=
  R.le_trans (phiL_err (R.ofQ_le (Q.add_nonneg (Q.mul_nonneg (Q.ofNat_nonneg _) (qpw_nonneg' hq0 _))
    (Q.mul_nonneg (Q.ofNat_nonneg _) (qpw_nonneg' hq0 _)))) B (fun b h => lPhi_err hq0 hq (hb b h) K)) hε

/-- **Borel–Carathéodory for root-free products**: `‖Π_b (1 − xb)‖ ≥ e^{−4(λ₀+2)(n+1)}/4`. -/
theorem zbl_re7 (v0 v1 v2 : Q) :
    Q.Eqv (((invSucc 1) * (v0)) * ((v1) * ((qn 2) * (v2)))) ((v1) * ((v2) * (v0))) := by pring

theorem bl_low_aux {P G : R} (hup : R.Le (R.ofQ (invSucc 1)) (P * (R.ofQ (qn 2) * R.exp G))) :
    R.Le (R.ofQ (invSucc 3) * R.exp (-G)) P := by
  have hEF : R.Eqv (R.exp G * R.exp (-G)) (R.ofQ 1) :=
    R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.eqv_trans (R.exp_respects (RE.eqvQ [G]
      (e1 := .add (.var 0) (.neg (.var 0))) (e2 := .const 0) (by decide +kernel))) R.exp_zero)
  have hF0 := R.exp_nonneg (-G)
  generalize R.exp (-G) = F at hEF hF0 ⊢
  generalize R.exp G = E at hEF hup
  have q1 : R.Le ((R.ofQ (invSucc 1) * F) * R.ofQ (invSucc 1)) ((R.ofQ (invSucc 1) * F) * (P * (R.ofQ (qn 2) * E))) :=
    R.mul_le_mul_left (R.mul_nonneg (R.ofQ_le (Q.invSucc_nonneg 1)) hF0) hup
  have e1 : R.Eqv (R.ofQ (invSucc 3) * F) ((R.ofQ (invSucc 1) * F) * R.ofQ (invSucc 1)) :=
    RE.eqvQ [F] (e1 := .mul (.const (invSucc 3)) (.var 0))
      (e2 := .mul (.mul (.const (invSucc 1)) (.var 0)) (.const (invSucc 1))) (by decide +kernel)
  have e2 : R.Eqv ((R.ofQ (invSucc 1) * F) * (P * (R.ofQ (qn 2) * E))) (P * (E * F)) :=
    RE.eqv [F, P, E] (e1 := .mul (.mul (.const (invSucc 1)) (.var 0)) (.mul (.var 1) (.mul (.const (qn 2)) (.var 2))))
      (e2 := .mul (.var 1) (.mul (.var 2) (.var 0))) fun v => zbl_re7 (v 0) (v 1) (v 2)
  have e3 : R.Eqv (P * (E * F)) P := R.eqv_trans (R.mul_respects (R.eqv_refl _) hEF)
    (RE.eqvQ [P] (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0) (by decide +kernel))
  exact R.le_of_eqv_of_le e1 (R.le_trans q1 (R.le_of_eqv (R.eqv_trans e2 e3)))

theorem borel_low {B : List C} {K m n mq_ : Nat} {q θ R0 : Q} {lam0 : R} {x : C}
    (hq0 : Q.Le 0 q) (hq : R.Le (R.ofQ q + R.ofQ (invSucc mq_)) (R.ofQ 1))
    (hε : R.Le (R.pw (R.ofQ 1 + R.ofQ (lεQ mq_ q K)) B.length + -R.ofQ 1) (R.ofQ (invSucc 1)))
    (hK : 2 * K < 2 ^ m) (hR0 : Q.Le 0 R0) (hθ0 : Q.Le 0 θ) (hθ : R.Le (R.ofQ θ + R.ofQ (invSucc n)) (R.ofQ 1))
    (hub : ∀ j, j < 2 ^ m → ∀ b, b ∈ B → R.Le (n1 ((ofR (R.ofQ R0) * pow (ωm m) j) * b)) (R.ofQ q))
    (hxb : ∀ b, b ∈ B → R.Le (n1 (x * b)) (R.ofQ q))
    (hl0 : R.Le (R.ofQ 0) lam0)
    (hs : ∀ j, j < 2 ^ m → R.Le (n1 (prodLB B (ofR (R.ofQ R0) * pow (ωm m) j))) (R.exp lam0))
    (hx : R.Le (n1 x) (R.ofQ θ * R.ofQ R0)) :
    R.Le (R.ofQ (invSucc 3) * R.exp (-((R.ofQ (qn 4) * (lam0 + R.ofQ 2)) * R.ofQ (qn (n + 1)))))
      (n1 (prodLB B x)) := by
  have hf : ∀ j, j < 2 ^ m → R.Le (bcG (aB B) K m (R.ofQ R0) j).re (lam0 + R.ofQ 2) := fun j hj =>
    R.le_of_eqv_of_le (R.eqv_symm (gLs_poly K _ B).1) (re_gL_le (phiL_half hq0 hq hε (hub j hj)) (hs j hj))
  have hC : R.Le (R.ofQ 0) (R.ofQ (qn 4) * (lam0 + R.ofQ 2)) :=
    R.mul_nonneg (R.ofQ_le (Q.ofNat_nonneg _)) (R.add_nn hl0 (R.ofQ_le (by decide)))
  have hg := R.le_trans (gLs_bd (K := K) (B := B) (R.ofQ_le hθ0) (R.ofQ_le hR0) hC hx
    (fun l h1 h2 => bc_coef (aB_zero B) h1 h2 hK hf)) (R.mul_le_mul_left hC (gs_bd (R.ofQ_le hθ0) hθ K))
  have h4 := phi_half (phiL_half hq0 hq hε hxb)
  have hP0 := n1_nonneg (prodLB B x)
  have hup : R.Le (R.ofQ (invSucc 1)) (n1 (prodLB B x) * (R.ofQ (qn 2) * R.exp (n1 (gLs K B x)))) :=
    R.le_trans h4 (R.le_of_eqv_of_le (n1_respects (eqv_symm (phiL_eq K B x))) (R.le_trans (n1_mul_le _ _)
      (R.mul_le_mul_left hP0 (R.le_trans (norm_exp_le2 _) (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _))
        (R.exp_mono (R.le_trans (R.neg_le_abs _) (abs_re_le _))))))))
  have hlow := bl_low_aux hup
  exact R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.invSucc_nonneg 3)) (R.exp_mono (R.neg_le_neg hg))) hlow

end C

end TDLean.PureReal
