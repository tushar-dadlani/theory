/-
  TDLean.Constructive.CxSpecWt -- **W908: spectral test weights for Weil's functional** (move 10, family certificates).

  The class of weights used for the Weil Gram certificates: for a list `L` of pairs `(λ_j, c_j)` of rationals,
    `H(z) = Σ_j c_j λ_j⁴ (S₄(iλ_j z) + S₄(−iλ_j z))`,   `S₄(w) = Σ wⁿ/(n+4)!`,
  a finite sum of affine compositions of one entire function. Here:
  * `Cx.rsS4`, `Cx.rsS4Ent` (entire), **`Cx.sp_exp4`**: `e^w = 1 + w(1 + w(½ + w(⅙ + w S₄(w))))`, and
    **`Cx.sp_cosh4`**: `e^w + e^{−w} = 2 + w² + w⁴(S₄(w) + S₄(−w))`;
  * `Cx.Ent.cst`, **`Cx.Ent.add`**: constants and sums of entire functions are entire (with data);
  * `Cx.spH L`, **`Cx.spHEnt L : Ent (spH L) (spH' L)`**, **`Cx.spH_even`**: `H(−z) = H(z)`;
  * **`Cx.spH_closed`**: `z⁴ H(z) = Σ_j c_j (e^{iλ_j z} + e^{−iλ_j z}) − 2Σ c_j + z² Σ c_j λ_j²`;
  * `Cx.Spec` (a list with `Σ c_j λ_j² = 0`, the condition that makes `H` the transform of a compactly supported
    spline) and **`Cx.spec_closed`**: `z⁴ H(z) = c₀ + Σ_j c_j (e^{iλ_j z} + e^{−iλ_j z})`, `c₀ = −2Σ c_j`.
  The hat weight `|f̂|²` is the list `[(1, −4), (2, 1)]` (`c₀ = 6`); the translate entry `cos(z)·|f̂|²` is
  `[(1, 7/2), (2, −2), (3, 1/2)]` (`c₀ = −4`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxResid4

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## `S₄(w) = Σ wⁿ/(n+4)!` -/

/-- The coefficients `1/(n+4)!`. -/
abbrev rsS4c : Nat → Cx := rstl rsS3c

theorem rsS4_exp : ExpCoeffs rsS4c 1 := expC_rstl rsS3_exp

/-- `S₄(w) = Σ wⁿ/(n+4)!`. -/
def rsS4 (w : Cx) : Cx := psum rsS4c 1 rsS4_exp w

/-- Its derivative series. -/
def rsS4' (w : Cx) : Cx := psum (dCoeffs rsS4c) 1 (dCoeffs_exp rsS4_exp) w

/-- **`S₄` is entire.** -/
def rsS4Ent : Ent rsS4 rsS4' := psumEnt rsS4_exp

theorem rsS4_resp {a b : Cx} (h : Eqv a b) : Eqv (rsS4 a) (rsS4 b) := psum_respects rsS4_exp h

theorem spw_t0 : Q.Eqv (tm (mq 1) 0) (mq 1) := by unfold Q.Eqv; decide
theorem spw_t1 : Q.Eqv (tm (mq 1) 1) (mq 1) := by unfold Q.Eqv; decide
theorem spw_t2 : Q.Eqv (tm (mq 1) 2) (invSucc 1) := by unfold Q.Eqv; decide
theorem spw_t3 : Q.Eqv (tm (mq 1) 3) (invSucc 5) := by unfold Q.Eqv; decide

theorem sp_e0 : Eqv (ecoef 0) (ofR (R.ofQ (mq 1))) :=
  ⟨RE.eqv [] (e1 := .const (tm (mq 1) 0)) (e2 := .const (mq 1)) fun v => spw_t0, R.eqv_refl _⟩
theorem sp_e1 : Eqv (ecoef 1) (ofR (R.ofQ (mq 1))) :=
  ⟨RE.eqv [] (e1 := .const (tm (mq 1) 1)) (e2 := .const (mq 1)) fun v => spw_t1, R.eqv_refl _⟩
theorem sp_e2 : Eqv (ecoef 2) (ofR (R.ofQ (invSucc 1))) :=
  ⟨RE.eqv [] (e1 := .const (tm (mq 1) 2)) (e2 := .const (invSucc 1)) fun v => spw_t2, R.eqv_refl _⟩
theorem sp_e3 : Eqv (rsS3c 0) (ofR (R.ofQ (invSucc 5))) :=
  ⟨RE.eqv [] (e1 := .const (tm (mq 1) 3)) (e2 := .const (invSucc 5)) fun v => spw_t3, R.eqv_refl _⟩

/-- **`e^w = 1 + w(1 + w(½ + w(⅙ + w S₄(w))))`.** -/
theorem sp_exp4 (w : Cx) :
    Eqv (exp w) (ofR (R.ofQ (mq 1)) + w * (ofR (R.ofQ (mq 1)) + w * (ofR (R.ofQ (invSucc 1)) +
      w * (ofR (R.ofQ (invSucc 5)) + w * rsS4 w)))) :=
  eqv_trans (rs_exp3 w) (add_respects sp_e0 (mul_respects (eqv_refl _) (add_respects sp_e1 (mul_respects (eqv_refl _)
    (add_respects sp_e2 (mul_respects (eqv_refl _) (eqv_trans (rs_head rsS3_exp w) (add_respects sp_e3 (eqv_refl _)))))))))

/-! ## Ring identities (generic in the atoms) -/

theorem sp_cosh_alg (w A B : Cx) :
    Eqv ((ofR (R.ofQ (mq 1)) + w * (ofR (R.ofQ (mq 1)) + w * (ofR (R.ofQ (invSucc 1)) + w * (ofR (R.ofQ (invSucc 5)) + w * A)))) +
      (ofR (R.ofQ (mq 1)) + -w * (ofR (R.ofQ (mq 1)) + -w * (ofR (R.ofQ (invSucc 1)) + -w * (ofR (R.ofQ (invSucc 5)) + -w * B)))))
      (ofR (R.ofQ (mq 2)) + w * w + w * w * w * w * (A + B)) :=
  (CE.eqv [w, A, B] (e1 := .add (.add (.const (mq 1)) (.mul (.var 0) (.add (.const (mq 1)) (.mul (.var 0) (.add (.const (invSucc 1)) (.mul (.var 0) (.add (.const (invSucc 5)) (.mul (.var 0) (.var 1))))))))) (.add (.const (mq 1)) (.mul (.neg (.var 0)) (.add (.const (mq 1)) (.mul (.neg (.var 0)) (.add (.const (invSucc 1)) (.mul (.neg (.var 0)) (.add (.const (invSucc 5)) (.mul (.neg (.var 0)) (.var 2))))))))))
      (e2 := .add (.add (.const (mq 2)) (.mul (.var 0) (.var 0))) (.mul (.mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.var 0)) (.add (.var 1) (.var 2))))
      (fun v => by cering) (fun v => by cering))

theorem sp_sq (z L : Cx) : Eqv (cI * L * z * (cI * L * z)) (-(L * L * (z * z))) := (CE.eqv [z, L] (e1 := .mul (.mul (.mul .ci (.var 1)) (.var 0)) (.mul (.mul .ci (.var 1)) (.var 0)))
      (e2 := .neg (.mul (.mul (.var 1) (.var 1)) (.mul (.var 0) (.var 0))))
      (fun v => by cering) (fun v => by cering))
theorem sp_q4 (X : Cx) : Eqv (X * X * X * X) (X * X * (X * X)) := (CE.eqv [X] (e1 := .mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.var 0))
      (e2 := .mul (.mul (.var 0) (.var 0)) (.mul (.var 0) (.var 0)))
      (fun v => by cering) (fun v => by cering))
theorem sp_main (Zz Ll C S : Cx) :
    Eqv (Zz * Zz * (C * (Ll * Ll) * S)) (C * (ofR (R.ofQ (mq 2)) + -(Ll * Zz) + -(Ll * Zz) * -(Ll * Zz) * S) +
      -(C * ofR (R.ofQ (mq 2))) + Zz * (C * Ll)) := (CE.eqv [Zz, Ll, C, S] (e1 := .mul (.mul (.var 0) (.var 0)) (.mul (.mul (.var 2) (.mul (.var 1) (.var 1))) (.var 3)))
      (e2 := .add (.add (.mul (.var 2) (.add (.add (.const (mq 2)) (.neg (.mul (.var 1) (.var 0)))) (.mul (.mul (.neg (.mul (.var 1) (.var 0))) (.neg (.mul (.var 1) (.var 0)))) (.var 3)))) (.neg (.mul (.var 2) (.const (mq 2))))) (.mul (.var 0) (.mul (.var 2) (.var 1))))
      (fun v => by cering) (fun v => by cering))
theorem sp_cll (C L : Cx) : Eqv (C * L * L) (C * (L * L)) := (CE.eqv [C, L] (e1 := .mul (.mul (.var 0) (.var 1)) (.var 1))
      (e2 := .mul (.var 0) (.mul (.var 1) (.var 1)))
      (fun v => by cering) (fun v => by cering))

theorem sp_piece_alg (z A B C L : Cx) :
    Eqv (z * z * z * z * (C * (L * L * L * L) * (A + B)))
      (C * (ofR (R.ofQ (mq 2)) + cI * L * z * (cI * L * z) + cI * L * z * (cI * L * z) * (cI * L * z) * (cI * L * z) * (A + B)) +
        -(C * ofR (R.ofQ (mq 2))) + z * z * (C * L * L)) := by
  refine eqv_trans (mul_respects (sp_q4 z) (mul_respects (mul_respects (eqv_refl _) (sp_q4 L)) (eqv_refl _)))
    (eqv_trans (sp_main (z * z) (L * L) C (A + B)) (eqv_symm ?_))
  exact add_respects (add_respects (mul_respects (eqv_refl _) (add_respects (add_respects (eqv_refl _) (sp_sq z L))
    (mul_respects (eqv_trans (sp_q4 _) (mul_respects (sp_sq z L) (sp_sq z L))) (eqv_refl _)))) (eqv_refl _))
    (mul_respects (eqv_refl _) (sp_cll C L))

theorem sp_argw (z L : Cx) : Eqv (cI * L * z + ofR (R.ofQ 0)) (cI * L * z) := (CE.eqv [z, L] (e1 := .add (.mul (.mul .ci (.var 1)) (.var 0)) (.const (0)))
      (e2 := .mul (.mul .ci (.var 1)) (.var 0))
      (fun v => by cering) (fun v => by cering))
theorem sp_argmw (z L : Cx) : Eqv (-(cI * L) * z + ofR (R.ofQ 0)) (-(cI * L * z)) := (CE.eqv [z, L] (e1 := .add (.mul (.neg (.mul .ci (.var 1))) (.var 0)) (.const (0)))
      (e2 := .neg (.mul (.mul .ci (.var 1)) (.var 0)))
      (fun v => by cering) (fun v => by cering))
theorem sp_expmw (z L : Cx) : Eqv (-(cI * L) * z) (-(cI * L * z)) := (CE.eqv [z, L] (e1 := .mul (.neg (.mul .ci (.var 1))) (.var 0))
      (e2 := .neg (.mul (.mul .ci (.var 1)) (.var 0)))
      (fun v => by cering) (fun v => by cering))
theorem sp_arg1 (z L : Cx) : Eqv (cI * L * -z + ofR (R.ofQ 0)) (-(cI * L) * z + ofR (R.ofQ 0)) := (CE.eqv [z, L] (e1 := .add (.mul (.mul .ci (.var 1)) (.neg (.var 0))) (.const (0)))
      (e2 := .add (.mul (.neg (.mul .ci (.var 1))) (.var 0)) (.const (0)))
      (fun v => by cering) (fun v => by cering))
theorem sp_arg2 (z L : Cx) : Eqv (-(cI * L) * -z + ofR (R.ofQ 0)) (cI * L * z + ofR (R.ofQ 0)) := (CE.eqv [z, L] (e1 := .add (.mul (.neg (.mul .ci (.var 1))) (.neg (.var 0))) (.const (0)))
      (e2 := .add (.mul (.mul .ci (.var 1)) (.var 0)) (.const (0)))
      (fun v => by cering) (fun v => by cering))
theorem sp_dist_alg (z P H : Cx) : Eqv (z * z * z * z * (P + H)) (z * z * z * z * P + z * z * z * z * H) := (CE.eqv [z, P, H] (e1 := .mul (.mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.var 0)) (.add (.var 1) (.var 2)))
      (e2 := .add (.mul (.mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.var 0)) (.var 1)) (.mul (.mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.var 0)) (.var 2)))
      (fun v => by cering) (fun v => by cering))
theorem sp_nil_alg (z : Cx) :
    Eqv (z * z * z * z * ofR (R.ofQ 0)) (ofR (R.ofQ 0) + -(ofR (R.ofQ 0) * ofR (R.ofQ (mq 2))) + z * z * ofR (R.ofQ 0)) := (CE.eqv [z] (e1 := .mul (.mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.var 0)) (.const (0)))
      (e2 := .add (.add (.const (0)) (.neg (.mul (.const (0)) (.const (mq 2))))) (.mul (.mul (.var 0) (.var 0)) (.const (0))))
      (fun v => by cering) (fun v => by cering))
theorem sp_cons_alg (z P H Xp Xs C L M0 M2 : Cx) :
    Eqv (Xp + -(C * ofR (R.ofQ (mq 2))) + z * z * (C * L * L) + (Xs + -(M0 * ofR (R.ofQ (mq 2))) + z * z * M2))
      (Xp + Xs + -((C + M0) * ofR (R.ofQ (mq 2))) + z * z * (C * L * L + M2)) := (CE.eqv [z, P, H, Xp, Xs, C, L, M0, M2] (e1 := .add (.add (.add (.var 3) (.neg (.mul (.var 5) (.const (mq 2))))) (.mul (.mul (.var 0) (.var 0)) (.mul (.mul (.var 5) (.var 6)) (.var 6)))) (.add (.add (.var 4) (.neg (.mul (.var 7) (.const (mq 2))))) (.mul (.mul (.var 0) (.var 0)) (.var 8))))
      (e2 := .add (.add (.add (.var 3) (.var 4)) (.neg (.mul (.add (.var 5) (.var 7)) (.const (mq 2))))) (.mul (.mul (.var 0) (.var 0)) (.add (.mul (.mul (.var 5) (.var 6)) (.var 6)) (.var 8))))
      (fun v => by cering) (fun v => by cering))

/-- **`e^w + e^{−w} = 2 + w² + w⁴(S₄(w) + S₄(−w))`.** -/
theorem sp_cosh4 (w : Cx) :
    Eqv (exp w + exp (-w)) (ofR (R.ofQ (mq 2)) + w * w + w * w * w * w * (rsS4 w + rsS4 (-w))) :=
  eqv_trans (add_respects (sp_exp4 w) (sp_exp4 (-w))) (sp_cosh_alg w _ _)

/-! ## Constants and sums of entire functions -/

theorem spConstD {D : Cx → Prop} (c : Cx) :
    HasDerivOnD D (fun _ _ => c) (fun _ _ => ofR (R.ofQ 0)) (fun _ => 0) := by
  intro k z h _ _ _
  have e : Eqv (c + -c + -(ofR (R.ofQ 0) * h)) (ofR (R.ofQ 0)) :=
    CE.eqv [c, h] (e1 := .add (.add (.var 0) (.neg (.var 0))) (.neg (.mul (.const 0) (.var 1)))) (e2 := .const 0)
      (fun v => by cering) (fun v => by cering)
  exact R.le_of_eqv_of_le (norm_zero_eqv e) (R.mul_nonneg (R.ofQ_le (invSucc_nonneg _)) (norm_nonneg _))

/-- **A constant is entire.** -/
def Ent.cst (c : Cx) {B : Nat} (hB : R.Le (norm c) (R.ofQ (mq B))) : Ent (fun _ => c) (fun _ => ofR (R.ofQ 0)) where
  ω _ := fun _ => 0
  B _ := B
  B' _ := 0
  der _ := spConstD c
  bF _ _ _ := hB
  bF' _ _ _ := norm_ofR0
  eF _ := eqv_refl _
  eF' _ := eqv_refl _

/-- **A sum of entire functions is entire.** -/
def Ent.add {F F' G G' : Cx → Cx} (E1 : Ent F F') (E2 : Ent G G') :
    Ent (fun z => F z + G z) (fun z => F' z + G' z) where
  ω S := fun k => E1.ω S (2 * k + 1) + E2.ω S (2 * k + 1)
  B S := E1.B S + E2.B S
  B' S := E1.B' S + E2.B' S
  der S := addD (E1.der S) (E2.der S)
  bF S w hw := bd_add (E1.bF S w hw) (E2.bF S w hw)
  bF' S w hw := bd_add (E1.bF' S w hw) (E2.bF' S w hw)
  eF e := add_respects (E1.eF e) (E2.eF e)
  eF' e := add_respects (E1.eF' e) (E2.eF' e)

/-- `‖q‖ ≤ |num q|`. -/
theorem spq_bd (q : Q) : R.Le (norm (ofR (R.ofQ q))) (R.ofQ (mq q.num.natAbs)) := by
  refine R.le_of_eqv_of_le (norm_ofR _) (R.abs_ofQ_le ?_)
  unfold Q.Le Q.abs mq ofInt
  show ((q.num.natAbs : Int)) * ((1 : Nat) : Int) ≤ ((q.num.natAbs : Nat) : Int) * (q.den : Int)
  have h1 : ((1 : Nat) : Int) ≤ (q.den : Int) := Int.ofNat_le.2 q.den_pos
  exact Int.mul_le_mul_of_nonneg_left h1 (Int.natCast_nonneg _)

/-! ## One frequency -/

/-- The frequency `iλ`. -/
abbrev spFr (l : Q) : Cx := cI * ofR (R.ofQ l)

/-- The constant `c λ⁴`. -/
abbrev spK (l c : Q) : Cx := ofR (R.ofQ c) * (ofR (R.ofQ l) * ofR (R.ofQ l) * ofR (R.ofQ l) * ofR (R.ofQ l))

/-- One term `c λ⁴ (S₄(iλz) + S₄(−iλz))`. -/
def spP (l c : Q) (z : Cx) : Cx :=
  spK l c * (rsS4 (spFr l * z + ofR (R.ofQ 0)) + rsS4 (-spFr l * z + ofR (R.ofQ 0)))

/-- Its derivative (the form produced by `Ent.mul`, `Ent.add`, `Ent.affine`). -/
def spP' (l c : Q) (z : Cx) : Cx :=
  ofR (R.ofQ 0) * (rsS4 (spFr l * z + ofR (R.ofQ 0)) + rsS4 (-spFr l * z + ofR (R.ofQ 0))) +
    spK l c * (rsS4' (spFr l * z + ofR (R.ofQ 0)) * spFr l + rsS4' (-spFr l * z + ofR (R.ofQ 0)) * -spFr l)

theorem spFr_bd (l : Q) : R.Le (norm (spFr l)) (R.ofQ (mq (1 * l.num.natAbs))) := bd_mul norm_cI (spq_bd l)

theorem spK_bd (l c : Q) : R.Le (norm (spK l c)) (R.ofQ (mq (c.num.natAbs *
    (l.num.natAbs * l.num.natAbs * l.num.natAbs * l.num.natAbs)))) :=
  bd_mul (spq_bd c) (bd_mul (bd_mul (bd_mul (spq_bd l) (spq_bd l)) (spq_bd l)) (spq_bd l))

/-- **One term is entire.** -/
def spPEnt (l c : Q) : Ent (spP l c) (spP' l c) :=
  (Ent.cst (spK l c) (spK_bd l c)).mul ((rsS4Ent.affine (spFr l) (ofR (R.ofQ 0)) (spFr_bd l) norm_ofR0).add
    (rsS4Ent.affine (-spFr l) (ofR (R.ofQ 0)) (bd_neg (spFr_bd l)) norm_ofR0))

/-- The exponential side of one term: `c (e^{iλz} + e^{−iλz})`. -/
def spX (l c : Q) (z : Cx) : Cx := ofR (R.ofQ c) * (exp (spFr l * z) + exp (-spFr l * z))

/-- **`z⁴·c λ⁴(S₄(iλz) + S₄(−iλz)) = c(e^{iλz} + e^{−iλz}) − 2c + c λ² z²`.** -/
theorem spP_closed (l c : Q) (z : Cx) :
    Eqv (z * z * z * z * spP l c z)
      (spX l c z + -(ofR (R.ofQ c) * ofR (R.ofQ (mq 2))) + z * z * (ofR (R.ofQ c) * ofR (R.ofQ l) * ofR (R.ofQ l))) := by
  have hA : Eqv (rsS4 (spFr l * z + ofR (R.ofQ 0))) (rsS4 (spFr l * z)) := rsS4_resp (sp_argw z _)
  have hB : Eqv (rsS4 (-spFr l * z + ofR (R.ofQ 0))) (rsS4 (-(spFr l * z))) := rsS4_resp (sp_argmw z _)
  have hE : Eqv (exp (-spFr l * z)) (exp (-(spFr l * z))) := exp_respects (sp_expmw z _)
  have h1 : Eqv (exp (spFr l * z) + exp (-spFr l * z))
      (ofR (R.ofQ (mq 2)) + spFr l * z * (spFr l * z) + spFr l * z * (spFr l * z) * (spFr l * z) * (spFr l * z) *
        (rsS4 (spFr l * z + ofR (R.ofQ 0)) + rsS4 (-spFr l * z + ofR (R.ofQ 0)))) :=
    eqv_trans (add_respects (eqv_refl _) hE) (eqv_trans (sp_cosh4 _)
      (add_respects (eqv_refl _) (mul_respects (eqv_refl _) (add_respects (eqv_symm hA) (eqv_symm hB)))))
  have hP : Eqv (z * z * z * z * spP l c z)
      (ofR (R.ofQ c) * (ofR (R.ofQ (mq 2)) + spFr l * z * (spFr l * z) + spFr l * z * (spFr l * z) * (spFr l * z) *
        (spFr l * z) * (rsS4 (spFr l * z + ofR (R.ofQ 0)) + rsS4 (-spFr l * z + ofR (R.ofQ 0)))) +
        -(ofR (R.ofQ c) * ofR (R.ofQ (mq 2))) + z * z * (ofR (R.ofQ c) * ofR (R.ofQ l) * ofR (R.ofQ l))) := sp_piece_alg z _ _ _ _
  exact eqv_trans hP (add_respects (add_respects (mul_respects (eqv_refl _) (eqv_symm h1)) (eqv_refl _)) (eqv_refl _))

theorem spP_even (l c : Q) (z : Cx) : Eqv (spP l c (-z)) (spP l c z) := by
  have h1 : Eqv (rsS4 (spFr l * -z + ofR (R.ofQ 0))) (rsS4 (-spFr l * z + ofR (R.ofQ 0))) := rsS4_resp (sp_arg1 z _)
  have h2 : Eqv (rsS4 (-spFr l * -z + ofR (R.ofQ 0))) (rsS4 (spFr l * z + ofR (R.ofQ 0))) := rsS4_resp (sp_arg2 z _)
  refine mul_respects (eqv_refl _) (eqv_trans (add_respects h1 h2) ?_)
  exact CE.eqv [rsS4 (-spFr l * z + ofR (R.ofQ 0)), rsS4 (spFr l * z + ofR (R.ofQ 0))]
    (e1 := .add (.var 0) (.var 1)) (e2 := .add (.var 1) (.var 0)) (fun v => by cering) (fun v => by cering)

/-! ## Finite sums of frequencies -/

/-- **The spectral weight** `H = Σ_j c_j λ_j⁴ (S₄(iλ_j z) + S₄(−iλ_j z))` of a list of `(λ_j, c_j)`. -/
def spH : List (Q × Q) → Cx → Cx
  | [], _ => ofR (R.ofQ 0)
  | p :: L, z => spP p.1 p.2 z + spH L z

/-- Its derivative. -/
def spH' : List (Q × Q) → Cx → Cx
  | [], _ => ofR (R.ofQ 0)
  | p :: L, z => spP' p.1 p.2 z + spH' L z

/-- **`H` is entire.** -/
def spHEnt : (L : List (Q × Q)) → Ent (spH L) (spH' L)
  | [] => Ent.cst (ofR (R.ofQ 0)) norm_ofR0
  | p :: L => (spPEnt p.1 p.2).add (spHEnt L)

/-- The exponential side `Σ c_j (e^{iλ_j z} + e^{−iλ_j z})`. -/
def spXs : List (Q × Q) → Cx → Cx
  | [], _ => ofR (R.ofQ 0)
  | p :: L, z => spX p.1 p.2 z + spXs L z

/-- `Σ c_j`. -/
def spM0 : List (Q × Q) → Cx
  | [] => ofR (R.ofQ 0)
  | p :: L => ofR (R.ofQ p.2) + spM0 L

/-- `Σ c_j λ_j²`. -/
def spM2 : List (Q × Q) → Cx
  | [] => ofR (R.ofQ 0)
  | p :: L => ofR (R.ofQ p.2) * ofR (R.ofQ p.1) * ofR (R.ofQ p.1) + spM2 L

/-- **`z⁴ H(z) = Σ c_j(e^{iλ_j z} + e^{−iλ_j z}) − 2Σc_j + z²Σc_jλ_j²`.** -/
theorem spH_closed : ∀ (L : List (Q × Q)) (z : Cx),
    Eqv (z * z * z * z * spH L z) (spXs L z + -(spM0 L * ofR (R.ofQ (mq 2))) + z * z * spM2 L)
  | [], z => sp_nil_alg z
  | p :: L, z => by
    have hd : Eqv (z * z * z * z * spH (p :: L) z) (z * z * z * z * spP p.1 p.2 z + z * z * z * z * spH L z) := sp_dist_alg z _ _
    refine eqv_trans hd (eqv_trans (add_respects (spP_closed p.1 p.2 z) (spH_closed L z)) ?_)
    exact sp_cons_alg z (spP p.1 p.2 z) (spH L z) _ _ _ _ _ _

/-- **`H` is even.** -/
theorem spH_even : ∀ (L : List (Q × Q)) (z : Cx), Eqv (spH L (-z)) (spH L z)
  | [], _ => eqv_refl _
  | p :: L, z => add_respects (spP_even p.1 p.2 z) (spH_even L z)

/-! ## The class -/

/-- **A spectral weight**: frequencies `(λ_j, c_j)` with `Σ c_j λ_j² = 0`. -/
structure Spec where
  L : List (Q × Q)
  m2 : Eqv (spM2 L) (ofR (R.ofQ 0))

/-- `c₀ = −2Σ c_j`. -/
abbrev Spec.c0 (S : Spec) : Cx := -(spM0 S.L * ofR (R.ofQ (mq 2)))

/-- **`z⁴ H(z) = c₀ + Σ_j c_j (e^{iλ_j z} + e^{−iλ_j z})`.** -/
theorem spec_closed (S : Spec) (z : Cx) : Eqv (z * z * z * z * spH S.L z) (spXs S.L z + S.c0) := by
  refine eqv_trans (spH_closed S.L z) ?_
  have h0 : Eqv (z * z * spM2 S.L) (ofR (R.ofQ 0)) :=
    eqv_trans (mul_respects (eqv_refl _) S.m2) (CE.eqv [z] (e1 := .mul (.mul (.var 0) (.var 0)) (.const 0))
      (e2 := .const 0) (fun v => by cering) (fun v => by cering))
  refine eqv_trans (add_respects (eqv_refl _) h0) ?_
  exact CE.eqv [spXs S.L z, spM0 S.L] (e1 := .add (.add (.var 0) (.neg (.mul (.var 1) (.const (mq 2))))) (.const 0))
    (e2 := .add (.var 0) (.neg (.mul (.var 1) (.const (mq 2))))) (fun v => by cering) (fun v => by cering)

end Cx

end TDLean.Constructive
