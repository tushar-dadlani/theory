/-
  TDLean.Constructive.CxWeilRHModel -- **W876: a global monic polynomial model of `ξ` on a big disc** (Move 7,
  stage 4, route M step 4, obstacle O1).

  For any centre `c` and radius `R₁ + 1`, any accuracy `1/(A+1)`: a monic polynomial `p` and a scale `κ = 1/(K+1)`
  with **`‖ξ(w) − κ p(w − c)‖ ≤ 1/(A+1)` on `‖w − c‖ ≤ R₁ + 1`** (`Cx.xi_modelW`). The entire function
  `u ↦ ξ((4R₁+4)u + c)` (`Cx.Ent.affine`) is modelled on `‖u‖ ≤ 1/4` by the monic Taylor model of `Cx.poly_approx`,
  and the model is rescaled to the variable `w − c` by `Cx.presc` (still monic). The constants (degree, scale) are
  only claimed to exist.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxWeilRHOff
import TDLean.Constructive.CxEFShift
import TDLean.Constructive.CxPdil
import TDLean.Constructive.CxPolyApprox
import TDLean.Constructive.CxWeilRHRes

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem norm_ofR_mq (n : Nat) : R.Le (norm (ofR (R.ofQ (mq n)))) (R.ofQ (mq n)) :=
  R.le_of_eqv (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (R.ofQ_le (ofInt_nonneg _))))

theorem norm_ofR_inv (n : Nat) : R.Le (norm (ofR (R.ofQ (invSucc n)))) (R.ofQ (invSucc n)) :=
  R.le_of_eqv (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (R.ofQ_le (invSucc_nonneg _))))

theorem bDB0 {w : Cx} (h : DB (ctr 0 0) 0 w) : Ball 4 w :=
  R.le_trans (R.le_of_eqv (norm_respects (eqv_symm (wsub0 w)))) (db_le4 h)

theorem bDS0 {w : Cx} (h : DS (ctr 0 0) 0 w) : Ball 4 w :=
  R.le_trans (R.le_of_eqv (norm_respects (eqv_symm (wsub0 w)))) (ds_le4 h)

/-- `λ(μ v) + c = w` for `v = w − c`, `λμ = 1`. -/
theorem xm_alg (L : Nat) (w c : Cx) :
    Eqv (ofR (R.ofQ (mq (L + 1))) * (ofR (R.ofQ (invSucc L)) * (w + -c)) + c) w := by
  have e1 : Eqv (ofR (R.ofQ (mq (L + 1))) * (ofR (R.ofQ (invSucc L)) * (w + -c)) + c)
      ((ofR (R.ofQ (mq (L + 1))) * ofR (R.ofQ (invSucc L))) * (w + -c) + c) :=
    add_respects (bc_assoc _ _ _) (eqv_refl _)
  have e2 : Eqv (ofR (R.ofQ (mq (L + 1))) * ofR (R.ofQ (invSucc L))) (ofR (R.ofQ 1)) :=
    eqv_trans (eqv_symm (ofR_mul' _ _)) ⟨R.eqv_trans (ofQ_mulE _ _) (R.ofQ_eqv (me_one L)), R.eqv_refl _⟩
  have e3 : Eqv (ofR (R.ofQ 1) * (w + -c) + c) w :=
    CE.eqv [w, c] (e1 := .add (.mul (.const 1) (.add (.var 0) (.neg (.var 1)))) (.var 1)) (e2 := .var 0)
      (fun v => by cering) (fun v => by cering)
  exact eqv_trans e1 (eqv_trans (add_respects (mul_respects e2 (eqv_refl _)) (eqv_refl _)) e3)

theorem xm_q (R1 : Nat) : Q.Le (invSucc (4 * R1 + 3) * mq (R1 + 1)) (invSucc 3) :=
  Q.le_trans (Q.le_of_eqv (Q.mul_comm _ _)) (qmi_le (by omega))

theorem xm_err (A BS : Nat) :
    R.Le (R.ofQ (cR 0 BS (128 * BS * (2 * A + 1 + 1)) + cR 0 BS (128 * BS * (2 * A + 1 + 1))) + R.ofQ (invSucc (2 * A + 1)))
      (R.ofQ (invSucc A)) := by
  have h1 : Q.Le (cR 0 BS (128 * BS * (2 * A + 1 + 1)) + cR 0 BS (128 * BS * (2 * A + 1 + 1))) (invSucc (2 * A + 1)) :=
    Q.le_trans (cR_le BS _) (qmi_le (Nat.le_succ _))
  exact R.le_trans (R.le_of_eqv R.ofQ_add) (R.ofQ_le (Q.le_trans (Q.add_le_add h1 (Q.le_refl _))
    (Q.le_of_eqv (invSucc_double A))))

/-- **A global monic model of `ξ`**: on `‖w − c‖ ≤ R₁ + 1`, `‖ξ(w) − κ p(w − c)‖ ≤ 1/(A+1)`, `p` monic of degree `N`,
  `κ = 1/(K+1)`. -/
theorem xi_modelW (c : Cx) {Bc : Nat} (hc : R.Le (norm c) (R.ofQ (mq Bc))) (R1 A : Nat) :
    ∃ (N K : Nat) (p : List Cx) (_hlen : p.length = N + 1) (_hlead : Eqv (pcoef p N) (ofR (R.ofQ 1))),
      ∀ w, R.Le (norm (w + -c)) (R.ofQ (mq (R1 + 1))) →
        R.Le (norm (Xi w + -Hp c (ofR (R.ofQ (invSucc K))) p w)) (R.ofQ (invSucc A)) := by
  let E' := xiEnt.affine (ofR (R.ofQ (mq (4 * R1 + 3 + 1)))) c (norm_ofR_mq _) hc
  let hFuc : ∀ k z w, DS (ctr 0 0) 0 z → DS (ctr 0 0) 0 w → R.Le (norm (z + -w)) (R.ofQ (invSucc (E'.ωu 4 k))) →
      R.Le (norm (Xi (ofR (R.ofQ (mq (4 * R1 + 3 + 1))) * z + c) + -Xi (ofR (R.ofQ (mq (4 * R1 + 3 + 1))) * w + c)))
        (R.ofQ (invSucc k)) := fun k z w hz hw h => E'.uc 4 k z w (bDS0 hz) (bDS0 hw) h
  let hFB : ∀ w, DS (ctr 0 0) 0 w → R.Le (norm (Xi (ofR (R.ofQ (mq (4 * R1 + 3 + 1))) * w + c))) (R.ofQ (mq (E'.B 4))) :=
    fun w hw => E'.bF 4 w (bDS0 hw)
  let N := 128 * E'.B 4 * (2 * A + 1 + 1)
  let q := mpoly (tcoef hFuc hFB) (2 * A + 1) N
  refine ⟨N, kres (2 * A + 1) (4 * R1 + 3) N, presc (4 * R1 + 3) N q,
    by rw [presc_length]; exact mpoly_length _ _ _, presc_lead _ _ (mpoly_lead _ _ _), ?_⟩
  intro w hw
  have hu : R.Le (norm (ofR (R.ofQ (invSucc (4 * R1 + 3))) * (w + -c) + -ctr 0 0)) (R.ofQ (invSucc (4 * 0 + 3))) :=
    R.le_trans (R.le_of_eqv (norm_respects (wsub0 _))) (R.le_trans (norm_mul_le _ _) (R.le_trans
      (rmul_le2 (norm_ofR_inv _) hw (R.ofQ_le (invSucc_nonneg _)) (norm_nonneg _))
      (R.le_trans (R.le_of_eqv (ofQ_mulE _ _)) (R.ofQ_le (xm_q R1)))))
  have pa := poly_approx (m := 0) (z0 := ctr 0 0) hu (F := fun z => Xi (ofR (R.ofQ (mq (4 * R1 + 3 + 1))) * z + c))
    (F' := fun z => Xid (ofR (R.ofQ (mq (4 * R1 + 3 + 1))) * z + c) * ofR (R.ofQ (mq (4 * R1 + 3 + 1))))
    (fun n a h ha hah hh => E'.der 4 n a h (bDB0 ha) (bDB0 hah) hh) E'.eF E'.eF'
    (fun w hw => E'.bF 4 w (bDB0 hw)) (fun w hw => E'.bF' 4 w (bDB0 hw)) hFuc hFB (2 * A + 1) N
  have e : Eqv (Xi w + -Hp c (ofR (R.ofQ (invSucc (kres (2 * A + 1) (4 * R1 + 3) N)))) (presc (4 * R1 + 3) N q) w)
      (Xi (ofR (R.ofQ (mq (4 * R1 + 3 + 1))) * (ofR (R.ofQ (invSucc (4 * R1 + 3))) * (w + -c)) + c) +
        -(ofR (R.ofQ (invSucc (2 * A + 1))) * peval q (ofR (R.ofQ (invSucc (4 * R1 + 3))) * (w + -c) + -ctr 0 0))) :=
    add_respects (Xi_respects (eqv_symm (xm_alg _ w c))) (neg_respects (eqv_trans (presc_eval _ _ _ q (w + -c))
      (mul_respects (eqv_refl _) (peval_respects_arg _ (eqv_symm (wsub0 _))))))
  exact R.le_trans (R.le_of_eqv (norm_respects e)) (R.le_trans pa (xm_err A (E'.B 4)))

end Cx

end TDLean.Constructive
