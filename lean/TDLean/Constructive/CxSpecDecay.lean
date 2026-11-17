/-
  TDLean.Constructive.CxSpecDecay -- **W909: admissible weights; the decay of spectral weights** (move 10).

  * **`Cx.AdmW`**: the interface the explicit-formula chain uses for a weight `H` (in the variable `z`, with
    `h(γ) = H(γ)` at the zeros): entire with data, even, and `‖H(z)‖(1 + x²)² ≤ C_H` on the strip `|Im z| ≤ 1` (the
    only region in which the chain reads the decay of the weight).
  * `Cx.spX_bd`, `Cx.spXs_bd`, `Cx.spM0_bd`: `‖c(e^{iλz} + e^{−iλz})‖ ≤ 4|c| e^{|λ|}` on the strip, summed;
  * **`Cx.spec_decay`**: for a spectral weight (`Cx.Spec`, W908), `‖H(z)‖(1 + x²)² ≤ 64 K_S + 25 B_S` for `|Im z| ≤ 1`
    (`|z| > 1`: from `z⁴H = c₀ + Σ c_j(e^{iλ_j z} + e^{−iλ_j z})` and `‖ab‖ ≥ ½‖a‖‖b‖`; `|z| < 2`: the `Ent` bound);
  * **`Cx.Spec.adm`**: every spectral weight is admissible.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxSpecWt

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- **An admissible weight** for the explicit formula. -/
structure AdmW where
  H : Cx → Cx
  H' : Cx → Cx
  ent : Ent H H'
  even : ∀ z, Eqv (H (-z)) (H z)
  CH : Nat
  dec : ∀ z, R.Le (R.abs z.im) (R.ofQ (mq 1)) →
    R.Le (norm (H z) * ((R.ofQ 1 + z.re * z.re) * (R.ofQ 1 + z.re * z.re))) (R.ofQ (mq CH))

/-! ## Bounds for the exponential side -/

/-- `e^B` as a natural bound. -/
abbrev spEB (B : Nat) : Nat := R.bound (R.exp (R.ofQ (mq B)))

theorem sp_exp_le {x : R} {B : Nat} (h : R.Le x (R.ofQ (mq B))) : R.Le (R.exp x) (R.ofQ (mq (spEB B))) :=
  R.le_trans (R.exp_mono h) (R.le_trans (R.le_abs_self' _) (R.abs_le_bound _))

theorem sp_re_pos (l : Q) (z : Cx) : R.Eqv (spFr l * z).re (-(R.ofQ l * z.im)) :=
  RE.eqv [R.ofQ l, z.re, z.im]
    (e1 := .add (.mul (.add (.mul (.const 0) (.var 0)) (.neg (.mul (.const 1) (.const 0)))) (.var 1))
      (.neg (.mul (.add (.mul (.const 0) (.const 0)) (.mul (.const 1) (.var 0))) (.var 2))))
    (e2 := .neg (.mul (.var 0) (.var 2))) fun v => by qrc

theorem sp_re_neg (l : Q) (z : Cx) : R.Eqv (-spFr l * z).re (R.ofQ l * z.im) :=
  RE.eqv [R.ofQ l, z.re, z.im]
    (e1 := .add (.mul (.neg (.add (.mul (.const 0) (.var 0)) (.neg (.mul (.const 1) (.const 0))))) (.var 1))
      (.neg (.mul (.neg (.add (.mul (.const 0) (.const 0)) (.mul (.const 1) (.var 0)))) (.var 2))))
    (e2 := .mul (.var 0) (.var 2)) fun v => by qrc

theorem sp_ly_le (l : Q) {y : R} (hy : R.Le (R.abs y) (R.ofQ (mq 1))) :
    R.Le (R.abs (R.ofQ l * y)) (R.ofQ (mq l.num.natAbs)) := by
  have hl : R.Le (R.abs (R.ofQ l)) (R.ofQ (mq l.num.natAbs)) :=
    R.le_of_eqv_of_le (R.eqv_symm (norm_ofR _)) (spq_bd l)
  exact R.le_trans (R.le_of_eqv (R.abs_mul_eqv _ _)) (R.le_trans (R.mul_le_mul_left' (R.abs_nonneg _) hy)
    (R.le_trans (R.le_of_eqv (RE.eqv [R.abs (R.ofQ l)] (e1 := .mul (.var 0) (.const (mq 1))) (e2 := .var 0)
      fun v => by qrc)) hl))

/-- **`‖c(e^{iλz} + e^{−iλz})‖ ≤ 4|c|e^{|λ|}`** for `|Im z| ≤ 1`. -/
theorem spX_bd (l c : Q) {z : Cx} (hy : R.Le (R.abs z.im) (R.ofQ (mq 1))) :
    R.Le (norm (spX l c z)) (R.ofQ (mq (c.num.natAbs * (2 * spEB l.num.natAbs + 2 * spEB l.num.natAbs)))) := by
  have hb := sp_ly_le l hy
  have h1 : R.Le (spFr l * z).re (R.ofQ (mq l.num.natAbs)) :=
    R.le_trans (R.le_of_eqv (sp_re_pos l z)) (R.le_trans (R.neg_le_abs _) hb)
  have h2 : R.Le (-spFr l * z).re (R.ofQ (mq l.num.natAbs)) :=
    R.le_trans (R.le_of_eqv (sp_re_neg l z)) (R.le_trans (R.le_abs_self' _) hb)
  have e1 : R.Le (norm (exp (spFr l * z))) (R.ofQ (mq (2 * spEB l.num.natAbs))) :=
    R.le_trans (norm_exp_le2 _) (R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg 2) (sp_exp_le h1))
      (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq 2)) (.const (mq (spEB l.num.natAbs))))
        (e2 := .const (mq (2 * spEB l.num.natAbs))) fun v => by qr2)))
  have e2 : R.Le (norm (exp (-spFr l * z))) (R.ofQ (mq (2 * spEB l.num.natAbs))) :=
    R.le_trans (norm_exp_le2 _) (R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg 2) (sp_exp_le h2))
      (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq 2)) (.const (mq (spEB l.num.natAbs))))
        (e2 := .const (mq (2 * spEB l.num.natAbs))) fun v => by qr2)))
  exact bd_mul (spq_bd c) (bd_add e1 e2)

/-- The bound of the exponential side. -/
def spXB : List (Q × Q) → Nat
  | [] => 0
  | p :: L => p.2.num.natAbs * (2 * spEB p.1.num.natAbs + 2 * spEB p.1.num.natAbs) + spXB L

/-- `Σ |c_j|`. -/
def spMB : List (Q × Q) → Nat
  | [] => 0
  | p :: L => p.2.num.natAbs + spMB L

theorem spXs_bd : ∀ (L : List (Q × Q)) {z : Cx}, R.Le (R.abs z.im) (R.ofQ (mq 1)) →
    R.Le (norm (spXs L z)) (R.ofQ (mq (spXB L)))
  | [], _, _ => norm_ofR0
  | p :: L, _, hy => bd_add (spX_bd p.1 p.2 hy) (spXs_bd L hy)

theorem spM0_bd : ∀ (L : List (Q × Q)), R.Le (norm (spM0 L)) (R.ofQ (mq (spMB L)))
  | [] => norm_ofR0
  | p :: L => bd_add (spq_bd p.2) (spM0_bd L)

/-- The bound of `z⁴H` on the strip. -/
theorem spq2 : R.Le (norm (ofR (R.ofQ (mq 2)))) (R.ofQ (mq 2)) :=
  R.le_of_eqv_of_le (norm_ofR _) (R.abs_ofQ_le (by unfold Q.Le Q.abs mq ofInt; decide))

abbrev Spec.KS (S : Spec) : Nat := spXB S.L + spMB S.L * 2

theorem spec_z4_bd (S : Spec) {z : Cx} (hy : R.Le (R.abs z.im) (R.ofQ (mq 1))) :
    R.Le (norm (z * z * z * z * spH S.L z)) (R.ofQ (mq S.KS)) :=
  R.le_of_eqv_of_le (norm_respects (spec_closed S z))
    (bd_add (spXs_bd S.L hy) (bd_neg (bd_mul (spM0_bd S.L) spq2)))

/-! ## The decay -/

/-- The bound of `H` on `‖z‖ ≤ 2`. -/
abbrev Spec.B2 (S : Spec) : Nat := (spHEnt S.L).B 2

/-- **The decay constant** `64 K_S + 25 B_S`. -/
abbrev Spec.CH (S : Spec) : Nat := 64 * S.KS + 25 * S.B2

theorem sp_x2_le (z : Cx) : R.Le (z.re * z.re) (norm z * norm z) :=
  R.le_trans (R.le_abs_self' _) (R.le_trans (R.le_of_eqv (R.abs_mul_eqv _ _))
    (rmul_le2 (abs_re_le z) (abs_re_le z) (norm_nonneg z) (R.abs_nonneg _)))

theorem sp_x2_nn (z : Cx) : R.Le (R.ofQ 0) (R.ofQ 1 + z.re * z.re) :=
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .add (.const 0) (.const 0)) fun v => by simp only [RE.ev]; decide))
    (R.add_le_add (R.ofQ_le (by decide)) (R.mul_self_nonneg _))

/-- The far case: `‖z‖ > 1`. -/
theorem spec_far (L : List (Q × Q)) {K : Nat} {z : Cx} (hb : R.Le (norm (z * z * z * z * spH L z)) (R.ofQ (mq K)))
    (h : R.Lt (R.ofQ 1) (norm z)) :
    R.Le (norm (spH L z) * ((R.ofQ 1 + z.re * z.re) * (R.ofQ 1 + z.re * z.re))) (R.ofQ (mq (64 * K))) := by
  have g1 := norm_mul_ge (z * z * z * z) (spH L z)
  have g2 := norm_mul_ge (z * z * z) z
  have g3 := norm_mul_ge (z * z) z
  have g4 := norm_mul_ge z z
  have hx := sp_x2_le z
  have hX0 := sp_x2_nn z
  have nz := norm_nonneg z
  have nH := norm_nonneg (spH L z)
  have h1 : R.Le (R.ofQ 1) (norm z * norm z) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 1) (e2 := .mul (.const 1) (.const 1)) fun v => by
      simp only [RE.ev]; decide)) (rmul_le2 (R.le_of_lt h) (R.le_of_lt h) nz (R.ofQ_le (by decide)))
  have hX : R.Le (R.ofQ 1 + z.re * z.re) (norm z * norm z + norm z * norm z) := R.add_le_add h1 hx
  generalize norm (z * z * z * z * spH L z) = W at g1 hb
  generalize norm (z * z * z * z) = A4 at g1 g2
  generalize norm (z * z * z) = A3 at g2 g3
  generalize norm (z * z) = A2 at g3 g4
  generalize norm (spH L z) = Hn at g1 nH ⊢
  generalize norm z = N at g2 g3 g4 h1 hx nz hX
  generalize R.ofQ 1 + z.re * z.re = X at hX hX0 ⊢
  have hh : R.Le (R.ofQ 0) (R.ofQ (invSucc 1)) := R.ofQ_le (invSucc_nonneg 1)
  have s3 : R.Le (R.ofQ (invSucc 1) * (R.ofQ (invSucc 1) * (N * N) * N)) A3 :=
    R.le_trans (R.mul_le_mul_left' hh (R.mul_le_mul_nonneg g4 nz)) g3
  have s4 : R.Le (R.ofQ (invSucc 1) * (R.ofQ (invSucc 1) * (R.ofQ (invSucc 1) * (N * N) * N) * N)) A4 :=
    R.le_trans (R.mul_le_mul_left' hh (R.mul_le_mul_nonneg s3 nz)) g2
  have s5 : R.Le (R.ofQ (invSucc 1) * (R.ofQ (invSucc 1) * (R.ofQ (invSucc 1) * (R.ofQ (invSucc 1) * (N * N) * N) * N) * Hn))
      (R.ofQ (mq K)) :=
    R.le_trans (R.mul_le_mul_left' hh (R.mul_le_mul_nonneg s4 nH)) (R.le_trans g1 hb)
  have hNN : R.Le (R.ofQ 0) (N * N + N * N) := R.le_trans hX0 hX
  have hXX : R.Le (X * X) ((N * N + N * N) * (N * N + N * N)) := rmul_le2 hX hX hNN hX0
  refine R.le_trans (R.mul_le_mul_left' nH hXX) (R.le_trans (R.le_of_eqv ?_)
    (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 64)) s5) (R.le_of_eqv ?_)))
  · exact RE.eqv [Hn, N] (e1 := .mul (.var 0) (.mul (.add (.mul (.var 1) (.var 1)) (.mul (.var 1) (.var 1)))
        (.add (.mul (.var 1) (.var 1)) (.mul (.var 1) (.var 1)))))
      (e2 := .mul (.const (mq 64)) (.mul (.const (invSucc 1)) (.mul (.mul (.const (invSucc 1)) (.mul (.mul (.const (invSucc 1))
        (.mul (.mul (.const (invSucc 1)) (.mul (.var 1) (.var 1))) (.var 1))) (.var 1))) (.var 0)))) fun v => by qrc
  · exact RE.eqv [] (e1 := .mul (.const (mq 64)) (.const (mq K))) (e2 := .const (mq (64 * K))) fun v => by qr2

/-- The near case: `‖z‖ < 2`. -/
theorem spec_near (S : Spec) {z : Cx} (h : R.Lt (norm z) (R.ofQ (mq 2))) :
    R.Le (norm (spH S.L z) * ((R.ofQ 1 + z.re * z.re) * (R.ofQ 1 + z.re * z.re))) (R.ofQ (mq (S.B2 * 25))) := by
  have hs : R.Le (norm (spH S.L z)) (R.ofQ (mq S.B2)) := (spHEnt S.L).bF 2 z (R.le_of_lt h)
  have nz := norm_nonneg z
  have hx := sp_x2_le z
  have hX0 := sp_x2_nn z
  have h4 : R.Le (norm z * norm z) (R.ofQ (mq 4)) :=
    R.le_trans (rmul_le2 (R.le_of_lt h) (R.le_of_lt h) (R.ofQ_le (ofInt_nonneg 2)) nz)
      (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq 2)) (.const (mq 2))) (e2 := .const (mq 4)) fun v => by
        simp only [RE.ev]; decide))
  have h5 : R.Le (R.ofQ 1 + z.re * z.re) (R.ofQ (mq 5)) :=
    R.le_trans (R.add_le_add (R.le_refl _) (R.le_trans hx h4)) (R.le_of_eqv (RE.eqv []
      (e1 := .add (.const 1) (.const (mq 4))) (e2 := .const (mq 5)) fun v => by qr2))
  have h25 : R.Le ((R.ofQ 1 + z.re * z.re) * (R.ofQ 1 + z.re * z.re)) (R.ofQ (mq 25)) :=
    R.le_trans (rmul_le2 h5 h5 (R.ofQ_le (ofInt_nonneg 5)) hX0) (R.le_of_eqv (RE.eqv []
      (e1 := .mul (.const (mq 5)) (.const (mq 5))) (e2 := .const (mq 25)) fun v => by qr2))
  refine R.le_trans (rmul_le2 hs h25 (R.ofQ_le (ofInt_nonneg _)) (R.mul_nonneg hX0 hX0)) (R.le_of_eqv ?_)
  exact RE.eqv [] (e1 := .mul (.const (mq S.B2)) (.const (mq 25))) (e2 := .const (mq (S.B2 * 25))) fun v => by qr2

/-- **The decay of a spectral weight on the strip.** -/
theorem spec_decay (S : Spec) (z : Cx) (hy : R.Le (R.abs z.im) (R.ofQ (mq 1))) :
    R.Le (norm (spH S.L z) * ((R.ofQ 1 + z.re * z.re) * (R.ofQ 1 + z.re * z.re))) (R.ofQ (mq S.CH)) := by
  have ht : R.Lt (R.ofQ 1) (R.ofQ (mq 2)) := ⟨3, by decide⟩
  rcases ht.cotrans (norm z) with h | h
  · exact R.le_trans (spec_far S.L (spec_z4_bd S hy) h) (R.ofQ_le (mqw_mono (Nat.le_add_right _ _)))
  · exact R.le_trans (spec_near S h) (R.ofQ_le (mqw_mono (by rw [Nat.mul_comm]; exact Nat.le_add_left _ _)))

/-- **Every spectral weight is admissible.** -/
def Spec.adm (S : Spec) : AdmW where
  H := spH S.L
  H' := spH' S.L
  ent := spHEnt S.L
  even := spH_even S.L
  CH := S.CH
  dec := spec_decay S

end Cx

end TDLean.Constructive
