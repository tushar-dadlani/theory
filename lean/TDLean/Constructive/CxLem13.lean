/-
  TDLean.Constructive.CxLem13 -- **A5b (Selberg): pointwise bounds for `F_S`**.

  * `U(w) = Σ μ(n)n^{−w}` (`= 1/ζ`): **`|U(w)|² ≤ 4|w − 1|²`** near `w = 1` on `Re w > 1` (`U_near`), from
    `(w − 1)ζ(w) = 1 + (w − 1)η(w)` and `|η| ≤ η_B`; and `‖U(w)‖ ≤ 2(j+2) + 2` always (`dLim_bd`).
  * **`‖F_S(w)‖² ≤ 4 B_S K₀`** whenever `|U(w)|² ≤ K₀²` (`alSer_sq_le`): `|F_S|⁴ = |M_S|² = |U|²|Q_S|²` with
    `‖Q_S‖ ≤ 2B_S`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxQSer
import TDLean.Constructive.CxZetaLine
import TDLean.Constructive.CxFTA
import TDLean.Constructive.CxPolyLow
import TDLean.Core.SetTac

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem normSq_respectsL {z w : Cx} (h : Eqv z w) : R.Eqv (normSq z) (normSq w) :=
  R.add_respects (R.mul_respects h.1 h.1) (R.mul_respects h.2 h.2)

theorem dist3_alg (u x e : Cx) : Eqv (u * (x + e)) (u * x + u * e) :=
  ⟨RE.eqv [(u).re, (u).im, (x).re, (x).im, (e).re, (e).im]
      (e1 := (.add (.mul (.var 0) (.add (.var 2) (.var 4))) (.neg (.mul (.var 1) (.add (.var 3) (.var 5))))))
      (e2 := (.add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5))))))
      fun v => by simp only [RE.ev]; qeqA,
    RE.eqv [(u).re, (u).im, (x).re, (x).im, (e).re, (e).im]
      (e1 := (.add (.mul (.var 0) (.add (.var 3) (.var 5))) (.mul (.var 1) (.add (.var 2) (.var 4)))))
      (e2 := (.add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4)))))
      fun v => by simp only [RE.ev]; qeqA⟩

theorem uz_alg (u e x : Cx) (hx : Eqv (u * x) (ofR (R.ofQ 1))) : Eqv (u * (x + e)) (ofR (R.ofQ 1) + u * e) :=
  eqv_trans (dist3_alg u x e) (add_respects hx (eqv_refl _))

/-- **`|U(w)|² ≤ 4|w − 1|²` near `w = 1`.** -/
theorem U_near {j S k : Nat} {w : Cx} (hw : ZHalf j w) (hS : R.Le (norm w) (R.ofQ (mq S))) (hPD : PDom k w)
    (hsmall : R.Le (norm (w + -ofR (R.ofQ 1)) * R.ofQ (mq (etaB 0 S))) (R.ofQ (invSucc 1))) :
    R.Le (normSq (muSer j w hw)) (R.ofQ (mq 4) * normSq (w + -ofR (R.ofQ 1))) := by
  have hst : ZStrip 0 w := R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc 0)) (e2 := .add (.const 1) (.const 0))
    fun _ => by simp only [RE.ev]; decide)) (R.add_le_add (R.le_refl _) (R.ofQ_le (invSucc_nonneg j)))) hw
  iset u := w + -ofR (R.ofQ 1)
  iset η := eta 0 S w hst hS
  have hZ : Eqv (zeta j w hw) (inv u ⟨k, hPD⟩ + η) := zeta_eqv_zetaC hw hst hS ⟨k, hPD⟩
  have hG : Eqv (u * zeta j w hw) (ofR (R.ofQ 1) + u * η) :=
    eqv_trans (mul_respects (eqv_refl _) hZ) (uz_alg u η _ (mul_inv u ⟨k, hPD⟩))
  have hGU : Eqv ((u * zeta j w hw) * muSer j w hw) u :=
    eqv_trans (mul_assoc _ _ _) (eqv_trans (mul_respects (eqv_refl _) (zeta_muSer hw)) (mul_one _))
  have hN : R.Eqv (normSq (u * zeta j w hw) * normSq (muSer j w hw)) (normSq u) :=
    R.eqv_trans (R.eqv_symm (normSq_mul _ _)) (normSq_respectsL hGU)
  -- `‖uη‖ ≤ 1/2`, so `Re G ≥ 1/2`
  have hue : R.Le (norm (u * η)) (R.ofQ (invSucc 1)) :=
    R.le_trans (norm_mul_le _ _) (R.le_trans (R.mul_le_mul_left' (norm_nonneg _) (eta_norm_le hst hS)) hsmall)
  have hre : R.Le (R.ofQ (invSucc 1)) (ofR (R.ofQ 1) + u * η).re := by
    have h1 := R.le_trans (R.le_abs_self' (-(u * η).re)) (R.le_trans (R.le_of_eqv (R.abs_neg_eqv _)) (abs_re_le _))
    have h2 : R.Le (-(u * η).re) (R.ofQ (invSucc 1)) := R.le_trans h1 hue
    have h3 : R.Le (-R.ofQ (invSucc 1)) (u * η).re :=
      R.le_trans (R.neg_le_neg h2) (R.le_of_eqv (RE.eqv [(u * η).re] (e1 := .neg (.neg (.var 0))) (e2 := .var 0)
        fun _ => by simp only [RE.ev]; qeqA))
    show R.Le (R.ofQ (invSucc 1)) (R.ofQ 1 + (u * η).re)
    refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc 1)) (e2 := .add (.const 1) (.neg (.const (invSucc 1))))
      fun _ => by simp only [RE.ev]; decide)) (R.add_le_add (R.le_refl _) h3)
  have hGsq : R.Le (R.ofQ (invSucc 1 * invSucc 1)) (normSq (u * zeta j w hw)) := by
    refine R.le_trans ?_ (R.le_of_eqv (R.eqv_symm (normSq_respectsL hG)))
    have hp : R.Le (R.ofQ 0) (R.ofQ (invSucc 1)) := R.ofQ_le (invSucc_nonneg 1)
    have := R.mul_le_mul_nonneg hre (R.le_trans hp hre) |> fun h => R.le_trans (R.mul_le_mul_left' hp hre) h
    refine R.le_trans (R.le_of_eqv (ofQ_mulA _ _)) (R.le_trans this ?_)
    exact R.le_trans (R.le_of_eqv (RE.eqv [(ofR (R.ofQ 1) + u * η).re] (e1 := .mul (.var 0) (.var 0))
      (e2 := .add (.mul (.var 0) (.var 0)) (.const 0)) fun _ => by simp only [RE.ev]; qeqA))
      (R.add_le_add (R.le_refl _) (R.mul_self_nonneg _))
  have hU0 := normSq_nonneg (muSer j w hw)
  have h4 : R.Le (R.ofQ (invSucc 1 * invSucc 1) * normSq (muSer j w hw)) (normSq u) :=
    R.le_trans (R.mul_le_mul_nonneg hGsq hU0) (R.le_of_eqv hN)
  refine R.le_trans (R.le_of_eqv ?_) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 4)) h4)
  exact RE.eqv [normSq (muSer j w hw)] (e1 := .var 0) (e2 := .mul (.const (mq 4)) (.mul (.const (invSucc 1 * invSucc 1)) (.var 0)))
    fun _ => by simp only [RE.ev]; qeqA

theorem RSp_pos (S : Nat → Bool) (L : Nat) : 0 < RSp S L := by
  unfold RSp
  induction L with
  | zero => show (0 : Int) < 1; decide
  | succ m ih =>
    refine Int.mul_pos ih ?_
    have hp := nthPrime_two m
    show 0 < (if S m = true then (TDLean.Factor.nthPrime m : Int) else 1)
    split <;> omega

/-- **`‖F_S(w)‖² ≤ 4 B_S K₀`** whenever `|U(w)|² ≤ K₀²`. -/
theorem alSer_sq_le (S : Nat → Bool) {L : Nat} (hL : ∀ i, L ≤ i → S i = false) {j : Nat} {w : Cx} (hw : ZHalf j w)
    {K0 : Q} (hK0 : 0 < K0.num) (hU : R.Le (normSq (muSer j w hw)) (R.ofQ K0 * R.ofQ K0)) :
    R.Le (norm (alSer S w hw) * norm (alSer S w hw)) (R.ofQ (mq 2 * (mq 2 * BS S L * K0))) := by
  have e1 : R.Eqv (normSq (alSer S w hw) * normSq (alSer S w hw)) (normSq (muSer j w hw) * normSq (QSer S w hw)) :=
    R.eqv_trans (R.eqv_symm (normSq_mul _ _)) (R.eqv_trans (normSq_respectsL (alSer_sq S hw))
      (R.eqv_trans (normSq_respectsL (eqv_symm (muSSer_eq S hw))) (normSq_mul _ _)))
  have hQ := QSer_le S hL hw
  have hQ2 : R.Le (normSq (QSer S w hw)) (R.ofQ (mq 2 * BS S L) * R.ofQ (mq 2 * BS S L)) :=
    R.le_trans (normSq_le_sq _) (rmul_le2 hQ hQ (R.le_trans (norm_nonneg _) hQ) (norm_nonneg _))
  have hprod : R.Le (normSq (alSer S w hw) * normSq (alSer S w hw))
      (R.ofQ (mq 2 * BS S L * K0) * R.ofQ (mq 2 * BS S L * K0)) := by
    refine R.le_of_eqv_of_le e1 (R.le_trans (rmul_le2 hU hQ2 (R.le_trans (normSq_nonneg _) hU) (normSq_nonneg _))
      (R.le_of_eqv ?_))
    exact RE.eqv [] (e1 := .mul (.mul (.const K0) (.const K0)) (.mul (.const (mq 2 * BS S L)) (.const (mq 2 * BS S L))))
      (e2 := .mul (.const (mq 2 * BS S L * K0)) (.const (mq 2 * BS S L * K0))) fun _ => by simp only [RE.ev]; qeqA
  have hpos : 0 < (mq 2 * BS S L * K0).num := by
    have := RSp_pos S L
    show 0 < 2 * RSp S L * K0.num
    exact Int.mul_pos (Int.mul_pos (by decide) this) hK0
  have hn := R.le_of_sq_le_q hpos (normSq_nonneg _) hprod
  refine R.le_trans (norm_sq_le_two _) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 2)) hn) (R.le_of_eqv ?_))
  exact RE.eqv [] (e1 := .mul (.const (mq 2)) (.const (mq 2 * BS S L * K0))) (e2 := .const (mq 2 * (mq 2 * BS S L * K0)))
    fun _ => Q.eqv_refl _

end Cx

end TDLean.Constructive
