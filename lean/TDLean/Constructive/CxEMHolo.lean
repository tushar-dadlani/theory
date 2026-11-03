/-
  TDLean.Constructive.CxEMHolo -- **W673: the finite Euler–Maclaurin sums are holomorphic**, toward `(s − 1)ζ_E`
  holomorphic left of the critical strip (practical Turing constants, part 22: the functional-equation route for `K₁`).

  * `Cx.hasD_of_rem2`: a remainder `≤ C‖h‖²` gives a derivative with modulus `C(k+1) + m`.
  * `Cx.npowAt_hasD`: `(n+1)^{−(s+c)}` has the derivative `−log(n+1)(n+1)^{−(s+c)}` on `‖s‖ ≤ S` (any `Re s`),
    `Cx.bracket_hasD`, `Cx.cterm_hasD`, **`Cx.emterm_hasD`**: the Euler–Maclaurin term.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxEtaDeriv
import TDLean.Constructive.CxEMTail
import TDLean.Constructive.CxRectCIF
import TDLean.Constructive.CxIntHolo
import TDLean.Constructive.CxCIFHolo
import TDLean.Constructive.CxLogSieve

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- The ball `‖s‖ ≤ S`. -/
abbrev BallS (S : Nat) (s : Cx) : Prop := R.Le (norm s) (R.ofQ (mq S))

/-- **A quadratic remainder gives a derivative**. -/
theorem hasD_of_rem2 {D : Cx → Prop} {F G : (z : Cx) → D z → Cx} {C m : Nat}
    (hr : ∀ z h (hz : D z) (hzh : D (z + h)), R.Le (norm h) (R.ofQ (invSucc m)) →
      R.Le (norm (F (z + h) hzh + -F z hz + -(G z hz * h))) (R.ofQ (mq C) * (norm h * norm h))) :
    HasDerivOnD D F G (fun k => C * (k + 1) + m) := by
  intro k z h hz hzh hsm
  have hn := norm_nonneg h
  have hh : R.Le (norm h) (R.ofQ (invSucc m)) :=
    R.le_trans hsm (R.ofQ_le (invSucc_anti (Nat.le_add_left _ _)))
  have hs2 : R.Le (norm h) (R.ofQ (invSucc (C * (k + 1)))) :=
    R.le_trans hsm (R.ofQ_le (invSucc_anti (Nat.le_add_right _ _)))
  have hsq : R.Le (norm h * norm h) (R.ofQ (invSucc (C * (k + 1))) * norm h) :=
    R.mul_le_mul_nonneg hs2 hn
  refine R.le_trans (hr z h hz hzh hh) (R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _) hsq) ?_)
  generalize norm h = η at hn ⊢
  exact R.le_trans (R.le_of_eqv (RE.eqv [η]
    (e1 := .mul (.const (mq C)) (.mul (.const (invSucc (C * (k + 1)))) (.var 0)))
    (e2 := .mul (.const (ofInt ((C : Nat) : Int) * invSucc (C * (k + 1)))) (.var 0))
    fun v => by
      simp only [RE.ev]; generalize v 0 = x; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt,
        invSucc, Int.natCast_mul]; push_cast; ring))
    (R.mul_le_mul_nonneg (R.ofQ_le (ofInt_mul_invSucc_le (Nat.le_succ _))) hn)

/-- `(n+1)^{−Re u} ≤ (n+1)^S` for `‖u‖ ≤ S`. -/
theorem rpow_ball {S : Nat} {u : Cx} (hu : R.Le (norm u) (R.ofQ (mq S))) (n : Nat) :
    R.Le (R.exp (-(u.re * R.lnat n))) (R.ofQ (mq ((n + 1) ^ S))) := by
  have h1 : R.Le (-u.re) (R.ofQ (mq S)) :=
    R.le_trans (R.le_trans (R.le_trans (R.le_abs_self' _) (R.le_of_eqv (R.abs_neg_eqv _))) (abs_re_le u)) hu
  have h2 : R.Le (-(u.re * R.lnat n)) (R.ofQ (mq S) * R.lnat n) :=
    R.le_trans (R.le_of_eqv (RE.eqv [u.re, R.lnat n] (e1 := .neg (.mul (.var 0) (.var 1)))
      (e2 := .mul (.neg (.var 0)) (.var 1)) fun v => by qringc)) (R.mul_le_mul_nonneg h1 (R.lnat_nonneg n))
  exact R.le_trans (R.exp_mono h2) (R.le_of_eqv (R.exp_mul_lnat n S))

/-- `‖(n+1)^{−u}‖ ≤ 2(n+1)^S`. -/
theorem npow_ballS {S : Nat} {u : Cx} (hu : R.Le (norm u) (R.ofQ (mq S))) (n : Nat) :
    R.Le (norm (npow u n)) (R.ofQ (mq (2 * (n + 1) ^ S))) :=
  R.le_trans (norm_npow_le u n) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (rpow_ball hu n))
    (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq 2)) (.const (mq ((n + 1) ^ S))))
      (e2 := .const (mq (2 * (n + 1) ^ S))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]; push_cast; ring)))

/-- `‖log(n+1)·(n+1)^{−u}‖ ≤ 2(n+1)^{S+1}`. -/
theorem gterm_ball {S : Nat} {u : Cx} (hu : R.Le (norm u) (R.ofQ (mq S))) (n : Nat) :
    R.Le (norm (gterm u n)) (R.ofQ (mq (2 * (n + 1) ^ (S + 1)))) := by
  have hl : R.Le (norm (ofR (R.lnat n))) (R.ofQ (mq (n + 1))) :=
    R.le_of_eqv_of_le (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (R.lnat_nonneg n)))
      (R.le_trans (R.lnat_le_nat n) (R.ofQ_le (ofInt_le (by omega))))
  refine R.le_of_eqv_of_le (norm_neg _) (R.le_trans (norm_mul_le _ _) (R.le_trans
    (rmul_le2 hl (npow_ballS hu n) (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _)) (R.le_of_eqv ?_)))
  refine RE.eqv [] (e1 := .mul (.const (mq (n + 1))) (.const (mq (2 * (n + 1) ^ S))))
    (e2 := .const (mq (2 * (n + 1) ^ (S + 1)))) fun v => ?_
  simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]; push_cast; rw [pow_succ]; ring

theorem acomm3_alg (z h c : Cx) : Eqv ((z + h) + c) ((z + c) + h) :=
  ⟨RE.eqv [z.re, h.re, c.re] (e1 := .add (.add (.var 0) (.var 1)) (.var 2))
      (e2 := .add (.add (.var 0) (.var 2)) (.var 1)) fun v => by qringc,
   RE.eqv [z.im, h.im, c.im] (e1 := .add (.add (.var 0) (.var 1)) (.var 2))
      (e2 := .add (.add (.var 0) (.var 2)) (.var 1)) fun v => by qringc⟩

/-- The constant of the `(n+1)^{−u}` remainder on `‖u‖ ≤ S`. -/
abbrev npC (S n : Nat) : Nat := zC0 0 * (n + 1) ^ S * (n + 1)

/-- **`(n+1)^{−u}` to second order**, any `Re u`: `‖·‖ ≤ npC ‖h‖²` for `‖h‖ ≤ 1/4`. -/
theorem npow_rem_ball {S : Nat} {u h : Cx} (hu : R.Le (norm u) (R.ofQ (mq S)))
    (hh : R.Le (norm h) (R.ofQ (invSucc 3))) (n : Nat) :
    R.Le (norm (npow (u + h) n + -npow u n + -(gterm u n * h))) (R.ofQ (mq (npC S n)) * (norm h * norm h)) := by
  have r := zterm_rem_gen (j := 0) (s := u) hh n
  have e1 : R.Le (R.exp (R.ofQ (invSucc (2 * 0 + 1)) * R.lnat n)) (R.ofQ (mq (n + 1))) := by
    refine R.le_trans (R.exp_mono (R.le_trans (R.mul_le_mul_nonneg (R.ofQ_le (invSucc_le_one _)) (R.lnat_nonneg n))
      (R.le_of_eqv (RE.eqv [R.lnat n] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by qringc))))
      (R.le_of_eqv (R.exp_lnat n))
  have hb := rmul_le2 (rpow_ball hu n) e1 (R.ofQ_le (ofInt_nonneg _)) (R.exp_nonneg _)
  refine R.le_trans r (R.le_trans (R.mul_le_mul_left' (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _))
    (R.mul_self_nonneg _)) hb) (R.le_of_eqv ?_))
  generalize norm h = η
  refine RE.eqv [η] (e1 := .mul (.mul (.const (mq (zC0 0))) (.mul (.var 0) (.var 0)))
    (.mul (.const (mq ((n + 1) ^ S))) (.const (mq (n + 1)))))
    (e2 := .mul (.const (mq (npC S n))) (.mul (.var 0) (.var 0))) fun v => ?_
  simp only [RE.ev]; generalize v 0 = x; unfold Q.Eqv mq ofInt npC; simp only [mul_num, mul_den]; push_cast; ring

/-- **`(n+1)^{−(s+c)}` is differentiable on `‖s‖ ≤ S`** (`‖c‖ ≤ 1`), derivative `−log(n+1)(n+1)^{−(s+c)}`. -/
theorem npowAt_hasD (S n : Nat) {c : Cx} (hc : R.Le (norm c) (R.ofQ (mq 1))) :
    HasDerivOnD (BallS S) (fun s _ => npow (s + c) n) (fun s _ => gterm (s + c) n)
      (fun k => npC (S + 1) n * (k + 1) + 3) :=
  hasD_of_rem2 fun z h hz _ hh => by
    have hu : R.Le (norm (z + c)) (R.ofQ (mq (S + 1))) :=
      R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add hz hc) (R.le_of_eqv (RE.eqv []
        (e1 := .add (.const (mq S)) (.const (mq 1))) (e2 := .const (mq (S + 1))) fun v => by
          simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [add_num, add_den]; push_cast; ring)))
    exact R.le_of_eqv_of_le (norm_respects (add_respects (add_respects (npow_respects (acomm3_alg z h c) n)
      (eqv_refl _)) (eqv_refl _))) (npow_rem_ball hu hh n)

/-- **The bracket `1 − (n+1)Lφ((s−1)L)` is differentiable on `‖s‖ ≤ S`**, derivative `β'`. -/
theorem bracket_hasD (S n : Nat) :
    HasDerivOnD (BallS S) (fun s _ => bracket s n) (fun s _ => bD s n) (fun k => phCr (S + 1) * (k + 1) + 0) :=
  hasD_of_rem2 fun z h hz _ hh => by
    have hh1 : R.Le (norm h) (R.ofQ 1) := R.le_trans hh (R.ofQ_le (invSucc_le_one 0))
    refine R.le_trans (bracket_rem hz hh1 n) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
      (R.le_trans (R.mul_le_mul_nonneg (R.ofQ_le (invSucc_le_one n)) (R.mul_self_nonneg _))
        (R.le_of_eqv (RE.eqv [norm h * norm h] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0)
          fun v => by qringc))))

/-! ## Total derivatives with bounds -/

/-- **`F` has the total derivative `F'` on `D`, both bounded** (a total-function `HoloOn`, the form that
  `Cx.cauchy_formula` and `Cx.ident_disc` take). -/
def TotH (D : Cx → Prop) (F F' : Cx → Cx) : Prop :=
  ∃ (ω : Nat → Nat) (B B' : Nat), HasDerivOnD D (fun z _ => F z) (fun z _ => F' z) ω ∧
    (∀ z, D z → R.Le (norm (F z)) (R.ofQ (mq B))) ∧ (∀ z, D z → R.Le (norm (F' z)) (R.ofQ (mq B')))

section
variable {D : Cx → Prop}

theorem totH_add {F F' G G' : Cx → Cx} (hF : TotH D F F') (hG : TotH D G G') :
    TotH D (fun z => F z + G z) (fun z => F' z + G' z) := by
  obtain ⟨_, _, _, d1, b1, b1'⟩ := hF
  obtain ⟨_, _, _, d2, b2, b2'⟩ := hG
  exact ⟨_, _, _, addD d1 d2, fun z hz => bd_add (b1 z hz) (b2 z hz), fun z hz => bd_add (b1' z hz) (b2' z hz)⟩

theorem totH_neg {F F' : Cx → Cx} (hF : TotH D F F') : TotH D (fun z => -F z) (fun z => -F' z) := by
  obtain ⟨_, _, _, d1, b1, b1'⟩ := hF
  exact ⟨_, _, _, negD d1, fun z hz => bd_neg (b1 z hz), fun z hz => bd_neg (b1' z hz)⟩

theorem totH_mul {F F' G G' : Cx → Cx} (hF : TotH D F F') (hG : TotH D G G') :
    TotH D (fun z => F z * G z) (fun z => F' z * G z + F z * G' z) := by
  obtain ⟨_, _, _, d1, b1, b1'⟩ := hF
  obtain ⟨_, _, _, d2, b2, b2'⟩ := hG
  exact ⟨_, _, _, mulD d1 d2 (fun z hz => b1 z hz) (fun z hz => b1' z hz) (fun z hz => b2 z hz)
    (fun z hz => b2' z hz), fun z hz => bd_mul (b1 z hz) (b2 z hz),
    fun z hz => bd_add (bd_mul (b1' z hz) (b2 z hz)) (bd_mul (b1 z hz) (b2' z hz))⟩

theorem totH_congr {F F' G G' : Cx → Cx} (hF : TotH D F F') (e : ∀ z, Eqv (F z) (G z))
    (e' : ∀ z, Eqv (F' z) (G' z)) : TotH D G G' := by
  obtain ⟨_, B, B', d1, b1, b1'⟩ := hF
  exact ⟨_, B, B', hasDerivOnD_congrG (hasDerivOnD_congr d1 fun z _ => e z) fun z _ => e' z,
    fun z hz => R.le_of_eqv_of_le (norm_respects (eqv_symm (e z))) (b1 z hz),
    fun z hz => R.le_of_eqv_of_le (norm_respects (eqv_symm (e' z))) (b1' z hz)⟩

theorem totH_const (c : Cx) {C : Nat} (hc : R.Le (norm c) (R.ofQ (mq C))) :
    TotH D (fun _ => c) (fun _ => ofR (R.ofQ 0)) :=
  ⟨_, C, 0, const_hasDerivOnD D c, fun _ _ => hc, fun _ _ => zero_le_mq0⟩

theorem totH_id {B : Nat} (hD : ∀ z, D z → R.Le (norm z) (R.ofQ (mq B))) :
    TotH D (fun z => z) (fun _ => ofR (R.ofQ 1)) :=
  ⟨_, B, 1, id_hasDerivOnD D, hD, fun _ _ => one_le_mq1⟩

theorem totH_mono {D' : Cx → Prop} (hsub : ∀ z, D' z → D z) {F F' : Cx → Cx} (hF : TotH D F F') :
    TotH D' F F' := by
  obtain ⟨_, B, B', d1, b1, b1'⟩ := hF
  exact ⟨_, B, B', fun k z h hz hzh hh => d1 k z h (hsub z hz) (hsub _ hzh) hh, fun z hz => b1 z (hsub z hz),
    fun z hz => b1' z (hsub z hz)⟩

end

theorem pw_mono2 (n S a : Nat) (h : a ≤ S + 2) : (n + 1) ^ a ≤ (n + 2) ^ (S + 2) :=
  Nat.le_trans (Nat.pow_le_pow_left (by omega) a) (Nat.pow_le_pow_right (by omega) h)

/-- `(n+1)^{−(s+c)}` on `‖s‖ ≤ S`, `‖c‖ ≤ 1`. -/
theorem npowAt_totH (S n : Nat) {c : Cx} (hc : R.Le (norm c) (R.ofQ (mq 1))) :
    TotH (BallS S) (fun s => npow (s + c) n) (fun s => gterm (s + c) n) := by
  have hu : ∀ z, BallS S z → R.Le (norm (z + c)) (R.ofQ (mq (S + 1))) := fun z hz =>
    R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add hz hc) (R.le_of_eqv (RE.eqv []
      (e1 := .add (.const (mq S)) (.const (mq 1))) (e2 := .const (mq (S + 1))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [add_num, add_den]; push_cast; ring)))
  refine ⟨_, 2 * (n + 1) ^ (S + 1), 2 * (n + 1) ^ (S + 1 + 1), npowAt_hasD S n hc,
    fun z hz => npow_ballS (hu z hz) n, fun z hz => gterm_ball (hu z hz) n⟩

theorem norm_zero_le1 : R.Le (norm (ofR (R.ofQ 0))) (R.ofQ (mq 1)) :=
  norm_q_le1 (by unfold Q.Le Q.abs mq ofInt; decide)

/-- `(n+1)^{−s}` on `‖s‖ ≤ S`. -/
theorem npow_totH (S n : Nat) : TotH (BallS S) (fun s => npow s n) (fun s => gterm s n) :=
  totH_congr (npowAt_totH S n norm_zero_le1) (fun z => npow_respects (eqv_symm (add_zero' z)) n)
    (fun z => gterm_respects (eqv_symm (add_zero' z)) n)

theorem q_mul_inv_le (a n : Nat) : Q.Le (mq a * invSucc n) (mq a) := by
  unfold Q.Le mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast
  have h0 : (0 : Int) ≤ (a : Int) := Int.natCast_nonneg _
  have h1 : (1 : Int) ≤ (n : Int) + 1 := by omega
  have h2 := Int.mul_le_mul_of_nonneg_left h1 h0
  rw [Int.mul_one, Int.mul_one, Int.one_mul]; rw [Int.mul_one] at h2; exact h2

theorem r_mul_one (a : Nat) : R.Eqv (R.ofQ (mq a) * R.ofQ 1) (R.ofQ (mq a)) :=
  RE.eqv [] (e1 := .mul (.const (mq a)) (.const 1)) (e2 := .const (mq a)) fun v => by qringc

theorem bracket_totH (S n : Nat) : TotH (BallS S) (fun s => bracket s n) (fun s => bD s n) :=
  ⟨_, Kb S, phCd (S + 1), bracket_hasD S n,
    fun z hz => R.le_trans (bracket_le hz n) (R.ofQ_le (q_mul_inv_le _ _)),
    fun z hz => R.le_trans (bD_le hz n) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
      (R.ofQ_le (invSucc_le_one n))) (R.le_of_eqv (r_mul_one _)))⟩

/-- **The term `cₙ(s) = (n+1)^{−s}β(s)`** on `‖s‖ ≤ S`, derivative `c'ₙ`. -/
theorem cterm_totH (S n : Nat) : TotH (BallS S) (fun s => cterm s n) (fun s => cD s n) :=
  totH_mul (npow_totH S n) (bracket_totH S n)

/-- The derivative of the Euler–Maclaurin term. -/
def emtermD (s : Cx) (n : Nat) : Cx :=
  cD s n + -(ofR (R.ofQ (invSucc 1)) * (gterm s n + -gterm s (n + 1))) +
    -(ofR (R.ofQ (invSucc 11)) * (npow (s + ofR (R.ofQ 1)) n + -npow (s + ofR (R.ofQ 1)) (n + 1)) +
      (s * ofR (R.ofQ (invSucc 11))) * (gterm (s + ofR (R.ofQ 1)) n + -gterm (s + ofR (R.ofQ 1)) (n + 1)))

/-- **The Euler–Maclaurin term is differentiable on `‖s‖ ≤ S`**, any `Re s`. -/
theorem emterm_totH (S n : Nat) : TotH (BallS S) (fun s => emterm s n) (fun s => emtermD s n) := by
  have h1 : R.Le (norm (ofR (R.ofQ 1))) (R.ofQ (mq 1)) := norm_q_le1 (by unfold Q.Le Q.abs mq ofInt; decide)
  have hh : R.Le (norm (ofR (R.ofQ (invSucc 1)))) (R.ofQ (mq 1)) :=
    norm_q_le1 (by unfold Q.Le Q.abs mq ofInt invSucc; decide)
  have h12 : R.Le (norm (ofR (R.ofQ (invSucc 11)))) (R.ofQ (mq 1)) :=
    norm_q_le1 (by unfold Q.Le Q.abs mq ofInt invSucc; decide)
  have P0 := totH_add (npow_totH S n) (totH_neg (npow_totH S (n + 1)))
  have A := totH_mul (totH_const (D := BallS S) _ hh) P0
  have P1 := totH_add (npowAt_totH S n h1) (totH_neg (npowAt_totH S (n + 1) h1))
  have lin := totH_mul (totH_id (D := BallS S) (fun z hz => hz)) (totH_const (D := BallS S) _ h12)
  have Bm := totH_mul lin P1
  have T := totH_add (totH_add (cterm_totH S n) (totH_neg A)) (totH_neg Bm)
  refine totH_congr T (fun z => eqv_refl _) (fun z => ?_)
  have e0 : Eqv (ofR (R.ofQ 0) * (npow z n + -npow z (n + 1)) + ofR (R.ofQ (invSucc 1)) * (gterm z n + -gterm z (n + 1)))
      (ofR (R.ofQ (invSucc 1)) * (gterm z n + -gterm z (n + 1))) :=
    eqv_trans (add_respects (zero_mul_eqv _) (eqv_refl _)) (zero_add' _)
  have e1 : Eqv (ofR (R.ofQ 1) * ofR (R.ofQ (invSucc 11)) + z * ofR (R.ofQ 0)) (ofR (R.ofQ (invSucc 11))) :=
    eqv_trans (add_respects (one_mul_eqv' _) (mul_zero_eqv _)) (eqv_symm (add_zero' _))
  exact add_respects (add_respects (eqv_refl _) (neg_respects e0))
    (neg_respects (add_respects (mul_respects e1 (eqv_refl _)) (eqv_refl _)))

/-! ## The finite Euler–Maclaurin approximants of `(s − 1)ζ_E(s)` -/

/-- `Σ_{n ≤ N} −log(n+1)(n+1)^{−s}`. -/
def zsumD (s : Cx) : Nat → Cx
  | 0 => gterm s 0
  | N + 1 => zsumD s N + gterm s (N + 1)

/-- The first `M` terms of the Euler–Maclaurin tail after `N₀`. -/
def emSum (N0 M : Nat) (s : Cx) : Cx := esum (fun m => emterm s (N0 + 1 + m)) M
def emSumD (N0 M : Nat) (s : Cx) : Cx := esum (fun m => emtermD s (N0 + 1 + m)) M

/-- **The finite approximant** `E_M(s) = (s − 1)(Σ_{n≤N₀}(n+1)^{−s} + ½(N₀+2)^{−s} + (s/12)(N₀+2)^{−s−1} + Σ_{m<M} e_{N₀+1+m}(s))
  + (N₀+2)^{1−s}`, so that `E_M → (s − 1)ζ_E(s)`. -/
def EMf (N0 M : Nat) (s : Cx) : Cx :=
  (s + -ofR (R.ofQ 1)) * (zsum s N0 + ofR (R.ofQ (invSucc 1)) * npow s (N0 + 1) +
    (s * ofR (R.ofQ (invSucc 11))) * npow (s + ofR (R.ofQ 1)) (N0 + 1) + emSum N0 M s) +
  npow (s + -ofR (R.ofQ 1)) (N0 + 1)

/-- Its derivative. -/
def EMfD (N0 M : Nat) (s : Cx) : Cx :=
  (zsum s N0 + ofR (R.ofQ (invSucc 1)) * npow s (N0 + 1) +
    (s * ofR (R.ofQ (invSucc 11))) * npow (s + ofR (R.ofQ 1)) (N0 + 1) + emSum N0 M s) +
  (s + -ofR (R.ofQ 1)) * (zsumD s N0 + ofR (R.ofQ (invSucc 1)) * gterm s (N0 + 1) +
    (ofR (R.ofQ (invSucc 11)) * npow (s + ofR (R.ofQ 1)) (N0 + 1) +
      (s * ofR (R.ofQ (invSucc 11))) * gterm (s + ofR (R.ofQ 1)) (N0 + 1)) + emSumD N0 M s) +
  gterm (s + -ofR (R.ofQ 1)) (N0 + 1)

theorem zsum_totH (S : Nat) : ∀ N, TotH (BallS S) (fun s => zsum s N) (fun s => zsumD s N)
  | 0 => npow_totH S 0
  | N + 1 => totH_add (zsum_totH S N) (npow_totH S (N + 1))

theorem emSum_totH (S N0 : Nat) : ∀ M, TotH (BallS S) (emSum N0 M) (emSumD N0 M)
  | 0 => totH_congr (totH_const (D := BallS S) (ofR (R.ofQ 0)) (C := 0) (R.le_of_eqv_of_le (R.eqv_trans
      (norm_ofR _) (R.abs_of_nonneg (R.ofQ_le (Q.le_refl 0)))) (R.ofQ_le (Q.le_refl _)))) (fun _ => eqv_refl _)
      (fun _ => eqv_refl _)
  | M + 1 => totH_add (emSum_totH S N0 M) (emterm_totH S (N0 + 1 + M))

theorem norm_neg1_le1 : R.Le (norm (-ofR (R.ofQ 1))) (R.ofQ (mq 1)) :=
  R.le_of_eqv_of_le (norm_neg _) (norm_q_le1 (by unfold Q.Le Q.abs mq ofInt; decide))

/-- **`E_M` is differentiable on `‖s‖ ≤ S`**, derivative `E_M'`, any `Re s`. -/
theorem EMf_totH (S N0 M : Nat) : TotH (BallS S) (EMf N0 M) (EMfD N0 M) := by
  have h1 : R.Le (norm (ofR (R.ofQ 1))) (R.ofQ (mq 1)) := norm_q_le1 (by unfold Q.Le Q.abs mq ofInt; decide)
  have hh : R.Le (norm (ofR (R.ofQ (invSucc 1)))) (R.ofQ (mq 1)) :=
    norm_q_le1 (by unfold Q.Le Q.abs mq ofInt invSucc; decide)
  have h12 : R.Le (norm (ofR (R.ofQ (invSucc 11)))) (R.ofQ (mq 1)) :=
    norm_q_le1 (by unfold Q.Le Q.abs mq ofInt invSucc; decide)
  have lin1 := totH_add (totH_id (D := BallS S) (fun z hz => hz)) (totH_const (D := BallS S) _ norm_neg1_le1)
  have A := totH_mul (totH_const (D := BallS S) _ hh) (npow_totH S (N0 + 1))
  have lin := totH_mul (totH_id (D := BallS S) (fun z hz => hz)) (totH_const (D := BallS S) _ h12)
  have Bm := totH_mul lin (npowAt_totH S (N0 + 1) h1)
  have inner := totH_add (totH_add (totH_add (zsum_totH S N0) A) Bm) (emSum_totH S N0 M)
  have T := totH_add (totH_mul lin1 inner) (npowAt_totH S (N0 + 1) norm_neg1_le1)
  refine totH_congr T (fun z => eqv_refl _) (fun z => ?_)
  have e0 : Eqv (ofR (R.ofQ 0) * npow z (N0 + 1) + ofR (R.ofQ (invSucc 1)) * gterm z (N0 + 1))
      (ofR (R.ofQ (invSucc 1)) * gterm z (N0 + 1)) :=
    eqv_trans (add_respects (zero_mul_eqv _) (eqv_refl _)) (zero_add' _)
  have e1 : Eqv (ofR (R.ofQ 1) * ofR (R.ofQ (invSucc 11)) + z * ofR (R.ofQ 0)) (ofR (R.ofQ (invSucc 11))) :=
    eqv_trans (add_respects (one_mul_eqv' _) (mul_zero_eqv _)) (eqv_symm (add_zero' _))
  have e2 : ∀ X : Cx, Eqv ((ofR (R.ofQ 1) + ofR (R.ofQ 0)) * X) X := fun X =>
    eqv_trans (mul_respects (eqv_symm (add_zero' _)) (eqv_refl _)) (one_mul_eqv' X)
  exact add_respects (add_respects (e2 _) (mul_respects (eqv_refl _) (add_respects (add_respects
    (add_respects (eqv_refl _) e0) (add_respects (mul_respects e1 (eqv_refl _)) (eqv_refl _))) (eqv_refl _))))
    (eqv_refl _)

/-! ## Respect and the Cauchy formula for `E_M` -/

theorem esumR {f g : Nat → Cx} (h : ∀ j, Eqv (f j) (g j)) : ∀ M, Eqv (esum f M) (esum g M)
  | 0 => eqv_refl _
  | M + 1 => add_respects (esumR h M) (h M)

theorem emterm_respE {s s' : Cx} (h : Eqv s s') (n : Nat) : Eqv (emterm s n) (emterm s' n) :=
  add_respects (add_respects (cterm_respects h n) (neg_respects (mul_respects (eqv_refl _)
    (add_respects (npow_respects h n) (neg_respects (npow_respects h (n + 1)))))))
    (neg_respects (mul_respects (mul_respects h (eqv_refl _)) (add_respects
      (npow_respects (add_respects h (eqv_refl _)) n) (neg_respects (npow_respects (add_respects h (eqv_refl _)) (n + 1))))))

theorem emtermD_respE {s s' : Cx} (h : Eqv s s') (n : Nat) : Eqv (emtermD s n) (emtermD s' n) :=
  add_respects (add_respects (cD_respects h n) (neg_respects (mul_respects (eqv_refl _)
    (add_respects (gterm_respects h n) (neg_respects (gterm_respects h (n + 1)))))))
    (neg_respects (add_respects (mul_respects (eqv_refl _) (add_respects
      (npow_respects (add_respects h (eqv_refl _)) n) (neg_respects (npow_respects (add_respects h (eqv_refl _)) (n + 1)))))
      (mul_respects (mul_respects h (eqv_refl _)) (add_respects
      (gterm_respects (add_respects h (eqv_refl _)) n) (neg_respects (gterm_respects (add_respects h (eqv_refl _)) (n + 1)))))))

theorem zsumD_respE {s s' : Cx} (h : Eqv s s') : ∀ N, Eqv (zsumD s N) (zsumD s' N)
  | 0 => gterm_respects h 0
  | N + 1 => add_respects (zsumD_respE h N) (gterm_respects h (N + 1))

theorem EMf_resp (N0 M : Nat) {s s' : Cx} (h : Eqv s s') : Eqv (EMf N0 M s) (EMf N0 M s') :=
  add_respects (mul_respects (add_respects h (eqv_refl _)) (add_respects (add_respects (add_respects
    (zsum_respects h N0) (mul_respects (eqv_refl _) (npow_respects h _)))
    (mul_respects (mul_respects h (eqv_refl _)) (npow_respects (add_respects h (eqv_refl _)) _)))
    (esumR (fun m => emterm_respE h _) M))) (npow_respects (add_respects h (eqv_refl _)) _)

theorem EMfD_resp (N0 M : Nat) {s s' : Cx} (h : Eqv s s') : Eqv (EMfD N0 M s) (EMfD N0 M s') :=
  add_respects (add_respects (add_respects (add_respects (add_respects
    (zsum_respects h N0) (mul_respects (eqv_refl _) (npow_respects h _)))
    (mul_respects (mul_respects h (eqv_refl _)) (npow_respects (add_respects h (eqv_refl _)) _)))
    (esumR (fun m => emterm_respE h _) M))
    (mul_respects (add_respects h (eqv_refl _)) (add_respects (add_respects (add_respects
      (zsumD_respE h N0) (mul_respects (eqv_refl _) (gterm_respects h _)))
      (add_respects (mul_respects (eqv_refl _) (npow_respects (add_respects h (eqv_refl _)) _))
        (mul_respects (mul_respects h (eqv_refl _)) (gterm_respects (add_respects h (eqv_refl _)) _))))
      (esumR (fun m => emtermD_respE h _) M))))
    (gterm_respects (add_respects h (eqv_refl _)) _)

/-- **The Cauchy formula for `E_M`** on every disc inside `‖s‖ ≤ S`, any `Re s`. -/
theorem EMf_cif (N0 M S : Nat) {m : Nat} {z0 z : Cx} (hsub : ∀ w, DB z0 m w → BallS S w)
    (hz4 : R.Le (norm (z + -z0)) (R.ofQ (invSucc (4 * m + 3)))) {ω : Nat → Nat}
    (hG : UC01 (fun t => (EMf N0 M (cpath z0 (R.ofQ (rho m)) t) * civ z0 m z (hz_half hz4) t) *
      dpath (R.ofQ (rho m)) t) ω) :
    Eqv (int01 _ hG) (c2pi * EMf N0 M z) := by
  obtain ⟨_, B, B', d1, b1, b1'⟩ := EMf_totH S N0 M
  exact cauchy_formula hz4 (fun k z h hz hzh hh => d1 k z h (hsub z hz) (hsub _ hzh) hh)
    (fun e => EMf_resp N0 M e) (fun e => EMfD_resp N0 M e) (fun w hw => b1 w (hsub w hw))
    (fun w hw => b1' w (hsub w hw)) hG

end Cx

end TDLean.Constructive
