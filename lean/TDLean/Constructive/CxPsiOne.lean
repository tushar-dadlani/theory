/-
  TDLean.Constructive.CxPsiOne -- **W890: `ψ(1) = −γ`** for the tower's digamma `ψ = Γ′/Γ`
  (`Γ(s) = ∫ e^{su − e^u} du`) and Euler's constant `Cx.eulerGamma = η(1)`.

  * `Cx.inv_nat1`, `Cx.sumI_one`: at `s = 1`, `Σ_{k<N} 1/(s+k) = H_N` (`Cx.hqN1`), `Cx.hqN1_tq`;
  * `Cx.log_nat1_re`, `Cx.log_nat1_im`: `log(1+N) = R.lnat N` (real part through `R.log_mul`), imaginary part `0`;
  * `Cx.phDD_nat`: `φ′(1+N) = log(1+N) − 1/(2N+2)`;
  * `Cx.rho4_le`, `Cx.farOK_fam`: the rational check `psiFarOK 1 N Y A` for `Y = 64(i+2)`, `A = 32i+31`,
    any `N ≥ Y + 5`;
  * **`Cx.psi_one`**: for any witnesses, `Re ψ(1) = −Re γ` and `Im ψ(1) = 0`. From `psi_shift_far`
    (`ψ(1) = X − H_N`, `‖X − φ′(1+N)‖ ≤ 8/(A+1)`) and `gam_close` (`H_N − log(N+1) → γ`): the distance is at most
    `8/(A+1) + 2/(k+1) + 1/(2N+2)` for every `i`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxEulerEnc
import TDLean.Constructive.CxDigammaLow
import TDLean.Constructive.CxRHalf
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

namespace Cx

macro "glr" : tactic => `(tactic| first | glq | (unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, invSucc, mq, ofInt, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; done) | (unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, invSucc, mq, ofInt, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; done) | (unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, invSucc, mq, ofInt, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring))

/-- `1/(1+N)` at a real point. -/
theorem inv_nat1 (N : Nat) (a : Apart0 (ofR (R.ofQ 1) + ofR (R.ofQ (mq N)))) :
    Eqv (inv (ofR (R.ofQ 1) + ofR (R.ofQ (mq N))) a) (ofR (R.ofQ (invSucc N))) :=
  inv_unique (mul_inv _ a) ⟨RE.eqv [] (e1 := .add (.mul (.add (.const 1) (.const (mq N))) (.const (invSucc N)))
      (.neg (.mul (.add (.const 0) (.const 0)) (.const 0)))) (e2 := .const 1) fun v => by simp only [RE.ev]; glq,
    RE.eqv [] (e1 := .add (.mul (.add (.const 1) (.const (mq N))) (.const 0))
      (.mul (.add (.const 0) (.const 0)) (.const (invSucc N)))) (e2 := .const 0) fun v => by simp only [RE.ev]; glq⟩

/-- `H_N = Σ_{k<N} 1/(k+1)`. -/
def hqN1 : Nat → Q
  | 0 => 0
  | N + 1 => hqN1 N + invSucc N

theorem sumI_one (hs : ZStrip 3 (ofR (R.ofQ 1))) : ∀ N, Eqv (sumI hs N) (ofR (R.ofQ (hqN1 N)))
  | 0 => eqv_refl _
  | N + 1 => eqv_trans (add_respects (sumI_one hs N) (inv_nat1 N _))
      ⟨R.ofQ_add, RE.eqv [] (e1 := .add (.const 0) (.const 0)) (e2 := .const 0) fun v => by simp only [RE.ev]; try glr⟩

theorem hqN1_tq : ∀ M, Q.Eqv (hqN1 (M + 1)) (tqsum invSucc M)
  | 0 => by show Q.Eqv (0 + invSucc 0) (invSucc 0); glr
  | M + 1 => Q.add_respects (hqN1_tq M) (Q.eqv_refl _)

/-- **`Re log(1+N) = log(N+1)`**. -/
theorem log_nat1_re {e S N : Nat} (hz : LD e S (ofR (R.ofQ 1) + ofR (R.ofQ (mq N)))) :
    R.Eqv (lgD e S (ofR (R.ofQ 1) + ofR (R.ofQ (mq N))) hz).re (R.lnat N) := by
  have hy : R.Eqv ((R.ofQ 1 + R.ofQ (mq N)) * (R.ofQ 1 + R.ofQ (mq N)) + (R.ofQ 0 + R.ofQ 0) * (R.ofQ 0 + R.ofQ 0))
      (R.ofQ (mq (N + 1)) * R.ofQ (mq (N + 1))) :=
    RE.eqv [] (e1 := .add (.mul (.add (.const 1) (.const (mq N))) (.add (.const 1) (.const (mq N))))
      (.mul (.add (.const 0) (.const 0)) (.add (.const 0) (.const 0))))
      (e2 := .mul (.const (mq (N + 1))) (.const (mq (N + 1)))) fun v => by simp only [RE.ev]; glq
  refine R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.eqv_trans (R.log_respects _ ((R.natPB N).mul (R.natPB N)) hy)
    (R.log_mul _ _))) ?_
  exact RE.eqv [R.lnat N] (e1 := .mul (.const qhalf) (.add (.var 0) (.var 0))) (e2 := .var 0) fun v => by
    simp only [RE.ev]; unfold qhalf; glq

/-- **`Im log(1+N) = 0`**. -/
theorem log_nat1_im {e S N : Nat} (hz : LD e S (ofR (R.ofQ 1) + ofR (R.ofQ (mq N)))) :
    R.Eqv (lgD e S (ofR (R.ofQ 1) + ofR (R.ofQ (mq N))) hz).im (R.ofQ 0) :=
  R.eqv_trans (R.arctan_respects (RE.eqv [R.inv (R.ofQ 1 + R.ofQ (mq N)) (R.posBound_of_ge e hz.1)]
    (e1 := .mul (.add (.const 0) (.const 0)) (.var 0)) (e2 := .const 0) fun v => by simp only [RE.ev]; glq))
    R.arctan_zero

/-- `(1 + N − ½)/(N+1) − 1 = −1/(2N+2)`. -/
def qN (N : Nat) : Q := (1 + mq N + -qhalf) * invSucc N + -1

theorem qN_eqv (N : Nat) : Q.Eqv (qN N) (-⟨1, 2 * N + 1 + 1, Nat.succ_pos _⟩) := by
  unfold qN qhalf; glq

/-- **`φ′(1+N) = log(1+N) − 1/(2N+2)`**. -/
theorem phDD_nat {S N : Nat} (hz : SD 1 S (ofR (R.ofQ 1) + ofR (R.ofQ (mq N)))) :
    Eqv (phDD 1 S _ hz) (ofR (R.lnat N + R.ofQ (qN N))) := by
  have hi := inv_nat1 N (apart_of_re hz.1.1)
  have hre := log_nat1_re (e := 2 * 1 + 1) hz.1
  have him := log_nat1_im (e := 2 * 1 + 1) hz.1
  show Eqv (ofR (R.ofQ 1) * lgD (2 * 1 + 1) S _ hz.1 + ((ofR (R.ofQ 1) + ofR (R.ofQ (mq N))) +
    -ofR (R.ofQ qhalf)) * inv _ (apart_of_re hz.1.1) + -ofR (R.ofQ 1)) _
  generalize lgD (2 * 1 + 1) S (ofR (R.ofQ 1) + ofR (R.ofQ (mq N))) hz.1 = L at hre him
  refine eqv_trans (add_respects (add_respects (eqv_refl _) (mul_respects (eqv_refl _) hi)) (eqv_refl _)) ⟨?_, ?_⟩
  · refine R.eqv_trans ?_ (R.add_respects hre (R.eqv_refl _))
    exact RE.eqv [L.re, L.im] (e1 := .add (.add (.add (.mul (.const 1) (.var 0)) (.neg (.mul (.const 0) (.var 1))))
        (.add (.mul (.add (.add (.const 1) (.const (mq N))) (.neg (.const qhalf))) (.const (invSucc N)))
          (.neg (.mul (.add (.add (.const 0) (.const 0)) (.neg (.const 0))) (.const 0))))) (.neg (.const 1)))
      (e2 := .add (.var 0) (.const (qN N))) fun v => by simp only [RE.ev]; unfold qN qhalf; glq
  · refine R.eqv_trans ?_ him
    exact RE.eqv [L.re, L.im] (e1 := .add (.add (.add (.mul (.const 1) (.var 1)) (.mul (.const 0) (.var 0)))
        (.add (.mul (.add (.add (.const 1) (.const (mq N))) (.neg (.const qhalf))) (.const 0))
          (.mul (.add (.add (.const 0) (.const 0)) (.neg (.const 0))) (.const (invSucc N))))) (.neg (.const 0)))
      (e2 := .var 1) fun v => by simp only [RE.ev]; unfold qhalf; glq

/-! ## The rational check, as a family -/

theorem rho4_le (Y : Nat) : Q.Le (rhoBd Y + rhoBd Y + (rhoBd Y + rhoBd Y)) ⟨1, Y + 1, Nat.succ_pos Y⟩ := by
  have e : Q.Eqv (⟨((2 * Y + 3 : Nat) : Int), 3 * (Y + 1) * (Y + 1), Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos Y)) (Nat.succ_pos Y)⟩ : Q)
      (rhoBd Y + rhoBd Y + (rhoBd Y + rhoBd Y)) := by unfold rhoBd; glq
  refine Q.le_of_eqv_of_le e ?_
  unfold Q.Le; show ((2 * Y + 3 : Nat) : Int) * ((Y + 1 : Nat) : Int) ≤ 1 * ((3 * (Y + 1) * (Y + 1) : Nat) : Int)
  apply le_of_sub_eq_nat (Y * Y + Y); push_cast; iring

theorem rho4_nonneg (Y : Nat) : Q.Le 0 (rhoBd Y + rhoBd Y + (rhoBd Y + rhoBd Y)) := by
  have e : Q.Eqv (⟨((2 * Y + 3 : Nat) : Int), 3 * (Y + 1) * (Y + 1), Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos Y)) (Nat.succ_pos Y)⟩ : Q)
      (rhoBd Y + rhoBd Y + (rhoBd Y + rhoBd Y)) := by unfold rhoBd; glq
  exact Q.le_of_le_of_eqv (tq_nonneg_of (Int.natCast_nonneg _)) e

theorem farOK_fam (i M : Nat) (hM : 64 * (i + 2) + 5 ≤ M) :
    psiFarOK 1 (M + 1) (64 * (i + 2)) (32 * i + 31) = true := by
  have c1 : Q.Le (invSucc 3) 1 := by decide
  have c2 : Z0 ≤ 64 * (i + 2) + 1 := by show 8 * (5 + 1) ≤ 64 * (i + 2) + 1; omega
  have c3 : Q.Le (mq (64 * (i + 2) + 6)) (1 + mq (M + 1)) := by
    unfold Q.Le; simp only [add_num, add_den, mq, ofInt, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]
    push_cast; omega
  have h4 := rho4_le (64 * (i + 2))
  have c4 : Q.Le (rhoBd (64 * (i + 2)) + rhoBd (64 * (i + 2)) + (rhoBd (64 * (i + 2)) + rhoBd (64 * (i + 2))))
      (invSucc 63) := Q.le_trans h4 (by unfold Q.Le invSucc; push_cast; omega)
  have c5 : Q.Le ((rhoBd (64 * (i + 2)) + rhoBd (64 * (i + 2)) + (rhoBd (64 * (i + 2)) + rhoBd (64 * (i + 2)))) *
      ⟨127, 125, by decide⟩) (invSucc (32 * i + 31)) := by
    refine Q.le_trans (Q.mul_le_mul (rho4_nonneg _) h4 (by decide) (Q.le_refl _)) ?_
    unfold Q.Le; simp only [mul_num, mul_den, invSucc]; push_cast; omega
  simp only [psiFarOK, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩

/-! ## `ψ(1) = −γ` -/

theorem psi1_fin (i : Nat) :
    Q.Le (mq (2 * (1 * 2)) * mq (2 * (0 + 1)) * invSucc (32 * i + 31) +
      (invSucc (8 * i + 7) + invSucc (8 * i + 7) + invSucc (4 * i + 3))) (0 + invSucc i) := by
  have e1 : Q.Eqv (mq (2 * (1 * 2)) * mq (2 * (0 + 1)) * invSucc (32 * i + 31) +
      (invSucc (8 * i + 7) + invSucc (8 * i + 7) + invSucc (4 * i + 3))) ⟨3, 4 * i + 4, by omega⟩ := by glq
  have e2 : Q.Eqv (0 + invSucc i) ⟨1, i + 1, by omega⟩ := by glq
  refine Q.le_of_eqv_of_le (Q.eqv_symm e1) (Q.le_of_le_of_eqv ?_ (Q.eqv_symm e2))
  unfold Q.Le; show (3 : Int) * ((i + 1 : Nat) : Int) ≤ 1 * ((4 * i + 4 : Nat) : Int)
  push_cast; omega

theorem q_abs_le (N : Nat) : R.Le (R.abs (R.ofQ (qN N))) (R.ofQ ⟨1, 2 * N + 1 + 1, Nat.succ_pos _⟩) :=
  R.le_of_eqv (R.eqv_trans (R.abs_respects (R.eqv_trans (R.ofQ_eqv (qN_eqv N))
    (RE.eqv [] (e1 := .const (-⟨1, 2 * N + 1 + 1, Nat.succ_pos _⟩)) (e2 := .neg (.const ⟨1, 2 * N + 1 + 1, Nat.succ_pos _⟩))
      fun v => by simp only [RE.ev]; exact Q.eqv_refl _)))
    (R.eqv_trans (R.abs_neg_eqv _) (R.abs_of_nonneg (R.ofQ_le (tq_nonneg_of (by show (0 : Int) ≤ 1; decide))))))

/-- **`ψ(1) = −γ`**: `Re ψ(1) = −Re γ`, `Im ψ(1) = 0`, for any witnesses. -/
theorem psi_one {j S : Nat} (h1 : ZStrip j (ofR (R.ofQ 1))) (h2 : R.Le (norm (ofR (R.ofQ 1))) (R.ofQ (mq S)))
    (a : Apart0 (Gam j S _ h1 h2)) :
    R.Eqv (GamD j S _ h1 h2 * inv _ a).re (-eulerGamma.re) ∧ R.Eqv (GamD j S _ h1 h2 * inv _ a).im (R.ofQ 0) := by
  have key : ∀ i, R.Le (R.abs ((GamD j S _ h1 h2 * inv _ a).re + -(-eulerGamma.re))) (R.ofQ (0 + invSucc i)) ∧
      R.Le (R.abs ((GamD j S _ h1 h2 * inv _ a).im + -(R.ofQ 0))) (R.ofQ (0 + invSucc i)) := by
    intro i
    obtain ⟨D, hD⟩ : ∃ D, dμ (2 * Kb 1) 0 (8 * i + 7) = D := ⟨_, rfl⟩
    obtain ⟨hs, hz, X, -, hX, hE⟩ := psi_shift_far (m := 0)
      (farOK_fam i (64 * (i + 2) + 5 + D) (by omega)) h1 h2 a (R.le_refl _)
    have hP := phDD_nat hz
    generalize phDD _ _ _ hz = P at hX hP
    have hsum := sumI_one hs (64 * (i + 2) + 5 + D + 1)
    generalize sumI hs (64 * (i + 2) + 5 + D + 1) = Sm at hE hsum
    have hg := gam_close (8 * i + 7) (64 * (i + 2) + 5 + D) (by omega)
    generalize eulerGamma.re = G at hg ⊢
    generalize hMdef : 64 * (i + 2) + 5 + D = M at hP hsum hg
    generalize GamD j S _ h1 h2 * inv _ a = ψ1 at hE ⊢
    have hXP : R.Le (norm (X + -P)) (R.ofQ (mq (2 * (1 * 2)) * mq (2 * (0 + 1)) * invSucc (32 * i + 31))) := hX
    constructor
    · have e1 : R.Eqv ψ1.re (X.re + -R.ofQ (tqsum invSucc M)) :=
        R.eqv_trans hE.1 (R.add_respects (R.eqv_refl _) (R.neg_respects (R.eqv_trans hsum.1 (R.ofQ_eqv (hqN1_tq M)))))
      have E : R.Eqv (ψ1.re + -(-G)) ((X.re + -P.re) + (-(gN M + -G) + R.ofQ (qN (M + 1)))) :=
        R.eqv_trans (R.add_respects e1 (R.eqv_refl _)) (R.eqv_trans
          (RE.eqv [X.re, R.lnat (M + 1), G]
            (e1 := .add (.add (.var 0) (.neg (.const (tqsum invSucc M)))) (.neg (.neg (.var 2))))
            (e2 := .add (.add (.var 0) (.neg (.add (.var 1) (.const (qN (M + 1))))))
              (.add (.neg (.add (.add (.const (tqsum invSucc M)) (.neg (.var 1))) (.neg (.var 2))))
                (.const (qN (M + 1))))) fun v => by simp only [RE.ev]; glq)
          (R.add_respects (R.add_respects (R.eqv_refl _) (R.neg_respects (R.eqv_symm hP.1))) (R.eqv_refl _)))
      have b1 : R.Le (R.abs (X.re + -P.re))
          (R.ofQ (mq (2 * (1 * 2)) * mq (2 * (0 + 1)) * invSucc (32 * i + 31))) := R.le_trans (abs_re_le (X + -P)) hXP
      have b2 : R.Le (R.abs (-(gN M + -G))) (R.ofQ (invSucc (8 * i + 7) + invSucc (8 * i + 7))) :=
        R.le_of_eqv_of_le (R.abs_neg_eqv (gN M + -G)) hg
      have b3 := q_abs_le (M + 1)
      have hq3 : Q.Le (⟨1, 2 * (M + 1) + 1 + 1, Nat.succ_pos _⟩ : Q) (invSucc (4 * i + 3)) := by
        unfold Q.Le invSucc; push_cast; omega
      refine R.le_of_eqv_of_le (R.abs_respects E) (R.le_trans (R.abs_add_le _ _) ?_)
      refine R.le_trans (R.add_le_add b1 (R.le_trans (R.abs_add_le _ _) (R.add_le_add b2 b3))) ?_
      refine R.le_trans (R.le_of_eqv (R.eqv_trans (R.add_respects (R.eqv_refl _) R.ofQ_add) R.ofQ_add)) (R.ofQ_le ?_)
      exact Q.le_trans (Q.add_le_add (Q.le_refl _) (Q.add_le_add (Q.le_refl _) hq3)) (psi1_fin i)
    · have e1 : R.Eqv ψ1.im (X.im + -(R.ofQ 0)) := R.eqv_trans hE.2 (R.add_respects (R.eqv_refl _) (R.neg_respects hsum.2))
      have E : R.Eqv (ψ1.im + -(R.ofQ 0)) ((X.im + -P.im) + P.im) :=
        R.eqv_trans (R.add_respects e1 (R.eqv_refl _)) (RE.eqv [X.im, P.im]
          (e1 := .add (.add (.var 0) (.neg (.const 0))) (.neg (.const 0)))
          (e2 := .add (.add (.var 0) (.neg (.var 1))) (.var 1)) fun v => by simp only [RE.ev]; glq)
      refine R.le_of_eqv_of_le (R.abs_respects E) (R.le_trans (R.abs_add_le _ _) ?_)
      have hPi : R.Le (R.abs P.im) (R.ofQ 0) :=
        R.le_of_eqv (R.eqv_trans (R.abs_respects hP.2) R.abs_zero_eqv)
      refine R.le_trans (R.add_le_add (R.le_trans (abs_im_le (X + -P)) hXP) hPi) ?_
      refine R.le_trans (R.le_of_eqv R.ofQ_add) (R.ofQ_le (Q.le_trans ?_ (psi1_fin i)))
      exact Q.add_le_add (Q.le_refl _) (Q.add_nonneg (Q.add_nonneg (invSucc_nonneg _) (invSucc_nonneg _)) (invSucc_nonneg _))
  exact ⟨R.eqv_of_abs_sub_le_zero (R.le_of_le_add_all fun i => (key i).1),
    R.eqv_of_abs_sub_le_zero (R.le_of_le_add_all fun i => (key i).2)⟩

end Cx

end TDLean.Constructive
