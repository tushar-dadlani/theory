import TDLean.Millennium.BSDThetaRegCx
import TDLean.Millennium.BSDMellinCx3
import TDLean.Constructive.CxBSDTh8
import TDLean.Constructive.CxCE

/-!
# BSD-3: the entire continuation and functional equation of `L(y² = x³ − x, s)`, choice-free

The three tower descriptions of the theta function of `η(4τ)²η(8τ)²` agree. For real `u` and
`λ = β eᵘ` (`β = 2π/√32 = e^{lB}`, `lamU`):

* `Phi32 u = θ_A(·)·Ψ₁,χ₄(·)` (the product of one-sided series of `CxBSDTh8`, which satisfies
  `Phi32_feq`) is `(1 + 2Ψ_A(λ))Ψ_B(λ)` termwise (`thA_glue`, `psi_glue`: `π(m+1)² e^{u − (3/2)log 2}
  = (m+1)²λ`);
* `(1 + 2Ψ_A)Ψ_B = Σ_n c_n q^n` (`theta_qseries`, `q = e^{−λ}`);
* `PhiE u = Σ_{n≥1} aₙ e^{−βn eᵘ}` (the Mellin side, `BSDMellinCx2`) is `Σ_n c_n q^n` (`aN_W32_eq`).

Hence **`PhiE_eq_Phi32`** and **`PhiE_feq`**: `Φ(−u) = e^{2u}Φ(u)` for the Mellin side's `Φ`, which removes
the hypothesis of `LamE_eq`:

* **`L_W32_continuation`**: `Λ(w) = I(w) + I(2 − w)` is holomorphic on every disk, `Λ(2 − w) = Λ(w)`, and
  `Λ(w) = (√32/2π)^w Γ(w) L(E, w)` on `Re w ≥ 3 + 1/(j+1)` — the entire continuation and the functional
  equation of `L(y² = x³ − x, s)` (conductor 32, root number `+1`), in the Constructive tower.

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q

set_option linter.unusedSimpArgs false

/-- `λ = β eᵘ`. -/
abbrev lamU (u : R) : R := R.exp lB * R.exp u

theorem lamU_ge (u : R) : R.Le (R.ofQ (invSucc (eB (R.bound u + 1)))) (lamU u) := by
  refine R.le_trans (mel_hy u) (R.le_of_eqv_of_le (RE.eqv [R.exp u] (e1 := .var 0)
    (e2 := .mul (.const 1) (.var 0)) fun v => by qrc) (R.mul_le_mul_nonneg
      (R.one_le_exp lB_nonneg) (R.exp_nonneg _)))

/-! ## The Mellin side is `Σ c_n q^n` -/

theorem qB_tN (u : R) (m : Nat) :
    Eqv (qB (CF.aN CF.W32) u m) (CF.tN (lamU u) (m + 1)) := by
  show Eqv (ofZ (CF.aN CF.W32 (m + 1)) * exp (-ofR (R.exp (Lb m) * R.exp u)))
    (ofZ (CF.thetaCoeff (m + 1)) * ofR (R.exp (-(R.ofQ (mq (m + 1)) * lamU u))))
  rw [CF.aN_W32_eq (m + 1) (Nat.succ_pos m)]
  refine mul_respects (eqv_refl _) (eqv_trans (exp_respects (neg_ofR_eqv _)) (eqv_trans (exp_ofR _)
    (ofR_respects' (R.exp_respects (R.neg_respects ?_)))))
  refine R.eqv_trans (R.mul_respects (expLb m) (R.eqv_refl _)) ?_
  exact RE.eqv [R.exp lB, R.exp u] (e1 := .mul (.mul (.var 0) (.const (mq (m + 1)))) (.var 1))
    (e2 := .mul (.const (mq (m + 1))) (.mul (.var 0) (.var 1))) fun v => by qring

theorem PhiE_qseries (u : R) {K j : Nat} (hN : DBound (CF.tN (lamU u)) K j) :
    Eqv (PhiE u) (dLim (CF.tN (lamU u)) hN) := by
  have hN' : DBound (fun m => CF.tN (lamU u) (m + 1)) _ _ :=
    CF.dbound_of_eqv (qB_dbound aN_W32_bd u) fun m => eqv_symm (qB_tN u m)
  have e1 : Eqv (PhiE u) (dLim (fun m => CF.tN (lamU u) (m + 1)) hN') :=
    dLim_congr _ _ (qB_tN u)
  refine eqv_trans e1 (eqv_symm (eqv_trans (dLim_succ hN hN') ?_))
  refine eqv_trans (add_respects ?_ (eqv_refl _)) (zero_add' _)
  show Eqv (ofZ (CF.thetaCoeff 0) * _) _
  rw [CF.thetaCoeff_zero]; exact CF.ofZ_zero_mul _

/-! ## The theta side is `(1 + 2Ψ_A)Ψ_B` -/

/-- The shift of `Phi32`: `x = u − (5/2) log 2`. -/
abbrev xU (u : R) : R := u + -(R.ofQ (mq 5 * invSucc 1) * R.lnat 1)

/-- **The exponent identity** `π(m+1)² e^{x} · 2 = (m+1)² λ`. -/
theorem core_exp (u : R) (m : Nat) :
    R.Eqv (R.exp (R.Lm m) * R.exp (xU u + R.lnat 1)) (R.ofQ (mq ((m + 1) ^ 2)) * lamU u) := by
  have e1 : R.Eqv (R.Lm m + (xU u + R.lnat 1)) (((lB + u) + R.lnat m) + R.lnat m) := by
    show R.Eqv (R.lpi + (R.lnat m + R.lnat m) + (u + -(R.ofQ (mq 5 * invSucc 1) * R.lnat 1) + R.lnat 1))
      (((R.lpi + -(R.ofQ (mq 3 * invSucc 1) * R.lnat 1) + u) + R.lnat m) + R.lnat m)
    exact RE.eqv [R.lpi, R.lnat m, R.lnat 1, u]
      (e1 := .add (.add (.var 0) (.add (.var 1) (.var 1)))
        (.add (.add (.var 3) (.neg (.mul (.const (mq 5 * invSucc 1)) (.var 2)))) (.var 2)))
      (e2 := .add (.add (.add (.add (.var 0) (.neg (.mul (.const (mq 3 * invSucc 1)) (.var 2))))
        (.var 3)) (.var 1)) (.var 1)) fun v => by qrc
  refine R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.eqv_trans (R.exp_respects e1) ?_)
  refine R.eqv_trans (R.exp_add _ _) (R.eqv_trans (R.mul_respects (R.exp_add _ _) (R.exp_lnat m)) ?_)
  refine R.eqv_trans (R.mul_respects (R.mul_respects (R.exp_add _ _) (R.exp_lnat m)) (R.eqv_refl _)) ?_
  exact RE.eqv [R.exp lB, R.exp u]
    (e1 := .mul (.mul (.mul (.var 0) (.var 1)) (.const (mq (m + 1)))) (.const (mq (m + 1))))
    (e2 := .mul (.const (mq ((m + 1) ^ 2))) (.mul (.var 0) (.var 1))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt
      simp only [mul_num, mul_den]; push_cast; ring

theorem core_expA (u : R) (m : Nat) :
    R.Eqv (R.exp (R.Lm m) * R.exp (xU u + R.lnat 7)) (R.ofQ (mq (4 * (m + 1) ^ 2)) * lamU u) := by
  have h7 : R.Eqv (R.exp (xU u + R.lnat 7)) (R.exp (xU u) * R.ofQ (mq 8)) :=
    R.eqv_trans (R.exp_add _ _) (R.mul_respects (R.eqv_refl _) (R.exp_lnat 7))
  have h1 : R.Eqv (R.exp (xU u + R.lnat 1)) (R.exp (xU u) * R.ofQ (mq 2)) :=
    R.eqv_trans (R.exp_add _ _) (R.mul_respects (R.eqv_refl _) (R.exp_lnat 1))
  have hc := core_exp u m
  refine R.eqv_trans (R.mul_respects (R.eqv_refl _) h7) ?_
  refine R.eqv_trans ?_ (R.eqv_trans (R.mul_respects (R.eqv_refl (R.ofQ (mq 4))) (R.eqv_trans
    (R.mul_respects (R.eqv_refl (R.exp (R.Lm m))) (R.eqv_symm h1)) hc)) ?_)
  · exact RE.eqv [R.exp (R.Lm m), R.exp (xU u)]
      (e1 := .mul (.var 0) (.mul (.var 1) (.const (mq 8))))
      (e2 := .mul (.const (mq 4)) (.mul (.var 0) (.mul (.var 1) (.const (mq 2))))) fun v => by qrc
  · exact RE.eqv [lamU u] (e1 := .mul (.const (mq 4)) (.mul (.const (mq ((m + 1) ^ 2))) (.var 0)))
      (e2 := .mul (.const (mq (4 * (m + 1) ^ 2))) (.var 0)) fun v => by
        simp only [RE.ev]; unfold Q.Eqv mq ofInt
        simp only [mul_num, mul_den]; push_cast; ring

theorem vN_chi4 (m : Nat) : vN 3 chi4v (m + 1) = CF.chi4N (m + 1) := by
  unfold vN chi4v CF.chi4N
  have h := Nat.mod_lt (m + 1) (show 0 < 3 + 1 by decide)
  generalize (m + 1) % (3 + 1) = r at h ⊢
  rcases r with _ | _ | _ | _ | r
  · rfl
  · rfl
  · rfl
  · rfl
  · omega

theorem bsgn_pow : ∀ m : Nat, bsgn ((m : Int) + 1) = (-1) ^ (m + 1)
  | 0 => rfl
  | m + 1 => by
    rw [pow_succ, ← bsgn_pow m]
    unfold bsgn
    have : ((m + 1 : Nat) : Int) + 1 = ((m : Int) + 1) + 1 := by push_cast; ring
    rw [this]
    rcases Int.emod_two_eq_zero_or_one ((m : Int) + 1) with h | h
    · rw [h, show ((m : Int) + 1 + 1) % 2 = 1 by omega]; rfl
    · rw [h, show ((m : Int) + 1 + 1) % 2 = 0 by omega]; rfl

theorem psi_term (u : R) (m : Nat) :
    Eqv (ofZ (vN 3 chi4v (m + 1)) * qto (xU u + R.lnat 1) m) (CF.tB (lamU u) m) := by
  show Eqv (ofZ (vN 3 chi4v (m + 1)) * (ofZ ((m + 1 : Nat) : Int) *
      ofR (R.exp (-(R.exp (R.Lm m) * R.exp (xU u + R.lnat 1))))))
    (ofZ (CF.chi4N (m + 1) * ((m + 1 : Nat) : Int)) * ofR (R.exp (-(R.ofQ (mq ((m + 1) ^ 2)) * lamU u))))
  rw [vN_chi4]
  exact eqv_trans (eqv_symm (Cx.mul_assoc _ _ _)) (mul_respects (eqv_symm (ofZ_mul _ _))
    (ofR_respects' (R.exp_respects (R.neg_respects (core_exp u m)))))

theorem thA_term (u : R) (m : Nat) : Eqv (thAterm (xU u + R.lnat 7) m) (CF.tA (lamU u) m) := by
  show Eqv (ofZ (bsgn ((m : Int) + 1)) * ofR (R.exp (-(R.exp (R.Lm m) * R.exp (xU u + R.lnat 7)))))
    (ofZ ((-1) ^ (m + 1)) * ofR (R.exp (-(R.ofQ (mq (4 * (m + 1) ^ 2)) * lamU u))))
  rw [bsgn_pow]
  exact mul_respects (eqv_refl _) (ofR_respects' (R.exp_respects (R.neg_respects (core_expA u m))))

theorem ofZ_two : Eqv (ofZ 2) (ofR (R.ofQ 2)) :=
  ⟨RE.eqv [] (e1 := .const (ofInt 2)) (e2 := .const 2) fun v => by
    simp only [RE.ev]; unfold Q.Eqv; decide, R.eqv_refl _⟩

/-- **The three theta functions agree**: the Mellin side's `Φ` is the theta side's `Φ`. -/
theorem PhiE_eq_Phi32 (u : R) : Eqv (PhiE u) (Phi32 u) := by
  have hl := lamU_ge u
  have hA : DBound (CF.tA (lamU u)) _ _ :=
    CF.dbound_of_eqv (thAterm_dbound (xU u + R.lnat 7)) fun m => eqv_symm (thA_term u m)
  have hB : DBound (CF.tB (lamU u)) _ _ :=
    CF.dbound_of_eqv (dbound_ofZ_mul (z := fun i => vN 3 chi4v (i + 1))
      (fun i => vN_bd' 3 chi4v chi4_bd (i + 1)) (qto_dbound (R.abs_le_bound1 (xU u + R.lnat 1))))
      fun m => eqv_symm (psi_term u m)
  have hN : DBound (CF.tN (lamU u)) _ 0 := CF.qe_dbound _ hl CF.thetaCoeff_bd CF.thetaCoeff_zero
  have eA : Eqv (dLim (thAterm (xU u + R.lnat 7)) (thAterm_dbound _)) (dLim _ hA) :=
    dLim_congr _ _ (thA_term u)
  have eB : Eqv (psiC4 (xU u + R.lnat 1)) (dLim _ hB) := by
    unfold psiC4 PsiO; exact dLim_congr _ _ (psi_term u)
  have eT := CF.theta_qseries _ hl hA hB hN
  refine eqv_trans (PhiE_qseries u hN) (eqv_symm ?_)
  show Eqv (thAt (xU u + R.lnat 7) * psiC4 (xU u + R.lnat 1)) _
  unfold thAt
  refine eqv_trans (mul_respects (add_respects (eqv_refl _) (mul_respects (eqv_symm ofZ_two) eA)) eB) ?_
  refine eqv_trans ?_ eT
  exact CE.eqv [dLim _ hA, dLim _ hB, ofZ 2]
    (e1 := .mul (.add (.const 1) (.mul (.var 2) (.var 0))) (.var 1))
    (e2 := .add (.var 1) (.mul (.var 2) (.mul (.var 0) (.var 1))))
    (fun v => by cering) (fun v => by cering)

/-- **The theta transformation for the Mellin side**: `Φ(−u) = e^{2u} Φ(u)`. -/
theorem PhiE_feq (u : R) : Eqv (PhiE (-u)) (exp (ofR (R.ofQ (mq 2) * u)) * PhiE u) :=
  eqv_trans (PhiE_eq_Phi32 (-u)) (eqv_trans (Phi32_feq u)
    (mul_respects (eqv_symm (exp_ofR _)) (eqv_symm (PhiE_eq_Phi32 u))))

/-- **The entire continuation and functional equation of `L(y² = x³ − x, s)`, choice-free**:
  `Λ(w) = I(w) + I(2 − w)` is holomorphic on every disk, `Λ(2 − w) = Λ(w)`, and
  `Λ(w) = (√32/2π)^w Γ(w) L(E, w)` on `Re w ≥ 3 + 1/(j+1)`. -/
theorem L_W32_continuation :
    (∀ S : Nat, HoloOn (Ball S) (fun w _ => LamE w)) ∧ (∀ w : Cx, Eqv (LamE (two + -w)) (LamE w)) ∧
    ∀ {j S : Nat} {w : Cx} (hσ : SigB j w) (hS : R.Le (norm w) (R.ofQ (mq S))),
      Eqv (LamE w) ((exp (-(w * ofR lB)) * Gam 1 S w (zstripB hσ) hS) * CF.Lsharp CF.W32 0 0 (zsharp_of hσ)) :=
  ⟨LamE_holo, LamE_symm, fun hσ hS => LamE_eq PhiE_feq hσ hS⟩

end TDLean.Millennium.BSD.MCx
