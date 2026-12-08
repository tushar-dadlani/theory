import TDLean.Millennium.BSDQFE3
import TDLean.Millennium.BSDeTheta1

/-!
# Quartic twists, functional equation IV: `Λ_D(2 − w) = ε_D Λ_D(w)`, choice-free

For every `D ≠ 0` fourth-power-free, with `N = NQ D = 4p` (`p = pD D`) and `Φ_c` the theta series of
`a_n(y² = x³ − Dx)` (`BSDMellinCx2`):

* `PhiK`: the dual side of the two-table transformation `PhiU_feq` collapses,
  `2 Σ_{k,l} κ_{kl} Φ_{c_{kl}}(t) = ε_D K Φ_{c_K}(t)` (termwise from the finite identity `kap_csI`);
* `Phi_sparse2`: `Φ_{c₂}(t) = Φ_c(t + log 2)` for `c₂(n) = [2 ∣ n] c(n/2)`;
* **`thetaFE_self_D`**: `Φ_c(−u − ℓ) = ε_D e^{2u} Φ_c(u − ℓ)` (`ThetaFEPE`) at the scale
  `scD D`: `ℓ = log p` when `K2 D` (`K = 2`), `ℓ = log p + ½ log 2` otherwise (`K = 1`);
* `scD_ND`: `32 e^{2ℓ} = N_D`, the conductor of `BSDQEps`, so `e^{ℓ − lB} = √N_D / 2π`;
* **`LamD_feq`**: `Λ_D = LamDE D` is entire, `Λ_D(2 − w) = ε_D Λ_D(w)`, and on `Re w ≥ 3 + 1/(j+1)`
  `Λ_D(w) = (√N_D/2π)^w Γ(w) L(E_D, w)` (as `e^{−w(lB − ℓ)} Γ(w) Σ aₙ n^{−w}`).

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.BSD.QG

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Millennium.BSD.CF
open TDLean.Millennium.BSD.QT
open TDLean.Millennium.BSD.QTh (Uh kap KKq csI csI_bd indT PhiU_feq tcQ_bd)

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

/-! ## 1. Finite linear combinations of dominated series -/

theorem dbound_zeroC : DBound (fun _ => ofR (R.ofQ 0)) 0 0 := fun _ =>
  R.le_trans norm_zero_le' (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.rpow_nonneg _ _))

/-- The bound of `Σ_{r<n} w_r f_r`. -/
def KL (w : ℕ → Cx) (Ks : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => KL w Ks n + cxM (w n) * Ks n

theorem dbLin (w : ℕ → Cx) (f : ℕ → ℕ → Cx) (Ks : ℕ → ℕ) (hf : ∀ r, DBound (f r) (Ks r) 0) :
    ∀ n, DBound (fun m => esum (fun r => w r * f r m) n) (KL w Ks n) 0
  | 0 => dbound_zeroC
  | n + 1 => DBound_add (dbLin w f Ks hf n) (DBound_cmul (w n) (hf n))

/-- **`Σ_r w_r Σ_m f_r(m) = Σ_m Σ_r w_r f_r(m)`** for finitely many dominated series. -/
theorem dLin (w : ℕ → Cx) (f : ℕ → ℕ → Cx) (Ks : ℕ → ℕ) (hf : ∀ r, DBound (f r) (Ks r) 0) :
    ∀ n, Eqv (esum (fun r => w r * dLim (f r) (hf r)) n)
      (dLim (fun m => esum (fun r => w r * f r m) n) (dbLin w f Ks hf n))
  | 0 => eqv_trans (esum_dLim (f := fun (_ : ℕ) (_ : ℕ) => ofR (R.ofQ 0)) (fun _ => dbound_zeroC) 0)
      (dLim_congr _ _ fun _ => eqv_refl _)
  | n + 1 => eqv_trans (add_respects (dLin w f Ks hf n)
      (eqv_symm (dLim_cmul (w n) (hf n) (DBound_cmul (w n) (hf n)))))
      (eqv_symm (dLim_add (dbLin w f Ks hf n) (DBound_cmul (w n) (hf n)) (dbLin w f Ks hf (n + 1))))

theorem esum_mulR (a : ℕ → Cx) (E : Cx) (n : ℕ) : Eqv (esum (fun l => a l * E) n) (esum a n * E) :=
  eqv_trans (esum_respects' fun _ _ => mul_comm' _ _) (eqv_trans (eqv_symm (mul_esum' E a n)) (mul_comm' _ _))

theorem one_mulC (X : Cx) : Eqv (ofR (R.ofQ 1) * X) X :=
  CE.eqv [X] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) (fun v => by cering2) (fun v => by cering2)

theorem Phi_congr {c c' : ℕ → ℤ} (h : ∀ m, c (m + 1) = c' (m + 1)) {B B' : ℕ} (hc : CBd c B) (hc' : CBd c' B')
    (u : R) : Eqv (MCx.Phi c hc u) (MCx.Phi c' hc' u) :=
  dLim_congr _ _ fun m => by
    show Eqv (ofZ (c (m + 1)) * _) (ofZ (c' (m + 1)) * _)
    rw [h m]; exact eqv_refl _

/-! ## 2. The dual side -/

theorem cKD_bd {D : ℤ} (hD0 : D ≠ 0) : CBd (cKD D) 6 := fun m => by
  unfold cKD
  cases K2 D
  · exact tcQ_bd hD0 m
  · show (if (m + 1) % 2 = 0 then thetaCoeffQ D ((m + 1) / 2) else 0).natAbs ≤ 6 * (m + 1)
    by_cases h : (m + 1) % 2 = 0
    · rw [if_pos h]
      obtain ⟨j, hj⟩ : ∃ j, (m + 1) / 2 = j + 1 := ⟨(m + 1) / 2 - 1, by omega⟩
      have hb := tcQ_bd hD0 j
      rw [hj]
      generalize (thetaCoeffQ D (j + 1)).natAbs = X at hb ⊢
      omega
    · rw [if_neg h]; exact Nat.zero_le _

/-- **The dual side collapses**: `2 Σ_{k,l} κ_{kl} Φ_{c_{kl}}(t) = ε_D K Φ_{c_K}(t)`. -/
theorem PhiK {D : ℤ} (hD0 : D ≠ 0) (hfree : ∀ m : ℕ, 2 ≤ m → ¬ m ^ 4 ∣ D.natAbs) {p P : ℕ} (hp : 1 ≤ p)
    (hP : 4 * p = P + 1) (hN : P + 1 = NQ D) {B : ℕ} (hcK : CBd (cKD D) B) (u : R) :
    Eqv (ofZ 2 * esum (fun k => esum (fun l => kap P (TQ D) k l *
        MCx.Phi (csI p k l) (csI_bd p k l (by omega)) u) (P + 1)) (P + 1))
      (ofZ (epsD D * KD D) * MCx.Phi (cKD D) hcK u) := by
  unfold MCx.Phi
  have hp0 : 0 < p := by omega
  have i0 : ∀ k, Eqv (esum (fun l => kap P (TQ D) k l * dLim (qB (csI p k l) u) (qB_dbound (csI_bd p k l hp0) u)) (P + 1))
      (dLim (fun m => esum (fun l => kap P (TQ D) k l * qB (csI p k l) u m) (P + 1))
        (dbLin (kap P (TQ D) k) (fun l => qB (csI p k l) u) (fun _ => cxM (exp (-(w4 * ofR u))) * (2 * 6 * tbK 0 4))
          (fun l => qB_dbound (csI_bd p k l hp0) u) (P + 1))) := fun k =>
    dLin (kap P (TQ D) k) (fun l => qB (csI p k l) u) (fun _ => cxM (exp (-(w4 * ofR u))) * (2 * 6 * tbK 0 4))
      (fun l => qB_dbound (csI_bd p k l hp0) u) (P + 1)
  refine eqv_trans (mul_respects (eqv_refl _) (esum_respects' fun k _ => i0 k)) ?_
  refine eqv_trans (mul_respects (eqv_refl _) (esum_respects' fun k _ => eqv_symm (one_mulC _))) ?_
  refine eqv_trans (mul_respects (eqv_refl _) (dLin (fun _ => ofR (R.ofQ 1)) _ _
    (fun k => dbLin (kap P (TQ D) k) (fun l => qB (csI p k l) u) (fun _ => cxM (exp (-(w4 * ofR u))) * (2 * 6 * tbK 0 4))
      (fun l => qB_dbound (csI_bd p k l hp0) u) (P + 1)) (P + 1))) ?_
  refine eqv_trans (eqv_symm (dLim_cmul _ _ (DBound_cmul _ (dbLin (fun _ => ofR (R.ofQ 1)) _ _
    (fun k => dbLin (kap P (TQ D) k) (fun l => qB (csI p k l) u) (fun _ => cxM (exp (-(w4 * ofR u))) * (2 * 6 * tbK 0 4))
      (fun l => qB_dbound (csI_bd p k l hp0) u) (P + 1)) (P + 1))))) ?_
  refine eqv_trans ?_ (dLim_cmul _ _ (DBound_cmul _ (qB_dbound hcK u)))
  refine dLim_congr _ _ fun m => ?_
  show Eqv (ofZ 2 * esum (fun k => ofR (R.ofQ 1) * esum (fun l => kap P (TQ D) k l *
      (ofZ (csI p k l (m + 1)) * exp (-ofR (R.exp (Lb m) * R.exp u)))) (P + 1)) (P + 1))
    (ofZ (epsD D * KD D) * (ofZ (cKD D (m + 1)) * exp (-ofR (R.exp (Lb m) * R.exp u))))
  generalize exp (-ofR (R.exp (Lb m) * R.exp u)) = E
  have i1 : ∀ k, Eqv (ofR (R.ofQ 1) * esum (fun l => kap P (TQ D) k l * (ofZ (csI p k l (m + 1)) * E)) (P + 1))
      (esum (fun l => kap P (TQ D) k l * ofZ (csI p k l (m + 1))) (P + 1) * E) := fun k =>
    eqv_trans (one_mulC _) (eqv_trans (esum_respects' fun l _ => eqv_symm (Cx.mul_assoc _ _ _))
      (esum_mulR _ _ _))
  refine eqv_trans (mul_respects (eqv_refl _) (eqv_trans (esum_respects' fun k _ => i1 k) (esum_mulR _ _ _))) ?_
  refine eqv_trans (eqv_symm (Cx.mul_assoc _ _ _)) ?_
  refine eqv_trans (mul_respects (kap_csI hD0 hfree hP hN (m + 1)) (eqv_refl _)) ?_
  exact eqv_trans (mul_respects (ofZ_mul _ _) (eqv_refl _)) (Cx.mul_assoc _ _ _)

/-! ## 3. Sparse coefficients -/

/-- `c₂(n) = [2 ∣ n] c(n/2)`. -/
def sp2 (c : ℕ → ℤ) (n : ℕ) : ℤ := if n % 2 = 0 then c (n / 2) else 0

theorem lnat_odd (m : ℕ) : R.Eqv (R.lnat m + R.lnat 1) (R.lnat (2 * m + 1)) := by
  have h := lnat_add m 1
  rw [show (m + 1) * (1 + 1) - 1 = 2 * m + 1 by rw [Nat.mul_two]; omega] at h
  exact h

/-- **`Φ_{c₂}(t) = Φ_c(t + log 2)`**. -/
theorem Phi_sparse2 {c : ℕ → ℤ} {B B' : ℕ} (hc : CBd c B) (hc2 : CBd (sp2 c) B') (t : R) :
    Eqv (MCx.Phi (sp2 c) hc2 t) (MCx.Phi c hc (t + R.lnat 1)) := by
  unfold MCx.Phi
  refine eqv_symm (dLim_sparse (σ := fun m => 2 * m + 1) (fun m => show 2 * m + 1 < 2 * (m + 1) + 1 by omega) _ _ (fun m => ?_) (fun n hn => ?_))
  · show Eqv (ofZ (c (m + 1)) * exp (-ofR (R.exp (Lb m) * R.exp (t + R.lnat 1))))
      (ofZ (sp2 c (2 * m + 1 + 1)) * exp (-ofR (R.exp (Lb (2 * m + 1)) * R.exp t)))
    unfold sp2
    rw [if_pos (show (2 * m + 1 + 1) % 2 = 0 by omega), show (2 * m + 1 + 1) / 2 = m + 1 by omega]
    refine mul_respects (eqv_refl _) (exp_respects (neg_respects (ofR_respects' ?_)))
    refine R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.eqv_trans (R.exp_respects ?_) (R.exp_add _ _))
    refine R.eqv_trans ?_ (R.add_respects (R.add_respects (R.eqv_refl _) (lnat_odd m)) (R.eqv_refl _))
    exact RE.eqv [lB, R.lnat m, t, R.lnat 1]
      (e1 := .add (.add (.var 0) (.var 1)) (.add (.var 2) (.var 3)))
      (e2 := .add (.add (.var 0) (.add (.var 1) (.var 3))) (.var 2)) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den]; push_cast; ring
  · show Eqv (ofZ (sp2 c (n + 1)) * _) _
    unfold sp2
    rw [if_neg (show ¬ ((n + 1) % 2 = 0) from fun h => hn (n / 2) (show 2 * (n / 2) + 1 = n by omega))]
    exact Cx.ofZ_zero_mul _

/-! ## 4. The scales -/

/-- The scale `ℓ = log M`. -/
def scP (M : ℕ) : ScaleE where
  ℓ := R.lnat (M - 1)
  J := M
  K := M + 1
  h0 := R.lnat_nonneg _
  hJ := R.le_trans (lnat_le_pow (M - 1))
    (R.ofQ_le (ofInt_le (Int.ofNat_le.2 (Nat.pow_le_pow_right (by decide) (Nat.sub_le M 1)))))
  hK := R.le_trans (R.le_of_eqv (R.exp_lnat (M - 1))) (R.ofQ_le (ofInt_le (Int.ofNat_le.2 (by omega))))

/-- `p = N/4 = (M₀/4) r`. -/
def pD (D : ℤ) : ℕ := M0D D / 4 * rD D

theorem pD_spec {D : ℤ} (hD0 : D ≠ 0) (hfree : ∀ m : ℕ, 2 ≤ m → ¬ m ^ 4 ∣ D.natAbs) :
    4 * pD D = NQ D ∧ 1 ≤ pD D := by
  have hr := rD_pos hD0 hfree
  have hM : M0D D = 4 * (M0D D / 4) ∧ 1 ≤ M0D D / 4 := by
    rw [M0D_eq hD0 hfree]; unfold M0e; split
    · exact ⟨rfl, by decide⟩
    · exact ⟨rfl, by decide⟩
  unfold pD NQ
  refine ⟨?_, Nat.mul_le_mul hM.2 hr⟩
  conv_rhs => rw [hM.1]
  rw [Nat.mul_assoc]

/-- **The scale of `Λ_D`**: `log p` for `K = 2`, `log p + ½ log 2` for `K = 1`. -/
def scD (D : ℤ) : ScaleE :=
  bif K2 D then scP (pD D) else sc2 (max 1 (pD D)) (Nat.le_max_left 1 _)

/-! ## 5. The self-dual theta transformation -/

theorem lnat2p {p : ℕ} (hp : 1 ≤ p) : R.Eqv (R.lnat (2 * p - 1)) (R.lnat 1 + R.lnat (p - 1)) := by
  have h := lnat_add 1 (p - 1)
  rw [show (1 + 1) * (p - 1 + 1) - 1 = 2 * p - 1 by omega] at h
  exact R.eqv_symm h

theorem expShift (v : R) :
    Eqv (exp (ofR (R.ofQ (mq 2) * (v + R.ofQ (invSucc 1) * R.lnat 1))))
      (exp (ofR (R.ofQ (mq 2) * v)) * ofZ 2) := by
  have e1 : R.Eqv (R.ofQ (mq 2) * (v + R.ofQ (invSucc 1) * R.lnat 1)) (R.ofQ (mq 2) * v + R.lnat 1) :=
    RE.eqv [v, R.lnat 1]
      (e1 := .mul (.const (mq 2)) (.add (.var 0) (.mul (.const (invSucc 1)) (.var 1))))
      (e2 := .add (.mul (.const (mq 2)) (.var 0)) (.var 1)) fun w => by
        simp only [RE.ev]; unfold Q.Eqv
        simp only [add_num, add_den, mul_num, mul_den, mq, ofInt, invSucc]; push_cast; ring
  refine eqv_trans (exp_ofR _) (eqv_trans (ofR_respects' (R.eqv_trans (R.exp_respects e1)
    (R.eqv_trans (R.exp_add _ _) (R.mul_respects (R.eqv_refl _) (R.exp_lnat 1))))) ?_)
  exact eqv_trans (ofR_mul' _ _) (mul_respects (eqv_symm (exp_ofR _)) (eqv_refl _))

theorem cancel2 {X Y : Cx} (h : Eqv (ofZ 2 * X) (ofZ 2 * Y)) : Eqv X Y := by
  have h0 : Eqv (X + -Y) (ofR (R.ofQ 0)) := nat_cancel 1 (by
    refine eqv_trans (CE.eqv [X, Y] (e1 := .mul (.const (ofInt ((1 + 1 : ℕ) : ℤ))) (.add (.var 0) (.neg (.var 1))))
      (e2 := .add (.mul (.const (ofInt 2)) (.var 0)) (.neg (.mul (.const (ofInt 2)) (.var 1))))
      (fun v => by cering2) (fun v => by cering2)) ?_
    refine eqv_trans (add_respects h (eqv_refl _)) ?_
    exact CE.eqv [ofZ 2 * Y] (e1 := .add (.var 0) (.neg (.var 0))) (e2 := .const 0)
      (fun v => by cering2) (fun v => by cering2))
  refine eqv_trans (CE.eqv [X, Y] (e1 := .var 0) (e2 := .add (.add (.var 0) (.neg (.var 1))) (.var 1))
    (fun v => by cering2) (fun v => by cering2)) (eqv_trans (add_respects h0 (eqv_refl _)) ?_)
  exact CE.eqv [Y] (e1 := .add (.const 0) (.var 0)) (e2 := .var 0) (fun v => by cering2) (fun v => by cering2)

/-- **The self-dual theta transformation of `y² = x³ − Dx`**:
`Φ(−u − ℓ) = ε_D e^{2u} Φ(u − ℓ)` at the scale `scD D`, for every `D ≠ 0` fourth-power-free. -/
theorem thetaFE_self_D {D : ℤ} (hD0 : D ≠ 0) (hfree : ∀ m : ℕ, 2 ≤ m → ¬ m ^ 4 ∣ D.natAbs) :
    ThetaFEPE (scD D) (epsD D) (thetaCoeffQ D) (tcQ_bd hD0) := by
  obtain ⟨h4, hp⟩ := pD_spec hD0 hfree
  have hP : 4 * pD D = (NQ D - 1) + 1 := by have := NQ_pos hD0 hfree; omega
  have hN : (NQ D - 1) + 1 = NQ D := by have := NQ_pos hD0 hfree; omega
  have F := fun u => PhiU_feq (p := pD D) (P := NQ D - 1) hp hP (U := TQ D) (fun r _ s _ => TQ_bd D r s)
    (c := thetaCoeffQ D) (fun m => by rw [h4]; exact tc_NQ hD0 hfree (m + 1)) (tcQ_bd hD0) u
  have A := fun t => PhiK hD0 hfree hp hP hN (cKD_bd hD0) t
  unfold scD
  cases hK : K2 D
  · -- `K = 1`
    show ∀ v : R, Eqv (MCx.Phi (thetaCoeffQ D) (tcQ_bd hD0) (-v + -(R.lnat (max 1 (pD D) - 1) + R.ofQ (invSucc 1) * R.lnat 1)))
      (ofZ (epsD D) * (exp (ofR (R.ofQ (mq 2) * v)) *
        MCx.Phi (thetaCoeffQ D) (tcQ_bd hD0) (v + -(R.lnat (max 1 (pD D) - 1) + R.ofQ (invSucc 1) * R.lnat 1))))
    rw [show max 1 (pD D) = pD D by omega]
    intro v
    have hKD : KD D = 1 := by unfold KD; rw [hK]; rfl
    have hc : ∀ m, cKD D (m + 1) = thetaCoeffQ D (m + 1) := fun m => by unfold cKD; rw [hK]; rfl
    refine eqv_trans (Phi_respects _ _ (u' := -(v + R.ofQ (invSucc 1) * R.lnat 1) + -R.lnat (pD D - 1))
      (RE.eqv [v, R.lnat 1, R.lnat (pD D - 1)]
        (e1 := .add (.neg (.var 0)) (.neg (.add (.var 2) (.mul (.const (invSucc 1)) (.var 1)))))
        (e2 := .add (.neg (.add (.var 0) (.mul (.const (invSucc 1)) (.var 1)))) (.neg (.var 2))) fun w => by
          simp only [RE.ev]; unfold Q.Eqv
          simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, invSucc]; push_cast; ring)) ?_
    refine eqv_trans (F _) ?_
    refine eqv_trans (mul_respects (expShift v) (eqv_refl _)) ?_
    refine eqv_trans (Cx.mul_assoc _ _ _) ?_
    refine eqv_trans (mul_respects (eqv_refl _) (A _)) ?_
    rw [hKD, Int.mul_one]
    refine eqv_trans (mul_respects (eqv_refl _) (mul_respects (eqv_refl _)
      (eqv_trans (Phi_congr hc _ (tcQ_bd hD0) _) (Phi_respects _ _
        (u' := v + -(R.lnat (pD D - 1) + R.ofQ (invSucc 1) * R.lnat 1)) ?_)))) ?_
    · refine R.eqv_trans (R.add_respects (R.eqv_refl _) (R.neg_respects (lnat2p hp))) ?_
      exact RE.eqv [v, R.lnat 1, R.lnat (pD D - 1)]
        (e1 := .add (.add (.var 0) (.mul (.const (invSucc 1)) (.var 1))) (.neg (.add (.var 1) (.var 2))))
        (e2 := .add (.var 0) (.neg (.add (.var 2) (.mul (.const (invSucc 1)) (.var 1))))) fun w => by
          simp only [RE.ev]; unfold Q.Eqv
          simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, invSucc]; push_cast; ring
    · exact CE.eqv [exp (ofR (R.ofQ (mq 2) * v)), ofZ (epsD D),
          MCx.Phi (thetaCoeffQ D) (tcQ_bd hD0) (v + -(R.lnat (pD D - 1) + R.ofQ (invSucc 1) * R.lnat 1))]
        (e1 := .mul (.var 0) (.mul (.var 1) (.var 2))) (e2 := .mul (.var 1) (.mul (.var 0) (.var 2)))
        (fun w => by cering2) (fun w => by cering2)
  · -- `K = 2`
    intro u
    have hKD : KD D = 2 := by unfold KD; rw [hK]; rfl
    have hc : ∀ m, cKD D (m + 1) = sp2 (thetaCoeffQ D) (m + 1) := fun m => by unfold cKD; rw [hK]; rfl
    have hc2 : CBd (sp2 (thetaCoeffQ D)) 6 := fun m => by rw [← hc m]; exact cKD_bd hD0 m
    refine eqv_trans (F u) ?_
    refine eqv_trans (mul_respects (eqv_refl _) (cancel2
      (Y := ofZ (epsD D) * MCx.Phi (thetaCoeffQ D) (tcQ_bd hD0) (u + -R.lnat (pD D - 1))) (eqv_trans (A _) ?_))) ?_
    · rw [hKD]
      refine eqv_trans (mul_respects (ofZ_mul _ _) (eqv_trans (Phi_congr hc _ hc2 _)
        (eqv_trans (Phi_sparse2 (tcQ_bd hD0) hc2 _) (Phi_respects _ _ (u' := u + -R.lnat (pD D - 1)) ?_)))) ?_
      · refine R.eqv_trans (R.add_respects (R.add_respects (R.eqv_refl _) (R.neg_respects (lnat2p hp)))
          (R.eqv_refl _)) ?_
        exact RE.eqv [u, R.lnat 1, R.lnat (pD D - 1)]
          (e1 := .add (.add (.var 0) (.neg (.add (.var 1) (.var 2)))) (.var 1))
          (e2 := .add (.var 0) (.neg (.var 2))) fun w => by
            simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den]; push_cast; ring
      · exact CE.eqv [ofZ (epsD D), MCx.Phi (thetaCoeffQ D) (tcQ_bd hD0) (u + -R.lnat (pD D - 1))]
          (e1 := .mul (.mul (.var 0) (.const (ofInt 2))) (.var 1))
          (e2 := .mul (.const (ofInt 2)) (.mul (.var 0) (.var 1)))
          (fun w => by cering2) (fun w => by cering2)
    · exact CE.eqv [exp (ofR (R.ofQ (mq 2) * u)), ofZ (epsD D),
          MCx.Phi (thetaCoeffQ D) (tcQ_bd hD0) (u + -R.lnat (pD D - 1))]
        (e1 := .mul (.var 0) (.mul (.var 1) (.var 2))) (e2 := .mul (.var 1) (.mul (.var 0) (.var 2)))
        (fun w => by cering2) (fun w => by cering2)

/-! ## 6. The completed `L`-function -/

theorem epsD_sq {D : ℤ} (hD0 : D ≠ 0) (hfree : ∀ m : ℕ, 2 ≤ m → ¬ m ^ 4 ∣ D.natAbs) :
    epsD D * epsD D = 1 := by
  rcases epsD_pm hD0 hfree with h | h <;> rw [h] <;> rfl

/-- **`Λ_D(w) = (√N_D/2π)^w Γ(w) L(y² = x³ − Dx, w)`**, continued. -/
def LamDE (D : ℤ) (hD0 : D ≠ 0) (w : Cx) : Cx :=
  LamPE (scD D) (epsD D) (thetaCoeffQ D) (tcQ_bd hD0) w

/-- **The functional equation of the quartic twists**: for every `D ≠ 0` fourth-power-free,
`Λ_D` is entire, `Λ_D(2 − w) = ε_D Λ_D(w)`, and on `Re w ≥ 3 + 1/(j+1)`,
`Λ_D(w) = e^{−w(lB − ℓ)} Γ(w) Σ aₙ n^{−w}` with `e^{ℓ − lB} = √N_D/2π` (`scD_ND`). -/
theorem LamD_feq {D : ℤ} (hD0 : D ≠ 0) (hfree : ∀ m : ℕ, 2 ≤ m → ¬ m ^ 4 ∣ D.natAbs) :
    (∀ S : Nat, HoloOn (Ball S) (fun w _ => LamDE D hD0 w)) ∧
    (∀ w : Cx, Eqv (LamDE D hD0 (MCx.two + -w)) (ofZ (epsD D) * LamDE D hD0 w)) ∧
    ∀ {j S : Nat} {w : Cx} (hσ : SigB j w) (hS : R.Le (norm w) (R.ofQ (mq S))),
      Eqv (LamDE D hD0 w)
        ((exp (-(w * ofR (lB + -(scD D).ℓ))) * Gam 1 S w (zstripB hσ) hS) * LB (thetaCoeffQ D) (tcQ_bd hD0) hσ) :=
  LamP_continuationE _ _ _ _ (epsD_sq hD0 hfree) (thetaFE_self_D hD0 hfree)

/-! ## 7. The scale is the conductor -/

theorem ND_pD {D : ℤ} (hD0 : D ≠ 0) (hfree : ∀ m : ℕ, 2 ≤ m → ¬ m ^ 4 ∣ D.natAbs) :
    ND D = (if K2 D then 32 else 64) * (pD D * pD D) := by
  unfold ND a2D pD
  rw [M0D_eq hD0 hfree]
  unfold M0e
  cases hK : K2 D
  · rw [if_neg Bool.false_ne_true, if_neg Bool.false_ne_true]
    by_cases he : eD D % 2 = 1
    · rw [if_pos he, if_neg (show ¬ (eD D % 2 = 0) by omega), show (8 : ℕ) / 4 = 2 from rfl,
        show (2 : ℕ) ^ 8 = 256 from rfl]
      ring
    · rw [if_neg he, if_pos (show eD D % 2 = 0 by omega), show (4 : ℕ) / 4 = 1 from rfl,
        show (2 : ℕ) ^ 6 = 64 from rfl]
      ring
  · have he : eD D % 2 = 0 := by
      unfold K2 at hK
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hK
      rcases hK with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1]
    rw [if_pos rfl, if_pos rfl, if_neg (show ¬ (eD D % 2 = 1) by omega), show (4 : ℕ) / 4 = 1 from rfl,
      show (2 : ℕ) ^ 5 = 32 from rfl]
    ring

/-- **`32 e^{2ℓ} = N_D`**: the scale of `Λ_D` is `e^{ℓ − lB} = √N_D / 2π`. -/
theorem scD_ND {D : ℤ} (hD0 : D ≠ 0) (hfree : ∀ m : ℕ, 2 ≤ m → ¬ m ^ 4 ∣ D.natAbs) :
    R.Eqv (R.ofQ (mq 32) * R.exp ((scD D).ℓ + (scD D).ℓ)) (R.ofQ (mq (ND D))) := by
  obtain ⟨_, hp⟩ := pD_spec hD0 hfree
  have hE := R.exp_lnat (pD D - 1)
  rw [show pD D - 1 + 1 = pD D by omega] at hE
  have hQ : ∀ a : ℕ, R.Eqv (R.ofQ (mq a) * (R.ofQ (mq (pD D)) * R.ofQ (mq (pD D))))
      (R.ofQ (mq (a * (pD D * pD D)))) := fun a =>
    RE.eqv [] (e1 := .mul (.const (mq a)) (.mul (.const (mq (pD D))) (.const (mq (pD D)))))
      (e2 := .const (mq (a * (pD D * pD D)))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt]; push_cast; ring
  have hN := ND_pD hD0 hfree
  unfold scD
  cases hK : K2 D
  · rw [hK, if_neg Bool.false_ne_true] at hN
    rw [hN]
    show R.Eqv (R.ofQ (mq 32) * R.exp ((R.lnat (max 1 (pD D) - 1) + R.ofQ (invSucc 1) * R.lnat 1) +
      (R.lnat (max 1 (pD D) - 1) + R.ofQ (invSucc 1) * R.lnat 1))) (R.ofQ (mq (64 * (pD D * pD D))))
    rw [show max 1 (pD D) = pD D by omega]
    have e1 : R.Eqv ((R.lnat (pD D - 1) + R.ofQ (invSucc 1) * R.lnat 1) + (R.lnat (pD D - 1) + R.ofQ (invSucc 1) * R.lnat 1))
        ((R.lnat (pD D - 1) + R.lnat (pD D - 1)) + R.lnat 1) :=
      RE.eqv [R.lnat (pD D - 1), R.lnat 1]
        (e1 := .add (.add (.var 0) (.mul (.const (invSucc 1)) (.var 1))) (.add (.var 0) (.mul (.const (invSucc 1)) (.var 1))))
        (e2 := .add (.add (.var 0) (.var 0)) (.var 1)) fun v => by
          simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, invSucc]; push_cast; ring
    refine R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.eqv_trans (R.exp_respects e1) (R.eqv_trans (R.exp_add _ _)
      (R.mul_respects (R.eqv_trans (R.exp_add _ _) (R.mul_respects hE hE)) (R.exp_lnat 1))))) ?_
    refine R.eqv_trans ?_ (hQ 64)
    exact RE.eqv [] (e1 := .mul (.const (mq 32)) (.mul (.mul (.const (mq (pD D))) (.const (mq (pD D)))) (.const (mq (1 + 1)))))
      (e2 := .mul (.const (mq 64)) (.mul (.const (mq (pD D))) (.const (mq (pD D))))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt]; push_cast; ring
  · rw [hK, if_pos rfl] at hN
    rw [hN]
    show R.Eqv (R.ofQ (mq 32) * R.exp (R.lnat (pD D - 1) + R.lnat (pD D - 1))) (R.ofQ (mq (32 * (pD D * pD D))))
    exact R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.eqv_trans (R.exp_add _ _) (R.mul_respects hE hE))) (hQ 32)

end TDLean.Millennium.BSD.QG

/-- info: 'TDLean.Millennium.BSD.QG.PhiK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.QG.PhiK

/-- info: 'TDLean.Millennium.BSD.QG.Phi_sparse2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.QG.Phi_sparse2

/-- info: 'TDLean.Millennium.BSD.QG.thetaFE_self_D' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.QG.thetaFE_self_D

/-- info: 'TDLean.Millennium.BSD.QG.LamD_feq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.QG.LamD_feq

/-- info: 'TDLean.Millennium.BSD.QG.scD_ND' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.QG.scD_ND
