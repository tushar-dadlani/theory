/-
  TDLean.Millennium.BSDnBirch1 -- **Birch's twist and Birch's formula for a general real character mod `n + 1`**,
  choice-free.

  The derivation of `BSDpBirch` (`twistP`, `birchQ`) uses the primality of the modulus only through the twist
  identity `Σ_a χ(a) e(ma/N) = χ(m) τ` (`gaussP`); the cusp limits (`cuspP`, `cusp_unifP`), the decay of `P`
  (`PZ_smallP`) and the Fricke constant `Φ̂` (`PhZ41_re`) are generic in the modulus `N = n + 1`. Here the derivation
  is redone for an arbitrary `χ : ℕ → ℤ` with values in `[−1, 1]` and `χ(0) = 0`, a constant `τ` with the twist
  identity, coefficients `c(m) = χ(m) aₘ(32a2)`, and the fold `P(−u) + P(u) = 2P(0)` as a hypothesis (it is the
  theta transformation of the twist):

  * **`twistG`**: `Σ_{a<N} χ(a) R(t − 4ai/N) = τ · e^{lB − log N} · P(u)`;
  * **`birchG`**: `τ · e^{lB − log N} · 2P(0) = S · Φ̂`, where `S ∈ ℤ[i]` is any Gaussian integer equal to
    `Σ_{a<N} χ(a) κ(4a/N)`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDnGauss1

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q

set_option linter.unusedSimpArgs false

/-- **One term of the twist** (general character). -/
theorem twist_termG {n : Nat} (χ : Nat → Int) (τ : Cx) (hg : ∀ m, Eqv (gaussG n χ m) (ofZ (χ m) * τ))
    (c : Nat → Int) (hca : ∀ m, c (m + 1) = χ (m + 1) * CF.aN CF.W32 (m + 1)) (m : Nat) (u : R) :
    Eqv (esum (fun a => ofZ (χ a) * rtZ41 (CF.aN CF.W32) m (waZp n u a)) (n + 1))
      (τ * (ofR (R.exp (lB + -R.lnat n)) * (wPZ41 (R.lnat n) m * qB c (u + -R.lnat n) m))) := by
  have e1 : Eqv (esum (fun a => ofZ (χ a) * rtZ41 (CF.aN CF.W32) m (waZp n u a)) (n + 1))
      (esum (fun a => (ofZ (CF.aN CF.W32 (m + 1)) * ofR (R.ofQ (invSucc m)) *
        exp (-ofR (R.exp (Lb m) * R.exp (u + -R.lnat n)))) * (ofZ (χ a) * eQ n ((m + 1) * a))) (n + 1)) :=
    esum_respects' fun a _ => eqv_trans (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (expw_Zp n m a u)))
      (term_algZ41d _ _ _ _ _)
  refine eqv_trans e1 (eqv_trans (eqv_symm (mul_esum' _ _ (n + 1))) ?_)
  refine eqv_trans (mul_respects (eqv_refl _) (hg (m + 1))) ?_
  have hc : Eqv (ofR (R.exp (lB + -R.lnat n)) * wPZ41 (R.lnat n) m) (ofR (R.ofQ (invSucc m))) :=
    eqv_trans (eqv_symm (ofR_mul' _ _)) (ofR_respects' (coefZp n m))
  refine eqv_trans (fin_algZ41d _ _ _ _ _ _ _ hc) (mul_respects (eqv_refl _) (mul_respects (eqv_refl _)
    (mul_respects (eqv_refl _) ?_)))
  show Eqv _ (ofZ (c (m + 1)) * _)
  rw [hca]
  exact mul_respects (eqv_symm (ofZ_mul _ _)) (eqv_refl _)

/-- **Birch's twist identity** (general character): for `t = 4eᵘ/√(32N²) ≥ 1/(k+1)`,
  `Σ_{a<N} χ(a) R(t − 4ai/N) = τ · e^{lB − log N} · P(u)`. -/
theorem twistG {n : Nat} (χ : Nat → Int) (hχ : ∀ a, -1 ≤ χ a ∧ χ a ≤ 1) (τ : Cx)
    (hg : ∀ m, Eqv (gaussG n χ m) (ofZ (χ m) * τ)) (c : Nat → Int) {B : Nat} (hcb : CBd c B)
    (hca : ∀ m, c (m + 1) = χ (m + 1) * CF.aN CF.W32 (m + 1)) (u : R) (k : Nat)
    (ht : R.Le (R.ofQ (invSucc k)) (tZp n u)) :
    Eqv (esum (fun a => ofZ (χ a) * RZ41 (CF.aN CF.W32) aN_W32_bd k (waZp n u a)) (n + 1))
      (τ * (ofR (R.exp (lB + -R.lnat n)) * PZ41 c hcb (R.lnat n) u)) := by
  have hf : ∀ a, DBound (fun m => ofZ (χ a) * rtZ41 (CF.aN CF.W32) m (clZ41 k (waZp n u a)))
      (KZ41 256 k) 0 := fun a =>
    dbound_ofZ_mul (z := fun _ => χ a) (fun _ => hχ a) (rtZ41_dbound aN_W32_bd k _)
  have e1 : Eqv (esum (fun a => ofZ (χ a) * RZ41 (CF.aN CF.W32) aN_W32_bd k (waZp n u a)) (n + 1))
      (esum (fun a => dLim _ (hf a)) (n + 1)) :=
    esum_respects' fun a _ => eqv_symm (dLim_cmul _ (rtZ41_dbound aN_W32_bd k _) (hf a))
  have hP := PZ41_dbound hcb (R.lnat n) u
  have hCP := DBound_cmul (ofR (R.exp (lB + -R.lnat n))) hP
  have hTCP := DBound_cmul τ hCP
  have e3 : Eqv (τ * (ofR (R.exp (lB + -R.lnat n)) * PZ41 c hcb (R.lnat n) u)) (dLim _ hTCP) :=
    eqv_symm (eqv_trans (dLim_cmul _ hCP hTCP) (mul_respects (eqv_refl _) (dLim_cmul _ hP hCP)))
  refine eqv_trans e1 (eqv_trans (esum_dLim hf (n + 1)) (eqv_trans (dLim_congr _ hTCP fun m => ?_) (eqv_symm e3)))
  have hw : ∀ a, Eqv (clZ41 k (waZp n u a)) (waZp n u a) := fun a => clZ41_fix ht
  exact eqv_trans (esum_respects' fun a _ => mul_respects (eqv_refl _) (rtZ41_respects _ m (hw a)))
    (twist_termG χ τ hg c hca m u)

/-- The twisted sum minus its cusp limit is small (general character). -/
theorem es_smallG {n : Nat} (χ : Nat → Int) (hχ : ∀ a, -1 ≤ χ a ∧ χ a ≤ 1) (hχ0 : χ 0 = 0) {e1 T : Nat}
    (hT : ∀ a0, 1 ≤ a0 → a0 < n + 1 → a0 ≤ n →
    ∀ (t : R) (k : Nat), R.Le (R.ofQ (invSucc k)) t → R.Le t (R.ofQ (invSucc T)) →
    R.Le (norm (RZ41 (CF.aN CF.W32) aN_W32_bd k ⟨t, R.ofQ (-(mq (4 * a0) * invSucc n))⟩ +
      -(gZ41 (K41.kappa a0 (n + 1)) * PhZ41))) (R.ofQ (invSucc e1)))
    {t : R} {k : Nat} (hk : R.Le (R.ofQ (invSucc k)) t) (ht : R.Le t (R.ofQ (invSucc T))) :
    R.Le (norm (esum (fun a => ofZ (χ a) * (RZ41 (CF.aN CF.W32) aN_W32_bd k ⟨t, R.ofQ (-(mq (4 * a) * invSucc n))⟩ +
      -(gZ41 (K41.kappa a (n + 1)) * PhZ41))) (n + 1))) (R.ofQ (mq (n + 1)) * R.ofQ (invSucc e1)) := by
  refine esum_normP _ _ (n + 1) (fun a ha => ?_) (n + 1) (Nat.le_refl _)
  by_cases ha0 : a = 0
  · subst ha0
    rw [hχ0]
    exact R.le_trans (R.le_of_eqv (norm_zero_eqv (ofZ_zero_mul _))) (R.ofQ_le (invSucc_nonneg _))
  · refine R.le_trans (norm_mul_le_of (ofZ_le1 (hχ a).1 (hχ a).2)) (R.le_trans (R.mul_le_mul_left'
      (R.ofQ_le (ofInt_nonneg _)) (hT a (by omega) ha (by omega) t k hk ht)) (R.le_of_eqv ?_))
    exact RE.eqv [] (e1 := .mul (.const (mq 1)) (.const (invSucc e1))) (e2 := .const (invSucc e1))
      fun v => by simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; ring

/-- **Birch's formula** (general character mod `N = n + 1`): given the fold `P(−u) + P(u) = 2P(0)`,
  `τ · e^{lB − log N} · 2P(0) = S Φ̂` for `S = Σ_{a<N} χ(a) κ(4a/N)`. -/
theorem birchG {n : Nat} (χ : Nat → Int) (hχ : ∀ a, -1 ≤ χ a ∧ χ a ≤ 1) (hχ0 : χ 0 = 0) (τ : Cx)
    (hg : ∀ m, Eqv (gaussG n χ m) (ofZ (χ m) * τ)) (c : Nat → Int) {B : Nat} (hcb : CBd c B)
    (hca : ∀ m, c (m + 1) = χ (m + 1) * CF.aN CF.W32 (m + 1)) (S : K41.GI)
    (hS : Eqv (gZ41 S) (esum (fun a => ofZ (χ a) * gZ41 (K41.kappa a (n + 1))) (n + 1)))
    (hfold : ∀ u, Eqv (PZ41 c hcb (R.lnat n) (-u) + PZ41 c hcb (R.lnat n) u)
      (PZ41 c hcb (R.lnat n) (R.ofQ 0) + PZ41 c hcb (R.lnat n) (R.ofQ 0))) :
    Eqv (τ * (ofR (R.exp (lB + -R.lnat n)) *
      (PZ41 c hcb (R.lnat n) (R.ofQ 0) + PZ41 c hcb (R.lnat n) (R.ofQ 0))))
      (gZ41 S * PhZ41) := by
  have hsmall := PZ_smallP (n + 1) c hcb
  rw [Nat.add_sub_cancel] at hsmall
  generalize hc : ofR (R.exp (lB + -R.lnat n)) = cc
  suffices h : Eqv (τ * (cc * (PZ41 c hcb (R.lnat n) (R.ofQ 0) + PZ41 c hcb (R.lnat n) (R.ofQ 0))) +
      -(gZ41 S * PhZ41)) (ofR (R.ofQ 0)) by
    generalize τ * (cc * (PZ41 c hcb (R.lnat n) (R.ofQ 0) + PZ41 c hcb (R.lnat n) (R.ofQ 0))) = X at h
    generalize gZ41 S * PhZ41 = Y at h
    refine eqv_trans (CE.eqv [X, Y] (e1 := .var 0) (e2 := .add (.add (.var 0) (.neg (.var 1))) (.var 1))
      (fun v => by cering) (fun v => by cering)) ?_
    exact eqv_trans (add_respects h (eqv_refl _)) (zero_add' _)
  refine eqv_zero_of_smallZ41 fun e => ?_
  obtain ⟨T, hT⟩ := cusp_unifP n ((n + 1) * (2 * e + 2)) (n + 1)
  obtain ⟨N, hN⟩ := hsmall (cxM (τ * cc) * (2 * e + 2))
  have hPu := hN (R.ofQ (mq (T + N))) (R.ofQ_le (ofInt_le (Int.ofNat_le.2 (Nat.le_add_left N T))))
  obtain ⟨hup, hlo⟩ := heightsP n T N
  have tw := twistG χ hχ τ hg c hcb hca (-R.ofQ (mq (T + N))) (eB (T + N + n + 2)) hlo
  rw [hc] at tw
  have hS' := es_smallG χ hχ hχ0 hT hlo hup
  have hsp := esum_splitZ41 (fun a => ofZ (χ a))
    (fun a => RZ41 (CF.aN CF.W32) aN_W32_bd (eB (T + N + n + 2))
      ⟨tZp n (-R.ofQ (mq (T + N))), R.ofQ (-(mq (4 * a) * invSucc n))⟩)
    (fun a => gZ41 (K41.kappa a (n + 1))) PhZ41 (n + 1)
  have hY : Eqv (gZ41 S * PhZ41) (esum (fun a => ofZ (χ a) * gZ41 (K41.kappa a (n + 1))) (n + 1) * PhZ41) :=
    mul_respects hS (eqv_refl _)
  have hal := lim_algP (hfold (R.ofQ (mq (T + N)))) tw hsp hY
  refine R.le_trans (R.le_of_eqv (norm_respects hal)) (R.le_trans (norm_add_le _ _) ?_)
  refine R.le_trans (R.add_le_add hS' (R.le_trans (norm_mul_le _ _) (rmul_le2 (norm_le_cxM _) hPu
    (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _)))) (R.le_trans (R.le_of_eqv ?_) (R.le_trans (R.add_le_add
      (R.ofQ_le (qfinP (n + 1) e)) (R.ofQ_le (qfinP (cxM (τ * cc)) e))) (R.le_of_eqv ?_)))
  · exact RE.eqv [] (e1 := .add (.mul (.const (mq (n + 1))) (.const (invSucc ((n + 1) * (2 * e + 2)))))
        (.mul (.const (mq (cxM (τ * cc)))) (.const (invSucc (cxM (τ * cc) * (2 * e + 2))))))
      (e2 := .add (.const (mq (n + 1) * invSucc ((n + 1) * (2 * e + 2))))
        (.const (mq (cxM (τ * cc)) * invSucc (cxM (τ * cc) * (2 * e + 2))))) fun _ => Q.eqv_refl _
  · exact RE.eqv [] (e1 := .add (.const (invSucc (2 * e + 1))) (.const (invSucc (2 * e + 1))))
      (e2 := .const (invSucc e)) fun v => by
        simp only [RE.ev]; unfold Q.Eqv invSucc; simp only [add_num, add_den]; push_cast; ring

end TDLean.Millennium.BSD.MCx
