/-
  TDLean.Constructive.CxLMellin1 -- **W1344: the Mellin transform of a twisted theta series** (Dirichlet
  L-function layer, rung L2i).

  UNCONDITIONAL, generic in a table `c : ℕ → ℤ` bounded by 1:
  * `Cx.thTw c w m u = c(m+1) e^{wu − π(m+1)²e^u}` and its product bound (`Cx.thTw_tpb`);
  * **`Cx.mellin_psiw`**: for `Re w ≥ 1/2 + 1/(j+1)`,
    `∫_ℝ Σ_{m≥1} c(m) e^{wu − πm²e^u} du = π^{−w} Γ(w) L_c(2w)` with `L_c(s) = Σ_{m≥1} c(m) m^{−s}` (`Cx.Lw`);
  * `Cx.decay_shiftC`: two-sided decay survives translations by `|c| ≤ C`;
  * `Cx.LInt_shiftNeg`: `∫_ℝ G(u − ℓ) du = ∫_ℝ G` for `0 ≤ ℓ ≤ 2^J`;
  * **`Cx.mellin_psiw_N`**: with `ℓ = log N` (`N = P + 1`),
    `∫_ℝ e^{wℓ} G_w(u − ℓ) du = N^w π^{−w} Γ(w) L_c(2w)`, where `e^{wℓ}G_w(u − ℓ) = e^{wu} Σ c(m) e^{−πm²e^u/N}`
    is the Mellin integrand in the variable that the theta transformation reflects about `0`.
  Nothing about zeros.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxThChi4
import TDLean.Constructive.CxFE4
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## The twisted terms -/

/-- `c(m+1) e^{wu − π(m+1)²e^u}`. -/
abbrev thTw (c : Nat → Int) (w : Cx) (m : Nat) (u : R) : Cx := ofZ (c (m + 1)) * thT w m u

theorem thTw_tpb {c : Nat → Int} (hc : ∀ i, -1 ≤ c i ∧ c i ≤ 1) {j S : Nat} {w : Cx}
    (hσ : R.Le (R.ofQ (sigP j + invSucc (2 * j + 1))) w.re) (hS : R.Le (norm w) (R.ofQ (mq S))) :
    TPB (thTw c w) (thK j S) j := fun m n u hu =>
  R.le_trans (norm_mul_le_of (ofZ_le1 (hc (m + 1)).1 (hc (m + 1)).2)) (R.le_trans
    (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (thT_tpb hσ hS m n u hu)) (R.le_of_eqv
      (RE.eqv [R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j)) m, r2 n]
        (e1 := .mul (.const (mq 1)) (.mul (.mul (.const (mq (thK j S))) (.var 0)) (.var 1)))
        (e2 := .mul (.mul (.const (mq (thK j S))) (.var 0)) (.var 1)) fun v => by qringc)))

/-- The modulus of continuity of `thT`. -/
abbrev thTω (w : Cx) (m : Nat) : Nat → Nat → Nat := fun A k =>
  Lg (cxM w) (A + LmB m) * (cxM (exp (-(w * ofR (R.Lm m)))) * (k + 1) + 1)

theorem thTw_locuc (c : Nat → Int) (w : Cx) (m : Nat) :
    LocUC (thTw c w m) (fun A k => thTω w m A (cxM (ofZ (c (m + 1))) * (k + 1))) :=
  locuc_cmul (g := thT w m) (ω := thTω w m) (ofZ (c (m + 1))) (thT_locuc w m)

/-- **`L_c(s) = Σ_{m≥1} c(m) m^{−s}`** on `Re s ≥ 1 + 1/(j+1)`. -/
def Lw (c : Nat → Int) (hc : ∀ i, -1 ≤ c i ∧ c i ≤ 1) {j : Nat} {s : Cx} (hs : ZHalf j s) : Cx :=
  dLim (fun m => ofZ (c (m + 1)) * npow s m) (dbound_ofZ_mul (z := fun i => c (i + 1))
    (fun i => hc (i + 1)) (npow_dbound hs))

theorem lmc_alg (a X n : Cx) : Eqv (a * (X * n)) (X * (a * n)) :=
  eqv_trans (eqv_symm (mul_assoc _ _ _)) (eqv_trans (mul_respects (mul_comm _ _) (eqv_refl _))
    (mul_assoc _ _ _))

/-- **The Mellin transform of the twisted `ψ`**: for `Re w ≥ 1/2 + 1/(j+1)`,
  `∫_ℝ Σ_{m ≥ 1} c(m) e^{wu − πm² e^u} du = π^{−w} Γ(w) L_c(2w)`. -/
theorem mellin_psiw {c : Nat → Int} (hc : ∀ i, -1 ≤ c i ∧ c i ≤ 1) {j S : Nat} {w : Cx}
    (hσ : R.Le (R.ofQ (sigP j + invSucc (2 * j + 1))) w.re) (hS : R.Le (norm w) (R.ofQ (mq S))) :
    Eqv (LInt (tsumF (thTw c w) (thTw_tpb hc hσ hS))
        (locuc_tsum (fun m => thTw_locuc c w m) (thTw_tpb hc hσ hS)) (tdecay_tsum (thTw_tpb hc hσ hS)))
      ((exp (-(w * ofR R.lpi)) * Gam 1 S w (zstrip_of hσ) hS) * Lw c hc (zhalf_of hσ)) := by
  have hP := thTw_tpb hc hσ hS
  have hP0 := thT_tpb hσ hS
  have eT := LInt_tsum (fun m => thTw_locuc c w m) hP
  have hN := dbound_ofZ_mul (z := fun i => c (i + 1)) (fun i => hc (i + 1)) (npow_dbound (zhalf_of hσ))
  have term : ∀ m, Eqv (LInt (thTw c w m) (thTw_locuc c w m) (tdecay_m hP m))
      ((exp (-(w * ofR R.lpi)) * Gam 1 S w (zstrip_of hσ) hS) * (ofZ (c (m + 1)) * npow (w + w) m)) :=
    fun m => eqv_trans (LInt_cmul (ofZ (c (m + 1))) (thT_locuc w m) (tdecay_m hP0 m)
      (thTw_locuc c w m) (tdecay_m hP m)) (eqv_trans (mul_respects (eqv_refl _)
        (thT_LInt (zstrip_of hσ) hS m _ _)) (lmc_alg _ _ _))
  have hC := dLim_congr (lint_dbound (fun m => thTw_locuc c w m) hP)
    (DBound_cmul (exp (-(w * ofR R.lpi)) * Gam 1 S w (zstrip_of hσ) hS) hN) term
  have hM := dLim_cmul (exp (-(w * ofR R.lpi)) * Gam 1 S w (zstrip_of hσ) hS) hN
    (DBound_cmul (exp (-(w * ofR R.lpi)) * Gam 1 S w (zstrip_of hσ) hS) hN)
  exact eqv_trans eT (eqv_trans hC hM)

/-! ## Translations by a bounded amount -/

theorem sq_le_shift (n C : Nat) :
    Q.Le (invSucc (n - C) * invSucc (n - C)) (mq ((C + 1) * (C + 1)) * (invSucc n * invSucc n)) := by
  have h1 : n + 1 ≤ (C + 1) * (n - C + 1) := by
    rcases Nat.le_total n C with h | h
    · have : n - C = 0 := Nat.sub_eq_zero_of_le h
      rw [this]; omega
    · obtain ⟨d, rfl⟩ : ∃ d, n = C + d := ⟨n - C, by omega⟩
      rw [show C + d - C = d by omega]
      have : C + d + 1 ≤ (C + 1) * (d + 1) := by
        have e : (C + 1) * (d + 1) = C * d + C + d + 1 := by iring
        omega
      exact this
  have h2 : (n + 1) * (n + 1) ≤ (C + 1) * (C + 1) * ((n - C + 1) * (n - C + 1)) := by
    have := Nat.mul_le_mul h1 h1
    calc (n + 1) * (n + 1) ≤ (C + 1) * (n - C + 1) * ((C + 1) * (n - C + 1)) := this
      _ = (C + 1) * (C + 1) * ((n - C + 1) * (n - C + 1)) := by iring
  generalize n - C = m at h2
  unfold Q.Le mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast
  have h3 := Int.ofNat_le.2 h2
  push_cast at h3
  exact le_of_le_of_eq (le_of_eq_of_le (by iring) h3) (by iring)

/-- **Two-sided decay survives translations by `|c| ≤ C`.** -/
theorem decay_shiftC {f : R → Cx} {K : Nat} (hD : TDecay f K) {c : R} {C : Nat}
    (hc : R.Le (R.abs c) (R.ofQ (mq C))) : TDecay (fun u => f (u + c)) (K * ((C + 1) * (C + 1))) := by
  intro n u hn
  have hm : R.Le (R.ofQ (mq (n - C))) (R.abs (u + c)) := by
    rcases Nat.le_total n C with h | h
    · rw [Nat.sub_eq_zero_of_le h]; exact R.le_trans (R.ofQ_le (ofInt_nonneg 0)) (R.abs_nonneg _)
    · obtain ⟨d, rfl⟩ : ∃ d, n = C + d := ⟨n - C, by omega⟩
      rw [show C + d - C = d by omega]
      have h1 : R.Le (R.abs u) (R.abs (u + c) + R.ofQ (mq C)) :=
        R.le_trans (R.le_of_eqv (R.abs_respects (RE.eqv [u, c] (e1 := .var 0)
          (e2 := .add (.add (.var 0) (.var 1)) (.neg (.var 1))) fun v => by qring)))
          (R.le_trans (R.abs_add_le _ _) (R.add_le_add (R.le_refl _)
            (R.le_of_eqv_of_le (R.abs_neg_eqv c) hc)))
      have h3 : R.Le (R.ofQ (mq C) + R.ofQ (mq d)) (R.abs (u + c) + R.ofQ (mq C)) :=
        R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (mq C)) (.const (mq d)))
          (e2 := .const (mq (C + d))) fun v => by
            simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [add_num, add_den]; push_cast; iring))
          (R.le_trans hn h1)
      exact R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (mq d))
        (e2 := .add (.add (.const (mq C)) (.const (mq d))) (.neg (.const (mq C)))) fun v => by qrh))
        (R.le_trans (R.add_le_add h3 (R.le_refl _)) (R.le_of_eqv (RE.eqv [R.abs (u + c)]
          (e1 := .add (.add (.var 0) (.const (mq C))) (.neg (.const (mq C)))) (e2 := .var 0)
          fun v => by qring)))
  refine R.le_trans (hD _ _ hm) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
    (R.le_trans (R.le_of_eqv (R.eqv_symm (inv_sq_rpow _))) (R.le_trans (R.ofQ_le (sq_le_shift n C))
      (R.le_of_eqv (R.eqv_trans (RE.eqv []
        (e1 := .const (mq ((C + 1) * (C + 1)) * (invSucc n * invSucc n)))
        (e2 := .mul (.const (mq ((C + 1) * (C + 1)))) (.const (invSucc n * invSucc n)))
        fun _ => Q.eqv_refl _) (R.mul_respects (R.eqv_refl _) (inv_sq_rpow n))))))) (R.le_of_eqv ?_))
  exact RE.eqv [R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n]
    (e1 := .mul (.const (mq K)) (.mul (.const (mq ((C + 1) * (C + 1)))) (.var 0)))
    (e2 := .mul (.const (mq (K * ((C + 1) * (C + 1))))) (.var 0)) fun v => by
      simp only [RE.ev]; generalize v 0 = x; generalize (C + 1) * (C + 1) = D
      unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, Int.natCast_mul]; push_cast; iring

theorem tdecay_cmul (c : Cx) {f : R → Cx} {K : Nat} (hD : TDecay f K) :
    TDecay (fun u => c * f u) (cxM c * K) := fun n u hu =>
  R.le_trans (norm_mul_le_of (norm_le_cxM c)) (R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _)
    (hD n u hu)) (R.le_of_eqv (RE.eqv [R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n]
      (e1 := .mul (.const (mq (cxM c))) (.mul (.const (mq K)) (.var 0)))
      (e2 := .mul (.const (mq (cxM c * K))) (.var 0)) fun v => by
        simp only [RE.ev]; generalize v 0 = z; generalize cxM c = C
        unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, Int.natCast_mul]; push_cast; iring)))

/-- **`∫_ℝ G(u − ℓ) du = ∫_ℝ G`** for `0 ≤ ℓ ≤ 2^J`. -/
theorem LInt_shiftNeg {G : R → Cx} {ω : Nat → Nat → Nat} {K : Nat} (hU : LocUC G ω) (hD : TDecay G K)
    {J : Nat} {ℓ : R} (hL0 : R.Le (R.ofQ 0) ℓ) (hL1 : R.Le ℓ (R.ofQ (mq (2 ^ J))))
    {ω' : Nat → Nat → Nat} {K' : Nat} (hU' : LocUC (fun u => G (u + -ℓ)) ω')
    (hD' : TDecay (fun u => G (u + -ℓ)) K') :
    Eqv (LInt (fun u => G (u + -ℓ)) hU' hD') (LInt G hU hD) := by
  have hB : R.Eqv (R.ofQ (mq (2 ^ J)) + -R.ofQ 0) (R.ofQ (mq (2 ^ J))) :=
    RE.eqv [R.ofQ (mq (2 ^ J))] (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0)
      fun v => by qringc
  have hab : ∀ c, R.Le (R.ofQ 0) c → R.Le c (R.ofQ (mq (2 ^ J))) →
      R.Le (R.abs (c + -ℓ)) (R.ofQ (mq (2 ^ J))) := fun c h0' h1' =>
    R.abs_le_of_both (R.le_trans (R.add_le_add h1' (R.neg_le_neg hL0)) (R.le_of_eqv hB))
      (R.le_trans (R.le_of_eqv (RE.eqv [c, ℓ] (e1 := .neg (.add (.var 0) (.neg (.var 1))))
        (e2 := .add (.var 1) (.neg (.var 0))) fun v => by qring))
        (R.le_trans (R.add_le_add hL1 (R.neg_le_neg h0')) (R.le_of_eqv hB)))
  have hDall : ∀ c, R.Le (R.ofQ 0) c → R.Le c (R.ofQ (mq (2 ^ J))) →
      TDecay (fun u => G (u + c + -ℓ)) (K * ((2 ^ J + 1) * (2 ^ J + 1))) := by
    intro c h0' h1'
    have d := decay_shiftC hD (hab c h0' h1')
    refine decay_congr (F := fun u => G (u + (c + -ℓ))) (fun u => ?_) d
    exact locuc_respects hU (RE.eqv [u, c, ℓ]
      (e1 := .add (.var 0) (.add (.var 1) (.neg (.var 2))))
      (e2 := .add (.add (.var 0) (.var 1)) (.neg (.var 2))) fun v => by qring)
  have hLa : R.Le (R.abs ℓ) (R.ofQ (mq (2 ^ J))) := R.le_of_eqv_of_le (R.abs_of_nonneg hL0) hL1
  have hU'' := locuc_shift hU' hLa
  have hD'' := hDall ℓ hL0 hL1
  have s := LInt_shift_pow (f := fun t => G (t + -ℓ)) J hU' hD' hDall hL0 hL1 hU'' hD''
  have e := LInt_congr hU'' hD'' hU hD fun u => locuc_respects hU (RE.eqv [u, ℓ]
    (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 1))) (e2 := .var 0) fun v => by qring)
  exact eqv_trans (eqv_symm s) e

/-! ## The Mellin transform in the reflection variable -/

theorem lnat_abs_neg (P : Nat) : R.Le (R.abs (-R.lnat P)) (R.ofQ (mq (2 ^ P))) :=
  R.le_of_eqv_of_le (R.abs_neg_eqv _) (R.le_of_eqv_of_le (R.abs_of_nonneg (R.lnat_nonneg P))
    (lnat_le_pow P))

/-- **`Λ_c(w) = N^w π^{−w} Γ(w) L_c(2w)` as a Mellin integral**: with `ℓ = log N`, `N = P + 1`,
  `∫_ℝ e^{wℓ} G_w(u − ℓ) du = e^{wℓ} π^{−w} Γ(w) L_c(2w)`, where `G_w(t) = Σ c(m) e^{wt − πm²e^t}`, so the
  integrand is `e^{wu} Σ c(m) e^{−πm²e^u/N}`. -/
theorem mellin_psiw_N {c : Nat → Int} (hc : ∀ i, -1 ≤ c i ∧ c i ≤ 1) {j S : Nat} {w : Cx}
    (hσ : R.Le (R.ofQ (sigP j + invSucc (2 * j + 1))) w.re) (hS : R.Le (norm w) (R.ofQ (mq S))) (P : Nat) :
    Eqv (LInt (fun u => exp (w * ofR (R.lnat P)) * tsumF (thTw c w) (thTw_tpb hc hσ hS) (u + -R.lnat P))
        (locuc_cmul _ (locuc_shift (locuc_tsum (fun m => thTw_locuc c w m) (thTw_tpb hc hσ hS))
          (lnat_abs_neg P)))
        (tdecay_cmul _ (decay_shiftC (tdecay_tsum (thTw_tpb hc hσ hS)) (lnat_abs_neg P))))
      (exp (w * ofR (R.lnat P)) *
        ((exp (-(w * ofR R.lpi)) * Gam 1 S w (zstrip_of hσ) hS) * Lw c hc (zhalf_of hσ))) := by
  have hP := thTw_tpb hc hσ hS
  have hU := locuc_tsum (fun m => thTw_locuc c w m) hP
  have hD := tdecay_tsum hP
  have hU1 := locuc_shift hU (lnat_abs_neg P)
  have hD1 := decay_shiftC hD (lnat_abs_neg P)
  exact eqv_trans (LInt_cmul _ hU1 hD1 _ _) (mul_respects (eqv_refl _) (eqv_trans
    (LInt_shiftNeg hU hD (R.lnat_nonneg P) (lnat_le_pow P) hU1 hD1) (mellin_psiw hc hσ hS)))

end Cx

end TDLean.Constructive
