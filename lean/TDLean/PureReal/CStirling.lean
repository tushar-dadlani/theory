/-
  TDLean.PureReal.CStirling -- **H85: Stirling's formula, `Γ(w) = c · exp(φ(w) + ρ(w))`, with no axioms at all** (the parts
  of `TDLean.Constructive.CxStirling` the RH chain uses that remained after H53 and H82).

  * `n1 (Γ(w)e^{−S} − G_n(w)e^{−S}) ≤ 4 n1 Γ(σ+2) n1 e^{−S}/(n+1)` (`C.H_close`, from Gauss's formula with a rate,
    `C.gauss_rate`);
  * the estimate for one `k` (`C.stir_k`, from `C.stir_est`, `C.stir_dd`, `C.dd_final`), and with the `φ`-expansions
    as hypotheses, **`Γ(w) e^{−φ(w)−ρ(w)} = Γ(w₀) e^{−φ(w₀)−ρ(w₀)}`** (`C.stirling_core`), so with the expansions of
    `C.phk_asym` in the regime of `C.regime_m`: **`C.stirling`** and **`C.stirling_exp`**.
  The index `N` mixes `R.bound` of a real and `dμ (rhoK j) …` (whose `rhoK` hides the closed real `rCst`), so its
  side conditions are proved by one lemma over five variables (`C.idx5`) instantiated syntactically — no step asks
  the kernel to rearrange, and so to evaluate, those numbers.

  Guards: `TDLean/Audit/PureRealWave125.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CStir2
import TDLean.PureReal.CGauss2

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

/-- **`n1 (Γ(w)e^{−S} − G_n(w)e^{−S}) ≤ 4 n1 Γ(σ+2) n1 e^{−S}/(n+1)`.** -/
theorem H_close {j S : Nat} {w : C} (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re)
    (hS : R.Le (n1 w) (R.ofQ (qn S))) (hZ : R.Le (R.ofQ (qn Z0)) (n1 w)) (n : Nat) :
    R.Le (n1 (Gam (2 * j + 1) S w hd hS * cexp (-Sx w hd hZ) + -(Gn w hd n * cexp (-Sx w hd hZ))))
      ((R.ofQ (qn 4) * n1 (Gam (2 * j + 1) (S + 2) (ofR (w.re + R.ofQ (qn 2))) (zs2 hd) (ns2 hS)) *
        R.ofQ (invSucc n)) * n1 (cexp (-Sx w hd hZ))) :=
  R.le_of_eqv_of_le (n1_respects (me_alg _ _ _)) (R.le_trans (n1_mul_le _ _)
    (R.mul_le_mul_right_r (gauss_rate hd hS n) (n1_nonneg _)))

/-- The side conditions of the index `N = k + M + B + d₁ + d₂`. -/
theorem idx5 (k M B d1 d2 : Nat) :
    d1 ≤ k + M + B + d1 + d2 + 1 ∧ d2 ≤ k + M + B + d1 + d2 + 1 ∧ M ≤ k + M + B + d1 + d2 ∧
      B ≤ k + M + B + d1 + d2 ∧ k ≤ k + M + B + d1 + d2 :=
  ⟨Nat.le_succ_of_le (Nat.le_trans (Nat.le_add_left d1 (k + M + B)) (Nat.le_add_right _ d2)),
   Nat.le_succ_of_le (Nat.le_add_left d2 (k + M + B + d1)),
   Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_add_left M k) (Nat.le_add_right _ B)) (Nat.le_add_right _ d1))
     (Nat.le_add_right _ d2),
   Nat.le_trans (Nat.le_trans (Nat.le_add_left B (k + M)) (Nat.le_add_right _ d1)) (Nat.le_add_right _ d2),
   Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_add_right k M) (Nat.le_add_right _ B)) (Nat.le_add_right _ d1))
     (Nat.le_add_right _ d2)⟩

/-- The estimate for one `k`. -/
theorem stir_k {j j0 S S0 : Nat} {w w0 : C} (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re)
    (hd0 : R.Le (R.ofQ (invSucc (2 * j0 + 1))) w0.re) (hS : R.Le (n1 w) (R.ofQ (qn S)))
    (hS0 : R.Le (n1 w0) (R.ofQ (qn S0))) (hZ : R.Le (R.ofQ (qn Z0)) (n1 w))
    (hZ0 : R.Le (R.ofQ (qn Z0)) (n1 w0)) {CB CB0 : R} (hCB : R.Le (R.ofQ 0) CB)
    (hCB0 : R.Le (R.ofQ 0) CB0) (M1 : Nat)
    (hB : ∀ n, M1 ≤ n → R.Le (n1 (phk w hd (n + 1 + 1) + -((wk w (n + 1 + 1) + -ofR (R.ofQ qhalf)) *
      ofR (R.lnat (n + 1)) + -ofR (R.ofQ (qn (n + 1 + 1)))))) (CB * R.ofQ (invSucc (n + 1))))
    (hB0 : ∀ n, M1 ≤ n → R.Le (n1 (phk w0 hd0 (n + 1 + 1) + -((wk w0 (n + 1 + 1) + -ofR (R.ofQ qhalf)) *
      ofR (R.lnat (n + 1)) + -ofR (R.ofQ (qn (n + 1 + 1)))))) (CB0 * R.ofQ (invSucc (n + 1))))
    (k N : Nat) (hN1 : dμ (rhoK j) 0 (k + 7) ≤ N + 1) (hN2 : dμ (rhoK j0) 0 (k + 7) ≤ N + 1)
    (hNM : M1 ≤ N) (hNB : 2 * R.bound ((R.ofQ (qn S) + R.ofQ (qn S0)) + CB + CB0) + 2 ≤ N) (hNk : k ≤ N) :
    R.Le (n1 (Gam (2 * j + 1) S w hd hS * cexp (-Sx w hd hZ) + -(Gam (2 * j0 + 1) S0 w0 hd0 hS0 * cexp (-Sx w0 hd0 hZ0))))
      (((R.ofQ (qn 4) * n1 (Gam (2 * j + 1) (S + 2) (ofR (w.re + R.ofQ (qn 2))) (zs2 hd) (ns2 hS)) *
      n1 (cexp (-Sx w hd hZ))) + (R.ofQ (qn 4) * n1 (Gam (2 * j0 + 1) (S0 + 2) (ofR (w0.re + R.ofQ (qn 2)))
      (zs2 hd0) (ns2 hS0)) * n1 (cexp (-Sx w0 hd0 hZ0))) + (n1 (Gam (2 * j0 + 1) S0 w0 hd0 hS0 *
      cexp (-Sx w0 hd0 hZ0)) + R.ofQ (qn 4) * n1 (Gam (2 * j0 + 1) (S0 + 2) (ofR (w0.re + R.ofQ (qn 2)))
      (zs2 hd0) (ns2 hS0)) * n1 (cexp (-Sx w0 hd0 hZ0))) * (R.ofQ (qn (1 + 1 * eB 1)) *
      (((R.ofQ (qn S) + R.ofQ (qn S0)) + CB + CB0) + R.ofQ (qn 4)))) * R.ofQ (invSucc k)) := by
  have hSS : R.Le (R.ofQ 0) (R.ofQ (qn S) + R.ofQ (qn S0)) := R.add_nn (R.ofQ_le (Q.ofNat_nonneg _)) (R.ofQ_le (Q.ofNat_nonneg _))
  have hDD : R.Le (R.ofQ 0) ((R.ofQ (qn S) + R.ofQ (qn S0)) + CB + CB0) := R.add_nn (R.add_nn hSS hCB) hCB0
  have hA1 : R.Le (R.ofQ 0) (R.ofQ (qn 4) * n1 (Gam (2 * j + 1) (S + 2) (ofR (w.re + R.ofQ (qn 2)))
      (zs2 hd) (ns2 hS)) * n1 (cexp (-Sx w hd hZ))) :=
    R.mul_nonneg (R.mul_nonneg (R.ofQ_le (Q.ofNat_nonneg _)) (n1_nonneg _)) (n1_nonneg _)
  have hA2 : R.Le (R.ofQ 0) (R.ofQ (qn 4) * n1 (Gam (2 * j0 + 1) (S0 + 2) (ofR (w0.re + R.ofQ (qn 2)))
      (zs2 hd0) (ns2 hS0)) * n1 (cexp (-Sx w0 hd0 hZ0))) :=
    R.mul_nonneg (R.mul_nonneg (R.ofQ_le (Q.ofNat_nonneg _)) (n1_nonneg _)) (n1_nonneg _)
  have hi0 : R.Le (R.ofQ 0) (R.ofQ (invSucc N)) := R.ofQ_le (Q.invSucc_nonneg N)
  have hik : R.Le (R.ofQ (invSucc N)) (R.ofQ (invSucc k)) := R.ofQ_le (Q.invSucc_anti hNk)
  have hi1 : R.Le (R.ofQ (invSucc N)) (R.ofQ 1) := R.ofQ_le (Q.invSucc_le_one N)
  have reas : ∀ a b c : R, R.Eqv ((a * b * c) * R.ofQ (invSucc N)) ((a * b * R.ofQ (invSucc N)) * c) :=
    fun a b c => RE.eqv [a, b, c, R.ofQ (invSucc N)] (e1 := .mul (.mul (.mul (.var 0) (.var 1)) (.var 2)) (.var 3))
      (e2 := .mul (.mul (.mul (.var 0) (.var 1)) (.var 3)) (.var 2)) fun v => by
        show Q.Eqv (v 0 * v 1 * v 2 * v 3) (v 0 * v 1 * v 3 * v 2)
        generalize v 0 = x0; generalize v 1 = x1; generalize v 2 = x2; generalize v 3 = x3; pring
  have h1 := R.le_of_le_of_eqv (H_close hd hS hZ N) (R.eqv_symm (reas _ _ _))
  have h2 := R.le_of_le_of_eqv (H_close hd0 hS0 hZ0 N) (R.eqv_symm (reas _ _ _))
  have hG := eqv_trans (Hn_exp hd hZ N) (cexp_respects (st_bd_alg (lFn N) (An w hd N) (An w0 hd0 N)
    (tau w hd hZ N) (tau w0 hd0 hZ0 N)))
  have hG0 := Hn_exp hd0 hZ0 N
  have hdd := dd_final hDD hNB hNk (stir_dd hd hd0 hS hS0 hZ hZ0 hCB hCB0 M1 hB hB0 k N hN1 hN2 hNM hNB hNk)
  exact stir_est hA1 hA2 hDD hi0 hik hi1 h1 h2 hG hG0 hdd.1 hdd.2

/-- **Stirling's formula, the core**: with the `φ`-expansions as hypotheses,
`Γ(w) e^{−φ(w)−ρ(w)} = Γ(w₀) e^{−φ(w₀)−ρ(w₀)}`. -/
theorem stirling_core {j j0 S S0 : Nat} {w w0 : C} (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re)
    (hd0 : R.Le (R.ofQ (invSucc (2 * j0 + 1))) w0.re) (hS : R.Le (n1 w) (R.ofQ (qn S)))
    (hS0 : R.Le (n1 w0) (R.ofQ (qn S0))) (hZ : R.Le (R.ofQ (qn Z0)) (n1 w))
    (hZ0 : R.Le (R.ofQ (qn Z0)) (n1 w0)) {CB CB0 : R} (hCB : R.Le (R.ofQ 0) CB)
    (hCB0 : R.Le (R.ofQ 0) CB0) (M1 : Nat)
    (hB : ∀ n, M1 ≤ n → R.Le (n1 (phk w hd (n + 1 + 1) + -((wk w (n + 1 + 1) + -ofR (R.ofQ qhalf)) *
      ofR (R.lnat (n + 1)) + -ofR (R.ofQ (qn (n + 1 + 1)))))) (CB * R.ofQ (invSucc (n + 1))))
    (hB0 : ∀ n, M1 ≤ n → R.Le (n1 (phk w0 hd0 (n + 1 + 1) + -((wk w0 (n + 1 + 1) + -ofR (R.ofQ qhalf)) *
      ofR (R.lnat (n + 1)) + -ofR (R.ofQ (qn (n + 1 + 1)))))) (CB0 * R.ofQ (invSucc (n + 1)))) :
    Eqv (Gam (2 * j + 1) S w hd hS * cexp (-Sx w hd hZ)) (Gam (2 * j0 + 1) S0 w0 hd0 hS0 * cexp (-Sx w0 hd0 hZ0)) := by
  refine conv_eqv ((R.ofQ (qn 4) * n1 (Gam (2 * j + 1) (S + 2) (ofR (w.re + R.ofQ (qn 2))) (zs2 hd) (ns2 hS)) *
      n1 (cexp (-Sx w hd hZ))) + (R.ofQ (qn 4) * n1 (Gam (2 * j0 + 1) (S0 + 2) (ofR (w0.re + R.ofQ (qn 2)))
      (zs2 hd0) (ns2 hS0)) * n1 (cexp (-Sx w0 hd0 hZ0))) + (n1 (Gam (2 * j0 + 1) S0 w0 hd0 hS0 *
      cexp (-Sx w0 hd0 hZ0)) + R.ofQ (qn 4) * n1 (Gam (2 * j0 + 1) (S0 + 2) (ofR (w0.re + R.ofQ (qn 2)))
      (zs2 hd0) (ns2 hS0)) * n1 (cexp (-Sx w0 hd0 hZ0))) * (R.ofQ (qn (1 + 1 * eB 1)) *
      (((R.ofQ (qn S) + R.ofQ (qn S0)) + CB + CB0) + R.ofQ (qn 4)))) fun k => ?_
  have hI := idx5 k M1 (2 * R.bound ((R.ofQ (qn S) + R.ofQ (qn S0)) + CB + CB0) + 2) (dμ (rhoK j) 0 (k + 7))
    (dμ (rhoK j0) 0 (k + 7))
  exact stir_k hd hd0 hS hS0 hZ hZ0 hCB hCB0 M1 hB hB0 k _ hI.1 hI.2.1 hI.2.2.1 hI.2.2.2.1 hI.2.2.2.2

/-- **Stirling's formula**: `Γ(w) e^{−φ(w)−ρ(w)}` is the same for all `w` with `Re w ≥ 1/(2j+2)` and `n1 w ≥ Z₀`. -/
theorem stirling {j j0 S S0 : Nat} {w w0 : C} (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re)
    (hd0 : R.Le (R.ofQ (invSucc (2 * j0 + 1))) w0.re) (hS : R.Le (n1 w) (R.ofQ (qn S)))
    (hS0 : R.Le (n1 w0) (R.ofQ (qn S0))) (hZ : R.Le (R.ofQ (qn Z0)) (n1 w))
    (hZ0 : R.Le (R.ofQ (qn Z0)) (n1 w0)) :
    Eqv (Gam (2 * j + 1) S w hd hS * cexp (-Sx w hd hZ)) (Gam (2 * j0 + 1) S0 w0 hd0 hS0 * cexp (-Sx w0 hd0 hZ0)) :=
  stirling_core hd hd0 hS hS0 hZ hZ0 (cb_nonneg S) (cb_nonneg S0)
    (2 * ((lgK 1 2 + 1) * (S + 1)) + 2 * ((lgK 1 2 + 1) * (S0 + 1)))
    (fun n hn => phk_asym hd hS (n + 1)
      (regime_m S (n + 1) (Nat.le_succ_of_le (Nat.le_trans (Nat.le_add_right _ _) hn))).1
      (regime_m S (n + 1) (Nat.le_succ_of_le (Nat.le_trans (Nat.le_add_right _ _) hn))).2)
    (fun n hn => phk_asym hd0 hS0 (n + 1)
      (regime_m S0 (n + 1) (Nat.le_succ_of_le (Nat.le_trans (Nat.le_add_left _ _) hn))).1
      (regime_m S0 (n + 1) (Nat.le_succ_of_le (Nat.le_trans (Nat.le_add_left _ _) hn))).2)

/-- **`Γ(w) = c · exp(φ(w) + ρ(w))`** with `c = Γ(w₀) e^{−φ(w₀)−ρ(w₀)}`. -/
theorem stirling_exp {j j0 S S0 : Nat} {w w0 : C} (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re)
    (hd0 : R.Le (R.ofQ (invSucc (2 * j0 + 1))) w0.re) (hS : R.Le (n1 w) (R.ofQ (qn S)))
    (hS0 : R.Le (n1 w0) (R.ofQ (qn S0))) (hZ : R.Le (R.ofQ (qn Z0)) (n1 w))
    (hZ0 : R.Le (R.ofQ (qn Z0)) (n1 w0)) :
    Eqv (Gam (2 * j + 1) S w hd hS) ((Gam (2 * j0 + 1) S0 w0 hd0 hS0 * cexp (-Sx w0 hd0 hZ0)) * cexp (Sx w hd hZ)) := by
  refine eqv_trans ?_ (mul_respects (stirling hd hd0 hS hS0 hZ hZ0) (eqv_refl _))
  exact eqv_symm (eqv_trans (mul_assoc _ _ _) (eqv_trans (mul_respects (eqv_refl _) (eqv_trans (mul_comm' _ _)
    (exp_mul_exp_neg' _))) (mul_one_eqv _)))

end C

end TDLean.PureReal
