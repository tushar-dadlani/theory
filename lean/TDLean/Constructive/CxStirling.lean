/-
  TDLean.Constructive.CxStirling -- **Stirling's formula**: `Γ(w) = c · exp(φ(w) + ρ(w))` on
  `Re w ≥ 1/(2j+2)`, `‖w‖ ≥ Z₀`, with `φ(w) = (w − ½) log w − w` and the bounded series
  `ρ(w) = Σ_k r(w + k)`.

  The Gauss term is `G_n(w) = exp(F_n + A_n(w) + φ(w) + Σ_{k ≤ n+1} r(w+k))` (`Cx.gauss_exp`,
  `Cx.tel_sum`), so `G_n(w) e^{−φ(w)−ρ(w)} = exp(F_n + A_n(w) + τ_n(w))` with a tail `τ_n → 0`
  (`Cx.Hn_exp`). Since `A_n(w) − A_n(w₀) = O(1/n)` (`Cx.A_diff`) and `G_n → Γ` (`Cx.gauss_rate`),
  `Γ(w) e^{−φ(w)−ρ(w)}` does not depend on `w` (`Cx.stirling`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxStirSer
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- `φ(w) + ρ(w)`. -/
abbrev Sx {j : Nat} (w : Cx) (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re)
    (hZ : R.Le (R.ofQ (mq Z0)) (norm w)) : Cx :=
  phk w hd 0 + rhoS w hd hZ

/-- The Gauss term `(n+1)^w (n+1)!/(w⋯(w+n+1))`. -/
abbrev Gn {j : Nat} (w : Cx) (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re) (n : Nat) : Cx :=
  exp (w * ofR (R.lnat n)) * Pc w hd (n + 1)

/-- `log (n+1)!`. -/
abbrev lFn (n : Nat) : Cx := dsum (fun m => ofR (R.lnat m)) n

/-- The tail `Σ_{k ≤ n+1} r(w+k) − ρ(w)`. -/
abbrev tau {j : Nat} (w : Cx) (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re)
    (hZ : R.Le (R.ofQ (mq Z0)) (norm w)) (n : Nat) : Cx :=
  dsum (rk w hd) (n + 1) + -rhoS w hd hZ

theorem exa_alg (wL F P2 P0 Rs rho : Cx) :
    Eqv ((wL + F + -(P2 + -P0 + -Rs)) + -(P0 + rho)) (F + (wL + -P2) + (Rs + -rho)) :=
  ⟨RE.eqv [wL.re, wL.im, F.re, F.im, P2.re, P2.im, P0.re, P0.im, Rs.re, Rs.im, rho.re, rho.im]
      (e1 := (.add (.add (.add (.var 0) (.var 2)) (.neg (.add (.add (.var 4) (.neg (.var 6))) (.neg (.var 8))))) (.neg (.add (.var 6) (.var 10)))))
      (e2 := (.add (.add (.var 2) (.add (.var 0) (.neg (.var 4)))) (.add (.var 8) (.neg (.var 10))))) fun v => by qringc,
    RE.eqv [wL.re, wL.im, F.re, F.im, P2.re, P2.im, P0.re, P0.im, Rs.re, Rs.im, rho.re, rho.im]
      (e1 := (.add (.add (.add (.var 1) (.var 3)) (.neg (.add (.add (.var 5) (.neg (.var 7))) (.neg (.var 9))))) (.neg (.add (.var 7) (.var 11)))))
      (e2 := (.add (.add (.var 3) (.add (.var 1) (.neg (.var 5)))) (.add (.var 9) (.neg (.var 11))))) fun v => by qringc⟩

theorem st_bd_alg (F A A0 t t0 : Cx) : Eqv (F + A + t) ((F + A0 + t0) + ((A + -A0) + (t + -t0))) :=
  ⟨RE.eqv [F.re, F.im, A.re, A.im, A0.re, A0.im, t.re, t.im, t0.re, t0.im]
      (e1 := (.add (.add (.var 0) (.var 2)) (.var 6)))
      (e2 := (.add (.add (.add (.var 0) (.var 4)) (.var 8)) (.add (.add (.var 2) (.neg (.var 4))) (.add (.var 6) (.neg (.var 8)))))) fun v => by qringc,
    RE.eqv [F.re, F.im, A.re, A.im, A0.re, A0.im, t.re, t.im, t0.re, t0.im]
      (e1 := (.add (.add (.var 1) (.var 3)) (.var 7)))
      (e2 := (.add (.add (.add (.var 1) (.var 5)) (.var 9)) (.add (.add (.var 3) (.neg (.var 5))) (.add (.var 7) (.neg (.var 9)))))) fun v => by qringc⟩

/-- **`G_n(w) e^{−φ(w)−ρ(w)} = exp(F_n + A_n(w) + τ_n(w))`.** -/
theorem Hn_exp {j : Nat} {w : Cx} (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re)
    (hZ : R.Le (R.ofQ (mq Z0)) (norm w)) (n : Nat) :
    Eqv (Gn w hd n * exp (-Sx w hd hZ)) (exp (lFn n + An w hd n + tau w hd hZ n)) := by
  refine eqv_trans (mul_respects (gauss_exp hd n) (eqv_refl _)) (eqv_trans (eqv_symm (exp_add _ _))
    (exp_respects ?_))
  exact eqv_trans (add_respects (add_respects (eqv_refl _) (neg_respects (tel_sum hd (n + 1))))
    (eqv_refl _)) (exa_alg _ _ _ _ _ _)

/-- **The tail is small**: `‖τ_n(w)‖ ≤ 2/(k+1)` once `n + 1 ≥ μ(k)`. -/
theorem tau_small {j : Nat} {w : Cx} (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re)
    (hZ : R.Le (R.ofQ (mq Z0)) (norm w)) (k n : Nat) (hn : dμ (rhoK j) 0 k ≤ n + 1) :
    R.Le (norm (tau w hd hZ n)) (R.ofQ (invSucc k + invSucc k)) :=
  dLim_spec (rk_dbound hd hZ) k (n + 1) hn

theorem me_alg (A B E : Cx) : Eqv (A * E + -(B * E)) ((A + -B) * E) :=
  ⟨RE.eqv [A.re, A.im, B.re, B.im, E.re, E.im]
      (e1 := (.add (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.neg (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))))))
      (e2 := (.add (.mul (.add (.var 0) (.neg (.var 2))) (.var 4)) (.neg (.mul (.add (.var 1) (.neg (.var 3))) (.var 5))))) fun v => by qringc,
    RE.eqv [A.re, A.im, B.re, B.im, E.re, E.im]
      (e1 := (.add (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.neg (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4))))))
      (e2 := (.add (.mul (.add (.var 0) (.neg (.var 2))) (.var 5)) (.mul (.add (.var 1) (.neg (.var 3))) (.var 4)))) fun v => by qringc⟩

/-- **`‖Γ(w)e^{−S} − G_n(w)e^{−S}‖ ≤ 4‖Γ(σ+2)‖ ‖e^{−S}‖/(n+1)`.** -/
theorem H_close {j S : Nat} {w : Cx} (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re)
    (hS : R.Le (norm w) (R.ofQ (mq S))) (hZ : R.Le (R.ofQ (mq Z0)) (norm w)) (n : Nat) :
    R.Le (norm (Gam (2 * j + 1) S w hd hS * exp (-Sx w hd hZ) + -(Gn w hd n * exp (-Sx w hd hZ))))
      ((R.ofQ (mq 4) * norm (Gam (2 * j + 1) (S + 2) (ofR (w.re + R.ofQ (mq 2))) (zs2 hd) (ns2 hS)) *
        R.ofQ (invSucc n)) * norm (exp (-Sx w hd hZ))) :=
  R.le_of_eqv_of_le (norm_respects (me_alg _ _ _)) (R.le_trans (norm_mul_le _ _)
    (R.mul_le_mul_nonneg (gauss_rate hd hS n) (norm_nonneg _)))

theorem bdd_alg (b d : Cx) : Eqv ((b + d) + -b) d :=
  ⟨RE.eqv [b.re, b.im, d.re, d.im]
      (e1 := (.add (.add (.var 0) (.var 2)) (.neg (.var 0))))
      (e2 := (.var 2)) fun v => by qringc,
    RE.eqv [b.re, b.im, d.re, d.im]
      (e1 := (.add (.add (.var 1) (.var 3)) (.neg (.var 1))))
      (e2 := (.var 3)) fun v => by qringc⟩

theorem tri_alg' (H H0 G G0 : Cx) : Eqv (H + -H0) ((H + -G) + (G + -G0) + -(H0 + -G0)) :=
  ⟨RE.eqv [H.re, H.im, H0.re, H0.im, G.re, G.im, G0.re, G0.im]
      (e1 := (.add (.var 0) (.neg (.var 2))))
      (e2 := (.add (.add (.add (.var 0) (.neg (.var 4))) (.add (.var 4) (.neg (.var 6)))) (.neg (.add (.var 2) (.neg (.var 6)))))) fun v => by qringc,
    RE.eqv [H.re, H.im, H0.re, H0.im, G.re, G.im, G0.re, G0.im]
      (e1 := (.add (.var 1) (.neg (.var 3))))
      (e2 := (.add (.add (.add (.var 1) (.neg (.var 5))) (.add (.var 5) (.neg (.var 7)))) (.neg (.add (.var 3) (.neg (.var 7)))))) fun v => by qringc⟩

theorem g0h_alg (H0 G0 : Cx) : Eqv G0 (H0 + -(H0 + -G0)) :=
  ⟨RE.eqv [H0.re, H0.im, G0.re, G0.im]
      (e1 := (.var 2))
      (e2 := (.add (.var 0) (.neg (.add (.var 0) (.neg (.var 2)))))) fun v => by qringc,
    RE.eqv [H0.re, H0.im, G0.re, G0.im]
      (e1 := (.var 3))
      (e2 := (.add (.var 1) (.neg (.add (.var 1) (.neg (.var 3)))))) fun v => by qringc⟩

/-- **Closeness for every `k` gives equality.** -/
theorem conv_eqv {X Y : Cx} (C : R) (h : ∀ k, R.Le (norm (X + -Y)) (C * R.ofQ (invSucc k))) : Eqv X Y :=
  eqv_of_norm_sub (R.le_of_le_add_small (c := R.bound C) fun k => R.le_trans (h k) (R.le_trans
    (R.mul_le_mul_nonneg (R.le_trans (R.le_abs_self' C) (R.abs_le_bound C)) (R.ofQ_le (invSucc_nonneg k)))
    (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq (R.bound C))) (.const (invSucc k)))
      (e2 := .add (.const 0) (.const (ofInt ((R.bound C : Nat) : Int) * invSucc k))) fun v => by
        simp only [RE.ev]; generalize R.bound C = B; unfold Q.Eqv mq ofInt invSucc
        simp only [add_num, add_den, mul_num, mul_den, show (0 : Q).num = 0 from rfl,
          show (0 : Q).den = 1 from rfl]; first | iring | (push_cast; iring)))))

/-- **The abstract estimate** behind Stirling's formula. -/
theorem stir_est {H H0 G G0 b d : Cx} {A1 A2 DD i ik : R} (hA1 : R.Le (R.ofQ 0) A1)
    (hA2 : R.Le (R.ofQ 0) A2) (hDD : R.Le (R.ofQ 0) DD) (hi0 : R.Le (R.ofQ 0) i) (hik : R.Le i ik)
    (hi1 : R.Le i (R.ofQ 1))
    (h1 : R.Le (norm (H + -G)) (A1 * i)) (h2 : R.Le (norm (H0 + -G0)) (A2 * i))
    (hG : Eqv G (exp (b + d))) (hG0 : Eqv G0 (exp b))
    (hd : R.Le (norm d) (DD * i + R.ofQ (mq 4) * ik)) (hd1 : R.Le (norm d) (R.ofQ (mq 1))) :
    R.Le (norm (H + -H0))
      ((A1 + A2 + (norm H0 + A2) * (R.ofQ (mq (1 + 1 * eB 1)) * (DD + R.ofQ (mq 4)))) * ik) := by
  have hik0 := R.le_trans hi0 hik
  have hd1' : R.Le (norm ((b + d) + -b)) (R.ofQ (mq 1)) := R.le_of_eqv_of_le (norm_respects (bdd_alg b d)) hd1
  have hE := exp_sub_le (b + d) b hd1'
  have hGG : R.Le (norm (G + -G0)) (norm G0 * (R.ofQ (mq (1 + 1 * eB 1)) * norm d)) :=
    R.le_of_eqv_of_le (norm_respects (add_respects hG (neg_respects hG0))) (R.le_trans hE
      (R.le_of_eqv (R.mul_respects (norm_respects (eqv_symm hG0)) (R.mul_respects (R.eqv_refl _)
        (norm_respects (bdd_alg b d))))))
  have hG0n : R.Le (norm G0) (norm H0 + A2) :=
    R.le_of_eqv_of_le (norm_respects (g0h_alg H0 G0)) (R.le_trans (norm_add_le _ _) (R.add_le_add (R.le_refl _)
      (R.le_of_eqv_of_le (norm_neg _) (R.le_trans h2 (R.le_trans (R.mul_le_mul_left' hA2 hi1)
        (R.le_of_eqv (RE.eqv [A2] (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0) fun v => by qringc)))))))
  have hEc : R.Le (R.ofQ 0) (R.ofQ (mq (1 + 1 * eB 1))) := R.ofQ_le (ofInt_nonneg _)
  have hB0 : R.Le (R.ofQ 0) (norm H0 + A2) := R.le_trans (norm_nonneg _) hG0n
  have hdk : R.Le (norm d) ((DD + R.ofQ (mq 4)) * ik) :=
    R.le_trans hd (R.le_trans (R.add_le_add (R.mul_le_mul_left' hDD hik) (R.le_refl _)) (R.le_of_eqv
      (RE.eqv [DD, ik] (e1 := .add (.mul (.var 0) (.var 1)) (.mul (.const (mq 4)) (.var 1)))
        (e2 := .mul (.add (.var 0) (.const (mq 4))) (.var 1)) fun v => by qring)))
  have t2 : R.Le (norm (G + -G0)) ((norm H0 + A2) * (R.ofQ (mq (1 + 1 * eB 1)) * ((DD + R.ofQ (mq 4)) * ik))) :=
    R.le_trans hGG (rmul_le2 hG0n (R.mul_le_mul_left' hEc hdk) hB0 (R.mul_nonneg hEc (norm_nonneg _)))
  refine R.le_of_eqv_of_le (norm_respects (tri_alg' H H0 G G0)) (R.le_trans (norm_add_le _ _)
    (R.le_trans (R.add_le_add (R.le_trans (norm_add_le _ _) (R.add_le_add (R.le_trans h1
      (R.mul_le_mul_left' hA1 hik)) t2)) (R.le_of_eqv_of_le (norm_neg _) (R.le_trans h2
        (R.mul_le_mul_left' hA2 hik)))) (R.le_of_eqv ?_)))
  exact RE.eqv [A1, A2, ik, norm H0 + A2, R.ofQ (mq (1 + 1 * eB 1)), DD + R.ofQ (mq 4)]
    (e1 := .add (.add (.mul (.var 0) (.var 2)) (.mul (.var 3) (.mul (.var 4) (.mul (.var 5) (.var 2)))))
      (.mul (.var 1) (.var 2)))
    (e2 := .mul (.add (.add (.var 0) (.var 1)) (.mul (.var 3) (.mul (.var 4) (.var 5)))) (.var 2))
    fun v => by qring

/-- **The regime of `Cx.phk_asym`** for `m ≥ 2(K+1)(S+1)`. -/
theorem regime_m (S m : Nat) (h : 2 * ((lgK 1 2 + 1) * (S + 1)) ≤ m) :
    R.Le (R.ofQ (invSucc m) * R.ofQ (mq S)) (R.ofQ (invSucc 1)) ∧
      R.Le (R.ofQ (mq (lgK 1 2)) * (R.ofQ (invSucc m) * R.ofQ (mq S))) (R.ofQ (mq 1)) := by
  have hP : S + 1 ≤ (lgK 1 2 + 1) * (S + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hKS : lgK 1 2 * S ≤ (lgK 1 2 + 1) * (S + 1) := Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)
  have hi0 : R.Le (R.ofQ 0) (R.ofQ (invSucc m)) := R.ofQ_le (invSucc_nonneg m)
  have hMi : R.Eqv (R.ofQ (mq (m + 1)) * R.ofQ (invSucc m)) (R.ofQ 1) :=
    RE.eqv [] (e1 := .mul (.const (mq (m + 1))) (.const (invSucc m))) (e2 := .const 1) fun v => by qrh2
  generalize (lgK 1 2 + 1) * (S + 1) = P at h hP hKS
  have h2S : 2 * S ≤ m + 1 := by omega
  have hKS' : lgK 1 2 * S ≤ m + 1 := by omega
  refine ⟨?_, ?_⟩
  · refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (invSucc m)) (.const (mq S)))
      (e2 := .mul (.const (invSucc 1)) (.mul (.const (mq (2 * S))) (.const (invSucc m)))) fun v => by qrh2))
      (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 1)) (R.mul_le_mul_nonneg
        (R.ofQ_le (ofInt_le (Int.ofNat_le.2 h2S))) hi0)) (R.le_trans (R.mul_le_mul_left'
          (R.ofQ_le (invSucc_nonneg 1)) (R.le_of_eqv hMi)) (R.le_of_eqv (RE.eqv []
            (e1 := .mul (.const (invSucc 1)) (.const 1)) (e2 := .const (invSucc 1)) fun v => by qrh2))))
  · refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq (lgK 1 2))) (.mul (.const (invSucc m))
      (.const (mq S)))) (e2 := .mul (.const (mq (lgK 1 2 * S))) (.const (invSucc m))) fun v => by
        simp only [RE.ev]; generalize lgK 1 2 = K; unfold Q.Eqv mq ofInt invSucc
        simp only [mul_num, mul_den, Int.natCast_mul]; first | iring | (push_cast; iring)))
      (R.le_trans (R.mul_le_mul_nonneg (R.ofQ_le (ofInt_le (Int.ofNat_le.2 hKS'))) hi0)
        (R.le_trans (R.le_of_eqv hMi) (R.ofQ_le (by unfold Q.Le mq ofInt; decide))))

theorem R.add_nn {a b : R} (ha : R.Le (R.ofQ 0) a) (hb : R.Le (R.ofQ 0) b) : R.Le (R.ofQ 0) (a + b) :=
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .add (.const 0) (.const 0)) fun v => by qr2))
    (R.add_le_add ha hb)

theorem half_bound (B N : Nat) (h : 2 * B + 2 ≤ N) :
    R.Le (R.ofQ (mq B) * R.ofQ (invSucc N)) (R.ofQ (invSucc 1)) := by
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq B)) (.const (invSucc N)))
    (e2 := .mul (.const (invSucc 1)) (.mul (.const (mq (2 * B))) (.const (invSucc N)))) fun v => by qrh2))
    (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 1)) (R.mul_le_mul_nonneg
      (R.ofQ_le (ofInt_le (Int.ofNat_le.2 (show 2 * B ≤ N + 1 by omega)))) (R.ofQ_le (invSucc_nonneg N))))
      (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (invSucc 1)) (.mul (.const (mq (N + 1))) (.const (invSucc N))))
        (e2 := .const (invSucc 1)) fun v => by qrh2)))

/-- The bounds on the exponent difference. -/
theorem stir_dd {j j0 S S0 : Nat} {w w0 : Cx} (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re)
    (hd0 : R.Le (R.ofQ (invSucc (2 * j0 + 1))) w0.re) (hS : R.Le (norm w) (R.ofQ (mq S)))
    (hS0 : R.Le (norm w0) (R.ofQ (mq S0))) (hZ : R.Le (R.ofQ (mq Z0)) (norm w))
    (hZ0 : R.Le (R.ofQ (mq Z0)) (norm w0)) {CB CB0 : R} (hCB : R.Le (R.ofQ 0) CB)
    (hCB0 : R.Le (R.ofQ 0) CB0) (M1 : Nat)
    (hB : ∀ n, M1 ≤ n → R.Le (norm (phk w hd (n + 1 + 1) + -((wk w (n + 1 + 1) + -ofR (R.ofQ qhalf)) *
      ofR (R.lnat (n + 1)) + -ofR (R.ofQ (mq (n + 1 + 1)))))) (CB * R.ofQ (invSucc (n + 1))))
    (hB0 : ∀ n, M1 ≤ n → R.Le (norm (phk w0 hd0 (n + 1 + 1) + -((wk w0 (n + 1 + 1) + -ofR (R.ofQ qhalf)) *
      ofR (R.lnat (n + 1)) + -ofR (R.ofQ (mq (n + 1 + 1)))))) (CB0 * R.ofQ (invSucc (n + 1))))
    (k N : Nat) (hN1 : dμ (rhoK j) 0 (k + 7) ≤ N + 1) (hN2 : dμ (rhoK j0) 0 (k + 7) ≤ N + 1)
    (hNM : M1 ≤ N) (hNB : 2 * R.bound ((R.ofQ (mq S) + R.ofQ (mq S0)) + CB + CB0) + 2 ≤ N) (hNk : k ≤ N) :
    R.Le (norm (An w hd N + -An w0 hd0 N + (tau w hd hZ N + -tau w0 hd0 hZ0 N)))
      (((R.ofQ (mq S) + R.ofQ (mq S0)) + CB + CB0) * R.ofQ (invSucc N) + R.ofQ (mq 4) * R.ofQ (invSucc (k + 7))) := by
  have hi0 : R.Le (R.ofQ 0) (R.ofQ (invSucc N)) := R.ofQ_le (invSucc_nonneg N)
  have hi' : R.Le (R.ofQ (invSucc (N + 1))) (R.ofQ (invSucc N)) := R.ofQ_le (invSucc_anti (Nat.le_succ N))
  have hAd := A_diff hd hd0 hS hS0 N (hB N hNM) (hB0 N hNM)
  have ht := tau_small hd hZ (k + 7) N hN1
  have ht0 := tau_small hd0 hZ0 (k + 7) N hN2
  have hdA : R.Le (norm (An w hd N + -An w0 hd0 N)) (((R.ofQ (mq S) + R.ofQ (mq S0)) + CB + CB0) * R.ofQ (invSucc N)) :=
    R.le_trans hAd (R.le_trans (R.add_le_add (R.add_le_add (R.le_refl _) (R.mul_le_mul_left' hCB hi'))
      (R.mul_le_mul_left' hCB0 hi')) (R.le_of_eqv (RE.eqv [R.ofQ (mq S) + R.ofQ (mq S0), CB, CB0, R.ofQ (invSucc N)]
        (e1 := .add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 3))) (.mul (.var 2) (.var 3)))
        (e2 := .mul (.add (.add (.var 0) (.var 1)) (.var 2)) (.var 3)) fun v => by qring)))
  have hdt : R.Le (norm (An w hd N + -An w0 hd0 N + (tau w hd hZ N + -tau w0 hd0 hZ0 N)))
      (((R.ofQ (mq S) + R.ofQ (mq S0)) + CB + CB0) * R.ofQ (invSucc N) + R.ofQ (mq 4) * R.ofQ (invSucc (k + 7))) :=
    R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add hdA (R.le_trans (norm_add_le _ _)
      (R.add_le_add ht (R.le_of_eqv_of_le (norm_neg _) ht0)))) (R.add_le_add (R.le_refl _) (R.le_of_eqv
        (RE.eqv [] (e1 := .add (.add (.const (invSucc (k + 7))) (.const (invSucc (k + 7))))
          (.add (.const (invSucc (k + 7))) (.const (invSucc (k + 7)))))
          (e2 := .mul (.const (mq 4)) (.const (invSucc (k + 7)))) fun v => by qrh2))))
  exact hdt

/-- The final arithmetic on the exponent difference. -/
theorem dd_final {X DD : R} {N k : Nat} (hDD0 : R.Le (R.ofQ 0) DD) (hNB : 2 * R.bound DD + 2 ≤ N)
    (hNk : k ≤ N)
    (hdt : R.Le X (DD * R.ofQ (invSucc N) + R.ofQ (mq 4) * R.ofQ (invSucc (k + 7)))) :
    R.Le X (DD * R.ofQ (invSucc N) + R.ofQ (mq 4) * R.ofQ (invSucc k)) ∧ R.Le X (R.ofQ (mq 1)) := by
  have hi0 : R.Le (R.ofQ 0) (R.ofQ (invSucc N)) := R.ofQ_le (invSucc_nonneg N)
  refine ⟨R.le_trans hdt (R.add_le_add (R.le_refl _) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 4))
    (R.ofQ_le (invSucc_anti (Nat.le_add_right k 7))))), ?_⟩
  have hDb : R.Le (DD * R.ofQ (invSucc N)) (R.ofQ (invSucc 1)) :=
    R.le_trans (R.mul_le_mul_nonneg (R.le_trans (R.le_abs_self' _) (R.abs_le_bound _)) hi0) (half_bound _ N hNB)
  have h4 : R.Le (R.ofQ (mq 4) * R.ofQ (invSucc (k + 7))) (R.ofQ (invSucc 1)) := by
    refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq 4)) (.const (invSucc (k + 7))))
      (e2 := .const (mq 4 * invSucc (k + 7))) fun v => Q.eqv_refl _)) (R.ofQ_le ?_)
    unfold Q.Le mq ofInt invSucc; simp only [mul_num, mul_den]; (try push_cast); (try omega)
  exact R.le_trans hdt (R.le_trans (R.add_le_add hDb h4) (R.le_of_eqv (RE.eqv []
    (e1 := .add (.const (invSucc 1)) (.const (invSucc 1))) (e2 := .const (mq 1)) fun v => by qrh2)))

/-- The estimate for one `k`. -/
theorem stir_k {j j0 S S0 : Nat} {w w0 : Cx} (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re)
    (hd0 : R.Le (R.ofQ (invSucc (2 * j0 + 1))) w0.re) (hS : R.Le (norm w) (R.ofQ (mq S)))
    (hS0 : R.Le (norm w0) (R.ofQ (mq S0))) (hZ : R.Le (R.ofQ (mq Z0)) (norm w))
    (hZ0 : R.Le (R.ofQ (mq Z0)) (norm w0)) {CB CB0 : R} (hCB : R.Le (R.ofQ 0) CB)
    (hCB0 : R.Le (R.ofQ 0) CB0) (M1 : Nat)
    (hB : ∀ n, M1 ≤ n → R.Le (norm (phk w hd (n + 1 + 1) + -((wk w (n + 1 + 1) + -ofR (R.ofQ qhalf)) *
      ofR (R.lnat (n + 1)) + -ofR (R.ofQ (mq (n + 1 + 1)))))) (CB * R.ofQ (invSucc (n + 1))))
    (hB0 : ∀ n, M1 ≤ n → R.Le (norm (phk w0 hd0 (n + 1 + 1) + -((wk w0 (n + 1 + 1) + -ofR (R.ofQ qhalf)) *
      ofR (R.lnat (n + 1)) + -ofR (R.ofQ (mq (n + 1 + 1)))))) (CB0 * R.ofQ (invSucc (n + 1))))
    (k N : Nat) (hN1 : dμ (rhoK j) 0 (k + 7) ≤ N + 1) (hN2 : dμ (rhoK j0) 0 (k + 7) ≤ N + 1)
    (hNM : M1 ≤ N) (hNB : 2 * R.bound ((R.ofQ (mq S) + R.ofQ (mq S0)) + CB + CB0) + 2 ≤ N) (hNk : k ≤ N) :
    R.Le (norm (Gam (2 * j + 1) S w hd hS * exp (-Sx w hd hZ) + -(Gam (2 * j0 + 1) S0 w0 hd0 hS0 * exp (-Sx w0 hd0 hZ0))))
      (((R.ofQ (mq 4) * norm (Gam (2 * j + 1) (S + 2) (ofR (w.re + R.ofQ (mq 2))) (zs2 hd) (ns2 hS)) *
      norm (exp (-Sx w hd hZ))) + (R.ofQ (mq 4) * norm (Gam (2 * j0 + 1) (S0 + 2) (ofR (w0.re + R.ofQ (mq 2)))
      (zs2 hd0) (ns2 hS0)) * norm (exp (-Sx w0 hd0 hZ0))) + (norm (Gam (2 * j0 + 1) S0 w0 hd0 hS0 *
      exp (-Sx w0 hd0 hZ0)) + R.ofQ (mq 4) * norm (Gam (2 * j0 + 1) (S0 + 2) (ofR (w0.re + R.ofQ (mq 2)))
      (zs2 hd0) (ns2 hS0)) * norm (exp (-Sx w0 hd0 hZ0))) * (R.ofQ (mq (1 + 1 * eB 1)) *
      (((R.ofQ (mq S) + R.ofQ (mq S0)) + CB + CB0) + R.ofQ (mq 4)))) * R.ofQ (invSucc k)) := by
  have hSS : R.Le (R.ofQ 0) (R.ofQ (mq S) + R.ofQ (mq S0)) :=
    R.add_nn (R.ofQ_le (ofInt_nonneg _)) (R.ofQ_le (ofInt_nonneg _))
  have hDD : R.Le (R.ofQ 0) ((R.ofQ (mq S) + R.ofQ (mq S0)) + CB + CB0) := R.add_nn (R.add_nn hSS hCB) hCB0
  have hA1 : R.Le (R.ofQ 0) (R.ofQ (mq 4) * norm (Gam (2 * j + 1) (S + 2) (ofR (w.re + R.ofQ (mq 2)))
      (zs2 hd) (ns2 hS)) * norm (exp (-Sx w hd hZ))) :=
    R.mul_nonneg (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _)) (norm_nonneg _)
  have hA2 : R.Le (R.ofQ 0) (R.ofQ (mq 4) * norm (Gam (2 * j0 + 1) (S0 + 2) (ofR (w0.re + R.ofQ (mq 2)))
      (zs2 hd0) (ns2 hS0)) * norm (exp (-Sx w0 hd0 hZ0))) :=
    R.mul_nonneg (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _)) (norm_nonneg _)
  have hi0 : R.Le (R.ofQ 0) (R.ofQ (invSucc N)) := R.ofQ_le (invSucc_nonneg N)
  have hik : R.Le (R.ofQ (invSucc N)) (R.ofQ (invSucc k)) := R.ofQ_le (invSucc_anti hNk)
  have hi1 : R.Le (R.ofQ (invSucc N)) (R.ofQ 1) := R.ofQ_le (invSucc_le_one N)
  have hi' : R.Le (R.ofQ (invSucc (N + 1))) (R.ofQ (invSucc N)) := R.ofQ_le (invSucc_anti (Nat.le_succ N))
  have reas : ∀ a b c : R, R.Eqv ((a * b * c) * R.ofQ (invSucc N)) ((a * b * R.ofQ (invSucc N)) * c) :=
    fun a b c => RE.eqv [a, b, c, R.ofQ (invSucc N)] (e1 := .mul (.mul (.mul (.var 0) (.var 1)) (.var 2)) (.var 3))
      (e2 := .mul (.mul (.mul (.var 0) (.var 1)) (.var 3)) (.var 2)) fun v => by qring
  have h1 := R.le_of_le_of_eqv (H_close hd hS hZ N) (R.eqv_symm (reas _ _ _))
  have h2 := R.le_of_le_of_eqv (H_close hd0 hS0 hZ0 N) (R.eqv_symm (reas _ _ _))
  have hG := eqv_trans (Hn_exp hd hZ N) (exp_respects (st_bd_alg (lFn N) (An w hd N) (An w0 hd0 N)
    (tau w hd hZ N) (tau w0 hd0 hZ0 N)))
  have hG0 := Hn_exp hd0 hZ0 N
  have hdd := dd_final hDD hNB hNk (stir_dd hd hd0 hS hS0 hZ hZ0 hCB hCB0 M1 hB hB0 k N hN1 hN2 hNM hNB hNk)
  exact stir_est hA1 hA2 hDD hi0 hik hi1 h1 h2 hG hG0 hdd.1 hdd.2
/-- **Stirling's formula, the core**: with the `φ`-expansions as hypotheses,
  `Γ(w) e^{−φ(w)−ρ(w)} = Γ(w₀) e^{−φ(w₀)−ρ(w₀)}`. -/
theorem stirling_core {j j0 S S0 : Nat} {w w0 : Cx} (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re)
    (hd0 : R.Le (R.ofQ (invSucc (2 * j0 + 1))) w0.re) (hS : R.Le (norm w) (R.ofQ (mq S)))
    (hS0 : R.Le (norm w0) (R.ofQ (mq S0))) (hZ : R.Le (R.ofQ (mq Z0)) (norm w))
    (hZ0 : R.Le (R.ofQ (mq Z0)) (norm w0)) {CB CB0 : R} (hCB : R.Le (R.ofQ 0) CB)
    (hCB0 : R.Le (R.ofQ 0) CB0) (M1 : Nat)
    (hB : ∀ n, M1 ≤ n → R.Le (norm (phk w hd (n + 1 + 1) + -((wk w (n + 1 + 1) + -ofR (R.ofQ qhalf)) *
      ofR (R.lnat (n + 1)) + -ofR (R.ofQ (mq (n + 1 + 1)))))) (CB * R.ofQ (invSucc (n + 1))))
    (hB0 : ∀ n, M1 ≤ n → R.Le (norm (phk w0 hd0 (n + 1 + 1) + -((wk w0 (n + 1 + 1) + -ofR (R.ofQ qhalf)) *
      ofR (R.lnat (n + 1)) + -ofR (R.ofQ (mq (n + 1 + 1)))))) (CB0 * R.ofQ (invSucc (n + 1)))) :
    Eqv (Gam (2 * j + 1) S w hd hS * exp (-Sx w hd hZ)) (Gam (2 * j0 + 1) S0 w0 hd0 hS0 * exp (-Sx w0 hd0 hZ0)) := by
  refine conv_eqv ((R.ofQ (mq 4) * norm (Gam (2 * j + 1) (S + 2) (ofR (w.re + R.ofQ (mq 2))) (zs2 hd) (ns2 hS)) *
      norm (exp (-Sx w hd hZ))) + (R.ofQ (mq 4) * norm (Gam (2 * j0 + 1) (S0 + 2) (ofR (w0.re + R.ofQ (mq 2)))
      (zs2 hd0) (ns2 hS0)) * norm (exp (-Sx w0 hd0 hZ0))) + (norm (Gam (2 * j0 + 1) S0 w0 hd0 hS0 *
      exp (-Sx w0 hd0 hZ0)) + R.ofQ (mq 4) * norm (Gam (2 * j0 + 1) (S0 + 2) (ofR (w0.re + R.ofQ (mq 2)))
      (zs2 hd0) (ns2 hS0)) * norm (exp (-Sx w0 hd0 hZ0))) * (R.ofQ (mq (1 + 1 * eB 1)) *
      (((R.ofQ (mq S) + R.ofQ (mq S0)) + CB + CB0) + R.ofQ (mq 4)))) fun k => ?_
  exact stir_k hd hd0 hS hS0 hZ hZ0 hCB hCB0 M1 hB hB0 k
    (k + M1 + (2 * R.bound ((R.ofQ (mq S) + R.ofQ (mq S0)) + CB + CB0) + 2) + dμ (rhoK j) 0 (k + 7) +
      dμ (rhoK j0) 0 (k + 7)) (by omega) (by omega) (by omega) (by omega) (by omega)

theorem cb_nonneg (S : Nat) : R.Le (R.ofQ 0)
    ((R.ofQ (mq S) + R.ofQ (mq 1)) * R.ofQ (mq S) + (R.ofQ (mq S) + R.ofQ (mq 2)) *
      (R.ofQ (mq S) * R.ofQ (mq S)) + (R.ofQ (mq S) + R.ofQ (mq 2)) * (lcK (eB 1) *
        ((R.ofQ (mq (lgK 1 2)) * R.ofQ (mq S)) * (R.ofQ (mq (lgK 1 2)) * R.ofQ (mq S)) *
          (R.ofQ (mq (lgK 1 2)) * R.ofQ (mq S))))) := by
  have h0 : ∀ n : Nat, R.Le (R.ofQ 0) (R.ofQ (mq n)) := fun n => R.ofQ_le (ofInt_nonneg n)
  have hKS := R.mul_nonneg (h0 (lgK 1 2)) (h0 S)
  exact R.add_nn (R.add_nn (R.mul_nonneg (R.add_nn (h0 S) (h0 1)) (h0 S)) (R.mul_nonneg (R.add_nn (h0 S) (h0 2))
    (R.mul_nonneg (h0 S) (h0 S)))) (R.mul_nonneg (R.add_nn (h0 S) (h0 2)) (R.mul_nonneg (lcK_nonneg _)
      (R.mul_nonneg (R.mul_nonneg hKS hKS) hKS)))

/-- **Stirling's formula**: `Γ(w) e^{−φ(w)−ρ(w)}` is the same for all `w` with `Re w ≥ 1/(2j+2)`
  and `‖w‖ ≥ Z₀`. -/
theorem stirling {j j0 S S0 : Nat} {w w0 : Cx} (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re)
    (hd0 : R.Le (R.ofQ (invSucc (2 * j0 + 1))) w0.re) (hS : R.Le (norm w) (R.ofQ (mq S)))
    (hS0 : R.Le (norm w0) (R.ofQ (mq S0))) (hZ : R.Le (R.ofQ (mq Z0)) (norm w))
    (hZ0 : R.Le (R.ofQ (mq Z0)) (norm w0)) :
    Eqv (Gam (2 * j + 1) S w hd hS * exp (-Sx w hd hZ)) (Gam (2 * j0 + 1) S0 w0 hd0 hS0 * exp (-Sx w0 hd0 hZ0)) :=
  stirling_core hd hd0 hS hS0 hZ hZ0 (cb_nonneg S) (cb_nonneg S0)
    (2 * ((lgK 1 2 + 1) * (S + 1)) + 2 * ((lgK 1 2 + 1) * (S0 + 1)))
    (fun n hn => phk_asym hd hS (n + 1)
      (regime_m S (n + 1) (Nat.le_succ_of_le (Nat.le_trans (Nat.le_add_right _ _) hn))).1
      (regime_m S (n + 1) (Nat.le_succ_of_le (Nat.le_trans (Nat.le_add_right _ _) hn))).2)
    (fun n hn => phk_asym hd0 hS0 (n + 1)
      (regime_m S0 (n + 1) (Nat.le_succ_of_le (Nat.le_trans (Nat.le_add_left _ _) hn))).1
      (regime_m S0 (n + 1) (Nat.le_succ_of_le (Nat.le_trans (Nat.le_add_left _ _) hn))).2)

/-- **`Γ(w) = c · exp(φ(w) + ρ(w))`** with `c = Γ(w₀) e^{−φ(w₀)−ρ(w₀)}`. -/
theorem stirling_exp {j j0 S S0 : Nat} {w w0 : Cx} (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re)
    (hd0 : R.Le (R.ofQ (invSucc (2 * j0 + 1))) w0.re) (hS : R.Le (norm w) (R.ofQ (mq S)))
    (hS0 : R.Le (norm w0) (R.ofQ (mq S0))) (hZ : R.Le (R.ofQ (mq Z0)) (norm w))
    (hZ0 : R.Le (R.ofQ (mq Z0)) (norm w0)) :
    Eqv (Gam (2 * j + 1) S w hd hS)
      ((Gam (2 * j0 + 1) S0 w0 hd0 hS0 * exp (-Sx w0 hd0 hZ0)) * exp (Sx w hd hZ)) := by
  refine eqv_trans ?_ (mul_respects (stirling hd hd0 hS hS0 hZ hZ0) (eqv_refl _))
  exact eqv_symm (eqv_trans (mul_assoc _ _ _) (eqv_trans (mul_respects (eqv_refl _) (eqv_trans (mul_comm' _ _)
    (exp_mul_exp_neg' _))) (mul_one_eqv _)))

end Cx

end TDLean.Constructive
