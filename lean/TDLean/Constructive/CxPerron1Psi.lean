/-
  TDLean.Constructive.CxPerron1Psi -- **W398: `ψ` through the Perron kernel `1/s`**.

  On the line `s = c + it`, `|t| ≤ T+2`, with `x = N + 3/2` and `g(s) = x^s/s · i` (`Cx.gfac1`):
  * `Cx.lamT_g1`, `Cx.dsum_g1`: `(Σ_{d≤K} Λ(d+1)(d+1)^{−s}) g(s) = Σ_{d≤K} Λ(d+1) e^{sℓ_d}/s · i` (`Cx.JK1`);
  * `Cx.JK1_bd`: through `Cx.term1_bd`, `‖∫ JK1 − 2πi Σ_{d ≤ min(K,N)} Λ(d+1)‖ ≤ Σ Λ(d+1)·16(W+6)/(T+1)·e^{cℓ_d}`;
  * **`Cx.psi_perron1`**: for any `Φ` equal to `Σ Λ(n)n^{−s}` on the line (`c = 1 + 1/(j+1)`),
    **`‖∫ Φ·x^s/s ds − 2πi ψ(N+1)‖ ≤ 16(W+6)/(T+1) · x^c · S(j)`**, `S(j) = 2(8j+8)(2j+3)`,
    where `W + 1 ≥ t(2N+4)` and `(T+1)² ≤ 2^t`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxPerron1T
import TDLean.Constructive.CxPsiDiff

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- `g(s) = x^s/s · i`, `x = N + 3/2`. -/
def gfac1 (N : Nat) (c : Q) (T : Nat) (t : R) : Cx :=
  ePow (xlog N) (pz c T t) * kern 0 0 (0 + 1) (pz c T t) * cI

theorem pI1_uci (ℓ : R) {c : Q} (hc : Q.Lt 1 c) (hc2 : Q.Le c 2) (T : Nat) :
    ∃ ω, UCI (pI1 ℓ c T) (pM T T) ω := by
  have hM := rA_bd c hc hc2 T T
  obtain ⟨G, ωd, BE, B', hd, hb, hb'⟩ := holo_ePowA ℓ hc hc2 T T
  have hFe : ∀ {a b : Cx}, Eqv a b → Eqv (ePow ℓ a) (ePow ℓ b) := fun h => ePow_respects ℓ h
  have hDe : ∀ {a b : Cx}, Eqv a b → (rA c hc T T).In a → (rA c hc T T).In b := fun h ha => Rct.In_respects h ha
  have hE := ucs_of_deriv hDe hFe hd hb'
  have k0 := kucs (pM T T) q_abs0 hM
  have kb0 := kb2 (pM T T) q_abs0 hM
  have hP := ucs_mul hE k0 (fun z hz => hb z hz) kb0
  exact ⟨_, vp_uci hP (Q.le_of_lt (rA c hc T T).hx) (Q.le_refl _) (pM T T)⟩

/-- `Σ_{d ≤ K} Λ(d+1) V(ℓ_d)`, as an integrand. -/
def JK1 (N : Nat) (c : Q) (T K : Nat) (t : R) : Cx := dsum (fun d => ofR (R.vonM (d + 1)) * pI1 (ℓh N d) c T t) K

theorem JK1_uci (N : Nat) {c : Q} (hc : Q.Lt 1 c) (hc2 : Q.Le c 2) (T : Nat) :
    ∀ K, ∃ ω, UCI (JK1 N c T K) (pM T T) ω
  | 0 => by
    obtain ⟨ω, h⟩ := pI1_uci (ℓh N 0) hc hc2 T
    exact ⟨_, puci_cmul (ofR (R.vonM (0 + 1))) h⟩
  | K + 1 => by
    obtain ⟨ω1, h1⟩ := JK1_uci N hc hc2 T K
    obtain ⟨ω2, h2⟩ := pI1_uci (ℓh N (K + 1)) hc hc2 T
    exact ⟨_, uci_add h1 (puci_cmul (ofR (R.vonM (K + 1 + 1))) h2)⟩

/-- The error of one term: `Λ(d+1) · 16(W+6)/(T+1) · e^{cℓ_d}`. -/
abbrev errT1 (N : Nat) (c : Q) (T W d : Nat) : R :=
  R.vonM (d + 1) * (R.ofQ (mq (16 * (W + 6)) * invSucc T) * R.exp (R.ofQ c * ℓh N d))

theorem one_term1 (N d : Nat) {c : Q} (hc : Q.Lt 1 c) (hc2 : Q.Le c 2) (T W t : Nat)
    (hW : t * (2 * N + 4) ≤ W + 1) (ht : (T + 1) * (T + 1) ≤ 2 ^ t) {ω : Nat → Nat}
    (hg : UCI (fun t => ofR (R.vonM (d + 1)) * pI1 (ℓh N d) c T t) (pM T T) ω) :
    R.Le (norm (intI (fun t => ofR (R.vonM (d + 1)) * pI1 (ℓh N d) c T t) hg (pI_ha T) (pI_hb T) +
      -(c2pi * ofR (R.vonM (d + 1) * R.ofQ (mh N d))))) (errT1 N c T W d) := by
  obtain ⟨ω0, h0⟩ := pI1_uci (ℓh N d) hc hc2 T
  exact combo_gen (intI_cmul (ofR (R.vonM (d + 1))) h0 hg (pI_ha T) (pI_hb T)) (R.vonM_nonneg _)
    (term1_bd N d hc hc2 T W t hW ht h0 (pI_ha T) (pI_hb T))

/-- **The partial sums through the kernel `1/s`.** -/
theorem JK1_bd (N : Nat) {c : Q} (hc : Q.Lt 1 c) (hc2 : Q.Le c 2) (T W t : Nat)
    (hW : t * (2 * N + 4) ≤ W + 1) (ht : (T + 1) * (T + 1) ≤ 2 ^ t) :
    ∀ K {ω : Nat → Nat} (hg : UCI (JK1 N c T K) (pM T T) ω),
    R.Le (norm (intI (JK1 N c T K) hg (pI_ha T) (pI_hb T) + -(c2pi * ofR (rs (fun d => R.vonM (d + 1) * R.ofQ (mh N d)) K))))
      (rs (errT1 N c T W) K)
  | 0, _, hg => one_term1 N 0 hc hc2 T W t hW ht hg
  | K + 1, _, hg => by
    obtain ⟨ω1, h1⟩ := JK1_uci N hc hc2 T K
    obtain ⟨ω2, h2⟩ := pI1_uci (ℓh N (K + 1)) hc hc2 T
    have h3 := puci_cmul (ofR (R.vonM (K + 1 + 1))) h2
    have hg' : UCI (fun t => JK1 N c T K t + ofR (R.vonM (K + 1 + 1)) * pI1 (ℓh N (K + 1)) c T t) (pM T T) _ := hg
    have e := intI_add h1 h3 hg' (pI_ha T) (pI_hb T)
    exact step_gen e (JK1_bd N hc hc2 T W t hW ht K h1) (one_term1 N (K + 1) hc hc2 T W t hW ht h3)

/-! ### Pointwise facts on the line -/

theorem ePow_respectsL {a b : R} (h : R.Eqv a b) (z : Cx) : Eqv (ePow a z) (ePow b z) :=
  exp_respects (mul_respects (eqv_refl _) (ofR_respects' h))

/-- `(d+1)^{−s} x^s = e^{sℓ_d}`. -/
theorem npow_ePow1 (z : Cx) (N d : Nat) : Eqv (npow z d * ePow (xlog N) z) (ePow (ℓh N d) z) := by
  unfold npow ePow
  exact eqv_trans (eqv_symm (exp_add _ _)) (eqv_trans (exp_respects (exp_lin_alg z _ _))
    (ePow_respectsL (ℓh_eq N d) z))

theorem rearr1_alg (a n e k i : Cx) : Eqv ((a * n) * ((e * k) * i)) (a * (((n * e) * k) * i)) :=
  eqv_trans (mul_assoc _ _ _) (mul_respects (eqv_refl a) (eqv_trans (eqv_symm (mul_assoc _ _ _))
    (mul_respects (eqv_symm (mul_assoc _ _ _)) (eqv_refl i))))

/-- **The `d`-th term**: `Λ(d+1)(d+1)^{−s} g(s) = Λ(d+1) e^{sℓ_d}/s · i`. -/
theorem lamT_g1 (N : Nat) (c : Q) (T d : Nat) (t : R) :
    Eqv (lamT (pz c T t) d * gfac1 N c T t) (ofR (R.vonM (d + 1)) * pI1 (ℓh N d) c T t) := by
  unfold lamT gfac1 pI1
  exact eqv_trans (rearr1_alg _ _ _ _ _) (mul_respects (eqv_refl _)
    (mul_respects (mul_respects (npow_ePow1 _ N d) (eqv_refl _)) (eqv_refl _)))

/-- **The partial sums**: `(Σ_{d≤K} Λ(d+1)(d+1)^{−s}) g(s) = JK1_K`. -/
theorem dsum_g1 (N : Nat) (c : Q) (T : Nat) (t : R) :
    ∀ K, Eqv (dsum (lamT (pz c T t)) K * gfac1 N c T t) (JK1 N c T K t)
  | 0 => lamT_g1 N c T 0 t
  | K + 1 => eqv_trans (prdist_alg _ _ _) (add_respects (dsum_g1 N c T t K) (lamT_g1 N c T (K + 1) t))

/-- The bound of `g` on the line: `2x^c · 2`. -/
abbrev pgB1 (N : Nat) (c : Q) : R :=
  R.ofQ (mq 2) * R.exp (R.ofQ c * xlog N) * R.ofQ (mq 2 * Q.inv (mq 1) (mq_pos 1 (Nat.le_refl 1)))

theorem pgB1_nonneg (N : Nat) (c : Q) : R.Le (R.ofQ 0) (pgB1 N c) :=
  R.mul_nonneg (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.exp_nonneg _)) (R.ofQ_le (by decide))

theorem gfac1_bd (N : Nat) {c : Q} (hc : Q.Lt 1 c) (T : Nat) (t : R) : R.Le (norm (gfac1 N c T t)) (pgB1 N c) := by
  have k0 : R.Le (norm (kern 0 0 (0 + 1) (pz c T t))) (R.ofQ (mq 2 * Q.inv (mq 1) (mq_pos 1 (Nat.le_refl 1)))) :=
    kern_bd_far (Nat.le_refl 1) (Or.inl (farLo (show Q.Le (0 + mq 1) c from Q.le_trans
      (show Q.Le (0 + mq 1) 1 by unfold Q.Le mq ofInt; decide) (Q.le_of_lt hc)) (R.le_refl _)))
  have hE : R.Le (norm (ePow (xlog N) (pz c T t))) (R.ofQ (mq 2) * R.exp (R.ofQ c * xlog N)) :=
    ePow_bd (R.le_refl _)
  unfold gfac1
  exact R.le_trans (norm_mul_cI _) (R.le_trans (norm_mul_le _ _) (rmul_le2 hE k0
    (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.exp_nonneg _)) (norm_nonneg _)))

/-! ### Summing the errors -/

/-- The constant `16(W+6)/(T+1) · x^c`. -/
abbrev pB1 (N : Nat) (c : Q) (T W : Nat) : R :=
  R.ofQ (mq (16 * (W + 6)) * invSucc T) * R.exp (R.ofQ c * xlog N)

theorem pB1_nonneg (N : Nat) (c : Q) (T W : Nat) : R.Le (R.ofQ 0) (pB1 N c T W) :=
  R.mul_nonneg (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _))) (R.exp_nonneg _)

theorem errT1_eq (N : Nat) (c : Q) (T W d : Nat) :
    R.Eqv (errT1 N c T W d) (pB1 N c T W * (R.vonM (d + 1) * R.rpowNeg (R.ofQ c) d)) := by
  have e : R.Eqv (R.exp (R.ofQ c * ℓh N d)) (R.exp (R.ofQ c * xlog N) * R.rpowNeg (R.ofQ c) d) := by
    unfold R.rpowNeg
    refine R.eqv_trans (R.exp_respects (R.mul_respects (R.eqv_refl _) (R.eqv_symm (ℓh_eq N d)))) ?_
    exact R.eqv_trans (R.exp_respects (RE.eqv [xlog N, R.lnat d] (e1 := .mul (.const c) (.add (.var 0) (.neg (.var 1))))
      (e2 := .add (.mul (.const c) (.var 0)) (.neg (.mul (.const c) (.var 1)))) fun v => by qr2)) (R.exp_add _ _)
  refine R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _) e)) ?_
  exact RE.eqv [R.vonM (d + 1), R.exp (R.ofQ c * xlog N), R.rpowNeg (R.ofQ c) d]
    (e1 := .mul (.var 0) (.mul (.const (mq (16 * (W + 6)) * invSucc T)) (.mul (.var 1) (.var 2))))
    (e2 := .mul (.mul (.const (mq (16 * (W + 6)) * invSucc T)) (.var 1)) (.mul (.var 0) (.var 2)))
    fun v => by qr2

theorem rs_congr_all' {f g : Nat → R} (h : ∀ d, R.Eqv (f d) (g d)) : ∀ K, R.Eqv (rs f K) (rs g K)
  | 0 => h 0
  | K + 1 => R.add_respects (rs_congr_all' h K) (h _)

theorem errsum1_bd (j N T W K : Nat) : R.Le (rs (errT1 N (cj j) T W) K) (pB1 N (cj j) T W * R.ofQ (SB j)) :=
  R.le_trans (R.le_of_eqv (R.eqv_trans (rs_congr_all' (fun d => errT1_eq N (cj j) T W d) K)
    (rs_cmul (pB1 N (cj j) T W) (fun d => R.vonM (d + 1) * R.rpowNeg (R.ofQ (cj j)) d) K)))
    (R.mul_le_mul_left' (pB1_nonneg _ _ _ _) (lam_sum_bd j K))

theorem mh_main (N : Nat) : R.Eqv (rs (fun d => R.vonM (d + 1) * R.ofQ (mh N d)) N) (psiN N) := by
  unfold psiN
  refine rs_congr_le N fun d hd => ?_
  have hm : mh N d = 1 := by unfold mh; rw [if_pos hd]
  rw [hm]
  exact RE.eqv [R.vonM (d + 1)] (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0) fun v => by qr2

theorem mh_tail (N d : Nat) (h : N < d) : R.Eqv (R.vonM (d + 1) * R.ofQ (mh N d)) (R.ofQ 0) := by
  have hm : mh N d = 0 := by unfold mh; rw [if_neg (by omega)]
  rw [hm]
  exact RE.eqv [R.vonM (d + 1)] (e1 := .mul (.var 0) (.const 0)) (e2 := .const 0) fun v => by qr2

/-- **`ψ` through the Perron kernel `1/s`**: for `Φ` equal to `Σ Λ(n)n^{−s}` on `Re s = c = 1 + 1/(j+1)`,
`‖∫_{c−i(T+2)}^{c+i(T+2)} Φ(s) x^s/s ds − 2πi ψ(N+1)‖ ≤ 16(W+6)/(T+1) · x^c · S(j)`, `x = N + 3/2`. -/
theorem psi_perron1 (N j T W t : Nat) (hW : t * (2 * N + 4) ≤ W + 1) (ht : (T + 1) * (T + 1) ≤ 2 ^ t)
    (Φ : R → Cx) (hΦ : ∀ t, Eqv (Φ t) (Lam j (pz (cj j) T t) (hzj j T t))) {ω : Nat → Nat}
    (hI : UCI (fun t => Φ t * gfac1 N (cj j) T t) (pM T T) ω) :
    R.Le (norm (intI (fun t => Φ t * gfac1 N (cj j) T t) hI (pI_ha T) (pI_hb T) + -(c2pi * ofR (psiN N))))
      (pB1 N (cj j) T W * R.ofQ (SB j)) := by
  have hc := cj_gt j
  have hc2 := cj_le2 j
  refine le_of_small_R (C := R.ofQ (mq 2) * pgB1 N (cj j) * R.ofQ (mq (2 * T + 4)) +
      R.ofQ (mq 2) * pgB1 N (cj j) * R.ofQ (mq (2 * T + 4)))
    (R.add_nonneg' (R.mul_nonneg (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (pgB1_nonneg _ _)) (R.ofQ_le (ofInt_nonneg _)))
      (R.mul_nonneg (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (pgB1_nonneg _ _)) (R.ofQ_le (ofInt_nonneg _)))) fun k => ?_
  obtain ⟨K, hK⟩ : ∃ K, K = N + dμ (2 * (8 * j + 8)) (2 * j + 1) k := ⟨_, rfl⟩
  obtain ⟨ωJ, hJ⟩ := JK1_uci N hc hc2 T K
  have b1 := JK1_bd N hc hc2 T W t hW ht K hJ
  have b2 := errsum1_bd j N T W K
  have eR : R.Eqv (rs (fun d => R.vonM (d + 1) * R.ofQ (mh N d)) K) (psiN N) := by
    rw [hK]; exact R.eqv_trans (rs_tail_zero (fun d h => mh_tail N d h) _) (mh_main N)
  have hD := uci_add hI (uci_neg hJ)
  have eD := intI_add hI (uci_neg hJ) hD (pI_ha T) (pI_hb T)
  have eN := intI_neg hJ (uci_neg hJ) (pI_ha T) (pI_hb T)
  have hsp : ∀ t, R.Le (norm (dsum (lamT (pz (cj j) T t)) K + -Lam j (pz (cj j) T t) (hzj j T t)))
      (R.ofQ (invSucc k + invSucc k)) := fun t =>
    (dSeq (lamT (pz (cj j) T t)) (2 * (8 * j + 8)) (2 * j + 1) (lamT_bound (hzj j T t))).lim_spec k K
      (by rw [hK]; exact Nat.le_add_left _ _)
  have pw : ∀ t, R.Le (R.abs t) (R.ofQ (mq (pM T T))) →
      R.Le (norm (Φ t * gfac1 N (cj j) T t + -JK1 N (cj j) T K t)) (R.ofQ (invSucc k + invSucc k) * pgB1 N (cj j)) := by
    intro t _
    have e1 : Eqv (Φ t * gfac1 N (cj j) T t + -JK1 N (cj j) T K t)
        ((Φ t + -dsum (lamT (pz (cj j) T t)) K) * gfac1 N (cj j) T t) :=
      eqv_trans (add_respects (eqv_refl _) (neg_respects (eqv_symm (dsum_g1 N (cj j) T t K)))) (subm_alg _ _ _)
    have e2 : R.Le (norm (Φ t + -dsum (lamT (pz (cj j) T t)) K)) (R.ofQ (invSucc k + invSucc k)) :=
      R.le_of_eqv_of_le (R.eqv_trans (norm_respects (add_respects (hΦ t) (eqv_refl _)))
        (norm_sub_comm _ _)) (hsp t)
    exact R.le_of_eqv_of_le (norm_respects e1) (R.le_trans (norm_mul_le _ _)
      (rmul_le2 e2 (gfac1_bd N hc T t) (R.ofQ_le (Q.add_nonneg (invSucc_nonneg k) (invSucc_nonneg k))) (norm_nonneg _)))
  have b3 := intI_bound_R hD (pI_ha T) (pI_hb T) (R.mul_nonneg (R.ofQ_le (Q.add_nonneg (invSucc_nonneg k)
    (invSucc_nonneg k))) (pgB1_nonneg _ _)) pw
  have Wy := R.ofQ_le (wA_y T)
  have e0 := R.mul_nonneg (R.ofQ_le (Q.add_nonneg (invSucc_nonneg k) (invSucc_nonneg k))) (pgB1_nonneg N (cj j))
  have b3' : R.Le (norm (intI (fun t => Φ t * gfac1 N (cj j) T t) hI (pI_ha T) (pI_hb T) +
      -intI (JK1 N (cj j) T K) hJ (pI_ha T) (pI_hb T)))
      (R.ofQ (invSucc k + invSucc k) * pgB1 N (cj j) * R.ofQ (mq (2 * T + 4)) +
        R.ofQ (invSucc k + invSucc k) * pgB1 N (cj j) * R.ofQ (mq (2 * T + 4))) :=
    R.le_of_eqv_of_le (norm_respects (eqv_symm (eqv_trans eD (add_respects (eqv_refl _) eN))))
      (R.le_trans b3 (R.add_le_add (R.mul_le_mul_left' e0 Wy) (R.mul_le_mul_left' e0 Wy)))
  have fin := fin_gen eR b3' (R.le_trans b1 b2)
  refine R.le_trans fin (R.add_le_add (R.le_refl _) (R.le_of_eqv ?_))
  exact RE.eqv [pgB1 N (cj j)]
    (e1 := .add (.mul (.mul (.const (invSucc k + invSucc k)) (.var 0)) (.const (mq (2 * T + 4))))
      (.mul (.mul (.const (invSucc k + invSucc k)) (.var 0)) (.const (mq (2 * T + 4)))))
    (e2 := .mul (.add (.mul (.mul (.const (mq 2)) (.var 0)) (.const (mq (2 * T + 4))))
      (.mul (.mul (.const (mq 2)) (.var 0)) (.const (mq (2 * T + 4))))) (.const (invSucc k))) fun v => by qrp

end Cx

end TDLean.Constructive
