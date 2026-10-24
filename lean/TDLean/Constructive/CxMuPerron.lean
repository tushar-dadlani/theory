/-
  TDLean.Constructive.CxMuPerron -- **W361: Perron's formula for `M₁(X) = Σ_{n ≤ X} μ(n)(X − n)`**.

  W299's `ψ₁` identity with `Λ` replaced by the signed coefficients `μ`: the weights `μ(d+1)(N+1)` may be negative,
  so each term's error carries `|w|` (`Cx.combo_genA`), and `|μ| ≤ 1` bounds the sum of errors by `Σ n^{−c}`
  (`Cx.rpow_sum`) instead of `Σ Λ(n) n^{−c}`:
  * **`Cx.mu1_perron`**: for `X = N+1`, `c = 1 + 1/(j+1)` and any `Φ` equal to `U(s) = Σ μ(n) n^{−s}` (`Cx.muSer`,
    `= 1/ζ(s)` by `Cx.zeta_muSer`) on `s = c + it`, `|t| ≤ T+2`:
    `‖∫ Φ(s) X^{s+1}/(s(s+1)) i dt − 2πi M₁(X)‖ ≤ (128/(T+2))·X·X^c·(j+2)`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxPsi1C
import TDLean.Constructive.CxMuSeries

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- The weight `μ(d+1)·(N+1)`. -/
abbrev wtM (N d : Nat) : R := R.ofQ (ofInt (TDLean.Factor.FactorGraph.muNat (d + 1))) * R.ofQ (mq (N + 1))

theorem abs_mu_le (d : Nat) : R.Le (R.abs (R.ofQ (ofInt (TDLean.Factor.FactorGraph.muNat (d + 1))))) (R.ofQ 1) :=
  R.le_of_eqv_of_le (R.eqv_symm (norm_ofR _)) (norm_cxInt_mu (d + 1))

theorem abs_wtM (N d : Nat) : R.Le (R.abs (wtM N d)) (R.ofQ (mq (N + 1))) :=
  R.le_trans (R.le_of_eqv (R.abs_mul_eqv _ _)) (R.le_trans (R.mul_le_mul_nonneg (abs_mu_le d) (R.abs_nonneg _))
    (R.le_of_eqv (R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.abs_of_nonneg (R.ofQ_le (ofInt_nonneg _))))
      (RE.eqv [] (e1 := .mul (.const 1) (.const (mq (N + 1)))) (e2 := .const (mq (N + 1))) fun v => by qr2))))

/-- `combo_gen` for a weight of either sign. -/
theorem combo_genA {A I C : Cx} {w m B : R} (e : Eqv A (ofR w * I))
    (b : R.Le (norm (I + -(C * ofR m))) B) : R.Le (norm (A + -(C * ofR (w * m)))) (R.abs w * B) :=
  R.le_of_eqv_of_le (norm_respects (eqv_trans (add_respects e (eqv_refl _)) (wsc_alg I C w m)))
    (R.le_of_eqv_of_le (norm_ofR_mul _ _) (R.mul_le_mul_left' (R.abs_nonneg _) b))

/-- `Σ_{d ≤ K} μ(d+1)(N+1) V(ℓ_d)`, as an integrand. -/
def JKM (N : Nat) (c : Q) (T K : Nat) (t : R) : Cx := dsum (fun d => ofR (wtM N d) * pI (ℓd N d) c T t) K

theorem JKM_uci (N : Nat) {c : Q} (hc : Q.Lt 1 c) (hc2 : Q.Le c 2) (T : Nat) :
    ∀ K, ∃ ω, UCI (JKM N c T K) (pM T T) ω
  | 0 => by
    obtain ⟨ω, h⟩ := pI_uci (ℓd N 0) hc hc2 T
    exact ⟨_, puci_cmul (ofR (wtM N 0)) h⟩
  | K + 1 => by
    obtain ⟨ω1, h1⟩ := JKM_uci N hc hc2 T K
    obtain ⟨ω2, h2⟩ := pI_uci (ℓd N (K + 1)) hc hc2 T
    exact ⟨_, uci_add h1 (puci_cmul (ofR (wtM N (K + 1))) h2)⟩

/-- The error of one term: `|μ(d+1)|(N+1) · 128 e^{cℓ_d}/(T+2)`. -/
abbrev errTM (N : Nat) (c : Q) (T d : Nat) : R :=
  R.abs (wtM N d) * (R.ofQ (mq 128 * invSucc (T + 1)) * R.exp (R.ofQ c * ℓd N d))

theorem one_termM (N d : Nat) {c : Q} (hc : Q.Lt 1 c) (hc2 : Q.Le c 2) (T : Nat) {ω : Nat → Nat}
    (hg : UCI (fun t => ofR (wtM N d) * pI (ℓd N d) c T t) (pM T T) ω) :
    R.Le (norm (intI (fun t => ofR (wtM N d) * pI (ℓd N d) c T t) hg (pI_ha T) (pI_hb T) +
      -(c2pi * ofR (wtM N d * R.ofQ (mt N d))))) (errTM N c T d) := by
  obtain ⟨ω0, h0⟩ := pI_uci (ℓd N d) hc hc2 T
  exact combo_genA (intI_cmul (ofR (wtM N d)) h0 hg (pI_ha T) (pI_hb T)) (term_bd N d hc hc2 T h0)

/-- **The partial sums through the Perron kernel.** -/
theorem JKM_bd (N : Nat) {c : Q} (hc : Q.Lt 1 c) (hc2 : Q.Le c 2) (T : Nat) :
    ∀ K {ω : Nat → Nat} (hg : UCI (JKM N c T K) (pM T T) ω),
    R.Le (norm (intI (JKM N c T K) hg (pI_ha T) (pI_hb T) + -(c2pi * ofR (rs (fun d => wtM N d * R.ofQ (mt N d)) K))))
      (rs (errTM N c T) K)
  | 0, _, hg => one_termM N 0 hc hc2 T hg
  | K + 1, _, hg => by
    obtain ⟨ω1, h1⟩ := JKM_uci N hc hc2 T K
    obtain ⟨ω2, h2⟩ := pI_uci (ℓd N (K + 1)) hc hc2 T
    have h3 := puci_cmul (ofR (wtM N (K + 1))) h2
    have hg' : UCI (fun t => JKM N c T K t + ofR (wtM N (K + 1)) * pI (ℓd N (K + 1)) c T t) (pM T T) _ := hg
    have e := intI_add h1 h3 hg' (pI_ha T) (pI_hb T)
    exact step_gen e (JKM_bd N hc hc2 T K h1) (one_termM N (K + 1) hc hc2 T h3)

/-- **The `d`-th term**: `μ(d+1)(d+1)^{−s} g(s) = μ(d+1) X e^{sℓ_d}/(s(s+1)) i`. -/
theorem muT_g (N : Nat) (c : Q) (T d : Nat) (t : R) :
    Eqv (muT (pz c T t) d * gfac N c T t) (ofR (wtM N d) * pI (ℓd N d) c T t) := by
  unfold muT cxInt gfac pI
  exact eqv_trans (prearr_alg _ _ _ _ _ _) (mul_respects (ofR_mulR _ _)
    (mul_respects (mul_respects (npow_ePow _ N d) (eqv_refl _)) (eqv_refl _)))

theorem dsumM_g (N : Nat) (c : Q) (T : Nat) (t : R) :
    ∀ K, Eqv (dsum (muT (pz c T t)) K * gfac N c T t) (JKM N c T K t)
  | 0 => muT_g N c T 0 t
  | K + 1 => eqv_trans (prdist_alg _ _ _) (add_respects (dsumM_g N c T t K) (muT_g N c T (K + 1) t))

/-- **`M₁(N+1) = Σ_{n ≤ N+1} μ(n)(N+1−n)`**. -/
def mert1 (N : Nat) : R := rs (fun d => wtM N d * R.ofQ (mt N d)) N

theorem mt_tailM (N d : Nat) (h : N < d) : R.Eqv (wtM N d * R.ofQ (mt N d)) (R.ofQ 0) := by
  rw [mt_zero (by omega)]
  exact RE.eqv [wtM N d] (e1 := .mul (.var 0) (.const 0)) (e2 := .const 0) fun v => by qr2

theorem errTM_le (N : Nat) (c : Q) (T d : Nat) :
    R.Le (errTM N c T d) (pB N c T * R.rpowNeg (R.ofQ c) d) := by
  have e : R.Eqv (R.exp (R.ofQ c * ℓd N d)) (R.exp (R.ofQ c * R.lnat N) * R.rpowNeg (R.ofQ c) d) := by
    unfold ℓd R.rpowNeg
    exact R.eqv_trans (R.exp_respects (RE.eqv [R.lnat N, R.lnat d] (e1 := .mul (.const c) (.add (.var 0) (.neg (.var 1))))
      (e2 := .add (.mul (.const c) (.var 0)) (.neg (.mul (.const c) (.var 1)))) fun v => by qr2)) (R.exp_add _ _)
  have h0 : R.Le (R.ofQ 0) (R.ofQ (mq 128 * invSucc (T + 1)) * R.exp (R.ofQ c * ℓd N d)) :=
    R.mul_nonneg (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _))) (R.exp_nonneg _)
  refine R.le_trans (R.mul_le_mul_nonneg (abs_wtM N d) h0) (R.le_of_eqv ?_)
  refine R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _) e)) ?_
  exact RE.eqv [R.exp (R.ofQ c * R.lnat N), R.rpowNeg (R.ofQ c) d]
    (e1 := .mul (.const (mq (N + 1))) (.mul (.const (mq 128 * invSucc (T + 1))) (.mul (.var 0) (.var 1))))
    (e2 := .mul (.mul (.const (mq 128 * invSucc (T + 1))) (.mul (.const (mq (N + 1))) (.var 0))) (.var 1))
    fun v => by qr2

/-- `S_μ(j) = j + 2 ≥ Σ n^{−c}`. -/
abbrev SBM (j : Nat) : Q := 1 + mq (j + 1)

theorem rpow_cj (j d : Nat) : R.Eqv (R.rpowNeg (R.ofQ (cj j)) d) (R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j)) d) :=
  R.exp_respects (R.neg_respects (R.mul_respects (RE.eqv [] (e1 := .const (1 + invSucc j))
    (e2 := .add (.const 1) (.const (invSucc j))) fun _ => Q.eqv_refl _) (R.eqv_refl _)))

theorem errsumM_bd (j N T K : Nat) : R.Le (rs (errTM N (cj j) T) K) (pB N (cj j) T * R.ofQ (SBM j)) := by
  refine R.le_trans (rs_mono (fun d => errTM_le N (cj j) T d) K) (R.le_trans (R.le_of_eqv
    (rs_cmul (pB N (cj j) T) (fun d => R.rpowNeg (R.ofQ (cj j)) d) K)) (R.mul_le_mul_left' (pB_nonneg _ _ _) ?_))
  have h2 := rpow_sum j K
  refine R.le_trans (rs_mono (fun d => R.le_of_eqv (rpow_cj j d)) K) (R.le_trans ?_ h2)
  exact R.le_trans (R.le_of_eqv (RE.eqv [rs (R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j))) K]
    (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by qr2)) (R.add_le_add (R.le_refl _)
      (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.rpow_nonneg _ _)))

set_option maxHeartbeats 1000000 in
/-- **Perron's formula for `M₁`.** -/
theorem mu1_perron (N j T : Nat) (Φ : R → Cx)
    (hΦ : ∀ t, Eqv (Φ t) (muSer j (pz (cj j) T t) (hzj j T t))) {ω : Nat → Nat}
    (hI : UCI (fun t => Φ t * gfac N (cj j) T t) (pM T T) ω) :
    R.Le (norm (intI (fun t => Φ t * gfac N (cj j) T t) hI (pI_ha T) (pI_hb T) + -(c2pi * ofR (mert1 N))))
      (pB N (cj j) T * R.ofQ (SBM j)) := by
  have hc := cj_gt j
  have hc2 := cj_le2 j
  refine le_of_small_R (C := R.ofQ (mq 2) * pgB N (cj j) * R.ofQ (mq (2 * T + 4)) + R.ofQ (mq 2) * pgB N (cj j) * R.ofQ (mq (2 * T + 4)))
    (R.add_nonneg' (R.mul_nonneg (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (pgB_nonneg _ _)) (R.ofQ_le (ofInt_nonneg _)))
      (R.mul_nonneg (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (pgB_nonneg _ _)) (R.ofQ_le (ofInt_nonneg _)))) fun k => ?_
  obtain ⟨K, hK⟩ : ∃ K, K = N + dμ 2 j k := ⟨_, rfl⟩
  obtain ⟨ωJ, hJ⟩ := JKM_uci N hc hc2 T K
  have b1 := JKM_bd N hc hc2 T K hJ
  have b2 := errsumM_bd j N T K
  have eR : R.Eqv (rs (fun d => wtM N d * R.ofQ (mt N d)) K) (mert1 N) := by
    rw [hK]; exact rs_tail_zero (fun d h => mt_tailM N d h) _
  -- the interchange
  have hD := uci_add hI (uci_neg hJ)
  have eD := intI_add hI (uci_neg hJ) hD (pI_ha T) (pI_hb T)
  have eN := intI_neg hJ (uci_neg hJ) (pI_ha T) (pI_hb T)
  have hsp : ∀ t, R.Le (norm (dsum (muT (pz (cj j) T t)) K + -muSer j (pz (cj j) T t) (hzj j T t)))
      (R.ofQ (invSucc k + invSucc k)) := fun t =>
    dLim_spec (muT_dbound (hzj j T t)) k K (by rw [hK]; exact Nat.le_add_left _ _)
  have pw : ∀ t, R.Le (R.abs t) (R.ofQ (mq (pM T T))) →
      R.Le (norm (Φ t * gfac N (cj j) T t + -JKM N (cj j) T K t)) (R.ofQ (invSucc k + invSucc k) * pgB N (cj j)) := by
    intro t _
    have e1 : Eqv (Φ t * gfac N (cj j) T t + -JKM N (cj j) T K t)
        ((Φ t + -dsum (muT (pz (cj j) T t)) K) * gfac N (cj j) T t) :=
      eqv_trans (add_respects (eqv_refl _) (neg_respects (eqv_symm (dsumM_g N (cj j) T t K)))) (subm_alg _ _ _)
    have e2 : R.Le (norm (Φ t + -dsum (muT (pz (cj j) T t)) K)) (R.ofQ (invSucc k + invSucc k)) :=
      R.le_of_eqv_of_le (R.eqv_trans (norm_respects (add_respects (hΦ t) (eqv_refl _)))
        (norm_sub_comm _ _)) (hsp t)
    exact R.le_of_eqv_of_le (norm_respects e1) (R.le_trans (norm_mul_le _ _)
      (rmul_le2 e2 (gfac_bd N hc T t) (R.ofQ_le (Q.add_nonneg (invSucc_nonneg k) (invSucc_nonneg k))) (norm_nonneg _)))
  have b3 := intI_bound_R hD (pI_ha T) (pI_hb T) (R.mul_nonneg (R.ofQ_le (Q.add_nonneg (invSucc_nonneg k)
    (invSucc_nonneg k))) (pgB_nonneg _ _)) pw
  have W := R.ofQ_le (wA_y T)
  have e0 := R.mul_nonneg (R.ofQ_le (Q.add_nonneg (invSucc_nonneg k) (invSucc_nonneg k))) (pgB_nonneg N (cj j))
  have b3' : R.Le (norm (intI (fun t => Φ t * gfac N (cj j) T t) hI (pI_ha T) (pI_hb T) +
      -intI (JKM N (cj j) T K) hJ (pI_ha T) (pI_hb T)))
      (R.ofQ (invSucc k + invSucc k) * pgB N (cj j) * R.ofQ (mq (2 * T + 4)) +
        R.ofQ (invSucc k + invSucc k) * pgB N (cj j) * R.ofQ (mq (2 * T + 4))) :=
    R.le_of_eqv_of_le (norm_respects (eqv_symm (eqv_trans eD (add_respects (eqv_refl _) eN))))
      (R.le_trans b3 (R.add_le_add (R.mul_le_mul_left' e0 W) (R.mul_le_mul_left' e0 W)))
  have fin := fin_gen eR b3' (R.le_trans b1 b2)
  refine R.le_trans fin (R.add_le_add (R.le_refl _) (R.le_of_eqv ?_))
  exact RE.eqv [pgB N (cj j)]
    (e1 := .add (.mul (.mul (.const (invSucc k + invSucc k)) (.var 0)) (.const (mq (2 * T + 4))))
      (.mul (.mul (.const (invSucc k + invSucc k)) (.var 0)) (.const (mq (2 * T + 4)))))
    (e2 := .mul (.add (.mul (.mul (.const (mq 2)) (.var 0)) (.const (mq (2 * T + 4))))
      (.mul (.mul (.const (mq 2)) (.var 0)) (.const (mq (2 * T + 4))))) (.const (invSucc k))) fun v => by qrp

end Cx

end TDLean.Constructive
