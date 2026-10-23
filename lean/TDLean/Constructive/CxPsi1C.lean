/-
  TDLean.Constructive.CxPsi1C -- **W299c: the `ψ₁` identity**.

  For `X = N+1`, `c = 1 + 1/(j+1)` and any `Φ` equal to `L(s) = −ζ'/ζ(s) = Σ Λ(n) n^{−s}` along the vertical
  segment `s = c + it`, `|t| ≤ T+2`:
  **`‖∫ Φ(s) X^{s+1}/(s(s+1)) i dt − 2πi ψ₁(X)‖ ≤ (128/(T+2)) · X · X^c · S(j)`** (`Cx.psi1_perron`),
  with `ψ₁(X) = Σ_{n ≤ X} Λ(n)(X − n)` (`Cx.psi1`, written `Σ_{d ≤ N} Λ(d+1)(N+1)·(N−d)/(N+1)`) and
  `S(j) = 2(8j+8)(2j+3) ≥ Σ Λ(n) n^{−c}`.
  The series is integrated term by term (`Cx.JK_bd`, `Cx.lam_sum_bd`) and the tail is controlled by the
  rate of convergence of `L` (`lim_spec`), uniformly on the segment.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxPsi1B

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- `c = 1 + 1/(j+1)`. -/
abbrev cj (j : Nat) : Q := 1 + invSucc j

theorem cj_gt (j : Nat) : Q.Lt 1 (cj j) := by
  unfold Q.Lt cj invSucc; simp only [add_num, add_den, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl]; push_cast; omega

theorem cj_le2 (j : Nat) : Q.Le (cj j) 2 := by
  unfold Q.Le cj invSucc; simp only [add_num, add_den, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl]; push_cast; omega

theorem hzj (j T : Nat) (t : R) : ZHalf j (pz (cj j) T t) :=
  R.le_of_eqv (RE.eqv [] (e1 := .add (.const 1) (.const (invSucc j))) (e2 := .const (1 + invSucc j))
    fun _ => Q.eqv_refl _)

/-- **`ψ₁(N+1) = Σ_{n ≤ N+1} Λ(n)(N+1−n)`**. -/
def psi1 (N : Nat) : R := rs (fun d => wt N d * R.ofQ (mt N d)) N

theorem rs_tail_zero {f : Nat → R} {N : Nat} (h : ∀ d, N < d → R.Eqv (f d) (R.ofQ 0)) :
    ∀ m, R.Eqv (rs f (N + m)) (rs f N)
  | 0 => R.eqv_refl _
  | m + 1 => R.eqv_trans (R.add_respects (rs_tail_zero h m) (h (N + m + 1) (by omega)))
      (RE.eqv [rs f N] (e1 := .add (.var 0) (.const 0)) (e2 := .var 0) fun v => by qr2)

theorem mt_tail (N d : Nat) (h : N < d) : R.Eqv (wt N d * R.ofQ (mt N d)) (R.ofQ 0) := by
  rw [mt_zero (by omega)]
  exact RE.eqv [wt N d] (e1 := .mul (.var 0) (.const 0)) (e2 := .const 0) fun v => by qr2

/-- The constant `A · X · X^c`. -/
abbrev pB (N : Nat) (c : Q) (T : Nat) : R :=
  R.ofQ (mq 128 * invSucc (T + 1)) * (R.ofQ (mq (N + 1)) * R.exp (R.ofQ c * R.lnat N))

theorem pB_nonneg (N : Nat) (c : Q) (T : Nat) : R.Le (R.ofQ 0) (pB N c T) :=
  R.mul_nonneg (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _)))
    (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.exp_nonneg _))

theorem errT_eq (N : Nat) (c : Q) (T d : Nat) :
    R.Eqv (errT N c T d) (pB N c T * (R.vonM (d + 1) * R.rpowNeg (R.ofQ c) d)) := by
  have e : R.Eqv (R.exp (R.ofQ c * ℓd N d)) (R.exp (R.ofQ c * R.lnat N) * R.rpowNeg (R.ofQ c) d) := by
    unfold ℓd R.rpowNeg
    exact R.eqv_trans (R.exp_respects (RE.eqv [R.lnat N, R.lnat d] (e1 := .mul (.const c) (.add (.var 0) (.neg (.var 1))))
      (e2 := .add (.mul (.const c) (.var 0)) (.neg (.mul (.const c) (.var 1)))) fun v => by qr2)) (R.exp_add _ _)
  refine R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _) e)) ?_
  exact RE.eqv [R.vonM (d + 1), R.exp (R.ofQ c * R.lnat N), R.rpowNeg (R.ofQ c) d]
    (e1 := .mul (.mul (.var 0) (.const (mq (N + 1)))) (.mul (.const (mq 128 * invSucc (T + 1))) (.mul (.var 1) (.var 2))))
    (e2 := .mul (.mul (.const (mq 128 * invSucc (T + 1))) (.mul (.const (mq (N + 1))) (.var 1))) (.mul (.var 0) (.var 2)))
    fun v => by qr2

/-- `S(j) = 2(8j+8)(2j+3)`. -/
abbrev SB (j : Nat) : Q := mq (2 * (8 * j + 8)) * (1 + mq (2 * j + 1 + 1))

theorem errsum_bd (j N T K : Nat) : R.Le (rs (errT N (cj j) T) K) (pB N (cj j) T * R.ofQ (SB j)) :=
  R.le_trans (R.le_of_eqv (R.eqv_trans (rs_congr_all (fun d => errT_eq N (cj j) T d) K)
    (rs_cmul (pB N (cj j) T) (fun d => R.vonM (d + 1) * R.rpowNeg (R.ofQ (cj j)) d) K)))
    (R.mul_le_mul_left' (pB_nonneg _ _ _) (lam_sum_bd j K))
where
  rs_congr_all {f g : Nat → R} (h : ∀ d, R.Eqv (f d) (g d)) : ∀ K, R.Eqv (rs f K) (rs g K)
    | 0 => h 0
    | K + 1 => R.add_respects (rs_congr_all h K) (h _)

theorem le_of_small_R {X Y C : R} (hC : R.Le (R.ofQ 0) C) (h : ∀ n, R.Le X (Y + C * R.ofQ (invSucc n))) :
    R.Le X Y :=
  R.le_of_le_add_small (c := R.bound C) fun n => R.le_trans (h n) (R.add_le_add (R.le_refl _)
    (R.le_trans (R.mul_le_mul_nonneg (R.le_trans (R.le_abs_self' _) (R.abs_le_bound C)) (R.ofQ_le (invSucc_nonneg n)))
      (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq (R.bound C))) (.const (invSucc n)))
        (e2 := .const (ofInt ((R.bound C : Nat) : Int) * invSucc n)) fun _ => Q.eqv_refl _))))

theorem subm_alg (a b g : Cx) : Eqv (a * g + -(b * g)) ((a + -b) * g) :=
  ⟨RE.eqv [a.re, a.im, b.re, b.im, g.re, g.im]
    (e1 := (.add (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.neg (.add (.mul
      (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))))))
    (e2 := (.add (.mul (.add (.var 0) (.neg (.var 2))) (.var 4)) (.neg (.mul (.add (.var 1) (.neg
      (.var 3))) (.var 5)))))
    fun v => by qr2,
  RE.eqv [a.re, a.im, b.re, b.im, g.re, g.im]
    (e1 := (.add (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.neg (.add (.mul (.var
      2) (.var 5)) (.mul (.var 3) (.var 4))))))
    (e2 := (.add (.mul (.add (.var 0) (.neg (.var 2))) (.var 5)) (.mul (.add (.var 1) (.neg (.var
      3))) (.var 4))))
    fun v => by qr2⟩

theorem pchain_alg (P Q S : Cx) : Eqv ((P + -Q) + (Q + -S)) (P + -S) :=
  ⟨RE.eqv [P.re, P.im, Q.re, Q.im, S.re, S.im]
    (e1 := (.add (.add (.var 0) (.neg (.var 2))) (.add (.var 2) (.neg (.var 4)))))
    (e2 := (.add (.var 0) (.neg (.var 4))))
    fun v => by qr2,
  RE.eqv [P.re, P.im, Q.re, Q.im, S.re, S.im]
    (e1 := (.add (.add (.var 1) (.neg (.var 3))) (.add (.var 3) (.neg (.var 5)))))
    (e2 := (.add (.var 1) (.neg (.var 5))))
    fun v => by qr2⟩

/-- The bound of `g` on the line. -/
abbrev pgB (N : Nat) (c : Q) : R :=
  R.ofQ (mq (N + 1)) * (R.ofQ (mq 2) * R.exp (R.ofQ c * R.lnat N)) *
    (R.ofQ (mq 2 * Q.inv (mq 1) (mq_pos 1 (Nat.le_refl 1))) * R.ofQ (mq 2 * Q.inv (mq 2) (mq_pos 2 (by decide))))

theorem pgB_nonneg (N : Nat) (c : Q) : R.Le (R.ofQ 0) (pgB N c) :=
  R.mul_nonneg (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.exp_nonneg _)))
    (R.mul_nonneg (R.ofQ_le (by decide)) (R.ofQ_le (by decide)))

/-- The final combination, over abstract values. -/
theorem fin_gen {I J Cv : Cx} {u v Bn W e : R} (hu : R.Eqv u v)
    (h1 : R.Le (norm (I + -J)) (e * W + e * W)) (h2 : R.Le (norm (J + -(Cv * ofR u))) Bn) :
    R.Le (norm (I + -(Cv * ofR v))) (Bn + (e * W + e * W)) := by
  have hC : Eqv (Cv * ofR u) (Cv * ofR v) := mul_respects (eqv_refl _) ⟨hu, R.eqv_refl _⟩
  refine R.le_of_eqv_of_le (norm_respects (eqv_trans (add_respects (eqv_refl _) (neg_respects (eqv_symm hC)))
    (eqv_symm (pchain_alg I J (Cv * ofR u))))) (R.le_trans (norm_add_le _ _) ?_)
  exact R.le_trans (R.add_le_add h1 h2) (R.le_of_eqv (RE.eqv [e * W, Bn] (e1 := .add (.add (.var 0) (.var 0)) (.var 1))
    (e2 := .add (.var 1) (.add (.var 0) (.var 0))) fun v => by qr2))

/-- **The `ψ₁` identity through the Perron kernel.** -/
theorem psi1_perron (N j T : Nat) (Φ : R → Cx)
    (hΦ : ∀ t, Eqv (Φ t) (Lam j (pz (cj j) T t) (hzj j T t))) {ω : Nat → Nat}
    (hI : UCI (fun t => Φ t * gfac N (cj j) T t) (pM T T) ω) :
    R.Le (norm (intI (fun t => Φ t * gfac N (cj j) T t) hI (pI_ha T) (pI_hb T) + -(c2pi * ofR (psi1 N))))
      (pB N (cj j) T * R.ofQ (SB j)) := by
  have hc := cj_gt j
  have hc2 := cj_le2 j
  refine le_of_small_R (C := R.ofQ (mq 2) * pgB N (cj j) * R.ofQ (mq (2 * T + 4)) + R.ofQ (mq 2) * pgB N (cj j) * R.ofQ (mq (2 * T + 4)))
    (R.add_nonneg' (R.mul_nonneg (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (pgB_nonneg _ _)) (R.ofQ_le (ofInt_nonneg _)))
      (R.mul_nonneg (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (pgB_nonneg _ _)) (R.ofQ_le (ofInt_nonneg _)))) fun k => ?_
  obtain ⟨K, hK⟩ : ∃ K, K = N + dμ (2 * (8 * j + 8)) (2 * j + 1) k := ⟨_, rfl⟩
  obtain ⟨ωJ, hJ⟩ := JK_uci N hc hc2 T K
  have b1 := JK_bd N hc hc2 T K hJ
  have b2 := errsum_bd j N T K
  have eR : R.Eqv (rs (fun d => wt N d * R.ofQ (mt N d)) K) (psi1 N) := by
    rw [hK]; exact rs_tail_zero (fun d h => mt_tail N d h) _
  -- the interchange
  have hD := uci_add hI (uci_neg hJ)
  have eD := intI_add hI (uci_neg hJ) hD (pI_ha T) (pI_hb T)
  have eN := intI_neg hJ (uci_neg hJ) (pI_ha T) (pI_hb T)
  have hsp : ∀ t, R.Le (norm (dsum (lamT (pz (cj j) T t)) K + -Lam j (pz (cj j) T t) (hzj j T t)))
      (R.ofQ (invSucc k + invSucc k)) := fun t =>
    (dSeq (lamT (pz (cj j) T t)) (2 * (8 * j + 8)) (2 * j + 1) (lamT_bound (hzj j T t))).lim_spec k K
      (by rw [hK]; exact Nat.le_add_left _ _)
  have pw : ∀ t, R.Le (R.abs t) (R.ofQ (mq (pM T T))) →
      R.Le (norm (Φ t * gfac N (cj j) T t + -JK N (cj j) T K t)) (R.ofQ (invSucc k + invSucc k) * pgB N (cj j)) := by
    intro t _
    have e1 : Eqv (Φ t * gfac N (cj j) T t + -JK N (cj j) T K t)
        ((Φ t + -dsum (lamT (pz (cj j) T t)) K) * gfac N (cj j) T t) :=
      eqv_trans (add_respects (eqv_refl _) (neg_respects (eqv_symm (dsum_g N (cj j) T t K)))) (subm_alg _ _ _)
    have e2 : R.Le (norm (Φ t + -dsum (lamT (pz (cj j) T t)) K)) (R.ofQ (invSucc k + invSucc k)) :=
      R.le_of_eqv_of_le (R.eqv_trans (norm_respects (add_respects (hΦ t) (eqv_refl _)))
        (norm_sub_comm _ _)) (hsp t)
    exact R.le_of_eqv_of_le (norm_respects e1) (R.le_trans (norm_mul_le _ _)
      (rmul_le2 e2 (gfac_bd N hc T t) (R.ofQ_le (Q.add_nonneg (invSucc_nonneg k) (invSucc_nonneg k))) (norm_nonneg _)))
  have b3 := intI_bound_R hD (pI_ha T) (pI_hb T) (R.mul_nonneg (R.ofQ_le (Q.add_nonneg (invSucc_nonneg k)
    (invSucc_nonneg k))) (pgB_nonneg _ _)) pw
  have W := R.ofQ_le (wA_y T)
  have e0 := R.mul_nonneg (R.ofQ_le (Q.add_nonneg (invSucc_nonneg k) (invSucc_nonneg k))) (pgB_nonneg N (cj j))
  have b3' : R.Le (norm (intI (fun t => Φ t * gfac N (cj j) T t) hI (pI_ha T) (pI_hb T) +
      -intI (JK N (cj j) T K) hJ (pI_ha T) (pI_hb T)))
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
