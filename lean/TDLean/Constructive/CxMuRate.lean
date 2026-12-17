/-
  TDLean.Constructive.CxMuRate -- **W363: `M(X) = O(X² E(T,j)/H + H)`, the Mertens function with an explicit error**.

  * `Cx.UB_le_QB`: `U_B(T) ≤ Q_B(T)`, so every side of the `M₁` contour is bounded by the corresponding `ψ₁` side;
  * `Cx.mu1_param`, **`Cx.mu1_rate`**: **`|M₁(X)| ≤ X² E(T, j)`**, the very same factor as `|ψ₁(X) − X²/2|` (W303);
  * `Cx.m1_succ`, `Cx.m1_diff`: `M₁(X+1) = M₁(X) + M(X)` and, since `|M(X+i) − M(X)| ≤ i`,
    `|M₁(X+H) − M₁(X) − H·M(X)| ≤ H²/2`;
  * **`Cx.mu_rate`**: **`|M(X)| ≤ (H²/2 + 3(X+H)² E)/H`** with the constants of `Cx.psi_rate`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxMuContour
import TDLean.Constructive.CxPsiDiff
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ### `M₁` with the `ψ₁` error -/

theorem UB_le_QB (T : Nat) : UB T ≤ QB T := by
  have h1 : T + 5 ≤ (T + 5) * zD (zaT T) := Nat.le_mul_of_pos_right _ (zD_pos _)
  have h2 : (T + 5) * zD (zaT T) ≤ (T + 5) * zD (zaT T) * (12 * (zmT T + 1)) := Nat.le_mul_of_pos_right _ (by omega)
  exact Nat.mul_le_mul_right _ (Nat.le_trans (Nat.le_trans h1 h2) (Nat.le_add_right _ _))

theorem mq_le_add_nn (q : Nat) {x : Q} (hx : Q.Le 0 x) : R.Le (R.ofQ (mq q)) (R.ofQ (mq q) + R.ofQ x) :=
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (mq q)) (e2 := .add (.const (mq q)) (.const 0)) fun v => by qr2))
    (R.add_le_add (R.le_refl _) (R.ofQ_le hx))

theorem ehU_le_ehB (N T j : Nat) : R.Le (ehU N T j) (ehB N T j) :=
  R.mul_le_mul_nonneg (R.le_trans (mq_cast_le (UB_le_QB T)) (mq_le_add_nn (QB T) (tw_nonneg T)))
    (gzB_nonneg N _ (R.mul_nonneg (R.ofQ_le (tw_nonneg T)) (R.ofQ_le (tw_nonneg T))))

theorem evU_le_evB (N T j : Nat) : R.Le (evU N T) (evB N T j) :=
  R.mul_le_mul_nonneg (R.le_trans (mq_cast_le (UB_le_QB T)) (mq_le_add_nn (QB T) (ofInt_nonneg _)))
    (gzB_nonneg N _ (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.ofQ_le (ofInt_nonneg _))))

theorem SBM_le (j : Nat) : Q.Le (SBM j) (SB j) := by
  unfold SBM SB Q.Le mq ofInt; simp only [add_num, add_den, mul_num, mul_den,
    show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast
  have h : (0 : Int) ≤ (j : Int) * j := Int.mul_nonneg (by omega) (by omega)
  revert h; iring_nf; intro h; omega

theorem tot_mono {P P' E E' V V' : R} {m : Q} (hm : Q.Le 0 m) (hP : R.Le P P') (hE : R.Le E E') (hV : R.Le V V') :
    R.Le (P + ((E * R.ofQ (mq 2) + E * R.ofQ (mq 2)) + (E * R.ofQ (mq 2) + E * R.ofQ (mq 2)) +
        (V * R.ofQ m + V * R.ofQ m)))
      (P' + ((E' * R.ofQ (mq 2) + E' * R.ofQ (mq 2)) + (E' * R.ofQ (mq 2) + E' * R.ofQ (mq 2)) +
        (V' * R.ofQ m + V' * R.ofQ m))) := by
  have h2 := R.mul_le_mul_nonneg hE (R.ofQ_le (ofInt_nonneg 2))
  have hm' := R.mul_le_mul_nonneg hV (R.ofQ_le hm)
  exact R.add_le_add hP (R.add_le_add (R.add_le_add (R.add_le_add h2 h2) (R.add_le_add h2 h2)) (R.add_le_add hm' hm'))

theorem c2pi_sub0 (x : R) : Eqv (c2pi * ofR x + -ofR (R.ofQ 0)) (c2pi * ofR x) :=
  eqv_trans (add_respects (eqv_refl _) neg_zero_eqv) (eqv_symm (add_zero' _))

/-- **`|M₁(X)| ≤ X² E(T, j)`** (`X = N + 1`), under the hypotheses of `Cx.psi1_param`. -/
theorem mu1_param {N j T : Nat} (hj : R.Le (R.lnat N) (R.ofQ (mq (j + 1))))
    (hL : R.Le (R.ofQ (mq (6 * (zdT T).den)) * R.lnat (T + 1)) (R.lnat N)) :
    R.Le (R.abs (mert1 N)) (R.ofQ (mq (N + 1) * mq (N + 1) * Ebd T j)) := by
  have b := R.le_of_eqv_of_le (norm_respects (eqv_symm (c2pi_sub0 _))) (mu1_bound N j T)
  have mo := tot_mono (ofInt_nonneg (2 * T + 4))
    (R.mul_le_mul_left' (pB_nonneg N (cj j) T) (R.ofQ_le (SBM_le j))) (ehU_le_ehB N T j) (evU_le_evB N T j)
  have t := tot_le (ofInt_nonneg (2 * T + 4)) (pB_le T hj) (ehB_le T hj) (evB_le (j := j) hL)
  exact quarter_le (R.le_trans (c2pi_norm_ge _) (R.le_trans b (R.le_trans mo
    (R.le_of_le_of_eqv t (R.ofQ_eqv (prate_q (N + 1) eN1 (QB T) (pE1 T j) j T))))))

/-- **`M₁(X) = O(X² ((j+1)² + (m+1)¹⁹)/T)`**, constants as in `Cx.psi1_rate`. -/
theorem mu1_rate {N j m T : Nat} (hT : T + 8 ≤ 2 ^ m) (hj : R.Le (R.lnat N) (R.ofQ (mq (j + 1))))
    (hL : R.Le (R.ofQ (mq (6 * gKd * (m + 1) ^ 10))) (R.lnat N)) :
    R.Le (R.abs (mert1 N))
      (R.ofQ (mq (N + 1) * mq (N + 1) *
        EbdG eN1 ((T + 5) * gKq * (m + 1) ^ 19) (4 * gKd * (m + 1) ^ 9 + j + 4) j T)) := by
  have hXX : Q.Le 0 (mq (N + 1) * mq (N + 1)) := Q.mul_nonneg (ofInt_nonneg _) (ofInt_nonneg _)
  exact R.le_trans (mu1_param hj (hL_of_m hT hL)) (R.ofQ_le (Q.mul_le_mul hXX (Q.le_refl _) (EbdG_nonneg _ _ _ _ _)
    (EbdG_mono eN1 j T (QB_le_m hT) (pE1_le_m j hT))))

theorem mu1_at {P Bt Tp j m T : Nat} (hT : T + 8 ≤ 2 ^ m) (hPB : Bt ≤ P) (hPT : P ≤ Tp)
    (hj : R.Le (R.lnat Tp) (R.ofQ (mq (j + 1)))) (hL : R.Le (R.ofQ (mq (6 * gKd * (m + 1) ^ 10))) (R.lnat Bt)) :
    R.Le (R.abs (mert1 P))
      (R.ofQ (mq (Tp + 1) * mq (Tp + 1) *
        EbdG eN1 ((T + 5) * gKq * (m + 1) ^ 19) (4 * gKd * (m + 1) ^ 9 + j + 4) j T)) := by
  have hX : Q.Le (mq (P + 1) * mq (P + 1)) (mq (Tp + 1) * mq (Tp + 1)) :=
    Q.mul_le_mul (ofInt_nonneg _) (mq_le_of (by omega)) (ofInt_nonneg _) (mq_le_of (by omega))
  exact R.le_trans (mu1_rate hT (R.le_trans (R.lnat_le hPT) hj) (R.le_trans hL (R.lnat_le hPB)))
    (R.ofQ_le (Q.mul_le_mul (Q.mul_nonneg (ofInt_nonneg _) (ofInt_nonneg _)) hX (EbdG_nonneg _ _ _ _ _) (Q.le_refl _)))

/-! ### From `M₁` to `M` -/

/-- `μ(d)` as a real. -/
abbrev μr (d : Nat) : R := R.ofQ (ofInt (TDLean.Factor.FactorGraph.muNat d))

/-- **`M(N+1) = Σ_{d ≤ N} μ(d+1)`**. -/
def mertN (N : Nat) : R := rs (fun d => μr (d + 1)) N

/-- `M₁(N+1) = Σ_{d ≤ N} μ(d+1)(N − d)`. -/
def m1 (N : Nat) : R := rs (fun d => μr (d + 1) * R.ofQ (mq (N - d))) N

theorem mert1_eq (N : Nat) : R.Eqv (mert1 N) (m1 N) := by
  unfold mert1 m1
  refine rs_congr_le N fun d hd => ?_
  refine R.eqv_trans ?_ (R.mul_respects (R.eqv_refl _) (R.ofQ_eqv (mt_mul hd)))
  exact RE.eqv [μr (d + 1)] (e1 := .mul (.mul (.var 0) (.const (mq (N + 1)))) (.const (mt N d)))
    (e2 := .mul (.var 0) (.const (mq (N + 1) * mt N d))) fun v => by qr2

theorem m1_succ (N : Nat) : R.Eqv (m1 (N + 1)) (m1 N + mertN N) := by
  have hz : R.Eqv (μr (N + 1 + 1) * R.ofQ (mq (N + 1 - (N + 1)))) (R.ofQ 0) := by
    rw [Nat.sub_self]
    exact RE.eqv [μr (N + 1 + 1)] (e1 := .mul (.var 0) (.const (mq 0))) (e2 := .const 0) fun v => by qr2
  have hc : R.Eqv (rs (fun d => μr (d + 1) * R.ofQ (mq (N + 1 - d))) N)
      (rs (fun d => μr (d + 1) * R.ofQ (mq (N - d)) + μr (d + 1)) N) :=
    rs_congr_le N fun d hd => by
      rw [show N + 1 - d = N - d + 1 by omega]
      exact RE.eqv [μr (d + 1)] (e1 := .mul (.var 0) (.const (mq (N - d + 1))))
        (e2 := .add (.mul (.var 0) (.const (mq (N - d)))) (.var 0)) fun v => by qr2
  have e := R.eqv_trans hc (rs_add (fun d => μr (d + 1) * R.ofQ (mq (N - d))) (fun d => μr (d + 1)) N)
  show R.Eqv (rs (fun d => μr (d + 1) * R.ofQ (mq (N + 1 - d))) N + μr (N + 1 + 1) * R.ofQ (mq (N + 1 - (N + 1))))
    (rs (fun d => μr (d + 1) * R.ofQ (mq (N - d))) N + rs (fun d => μr (d + 1)) N)
  generalize rs (fun d => μr (d + 1) * R.ofQ (mq (N + 1 - d))) N = a at e ⊢
  generalize rs (fun d => μr (d + 1) * R.ofQ (mq (N - d))) N = b at e ⊢
  generalize rs (fun d => μr (d + 1)) N = c at e ⊢
  refine R.eqv_trans (R.add_respects e hz) ?_
  exact RE.eqv [b, c] (e1 := .add (.add (.var 0) (.var 1)) (.const 0)) (e2 := .add (.var 0) (.var 1)) fun v => by qr2

/-- **`|M(X+k) − M(X)| ≤ k`**. -/
theorem mertN_diff (N : Nat) : ∀ k, R.Le (R.abs (mertN (N + k) + -mertN N)) (R.ofQ (mq k))
  | 0 => R.le_trans (R.le_of_eqv (R.eqv_trans (R.abs_respects (RE.eqv [mertN N] (e1 := .add (.var 0) (.neg (.var 0)))
      (e2 := .const 0) fun v => by qr2)) (R.abs_of_nonneg (R.le_refl _)))) (R.ofQ_le (ofInt_nonneg 0))
  | k + 1 => by
    show R.Le (R.abs (mertN (N + k) + μr (N + k + 1 + 1) + -mertN N)) _
    refine R.le_trans (R.le_of_eqv (R.abs_respects (RE.eqv [mertN (N + k), μr (N + k + 1 + 1), mertN N]
      (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 2)))
      (e2 := .add (.add (.var 0) (.neg (.var 2))) (.var 1)) fun v => by qr2)))
      (R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add (mertN_diff N k) (abs_mu_le (N + k + 1)))
        (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (mq k)) (.const 1)) (e2 := .const (mq (k + 1)))
          fun v => by qr2))))

theorem qhalf_step (H : Nat) : Q.Le (mq H * mq H * invSucc 1 + mq H) (mq (H + 1) * mq (H + 1) * invSucc 1) := by
  unfold Q.Le mq ofInt invSucc; simp only [add_num, add_den, mul_num, mul_den]; push_cast
  have h : (0 : Int) ≤ (H : Int) * H := Int.mul_nonneg (by omega) (by omega)
  revert h; iring_nf; intro h; omega

/-- **`|M₁(X+H) − M₁(X) − H·M(X)| ≤ H²/2`**. -/
theorem m1_diff (N : Nat) : ∀ H, R.Le (R.abs (m1 (N + H) + -m1 N + -(R.ofQ (mq H) * mertN N)))
    (R.ofQ (mq H * mq H * invSucc 1))
  | 0 => R.le_trans (R.le_of_eqv (R.eqv_trans (R.abs_respects (RE.eqv [m1 N, mertN N]
      (e1 := .add (.add (.var 0) (.neg (.var 0))) (.neg (.mul (.const (mq 0)) (.var 1))))
      (e2 := .const 0) fun v => by qr2)) (R.abs_of_nonneg (R.le_refl _))))
      (R.ofQ_le (Q.mul_nonneg (Q.mul_nonneg (ofInt_nonneg 0) (ofInt_nonneg 0)) (invSucc_nonneg 1)))
  | H + 1 => by
    have e : R.Eqv (m1 (N + (H + 1)) + -m1 N + -(R.ofQ (mq (H + 1)) * mertN N))
        ((m1 (N + H) + -m1 N + -(R.ofQ (mq H) * mertN N)) + (mertN (N + H) + -mertN N)) :=
      R.eqv_trans (R.add_respects (R.add_respects (m1_succ (N + H)) (R.eqv_refl _)) (R.eqv_refl _))
        (RE.eqv [m1 (N + H), mertN (N + H), m1 N, mertN N]
          (e1 := .add (.add (.add (.var 0) (.var 1)) (.neg (.var 2))) (.neg (.mul (.const (mq (H + 1))) (.var 3))))
          (e2 := .add (.add (.add (.var 0) (.neg (.var 2))) (.neg (.mul (.const (mq H)) (.var 3))))
            (.add (.var 1) (.neg (.var 3)))) fun v => by qr2)
    refine R.le_trans (R.le_of_eqv (R.abs_respects e)) (R.le_trans (R.abs_add_le _ _)
      (R.le_trans (R.add_le_add (m1_diff N H) (mertN_diff N H)) (R.le_trans (R.le_of_eqv (R.ofQ_add))
        (R.ofQ_le (qhalf_step H)))))

/-- **`|M(X)| ≤ (H²/2 + |M₁(X)| + |M₁(X+H)|)/H`** (`X = B + H + 1`, `H = h + 1`; the bound at `X − H` is carried
  along to keep the shape of `Cx.psi_of_psi1`). -/
theorem mu_of_mu1 {B h : Nat} {zm z0 zp : R} (hm : R.Le (R.abs (mert1 B)) zm)
    (h0 : R.Le (R.abs (mert1 (B + (h + 1)))) z0) (hp : R.Le (R.abs (mert1 (B + (h + 1) + (h + 1)))) zp) :
    R.Le (R.abs (mertN (B + (h + 1))))
      (R.ofQ (invSucc h) * (R.ofQ (mq (h + 1) * mq (h + 1) * invSucc 1) + (z0 + (zm + zp)))) := by
  have e0 := R.le_of_eqv_of_le (R.abs_respects (R.eqv_symm (mert1_eq (B + (h + 1))))) h0
  have ep := R.le_of_eqv_of_le (R.abs_respects (R.eqv_symm (mert1_eq (B + (h + 1) + (h + 1))))) hp
  have zm0 : R.Le (R.ofQ 0) zm := R.le_trans (R.abs_nonneg _) hm
  have d := m1_diff (B + (h + 1)) (h + 1)
  generalize m1 (B + (h + 1) + (h + 1)) = a at d ep
  generalize m1 (B + (h + 1)) = b at d e0
  generalize mertN (B + (h + 1)) = y at d ⊢
  generalize R.ofQ (mq (h + 1) * mq (h + 1) * invSucc 1) = D at d ⊢
  have hH : R.Eqv (R.abs (R.ofQ (mq (h + 1)) * y)) (R.ofQ (mq (h + 1)) * R.abs y) :=
    R.eqv_trans (R.abs_mul_eqv _ _) (R.mul_respects (R.abs_of_nonneg (R.ofQ_le (ofInt_nonneg _))) (R.eqv_refl _))
  have key : R.Le (R.ofQ (mq (h + 1)) * R.abs y) (D + (z0 + (zm + zp))) := by
    refine R.le_of_eqv_of_le (R.eqv_symm hH) (R.le_trans (R.le_of_eqv (R.abs_respects (RE.eqv [a, b, y]
      (e1 := .mul (.const (mq (h + 1))) (.var 2))
      (e2 := .add (.add (.var 0) (.neg (.var 1))) (.neg (.add (.add (.var 0) (.neg (.var 1)))
        (.neg (.mul (.const (mq (h + 1))) (.var 2)))))) fun v => by qr2)))
      (R.le_trans (R.abs_add_le _ _) ?_))
    refine R.le_trans (R.add_le_add (R.le_trans (R.abs_add_le _ _) (R.add_le_add ep
      (R.le_of_eqv_of_le (R.abs_neg_eqv _) e0))) (R.le_of_eqv_of_le (R.abs_neg_eqv _) d)) ?_
    refine R.le_trans (R.le_of_eqv (RE.eqv [zp, z0, D] (e1 := .add (.add (.var 0) (.var 1)) (.var 2))
      (e2 := .add (.var 2) (.add (.var 1) (.add (.const 0) (.var 0)))) fun v => by qr2)) ?_
    exact R.add_le_add (R.le_refl _) (R.add_le_add (R.le_refl _) (R.add_le_add zm0 (R.le_refl _)))
  exact div_side key

/-- **`M(X) = O(H + X² E/H)`**, all constants explicit and equal to those of `Cx.psi_rate`:
  `|M(X)| ≤ (H²/2 + 3(X+H)² E)/H` for `X = B + H + 1`, `T + 8 ≤ 2^m`, `log(X+H) ≤ j+1`, `6K_d(m+1)¹⁰ ≤ log(X−H)`. -/
theorem mu_rate {B h j m T : Nat} (hT : T + 8 ≤ 2 ^ m)
    (hj : R.Le (R.lnat (B + (h + 1) + (h + 1))) (R.ofQ (mq (j + 1))))
    (hL : R.Le (R.ofQ (mq (6 * gKd * (m + 1) ^ 10))) (R.lnat B)) :
    R.Le (R.abs (mertN (B + (h + 1))))
      (R.ofQ (invSucc h) * (R.ofQ (mq (h + 1) * mq (h + 1) * invSucc 1) +
        R.ofQ (mq 3 * (mq (B + (h + 1) + (h + 1) + 1) * mq (B + (h + 1) + (h + 1) + 1) *
          EbdG eN1 ((T + 5) * gKq * (m + 1) ^ 19) (4 * gKd * (m + 1) ^ 9 + j + 4) j T)))) := by
  have hm := mu1_at (P := B) hT (Nat.le_refl _) (by omega) hj hL
  have h0 := mu1_at (P := B + (h + 1)) hT (by omega) (by omega) hj hL
  have hp := mu1_at (P := B + (h + 1) + (h + 1)) hT (by omega) (Nat.le_refl _) hj hL
  refine R.le_trans (mu_of_mu1 hm h0 hp) (R.mul_le_mul_ofQ (invSucc_nonneg h) (R.add_le_add (R.le_refl _)
    (R.le_of_eqv ?_)))
  generalize mq (B + (h + 1) + (h + 1) + 1) * mq (B + (h + 1) + (h + 1) + 1) *
    EbdG eN1 ((T + 5) * gKq * (m + 1) ^ 19) (4 * gKd * (m + 1) ^ 9 + j + 4) j T = z
  exact RE.eqv [] (e1 := .add (.const z) (.add (.const z) (.const z))) (e2 := .const (mq 3 * z)) fun v => by qr2

end Cx

end TDLean.Constructive
