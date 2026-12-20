/-
  TDLean.Constructive.CxMuPS -- **W419: `|1/ζ| ≪ T^ε` gives a Mertens bound**.

  * `Cx.v_pow`: `V = 2^{⌊log₂((N+1)³+9)/(3e+3)⌋}` has `V^{e+1} ≤ 4(N+1)`;
  * `Cx.vroot_le`: hence `V ≤ 4·(N+1)^{1/(e+1)}` (logarithms, no roots);
  * `Cx.Mμ_le`: `M_μ(U, j, b) ≤ 2048(j+2)(U+1)(b+1)`;
  * **`Cx.mu_power'`**: with the contour data of a zero-free half-plane and `|s−1|² ≤ C·2^{log₂(T+7)/(3e+3)}|G|²`
    at every height `T` (the form of `Cx.zeta_eps`), **`|M(n+1)| ≤ C'(n+1)^{σ₁ + 2/(e+1)}`**.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxZFHMuRate
import TDLean.Constructive.CxZFHPS
import TDLean.Constructive.CxMertensX

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- **`V^{e+1} ≤ 4(N+1)`** for `V = 2^{⌊log₂((N+1)³+9)/(3e+3)⌋}`. -/
theorem v_pow (N e : Nat) : (2 ^ (Nat.log2 ((N + 1) ^ 3 + 9) / (3 * e + 2 + 1))) ^ (e + 1) ≤ 4 * (N + 1) := by
  generalize hL : Nat.log2 ((N + 1) ^ 3 + 9) = L
  have hL2 : 2 ^ L ≤ (N + 1) ^ 3 + 9 := by rw [← hL]; exact Nat.log2_self_le (by omega)
  have hv : L / (3 * e + 2 + 1) * (3 * e + 2 + 1) ≤ L := Nat.div_mul_le_self _ _
  generalize L / (3 * e + 2 + 1) = v at hv
  have h3 : ((2 ^ v) ^ (e + 1)) ^ 3 ≤ (4 * (N + 1)) ^ 3 := by
    rw [← Nat.pow_mul, ← Nat.pow_mul]
    refine Nat.le_trans (Nat.pow_le_pow_right (by decide) (show v * ((e + 1) * 3) ≤ L by
      have e1 : v * ((e + 1) * 3) = v * (3 * e + 2 + 1) := by iring
      rw [e1]; exact hv)) (Nat.le_trans hL2 ?_)
    have e2 : (4 * (N + 1)) ^ 3 = 64 * (N + 1) ^ 3 := by iring
    have hN : 1 ≤ (N + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
    rw [e2]; omega
  rcases Nat.lt_or_ge (4 * (N + 1)) ((2 ^ v) ^ (e + 1)) with h | h
  · exact absurd h3 (Nat.not_le.mpr (Nat.pow_lt_pow_left h (by decide)))
  · exact h

/-- **`V ≤ 4(N+1)^{1/(e+1)}`** from `V^{e+1} ≤ 4(N+1)`. -/
theorem vroot_le {V N e : Nat} (hV : 1 ≤ V) (h : V ^ (e + 1) ≤ 4 * (N + 1)) :
    R.Le (R.ofQ (mq V)) (R.ofQ 4 * R.exp (R.ofQ (invSucc e) * R.lnat N)) := by
  obtain ⟨k, rfl⟩ : ∃ k, V = k + 1 := ⟨V - 1, by omega⟩
  have h1 : R.Le (R.exp (R.ofQ (mq (e + 1)) * R.lnat k)) (R.exp (R.lnat 3 + R.lnat N)) := by
    refine R.le_of_eqv_of_le (R.exp_mul_lnat k (e + 1)) (R.le_trans (R.ofQ_le (ofInt_le (Int.ofNat_le.mpr h)))
      (R.le_of_eqv (R.eqv_symm (R.eqv_trans (R.exp_respects (lnat_add 3 N)) (R.eqv_trans (R.exp_lnat _)
        (R.ofQ_eqv (by
          have e : (3 + 1) * (N + 1) - 1 + 1 = 4 * (N + 1) := by omega
          rw [e]; exact Q.eqv_refl _)))))))
  have h2 := R.le_of_exp_le h1
  have h3 : R.Le (R.lnat k) (R.ofQ (invSucc e) * (R.lnat 3 + R.lnat N)) :=
    R.le_trans (R.le_of_eqv (RE.eqv [R.lnat k] (e1 := .var 0)
      (e2 := .mul (.const (invSucc e)) (.mul (.const (mq (e + 1))) (.var 0))) fun v => by qrp))
      (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg _)) h2)
  have h4 : R.Le (R.exp (R.ofQ (invSucc e) * R.lnat 3)) (R.ofQ 4) :=
    R.le_trans (R.exp_mono (R.le_trans (R.mul_le_mul_nonneg (R.ofQ_le (invSucc_le_one e)) (R.lnat_nonneg 3))
      (R.le_of_eqv (RE.eqv [R.lnat 3] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by qr2))))
      (R.le_of_eqv (R.eqv_trans (R.exp_lnat 3) (R.ofQ_eqv (by unfold Q.Eqv mq ofInt; decide))))
  refine R.le_trans (R.le_of_eqv (R.eqv_symm (R.exp_lnat k))) (R.le_trans (R.exp_mono h3) ?_)
  refine R.le_trans (R.le_of_eqv (R.eqv_trans (R.exp_respects (RE.eqv [R.lnat 3, R.lnat N]
    (e1 := .mul (.const (invSucc e)) (.add (.var 0) (.var 1)))
    (e2 := .add (.mul (.const (invSucc e)) (.var 0)) (.mul (.const (invSucc e)) (.var 1))) fun v => by qr2))
    (R.exp_add _ _))) (R.mul_le_mul_nonneg h4 (R.exp_nonneg _))

/-- `M_μ(U, j, b) ≤ 2048(j+2)((U+1)(b+1))`. -/
theorem Mμ_le (U j b : Nat) : Mμ U j b ≤ 2048 * (j + 2) * ((U + 1) * (b + 1)) := by
  unfold Mμ
  have e1 : 128 * U + 256 * (2 * (3 * b + 2) + 3) * (j + 2) + (16 * (3 * b + 2) + 24) * (2 * U) =
      144 * U + 96 * (U * (b + 1)) + 1536 * ((j + 2) * (b + 1)) + 256 * (j + 2) := by iring
  have e2 : 2048 * (j + 2) * ((U + 1) * (b + 1)) = 2048 * ((j + 2) * (U * (b + 1))) + 2048 * ((j + 2) * (b + 1)) := by
    iring
  have h1 : U ≤ U * (b + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos b)
  have h2 : U * (b + 1) ≤ (j + 2) * (U * (b + 1)) := Nat.le_mul_of_pos_left _ (by omega)
  have h3 : j + 2 ≤ (j + 2) * (b + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos b)
  rw [e1, e2]
  generalize (j + 2) * (U * (b + 1)) = x2 at *; generalize U * (b + 1) = x1 at *
  generalize (j + 2) * (b + 1) = x3 at *
  omega

/-- **`|1/ζ| ≪ T^{1/(3e+3)}` in a zero-free half-plane gives `|M(n+1)| ≤ C'(n+1)^{σ₁ + 2/(e+1)}`.** -/
theorem mu_power' {σ0 : Q} {m0 j m : Nat} (hh : Q.Le (invSucc 1) (sLo σ0 m0 m)) (h3 : Q.Le (sLo σ0 m0 m) 3)
    (K0 : Nat)
    (hK0 : ∀ (T : Nat) {s : Cx} {j' S' : Nat} (hs' : ZStrip j' s) (hS' : R.Le (norm s) (R.ofQ (mq S'))),
      R.Le (R.ofQ (sLo σ0 m0 m)) s.re → R.Le (R.abs s.im) (R.ofQ (mq T)) →
      R.Le (R.ofQ (invSucc (K0 + kCov j m T))) (norm (zeta1 j' S' s hs' hS')))
    (mP jc E1 : Nat) (hσc : Q.Lt (σ1 (sLo σ0 m0 m) mP) (cj jc))
    (hw1 : Q.Le (mq 4 * rho mP + invSucc (32 * mP + 31)) 1)
    (hE1a : Q.Lt (σ1 (sLo σ0 m0 m) mP) (1 + -invSucc E1)) (hE1b : Q.Lt (1 + invSucc E1) (cj jc))
    (hσ1 : Q.Le (σ1 (sLo σ0 m0 m) mP) 1) (e C : Nat) (hC1 : 1 ≤ C)
    (hA : ∀ (T : Nat) {s : Cx} {j' S' : Nat} (hs' : ZStrip j' s) (hS' : R.Le (norm s) (R.ofQ (mq S'))),
      R.Le (R.ofQ (sLo σ0 m0 m)) s.re → R.Le s.re (R.ofQ 2) → R.Le (R.abs s.im) (R.ofQ (mq T)) →
      R.Le (normSq (s + -ofR (R.ofQ 1)))
        (R.ofQ (mq (C * 2 ^ (Nat.log2 (T + 7) / (3 * e + 2 + 1)))) * normSq (zeta1 j' S' s hs' hS'))) :
    MertensBound (R.ofQ (σ1 (sLo σ0 m0 m) mP + (invSucc e + invSucc e)))
      (49152 * (jc + 2) * C * ((2 * e + 3) * (2 * e + 3))) := by
  have hσ0 : Q.Le 0 (σ1 (sLo σ0 m0 m) mP) :=
    Q.le_trans (Q.le_trans (invSucc_nonneg 1) hh) (le_add_of_nonneg_right (Q.add_nonneg (w4_nonneg _) (invSucc_nonneg _)))
  intro n
  have hV1 : 1 ≤ 2 ^ (Nat.log2 ((n + 1) ^ 3 + 9) / (3 * e + 2 + 1)) := Nat.one_le_two_pow
  generalize hVdef : 2 ^ (Nat.log2 ((n + 1) ^ 3 + 9) / (3 * e + 2 + 1)) = V at hV1
  have hVp : V ^ (e + 1) ≤ 4 * (n + 1) := hVdef ▸ v_pow n e
  have hCV : 1 ≤ C * V := Nat.mul_pos hC1 hV1
  have r1 := mu_rate_b hh h3 K0 hK0 mP jc E1 hσc hw1 hE1a hE1b n (C * V) hCV
    (fun hs' hS' h1 h2 h3 => by
      have r := hA ((n + 1) ^ 3 + 2) hs' hS' h1 h2 h3
      rwa [show (n + 1) ^ 3 + 2 + 7 = (n + 1) ^ 3 + 9 by omega, hVdef] at r)
  have hb := bsq_le n
  have hsq := sq_le_exp e (R.lnat_nonneg n)
  have hVr := vroot_le hV1 hVp
  have hEσ := expσ_le n hσ0 hσ1
  have hM := mq_mono (Mμ_le (2 * (C * V)) jc (Nat.log2 (n + 1) + 1))
  generalize hB : Nat.log2 (n + 1) + 1 + 1 = B at hb
  have hNat : 2048 * (jc + 2) * ((2 * (C * V) + 1) * (Nat.log2 (n + 1) + 1 + 1)) ≤
      6144 * (jc + 2) * C * (V * (B * B)) := by
    rw [hB]
    have a1 : 2 * (C * V) + 1 ≤ 3 * (C * V) := by omega
    have a2 : B ≤ B * B := Nat.le_mul_self B
    have a3 := Nat.mul_le_mul a1 a2
    have e1 : 6144 * (jc + 2) * C * (V * (B * B)) = 2048 * (jc + 2) * (3 * (C * V) * (B * B)) := by iring
    rw [e1]; exact Nat.mul_le_mul_left _ a3
  have hℓ0 := R.lnat_nonneg n
  have hEe0 := R.exp_nonneg (R.ofQ (invSucc e) * R.lnat n)
  have hEs0 := R.exp_nonneg (R.ofQ (σ1 (sLo σ0 m0 m) mP) * R.lnat n)
  -- the norm of `M(n+1)`
  have hn : R.Eqv (norm (cxInt (TDLean.Factor.mertens (n + 1)))) (R.abs (mertN n)) :=
    R.eqv_trans (norm_ofR _) (R.abs_respects (R.eqv_symm (mertN_eq n)))
  refine R.le_of_eqv_of_le hn ?_
  refine R.le_trans ?_ (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.le_of_eqv (R.eqv_symm (rpow_eqv _ n))))
  have hexp : R.Eqv (R.exp (R.ofQ (invSucc e) * R.lnat n) * (R.exp (R.ofQ (invSucc e) * R.lnat n) *
      R.exp (R.ofQ (σ1 (sLo σ0 m0 m) mP) * R.lnat n)))
      (R.exp (R.ofQ (σ1 (sLo σ0 m0 m) mP + (invSucc e + invSucc e)) * R.lnat n)) :=
    R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.eqv_symm (R.exp_add _ _))) (R.eqv_trans (R.eqv_symm (R.exp_add _ _))
      (R.exp_respects (RE.eqv [R.lnat n]
        (e1 := .add (.mul (.const (invSucc e)) (.var 0)) (.add (.mul (.const (invSucc e)) (.var 0))
          (.mul (.const (σ1 (sLo σ0 m0 m) mP)) (.var 0))))
        (e2 := .mul (.const (σ1 (sLo σ0 m0 m) mP + (invSucc e + invSucc e))) (.var 0)) fun v => by qr2)))
  have hEx0 := R.exp_nonneg (R.ofQ (σ1 (sLo σ0 m0 m) mP) * xlog n)
  generalize R.exp (R.ofQ (σ1 (sLo σ0 m0 m) mP) * xlog n) = Ex at r1 hEσ hEx0
  generalize R.exp (R.ofQ (σ1 (sLo σ0 m0 m) mP + (invSucc e + invSucc e)) * R.lnat n) = Eθ at hexp ⊢
  generalize R.exp (R.ofQ (invSucc e) * R.lnat n) = Ee at hexp hsq hEe0 hVr
  generalize R.exp (R.ofQ (σ1 (sLo σ0 m0 m) mP) * R.lnat n) = Es at hexp hEσ hEs0
  generalize R.lnat n = ℓ at hsq hb hℓ0
  have hK1 : R.Le (R.ofQ (mq (Mμ (2 * (C * V)) jc (Nat.log2 (n + 1) + 1))))
      (R.ofQ (mq (6144 * (jc + 2) * C)) * (R.ofQ (mq V) * R.ofQ (mq (B * B)))) :=
    R.le_trans hM (R.le_trans (mq_mono hNat) (R.le_of_eqv (RE.eqv []
      (e1 := .const (mq (6144 * (jc + 2) * C * (V * (B * B)))))
      (e2 := .mul (.const (mq (6144 * (jc + 2) * C))) (.mul (.const (mq V)) (.const (mq (B * B))))) fun _ => by
        simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]; iring)))
  have hBB : R.Le (R.ofQ (mq (B * B))) (R.ofQ 4 * (R.ofQ (mq ((2 * e + 3) * (2 * e + 3))) * Ee)) :=
    R.le_trans hb (R.mul_le_mul_left' (R.ofQ_le (by decide)) hsq)
  have hY : R.Le (R.ofQ (mq (Mμ (2 * (C * V)) jc (Nat.log2 (n + 1) + 1))))
      (R.ofQ (mq (6144 * (jc + 2) * C)) * ((R.ofQ 4 * Ee) * (R.ofQ 4 * (R.ofQ (mq ((2 * e + 3) * (2 * e + 3))) * Ee)))) :=
    R.le_trans hK1 (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (rmul_le2 hVr hBB
      (R.mul_nonneg (R.ofQ_le (by decide)) hEe0) (R.ofQ_le (ofInt_nonneg _))))
  have h4 := R.le_trans r1 (rmul_le2 hY hEσ (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.mul_nonneg
    (R.mul_nonneg (R.ofQ_le (by decide)) hEe0) (R.mul_nonneg (R.ofQ_le (by decide))
      (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) hEe0)))) hEx0)
  refine R.le_trans (R.le_of_eqv (RE.eqv [R.abs (mertN n)] (e1 := .var 0)
    (e2 := .mul (.const (invSucc 3)) (.mul (.const 4) (.var 0))) fun v => by qrp))
    (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 3)) h4) (R.le_of_eqv ?_))
  refine R.eqv_trans ?_ (R.mul_respects (R.eqv_refl _) hexp)
  exact RE.eqv [Ee, Es]
    (e1 := .mul (.const (invSucc 3)) (.mul (.mul (.const (mq (6144 * (jc + 2) * C)))
      (.mul (.mul (.const 4) (.var 0)) (.mul (.const 4) (.mul (.const (mq ((2 * e + 3) * (2 * e + 3)))) (.var 0)))))
      (.mul (.const 2) (.var 1))))
    (e2 := .mul (.const (mq (49152 * (jc + 2) * C * ((2 * e + 3) * (2 * e + 3))))) (.mul (.var 0) (.mul (.var 0) (.var 1))))
    fun v => by
      simp only [RE.ev]; generalize v 0 = a; generalize v 1 = b
      unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den, show (4 : Q).num = 4 from rfl,
        show (4 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl]
      iring

end Cx

end TDLean.Constructive
