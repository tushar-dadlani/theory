/-
  TDLean.Constructive.CxMertensSeries -- **partial summation under a Mertens bound**.

  Assume `|M(n+1)| ≤ C (n+1)^{σ₀}` (`MertensBound σ₀ C`) for the Mertens function `M` (`TDLean.Factor.mertens`).
  * `delT s n = (n+1)^{−s} − (n+2)^{−s} = (n+1)^{−s}·w·φ(w)` (`w = s·log((n+2)/(n+1))`, `Cx.phi_identity`), so
    `‖Δₙ‖ ≤ 2S(Φ_S)(n+1)^{−σ−1}` on `‖s‖ ≤ S` (`Cx.delT_bound`).
  * `vT s n = M(n+1)Δₙ` is summable on `Re s ≥ σ₀ + 1/(j+1)` (`Cx.vT_dbound`); `V(s) = Σ M(n+1)Δₙ` (`Cx.mSer`).
  * **Abel summation** (`Cx.abel_mu`): `Σ_{n≤N} μ(n+1)(n+1)^{−s} = M(N+1)(N+1)^{−s} + Σ_{n<N} M(n+1)Δₙ`.
  * **`Cx.mSer_eq`**: `V(s) = Σ μ(n)n^{−s}` on `Re s > 1`, so `ζ(s)V(s) = 1` there (`Cx.zeta_mSer`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxMuSeries
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

namespace Cx

/-- **A Mertens bound**: `|M(n+1)| ≤ C (n+1)^{σ₀}`. -/
abbrev MertensBound (σ0 : R) (C : Nat) : Prop :=
  ∀ n, R.Le (norm (cxInt (TDLean.Factor.mertens (n + 1)))) (R.ofQ (mq C) * R.rpowNeg (-σ0) n)

/-! ## Real powers -/

theorem rpow_mul_eqv (a b : R) (n : Nat) : R.Eqv (R.rpowNeg a n * R.rpowNeg b n) (R.rpowNeg (a + b) n) :=
  R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.exp_respects (RE.eqv [a, b, R.lnat n]
    (e1 := .add (.neg (.mul (.var 0) (.var 2))) (.neg (.mul (.var 1) (.var 2)))) (e2 := .neg (.mul (.add (.var 0) (.var 1)) (.var 2)))
      fun v => by qringc))

theorem rpow_one_eqv (n : Nat) : R.Eqv (R.rpowNeg (R.ofQ 1) n) (R.ofQ (invSucc n)) :=
  R.eqv_trans (R.exp_respects (RE.eqv [R.lnat n] (e1 := .neg (.mul (.const 1) (.var 0))) (e2 := .neg (.var 0)) fun v => by qringc))
    (R.exp_neg_lnat n)

/-! ## The differences `Δₙ` -/

/-- `Δₙ(s) = (n+1)^{−s} − (n+2)^{−s}`. -/
def delT (s : Cx) (n : Nat) : Cx := npow s n + -npow s (n + 1)

theorem I1_alg (a E : Cx) : Eqv (a + -(a * E)) (a * (ofR (R.ofQ 1) + -E)) :=
  ⟨RE.eqv [a.re, a.im, E.re, E.im]
    (e1 := (.add (.var 0) (.neg (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))))))
    (e2 := (.add (.mul (.var 0) (.add (.const 1) (.neg (.var 2)))) (.neg (.mul (.var 1) (.add
      (.const 0) (.neg (.var 3)))))))
    fun v => by qringc,
  RE.eqv [a.re, a.im, E.re, E.im]
    (e1 := (.add (.var 1) (.neg (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))))))
    (e2 := (.add (.mul (.var 0) (.add (.const 0) (.neg (.var 3)))) (.mul (.var 1) (.add (.const 1)
      (.neg (.var 2))))))
    fun v => by qringc⟩

theorem delT_eq (s : Cx) (n : Nat) : Eqv (delT s n) (npow s n * (wgapU s n * phi (wgapU s n))) :=
  eqv_trans (add_respects (eqv_refl _) (neg_respects (eqv_symm (npow_step s n))))
    (eqv_trans (I1_alg _ _) (mul_respects (eqv_refl _) (eqv_symm (phi_identity _))))

theorem norm_wgap (s : Cx) (n : Nat) : R.Le (norm (wgapU s n)) (R.ofQ (invSucc n) * norm s) :=
  R.le_trans (norm_mul_le _ _) (R.mul_le_mul_nonneg (R.le_of_eqv_of_le (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (lgap_nonneg n)))
    (R.lnat_gap_up n)) (norm_nonneg _))

theorem norm_phi_le {S : Nat} {w : Cx} (hw : R.Le (norm w) (R.ofQ (mq S))) :
    R.Le (norm (phi w)) (R.ofQ (mq ((Cbd S + 2) * S + 1))) := by
  have h := phi_sub_one_le hw
  have e : Eqv (phi w) ((phi w + -ofR (R.ofQ 1)) + ofR (R.ofQ 1)) :=
    ⟨RE.eqv [(phi w).re] (e1 := .var 0) (e2 := .add (.add (.var 0) (.neg (.const 1))) (.const 1)) fun v => by qringc,
      RE.eqv [(phi w).im] (e1 := .var 0) (e2 := .add (.add (.var 0) (.neg (.const 0))) (.const 0)) fun v => by qringc⟩
  refine R.le_trans (R.le_of_eqv (norm_respects e)) (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add
    (R.le_trans h (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hw)) (R.le_of_eqv norm_ofR_one)) (R.le_of_eqv ?_)))
  exact RE.eqv [] (e1 := .add (.mul (.const (mq (Cbd S + 2))) (.const (mq S))) (.const 1)) (e2 := .const (mq ((Cbd S + 2) * S + 1)))
    fun v => by simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt,
      show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring

/-- The constant of `Cx.delT_bound`. -/
abbrev dKm (S : Nat) : Nat := 2 * S * ((Cbd S + 2) * S + 1)

/-- **`‖Δₙ(s)‖ ≤ dK_S (n+1)^{−σ−1}`** on `‖s‖ ≤ S`. -/
theorem delT_bound {S : Nat} {s : Cx} (hS : R.Le (norm s) (R.ofQ (mq S))) (n : Nat) :
    R.Le (norm (delT s n)) (R.ofQ (mq (dKm S)) * R.rpowNeg (s.re + R.ofQ 1) n) := by
  have hw : R.Le (norm (wgapU s n)) (R.ofQ (invSucc n) * R.ofQ (mq S)) :=
    R.le_trans (norm_wgap s n) (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg n)) hS)
  have hw1 : R.Le (norm (wgapU s n)) (R.ofQ (mq S)) :=
    R.le_trans hw (R.le_trans (R.mul_le_mul_nonneg (R.ofQ_le (invSucc_le_one n)) (R.ofQ_le (ofInt_nonneg S)))
      (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const 1) (.const (mq S))) (e2 := .const (mq S)) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl,
          show (1 : Q).den = 1 from rfl]; push_cast; iring)))
  have hP := norm_phi_le hw1
  have h1 := R.le_trans (norm_mul_le (wgapU s n) (phi (wgapU s n))) (R.mul_le_mul_nonneg hw (norm_nonneg (phi (wgapU s n))))
  have h2 := R.le_trans h1 (R.mul_le_mul_left' (R.mul_nonneg (R.ofQ_le (invSucc_nonneg n)) (R.ofQ_le (ofInt_nonneg S))) hP)
  have h3 := R.le_trans (norm_mul_le (npow s n) (wgapU s n * phi (wgapU s n))) (rmul_le2 (norm_npow_le s n) h2 (R.mul_nonneg (R.ofQ_le (ofInt_nonneg 2))
    (R.rpow_nonneg _ _)) (norm_nonneg _))
  have eR : R.Eqv (R.rpowNeg s.re n * R.ofQ (invSucc n)) (R.rpowNeg (s.re + R.ofQ 1) n) :=
    R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.eqv_symm (rpow_one_eqv n))) (rpow_mul_eqv s.re (R.ofQ 1) n)
  have eC : R.Eqv (R.ofQ (mq 2) * R.rpowNeg s.re n * (R.ofQ (invSucc n) * R.ofQ (mq S) * R.ofQ (mq ((Cbd S + 2) * S + 1))))
      (R.ofQ (mq (dKm S)) * (R.rpowNeg s.re n * R.ofQ (invSucc n))) :=
    RE.eqv [R.rpowNeg s.re n] (e1 := .mul (.mul (.const (mq 2)) (.var 0)) (.mul (.mul (.const (invSucc n)) (.const (mq S)))
        (.const (mq ((Cbd S + 2) * S + 1)))))
      (e2 := .mul (.const (mq (dKm S))) (.mul (.var 0) (.const (invSucc n)))) fun v => by
        simp only [RE.ev, dKm]; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, invSucc]; push_cast; iring
  exact R.le_trans (R.le_of_eqv (norm_respects (delT_eq s n))) (R.le_trans h3 (R.le_of_eqv (R.eqv_trans eC
    (R.mul_respects (R.eqv_refl _) eR))))

/-! ## The series `V(s) = Σ M(n+1)Δₙ(s)` -/

/-- `M(n+1)Δₙ(s)`. -/
def vT (s : Cx) (n : Nat) : Cx := cxInt (TDLean.Factor.mertens (n + 1)) * delT s n

theorem vT_bound {σ0 : R} {C S : Nat} (hM : MertensBound σ0 C) {s : Cx} (hS : R.Le (norm s) (R.ofQ (mq S))) (n : Nat) :
    R.Le (norm (vT s n)) (R.ofQ (mq (C * dKm S)) * R.rpowNeg (-σ0 + (s.re + R.ofQ 1)) n) := by
  have h := R.le_trans (norm_mul_le _ _) (rmul_le2 (hM n) (delT_bound hS n)
    (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.rpow_nonneg _ _)) (norm_nonneg _))
  refine R.le_trans h (R.le_of_eqv (R.eqv_trans ?_ (R.mul_respects (R.eqv_refl _) (rpow_mul_eqv (-σ0) (s.re + R.ofQ 1) n))))
  exact RE.eqv [R.rpowNeg (-σ0) n, R.rpowNeg (s.re + R.ofQ 1) n]
    (e1 := .mul (.mul (.const (mq C)) (.var 0)) (.mul (.const (mq (dKm S))) (.var 1)))
    (e2 := .mul (.const (mq (C * dKm S))) (.mul (.var 0) (.var 1))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt]; push_cast; iring

theorem vT_dbound {σ0 : R} {C S j : Nat} (hM : MertensBound σ0 C) {s : Cx} (hS : R.Le (norm s) (R.ofQ (mq S)))
    (hσ : R.Le (σ0 + R.ofQ (invSucc j)) s.re) : DBound (vT s) (C * dKm S) j := fun n =>
  R.le_trans (vT_bound hM hS n) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.rpow_anti (R.le_trans
    (R.le_of_eqv (RE.eqv [σ0] (e1 := .add (.const 1) (.const (invSucc j)))
      (e2 := .add (.neg (.var 0)) (.add (.add (.var 0) (.const (invSucc j))) (.const 1))) fun v => by qringc))
    (R.add_le_add (R.le_refl _) (R.add_le_add hσ (R.le_refl _)))) n))

/-- **`V(s) = Σ M(n+1)Δₙ(s)`** on `Re s ≥ σ₀ + 1/(j+1)`, `‖s‖ ≤ S`. -/
def mSer {σ0 : R} {C S j : Nat} (hM : MertensBound σ0 C) {s : Cx} (hS : R.Le (norm s) (R.ofQ (mq S)))
    (hσ : R.Le (σ0 + R.ofQ (invSucc j)) s.re) : Cx :=
  dLim (vT s) (vT_dbound hM hS hσ)

/-! ## Abel summation -/

theorem I2_alg (A m a b E : Cx) : Eqv ((A * a + E) + m * b) ((A + m) * b + (E + A * (a + -b))) :=
  ⟨RE.eqv [A.re, A.im, m.re, m.im, a.re, a.im, b.re, b.im, E.re, E.im]
    (e1 := (.add (.add (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 8))
      (.add (.mul (.var 2) (.var 6)) (.neg (.mul (.var 3) (.var 7))))))
    (e2 := (.add (.add (.mul (.add (.var 0) (.var 2)) (.var 6)) (.neg (.mul (.add (.var 1) (.var
      3)) (.var 7)))) (.add (.var 8) (.add (.mul (.var 0) (.add (.var 4) (.neg (.var 6)))) (.neg
      (.mul (.var 1) (.add (.var 5) (.neg (.var 7)))))))))
    fun v => by qringc,
  RE.eqv [A.re, A.im, m.re, m.im, a.re, a.im, b.re, b.im, E.re, E.im]
    (e1 := (.add (.add (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 9)) (.add
      (.mul (.var 2) (.var 7)) (.mul (.var 3) (.var 6)))))
    (e2 := (.add (.add (.mul (.add (.var 0) (.var 2)) (.var 7)) (.mul (.add (.var 1) (.var 3))
      (.var 6))) (.add (.var 9) (.add (.mul (.var 0) (.add (.var 5) (.neg (.var 7)))) (.mul (.var
      1) (.add (.var 4) (.neg (.var 6))))))))
    fun v => by qringc⟩

/-- **Abel summation**: `Σ_{n≤N} μ(n+1)(n+1)^{−s} = M(N+1)(N+1)^{−s} + Σ_{n<N} M(n+1)Δₙ`. -/
theorem abel_mu (s : Cx) : ∀ N, Eqv (esum (muT s) (N + 1))
    (cxInt (TDLean.Factor.mertens (N + 1)) * npow s N + esum (vT s) N)
  | 0 => by
    have e : TDLean.Factor.mertens 1 = TDLean.Factor.FactorGraph.muNat 1 := by
      show 0 + TDLean.Factor.FactorGraph.muNat 1 = TDLean.Factor.FactorGraph.muNat 1; omega
    show Eqv (ofR (R.ofQ 0) + muT s 0) (cxInt (TDLean.Factor.mertens 1) * npow s 0 + ofR (R.ofQ 0))
    rw [e]; exact eqv_trans (zero_add' _) (add_zero' _)
  | N + 1 => by
    have e : TDLean.Factor.mertens (N + 1 + 1) = TDLean.Factor.mertens (N + 1) + TDLean.Factor.FactorGraph.muNat (N + 1 + 1) := rfl
    show Eqv (esum (muT s) (N + 1) + muT s (N + 1))
      (cxInt (TDLean.Factor.mertens (N + 1 + 1)) * npow s (N + 1) + (esum (vT s) N + vT s N))
    rw [e]
    refine eqv_trans (add_respects (abel_mu s N) (eqv_refl _)) (eqv_trans (I2_alg _ _ _ _ _) ?_)
    exact add_respects (mul_respects (cxInt_add _ _) (eqv_refl _)) (eqv_refl _)

/-! ## `V = U` on `Re s > 1` -/

/-- The boundary term `M(N+1)(N+1)^{−s}` is at most `2C/(k+1)` once `(k+1)^{j+1} ≤ N+1`. -/
theorem bdry_small {σ0 : R} {C j : Nat} (hM : MertensBound σ0 C) {s : Cx} (hσ : R.Le (σ0 + R.ofQ (invSucc j)) s.re)
    {k N : Nat} (hN : (k + 1) ^ (j + 1) ≤ N + 1) :
    R.Le (norm (cxInt (TDLean.Factor.mertens (N + 1)) * npow s N)) (R.ofQ (mq (2 * C) * invSucc k)) := by
  have h := R.le_trans (norm_mul_le _ _) (rmul_le2 (hM N) (norm_npow_le s N)
    (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.rpow_nonneg _ _)) (norm_nonneg _))
  have hr : R.Le (R.rpowNeg (-σ0 + s.re) N) (R.ofQ (invSucc k)) :=
    R.le_trans (R.rpow_anti (R.le_trans (R.le_of_eqv (RE.eqv [σ0] (e1 := .const (invSucc j))
      (e2 := .add (.neg (.var 0)) (.add (.var 0) (.const (invSucc j)))) fun v => by qringc)) (R.add_le_add (R.le_refl _) hσ)) N)
      (R.rpow_small j k N hN)
  refine R.le_trans h (R.le_trans (R.le_of_eqv ?_) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hr)
    (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq (2 * C))) (.const (invSucc k))) (e2 := .const (mq (2 * C) * invSucc k))
      fun _ => Q.eqv_refl _))))
  refine R.eqv_trans ?_ (R.mul_respects (R.eqv_refl _) (rpow_mul_eqv (-σ0) s.re N))
  exact RE.eqv [R.rpowNeg (-σ0) N, R.rpowNeg s.re N] (e1 := .mul (.mul (.const (mq C)) (.var 0)) (.mul (.const (mq 2)) (.var 1)))
    (e2 := .mul (.const (mq (2 * C))) (.mul (.var 0) (.var 1))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt]; push_cast; iring

theorem v3_alg (V U X Y B : Cx) (h : Eqv X (Y + -B)) : Eqv (V + -U) ((-(X + -V)) + (Y + -U) + -B) := by
  have e : Eqv (V + -U) ((-((Y + -B) + -V)) + (Y + -U) + -B) :=
    ⟨RE.eqv [V.re, U.re, Y.re, B.re] (e1 := .add (.var 0) (.neg (.var 1)))
        (e2 := .add (.add (.neg (.add (.add (.var 2) (.neg (.var 3))) (.neg (.var 0)))) (.add (.var 2) (.neg (.var 1)))) (.neg (.var 3)))
        fun v => by qringc,
      RE.eqv [V.im, U.im, Y.im, B.im] (e1 := .add (.var 0) (.neg (.var 1)))
        (e2 := .add (.add (.neg (.add (.add (.var 2) (.neg (.var 3))) (.neg (.var 0)))) (.add (.var 2) (.neg (.var 1)))) (.neg (.var 3)))
        fun v => by qringc⟩
  exact eqv_trans e (add_respects (add_respects (neg_respects (add_respects (eqv_symm h) (eqv_refl _))) (eqv_refl _)) (eqv_refl _))

/-- **`V(s) = Σ μ(n)n^{−s}`** on `Re s ≥ 1 + 1/(j'+1)`. -/
theorem mSer_eq {σ0 : R} {C S j j' : Nat} (hM : MertensBound σ0 C) {s : Cx} (hS : R.Le (norm s) (R.ofQ (mq S)))
    (hσ : R.Le (σ0 + R.ofQ (invSucc j)) s.re) (hs : ZHalf j' s) : Eqv (mSer hM hS hσ) (muSer j' s hs) := by
  refine eqv_of_norm_sub (R.le_of_le_add_small (c := 4 + 2 * C) fun k => ?_)
  obtain ⟨N, h1, h2, h3⟩ : ∃ N, dμ (C * dKm S) j k ≤ N ∧ dμ 2 j' k ≤ N + 1 ∧ (k + 1) ^ (j + 1) ≤ N + 1 + 1 :=
    ⟨dμ (C * dKm S) j k + dμ 2 j' k + (k + 1) ^ (j + 1), by omega, by omega, by omega⟩
  have hV := dLim_spec (vT_dbound hM hS hσ) k N h1
  have hU := dLim_spec (muT_dbound hs) k (N + 1) h2
  have hB := bdry_small hM hσ h3
  -- `Σ_{n≤N} vT = Σ_{n≤N+1} muT − M(N+2)(N+2)^{−s}`
  have hX : Eqv (dsum (vT s) N) (dsum (muT s) (N + 1) + -(cxInt (TDLean.Factor.mertens (N + 1 + 1)) * npow s (N + 1))) := by
    refine eqv_trans (dsum_esum _ N) ?_
    refine eqv_trans ?_ (add_respects (eqv_symm (dsum_esum _ (N + 1))) (eqv_refl _))
    refine eqv_trans ?_ (add_respects (eqv_symm (abel_mu s (N + 1))) (eqv_refl _))
    exact ⟨RE.eqv [(esum (vT s) (N + 1)).re, (cxInt (TDLean.Factor.mertens (N + 1 + 1)) * npow s (N + 1)).re]
        (e1 := .var 0) (e2 := .add (.add (.var 1) (.var 0)) (.neg (.var 1))) fun v => by qringc,
      RE.eqv [(esum (vT s) (N + 1)).im, (cxInt (TDLean.Factor.mertens (N + 1 + 1)) * npow s (N + 1)).im]
        (e1 := .var 0) (e2 := .add (.add (.var 1) (.var 0)) (.neg (.var 1))) fun v => by qringc⟩
  refine R.le_trans (R.le_of_eqv (norm_respects (v3_alg _ _ _ _ _ hX))) (R.le_trans (norm_add_le _ _) (R.le_trans
    (R.add_le_add (R.le_trans (norm_add_le _ _) (R.add_le_add (R.le_of_eqv_of_le (norm_neg _) hV) hU))
      (R.le_of_eqv_of_le (norm_neg _) hB)) (R.le_of_eqv ?_)))
  exact RE.eqv [] (e1 := .add (.add (.const (invSucc k + invSucc k)) (.const (invSucc k + invSucc k))) (.const (mq (2 * C) * invSucc k)))
    (e2 := .add (.const 0) (.const (ofInt ((4 + 2 * C : Nat) : Int) * invSucc k))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt, invSucc,
        show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; iring

/-- **`ζ(s)V(s) = 1`** on `Re s ≥ 1 + 1/(j'+1)`. -/
theorem zeta_mSer {σ0 : R} {C S j j' : Nat} (hM : MertensBound σ0 C) {s : Cx} (hS : R.Le (norm s) (R.ofQ (mq S)))
    (hσ : R.Le (σ0 + R.ofQ (invSucc j)) s.re) (hs : ZHalf j' s) : Eqv (zeta j' s hs * mSer hM hS hσ) (ofR (R.ofQ 1)) :=
  eqv_trans (mul_respects (eqv_refl _) (mSer_eq hM hS hσ hs)) (zeta_muSer hs)

end Cx

end TDLean.Constructive
