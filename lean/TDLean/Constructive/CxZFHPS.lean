/-
  TDLean.Constructive.CxZFHPS -- **W404: zero-free half-plane ⇒ power saving**.

  * `Cx.bits_le_log`: `⌊log₂(N+1)⌋ ≤ 2 log(N+1)`;
  * `Cx.Mb_le`: `M(b) ≤ 2016 D (b+1)²`;
  * `Cx.sq_le_exp`: `(ℓ+1)² ≤ (2e+3)² e^{ℓ/(e+1)}` for `ℓ ≥ 0`;
  * `Cx.zfh_power_saving'`: under `ZeroFreeHalfPlaneU σ₀`, with the contour parameters of `Cx.psi_rate_b`,
    `PNTPowerSaving (σ₁ + 1/(e+1))`: `|ψ(n+1) − (n+1)| ≤ C (n+1)^{σ₁+1/(e+1)}` for every `n`;
  * **`Cx.zfh_power_saving`**: **a uniformly zero-free half-plane `Re s > σ₀` gives `PNTPowerSaving θ` for every
    rational `θ` with `σ₀ < θ < 1`** (`σ₀ ≥ 1/2`; below `1/2` no zero-free half-plane exists).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxZFHRate

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- `⌊log₂(N+1)⌋ ≤ 2 log(N+1)`. -/
theorem bits_le_log (N : Nat) : R.Le (R.ofQ (mq (Nat.log2 (N + 1)))) (R.ofQ 2 * R.lnat N) := by
  have h := lnat_ge_bits (M := N) (a := Nat.log2 (N + 1)) (Nat.log2_self_le (by omega))
  have h2 : R.Le (R.ofQ (mq (Nat.log2 (N + 1))) * R.ofQ (invSucc 1)) (R.lnat N) :=
    R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) R.lnat_one_ge) h
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (mq (Nat.log2 (N + 1))))
    (e2 := .mul (.const 2) (.mul (.const (mq (Nat.log2 (N + 1)))) (.const (invSucc 1)))) fun _ => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den,
        show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl]; push_cast; iring))
    (R.mul_le_mul_left' (R.ofQ_le (by decide)) (R.le_trans (R.le_of_eqv (RE.eqv []
      (e1 := .mul (.const (mq (Nat.log2 (N + 1)))) (.const (invSucc 1)))
      (e2 := .mul (.const (mq (Nat.log2 (N + 1)))) (.const (invSucc 1))) fun _ => Q.eqv_refl _)) h2))

/-- `M(b) ≤ 2016 D (b+1)²`, `D = K' + S + E₁ + 1`. -/
theorem Mb_le (K' E1 j b : Nat) : Mb K' E1 j b ≤ 2016 * (K' + SBk j + E1 + 1) * ((b + 1) * (b + 1)) := by
  unfold Mb
  generalize SBk j = S
  have e1 : 128 * (2 * (K' * (3 * b + 3)) + 1) + 256 * (2 * (3 * b + 2) + 3) * S +
      (16 * (3 * b + 2) + 24) * (2 * (2 * (K' * (3 * b + 3)) + 2 * (E1 + 1))) =
      576 * (K' * ((b + 1) * (b + 1))) + 864 * (K' * (b + 1)) + 1536 * (S * (b + 1)) + 256 * S +
        192 * (E1 * (b + 1)) + 32 * E1 + 192 * (b + 1) + 160 := by iring
  have e2 : 2016 * (K' + S + E1 + 1) * ((b + 1) * (b + 1)) = 2016 * (K' * ((b + 1) * (b + 1))) +
      2016 * (S * ((b + 1) * (b + 1))) + 2016 * (E1 * ((b + 1) * (b + 1))) + 2016 * ((b + 1) * (b + 1)) := by iring
  have hB : b + 1 ≤ (b + 1) * (b + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos b)
  have hK := Nat.mul_le_mul_left K' hB
  have hS := Nat.mul_le_mul_left S hB
  have hE := Nat.mul_le_mul_left E1 hB
  have hS1 : S ≤ S * (b + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos b)
  have hE1 : E1 ≤ E1 * (b + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos b)
  rw [e1, e2]
  generalize K' * ((b + 1) * (b + 1)) = a1 at *; generalize S * ((b + 1) * (b + 1)) = a2 at *
  generalize E1 * ((b + 1) * (b + 1)) = a3 at *; generalize K' * (b + 1) = a4 at *
  generalize S * (b + 1) = a5 at *; generalize E1 * (b + 1) = a6 at *; generalize (b + 1) * (b + 1) = a7 at *
  omega

/-- **`(ℓ+1)² ≤ (2e+3)² e^{ℓ/(e+1)}`** for `ℓ ≥ 0`. -/
theorem sq_le_exp (e : Nat) {ℓ : R} (h0 : R.Le (R.ofQ 0) ℓ) :
    R.Le ((ℓ + R.ofQ 1) * (ℓ + R.ofQ 1)) (R.ofQ (mq ((2 * e + 3) * (2 * e + 3))) * R.exp (R.ofQ (invSucc e) * ℓ)) := by
  have hu0 : R.Le (R.ofQ 0) (R.ofQ (invSucc (2 * e + 1)) * ℓ) := R.mul_nonneg (R.ofQ_le (invSucc_nonneg _)) h0
  have hu : R.Le (R.ofQ (invSucc (2 * e + 1)) * ℓ) (R.exp (R.ofQ (invSucc (2 * e + 1)) * ℓ)) :=
    R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv [R.ofQ (invSucc (2 * e + 1)) * ℓ] (e1 := .var 0)
      (e2 := .add (.const 0) (.var 0)) fun v => by qr2)) (R.add_le_add (R.ofQ_le (by decide)) (R.le_refl _)))
      (R.one_add_le_exp hu0)
  have hE1 := exp_ge_one hu0
  have hEE : R.Eqv (R.exp (R.ofQ (invSucc (2 * e + 1)) * ℓ) * R.exp (R.ofQ (invSucc (2 * e + 1)) * ℓ))
      (R.exp (R.ofQ (invSucc e) * ℓ)) :=
    R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.exp_respects (RE.eqv [ℓ]
      (e1 := .add (.mul (.const (invSucc (2 * e + 1))) (.var 0)) (.mul (.const (invSucc (2 * e + 1))) (.var 0)))
      (e2 := .mul (.const (invSucc e)) (.var 0)) fun v => by
        simp only [RE.ev]; generalize v 0 = y
        unfold Q.Eqv invSucc; simp only [add_num, add_den, mul_num, mul_den]; push_cast; iring))
  generalize R.exp (R.ofQ (invSucc (2 * e + 1)) * ℓ) = E at hu hE1 hEE
  -- `ℓ + 1 ≤ (2e+3) E`
  have hl : R.Le (ℓ + R.ofQ 1) (R.ofQ (mq (2 * e + 3)) * E) := by
    refine R.le_trans (R.le_of_eqv (RE.eqv [ℓ] (e1 := .add (.var 0) (.const 1))
      (e2 := .add (.mul (.const (mq (2 * e + 2))) (.mul (.const (invSucc (2 * e + 1))) (.var 0))) (.const 1))
      fun v => by
        simp only [RE.ev]; generalize v 0 = y
        unfold Q.Eqv mq ofInt invSucc; simp only [add_num, add_den, mul_num, mul_den,
          show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring))
      (R.le_trans (R.add_le_add (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hu) hE1) (R.le_of_eqv ?_))
    exact RE.eqv [E] (e1 := .add (.mul (.const (mq (2 * e + 2))) (.var 0)) (.var 0))
      (e2 := .mul (.const (mq (2 * e + 3))) (.var 0)) fun v => by
        simp only [RE.ev]; generalize v 0 = y
        unfold Q.Eqv mq ofInt; simp only [add_num, add_den, mul_num, mul_den]; push_cast; iring
  have hl0 : R.Le (R.ofQ 0) (ℓ + R.ofQ 1) := R.add_nonneg' h0 (R.ofQ_le (by decide))
  have hE0 : R.Le (R.ofQ 0) E := R.le_trans (R.ofQ_le (by decide)) hE1
  refine R.le_trans (rmul_le2 hl hl (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) hE0) hl0) ?_
  refine R.le_trans (R.le_of_eqv (RE.eqv [E] (e1 := .mul (.mul (.const (mq (2 * e + 3))) (.var 0))
    (.mul (.const (mq (2 * e + 3))) (.var 0)))
    (e2 := .mul (.const (mq ((2 * e + 3) * (2 * e + 3)))) (.mul (.var 0) (.var 0))) fun v => by
      simp only [RE.ev]; generalize v 0 = y
      unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]; push_cast; iring))
    (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.le_of_eqv hEE))

/-- `(b+1)² ≤ 4(ℓ+1)²`, `b = ⌊log₂(n+1)⌋ + 1`, `ℓ = log(n+1)`. -/
theorem bsq_le (n : Nat) :
    R.Le (R.ofQ (mq ((Nat.log2 (n + 1) + 1 + 1) * (Nat.log2 (n + 1) + 1 + 1))))
      (R.ofQ 4 * ((R.lnat n + R.ofQ 1) * (R.lnat n + R.ofQ 1))) := by
  have h := bits_le_log n
  have hb : R.Le (R.ofQ (mq (Nat.log2 (n + 1) + 1 + 1))) (R.ofQ 2 * (R.lnat n + R.ofQ 1)) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (mq (Nat.log2 (n + 1) + 1 + 1)))
      (e2 := .add (.const (mq (Nat.log2 (n + 1)))) (.const 2)) fun _ => by
        simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [add_num, add_den, show (2 : Q).num = 2 from rfl,
          show (2 : Q).den = 1 from rfl]; push_cast; iring))
      (R.le_trans (R.add_le_add h (R.le_refl _)) (R.le_of_eqv (RE.eqv [R.lnat n]
        (e1 := .add (.mul (.const 2) (.var 0)) (.const 2)) (e2 := .mul (.const 2) (.add (.var 0) (.const 1)))
        fun v => by qr2)))
  have hb0 : R.Le (R.ofQ 0) (R.ofQ (mq (Nat.log2 (n + 1) + 1 + 1))) := R.ofQ_le (ofInt_nonneg _)
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (mq ((Nat.log2 (n + 1) + 1 + 1) * (Nat.log2 (n + 1) + 1 + 1))))
    (e2 := .mul (.const (mq (Nat.log2 (n + 1) + 1 + 1))) (.const (mq (Nat.log2 (n + 1) + 1 + 1)))) fun _ => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]; push_cast; iring))
    (R.le_trans (rmul_le2 hb hb (R.mul_nonneg (R.ofQ_le (by decide)) (R.add_nonneg' (R.lnat_nonneg n)
      (R.ofQ_le (by decide)))) hb0) (R.le_of_eqv ?_))
  exact RE.eqv [R.lnat n] (e1 := .mul (.mul (.const 2) (.add (.var 0) (.const 1))) (.mul (.const 2) (.add (.var 0) (.const 1))))
    (e2 := .mul (.const 4) (.mul (.add (.var 0) (.const 1)) (.add (.var 0) (.const 1)))) fun v => by qr2

theorem q_half_le (n : Nat) : Q.Le (Q.abs (mq (2 * n + 3) * invSucc 1 - mq (n + 1))) 1 := by
  have e : Q.Eqv (mq (2 * n + 3) * invSucc 1 - mq (n + 1)) (invSucc 1) := by
    unfold Q.Eqv mq ofInt invSucc; simp only [Q.sub_def, add_num, add_den, mul_num, mul_den, neg_num, neg_den]
    push_cast; iring
  exact Q.le_trans (Q.le_of_eqv (Q.eqv_trans (Q.abs_respects e) (Q.abs_of_nonneg (invSucc_nonneg 1))))
    (invSucc_le_one 1)

theorem rpow_eqv (θ : Q) (n : Nat) : R.Eqv (R.rpowNeg (-R.ofQ θ) n) (R.exp (R.ofQ θ * R.lnat n)) :=
  R.exp_respects (RE.eqv [R.lnat n] (e1 := .neg (.mul (.neg (.const θ)) (.var 0))) (e2 := .mul (.const θ) (.var 0))
    fun v => by qr2)

/-- **Zero-free half-plane ⇒ power saving**, with the explicit contour parameters. -/
theorem zfh_power_saving' {σ0 : Q} {m0 j m : Nat} (hh : Q.Le (invSucc 1) (sLo σ0 m0 m)) (h3 : Q.Le (sLo σ0 m0 m) 3)
    (K0 : Nat)
    (hK0 : ∀ (T : Nat) {s : Cx} {j' S' : Nat} (hs' : ZStrip j' s) (hS' : R.Le (norm s) (R.ofQ (mq S'))),
      R.Le (R.ofQ (sLo σ0 m0 m)) s.re → R.Le (R.abs s.im) (R.ofQ (mq T)) →
      R.Le (R.ofQ (invSucc (K0 + kCov j m T))) (norm (zeta1 j' S' s hs' hS')))
    (K' : Nat)
    (hK' : ∀ (T : Nat) {s : Cx} {j' S' : Nat} (hs' : ZStrip j' s) (hS' : R.Le (norm s) (R.ofQ (mq S'))),
      R.Le (R.ofQ (sLo σ0 m0 m)) s.re → R.Le s.re (R.ofQ 2) → R.Le (R.abs s.im) (R.ofQ (mq T)) →
      R.Le (norm (zeta1D j' S' s hs' hS')) (R.ofQ (mq (K' * (Nat.log2 (T + 6) + 1 + 1))) * norm (zeta1 j' S' s hs' hS')))
    (mP jc E1 : Nat) (hσc : Q.Lt (σ1 (sLo σ0 m0 m) mP) (cj jc))
    (hw1 : Q.Le (mq 4 * rho mP + invSucc (32 * mP + 31)) 1)
    (hE1a : Q.Lt (σ1 (sLo σ0 m0 m) mP) (1 + -invSucc E1)) (hE1b : Q.Lt (1 + invSucc E1) (cj jc))
    (hσ1 : Q.Le (σ1 (sLo σ0 m0 m) mP) 1) (e : Nat) :
    PNTPowerSaving (R.ofQ (σ1 (sLo σ0 m0 m) mP + invSucc e)) := by
  have hσ0 : Q.Le 0 (σ1 (sLo σ0 m0 m) mP) :=
    Q.le_trans (Q.le_trans (invSucc_nonneg 1) hh) (le_add_of_nonneg_right (Q.add_nonneg (w4_nonneg _) (invSucc_nonneg _)))
  refine ⟨16128 * (K' + SBk jc + E1 + 1) * ((2 * e + 3) * (2 * e + 3)) + 1, fun n => ?_⟩
  have r1 := psi_rate_b hh h3 K0 hK0 K' hK' mP jc E1 hσc hw1 hE1a hE1b n
  have hEσ := expσ_le n hσ0 hσ1
  have hM := mq_mono (Mb_le K' E1 jc (Nat.log2 (n + 1) + 1))
  have hb := bsq_le n
  have hsq := sq_le_exp e (R.lnat_nonneg n)
  have hℓ0 := R.lnat_nonneg n
  refine R.le_trans ?_ (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.le_of_eqv (R.eqv_symm (rpow_eqv _ n))))
  -- `x = (2n+3)/2`, `|x − (n+1)| = 1/2 ≤ 1`
  have hx := exp_xlog n
  have hθ0 : R.Le (R.ofQ 0) (R.ofQ (σ1 (sLo σ0 m0 m) mP + invSucc e) * R.lnat n) :=
    R.mul_nonneg (R.ofQ_le (Q.add_nonneg hσ0 (invSucc_nonneg _))) hℓ0
  have hθ1 := exp_ge_one hθ0
  have hxn : R.Le (R.abs (R.exp (xlog n) + -R.ofQ (mq (n + 1)))) (R.ofQ 1) :=
    R.le_of_eqv_of_le (R.abs_respects (R.add_respects hx (R.eqv_refl _))) (R.abs_ofQ_sub_le (q_half_le n))
  -- `|ψ − x| ≤ M(b) x^{σ₁}`
  have hA : R.Le (R.abs (psiN n + -R.exp (xlog n)))
      (R.ofQ (mq (Mb K' E1 jc (Nat.log2 (n + 1) + 1))) * R.exp (R.ofQ (σ1 (sLo σ0 m0 m) mP) * xlog n)) := by
    have h4 : R.Le (R.abs (psiN n + -R.exp (xlog n))) (R.ofQ 4 * R.abs (R.exp (xlog n) + -psiN n)) :=
      R.le_trans (R.le_of_eqv (R.eqv_trans (R.eqv_symm (R.abs_neg_eqv _)) (R.abs_respects (RE.eqv [psiN n, R.exp (xlog n)]
        (e1 := .neg (.add (.var 0) (.neg (.var 1)))) (e2 := .add (.var 1) (.neg (.var 0))) fun v => by qr2))))
        (R.le_trans (R.le_of_eqv (RE.eqv [R.abs (R.exp (xlog n) + -psiN n)] (e1 := .var 0)
          (e2 := .mul (.const 1) (.var 0)) fun v => by qr2)) (R.mul_le_mul_nonneg (R.ofQ_le (by decide)) (R.abs_nonneg _)))
    exact R.le_trans h4 r1
  have hEσ0 := R.exp_nonneg (R.ofQ (σ1 (sLo σ0 m0 m) mP) * xlog n)
  have hexp : R.Eqv (R.exp (R.ofQ (invSucc e) * R.lnat n) * R.exp (R.ofQ (σ1 (sLo σ0 m0 m) mP) * R.lnat n))
      (R.exp (R.ofQ (σ1 (sLo σ0 m0 m) mP + invSucc e) * R.lnat n)) :=
    R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.exp_respects (RE.eqv [R.lnat n]
      (e1 := .add (.mul (.const (invSucc e)) (.var 0)) (.mul (.const (σ1 (sLo σ0 m0 m) mP)) (.var 0)))
      (e2 := .mul (.const (σ1 (sLo σ0 m0 m) mP + invSucc e)) (.var 0)) fun v => by qr2))
  have hEe0 := R.exp_nonneg (R.ofQ (invSucc e) * R.lnat n)
  have hEs0 := R.exp_nonneg (R.ofQ (σ1 (sLo σ0 m0 m) mP) * R.lnat n)
  generalize R.exp (R.ofQ (σ1 (sLo σ0 m0 m) mP) * xlog n) = Eσ at hEσ hA hEσ0
  generalize R.exp (R.ofQ (σ1 (sLo σ0 m0 m) mP + invSucc e) * R.lnat n) = Eθ at hexp hθ1 ⊢
  generalize R.exp (R.ofQ (invSucc e) * R.lnat n) = Ee at hexp hsq hEe0
  generalize R.exp (R.ofQ (σ1 (sLo σ0 m0 m) mP) * R.lnat n) = Es at hexp hEσ hEs0
  generalize R.lnat n = ℓ at hsq hb hℓ0
  -- `M(b) x^{σ₁} ≤ C₀ x^{σ₁+ε}`
  have hL0 : R.Le (R.ofQ 0) ((ℓ + R.ofQ 1) * (ℓ + R.ofQ 1)) :=
    R.mul_nonneg (R.add_nonneg' hℓ0 (R.ofQ_le (by decide))) (R.add_nonneg' hℓ0 (R.ofQ_le (by decide)))
  have s2 : R.Le (R.ofQ (mq (2016 * (K' + SBk jc + E1 + 1) * ((Nat.log2 (n + 1) + 1 + 1) * (Nat.log2 (n + 1) + 1 + 1)))))
      (R.ofQ (mq (2016 * (K' + SBk jc + E1 + 1))) * (R.ofQ 4 * (R.ofQ (mq ((2 * e + 3) * (2 * e + 3))) * Ee))) := by
    refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (mq (2016 * (K' + SBk jc + E1 + 1) *
        ((Nat.log2 (n + 1) + 1 + 1) * (Nat.log2 (n + 1) + 1 + 1)))))
      (e2 := .mul (.const (mq (2016 * (K' + SBk jc + E1 + 1))))
        (.const (mq ((Nat.log2 (n + 1) + 1 + 1) * (Nat.log2 (n + 1) + 1 + 1))))) fun _ => by
          simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]; iring))
      (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.le_trans hb (R.mul_le_mul_left' (R.ofQ_le (by decide)) hsq)))
  have s1 : R.Le (R.abs (psiN n + -R.exp (xlog n)))
      (R.ofQ (mq (16128 * (K' + SBk jc + E1 + 1) * ((2 * e + 3) * (2 * e + 3)))) * Eθ) := by
    refine R.le_trans hA (R.le_trans (rmul_le2 (R.le_trans hM s2) hEσ (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _))
      (R.mul_nonneg (R.ofQ_le (by decide)) (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) hEe0))) hEσ0) ?_)
    refine R.le_trans (R.le_of_eqv (RE.eqv [Ee, Es]
      (e1 := .mul (.mul (.const (mq (2016 * (K' + SBk jc + E1 + 1)))) (.mul (.const 4)
        (.mul (.const (mq ((2 * e + 3) * (2 * e + 3)))) (.var 0)))) (.mul (.const 2) (.var 1)))
      (e2 := .mul (.const (mq (16128 * (K' + SBk jc + E1 + 1) * ((2 * e + 3) * (2 * e + 3))))) (.mul (.var 0) (.var 1)))
      fun v => by
        simp only [RE.ev]; generalize v 0 = a; generalize v 1 = b
        unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, show (4 : Q).num = 4 from rfl,
          show (4 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl]
        iring)) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.le_of_eqv hexp))
  -- the triangle inequality and `1 ≤ x^{θ}`
  refine R.le_trans (R.abs_le_sub_add _ (R.exp (xlog n) + -R.ofQ (mq (n + 1)))) ?_
  refine R.le_trans (R.add_le_add (R.le_of_eqv_of_le (R.abs_respects (RE.eqv [psiN n, R.exp (xlog n)]
    (e1 := .add (.add (.var 0) (.neg (.const (mq (n + 1))))) (.neg (.add (.var 1) (.neg (.const (mq (n + 1)))))))
    (e2 := .add (.var 0) (.neg (.var 1))) fun v => by qr2)) s1) (R.le_trans hxn hθ1)) (R.le_of_eqv ?_)
  exact RE.eqv [Eθ] (e1 := .add (.mul (.const (mq (16128 * (K' + SBk jc + E1 + 1) * ((2 * e + 3) * (2 * e + 3)))))
      (.var 0)) (.var 0))
    (e2 := .mul (.const (mq (16128 * (K' + SBk jc + E1 + 1) * ((2 * e + 3) * (2 * e + 3)) + 1))) (.var 0)) fun v => by
      simp only [RE.ev]; generalize v 0 = a
      unfold Q.Eqv mq ofInt; simp only [add_num, add_den, mul_num, mul_den]; iring

/-! ## The clean statement -/

theorem pns_mono {a b : Q} (h : PNTPowerSaving (R.ofQ a)) (hab : Q.Le a b) : PNTPowerSaving (R.ofQ b) := by
  obtain ⟨C, hC⟩ := h
  exact ⟨C, fun n => R.le_trans (hC n) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
    (R.le_of_eqv_of_le (rpow_eqv a n) (R.le_trans (R.exp_mono (R.mul_le_mul_nonneg (R.ofQ_le hab) (R.lnat_nonneg n)))
      (R.le_of_eqv (R.eqv_symm (rpow_eqv b n))))))⟩

theorem small_eqv (σ0 : Q) (M : Nat) :
    Q.Eqv (σ1 (sLo σ0 M M) M + invSucc M) (σ0 + (mq 10 + invSucc 15) * invSucc M) := by
  unfold σ1 sLo thS mq ofInt rho invSucc
  unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den]; push_cast; iring

theorem q_d11 (d : Q) (h : 0 < d.num) : Q.Le ((mq 10 + invSucc 15) * invSucc (11 * d.den)) d := by
  unfold Q.Le mq ofInt invSucc; simp only [add_num, add_den, mul_num, mul_den]; push_cast
  have hd := d.den_pos
  have h1 := Int.mul_le_mul_of_nonneg_right (show (1 : Int) ≤ d.num by omega)
    (show (0 : Int) ≤ 11 * (d.den : Int) + 1 by omega)
  iring_nf; iring_nf at h1; omega

theorem q_sub_pos {σ0 θ : Q} (h : Q.Lt σ0 θ) : 0 < (θ + -σ0).num := by
  unfold Q.Lt at h; simp only [add_num, neg_num, neg_den]; iring_nf; iring_nf at h; omega

theorem q_inv_den_le (d : Q) (h : 0 < d.num) : Q.Le (invSucc d.den) d := by
  unfold Q.Le invSucc; have := d.den_pos; push_cast
  have h1 := Int.mul_le_mul_of_nonneg_right (show (1 : Int) ≤ d.num by omega) (show (0 : Int) ≤ (d.den : Int) + 1 by omega)
  iring_nf; iring_nf at h1; omega

theorem q_lt_of_add {a θ : Q} (M : Nat) (h : Q.Le (a + invSucc M) θ) : Q.Lt a θ := by
  refine Q.lt_of_lt_of_le ?_ h
  unfold Q.Lt invSucc; simp only [add_num, add_den]; push_cast
  have hd := a.den_pos
  have := Int.mul_pos (show (0 : Int) < a.den by omega) (show (0 : Int) < a.den by omega)
  iring_nf; iring_nf at this; omega

/-- **A uniformly zero-free half-plane `Re s > σ₀` gives a power saving with every exponent `θ > σ₀`** (for
`1/2 ≤ σ₀ < θ < 1`): `|ψ(n+1) − (n+1)| ≤ C (n+1)^θ`. -/
theorem zfh_power_saving {σ0 θ : Q} (hz : ZeroFreeHalfPlaneU (R.ofQ σ0)) (hhalf : Q.Le (invSucc 1) σ0)
    (hθ : Q.Lt σ0 θ) (hθ1 : Q.Lt θ 1) : PNTPowerSaving (R.ofQ θ) := by
  have hdp := q_sub_pos hθ
  have hep := q_sub_pos hθ1
  obtain ⟨M, hM⟩ : ∃ M, M = 11 * (θ + -σ0).den := ⟨_, rfl⟩
  obtain ⟨E1, hE1⟩ : ∃ E1, E1 = (1 + -θ).den := ⟨_, rfl⟩
  have hM11 : 11 ≤ M := by have := (θ + -σ0).den_pos; omega
  -- `σ₁ + 1/(M+1) ≤ θ`
  have hsum : Q.Le (σ1 (sLo σ0 M M) M + invSucc M) θ := by
    refine Q.le_of_eqv_of_le (Q.eqv_symm (small_eqv σ0 M)) (Q.le_trans (Q.add_le_add (Q.le_refl σ0)
      (show Q.Le ((mq 10 + invSucc 15) * invSucc M) (θ + -σ0) by rw [hM]; exact q_d11 _ hdp)) (Q.le_of_eqv (by qcv)))
  have hσθ := q_lt_of_add M hsum
  have hE1le : Q.Le (invSucc E1) (1 + -θ) := by rw [hE1]; exact q_inv_den_le _ hep
  have hθE : Q.Le θ (1 + -invSucc E1) := Q.le_of_eqv_of_le (show Q.Eqv (θ + invSucc E1 + -invSucc E1) θ by qcv)
    (Q.add_le_add (Q.le_of_le_of_eqv (Q.add_le_add (Q.le_refl θ) hE1le) (show Q.Eqv (θ + (1 + -θ)) 1 by qcv))
      (Q.le_refl _))
  have hσ1lt1 : Q.Lt (σ1 (sLo σ0 M M) M) 1 := Q.lt_trans hσθ hθ1
  have hσ1le1 : Q.Le (σ1 (sLo σ0 M M) M) 1 := Q.le_of_lt hσ1lt1
  -- the lower pieces of `σ₁`
  have hsm : Q.Le (sLo σ0 M M) (σ1 (sLo σ0 M M) M) :=
    le_add_of_nonneg_right (Q.add_nonneg (w4_nonneg _) (invSucc_nonneg _))
  have hLs : Q.Le (σ0 + invSucc M) (sLo σ0 M M) :=
    Q.le_trans (le_add_of_nonneg_right (w4_nonneg _)) (le_add_of_nonneg_right
      (Q.mul_nonneg (invSucc_nonneg _) (invSucc_nonneg _)))
  have hh : Q.Le (invSucc 1) (sLo σ0 M M) := Q.le_trans hhalf (Q.le_trans (le_add_of_nonneg_right (invSucc_nonneg _)) hLs)
  have h3 : Q.Le (sLo σ0 M M) 3 := Q.le_trans hsm (Q.le_trans hσ1le1 (by decide))
  have hj : Q.Le (invSucc 1) (σ0 + invSucc M) := Q.le_trans hhalf (le_add_of_nonneg_right (invSucc_nonneg _))
  have h0 : Q.Le 0 (σ0 + invSucc M) := Q.le_trans (invSucc_nonneg 1) hj
  have h1 : Q.Le (σ0 + invSucc M) 1 := Q.le_trans hLs (Q.le_trans hsm hσ1le1)
  have hm : Q.Le (mq 4 * rho M) 1 := by
    unfold Q.Le mq ofInt rho invSucc; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl,
      show (1 : Q).den = 1 from rfl]; push_cast; omega
  have hw1 : Q.Le (mq 4 * rho M + invSucc (32 * M + 31)) 1 := by
    unfold Q.Le mq ofInt rho invSucc; simp only [add_num, add_den, mul_num, mul_den, show (1 : Q).num = 1 from rfl,
      show (1 : Q).den = 1 from rfl]; push_cast
    have hM' : ((11 : Nat) : Int) ≤ (M : Int) := Int.ofNat_le.mpr hM11
    have h2 := Int.mul_le_mul_of_nonneg_right hM' (Int.natCast_nonneg M)
    push_cast at hM' h2; iring_nf; iring_nf at h2; omega
  obtain ⟨K0, hK0⟩ := zeta_cover hz (j := 1) hj h0 h1 hm
  obtain ⟨K', hK'⟩ := zeta_ld_log hz (j := 1) hj h0 h1 hm
  have hE1pos : 1 ≤ E1 := by rw [hE1]; exact (1 + -θ).den_pos
  have hσc : Q.Lt (σ1 (sLo σ0 M M) M) (cj 0) := Q.lt_trans hσ1lt1 (by unfold cj invSucc; decide)
  have hE1a : Q.Lt (σ1 (sLo σ0 M M) M) (1 + -invSucc E1) := Q.lt_of_lt_of_le hσθ hθE
  have hE1b : Q.Lt (1 + invSucc E1) (cj 0) := by
    unfold cj Q.Lt invSucc; simp only [add_num, add_den, show (1 : Q).num = 1 from rfl,
      show (1 : Q).den = 1 from rfl]; push_cast; omega
  exact pns_mono (zfh_power_saving' hh h3 K0 hK0 K' hK' M 0 E1 hσc hw1 hE1a hE1b hσ1le1 M) hsum


end Cx

end TDLean.Constructive
