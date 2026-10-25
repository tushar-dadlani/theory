/-
  TDLean.Constructive.CxPiLi -- **W379: `π(N) = Li(N) + O(N·exp(−c√log N))`, explicit and unconditional**.

  With `Li(N) = Σ_{2 ≤ k ≤ N} 1/log k` (`Cx.liS`, the logarithmic integral as a sum; it differs from
  `∫₂^N dt/log t` by less than `1/log 2`) and `D(k) = θ(k) − (k − 1)`:
  * `Cx.pi_li_id`: **partial summation**, exactly:
    `π(N) − Li(N) = D(N)/log N + Σ_{2 ≤ k < N} D(k)·(1/log k − 1/log(k+1))`;
  * `Cx.fl_anti`, `Cx.wsum_tel`: the weights are `≥ 0` and telescope to `1/log 2 − 1/log N ≤ 2`;
  * `Cx.Dt_bound`: `|D(k)| ≤ M₁ + M₂` for every `k ≤ N`, `M₁` from `θ(k) ≤ k log k` below the threshold
    `K₀ = 2^{12K_d(m+1)²+1}`, `M₂` from `Cx.theta_unif` above it;
  * **`Cx.pi_li`**: `|π(N) − Li(N)| ≤ 4(M₁ + M₂)`, and **`Cx.pi_li_sqrt`** with the parameters `Cx.uP0`.
  With `K₀² ≤ N` and `m + 1 ≍ √log N` this is **`π(N) = Li(N) + O(N·exp(−c√log N))`**.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxThetaRate
import TDLean.Constructive.CxPNTPi

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ### `1/log k` -/

/-- **`1/log k`** (for `k ≥ 2`; clamped below at `1/2`). -/
def fl (k : Nat) : R := R.invC 1 (R.lnat (k - 1))

theorem lnat_ge_half' {k : Nat} (hk : 1 ≤ k) : R.Le (R.ofQ (invSucc 1)) (R.lnat k) :=
  R.le_trans R.lnat_one_ge (R.lnat_le hk)

theorem fl_mul {k : Nat} (hk : 2 ≤ k) : R.Eqv (R.lnat (k - 1) * fl k) (R.ofQ 1) :=
  R.mul_invC (lnat_ge_half' (by omega))

theorem fl_nonneg (k : Nat) : R.Le (R.ofQ 0) (fl k) := by
  unfold fl R.invC; exact R.inv_nonneg _ _

theorem fl_le2 (k : Nat) : R.Le (fl k) (R.ofQ (mq 2)) :=
  R.le_trans (R.le_abs_self' _) (R.invC_bound 1 _)

/-- **`1/log` is decreasing.** -/
theorem fl_anti {a b : Nat} (ha : 2 ≤ a) (hab : a ≤ b) : R.Le (fl b) (fl a) := by
  have hx := fl_mul ha
  have hy := fl_mul (show 2 ≤ b by omega)
  have hxy : R.Le (R.lnat (a - 1)) (R.lnat (b - 1)) := R.lnat_le (by omega)
  have e1 : R.Eqv (fl b) ((R.lnat (a - 1) * fl b) * fl a) :=
    R.eqv_trans (RE.eqv [fl b] (e1 := .var 0) (e2 := .mul (.var 0) (.const 1)) fun v => by qr2)
      (R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.eqv_symm hx))
        (RE.eqv [fl b, R.lnat (a - 1), fl a] (e1 := .mul (.var 0) (.mul (.var 1) (.var 2)))
          (e2 := .mul (.mul (.var 1) (.var 0)) (.var 2)) fun v => by qr2))
  refine R.le_of_eqv_of_le e1 (R.le_trans (R.mul_le_mul_nonneg (R.mul_le_mul_nonneg hxy (fl_nonneg b))
    (fl_nonneg a)) (R.le_of_eqv ?_))
  exact R.eqv_trans (R.mul_respects hy (R.eqv_refl _)) (RE.eqv [fl a] (e1 := .mul (.const 1) (.var 0))
    (e2 := .var 0) fun v => by qr2)

/-! ### The sums -/

/-- **`Li(N) = Σ_{2 ≤ k ≤ N} 1/log k`.** -/
def liS : Nat → R
  | 0 => R.ofQ 0
  | 1 => R.ofQ 0
  | N + 2 => liS (N + 1) + fl (N + 2)

/-- `D(k) = θ(k) − (k − 1)`. -/
abbrev Dt (k : Nat) : R := R.theta k + -R.ofQ (mq k) + R.ofQ 1

/-- The weight `1/log k − 1/log(k+1) ≥ 0`. -/
abbrev wlg (k : Nat) : R := fl k + -fl (k + 1)

/-- `Σ_{2 ≤ k < n+2} D(k)·w(k)`. -/
def Spl (n : Nat) : R := R.fsum (fun j => Dt (j + 2) * wlg (j + 2)) n

theorem wlg_nonneg (k : Nat) (hk : 2 ≤ k) : R.Le (R.ofQ 0) (wlg k) :=
  R.le_trans (R.le_of_eqv (RE.eqv [fl (k + 1)] (e1 := .const 0) (e2 := .add (.var 0) (.neg (.var 0)))
    fun v => by qr2)) (R.add_le_add (fl_anti hk (Nat.le_succ k)) (R.le_refl _))

theorem mq_add_R (a b : Nat) : R.Eqv (R.ofQ (mq (a + b))) (R.ofQ (mq a) + R.ofQ (mq b)) :=
  RE.eqv [] (e1 := .const (mq (a + b))) (e2 := .add (.const (mq a)) (.const (mq b))) fun v => by qrpr

/-- The algebra of one step of partial summation. -/
theorem abel_step {pi0 pi1 li0 li1 th0 th1 x0 x1 f2 f3 S d e : R}
    (ih : R.Eqv (pi0 + -li0) ((th0 + -x0 + R.ofQ 1) * f2 + S)) (hpi : R.Eqv pi1 (pi0 + d))
    (hli : R.Eqv li1 (li0 + f3)) (hth : R.Eqv th1 (th0 + e)) (hx : R.Eqv x1 (x0 + R.ofQ 1))
    (hd : R.Eqv (e * f3) d) :
    R.Eqv (pi1 + -li1) ((th1 + -x1 + R.ofQ 1) * f3 + (S + (th0 + -x0 + R.ofQ 1) * (f2 + -f3))) := by
  refine R.eqv_trans (R.add_respects hpi (R.neg_respects hli)) ?_
  refine R.eqv_trans (RE.eqv [pi0, li0, d, f3] (e1 := .add (.add (.var 0) (.var 2)) (.neg (.add (.var 1) (.var 3))))
    (e2 := .add (.add (.add (.var 0) (.neg (.var 1))) (.var 2)) (.neg (.var 3))) fun v => by qr2) ?_
  refine R.eqv_trans (R.add_respects (R.add_respects ih (R.eqv_symm hd)) (R.eqv_refl _)) ?_
  refine R.eqv_trans ?_ (R.add_respects (R.mul_respects (R.add_respects (R.add_respects (R.eqv_symm hth)
    (R.neg_respects (R.eqv_symm hx))) (R.eqv_refl _)) (R.eqv_refl _)) (R.eqv_refl _))
  exact RE.eqv [th0, x0, f2, S, e, f3]
    (e1 := .add (.add (.add (.mul (.add (.add (.var 0) (.neg (.var 1))) (.const 1)) (.var 2)) (.var 3))
      (.mul (.var 4) (.var 5))) (.neg (.var 5)))
    (e2 := .add (.mul (.add (.add (.add (.var 0) (.var 4)) (.neg (.add (.var 1) (.const 1)))) (.const 1)) (.var 5))
      (.add (.var 3) (.mul (.add (.add (.var 0) (.neg (.var 1))) (.const 1)) (.add (.var 2) (.neg (.var 5))))))
    fun v => by qr2

theorem theta_two : R.Eqv (R.theta 2) (R.lnat 1) := by
  show R.Eqv ((R.ofQ 0 + cond (isPrimeB 1) (R.lnat 0) (R.ofQ 0)) + cond (isPrimeB 2) (R.lnat 1) (R.ofQ 0)) _
  rw [show isPrimeB 1 = false by decide, show isPrimeB 2 = true by decide]
  exact RE.eqv [R.lnat 1] (e1 := .add (.add (.const 0) (.const 0)) (.var 0)) (e2 := .var 0) fun v => by qr2

/-- **Partial summation**: `π(N) − Li(N) = D(N)/log N + Σ_{2 ≤ k < N} D(k)(1/log k − 1/log(k+1))`, `N = n + 2`. -/
theorem pi_li_id : ∀ n, R.Eqv (piR (n + 2) + -liS (n + 2)) (Dt (n + 2) * fl (n + 2) + Spl n)
  | 0 => by
    have hp2 : primePi 2 = 1 := by decide
    show R.Eqv (R.ofQ (mq (primePi 2)) + -(R.ofQ 0 + fl 2)) ((R.theta 2 + -R.ofQ (mq 2) + R.ofQ 1) * fl 2 + R.ofQ 0)
    rw [hp2]
    have hm : R.Eqv (R.lnat 1 * fl 2) (R.ofQ 1) := fl_mul (k := 2) (by decide)
    refine R.eqv_trans ?_ (R.add_respects (R.mul_respects (R.add_respects (R.add_respects (R.eqv_symm theta_two)
      (R.eqv_refl _)) (R.eqv_refl _)) (R.eqv_refl _)) (R.eqv_refl _))
    refine R.eqv_trans ?_ (R.eqv_symm (RE.eqv [R.lnat 1, fl 2]
      (e1 := .add (.mul (.add (.add (.var 0) (.neg (.const (mq 2)))) (.const 1)) (.var 1)) (.const 0))
      (e2 := .add (.mul (.var 0) (.var 1)) (.neg (.var 1))) fun v => by qrpr))
    refine R.eqv_trans ?_ (R.add_respects (R.eqv_symm hm) (R.eqv_refl _))
    exact RE.eqv [fl 2] (e1 := .add (.const (mq 1)) (.neg (.add (.const 0) (.var 0))))
      (e2 := .add (.const 1) (.neg (.var 0))) fun v => by qrpr
  | n + 1 => by
    have ih := pi_li_id n
    have hx : R.Eqv (R.ofQ (mq (n + 3))) (R.ofQ (mq (n + 2)) + R.ofQ 1) :=
      RE.eqv [] (e1 := .const (mq (n + 3))) (e2 := .add (.const (mq (n + 2))) (.const 1)) fun v => by qrpr
    have hd : R.Eqv (cond (isPrimeB (n + 3)) (R.lnat (n + 2)) (R.ofQ 0) * fl (n + 3))
        (R.ofQ (mq (cond (isPrimeB (n + 3)) 1 0))) := by
      cases isPrimeB (n + 3)
      · exact RE.eqv [fl (n + 3)] (e1 := .mul (.const 0) (.var 0)) (e2 := .const (mq 0)) fun v => by qrpr
      · exact R.eqv_trans (fl_mul (k := n + 3) (by omega)) (R.ofQ_eqv (by decide))
    exact abel_step ih (mq_add_R _ _) (R.eqv_refl _) (R.eqv_refl _) hx hd

/-! ### Bounds -/

theorem fsum_le_lt {f g : Nat → R} : ∀ n, (∀ i, i < n → R.Le (f i) (g i)) → R.Le (R.fsum f n) (R.fsum g n)
  | 0, _ => R.le_refl _
  | n + 1, h => R.add_le_add (fsum_le_lt n fun i hi => h i (by omega)) (h n (by omega))

theorem abs_fsum_le (g : Nat → R) : ∀ n, R.Le (R.abs (R.fsum g n)) (R.fsum (fun j => R.abs (g j)) n)
  | 0 => R.le_of_eqv (R.abs_of_nonneg (R.le_refl _))
  | n + 1 => R.le_trans (R.abs_add_le _ _) (R.add_le_add (abs_fsum_le g n) (R.le_refl _))

/-- **The weights telescope**: `Σ_{2 ≤ k < n+2} w(k) = 1/log 2 − 1/log(n+2)`. -/
theorem wsum_tel : ∀ n, R.Eqv (R.fsum (fun j => wlg (j + 2)) n) (fl 2 + -fl (n + 2))
  | 0 => RE.eqv [fl 2] (e1 := .const 0) (e2 := .add (.var 0) (.neg (.var 0))) fun v => by qr2
  | n + 1 => R.eqv_trans (R.add_respects (wsum_tel n) (R.eqv_refl _))
      (RE.eqv [fl 2, fl (n + 2), fl (n + 3)] (e1 := .add (.add (.var 0) (.neg (.var 1))) (.add (.var 1) (.neg (.var 2))))
        (e2 := .add (.var 0) (.neg (.var 2))) fun v => by qr2)

theorem wsum_le (n : Nat) : R.Le (R.fsum (fun j => wlg (j + 2)) n) (R.ofQ (mq 2)) :=
  R.le_of_eqv_of_le (wsum_tel n) (R.le_trans (R.add_le_add (fl_le2 2) (R.neg_le_neg (fl_nonneg _)))
    (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (mq 2)) (.neg (.const 0))) (e2 := .const (mq 2)) fun v => by simp only [RE.ev]; unfold Q.Eqv; decide)))

/-- **`|π(N) − Li(N)| ≤ 4M`** once `|D(k)| ≤ M` for `2 ≤ k ≤ N = n + 2`. -/
theorem pi_li_gen {n : Nat} {M : R} (hM : ∀ k, 2 ≤ k → k ≤ n + 2 → R.Le (R.abs (Dt k)) M) :
    R.Le (R.abs (piR (n + 2) + -liS (n + 2))) (R.ofQ (mq 4) * M) := by
  have hM0 : R.Le (R.ofQ 0) M := R.le_trans (R.abs_nonneg _) (hM 2 (Nat.le_refl _) (by omega))
  have t1 : R.Le (R.abs (Dt (n + 2) * fl (n + 2))) (M * R.ofQ (mq 2)) :=
    R.le_of_eqv_of_le (R.eqv_trans (R.abs_mul_eqv _ _) (R.mul_respects (R.eqv_refl _) (R.abs_of_nonneg (fl_nonneg _))))
      (rmul_le2 (hM _ (by omega) (Nat.le_refl _)) (fl_le2 _) hM0 (fl_nonneg _))
  have t2 : R.Le (R.abs (Spl n)) (M * R.ofQ (mq 2)) := by
    refine R.le_trans (abs_fsum_le _ n) (R.le_trans (fsum_le_lt (g := fun j => M * wlg (j + 2)) n (fun j hj => ?_)) ?_)
    · exact R.le_of_eqv_of_le (R.eqv_trans (R.abs_mul_eqv _ _) (R.mul_respects (R.eqv_refl _)
        (R.abs_of_nonneg (wlg_nonneg _ (by omega))))) (R.mul_le_mul_nonneg (hM _ (by omega) (by omega))
          (wlg_nonneg _ (by omega)))
    · exact R.le_of_eqv_of_le (R.eqv_symm (R.fsum_smul M _ n)) (R.mul_le_mul_left' hM0 (wsum_le n))
  refine R.le_of_eqv_of_le (R.abs_respects (pi_li_id n)) (R.le_trans (R.abs_add_le _ _)
    (R.le_trans (R.add_le_add t1 t2) (R.le_of_eqv ?_)))
  exact RE.eqv [M] (e1 := .add (.mul (.var 0) (.const (mq 2))) (.mul (.var 0) (.const (mq 2))))
    (e2 := .mul (.const (mq 4)) (.var 0)) fun v => by qrpr

/-! ### `|D(k)|` below and above the threshold -/

theorem abs_sub_le_add {a b : R} (ha : R.Le (R.ofQ 0) a) (hb : R.Le (R.ofQ 0) b) :
    R.Le (R.abs (a + -b)) (a + b) := by
  have hnb : R.Le (-b) b := R.le_trans (R.le_trans (R.neg_le_neg hb) (R.le_of_eqv (RE.eqv []
    (e1 := .neg (.const 0)) (e2 := .const 0) fun v => by qr2))) hb
  have hna : R.Le (-a) a := R.le_trans (R.le_trans (R.neg_le_neg ha) (R.le_of_eqv (RE.eqv []
    (e1 := .neg (.const 0)) (e2 := .const 0) fun v => by qr2))) ha
  refine R.abs_le_of_both (R.add_le_add (R.le_refl _) hnb) (R.le_trans (R.le_of_eqv (RE.eqv [a, b]
    (e1 := .neg (.add (.var 0) (.neg (.var 1)))) (e2 := .add (.var 1) (.neg (.var 0))) fun v => by qr2))
    (R.le_trans (R.add_le_add (R.le_refl b) hna) (R.le_of_eqv (RE.eqv [a, b] (e1 := .add (.var 1) (.var 0))
      (e2 := .add (.var 0) (.var 1)) fun v => by qr2))))

theorem Dt_abs_le (k : Nat) : R.Le (R.abs (Dt k)) (R.abs (R.theta k + -R.ofQ (mq k)) + R.ofQ 1) :=
  R.le_trans (R.abs_add_le _ _) (R.add_le_add (R.le_refl _) (R.le_of_eqv (R.abs_of_nonneg (R.ofQ_le (by decide)))))

theorem theta_nonneg (k : Nat) : R.Le (R.ofQ 0) (R.theta k) := by
  have h := R.theta_mono 0 k; rw [Nat.zero_add] at h; exact h

/-- **Below the threshold**: `|D(k)| ≤ K blen K + K + 1` for `k < K` (from `θ(k) ≤ π(k) log(k+1)`). -/
theorem Dt_low {k K : Nat} (hk : k < K) : R.Le (R.abs (Dt k)) (R.ofQ (mq (K * blen K + K + 1))) := by
  have hth : R.Le (R.theta k) (R.ofQ (mq (K * blen K))) := by
    refine R.le_trans (theta_le_pi k) (R.le_trans (rmul_le2 (mq_cast_le (Nat.le_trans (primePi_le k)
      (Nat.le_of_lt hk))) (lnat_le_pow2 (Nat.le_trans (show k + 1 ≤ K by omega) (Nat.le_of_lt (lt_blen K))))
      (R.ofQ_le (ofInt_nonneg _)) (R.lnat_nonneg k)) (R.le_of_eqv (R.eqv_symm (mq_mul_eqv _ _))))
  refine R.le_trans (Dt_abs_le k) (R.le_trans (R.add_le_add (R.le_trans (abs_sub_le_add (theta_nonneg k)
    (R.ofQ_le (ofInt_nonneg _))) (R.add_le_add hth (mq_cast_le (Nat.le_of_lt hk)))) (R.le_refl _)) (R.le_of_eqv ?_))
  exact RE.eqv [] (e1 := .add (.add (.const (mq (K * blen K))) (.const (mq K))) (.const 1))
    (e2 := .const (mq (K * blen K + K + 1))) fun v => by qrpr

/-- **Above the threshold**: `|D(k)| ≤ N((48K_E+2)blen(2N)² + 48K_E(m+1)³ + 1)/2^r + 1` for
  `2^{12K_d(m+1)²+1} ≤ k ≤ N` (from `Cx.theta_unif`). -/
theorem Dt_high (P : UPar) {m r k N : Nat} (hm : 4 ≤ m) (hr1 : 1 ≤ r) (hr : 2 * r ≤ m)
    (hK : 2 ^ (12 * gKdU P * (m + 1) ^ 2 + 1) ≤ k) (hkN : k ≤ N) :
    R.Le (R.abs (Dt k)) (R.ofQ ⟨((N * ((48 * gKEU P + 2) * blen (2 * N) ^ 2 + 48 * gKEU P * (m + 1) ^ 3 + 1) : Nat) : Int),
      2 ^ r, Nat.two_pow_pos r⟩ + R.ofQ 1) := by
  have h1 : 1 ≤ k := Nat.le_trans (Nat.one_le_two_pow) hK
  have t := theta_unif P (n := k - 1) hm hr1 hr (by omega)
  rw [show k - 1 + 1 = k by omega] at t
  refine R.le_trans (Dt_abs_le k) (R.add_le_add (R.le_trans t (R.ofQ_le (qnum_le _ (Nat.mul_le_mul hkN
    (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (blen_mono (by omega)) 2)) _) 1))))) (R.le_refl _))

/-- **`|π(N) − Li(N)| ≤ 4(M₁ + M₂)`**, `N = n + 2`, `K₀ = 2^{12K_d(m+1)²+1}`, `M₁ = K₀ blen K₀ + K₀ + 1`,
  `M₂ = N((48K_E+2)blen(2N)² + 48K_E(m+1)³ + 1)/2^r + 1`, for every `m ≥ 4`, `1 ≤ r`, `2r ≤ m`. -/
theorem pi_li (P : UPar) {m r n : Nat} (hm : 4 ≤ m) (hr1 : 1 ≤ r) (hr : 2 * r ≤ m) :
    R.Le (R.abs (piR (n + 2) + -liS (n + 2)))
      (R.ofQ (mq 4) * (R.ofQ (mq (2 ^ (12 * gKdU P * (m + 1) ^ 2 + 1) * blen (2 ^ (12 * gKdU P * (m + 1) ^ 2 + 1))
          + 2 ^ (12 * gKdU P * (m + 1) ^ 2 + 1) + 1)) +
        (R.ofQ ⟨(((n + 2) * ((48 * gKEU P + 2) * blen (2 * (n + 2)) ^ 2 + 48 * gKEU P * (m + 1) ^ 3 + 1) : Nat) : Int),
          2 ^ r, Nat.two_pow_pos r⟩ + R.ofQ 1))) := by
  refine pi_li_gen fun k _ hkN => ?_
  have hM1 : R.Le (R.ofQ 0) (R.ofQ (mq (2 ^ (12 * gKdU P * (m + 1) ^ 2 + 1) * blen (2 ^ (12 * gKdU P * (m + 1) ^ 2 + 1))
      + 2 ^ (12 * gKdU P * (m + 1) ^ 2 + 1) + 1))) := R.ofQ_le (ofInt_nonneg _)
  have hM2 : R.Le (R.ofQ 0) (R.ofQ ⟨(((n + 2) * ((48 * gKEU P + 2) * blen (2 * (n + 2)) ^ 2 + 48 * gKEU P * (m + 1) ^ 3 + 1) : Nat) : Int),
      2 ^ r, Nat.two_pow_pos r⟩ + R.ofQ 1) :=
    R.add_nonneg' (R.ofQ_le (by unfold Q.Le; simp only [show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; omega))
      (R.ofQ_le (by decide))
  cases Nat.decLt k (2 ^ (12 * gKdU P * (m + 1) ^ 2 + 1)) with
  | isTrue hlt =>
    exact R.le_trans (Dt_low hlt) (R.le_trans (R.le_of_eqv (RE.eqv [_] (e1 := .var 0) (e2 := .add (.var 0) (.const 0))
      fun v => by qr2)) (R.add_le_add (R.le_refl _) hM2))
  | isFalse hge =>
    exact R.le_trans (Dt_high P hm hr1 hr (Nat.le_of_not_lt hge) hkN) (R.le_trans (R.le_of_eqv (RE.eqv [_]
      (e1 := .var 0) (e2 := .add (.const 0) (.var 0)) fun v => by qr2)) (R.add_le_add hM1 (R.le_refl _)))

/-- **`π(N) = Li(N) + O(N·exp(−c√log N))`, unconditionally**: `Cx.pi_li` with the parameters `Cx.uP0`. With
  `K₀² ≤ N`, `m + 1 ≍ √log N` and `r = ⌊m/2⌋`, the bound is `O(N·log²N·2^{−m/2})`. -/
theorem pi_li_sqrt {m r n : Nat} (hm : 4 ≤ m) (hr1 : 1 ≤ r) (hr : 2 * r ≤ m) :
    R.Le (R.abs (piR (n + 2) + -liS (n + 2)))
      (R.ofQ (mq 4) * (R.ofQ (mq (2 ^ (12 * gKdU uP0 * (m + 1) ^ 2 + 1) * blen (2 ^ (12 * gKdU uP0 * (m + 1) ^ 2 + 1))
          + 2 ^ (12 * gKdU uP0 * (m + 1) ^ 2 + 1) + 1)) +
        (R.ofQ ⟨(((n + 2) * ((48 * gKEU uP0 + 2) * blen (2 * (n + 2)) ^ 2 + 48 * gKEU uP0 * (m + 1) ^ 3 + 1) : Nat) : Int),
          2 ^ r, Nat.two_pow_pos r⟩ + R.ofQ 1))) :=
  pi_li uP0 hm hr1 hr

end Cx

end TDLean.Constructive
