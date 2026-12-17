/-
  TDLean.Constructive.CxLogPolyE -- **`log(1 − v)` as a polynomial on the Euclidean unit disc** (W721, sharp Turing
  sides, part 4).

  `Cx.lPhi_err` bounds `Φ_K(v) = (1 − v)e^{−S_K(v)}` for `‖v‖₁ + 1/(m+1) ≤ 1`, the `ℓ¹` norm of the library: on a circle
  this covers only `|v| < 1/√2`, so roots of the model with `|a|/R ∈ (0.71, 1.42)` could be neither Blaschke nor far
  factors. Here:
  * the power, `S_K` and `Φ_K` rules on every ball `‖z‖₁ ≤ B`, `B ≥ 2` (`Cx.pow_hasDB`, `Cx.lS_hasDB`, `Cx.lPhi_hasDB`;
    `Cx.lPhi_hasD` is `B = 2`);
  * `|Re w^k| ≤ q^k` and `(1/(m+1)) Re(−S_K(w)) ≤ q − q^{K+1}` for `|w|² ≤ q²` (`Cx.re_pow_le`, `Cx.reS_le`);
  * **`‖Φ_K(v) − 1‖₁ ≤ 2 e^{m+1} q^{K+1}`** for **Euclidean** `|v| ≤ q`, `q + 1/(m+1) ≤ 1` (`Cx.lPhiE_err`), by the mean
    value inequality along `t ↦ tv` on the ball `‖z‖₁ ≤ 4`.
  Every factor `1 − ub` of the Blaschke-normalised model with `|ub| < 1` is now admissible.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxBlPoisson
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- The `ℓ¹` ball of radius `B`. -/
abbrev DBall (B : Nat) (z : Cx) : Prop := R.Le (norm z) (R.ofQ (mq B))

theorem pow_DB {B : Nat} {z : Cx} (hz : DBall B z) : ∀ n, R.Le (norm (pow z n)) (R.ofQ (mq (B ^ n)))
  | 0 => R.le_of_eqv_of_le norm_ofR_one lq_one_le
  | n + 1 => R.le_trans (norm_mul_le _ _) (R.le_of_le_of_eqv (rmul_le2 (pow_DB hz n) hz
      (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _)) (by rw [Nat.pow_succ]; exact lq_mul_eqv _ _))

/-- **The power rule** on the ball of radius `B`. -/
theorem pow_hasDB (B : Nat) : ∀ n, ∃ ω, HasDerivOnD (DBall B) (fun z _ => pow z (n + 1))
    (fun z _ => ofR (R.ofQ (mq (n + 1))) * pow z n) ω
  | 0 => ⟨_, hasDerivOnD_congrG (hasDerivOnD_congr (id_hasDerivOnD (DBall B))
      (fun z _ => eqv_symm (one_mul_eqv' z))) (fun _ _ => one_mq1_eqv)⟩
  | n + 1 => by
    obtain ⟨ω, h⟩ := pow_hasDB B n
    refine ⟨_, hasDerivOnD_congrG (mulD (BF := B ^ (n + 1)) (BF' := (n + 1) * B ^ n) (BG := B) (BG' := 1)
      h (id_hasDerivOnD (DBall B)) (fun z hz => pow_DB hz (n + 1)) (fun z hz => ?_) (fun z hz => hz)
      (fun _ _ => R.le_of_eqv_of_le norm_ofR_one lq_one_le)) (fun z _ => ?_)⟩
    · exact R.le_trans (norm_mul_le _ _) (R.le_of_le_of_eqv (rmul_le2 (norm_ofQ_le (n + 1)) (pow_DB hz n)
        (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _)) (lq_mul_eqv _ _))
    · exact eqv_trans (lp_mul _ _ _) (mul_respects (ofR_mq_succ n) (eqv_refl _))

theorem lS_hasDB (B : Nat) : ∀ K, ∃ ω, HasDerivOnD (DBall B) (fun z _ => lS K z) (fun z _ => lSd K z) ω
  | 0 => ⟨_, const_hasDerivOnD (DBall B) _⟩
  | K + 1 => by
    obtain ⟨ω1, h1⟩ := lS_hasDB B K
    obtain ⟨ω2, h2⟩ := pow_hasDB B K
    have h3 := cmulD h2 (-ofR (R.ofQ (invSucc K))) (norm_neg_invSucc_le K)
    exact ⟨_, addD h1 (hasDerivOnD_congrG (hasDerivOnD_congr h3 (fun z _ => lp_neg _ _))
      (fun z _ => eqv_trans (lp_negm _ _ _) (neg_respects (eqv_trans (mul_respects (eta_k K) (eqv_refl _))
        (one_mul_eqv' _)))))⟩

theorem pw_dbl {B : Nat} (hB : 2 ≤ B) (n : Nat) : B ^ n + B ^ n ≤ B ^ (n + 1) := by
  rw [Nat.pow_succ]; have := Nat.mul_le_mul_left (B ^ n) hB; omega

theorem lS_DB {B : Nat} (hB : 2 ≤ B) {z : Cx} (hz : DBall B z) : ∀ K, R.Le (norm (lS K z)) (R.ofQ (mq (B ^ (K + 1))))
  | 0 => lq_zero_le _
  | K + 1 => R.le_trans (norm_add_le _ _) (R.le_mq_up (R.le_of_le_of_eqv (R.add_le_add (lS_DB hB hz K)
      (R.le_of_eqv_of_le (norm_neg _) (R.le_trans (norm_mul_le _ _) (R.le_of_le_of_eqv (rmul_le2
        (norm_invSucc_le K) (pow_DB hz (K + 1)) (R.ofQ_le (by unfold Q.Le; decide)) (norm_nonneg _))
          (RE.eqv [] (e1 := .mul (.const 1) (.const (mq (B ^ (K + 1))))) (e2 := .const (mq (B ^ (K + 1))))
            fun v => by simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl,
              show (1 : Q).den = 1 from rfl]; push_cast; iring)))))
      (mq_add_eqv _ _)) (pw_dbl hB (K + 1)))

theorem lSd_DB {B : Nat} (hB : 2 ≤ B) {z : Cx} (hz : DBall B z) : ∀ K, R.Le (norm (lSd K z)) (R.ofQ (mq (B ^ K)))
  | 0 => lq_zero_le _
  | K + 1 => R.le_trans (norm_add_le _ _) (R.le_mq_up (R.le_of_le_of_eqv (R.add_le_add (lSd_DB hB hz K)
      (R.le_of_eqv_of_le (norm_neg _) (pow_DB hz K))) (mq_add_eqv _ _)) (pw_dbl hB K))

theorem lPhi_hasDB {B : Nat} (hB : 2 ≤ B) (K : Nat) : ∃ ω, HasDerivOnD (DBall B) (fun z _ => lPhi K z)
    (fun z _ => (-pow z K) * exp (-(lS K z))) ω := by
  obtain ⟨ωS, hS⟩ := lS_hasDB B K
  have hA := hasDerivOnD_congrG (hasDerivOnD_congr (addD (const_hasDerivOnD (DBall B) (ofR (R.ofQ 1)))
    (cmulD (id_hasDerivOnD (DBall B)) (-ofR (R.ofQ 1)) norm_neg_one_le))
    (fun z _ => add_respects (eqv_refl _) (lp_negone z))) (fun z _ => lp_cnst z)
  have hK := hasDerivOnD_congrG (hasDerivOnD_congr (cmulD hS (-ofR (R.ofQ 1)) norm_neg_one_le)
    (fun z _ => lp_negone _)) (fun z _ => lp_negone _)
  have hE := compD (E := fun y => R.Le (norm y) (R.ofQ (mq (B ^ (K + 1)))))
    (fun h hy => R.le_of_eqv_of_le (norm_respects (eqv_symm h)) hy)
    (exp_hasDerivOnD (B ^ (K + 1))) (fun h => exp_respects h) hK
    (fun z hz => R.le_of_eqv_of_le (norm_neg _) (lS_DB hB hz K)) (B := 2 * eB (B ^ (K + 1)) + B ^ K)
    (fun z hz => R.le_mq_up (norm_exp_ball (R.le_of_eqv_of_le (norm_neg _) (lS_DB hB hz K))) (Nat.le_add_right _ _))
    (fun z hz => R.le_mq_up (R.le_of_eqv_of_le (norm_neg _) (lSd_DB hB hz K)) (Nat.le_add_left _ _))
  refine ⟨_, hasDerivOnD_congrG (mulD (BF := 1 + B) (BF' := 1) (BG := 2 * eB (B ^ (K + 1)))
    (BG' := 2 * eB (B ^ (K + 1)) * B ^ K) hA hE (fun z hz => ?_) (fun _ _ => norm_neg_one_le)
    (fun z hz => norm_exp_ball (R.le_of_eqv_of_le (norm_neg _) (lS_DB hB hz K))) (fun z hz => ?_)) (fun z _ => ?_)⟩
  · exact R.le_trans (norm_add_le _ _) (R.le_of_le_of_eqv (R.add_le_add (R.le_of_eqv_of_le norm_ofR_one lq_one_le)
      (R.le_of_eqv_of_le (norm_neg _) hz)) (mq_add_eqv 1 B))
  · exact R.le_trans (norm_mul_le _ _) (R.le_of_le_of_eqv (rmul_le2
      (norm_exp_ball (R.le_of_eqv_of_le (norm_neg _) (lS_DB hB hz K))) (R.le_of_eqv_of_le (norm_neg _) (lSd_DB hB hz K))
      (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _)) (lq_mul_eqv _ _))
  · exact eqv_trans (lp_ph1 _ _ _ _) (eqv_trans (mul_respects (eqv_refl _) (eqv_trans
      (add_respects (eqv_refl _) (lS_geo z K)) (lp_ph2 _))) (mul_comm _ _))


theorem hasDerivOn_of_DB {F G : Cx → Cx} {ω : Nat → Nat} {M : Nat}
    (h : HasDerivOnD (DBall (M + M)) (fun z _ => F z) (fun z _ => G z) ω) : HasDerivOn F G M ω :=
  fun k z h' hz hh hs => h k z h' (R.le_mq_up hz (Nat.le_add_right _ _))
    (R.le_trans (norm_add_le _ _) (R.le_of_le_of_eqv (R.add_le_add hz hh) (mq_add_eqv M M))) hs

/-- `|Re z| ≤ Y` and `|Im z| ≤ Y` from `|z|² ≤ Y²`, `Y` a positive rational. -/
theorem re_le_of_ns {z : Cx} {Y : Q} (hY : 0 < Y.num) (h : R.Le (normSq z) (R.ofQ Y * R.ofQ Y)) :
    R.Le (R.abs z.re) (R.ofQ Y) ∧ R.Le (R.abs z.im) (R.ofQ Y) := by
  have a1 : R.Eqv (R.abs z.re * R.abs z.re) (z.re * z.re) :=
    R.eqv_trans (R.eqv_symm (R.abs_mul_eqv _ _)) (R.abs_of_nonneg (R.mul_self_nonneg _))
  have a2 : R.Eqv (R.abs z.im * R.abs z.im) (z.im * z.im) :=
    R.eqv_trans (R.eqv_symm (R.abs_mul_eqv _ _)) (R.abs_of_nonneg (R.mul_self_nonneg _))
  have r1 : R.Le (z.re * z.re) (normSq z) := ns_ge_re2 z
  have r2 : R.Le (z.im * z.im) (normSq z) :=
    R.le_of_eqv_of_le (RE.eqv [z.im * z.im] (e1 := .var 0) (e2 := .add (.const 0) (.var 0)) fun v => by qringc)
      (R.add_le_add (R.mul_self_nonneg _) (R.le_refl _))
  exact ⟨R.le_of_sq_le_q hY (R.abs_nonneg _) (R.le_of_eqv_of_le a1 (R.le_trans r1 h)),
    R.le_of_sq_le_q hY (R.abs_nonneg _) (R.le_of_eqv_of_le a2 (R.le_trans r2 h))⟩

/-- **`|Re wⁿ| ≤ qⁿ`** for `|w|² ≤ q²`. -/
theorem re_pow_le {w : Cx} {q : Q} (hq : 0 < q.num) (hw : R.Le (normSq w) (R.ofQ q * R.ofQ q)) (n : Nat) :
    R.Le (R.abs (pow w n).re) (R.pw (R.ofQ q) n) := by
  have hP := pw_ofQc q n
  have h : R.Le (normSq (pow w n)) (R.ofQ (TDLean.Constructive.qpw q n) * R.ofQ (TDLean.Constructive.qpw q n)) :=
    R.le_of_eqv_of_le (normSq_pow w n) (R.le_trans (R.pw_mono (normSq_nn _) hw n) (R.le_of_eqv
      (R.eqv_trans (rpw_mul2 _ n) (R.mul_respects hP hP))))
  exact R.le_of_le_of_eqv (re_le_of_ns (qpw_posN hq n) h).1 (R.eqv_symm hP)

/-- **`(1/(m+1)) Re(−S_K(w)) ≤ q − q^{K+1}`** for `|w|² ≤ q²`, `q + 1/(m+1) ≤ 1`. -/
theorem reS_le {w : Cx} {q : Q} {m : Nat} (hq : 0 < q.num) (hqm : R.Le (R.ofQ q + R.ofQ (invSucc m)) (R.ofQ 1))
    (hw : R.Le (normSq w) (R.ofQ q * R.ofQ q)) : ∀ K,
    R.Le (R.ofQ (invSucc m) * (-(lS K w)).re) (R.ofQ q + -R.pw (R.ofQ q) (K + 1))
  | 0 => R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (invSucc m)) (.neg (.const 0)))
      (e2 := .add (.const q) (.neg (.mul (.const 1) (.const q)))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den,
          show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl]; iring)
  | K + 1 => by
    have ih := reS_le hq hqm hw K
    have hP0 := R.pw_nonneg (R.ofQ_le (qle_of_pos hq)) (K + 1)
    -- `Re(c w^{K+1}) ≤ q^{K+1}`, `c = 1/(K+1)`
    have hc : R.Le (ofR (R.ofQ (invSucc K)) * pow w (K + 1)).re (R.pw (R.ofQ q) (K + 1)) := by
      have e : R.Eqv (ofR (R.ofQ (invSucc K)) * pow w (K + 1)).re (R.ofQ (invSucc K) * (pow w (K + 1)).re) :=
        RE.eqv [(pow w (K + 1)).re, (pow w (K + 1)).im]
          (e1 := .add (.mul (.const (invSucc K)) (.var 0)) (.neg (.mul (.const 0) (.var 1))))
          (e2 := .mul (.const (invSucc K)) (.var 0)) fun v => by qringc
      refine R.le_of_eqv_of_le e (R.le_trans (R.mul_le_mul_ofQ (invSucc_nonneg K) (R.le_trans (R.le_abs_self' _)
        (re_pow_le hq hw (K + 1)))) ?_)
      exact R.le_trans (R.mul_le_mul_nonneg (R.ofQ_le (invSucc_le_one K)) hP0) (R.le_of_eqv (RE.eqv
        [R.pw (R.ofQ q) (K + 1)] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by
          simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl,
            show (1 : Q).den = 1 from rfl]; push_cast; iring))
    have e1 : R.Eqv (-(lS (K + 1) w)).re ((-(lS K w)).re + (ofR (R.ofQ (invSucc K)) * pow w (K + 1)).re) :=
      RE.eqv [(lS K w).re, (ofR (R.ofQ (invSucc K)) * pow w (K + 1)).re]
        (e1 := .neg (.add (.var 0) (.neg (.var 1)))) (e2 := .add (.neg (.var 0)) (.var 1)) fun v => by qringc
    have H : R.Le (R.pw (R.ofQ q) (K + 1) * (R.ofQ q + R.ofQ (invSucc m))) (R.pw (R.ofQ q) (K + 1) * R.ofQ 1) :=
      R.mul_le_mul_left' hP0 hqm
    refine R.le_of_eqv_of_le (R.mul_respects (R.eqv_refl _) e1) (R.le_trans (R.le_of_eqv (RE.eqv
      [(-(lS K w)).re, (ofR (R.ofQ (invSucc K)) * pow w (K + 1)).re] (e1 := .mul (.const (invSucc m)) (.add (.var 0) (.var 1)))
      (e2 := .add (.mul (.const (invSucc m)) (.var 0)) (.mul (.const (invSucc m)) (.var 1))) fun v => by qringc))
      (R.le_trans (R.add_le_add ih (R.mul_le_mul_ofQ (invSucc_nonneg m) hc)) ?_))
    show R.Le _ (R.ofQ q + -(R.pw (R.ofQ q) (K + 1) * R.ofQ q))
    have hs := R.neg_le_neg (R.sub_nonneg H)
    refine R.le_of_eqv_of_le (RE.eqv [R.pw (R.ofQ q) (K + 1)]
      (e1 := .add (.add (.const q) (.neg (.var 0))) (.mul (.const (invSucc m)) (.var 0)))
      (e2 := .add (.add (.const q) (.neg (.mul (.var 0) (.const q))))
        (.neg (.add (.mul (.var 0) (.const 1)) (.neg (.mul (.var 0) (.add (.const q) (.const (invSucc m))))))))
      fun v => by qringc) (R.le_trans (R.add_le_add (R.le_refl _) hs) (R.le_of_eqv ?_))
    exact RE.eqv [R.pw (R.ofQ q) (K + 1)] (e1 := .add (.add (.const q) (.neg (.mul (.var 0) (.const q)))) (.neg (.const 0)))
      (e2 := .add (.const q) (.neg (.mul (.var 0) (.const q)))) fun v => by qringc

/-- The error constant `B_q = (e^{m+1}-bound + 1) q^{K+1}` of `Cx.lPhiE_err`. -/
abbrev bqE (m K : Nat) (q : Q) : Q := mq (eB (m + 1) + 1) * TDLean.Constructive.qpw q (K + 1)

/-- **`log(1 − v)` as a polynomial on the Euclidean disc**: `‖Φ_K(v) − 1‖₁ ≤ 2B_q` for `|v|² ≤ q²`,
  `q + 1/(m+1) ≤ 1`. -/
theorem lPhiE_err {v : Cx} {q : Q} {m : Nat} (hq : 0 < q.num) (hqm : R.Le (R.ofQ q + R.ofQ (invSucc m)) (R.ofQ 1))
    (hv : R.Le (normSq v) (R.ofQ q * R.ofQ q)) (K : Nat) :
    R.Le (norm (lPhi K v + -ofR (R.ofQ 1))) (R.ofQ (bqE m K q + bqE m K q)) := by
  obtain ⟨ω, hD4⟩ := lPhi_hasDB (B := 2 + 2) (by decide) K
  have hD := hasDerivOn_of_DB (M := 2) hD4
  have hFe : ∀ {a b : Cx}, Eqv a b → Eqv (lPhi K a) (lPhi K b) := fun h => lPhi_respects K h
  have hq0 := qle_of_pos hq
  have hq1 : R.Le (R.ofQ q) (R.ofQ 1) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const q) (e2 := .add (.const q) (.const 0)) fun v => by
      first | qr2 | qrh2 | qringc)) (R.le_trans (R.add_le_add (R.le_refl _) (R.ofQ_le (invSucc_nonneg m))) hqm)
  have hqq : R.Le (R.ofQ q * R.ofQ q) (R.ofQ 1 * R.ofQ 1) := rmul_le2 hq1 hq1 (R.ofQ_le (by unfold Q.Le; decide)) (R.ofQ_le hq0)
  have hv1 : R.Le (norm v) (R.ofQ (mq 2)) := by
    have hb := re_le_of_ns (Y := 1) (by decide) (R.le_trans hv hqq)
    exact R.le_trans (R.add_le_add hb.1 hb.2) (R.le_of_eqv (RE.eqv [] (e1 := .add (.const 1) (.const 1))
      (e2 := .const (mq 2)) fun v => by simp only [RE.ev]; unfold Q.Eqv mq ofInt; decide))
  have hre := line_reG hD hFe hv1
  have him := line_imG hD hFe hv1
  have hEp : 0 < (mq (eB (m + 1) + 1)).num := by unfold mq ofInt; simp only; omega
  have hBq : 0 < (bqE m K q).num := qmul_pos hEp (qpw_posN hq _)
  have hB0 : Q.Le 0 (bqE m K q) := qle_of_pos hBq
  -- the derivative along the line, in modulus squared
  have hG : ∀ z, R.Le (R.abs z) (R.ofQ (mq 1)) →
      R.Le (normSq (((-pow (ofR z * v) K) * exp (-(lS K (ofR z * v)))) * v)) (R.ofQ (bqE m K q) * R.ofQ (bqE m K q)) := by
    intro z hz
    have hz2 : R.Le (z * z) (R.ofQ 1) := by
      refine R.le_of_eqv_of_le (R.eqv_symm (R.eqv_trans (R.eqv_symm (R.abs_mul_eqv _ _))
        (R.abs_of_nonneg (R.mul_self_nonneg _)))) (R.le_trans (rmul_le2 hz hz (R.ofQ_le (ofInt_nonneg 1))
        (R.abs_nonneg _)) (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq 1)) (.const (mq 1))) (e2 := .const 1)
          fun v => by simp only [RE.ev]; unfold Q.Eqv mq ofInt; decide)))
    have hw : R.Le (normSq (ofR z * v)) (R.ofQ q * R.ofQ q) :=
      R.le_of_eqv_of_le (normSq_ofR_mul z v) (R.le_trans (R.mul_le_mul_nonneg hz2 (normSq_nn _))
        (R.le_of_eqv_of_le (RE.eqv [normSq v] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by
          simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl,
            show (1 : Q).den = 1 from rfl]; push_cast; iring) hv))
    generalize ofR z * v = w at hw ⊢
    have e1 : R.Eqv (normSq (((-pow w K) * exp (-(lS K w))) * v))
        (R.pw (normSq w) K * (R.exp ((-(lS K w)).re + (-(lS K w)).re) * normSq v)) :=
      R.eqv_trans (normSq_mul _ _) (R.eqv_trans (R.mul_respects (R.eqv_trans (normSq_mul _ _) (R.mul_respects
        (R.eqv_trans (normSq_neg _) (normSq_pow w K)) (normSq_exp _))) (R.eqv_refl _))
        (RE.eqv [R.pw (normSq w) K, R.exp ((-(lS K w)).re + (-(lS K w)).re), normSq v]
          (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2)) (e2 := .mul (.var 0) (.mul (.var 1) (.var 2))) fun v => by qringc))
    have hP : R.Le (R.pw (normSq w) K) (R.ofQ (TDLean.Constructive.qpw q K) * R.ofQ (TDLean.Constructive.qpw q K)) :=
      R.le_trans (R.pw_mono (normSq_nn _) hw K) (R.le_of_eqv (R.eqv_trans (rpw_mul2 _ K)
        (R.mul_respects (pw_ofQc q K) (pw_ofQc q K))))
    -- `Re(−S_K(w)) ≤ m + 1`
    have hRe : R.Le (-(lS K w)).re (R.ofQ (mq (m + 1))) := by
      have r1 := reS_le hq hqm hw K
      have r2 : R.Le (R.ofQ q + -R.pw (R.ofQ q) (K + 1)) (R.ofQ 1) :=
        R.le_trans (R.add_le_add hq1 (R.neg_le_neg (R.pw_nonneg (R.ofQ_le hq0) (K + 1)))) (R.le_of_eqv (RE.eqv []
          (e1 := .add (.const 1) (.neg (.const 0))) (e2 := .const 1) fun v => by simp only [RE.ev]; decide))
      refine R.le_of_eqv_of_le (RE.eqv [(-(lS K w)).re] (e1 := .var 0)
        (e2 := .mul (.const (mq (m + 1))) (.mul (.const (invSucc m)) (.var 0))) fun v => by
          simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, invSucc]; push_cast; iring)
        (R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _) (R.le_trans r1 r2)) (R.le_of_eqv (RE.eqv []
          (e1 := .mul (.const (mq (m + 1))) (.const 1)) (e2 := .const (mq (m + 1))) fun v => by
            simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, show (1 : Q).num = 1 from rfl,
              show (1 : Q).den = 1 from rfl]; push_cast; iring)))
    have hE1 : R.Le (R.exp (R.ofQ (mq (m + 1)))) (R.ofQ (mq (eB (m + 1) + 1))) :=
      R.le_mq_up (R.le_trans (R.le_abs_self' _) (R.abs_le_bound _)) (Nat.le_add_right _ _)
    have hE : R.Le (R.exp ((-(lS K w)).re + (-(lS K w)).re))
        (R.ofQ (mq (eB (m + 1) + 1)) * R.ofQ (mq (eB (m + 1) + 1))) :=
      R.le_of_eqv_of_le (R.exp_add _ _) (rmul_le2 (R.le_trans (R.exp_mono hRe) hE1) (R.le_trans (R.exp_mono hRe) hE1)
        (R.ofQ_le (ofInt_nonneg _)) (R.exp_nonneg _))
    have hEE : R.Le (R.ofQ 0) (R.ofQ (mq (eB (m + 1) + 1)) * R.ofQ (mq (eB (m + 1) + 1))) := R.mul_self_nonneg _
    have hPP : R.Le (R.ofQ 0) (R.ofQ (TDLean.Constructive.qpw q K) * R.ofQ (TDLean.Constructive.qpw q K)) :=
      R.mul_self_nonneg _
    refine R.le_of_eqv_of_le e1 (R.le_trans (rmul_le2 hP (rmul_le2 hE hv hEE (normSq_nn _)) hPP
      (R.mul_nonneg (R.exp_nonneg _) (normSq_nn _))) (R.le_of_eqv ?_))
    unfold bqE
    exact RE.eqv [] (e1 := .mul (.mul (.const (TDLean.Constructive.qpw q K)) (.const (TDLean.Constructive.qpw q K)))
        (.mul (.mul (.const (mq (eB (m + 1) + 1))) (.const (mq (eB (m + 1) + 1)))) (.mul (.const q) (.const q))))
      (e2 := .mul (.const (mq (eB (m + 1) + 1) * TDLean.Constructive.qpw q (K + 1)))
        (.const (mq (eB (m + 1) + 1) * TDLean.Constructive.qpw q (K + 1)))) fun v => by
        simp only [RE.ev, TDLean.Constructive.qpw]; unfold Q.Eqv; simp only [mul_num, mul_den, Int.natCast_mul]; push_cast; iring
  have h0 : R.Le (R.abs (R.ofQ 0)) (R.ofQ (mq 1)) := R.abs_zero_le 1
  have h1 : R.Le (R.abs (R.ofQ 1)) (R.ofQ (mq 1)) := R.abs_ofQ_le (by unfold Q.Le; decide)
  have mre := R.mean_value_le hre (fun h => (hFe (mul_respects (show Eqv (ofR _) (ofR _) from ⟨h, R.eqv_refl _⟩)
    (eqv_refl v))).1) (fun z hz => (re_le_of_ns hBq (hG z hz)).1) hB0 (Nat.le_refl 1) h0 h1
  have mim := R.mean_value_le him (fun h => (hFe (mul_respects (show Eqv (ofR _) (ofR _) from ⟨h, R.eqv_refl _⟩)
    (eqv_refl v))).2) (fun z hz => (re_le_of_ns hBq (hG z hz)).2) hB0 (Nat.le_refl 1) h0 h1
  have ha : R.Eqv (R.abs (R.ofQ 1 + -R.ofQ 0)) (R.ofQ 1) :=
    R.eqv_trans (R.abs_respects (RE.eqv [] (e1 := .add (.const 1) (.neg (.const 0))) (e2 := .const 1) fun v => by
      first | qr2 | qrh2 | qringc)) (R.abs_of_nonneg (R.ofQ_le (by unfold Q.Le; decide)))
  refine R.le_of_eqv_of_le (norm_respects (add_respects (hFe (eqv_symm (one_mul_eqv' v)))
    (neg_respects (eqv_symm (eqv_trans (hFe (zero_mul_eqv v)) (lPhi_zero K)))))) ?_
  refine R.le_trans (R.add_le_add mre mim) (R.le_of_eqv (R.eqv_trans (R.add_respects (R.mul_respects (R.eqv_refl _) ha)
    (R.mul_respects (R.eqv_refl _) ha)) ?_))
  exact RE.eqv [] (e1 := .add (.mul (.const (bqE m K q)) (.const 1)) (.mul (.const (bqE m K q)) (.const 1)))
    (e2 := .const (bqE m K q + bqE m K q)) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den,
        show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring

end Cx

end TDLean.Constructive
