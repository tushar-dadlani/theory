/-
  TDLean.Millennium.GRHp3Trunc2G -- **GRH for `E_3`, counting, step 1: the truncation of `I(v)` for `Re v ≤ 2`**
  (choice-free).

  The argument of `GRHp3TruncG` with the exponent `log(m+1) + 2y − C_m eʸ` (`ex32G`): the coefficient tail
  `tailM32G`, the integral tail `tailU32G`, and **`IvP3_trunc2G`**: `|I(v) − ∫₀⁵ Σ_{m ≤ 95} c(m+1) e^{vu − λ(m+1)eᵘ} du|
  ≤ 336·U27` for every `Re v ≤ 2`, uniformly in `Im v`. This covers both terms of `Λ_3(w) = I(w) + I(2 − w)` on the
  counting rectangle `1/4 ≤ Re w ≤ 7/4`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.GRHp3EvalG

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q

set_option linter.unusedSimpArgs false

/-! ## The tail exponents -/

/-- The exponent bound `log(m+1) + y − C_m eʸ`. -/
abbrev ex32G (m : Nat) (y : R) : R := R.lnat m + ((y + y) + -(R.exp (LbP 3 m) * R.exp y))

theorem tailM_q12 (i : Nat) : Q.Le (mq 2 + -(c37G * mq (96 + i + 1))) 0 := by
  unfold Q.Le mq ofInt c37G; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; omega

theorem tailM_q02 (i : Nat) :
    Q.Le ((mq (96 + i + 1) * invSucc 127 + (l128G + -1)) + -(c37G * mq (96 + i + 1)) +
      (mq 27 + mq 2 * (mq (i + 1) * invSucc 15 + (l16G + -1)))) 0 := by
  unfold Q.Le mq ofInt c37G invSucc l128G l16G; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; omega


/-- The linear algebra of the coefficient tail, with the transcendental parts as variables. -/
theorem tail_core2G {y CE Lm Li : R} {K A Bq : Q} (h0 : R.Le (R.ofQ 0) y)
    (hP : R.Le (R.ofQ K * (R.ofQ 1 + y)) CE) (hA2 : R.Le Lm (R.ofQ A)) (hB2 : R.Le Li (R.ofQ Bq))
    (q1 : Q.Le (mq 2 + -K) 0) (q0 : Q.Le (A + -K + (mq 27 + mq 2 * Bq)) 0) :
    R.Le (Lm + ((y + y) + -CE)) (-R.ofQ (mq 27) + -(R.ofQ 2 * Li)) := by
  refine R.le_trans (R.add_le_add hA2 (R.add_le_add (R.le_refl (y + y)) (R.neg_le_neg hP))) ?_
  have hy1 : R.Le (R.ofQ (mq 2 + -K) * y) (R.ofQ 0) :=
    R.le_trans (R.mul_le_mul_nonneg (R.ofQ_le q1) h0) (R.le_of_eqv (RE.eqv [y] (e1 := .mul (.const 0) (.var 0))
      (e2 := .const 0) fun v => by qrcG))
  have t2 : R.Le (-(R.ofQ 2 * R.ofQ Bq)) (-(R.ofQ 2 * Li)) :=
    R.neg_le_neg (R.mul_le_mul_left' (R.ofQ_le (by decide)) hB2)
  refine R.le_trans (R.le_of_eqv (RE.eqv [y] (e1 := .add (.const A) (.add (.add (.var 0) (.var 0)) (.neg (.mul (.const K)
      (.add (.const 1) (.var 0))))))
    (e2 := .add (.add (.add (.const (A + -K + (mq 27 + mq 2 * Bq))) (.mul (.const (mq 2 + -K)) (.var 0)))
      (.neg (.const (mq 27)))) (.neg (.mul (.const 2) (.const Bq)))) fun v => by qrcG)) ?_
  refine R.le_trans (R.add_le_add (R.add_le_add (R.add_le_add (R.ofQ_le q0) hy1) (R.le_refl _)) t2) (R.le_of_eqv ?_)
  exact RE.eqv [Li] (e1 := .add (.add (.add (.const 0) (.const 0)) (.neg (.const (mq 27))))
      (.neg (.mul (.const 2) (.var 0))))
    (e2 := .add (.neg (.const (mq 27))) (.neg (.mul (.const 2) (.var 0)))) fun v => by qrcG

theorem tailM_k02 (i : Nat) : Q.Le 0 (c37G * mq (96 + i + 1)) := by
  unfold Q.Le mq ofInt c37G; simp only [mul_num, mul_den, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]
  push_cast; omega

/-- **The coefficient tail** `m = 96 + i`, `y ≥ 0`: `log(m+1) + y − C_m eʸ ≤ −27 − 2 log(i+1)`. -/
theorem tailM32G {y : R} (h0 : R.Le (R.ofQ 0) y) (i : Nat) :
    R.Le (ex32G (96 + i) y) (-R.ofQ (mq 27) + -(R.ofQ 2 * R.lnat i)) := by
  have hP : R.Le (R.ofQ (c37G * mq (96 + i + 1)) * (R.ofQ 1 + y)) (R.exp (LbP 3 (96 + i)) * R.exp y) :=
    rmul_le2 (Cm3_geG (96 + i)) (one_add_le_exp' y) (Cm3_nonnegG (96 + i)) (R.add_nonneg' (R.ofQ_le one_nonneg) h0)
  have hA : R.Le (R.lnat (96 + i)) (R.ofQ (mq (96 + i + 1) * invSucc 127 + (l128G + -1))) :=
    lin_bdG 127 (96 + i) lnat127_leG
  have hB : R.Le (R.lnat i) (R.ofQ (mq (i + 1) * invSucc 15 + (l16G + -1))) := lin_bdG 15 i lnat15_leG
  exact tail_core2G (Lm := R.lnat (96 + i)) (Li := R.lnat i) (CE := R.exp (LbP 3 (96 + i)) * R.exp y)
    h0 hP hA hB (tailM_q12 i) (tailM_q02 i)

/-- The linear algebra of the integral tail. -/
theorem tailU_core2G {y CE Lm Li : R} {K M : Q} (h5 : R.Le (R.ofQ 0) (y + -R.ofQ (mq 5)))
    (hP : R.Le (R.ofQ K * (R.ofQ 1 + (y + -R.ofQ (mq 5)))) CE) (hLm : R.Le Lm (R.ofQ M))
    (hLi : R.Le Li (y + -R.ofQ (mq 5))) (q1 : Q.Le (mq 4 + -K) 0) (q0 : Q.Le (mq 3 * M + mq 37 + -K) 0) :
    R.Le (Lm + ((y + y) + -CE)) (-R.ofQ (mq 27) + (-(R.ofQ 2 * Li) + -(R.ofQ 2 * Lm))) := by
  refine R.le_trans (R.add_le_add (R.le_refl Lm) (R.add_le_add (R.le_refl (y + y)) (R.neg_le_neg hP))) ?_
  have t1 : R.Le (R.ofQ 3 * (Lm + -R.ofQ M)) (R.ofQ 0) :=
    R.le_trans (R.mul_le_mul_left' (R.ofQ_le (by decide)) (R.le_trans (R.add_le_add hLm (R.le_refl _))
      (R.le_of_eqv (RE.eqv [] (e1 := .add (.const M) (.neg (.const M))) (e2 := .const 0) fun v => by qrcG))))
      (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const 3) (.const 0)) (e2 := .const 0) fun v => by qrcG))
  have t3 : R.Le (R.ofQ (mq 4 + -K) * (y + -R.ofQ (mq 5))) (R.ofQ 0) :=
    R.le_trans (R.mul_le_mul_nonneg (R.ofQ_le q1) h5) (R.le_of_eqv (RE.eqv [y + -R.ofQ (mq 5)]
      (e1 := .mul (.const 0) (.var 0)) (e2 := .const 0) fun v => by qrcG))
  have t4 : R.Le (R.ofQ 2 * (Li + -(y + -R.ofQ (mq 5)))) (R.ofQ 0) :=
    R.le_trans (R.mul_le_mul_left' (R.ofQ_le (by decide)) (R.le_trans (R.add_le_add hLi (R.le_refl _))
      (R.le_of_eqv (RE.eqv [y] (e1 := .add (.add (.var 0) (.neg (.const (mq 5)))) (.neg (.add (.var 0) (.neg (.const (mq 5))))))
        (e2 := .const 0) fun v => by qrcG))))
      (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const 2) (.const 0)) (e2 := .const 0) fun v => by qrcG))
  refine R.le_trans (R.le_of_eqv (RE.eqv [y, Lm, Li]
    (e1 := .add (.var 1) (.add (.add (.var 0) (.var 0)) (.neg (.mul (.const K) (.add (.const 1) (.add (.var 0) (.neg (.const (mq 5)))))))))
    (e2 := .add (.add (.neg (.const (mq 27))) (.add (.neg (.mul (.const 2) (.var 2))) (.neg (.mul (.const 2) (.var 1)))))
      (.add (.add (.mul (.const 3) (.add (.var 1) (.neg (.const M)))) (.const (mq 3 * M + mq 37 + -K)))
        (.add (.mul (.const (mq 4 + -K)) (.add (.var 0) (.neg (.const (mq 5)))))
          (.mul (.const 2) (.add (.var 2) (.neg (.add (.var 0) (.neg (.const (mq 5)))))))))) fun v => by qrcG)) ?_
  refine R.le_trans (R.add_le_add (R.le_refl _) (R.add_le_add (R.add_le_add t1 (R.ofQ_le q0)) (R.add_le_add t3 t4)))
    (R.le_of_eqv ?_)
  exact RE.eqv [Lm, Li] (e1 := .add (.add (.neg (.const (mq 27))) (.add (.neg (.mul (.const 2) (.var 1)))
      (.neg (.mul (.const 2) (.var 0))))) (.add (.add (.const 0) (.const 0)) (.add (.const 0) (.const 0))))
    (e2 := .add (.neg (.const (mq 27))) (.add (.neg (.mul (.const 2) (.var 1))) (.neg (.mul (.const 2) (.var 0)))))
    fun v => by qrcG

theorem tailU_q12 (m : Nat) : Q.Le (mq 4 + -(c37G * mq (m + 1) * mq 148)) 0 := by
  unfold Q.Le mq ofInt c37G; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den,
    show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; omega

theorem tailU_q02 (m : Nat) : Q.Le (mq 3 * mq m + mq 37 + -(c37G * mq (m + 1) * mq 148)) 0 := by
  unfold Q.Le mq ofInt c37G; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den,
    show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; omega

/-- **The integral tail** `y ≥ 5 + i`: `log(m+1) + y − C_m eʸ ≤ −27 − 2 log(i+1) − 2 log(m+1)`. -/
theorem tailU32G {y : R} {i : Nat} (hy : R.Le (R.ofQ (mq (5 + i))) y) (m : Nat) :
    R.Le (ex32G m y) (-R.ofQ (mq 27) + (-(R.ofQ 2 * R.lnat i) + -(R.ofQ 2 * R.lnat m))) := by
  have hy5 : R.Le (R.ofQ 0) (y + -R.ofQ (mq 5)) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .add (.const (mq 5)) (.neg (.const (mq 5)))) fun v => by qr2))
      (R.add_le_add (R.le_trans (R.ofQ_le (ofInt_le (Int.ofNat_le.2 (Nat.le_add_right 5 i)))) hy) (R.le_refl _))
  have hex : R.Le (R.ofQ (mq 148) * (R.ofQ 1 + (y + -R.ofQ (mq 5)))) (R.exp y) := by
    have e : R.Eqv (R.exp y) (R.exp (R.ofQ (mq 5)) * R.exp (y + -R.ofQ (mq 5))) :=
      R.eqv_trans (R.exp_respects (RE.eqv [y] (e1 := .var 0) (e2 := .add (.const (mq 5)) (.add (.var 0)
        (.neg (.const (mq 5))))) fun v => by qr2)) (R.exp_add _ _)
    have h1x : R.Le (R.ofQ 0) (R.ofQ 1 + (y + -R.ofQ (mq 5))) := R.add_nonneg' (R.ofQ_le one_nonneg) hy5
    exact R.le_trans (R.mul_le_mul_nonneg e5_ge148 h1x) (R.le_trans (R.mul_le_mul_left' (R.exp_nonneg _)
      (R.one_add_le_exp hy5)) (R.le_of_eqv (R.eqv_symm e)))
  have hy0 : R.Le (R.ofQ 0) (R.ofQ (mq 148) * (R.ofQ 1 + (y + -R.ofQ (mq 5)))) :=
    R.mul_nonneg (R.ofQ_le (ofInt_nonneg 148)) (R.add_nonneg' (R.ofQ_le one_nonneg) hy5)
  have hP : R.Le (R.ofQ (c37G * mq (m + 1) * mq 148) * (R.ofQ 1 + (y + -R.ofQ (mq 5))))
      (R.exp (LbP 3 m) * R.exp y) :=
    R.le_trans (R.le_of_eqv (RE.eqv [y] (e1 := .mul (.const (c37G * mq (m + 1) * mq 148))
        (.add (.const 1) (.add (.var 0) (.neg (.const (mq 5))))))
      (e2 := .mul (.const (c37G * mq (m + 1))) (.mul (.const (mq 148))
        (.add (.const 1) (.add (.var 0) (.neg (.const (mq 5))))))) fun v => by qrcG))
      (rmul_le2 (Cm3_geG m) hex (Cm3_nonnegG m) hy0)
  have hiw : R.Le (R.lnat i) (y + -R.ofQ (mq 5)) :=
    R.le_trans (R.lnat_le_nat i) (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (mq i))
      (e2 := .add (.const (mq (5 + i))) (.neg (.const (mq 5)))) fun v => by qr2)) (R.add_le_add hy (R.le_refl _)))
  exact tailU_core2G hy5 hP (R.lnat_le_nat m) hiw (tailU_q12 m) (tailU_q02 m)


/-! ## Term bounds -/

section Trunc

variable (c : Nat → Int) (hc : CBd c 6)

theorem re_th12G {v : Cx} (hv : R.Le v.re (R.ofQ 2)) {y : R} (hy : R.Le (R.ofQ 0) y) (C : R) :
    R.Le (v * ofR y + -ofR (C * R.exp y)).re ((y + y) + -(C * R.exp y)) := by
  show R.Le (v.re * y + -(v.im * R.ofQ 0) + -(C * R.exp y)) _
  refine R.le_trans (R.add_le_add (R.add_le_add (R.mul_le_mul_nonneg hv hy) (R.le_refl _)) (R.le_refl _))
    (R.le_of_eqv ?_)
  exact RE.eqv [y, v.im, C * R.exp y] (e1 := .add (.add (.mul (.const 2) (.var 0)) (.neg (.mul (.var 1) (.const 0))))
    (.neg (.var 2))) (e2 := .add (.add (.var 0) (.var 0)) (.neg (.var 2))) fun v => by qrcG

include hc in
/-- **`‖c(m+1) e^{vy − C_m eʸ}‖ ≤ 12 e^{log(m+1) + y − C_m eʸ}`** for `Re v ≤ 1`, `y ≥ 0`. -/
theorem termB32G {v : Cx} (hv : R.Le v.re (R.ofQ 2)) (m : Nat) {y : R} (hy : R.Le (R.ofQ 0) y) :
    R.Le (norm (ofZ (c (m + 1)) * thBP 3 v m y)) (R.ofQ (mq 12) * R.exp (ex32G m y)) := by
  have hz : R.Le (R.abs (R.ofQ (ofInt (c (m + 1))))) (R.ofQ (mq (6 * (m + 1)))) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .abs (.const (ofInt (c (m + 1))))) (e2 := .const (Q.abs (ofInt (c (m + 1)))))
      fun _ => Q.eqv_refl _)) (R.ofQ_le (cabs_leG c hc m))
  have hre : R.Le (v * ofR y + -ofR (R.exp (LbP 3 m) * R.exp y)).re ((y + y) + -(R.exp (LbP 3 m) * R.exp y)) :=
    re_th12G hv hy (R.exp (LbP 3 m))
  have hX : R.Le (norm (thBP 3 v m y)) (R.ofQ (mq 2) * R.exp ((y + y) + -(R.exp (LbP 3 m) * R.exp y))) :=
    R.le_trans (norm_exp_le2 (v * ofR y + -ofR (R.exp (LbP 3 m) * R.exp y)))
      (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 2)) (R.exp_mono hre))
  have hN : R.Eqv (norm (ofZ (c (m + 1)) * thBP 3 v m y)) (R.abs (R.ofQ (ofInt (c (m + 1)))) * norm (thBP 3 v m y)) :=
    norm_ofR_mul (R.ofQ (ofInt (c (m + 1)))) (thBP 3 v m y)
  have hM : R.Le (R.abs (R.ofQ (ofInt (c (m + 1)))) * norm (thBP 3 v m y))
      (R.ofQ (mq (6 * (m + 1))) * (R.ofQ (mq 2) * R.exp ((y + y) + -(R.exp (LbP 3 m) * R.exp y)))) :=
    rmul_le2 hz hX (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _)
  have e : R.Eqv (R.exp (ex32G m y)) (R.ofQ (mq (m + 1)) * R.exp ((y + y) + -(R.exp (LbP 3 m) * R.exp y))) :=
    R.eqv_trans (R.exp_add _ _) (R.mul_respects (R.exp_lnat m) (R.eqv_refl _))
  refine R.le_trans (R.le_of_eqv hN) (R.le_trans hM (R.le_of_eqv (R.eqv_symm (R.eqv_trans (R.mul_respects (R.eqv_refl _) e) ?_))))
  generalize R.exp ((y + y) + -(R.exp (LbP 3 m) * R.exp y)) = E
  exact RE.eqv [E] (e1 := .mul (.const (mq 12)) (.mul (.const (mq (m + 1))) (.var 0)))
    (e2 := .mul (.const (mq (6 * (m + 1)))) (.mul (.const (mq 2)) (.var 0))) fun v => by
      simp only [RE.ev]; generalize v 0 = x; unfold Q.Eqv mq ofInt
      simp only [mul_num, mul_den]; push_cast; ring

include hc in
theorem hBP_tailM2G {v : Cx} (hv : R.Le v.re (R.ofQ 2)) (i : Nat) (u : R) :
    R.Le (norm (hBP 3 c v (96 + i) u)) ((R.ofQ (mq 12) * R.ofQ U27) * r2 i) :=
  R.le_trans (termB32G c hc hv (96 + i) (rpos_nonneg u)) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 12))
    (R.le_trans (R.exp_mono (tailM32G (rpos_nonneg u) i)) (exp27_r2G i))) (R.le_of_eqv (R.eqv_symm (R.mul_assoc _ _ _))))

include hc in
theorem hBP_tailU2G {v : Cx} (hv : R.Le v.re (R.ofQ 2)) {i : Nat} {u : R} (hu : R.Le (R.ofQ (mq (5 + i))) (R.rpos u))
    (m : Nat) : R.Le (norm (hBP 3 c v m u)) (((R.ofQ (mq 12) * R.ofQ U27) * r2 i) * r2 m) :=
  R.le_trans (termB32G c hc hv m (rpos_nonneg u)) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 12))
    (R.le_trans (R.exp_mono (tailU32G hu m)) (exp27_r22G i m))) (R.le_of_eqv (RE.eqv [r2 i, r2 m]
      (e1 := .mul (.const (mq 12)) (.mul (.mul (.const U27) (.var 0)) (.var 1)))
      (e2 := .mul (.mul (.mul (.const (mq 12)) (.const U27)) (.var 0)) (.var 1)) fun v => by qrh2)))

end Trunc


/-! ## The truncation -/

section Trunc2

variable (c : Nat → Int) (hc : CBd c 6)

/-- The integrand of `I(v)` for `p = 3`. -/
abbrev HvP32 (v : Cx) (u : R) : Cx := HvP 3 c hc v (norm_le_cxM v) u
abbrev hU32 (v : Cx) := HvP_locuc 3 c hc v (norm_le_cxM v)

theorem HP_far2G {v : Cx} (hv : R.Le v.re (R.ofQ 2)) (i : Nat) (u : R) (hu : R.Le (R.ofQ (mq (5 + i))) u) :
    R.Le (norm (HvP32 c hc v u)) (R.ofQ (mq 24 * U27) * r2 i) := by
  have hx : R.Le (R.ofQ (mq (5 + i))) (R.rpos u) := R.le_trans hu (R.le_rpos u)
  have hC : R.Le (R.ofQ 0) ((R.ofQ (mq 12) * R.ofQ U27) * r2 i) :=
    R.mul_nonneg (R.mul_nonneg (R.ofQ_le (ofInt_nonneg 12)) (R.ofQ_le (by unfold Q.Le; decide))) (R.exp_nonneg _)
  have h := dLim_norm_real (rpb_dbound (hBP_rpb 3 hc (norm_le_cxM v)) u) hC (fun m => hBP_tailU2G c hc hv hx m)
  refine R.le_trans h (R.le_of_eqv ?_)
  exact RE.eqv [r2 i] (e1 := .mul (.mul (.mul (.const (mq 12)) (.const U27)) (.var 0)) (.const (mq (0 + 2))))
    (e2 := .mul (.const (mq 24 * U27)) (.var 0)) fun v => by qrh2

theorem pieceP_far2G {v : Cx} (hv : R.Le v.re (R.ofQ 2)) (i : Nat) :
    R.Le (norm (hpiece (HvP32 c hc v) (hU32 c hc v) (5 + i))) (R.ofQ (mq 48 * U27) * r2 i) := by
  have hC : R.Le (R.ofQ 0) (R.ofQ (mq 24 * U27) * r2 i) :=
    R.mul_nonneg (R.ofQ_le (by unfold Q.Le mq ofInt; decide)) (R.exp_nonneg _)
  refine R.le_trans (intI_bound_R _ q_abs0 q_abs1 hC fun τ _ => HP_far2G c hc hv i _ (argR_ge (5 + i) τ))
    (R.le_trans (R.le_of_eqv (q10_eqv _)) (R.le_of_eqv ?_))
  exact RE.eqv [r2 i] (e1 := .mul (.const (mq 2)) (.mul (.const (mq 24 * U27)) (.var 0)))
    (e2 := .mul (.const (mq 48 * U27)) (.var 0)) fun v => by qrh2

/-- **`I(v) ≈ ∫₀⁵`** within `96·U27`. -/
theorem IvP_far2G {v : Cx} (hv : R.Le v.re (R.ofQ 2)) :
    R.Le (norm (IvCP 3 c hc v + -intI (HvP32 c hc v) ((hU32 c hc v) 5) (zero_abs_le 5) (mq_abs_le 5)))
      (R.ofQ (mq 96 * U27)) := by
  have hb := hpiece_bound (hU32 c hc v) (HvP_rdecay 3 c hc v (norm_le_cxM v))
  have e := dLim_shiftM hb 5
  have hd := hpiece_dsum (hU32 c hc v) 4
  have he5 : Eqv (esum (hpiece (HvP32 c hc v) (hU32 c hc v)) 5)
      (intI (HvP32 c hc v) ((hU32 c hc v) 5) (zero_abs_le 5) (mq_abs_le 5)) :=
    eqv_trans (eqv_symm (dsum_esum _ 4)) hd
  have hC : R.Le (R.ofQ 0) (R.ofQ (mq 48 * U27)) := R.ofQ_le (by unfold Q.Le mq ofInt; decide)
  have ht := dLim_norm_real (DBound_shift hb 5) hC (pieceP_far2G c hc hv)
  have e2 : Eqv (IvCP 3 c hc v + -intI (HvP32 c hc v) ((hU32 c hc v) 5) (zero_abs_le 5) (mq_abs_le 5))
      (dLim (fun i => hpiece (HvP32 c hc v) (hU32 c hc v) (5 + i)) (DBound_shift hb 5)) := by
    refine eqv_trans (add_respects e (neg_respects (eqv_symm he5))) ?_
    generalize dLim (fun i => hpiece (HvP32 c hc v) (hU32 c hc v) (5 + i)) (DBound_shift hb 5) = T
    generalize esum (hpiece (HvP32 c hc v) (hU32 c hc v)) 5 = A
    exact CE.eqv [A, T] (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 0))) (e2 := .var 1)
      (fun v => by cering) (fun v => by cering)
  refine R.le_of_eqv_of_le (norm_respects e2) (R.le_trans ht (R.le_of_eqv ?_))
  exact RE.eqv [] (e1 := .mul (.const (mq 48 * U27)) (.const (mq (0 + 2)))) (e2 := .const (mq 96 * U27)) fun v => by qrh2

theorem gP_split2G {v : Cx} (hv : R.Le v.re (R.ofQ 2)) (u : R) :
    R.Le (norm (HvP32 c hc v u + -gPv c v u)) (R.ofQ (mq 24 * U27)) := by
  have hf := rpb_dbound (hBP_rpb 3 hc (norm_le_cxM v)) u
  have e := dLim_shiftM hf 96
  have e2 : Eqv (HvP32 c hc v u + -gPv c v u) (dLim (fun i => hBP 3 c v (96 + i) u) (DBound_shift hf 96)) := by
    refine eqv_trans (add_respects e (neg_respects (dsum_esum _ 95))) ?_
    generalize dLim (fun i => hBP 3 c v (96 + i) u) (DBound_shift hf 96) = T
    generalize esum (fun m => hBP 3 c v m u) (95 + 1) = A
    exact CE.eqv [A, T] (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 0))) (e2 := .var 1)
      (fun v => by cering) (fun v => by cering)
  have hC : R.Le (R.ofQ 0) (R.ofQ (mq 12) * R.ofQ U27) :=
    R.mul_nonneg (R.ofQ_le (ofInt_nonneg 12)) (R.ofQ_le (by unfold Q.Le; decide))
  refine R.le_of_eqv_of_le (norm_respects e2) (R.le_trans (dLim_norm_real _ hC fun i =>
    hBP_tailM2G c hc hv i u) (R.le_of_eqv ?_))
  exact RE.eqv [] (e1 := .mul (.mul (.const (mq 12)) (.const U27)) (.const (mq (0 + 2))))
    (e2 := .const (mq 24 * U27)) fun v => by qrh2

/-- The truncation error `96·U27 + 240·U27`. -/
abbrev Etr32G : Q := mq 96 * U27 + mq 240 * U27

/-- **`I(v) = ∫₀⁵ Σ_{m ≤ 95} c(m+1) e^{vu − λ(m+1)eᵘ} du + O(336·U27)`** (`≈ 7·10⁻¹⁰`) for every `Re v ≤ 1`,
  uniformly in `Im v`. -/
theorem IvP3_trunc2G {v : Cx} (hv : R.Le v.re (R.ofQ 2)) :
    R.Le (norm (IvCP 3 c hc v + -intI (gPv c v) (gP_uci c v) (zero_abs_le 5) (mq_abs_le 5))) (R.ofQ Etr32G) := by
  have hd := uci_add (hU32 c hc v 5) (uci_neg (gP_uci c v))
  have e1 := intI_add (hU32 c hc v 5) (uci_neg (gP_uci c v)) hd (zero_abs_le 5) (mq_abs_le 5)
  have e2 := intI_neg (gP_uci c v) (uci_neg (gP_uci c v)) (zero_abs_le 5) (mq_abs_le 5)
  have hC : R.Le (R.ofQ 0) (R.ofQ (mq 24 * U27)) := R.ofQ_le (by unfold Q.Le mq ofInt; decide)
  have hb := intI_bound_R hd (zero_abs_le 5) (mq_abs_le 5) hC fun y _ => gP_split2G c hc hv y
  have hdiff : R.Le (norm (intI (HvP32 c hc v) (hU32 c hc v 5) (zero_abs_le 5) (mq_abs_le 5) +
      -intI (gPv c v) (gP_uci c v) (zero_abs_le 5) (mq_abs_le 5))) (R.ofQ (mq 240 * U27)) := by
    refine R.le_of_eqv_of_le (norm_respects (eqv_symm (eqv_trans e1 (add_respects (eqv_refl _) e2))))
      (R.le_trans hb (R.le_of_eqv ?_))
    exact RE.eqv [] (e1 := .add (.mul (.const (mq 24 * U27)) (.const (Q.abs (mq 5 - 0))))
      (.mul (.const (mq 24 * U27)) (.const (Q.abs (mq 5 - 0))))) (e2 := .const (mq 240 * U27)) fun v => by
        simp only [RE.ev]; unfold Q.Eqv Q.abs mq ofInt; decide
  refine R.le_trans (R.le_of_eqv (norm_respects (tri_alg _ _ (intI (HvP32 c hc v) (hU32 c hc v 5) (zero_abs_le 5) (mq_abs_le 5)))))
    (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (IvP_far2G c hc hv) hdiff) (R.le_of_eqv (R.eqv_symm (ofQ_add' _ _)))))

end Trunc2

end TDLean.Millennium.BSD.MCx
