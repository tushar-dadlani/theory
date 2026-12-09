import TDLean.Millennium.BSDRVZK2

/-!
# Route T, M1, piece (b2), part 3: **`∫₀^∞ T^{−3/2} e^{−π(α²T + β²/T)} dT = β^{−1} e^{−2παβ}`**, choice-free

In the log variable `T = eᵘ` the integral is `∫_ℝ f`, `f(u) = e^{−u/2 − π(α² eᵘ + β² e^{−u})}` (`rkf`). For real
`α, β ∈ [1/(A+1), A]` (`A` a natural number), `BSDRVZK2.rk_int_eq` writes `β ∫_{−N}^{N} f` through the Gaussian
antiderivative `Φ` at the four end points `v(±N)`, `w(±N)`; here they are pushed to `±∞`:

* `v(N), w(N), w(−N) ≥ T + 1` and `v(−N) ≤ −(T + 1)` once `N ≥ 2(A+1)(T+A+1)` (`e^{N/2} ≥ N/2`, `e^{−N/2} ≤ 1`);
* the Gaussian tails (`BSDRVZK1.rkPhi_tail`, `rkPhi_tail2`) then give

  **`|β ∫_{−N}^{N} f − e^{−2παβ}| ≤ 1/(k+1)`** for all `N ≥ N₀(A, k)` and **every** uniform-continuity witness of
  `f` on `[−N, N]` (`rkK_lim`); `f` has one (`rkf_ucOn`). The complex form for `intI` is `rkK_lim_cx`.

For the class Mellin integral (`docs/rvz_scoping.md` §4.1, T1a, the `k ≠ 0` Poisson terms):
`∫₀^∞ T^{−3/2} e^{−π(α²T + β²/T)} dT = e^{−2παβ}/β` with `α = (√3/2)|n + b|`, `β = |k|`.

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.BSD.RVZ

open TDLean.Constructive TDLean.Constructive.Cx Q

set_option linter.style.longLine false
set_option linter.unusedSimpArgs false

/-! ## 1. Small facts -/

/-- `mq a ≤ mq b` as reals forces `a ≤ b`. -/
theorem rk_nat_le {a b : Nat} (h : R.Le (R.ofQ (mq a)) (R.ofQ (mq b))) : a ≤ b := by
  have h3 := h 3
  change Q.Le (mq a) (mq b + (invSucc 3 + invSucc 3)) at h3
  unfold Q.Le at h3
  simp only [add_num, add_den, mq, ofInt, invSucc, show (1 : Q).num = 1 from rfl] at h3
  push_cast at h3
  omega

theorem rkh_nonneg : R.Le (R.ofQ 0) rkh := R.ofQ_le (invSucc_nonneg 1)

theorem rk_hN_nonneg (N : Nat) : R.Le (R.ofQ 0) (rkh * R.ofQ (mq N)) :=
  R.mul_nonneg rkh_nonneg (R.ofQ_le (ofInt_nonneg _))

theorem rk_neg_nonpos {t : R} (h : R.Le (R.ofQ 0) t) : R.Le (-t) (R.ofQ 0) :=
  R.le_of_le_of_eqv (R.neg_le_neg h) (RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun v => by qr2)

theorem rk_exp_le_one {t : R} (h : R.Le t (R.ofQ 0)) : R.Le (R.abs (R.exp t)) (R.ofQ (mq 1)) :=
  R.le_of_eqv_of_le (R.abs_of_nonneg (R.exp_nonneg _)) (R.le_trans (R.exp_mono h)
    (R.le_trans (R.le_of_eqv R.exp_zero) (R.ofQ_le (by unfold Q.Le mq ofInt; decide))))

theorem rkh_negN (N : Nat) : R.Eqv (rkh * R.ofQ (-(mq N))) (-(rkh * R.ofQ (mq N))) :=
  RE.eqv [] (e1 := .mul (.const (invSucc 1)) (.const (-(mq N)))) (e2 := .neg (.mul (.const (invSucc 1)) (.const (mq N))))
    fun v => by rkq

/-- `e^{−N/2} ≤ 1`. -/
theorem rkem_N_le (N : Nat) : R.Le (R.abs (rkem (R.ofQ (mq N)))) (R.ofQ (mq 1)) :=
  rk_exp_le_one (rk_neg_nonpos (rk_hN_nonneg N))

/-- `e^{−N/2} ≤ 1` at `u = −N` for `e^{u/2}`. -/
theorem rkep_mN_le (N : Nat) : R.Le (R.abs (rkep (R.ofQ (-(mq N))))) (R.ofQ (mq 1)) :=
  rk_exp_le_one (R.le_of_eqv_of_le (rkh_negN N) (rk_neg_nonpos (rk_hN_nonneg N)))

theorem rk_le_exp {t : R} (h : R.Le (R.ofQ 0) t) : R.Le t (R.exp t) :=
  R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv [t] (e1 := .var 0) (e2 := .add (.const 0) (.var 0)) fun v => by qringc))
    (R.add_le_add (R.ofQ_le (by unfold Q.Le; decide)) (R.le_refl _))) (R.one_add_le_exp h)

/-- `e^{N/2} ≥ N/2`. -/
theorem rkep_N_ge (N : Nat) : R.Le (rkh * R.ofQ (mq N)) (rkep (R.ofQ (mq N))) := rk_le_exp (rk_hN_nonneg N)

/-- `e^{N/2} ≥ N/2` at `u = −N` for `e^{−u/2}`. -/
theorem rkem_mN_ge (N : Nat) : R.Le (rkh * R.ofQ (mq N)) (rkem (R.ofQ (-(mq N)))) := by
  have e : R.Eqv (-(rkh * R.ofQ (-(mq N)))) (rkh * R.ofQ (mq N)) :=
    R.eqv_trans (R.neg_respects (rkh_negN N)) (RE.eqv [rkh * R.ofQ (mq N)] (e1 := .neg (.neg (.var 0))) (e2 := .var 0)
      fun v => by qringc)
  exact R.le_trans (rk_le_exp (rk_hN_nonneg N)) (R.le_of_eqv (R.exp_respects (R.eqv_symm e)))

/-- The threshold `2(A+1)(T+A+1)`. -/
abbrev rkNb (A T : Nat) : Nat := 2 * (A + 1) * (T + A + 1)

/-- **`α P ≥ T + A + 1`** for `α ≥ 1/(A+1)`, `P ≥ N/2`, `N ≥ 2(A+1)(T+A+1)`. -/
theorem rk_lowP {A T N : Nat} {α P : R} (hα0 : R.Le (R.ofQ (invSucc A)) α) (hP : R.Le (rkh * R.ofQ (mq N)) P)
    (hN : rkNb A T ≤ N) : R.Le (R.ofQ (mq (T + A + 1))) (α * P) := by
  have hP0 : R.Le (R.ofQ 0) P := R.le_trans (rk_hN_nonneg N) hP
  have h1 : R.Le (R.ofQ (invSucc A) * P) (α * P) := R.mul_le_mul_nonneg hα0 hP0
  have h2 : R.Le (R.ofQ (invSucc A) * (rkh * R.ofQ (mq (rkNb A T)))) (R.ofQ (invSucc A) * P) :=
    R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg A)) (R.le_trans (R.mul_le_mul_left' rkh_nonneg (rk_mqN_le hN)) hP)
  refine R.le_trans (R.le_of_eqv ?_) (R.le_trans h2 h1)
  exact RE.eqv [] (e1 := .const (mq (T + A + 1)))
    (e2 := .mul (.const (invSucc A)) (.mul (.const (invSucc 1)) (.const (mq (rkNb A T))))) fun v => by rkq

/-- `X ≥ T + A + 1`, `|Y| ≤ A` give `X + Y ≥ T + 1`. -/
theorem rk_low_add {A T : Nat} {X Y : R} (hX : R.Le (R.ofQ (mq (T + A + 1))) X) (hY : R.Le (R.abs Y) (R.ofQ (mq A))) :
    R.Le (R.ofQ (mq (T + 1))) (X + Y) := by
  have hY' : R.Le (-R.ofQ (mq A)) Y :=
    R.le_trans (R.neg_le_neg hY) (rk_neg_abs_le Y)
  refine R.le_trans (R.le_of_eqv ?_) (R.add_le_add hX hY')
  exact RE.eqv [] (e1 := .const (mq (T + 1))) (e2 := .add (.const (mq (T + A + 1))) (.neg (.const (mq A)))) fun v => by rkq

theorem rk_low_sub {A T : Nat} {X Y : R} (hX : R.Le (R.ofQ (mq (T + A + 1))) X) (hY : R.Le (R.abs Y) (R.ofQ (mq A))) :
    R.Le (R.ofQ (mq (T + 1))) (X + -Y) :=
  rk_low_add hX (rkb_neg hY)

theorem rkb_mul1 {a b : R} {A : Nat} (ha : R.Le (R.abs a) (R.ofQ (mq A))) (hb : R.Le (R.abs b) (R.ofQ (mq 1))) :
    R.Le (R.abs (a * b)) (R.ofQ (mq A)) := by
  have h := rkb_mul ha hb
  rwa [Nat.mul_one] at h

/-! ## 2. The end points -/

section
variable {α β : R} {A T N : Nat} (hα0 : R.Le (R.ofQ (invSucc A)) α) (hα : R.Le (R.abs α) (R.ofQ (mq A)))
  (hβ0 : R.Le (R.ofQ (invSucc A)) β) (hβ : R.Le (R.abs β) (R.ofQ (mq A))) (hN : rkNb A T ≤ N)

include hα0 hβ hN in
theorem rkv_N_ge : R.Le (R.ofQ (mq (T + 1))) (rkv α β (R.ofQ (mq N))) :=
  rk_low_sub (rk_lowP hα0 (rkep_N_ge N) hN) (rkb_mul1 hβ (rkem_N_le N))

include hα0 hβ hN in
theorem rkw_N_ge : R.Le (R.ofQ (mq (T + 1))) (rkw α β (R.ofQ (mq N))) :=
  rk_low_add (rk_lowP hα0 (rkep_N_ge N) hN) (rkb_mul1 hβ (rkem_N_le N))

include hβ0 hα hN in
theorem rkw_mN_ge : R.Le (R.ofQ (mq (T + 1))) (rkw α β (R.ofQ (-(mq N)))) := by
  have h := rk_low_add (rk_lowP hβ0 (rkem_mN_ge N) hN) (rkb_mul1 hα (rkep_mN_le N))
  refine R.le_of_le_of_eqv h ?_
  exact RE.eqv [α * rkep (R.ofQ (-(mq N))), β * rkem (R.ofQ (-(mq N)))] (e1 := .add (.var 1) (.var 0))
    (e2 := .add (.var 0) (.var 1)) fun v => by qring

include hβ0 hα hN in
theorem rkv_mN_le : R.Le (rkv α β (R.ofQ (-(mq N)))) (R.ofQ (-(mq (T + 1)))) := by
  have h := rk_low_sub (rk_lowP hβ0 (rkem_mN_ge N) hN) (rkb_mul1 hα (rkep_mN_le N))
  have h2 := R.neg_le_neg h
  refine R.le_trans (R.le_of_eqv ?_) (R.le_trans h2 (R.le_of_eqv ?_))
  · exact RE.eqv [α * rkep (R.ofQ (-(mq N))), β * rkem (R.ofQ (-(mq N)))] (e1 := .add (.var 0) (.neg (.var 1)))
      (e2 := .neg (.add (.var 1) (.neg (.var 0)))) fun v => by qring
  · exact RE.eqv [] (e1 := .neg (.const (mq (T + 1)))) (e2 := .const (-(mq (T + 1)))) fun v => Q.eqv_refl _

end

/-! ## 3. The limit -/

/-- The bound `C = Cbd(8A² + 2) ≥ e^{|c|}` and the inner accuracy `k' = 12 C (k+1)`. -/
abbrev rkCe (A : Nat) : Nat := Cbd (rkCc A + 2)

abbrev rkk (A k : Nat) : Nat := 12 * rkCe A * (k + 1)

/-- The threshold `N₀(A, k)`. -/
abbrev rkN0K (A k : Nat) : Nat := rkNb A (rkN0 (rkk A k)) + 1

theorem rk_err_alg (c1 c2 P1 P2 Q1 Q2 : R) :
    R.Eqv (c1 * (P1 + -P2) + -(c2 * (Q1 + -Q2)) + -c1) (c1 * (P1 + -P2 + -R.ofQ 1) + -(c2 * (Q1 + -Q2))) :=
  RE.eqv [c1, c2, P1, P2, Q1, Q2]
    (e1 := .add (.add (.mul (.var 0) (.add (.var 2) (.neg (.var 3)))) (.neg (.mul (.var 1) (.add (.var 4) (.neg (.var 5)))))) (.neg (.var 0)))
    (e2 := .add (.mul (.var 0) (.add (.add (.var 2) (.neg (.var 3))) (.neg (.const 1)))) (.neg (.mul (.var 1) (.add (.var 4) (.neg (.var 5))))))
    fun v => by qringc

theorem rk_err_q (C k : Nat) :
    Q.Le (mq C * (ofInt ((4 : Nat) : Int) * invSucc (12 * C * (k + 1))) + mq C * (ofInt ((8 : Nat) : Int) * invSucc (12 * C * (k + 1))))
      (invSucc k) := by
  refine Q.le_trans (Q.le_of_eqv ?_) (ofInt_mul_invSucc_le (S := 12 * C) (p := 12 * C * (k + 1)) (m := k) (Nat.le_succ _))
  unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul]; push_cast; ring

/-- **The `K_{1/2}` integral**: for real `α, β ∈ [1/(A+1), A]` and every `k`, there is `N₀` such that for all
`N ≥ N₀` and every uniform-continuity witness of `f(u) = e^{−u/2 − π(α²eᵘ + β²e^{−u})}` on `[−N, N]`,
`|β ∫_{−N}^{N} f − e^{−2παβ}| ≤ 1/(k+1)`; i.e. `∫₀^∞ T^{−3/2} e^{−π(α²T + β²/T)} dT = e^{−2παβ}/β`. -/
theorem rkK_lim {α β : R} {A : Nat} (hα0 : R.Le (R.ofQ (invSucc A)) α) (hα : R.Le (R.abs α) (R.ofQ (mq A)))
    (hβ0 : R.Le (R.ofQ (invSucc A)) β) (hβ : R.Le (R.abs β) (R.ofQ (mq A))) (k : Nat) :
    ∃ N0, ∀ N, N0 ≤ N → ∀ {ω : Nat → Nat} (hf : R.UCOn (rkf α β) N ω),
      R.Le (R.abs (β * R.integral hf (negmq_abs_le N) (mq_abs_le N) + -R.exp (-rkc α β))) (R.ofQ (invSucc k)) := by
  refine ⟨rkN0K A k, fun N hN ω hf => ?_⟩
  have hN1 : 1 ≤ N := Nat.le_trans (Nat.le_add_left 1 _) hN
  have hNb : rkNb A (rkN0 (rkk A k)) ≤ N := Nat.le_trans (Nat.le_succ _) hN
  have eI := rk_int_eq hα hβ hN1 hf
  -- the end points
  have v1 := rkv_N_ge hα0 hβ hNb
  have v2 := rkv_mN_le hα hβ0 hNb
  have w1 := rkw_N_ge hα0 hβ hNb
  have w2 := rkw_mN_ge hα hβ0 hNb
  have bv1 := rkb_mono (rkv_bd hα hβ (rk_abs_mq N)) (Nat.le_succ (rkVb A N))
  have bv2 := rkb_mono (rkv_bd hα hβ (rk_abs_negmq N)) (Nat.le_succ (rkVb A N))
  have bw1 := rkb_mono (rkw_bd hα hβ (rk_abs_mq N)) (Nat.le_succ (rkVb A N))
  have bw2 := rkb_mono (rkw_bd hα hβ (rk_abs_negmq N)) (Nat.le_succ (rkVb A N))
  have hTM : rkN0 (rkk A k) ≤ rkVb A N :=
    Nat.le_of_succ_le_succ (rk_nat_le (R.le_trans v1 (rk_le_of_abs bv1)))
  have t1 := rkPhi_tail (K := rkKc A N) (Nat.le_refl _) hTM (Nat.le_refl _) bv1 bv2 v1 v2
  have t2 := rkPhi_tail2 (K := rkKc A N) (Nat.le_refl _) hTM (Nat.le_refl _) bw1 bw2 w1 w2
  have hc := rkc_bd hα hβ
  have c1 := rkb_exp (rkb_neg hc)
  have c2 := rkb_exp hc
  refine R.le_of_eqv_of_le (R.abs_respects (R.add_respects eI (R.eqv_refl _))) ?_
  refine R.le_of_eqv_of_le (R.abs_respects (rk_err_alg _ _ _ _ _ _)) ?_
  refine R.le_trans (R.abs_add_le _ _) ?_
  refine R.le_trans (R.add_le_add (R.abs_mul_le_of (ofInt_nonneg _) c1)
    (R.le_of_eqv_of_le (R.abs_neg_eqv _) (R.abs_mul_le_of (ofInt_nonneg _) c2))) ?_
  refine R.le_trans (R.add_le_add (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) t1)
    (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) t2)) ?_
  refine R.le_trans (R.le_of_eqv ?_) (R.ofQ_le (rk_err_q (rkCe A) k))
  exact RE.eqv [] (e1 := .add (.mul (.const (mq (rkCe A))) (.const (ofInt ((4 : Nat) : Int) * invSucc (rkk A k))))
      (.mul (.const (mq (rkCe A))) (.const (ofInt ((8 : Nat) : Int) * invSucc (rkk A k)))))
    (e2 := .const (mq (rkCe A) * (ofInt ((4 : Nat) : Int) * invSucc (12 * rkCe A * (k + 1))) +
      mq (rkCe A) * (ofInt ((8 : Nat) : Int) * invSucc (12 * rkCe A * (k + 1))))) fun v => Q.eqv_refl _

/-- The integral of a function equal to `0`. -/
theorem rk_integral_zero {f : R → R} {M : Nat} {ω : Nat → Nat} (h : R.UCOn f M ω) (hz : ∀ x, R.Eqv (f x) (R.ofQ 0))
    (hM : 1 ≤ M) {a b : Q} (ha : Q.Le (Q.abs a) (mq M)) (hb : Q.Le (Q.abs b) (mq M)) : R.Eqv (R.integral h ha hb) (R.ofQ 0) :=
  R.eqv_trans (R.integral_eq_of_deriv h (R.HasDerivOnR.congr (R.HasDerivOnR.const (R.ofQ 0) M (fun k => k))
      fun x => R.eqv_symm (hz x)) (fun _ _ _ => R.eqv_refl _) hM ha hb)
    (RE.eqv [] (e1 := .add (.const 0) (.neg (.const 0))) (e2 := .const 0) fun v => by qr2)

theorem rk_reUCI {f : R → R} {M : Nat} {ω : Nat → Nat} (hg : UCI (fun u => ofR (f u)) M ω) : R.UCOn f M ω :=
  fun k x y hx hy hxy => reUCI hg k x y hx hy hxy

theorem rk_re_ofR (f : R → R) (x : R) : R.Eqv (ofR (f x)).re (f x) := R.eqv_refl _

theorem rk_im_ofR (f : R → R) (x : R) : R.Eqv (ofR (f x)).im (R.ofQ 0) := R.eqv_refl _

/-- The real and imaginary parts of `β I − c` for `I = ∫ ofR ∘ f`. -/
theorem rk_cx_norm {f : R → R} {M : Nat} {ω : Nat → Nat} (hg : UCI (fun u => ofR (f u)) M ω) (hM : 1 ≤ M) (β c : R) :
    R.Eqv (norm (ofR β * intI (fun u => ofR (f u)) hg (negmq_abs_le M) (mq_abs_le M) + -ofR c))
      (R.abs (β * R.integral (rk_reUCI hg) (negmq_abs_le M) (mq_abs_le M) + -c)) := by
  have eI : R.Eqv (R.integral (reUCI hg) (negmq_abs_le M) (mq_abs_le M)) (R.integral (rk_reUCI hg) (negmq_abs_le M) (mq_abs_le M)) :=
    R.integral_unique (R.IsIntegralOn_congr (fun x => rk_re_ofR f x) (R.integral_spec (reUCI hg) _ _))
      (R.integral_spec (rk_reUCI hg) _ _)
  have hJ : R.Eqv (R.integral (imUCI hg) (negmq_abs_le M) (mq_abs_le M)) (R.ofQ 0) :=
    rk_integral_zero (imUCI hg) (fun x => rk_im_ofR f x) hM _ _
  change R.Eqv (R.abs (β * R.integral (reUCI hg) (negmq_abs_le M) (mq_abs_le M) + -(R.ofQ 0 * R.integral (imUCI hg) (negmq_abs_le M) (mq_abs_le M)) + -c) +
    R.abs (β * R.integral (imUCI hg) (negmq_abs_le M) (mq_abs_le M) + R.ofQ 0 * R.integral (reUCI hg) (negmq_abs_le M) (mq_abs_le M) + -R.ofQ 0)) _
  generalize R.integral (imUCI hg) (negmq_abs_le M) (mq_abs_le M) = J at hJ ⊢
  generalize R.integral (reUCI hg) (negmq_abs_le M) (mq_abs_le M) = I at eI ⊢
  generalize R.integral (rk_reUCI hg) (negmq_abs_le M) (mq_abs_le M) = I' at eI ⊢
  have hre : R.Eqv (β * I + -(R.ofQ 0 * J) + -c) (β * I' + -c) :=
    R.eqv_trans (RE.eqv [β, I, J, c] (e1 := .add (.add (.mul (.var 0) (.var 1)) (.neg (.mul (.const 0) (.var 2)))) (.neg (.var 3)))
      (e2 := .add (.mul (.var 0) (.var 1)) (.neg (.var 3))) fun v => by qringc)
      (R.add_respects (R.mul_respects (R.eqv_refl _) eI) (R.eqv_refl _))
  have him : R.Eqv (β * J + R.ofQ 0 * I + -R.ofQ 0) (R.ofQ 0) :=
    R.eqv_trans (R.add_respects (R.add_respects (R.mul_respects (R.eqv_refl _) hJ) (R.eqv_refl _)) (R.eqv_refl _))
      (RE.eqv [β, I] (e1 := .add (.add (.mul (.var 0) (.const 0)) (.mul (.const 0) (.var 1))) (.neg (.const 0)))
        (e2 := .const 0) fun v => by qringc)
  refine R.eqv_trans (R.add_respects (R.abs_respects hre) (R.eqv_trans (R.abs_respects him) R.abs_zero_eqv)) ?_
  exact RE.eqv [R.abs (β * I' + -c)] (e1 := .add (.var 0) (.const 0)) (e2 := .var 0) fun v => by qringc

/-- **The `K_{1/2}` integral, complex form** (for `intI`): `‖β ∫_{−N}^{N} f − e^{−2παβ}‖ ≤ 1/(k+1)` for all
`N ≥ N₀` and every uniform-continuity witness of `u ↦ f(u)` (as a complex function) on `[−N, N]`. -/
theorem rkK_lim_cx {α β : R} {A : Nat} (hα0 : R.Le (R.ofQ (invSucc A)) α) (hα : R.Le (R.abs α) (R.ofQ (mq A)))
    (hβ0 : R.Le (R.ofQ (invSucc A)) β) (hβ : R.Le (R.abs β) (R.ofQ (mq A))) (k : Nat) :
    ∃ N0, ∀ N, N0 ≤ N → ∀ {ω : Nat → Nat} (hg : UCI (fun u => ofR (rkf α β u)) N ω),
      R.Le (norm (ofR β * intI (fun u => ofR (rkf α β u)) hg (negmq_abs_le N) (mq_abs_le N) + -ofR (R.exp (-rkc α β))))
        (R.ofQ (invSucc k)) := by
  obtain ⟨N0, hN0⟩ := rkK_lim hα0 hα hβ0 hβ k
  refine ⟨N0 + 1, fun N hN' ω hg => ?_⟩
  have hN : N0 ≤ N := Nat.le_trans (Nat.le_add_right _ _) hN'
  have hM : 1 ≤ N := Nat.le_trans (Nat.le_add_left 1 N0) hN'
  exact R.le_of_eqv_of_le (rk_cx_norm hg hM β _) (hN0 N hN (rk_reUCI hg))

end TDLean.Millennium.BSD.RVZ

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rk_nat_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rk_nat_le

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rkh_nonneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rkh_nonneg

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rk_hN_nonneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rk_hN_nonneg

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rk_neg_nonpos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rk_neg_nonpos

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rk_exp_le_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rk_exp_le_one

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rkh_negN' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rkh_negN

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rkem_N_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rkem_N_le

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rkep_mN_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rkep_mN_le

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rk_le_exp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rk_le_exp

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rkep_N_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rkep_N_ge

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rkem_mN_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rkem_mN_ge

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rk_lowP' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rk_lowP

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rk_low_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rk_low_add

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rk_low_sub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rk_low_sub

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rkb_mul1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rkb_mul1

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rkv_N_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rkv_N_ge

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rkw_N_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rkw_N_ge

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rkw_mN_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rkw_mN_ge

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rkv_mN_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rkv_mN_le

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rk_err_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rk_err_alg

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rk_err_q' depends on axioms: [propext] -/
#guard_msgs in
#print axioms rk_err_q

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rkK_lim' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rkK_lim

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rk_integral_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rk_integral_zero

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rk_reUCI' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rk_reUCI

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rk_re_ofR' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rk_re_ofR

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rk_im_ofR' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rk_im_ofR

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rk_cx_norm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rk_cx_norm

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rkK_lim_cx' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rkK_lim_cx
