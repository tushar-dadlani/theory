import TDLean.Millennium.BSDRVZ3
import TDLean.Constructive.CxLineSeries

/-!
# Route T, M1, piece (b4), part 3: `∫_ℝ S₁(t, b) dt = 1 − 2b` for the series itself, all `b ∈ (0, 1)`

`BSDRVZ3.rv_S1_int` is the double limit `lim_N lim_J ∫_{−N}^{N} S₁^{(J)}`. Here the `j`-series is summed first:

* **decay** (`rvf_dec`): `|f(t, x)| ≤ K_f(M) (j + 1)^{−2}` for `|t| ≤ M` and `j + 1 ≤ (d+1)x`, from
  `g x² ≤ e^{−t/2}`, `g x⁴ ≤ 4 e^{t/2} e^{−2t}` (`y² e^{−y} ≤ 4`) and `x³ ≤ x² + x⁴`;
* **the function** `S₁(t, b) = Σ_{j≥0} (f(t, j + b) − f(t, j + 1 − b))` (`rvS1`, a `dLim`; `t` is clamped to `[−M, M]`,
  which changes nothing on the box, `rvS1_eq`) and its **uniform continuity** (`rvS1_uci`, from the generic
  `uci_dLim`: a uniform limit of uniformly continuous partial sums);
* **the limit** (`rv_S1_lim`): `‖∫_{−N}^{N} S₁(t, b) dt − (1 − 2b)‖ ≤ 1/(k+1)` for `N ≥ N₀(k)`, `0 < b ≤ ½`
  (the series against its partial sums uniformly on `[−N, N]`, then `rv_S1_int`);
* **oddness** (`rvS1t_odd`, `rvS1_odd`): `S₁(t, 1 − b) = −S₁(t, b)`, hence (`rv_S1_lim_gen`) the same limit
  `1 − 2b` (`rvwZ`, signed) for every `b = a/(d+1) ∈ (0, 1)`.

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.BSD.RVZ

open TDLean.Constructive TDLean.Constructive.Cx Q

set_option linter.unusedSimpArgs false

/-! ## 1. Decay of `f(t, x)` uniformly for `|t| ≤ M` -/

/-- `e^{−y} y² ≤ 4` for `y ≥ 0`. -/
theorem rv_expneg_sq {y : R} (hy : R.Le (R.ofQ 0) y) : R.Le (R.exp (-y) * (y * y)) (R.ofQ (mq 4)) := by
  have hh : R.Le (R.ofQ 0) (R.ofQ (invSucc 1) * y) := R.mul_nonneg (R.ofQ_le (invSucc_nonneg 1)) hy
  have z1 := rv_expneg_mul hh
  have z0 : R.Le (R.ofQ 0) (R.exp (-(R.ofQ (invSucc 1) * y)) * (R.ofQ (invSucc 1) * y)) := R.mul_nonneg (R.exp_nonneg _) hh
  have zz := rmul_le2 z1 z1 (R.ofQ_le (by unfold Q.Le; decide)) z0
  have ey : R.Eqv (R.exp (-y)) (R.exp (-(R.ofQ (invSucc 1) * y)) * R.exp (-(R.ofQ (invSucc 1) * y))) :=
    R.eqv_trans (R.exp_respects (RE.eqv [y] (e1 := .neg (.var 0))
      (e2 := .add (.neg (.mul (.const (invSucc 1)) (.var 0))) (.neg (.mul (.const (invSucc 1)) (.var 0)))) fun v => by qrv)) (R.exp_add _ _)
  refine R.le_trans (R.le_of_eqv (R.eqv_trans (R.mul_respects ey (R.eqv_refl _)) ?_)) (R.le_trans (R.mul_le_mul_left' (rv_mq_nn 4) zz)
    (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq 4)) (.mul (.const 1) (.const 1))) (e2 := .const (mq 4)) fun v => by qrv)))
  exact RE.eqv [R.exp (-(R.ofQ (invSucc 1) * y)), y]
    (e1 := .mul (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))
    (e2 := .mul (.const (mq 4)) (.mul (.mul (.var 0) (.mul (.const (invSucc 1)) (.var 1))) (.mul (.var 0) (.mul (.const (invSucc 1)) (.var 1)))))
    fun v => by qrv

/-- `g(t, x) x² ≤ e^{−t/2}`. -/
theorem rvg_x2 (t x : R) : R.Le (rvg t x * (x * x)) (R.exp (-(R.ofQ (invSucc 1) * t))) := by
  have hy0 : R.Le (R.ofQ 0) (rvq t x) := R.mul_nonneg (R.mul_nonneg rv_pi_nn (R.mul_self_nonneg x)) (R.exp_nonneg t)
  have hxx : R.Le (x * x * R.exp t) (rvq t x) := R.mul_le_mul_nonneg (rv_le_pi_mul (R.mul_self_nonneg x)) (R.exp_nonneg t)
  have hc : R.Le (R.exp (-rvq t x) * (x * x)) (R.exp (-t)) :=
    rv_strip_exp (R.le_trans (R.mul_le_mul_left' (R.exp_nonneg _) hxx) (rv_expneg_mul hy0))
  have hX : R.Eqv (rvg t x) (R.exp (R.ofQ (invSucc 1) * t) * R.exp (-rvq t x)) := R.exp_add _ _
  have hE : R.Eqv (R.exp (R.ofQ (invSucc 1) * t) * R.exp (-t)) (R.exp (-(R.ofQ (invSucc 1) * t))) :=
    R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.exp_respects (rv_half_split t))
  refine R.le_trans (R.le_of_eqv (R.eqv_trans (R.mul_respects hX (R.eqv_refl _)) ?_))
    (R.le_trans (R.mul_le_mul_left' (R.exp_nonneg _) hc) (R.le_of_eqv hE))
  exact RE.eqv [R.exp (R.ofQ (invSucc 1) * t), R.exp (-rvq t x), x] (e1 := .mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 2)))
    (e2 := .mul (.var 0) (.mul (.var 1) (.mul (.var 2) (.var 2)))) fun v => by qrv

/-- `g(t, x) x⁴ ≤ 4 e^{t/2} e^{−2t}`. -/
theorem rvg_x4 (t x : R) : R.Le (rvg t x * ((x * x) * (x * x))) (R.ofQ (mq 4) * (R.exp (R.ofQ (invSucc 1) * t) * R.exp (-(t + t)))) := by
  have hy0 : R.Le (R.ofQ 0) (rvq t x) := R.mul_nonneg (R.mul_nonneg rv_pi_nn (R.mul_self_nonneg x)) (R.exp_nonneg t)
  have hY0 : R.Le (R.ofQ 0) (x * x * R.exp t) := R.mul_nonneg (R.mul_self_nonneg x) (R.exp_nonneg t)
  have hxx : R.Le (x * x * R.exp t) (rvq t x) := R.mul_le_mul_nonneg (rv_le_pi_mul (R.mul_self_nonneg x)) (R.exp_nonneg t)
  have hYY : R.Le ((x * x * R.exp t) * (x * x * R.exp t)) (rvq t x * rvq t x) := rmul_le2 hxx hxx hy0 hY0
  have hs := rv_expneg_sq hy0
  have hX : R.Eqv (rvg t x) (R.exp (R.ofQ (invSucc 1) * t) * R.exp (-rvq t x)) := R.exp_add _ _
  have e2 : R.Eqv (R.exp (-t) * R.exp (-t)) (R.exp (-(t + t))) :=
    R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.exp_respects (RE.eqv [t] (e1 := .add (.neg (.var 0)) (.neg (.var 0))) (e2 := .neg (.add (.var 0) (.var 0))) fun v => by qrv))
  have e1 := R.exp_mul_exp_neg t
  -- `g x⁴ = e^{t/2} (e^{−y} Y²) (e^{−t})²` with `Y = x² eᵗ`
  have alg : R.Eqv (rvg t x * ((x * x) * (x * x)))
      (R.exp (R.ofQ (invSucc 1) * t) * (R.exp (-rvq t x) * ((x * x * R.exp t) * (x * x * R.exp t))) * (R.exp (-t) * R.exp (-t))) := by
    refine R.eqv_trans (R.mul_respects hX (R.eqv_refl _)) (R.eqv_trans (RE.eqv [R.exp (R.ofQ (invSucc 1) * t), R.exp (-rvq t x), x]
      (e1 := .mul (.mul (.var 0) (.var 1)) (.mul (.mul (.var 2) (.var 2)) (.mul (.var 2) (.var 2))))
      (e2 := .mul (.mul (.mul (.var 0) (.var 1)) (.mul (.mul (.var 2) (.var 2)) (.mul (.var 2) (.var 2)))) (.mul (.const 1) (.const 1))) fun v => by qrv)
      (R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.eqv_symm e1) (R.eqv_symm e1))) ?_))
    exact RE.eqv [R.exp (R.ofQ (invSucc 1) * t), R.exp (-rvq t x), x, R.exp t, R.exp (-t)]
      (e1 := .mul (.mul (.mul (.var 0) (.var 1)) (.mul (.mul (.var 2) (.var 2)) (.mul (.var 2) (.var 2)))) (.mul (.mul (.var 3) (.var 4)) (.mul (.var 3) (.var 4))))
      (e2 := .mul (.mul (.var 0) (.mul (.var 1) (.mul (.mul (.mul (.var 2) (.var 2)) (.var 3)) (.mul (.mul (.var 2) (.var 2)) (.var 3))))) (.mul (.var 4) (.var 4)))
      fun v => by qrv
  refine R.le_trans (R.le_of_eqv alg) (R.le_trans (R.mul_le_mul_nonneg (R.mul_le_mul_left' (R.exp_nonneg _)
    (R.le_trans (R.mul_le_mul_left' (R.exp_nonneg _) hYY) hs)) (R.mul_nonneg (R.exp_nonneg _) (R.exp_nonneg _))) (R.le_of_eqv ?_))
  refine R.eqv_trans (R.mul_respects (R.eqv_refl _) e2) ?_
  exact RE.eqv [R.exp (R.ofQ (invSucc 1) * t), R.exp (-(t + t))] (e1 := .mul (.mul (.var 0) (.const (mq 4))) (.var 1))
    (e2 := .mul (.const (mq 4)) (.mul (.var 0) (.var 1))) fun v => by qrv

/-- `x³ ≤ x² + x⁴`. -/
theorem rv_cube_le (x : R) : R.Le (x * (x * x)) (x * x + (x * x) * (x * x)) := by
  refine R.le_of_sub_nonneg (R.le_trans (rv_nn_add (R.mul_self_nonneg (x * (x + -R.ofQ (invSucc 1))))
    (R.mul_nonneg (R.ofQ_le (show Q.Le 0 (mq 3 * invSucc 3) by unfold Q.Le; decide)) (R.mul_self_nonneg x))) (R.le_of_eqv ?_))
  exact RE.eqv [x] (e1 := .add (.mul (.mul (.var 0) (.add (.var 0) (.neg (.const (invSucc 1))))) (.mul (.var 0) (.add (.var 0) (.neg (.const (invSucc 1))))))
      (.mul (.const (mq 3 * invSucc 3)) (.mul (.var 0) (.var 0))))
    (e2 := .add (.add (.mul (.var 0) (.var 0)) (.mul (.mul (.var 0) (.var 0)) (.mul (.var 0) (.var 0)))) (.neg (.mul (.var 0) (.mul (.var 0) (.var 0)))))
    fun v => by qrv

/-- The constant `K_f(M) = (d+1)² (e^M + 4 e^M e^{2M})`. -/
abbrev rvKf (d M : Nat) : Nat := (d + 1) * (d + 1) * (eB M + 4 * (eB M * eB (M + M)))

/-- **`|f(t, x)| ≤ K_f(M) (j + 1)^{−2}`** for `|t| ≤ M`, `x ≥ 0`, `j + 1 ≤ (d + 1) x`. -/
theorem rvf_dec {M d j : Nat} {t x : R} (ht : InM M t) (hx0 : R.Le (R.ofQ 0) x)
    (hjx : R.Le (R.ofQ (mq (j + 1))) (R.ofQ (mq (d + 1)) * x)) :
    R.Le (R.abs (rvf t x)) (R.ofQ (mq (rvKf d M)) * rvrp j) := by
  have hg := rvg_nn t x
  refine R.le_trans (R.le_of_eqv (R.abs_of_nonneg (R.mul_nonneg hx0 hg))) (rv_div_rp ?_)
  have hD := rv_mq_nn (d + 1)
  have hJ1 := rv_mq_nn (j + 1)
  have hJ : R.Le (R.ofQ (mq (j + 1)) * R.ofQ (mq (j + 1))) ((R.ofQ (mq (d + 1)) * x) * (R.ofQ (mq (d + 1)) * x)) :=
    rmul_le2 hjx hjx (R.mul_nonneg hD hx0) hJ1
  have b1 : R.Le (R.exp (-(R.ofQ (invSucc 1) * t))) (R.ofQ (mq (eB M))) :=
    rv_exp_le (rv_neg_bd (rv_half_bd ht))
  have b2 : R.Le (R.exp (R.ofQ (invSucc 1) * t)) (R.ofQ (mq (eB M))) := rv_exp_le (rv_half_bd ht)
  have b3 : R.Le (R.exp (-(t + t))) (R.ofQ (mq (eB (M + M)))) := rv_exp_le (rv_neg_bd (rv_add_bd ht ht))
  have b23 : R.Le (R.exp (R.ofQ (invSucc 1) * t) * R.exp (-(t + t))) (R.ofQ (mq (eB M)) * R.ofQ (mq (eB (M + M)))) :=
    rmul_le2 b2 b3 (rv_mq_nn _) (R.exp_nonneg _)
  -- `x g (j+1)² ≤ D² (g x² + g x⁴)`
  have s1 : R.Le (x * rvg t x * (R.ofQ (mq (j + 1)) * R.ofQ (mq (j + 1))))
      ((R.ofQ (mq (d + 1)) * R.ofQ (mq (d + 1))) * (rvg t x * (x * x) + rvg t x * ((x * x) * (x * x)))) := by
    refine R.le_trans (R.mul_le_mul_left' (R.mul_nonneg hx0 hg) hJ) (R.le_trans (R.le_of_eqv ?_)
      (R.mul_le_mul_left' (R.mul_nonneg hD hD) (R.le_trans (R.mul_le_mul_left' hg (rv_cube_le x)) (R.le_of_eqv ?_))))
    · exact RE.eqv [x, rvg t x, R.ofQ (mq (d + 1))] (e1 := .mul (.mul (.var 0) (.var 1)) (.mul (.mul (.var 2) (.var 0)) (.mul (.var 2) (.var 0))))
        (e2 := .mul (.mul (.var 2) (.var 2)) (.mul (.var 1) (.mul (.var 0) (.mul (.var 0) (.var 0))))) fun v => by qrv
    · exact RE.eqv [x, rvg t x] (e1 := .mul (.var 1) (.add (.mul (.var 0) (.var 0)) (.mul (.mul (.var 0) (.var 0)) (.mul (.var 0) (.var 0)))))
        (e2 := .add (.mul (.var 1) (.mul (.var 0) (.var 0))) (.mul (.var 1) (.mul (.mul (.var 0) (.var 0)) (.mul (.var 0) (.var 0))))) fun v => by qrv
  refine R.le_trans s1 (R.le_trans (R.mul_le_mul_left' (R.mul_nonneg hD hD) (R.add_le_add (R.le_trans (rvg_x2 t x) b1)
    (R.le_trans (rvg_x4 t x) (R.mul_le_mul_left' (rv_mq_nn 4) b23)))) (R.le_of_eqv ?_))
  exact RE.eqv [] (e1 := .mul (.mul (.const (mq (d + 1))) (.const (mq (d + 1)))) (.add (.const (mq (eB M)))
      (.mul (.const (mq 4)) (.mul (.const (mq (eB M))) (.const (mq (eB (M + M))))))))
    (e2 := .const (mq (rvKf d M))) fun v => by qrv

/-! ## 2. `S₁(t, b)` as a function, and its uniform continuity -/

/-- `j + 1 ≤ (d + 1)(j + 1 − b)` for `a ≤ d`. -/
theorem rv_j1_le_xR {a d : Nat} (had : a ≤ d) (j : Nat) : Q.Le (mq (j + 1)) (mq (d + 1) * rvxR a d j) := by
  unfold Q.Le
  show ((j + 1 : Nat) : Int) * (((1 * (d + 1)) : Nat) : Int) ≤ (((d + 1 : Nat) : Int) * ((j * (d + 1) + (d + 1 - a) : Nat) : Int)) * ((1 : Nat) : Int)
  have h1 : j + 1 ≤ j * (d + 1) + (d + 1 - a) := by rw [Nat.mul_succ]; omega
  have h2 := Nat.mul_le_mul_right (d + 1) h1
  have h3 : ((j + 1) * (1 * (d + 1)) : Nat) ≤ (d + 1) * (j * (d + 1) + (d + 1 - a)) * 1 := by
    rw [Nat.one_mul, Nat.mul_one, Nat.mul_comm (d + 1)]; exact h2
  have h4 := Int.ofNat_le.2 h3
  rw [Int.natCast_mul, Int.natCast_mul, Int.natCast_mul] at h4; exact h4

theorem rv_jx_R {d j : Nat} {q : Q} (h : Q.Le (mq (j + 1)) (mq (d + 1) * q)) :
    R.Le (R.ofQ (mq (j + 1))) (R.ofQ (mq (d + 1)) * R.ofQ q) :=
  R.le_trans (R.ofQ_le h) (R.le_of_eqv (RE.eqv [] (e1 := .const (mq (d + 1) * q)) (e2 := .mul (.const (mq (d + 1))) (.const q)) fun v => by qrv))

theorem rv_zero_le_xR (a d j : Nat) : Q.Le 0 (rvxR a d j) := by
  unfold Q.Le; show (0 : Int) * _ ≤ _; rw [Int.zero_mul]; exact Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)

theorem rv_a_le_d {a d : Nat} (ha : 1 ≤ a) (had : 2 * a ≤ d + 1) : a ≤ d := by omega

/-- **Domination of the `S₁` terms**, uniformly for `|t| ≤ M`. -/
theorem rvS1t_db {a d : Nat} (ha : 1 ≤ a) (had : a ≤ d) (M : Nat) (t : R) :
    DBound (fun j => rvS1t a d j (clM M t)) (rvKf d M + rvKf d M) 0 := fun j => by
  have ht : InM M (clM M t) := clM_abs M t
  have f1 := rvf_dec ht (R.ofQ_le (rv_zero_le_xL a d j)) (rv_jx_R (rv_j1_le_xL ha j))
  have f2 := rvf_dec ht (R.ofQ_le (rv_zero_le_xR a d j)) (rv_jx_R (rv_j1_le_xR had j))
  refine R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (R.le_of_eqv (norm_ofR _))
    (R.le_of_eqv (R.eqv_trans (norm_neg _) (norm_ofR _)))) (R.le_trans (R.add_le_add f1 f2) (R.le_of_eqv ?_)))
  exact RE.eqv [rvrp j] (e1 := .add (.mul (.const (mq (rvKf d M))) (.var 0)) (.mul (.const (mq (rvKf d M))) (.var 0)))
    (e2 := .mul (.const (mq (rvKf d M + rvKf d M))) (.var 0)) fun v => by qrv

/-- **`S₁(t, b) = Σ_{j≥0} (f(t, j + b) − f(t, j + 1 − b))`**, with `t` clamped to `[−M, M]` (so that one domination
serves every `t`; on `[−M, M]` the clamp is the identity, `rvS1_eq`). -/
def rvS1 {a d : Nat} (ha : 1 ≤ a) (had : a ≤ d) (M : Nat) (t : R) : Cx :=
  dLim (fun j => rvS1t a d j (clM M t)) (rvS1t_db ha had M t)

theorem rvS1t_resp (a d j : Nat) {t t' : R} (h : R.Eqv t t') : Eqv (rvS1t a d j t) (rvS1t a d j t') :=
  add_respects (ofR_respects (rvf_resp h (R.eqv_refl _))) (neg_respects (ofR_respects (rvf_resp h (R.eqv_refl _))))

/-- On `[−M, M]`, `rvS1` is the series `Σ_j (f(t, j+b) − f(t, j+1−b))` (any domination). -/
theorem rvS1_eq {a d : Nat} (ha : 1 ≤ a) (had : a ≤ d) {M : Nat} {t : R} (ht : InM M t) {K j : Nat}
    (hD : DBound (fun i => rvS1t a d i t) K j) : Eqv (rvS1 ha had M t) (dLim _ hD) :=
  dLim_congr _ _ fun i => rvS1t_resp a d i (clM_fix ht)

/-- Uniform continuity is invariant under pointwise equality. -/
theorem uci_congr {g g' : R → Cx} {M : Nat} {ω : Nat → Nat} (h : UCI g M ω) (e : ∀ t, Eqv (g t) (g' t)) : UCI g' M ω :=
  fun k x y hx hy hxy => R.le_of_eqv_of_le (norm_respects (add_respects (eqv_symm (e x)) (neg_respects (eqv_symm (e y)))))
    (h k x y hx hy hxy)

/-- ... and under clamping to the box. -/
theorem uci_clM {g : R → Cx} {M : Nat} {ω : Nat → Nat} (h : UCI g M ω) : UCI (fun t => g (clM M t)) M ω :=
  fun k x y _ _ hxy => h k _ _ (clM_abs M x) (clM_abs M y) (R.le_trans (R.abs_clampQ_sub _ _ x y) hxy)

theorem rv_three_alg (Lx Ly Sx Sy : Cx) : Eqv (Lx + -Ly) (-(Sx + -Lx) + ((Sx + -Sy) + (Sy + -Ly))) :=
  CE.eqv [Lx, Ly, Sx, Sy] (e1 := .add (.var 0) (.neg (.var 1)))
    (e2 := .add (.neg (.add (.var 2) (.neg (.var 0)))) (.add (.add (.var 2) (.neg (.var 3))) (.add (.var 3) (.neg (.var 1)))))
    (fun v => by cering) (fun v => by cering)

/-- **A uniform limit of uniformly continuous partial sums is uniformly continuous.** -/
theorem uci_dLim {F : Nat → R → Cx} {K M : Nat} (hD : ∀ t, DBound (fun j => F j t) K 0) {Ω : Nat → Nat → Nat}
    (hS : ∀ n, UCI (fun t => dsum (fun j => F j t) n) M (Ω n)) :
    UCI (fun t => dLim (fun j => F j t) (hD t)) M (fun k => Ω (dμ K 0 (6 * k + 5)) (3 * k + 2)) := by
  intro k x y hx hy hxy
  show R.Le (norm (dLim (fun j => F j x) (hD x) + -dLim (fun j => F j y) (hD y))) (R.ofQ (invSucc k))
  have s1 := dLim_spec (hD x) (6 * k + 5) (dμ K 0 (6 * k + 5)) (Nat.le_refl _)
  have s2 := dLim_spec (hD y) (6 * k + 5) (dμ K 0 (6 * k + 5)) (Nat.le_refl _)
  have s3 : R.Le (norm (dsum (fun j => F j x) (dμ K 0 (6 * k + 5)) + -dsum (fun j => F j y) (dμ K 0 (6 * k + 5))))
      (R.ofQ (invSucc (3 * k + 2))) := hS (dμ K 0 (6 * k + 5)) (3 * k + 2) x y hx hy hxy
  generalize dLim (fun j => F j x) (hD x) = Lx at s1 ⊢
  generalize dLim (fun j => F j y) (hD y) = Ly at s2 ⊢
  generalize dsum (fun j => F j x) (dμ K 0 (6 * k + 5)) = Sx at s1 s3
  generalize dsum (fun j => F j y) (dμ K 0 (6 * k + 5)) = Sy at s2 s3
  refine R.le_trans (R.le_of_eqv (norm_respects (rv_three_alg Lx Ly Sx Sy))) (R.le_trans (norm_add_le _ _)
    (R.le_trans (R.add_le_add (R.le_of_eqv (norm_neg _)) (norm_add_le _ _)) (R.le_trans (R.add_le_add s1 (R.add_le_add s3
      s2)) (R.le_of_eqv ?_))))
  exact RE.eqv [] (e1 := .add (.const (invSucc (6 * k + 5) + invSucc (6 * k + 5)))
      (.add (.const (invSucc (3 * k + 2))) (.const (invSucc (6 * k + 5) + invSucc (6 * k + 5)))))
    (e2 := .const (invSucc k)) fun v => by qrv

/-- The modulus of the partial sums `Σ_{j ≤ n}` on `[−M, M]`. -/
abbrev rvΩ (a M : Nat) (n : Nat) : Nat → Nat := esω (rvωf (M + (n + 1) + a + 1)) (n + 1)

theorem rvS1_dsum_uci (a d M n : Nat) : UCI (fun t => dsum (fun j => rvS1t a d j (clM M t)) n) M (rvΩ a M n) :=
  uci_clM (g := fun s => dsum (fun j => rvS1t a d j s) n) (uci_congr (uci_mono (rvS1J_uci a d M (n + 1)) (by omega))
    (fun s => eqv_symm (dsum_esum (fun j => rvS1t a d j s) n)))

/-- **`S₁` is uniformly continuous on `[−M, M]`.** -/
theorem rvS1_uci {a d : Nat} (ha : 1 ≤ a) (had : a ≤ d) (M : Nat) :
    UCI (rvS1 ha had M) M (fun k => rvΩ a M (dμ (rvKf d M + rvKf d M) 0 (6 * k + 5)) (3 * k + 2)) :=
  uci_dLim (F := fun j t => rvS1t a d j (clM M t)) (rvS1t_db ha had M) (rvS1_dsum_uci a d M)

/-! ## 3. `∫_{−N}^{N} S₁(t, b) dt → 1 − 2b` -/

theorem rv_len (N : Nat) : Q.Eqv (Q.abs (mq N - -(mq N))) (mq (N + N)) := by
  have e : (mq N - -(mq N)).num = ((N + N : Nat) : Int) := by
    show (N : Int) * ((1 : Nat) : Int) + -(-(N : Int)) * ((1 : Nat) : Int) = _
    simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_one, Int.cast_ofNat_Int]; iring
  unfold Q.Eqv
  rw [Q.abs_num, e, Q.abs_den]
  show ((N + N : Nat) : Int) * ((1 : Nat) : Int) = ((N + N : Nat) : Int) * ((1 * 1 : Nat) : Int)
  rfl

/-- `8N/(8N(2k+2) + 1) ≤ 1/(2k+2)`, the integration error over `[−N, N]`. -/
theorem rv_len_err (N k : Nat) :
    R.Le (R.ofQ ((invSucc (8 * N * (2 * k + 2)) + invSucc (8 * N * (2 * k + 2))) * Q.abs (mq N - -(mq N)) +
      (invSucc (8 * N * (2 * k + 2)) + invSucc (8 * N * (2 * k + 2))) * Q.abs (mq N - -(mq N)))) (R.ofQ (invSucc (2 * k + 1))) := by
  have hA := rv_len N
  refine R.le_trans (R.le_of_eqv (R.ofQ_eqv (Q.add_respects (Q.mul_respects (Q.eqv_refl _) hA) (Q.mul_respects (Q.eqv_refl _) hA))))
    (R.le_trans (R.le_of_eqv ?_) (R.ofQ_le (ofInt_mul_invSucc_le (S := 8 * N) (p := 8 * N * (2 * k + 2)) (m := 2 * k + 1)
      (Nat.le_succ_of_le (Nat.le_refl _)))))
  exact RE.eqv [] (e1 := .const ((invSucc (8 * N * (2 * k + 2)) + invSucc (8 * N * (2 * k + 2))) * mq (N + N) +
      (invSucc (8 * N * (2 * k + 2)) + invSucc (8 * N * (2 * k + 2))) * mq (N + N)))
    (e2 := .const (ofInt ((8 * N : Nat) : Int) * invSucc (8 * N * (2 * k + 2)))) fun v => by qrv

theorem rv_q_in {N : Nat} {q : Q} (h1 : Q.Le (-(mq N)) q) (h2 : Q.Le q (mq N)) : InM N (R.ofQ q) :=
  rv_inM_q (rv_between (rv_absmN (Nat.le_refl N)) (rv_absN (Nat.le_refl N)) h1 h2)

/-- **`∫_ℝ S₁(t, b) dt = 1 − 2b`**: for `b = a/(d+1) ∈ (0, ½]` and every `k` there is `N₀` with
`‖∫_{−N}^{N} S₁(t, b) dt − (1 − 2b)‖ ≤ 1/(k+1)` for all `N ≥ N₀`, where `S₁(t, b) = Σ_{j≥0} (f(t, j+b) − f(t, j+1−b))`
(`rvS1`, `rvS1_eq`). -/
theorem rv_S1_lim {a d : Nat} (ha : 1 ≤ a) (had : 2 * a ≤ d + 1) (k : Nat) :
    ∃ N0, ∀ N, N0 ≤ N →
      R.Le (norm (intI (rvS1 ha (rv_a_le_d ha had) N) (rvS1_uci ha (rv_a_le_d ha had) N) (rv_absmN (Nat.le_refl N)) (rv_absN (Nat.le_refl N)) +
        -ofR (R.ofQ (rvw a d)))) (R.ofQ (invSucc k)) := by
  obtain ⟨N0, hN0⟩ := rv_S1_int ha had (2 * k + 1)
  refine ⟨N0, fun N hN => ?_⟩
  obtain ⟨J0, hJ0⟩ := hN0 N hN
  have hT1 : Q.Le (Q.abs (-(mq N))) (mq N) := rv_absmN (Nat.le_refl N)
  have hT2 : Q.Le (Q.abs (mq N)) (mq N) := rv_absN (Nat.le_refl N)
  let k' : Nat := 8 * N * (2 * k + 2)
  let n : Nat := J0 + dμ (rvKf d N + rvKf d N) 0 k'
  have hS := rvS1_dsum_uci a d N n
  -- (i) the series against its partial sum, uniformly on `[−N, N]`
  have c1 := intI_close (rvS1_uci ha (rv_a_le_d ha had) N) hS hT1 hT2 (c := invSucc k' + invSucc k')
    (Q.add_nonneg (invSucc_nonneg _) (invSucc_nonneg _)) (fun y _ => by
      have s := dLim_spec (rvS1t_db ha (rv_a_le_d ha had) N y) k' n (by omega)
      exact R.le_of_eqv_of_le (norm_sub_comm _ _) s)
  -- (ii) the clamped partial sum is `S₁^{(n+1)}` on `[−N, N]`
  have c2 := intI_congr_on hS (rvS1J_uci a d N (n + 1)) hT1 hT2 (rv_absmN (N := N) (M := N + (n + 1) + a + 1) (by omega))
    (rv_absN (N := N) (M := N + (n + 1) + a + 1) (by omega)) (rv_mN_le_N N) (fun q h1 h2 =>
      eqv_trans (dsum_respects (fun j => rvS1t_resp a d j (clM_fix (rv_q_in h1 h2))) n) (dsum_esum _ n))
  -- (iii) the finite-`J` estimate
  have c3 := hJ0 (n + 1) (by omega)
  refine R.le_trans (R.le_of_eqv (norm_respects (CE.eqv [intI (rvS1 ha (rv_a_le_d ha had) N) (rvS1_uci ha (rv_a_le_d ha had) N) hT1 hT2,
      intI _ hS hT1 hT2, ofR (R.ofQ (rvw a d))] (e1 := .add (.var 0) (.neg (.var 2)))
      (e2 := .add (.add (.var 0) (.neg (.var 1))) (.add (.var 1) (.neg (.var 2)))) (fun v => by cering) (fun v => by cering))))
    (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (R.le_trans c1 (rv_len_err N k))
      (R.le_of_eqv_of_le (norm_respects (add_respects c2 (eqv_refl _))) c3)) (R.le_of_eqv ?_)))
  exact R.eqv_trans (RE.eqv [] (e1 := .add (.const (invSucc (2 * k + 1))) (.const (invSucc (2 * k + 1))))
    (e2 := .const (invSucc (2 * k + 1) + invSucc (2 * k + 1))) fun v => by qrv) (R.ofQ_eqv (Q.invSucc_double k))

/-! ## 4. Oddness: all `b ∈ (0, 1)` -/

/-- The signed width `1 − 2b = (d + 1 − 2a)/(d + 1)`. -/
def rvwZ (a d : Nat) : Q := ⟨((d + 1 : Nat) : Int) - 2 * (a : Int), d + 1, Nat.succ_pos d⟩

theorem rvwZ_eqv {a d : Nat} (had : 2 * a ≤ d + 1) : Q.Eqv (rvwZ a d) (rvw a d) := by
  unfold Q.Eqv rvwZ rvw
  show (((d + 1 : Nat) : Int) - 2 * (a : Int)) * ((d + 1 : Nat) : Int) = ((d + 1 - 2 * a : Nat) : Int) * ((d + 1 : Nat) : Int)
  rw [Int.ofNat_sub had]; simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_one, Int.cast_ofNat_Int]

theorem rvwZ_odd {a d : Nat} (h : a ≤ d + 1) : Q.Eqv (rvwZ a d) (-(rvwZ (d + 1 - a) d)) := by
  unfold Q.Eqv rvwZ
  show (((d + 1 : Nat) : Int) - 2 * (a : Int)) * ((d + 1 : Nat) : Int) =
    -(((d + 1 : Nat) : Int) - 2 * ((d + 1 - a : Nat) : Int)) * ((d + 1 : Nat) : Int)
  rw [Int.ofNat_sub h]; simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_one, Int.cast_ofNat_Int]; iring

theorem rvxL_odd {a d : Nat} (h : a ≤ d + 1) (j : Nat) : Q.Eqv (rvxL a d j) (rvxR (d + 1 - a) d j) := by
  unfold Q.Eqv rvxL rvxR
  show ((j * (d + 1) + a : Nat) : Int) * ((d + 1 : Nat) : Int) = ((j * (d + 1) + (d + 1 - (d + 1 - a)) : Nat) : Int) * ((d + 1 : Nat) : Int)
  rw [show d + 1 - (d + 1 - a) = a by omega]

theorem rvxR_odd {a d : Nat} (j : Nat) : Q.Eqv (rvxR a d j) (rvxL (d + 1 - a) d j) := Q.eqv_refl _

/-- **`S₁(t, 1 − b) = −S₁(t, b)`**, termwise. -/
theorem rvS1t_odd {a d : Nat} (h : a ≤ d + 1) (j : Nat) (t : R) : Eqv (rvS1t a d j t) (-rvS1t (d + 1 - a) d j t) :=
  eqv_trans (add_respects (ofR_respects (rvf_resp (R.eqv_refl t) (R.ofQ_eqv (rvxL_odd h j))))
    (neg_respects (ofR_respects (rvf_resp (R.eqv_refl t) (R.ofQ_eqv (rvxR_odd j)))))) (rv_negsub _ _)

theorem rv_odd_ha {a d : Nat} (hd : a ≤ d) : 1 ≤ d + 1 - a := by omega
theorem rv_odd_hd {a d : Nat} (ha : 1 ≤ a) : d + 1 - a ≤ d := by omega

theorem rvS1_odd {a d : Nat} (ha : 1 ≤ a) (hd : a ≤ d) (M : Nat) (t : R) :
    Eqv (rvS1 ha hd M t) (-rvS1 (rv_odd_ha hd) (rv_odd_hd ha) M t) := by
  have hD' := rvS1t_db (rv_odd_ha hd) (rv_odd_hd ha) M t
  have hN : DBound (fun j => -rvS1t (d + 1 - a) d j (clM M t)) (rvKf d M + rvKf d M) 0 := fun j =>
    R.le_of_eqv_of_le (norm_neg _) (hD' j)
  exact eqv_trans (dLim_congr _ hN fun j => rvS1t_odd (by omega) j _) (dLim_neg hD' hN)

theorem rv_ofR_negq (q : Q) : Eqv (ofR (R.ofQ (-q))) (-ofR (R.ofQ q)) :=
  ⟨RE.eqv [] (e1 := .const (-q)) (e2 := .neg (.const q)) fun v => by qrv,
   RE.eqv [] (e1 := .const 0) (e2 := .neg (.const 0)) fun v => by qrv⟩

/-- **`∫_ℝ S₁(t, b) dt = 1 − 2b` for every `b = a/(d+1) ∈ (0, 1)`**, in limit form. -/
theorem rv_S1_lim_gen {a d : Nat} (ha : 1 ≤ a) (hd : a ≤ d) (k : Nat) :
    ∃ N0, ∀ N, N0 ≤ N →
      R.Le (norm (intI (rvS1 ha hd N) (rvS1_uci ha hd N) (rv_absmN (Nat.le_refl N)) (rv_absN (Nat.le_refl N)) +
        -ofR (R.ofQ (rvwZ a d)))) (R.ofQ (invSucc k)) := by
  cases Nat.decLe (2 * a) (d + 1) with
  | isTrue h =>
    obtain ⟨N0, hN0⟩ := rv_S1_lim ha h k
    exact ⟨N0, fun N hN => R.le_of_eqv_of_le (norm_respects (add_respects (eqv_refl _)
      (neg_respects (ofR_respects (R.ofQ_eqv (rvwZ_eqv h)))))) (hN0 N hN)⟩
  | isFalse h =>
    have ha' := rv_odd_ha hd
    have had' : 2 * (d + 1 - a) ≤ d + 1 := by omega
    obtain ⟨N0, hN0⟩ := rv_S1_lim ha' had' k
    refine ⟨N0, fun N hN => ?_⟩
    have hT1 : Q.Le (Q.abs (-(mq N))) (mq N) := rv_absmN (Nat.le_refl N)
    have hT2 : Q.Le (Q.abs (mq N)) (mq N) := rv_absN (Nat.le_refl N)
    have U' := rvS1_uci ha' (rv_odd_hd ha) N
    have e1 := intI_congr (rvS1_uci ha hd N) (uci_neg U') hT1 hT2 hT1 hT2 (fun t => rvS1_odd ha hd N t)
    have e2 := intI_neg U' (uci_neg U') hT1 hT2
    have ew : Q.Eqv (rvwZ a d) (-(rvw (d + 1 - a) d)) :=
      Q.eqv_trans (rvwZ_odd (by omega)) (Q.neg_respects (rvwZ_eqv had'))
    refine R.le_of_eqv_of_le (norm_respects (add_respects (eqv_trans e1 e2) (neg_respects (eqv_trans (ofR_respects (R.ofQ_eqv ew))
      (rv_ofR_negq _)))))
      (R.le_of_eqv_of_le (R.eqv_trans (norm_respects ?_) (norm_neg _)) (hN0 N hN))
    generalize intI _ (rvS1_uci ha' (rv_odd_hd ha) N) hT1 hT2 = X
    exact CE.eqv [X, ofR (R.ofQ (rvw (d + 1 - a) d))] (e1 := .add (.neg (.var 0)) (.neg (.neg (.var 1))))
      (e2 := .neg (.add (.var 0) (.neg (.var 1)))) (fun v => by cering) (fun v => by cering)

end TDLean.Millennium.BSD.RVZ

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rv_expneg_sq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rv_expneg_sq

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rvg_x2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rvg_x2

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rvg_x4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rvg_x4

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rv_cube_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rv_cube_le

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rvf_dec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rvf_dec

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rv_j1_le_xR' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rv_j1_le_xR

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rv_jx_R' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rv_jx_R

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rv_zero_le_xR' depends on axioms: [propext] -/
#guard_msgs in
#print axioms rv_zero_le_xR

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rv_a_le_d' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rv_a_le_d

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rvS1t_db' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rvS1t_db

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rvS1t_resp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rvS1t_resp

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rvS1_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rvS1_eq

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.uci_congr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms uci_congr

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.uci_clM' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms uci_clM

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rv_three_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rv_three_alg

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.uci_dLim' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms uci_dLim

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rvS1_dsum_uci' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rvS1_dsum_uci

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rvS1_uci' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rvS1_uci

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rv_len' depends on axioms: [propext] -/
#guard_msgs in
#print axioms rv_len

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rv_len_err' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rv_len_err

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rv_q_in' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rv_q_in

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rv_S1_lim' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rv_S1_lim

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rvwZ_eqv' depends on axioms: [propext] -/
#guard_msgs in
#print axioms rvwZ_eqv

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rvwZ_odd' depends on axioms: [propext] -/
#guard_msgs in
#print axioms rvwZ_odd

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rvxL_odd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rvxL_odd

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rvxR_odd' does not depend on any axioms -/
#guard_msgs in
#print axioms rvxR_odd

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rvS1t_odd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rvS1t_odd

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rv_odd_ha' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rv_odd_ha

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rv_odd_hd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rv_odd_hd

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rvS1_odd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rvS1_odd

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rv_ofR_negq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rv_ofR_negq

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rv_S1_lim_gen' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rv_S1_lim_gen
