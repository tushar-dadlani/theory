import TDLean.Millennium.BSDRVZ2
import TDLean.Constructive.CxTheta3
import TDLean.Constructive.CxHardyPos
import TDLean.Constructive.CxKwbd
import TDLean.Constructive.CxGaussReal
import TDLean.Constructive.CxLiEdge
import TDLean.Constructive.CxTermwise

/-!
# Route T, M1, piece (b4), part 2: `∫_ℝ S₁(t, b) dt = 1 − 2b`, choice-free

For `b = a/(d+1)` with `1 ≤ a`, `2a ≤ d + 1` (so `0 < b ≤ ½`), `f(t, x) = x e^{t/2 − πx²eᵗ}`,
`g(t, x) = e^{t/2 − πx²eᵗ}` (`BSDRVZ2`) and the partial sums

    `S₁^{(J)}(t) = Σ_{j<J} (f(t, j + b) − f(t, j + 1 − b))`        (`rvS1J`),

this file proves (`rv_S1_int`)

    **for every `k` there is `N₀` such that for `N ≥ N₀` and all `J ≥ J₀(N, k)`:
    `‖∫_{−N}^{N} S₁^{(J)}(t) dt − (1 − 2b)‖ ≤ 1/(k+1)`**,

i.e. `∫_ℝ S₁(t, b) dt = 1 − 2b` with the `j`-sum taken first, which is the `F0` constant of the class Mellin
integral (`docs/rvz_scoping.md` §4.1 row T1a; numerics `scripts/explore/rvz/rvz_class.py`, "rows").

The proof follows the plan of `BSDRVZ2`:
1. **summed rectangle identity** (`rv_sum_rect`): summing `rv_rect` over the rows `[j + b, j + 1 − b]`,
   `∫_{−N}^{N} S₁^{(J)} = 2 Σ_{j<J} G_j(−N) − 2 Σ_{j<J} G_j(N)`, `G_j(T) = ∫_{j+b}^{j+1−b} g(T, x) dx` (`rvRow`);
2. **monotonicity** (`rvg_anti`): `(1 − 2b) g(T, j + 1) ≤ G_j(T) ≤ (1 − 2b) g(T, j + b)` (`rv_row_ge`, `rv_row_le`);
3. **the lower edge `T = −N`** (`rv_lower_core`): `Σ_{j≥0} g(T, j) = e^{T/2}(1 + ψ(eᵀ))` and Jacobi's
   `e^{T/2}(1 + 2ψ(eᵀ)) = 1 + 2ψ(e^{−T})` (`Cx.theta_u`) give `|2 Σ_{j<J} G_j(−N) − (1 − 2b)| ≤ e^{−N/2} + 4e^{−N} + 8/(k+1)`
   once `J` passes the convergence modulus of the `ψ` series;
4. **the upper edge `T = N`** (`rv_upper`): `g(N, x) πx² eᴺ ≤ e^{N/2}` (from `y e^{−y} ≤ 1`) gives
   `Σ_{j<J} G_j(N) ≤ 2(d+1)² e^{−N/2}` uniformly in `J`;
5. the limit (`rv_S1_int`), with explicit `N₀ = 2((5 + 4(d+1)²)(2k+2) + 1)`.

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.BSD.RVZ

open TDLean.Constructive TDLean.Constructive.Cx Q

set_option linter.unusedSimpArgs false

/-! ## 1. The rows `[j + b, j + 1 − b]`, `b = a/(d+1)` -/

/-- `j + b` with `b = a/(d+1)`. -/
def rvxL (a d j : Nat) : Q := ⟨((j * (d + 1) + a : Nat) : Int), d + 1, Nat.succ_pos d⟩

/-- `j + 1 − b`. -/
def rvxR (a d j : Nat) : Q := ⟨((j * (d + 1) + (d + 1 - a) : Nat) : Int), d + 1, Nat.succ_pos d⟩

/-- The row width `1 − 2b`. -/
def rvw (a d : Nat) : Q := ⟨((d + 1 - 2 * a : Nat) : Int), d + 1, Nat.succ_pos d⟩

theorem rv_qle_nn {n m D : Nat} (hD : 0 < D) (h : n ≤ m) : Q.Le ⟨(n : Int), D, hD⟩ ⟨(m : Int), D, hD⟩ := by
  unfold Q.Le; exact Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.2 h) (Int.natCast_nonneg _)

theorem rv_qle_mq {n D M : Nat} (hD : 0 < D) (h : n ≤ M * D) : Q.Le ⟨(n : Int), D, hD⟩ (mq M) := by
  unfold Q.Le mq ofInt
  have e : ((n * 1 : Nat) : Int) ≤ ((M * D : Nat) : Int) := Int.ofNat_le.2 (by omega)
  push_cast at e; exact e

theorem rv_mq_qle {n D M : Nat} (hD : 0 < D) (h : M * D ≤ n) : Q.Le (mq M) ⟨(n : Int), D, hD⟩ := by
  unfold Q.Le mq ofInt
  have e : ((M * D : Nat) : Int) ≤ ((n * 1 : Nat) : Int) := Int.ofNat_le.2 (by omega)
  push_cast at e; exact e

theorem rv_xL_le_xR {a d : Nat} (had : 2 * a ≤ d + 1) (j : Nat) : Q.Le (rvxL a d j) (rvxR a d j) :=
  rv_qle_nn _ (by omega)

theorem rv_xL_abs {a d j M : Nat} (had : 2 * a ≤ d + 1) (hj : j + 1 ≤ M) : Q.Le (Q.abs (rvxL a d j)) (mq M) := by
  show Q.Le (rvxL a d j) (mq M)
  refine rv_qle_mq _ ?_
  have h1 : (j + 1) * (d + 1) ≤ M * (d + 1) := Nat.mul_le_mul_right _ hj
  rw [Nat.succ_mul] at h1
  generalize j * (d + 1) = X at *
  generalize M * (d + 1) = Y at *
  omega

theorem rv_xR_abs {a d j M : Nat} (hj : j + 1 ≤ M) : Q.Le (Q.abs (rvxR a d j)) (mq M) := by
  show Q.Le (rvxR a d j) (mq M)
  refine rv_qle_mq _ ?_
  have h1 : (j + 1) * (d + 1) ≤ M * (d + 1) := Nat.mul_le_mul_right _ hj
  rw [Nat.succ_mul] at h1
  generalize j * (d + 1) = X at *
  generalize M * (d + 1) = Y at *
  omega

theorem rv_j_le_xL (a d j : Nat) : Q.Le (mq j) (rvxL a d j) := rv_mq_qle _ (Nat.le_add_right _ _)

theorem rv_xR_le_j1 (a d j : Nat) : Q.Le (rvxR a d j) (mq (j + 1)) := by
  refine rv_qle_mq _ ?_
  rw [Nat.succ_mul]; omega

theorem rv_zero_le_xL (a d j : Nat) : Q.Le 0 (rvxL a d j) := by
  unfold Q.Le; show (0 : Int) * _ ≤ _; rw [Int.zero_mul]; exact Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)

/-- `|x_R − x_L| = 1 − 2b`. -/
theorem rv_width (a d j : Nat) (had : 2 * a ≤ d + 1) : Q.Eqv (Q.abs (rvxR a d j - rvxL a d j)) (rvw a d) := by
  have e : (rvxR a d j - rvxL a d j).num = (((d + 1 - 2 * a) * (d + 1) : Nat) : Int) := by
    show ((j * (d + 1) + (d + 1 - a) : Nat) : Int) * ((d + 1 : Nat) : Int) + -((j * (d + 1) + a : Nat) : Int) * ((d + 1 : Nat) : Int) = _
    have h1 : a ≤ d + 1 := by omega
    simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_one, Int.ofNat_sub h1, Int.ofNat_sub had]; iring
  unfold Q.Eqv
  rw [Q.abs_num, e, Q.abs_den]
  show (((d + 1 - 2 * a) * (d + 1) : Nat) : Int) * ((d + 1 : Nat) : Int) = ((d + 1 - 2 * a : Nat) : Int) * (((d + 1) * (d + 1) : Nat) : Int)
  simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_one, Int.ofNat_sub had]; iring

theorem rv_w_le_one (a d : Nat) : Q.Le (rvw a d) 1 := by
  unfold Q.Le rvw
  show ((d + 1 - 2 * a : Nat) : Int) * ((1 : Nat) : Int) ≤ (1 : Int) * ((d + 1 : Nat) : Int)
  have : (((d + 1 - 2 * a) * 1 : Nat) : Int) ≤ ((1 * (d + 1) : Nat) : Int) := Int.ofNat_le.2 (by omega)
  rw [Int.natCast_mul, Int.natCast_mul] at this; exact this

theorem rv_w_nn (a d : Nat) : Q.Le 0 (rvw a d) := by
  unfold Q.Le; show (0 : Int) * _ ≤ _; rw [Int.zero_mul]; exact Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)

/-- `j + 1 ≤ (d + 1)(j + b)` for `a ≥ 1`. -/
theorem rv_j1_le_xL {a d : Nat} (ha : 1 ≤ a) (j : Nat) : Q.Le (mq (j + 1)) (mq (d + 1) * rvxL a d j) := by
  unfold Q.Le
  show ((j + 1 : Nat) : Int) * (((1 * (d + 1)) : Nat) : Int) ≤ (((d + 1 : Nat) : Int) * ((j * (d + 1) + a : Nat) : Int)) * ((1 : Nat) : Int)
  have h1 : j + 1 ≤ j * (d + 1) + a := by rw [Nat.mul_succ]; omega
  have h2 := Nat.mul_le_mul_right (d + 1) h1
  have h3 : ((j + 1) * (1 * (d + 1)) : Nat) ≤ (d + 1) * (j * (d + 1) + a) * 1 := by
    rw [Nat.one_mul, Nat.mul_one, Nat.mul_comm (d + 1)]; exact h2
  have h4 := Int.ofNat_le.2 h3
  rw [Int.natCast_mul, Int.natCast_mul, Int.natCast_mul] at h4; exact h4

/-! ## 2. Rows of `g`: monotonicity and the integral bounds -/

/-- **`x ↦ g(t, x)` is decreasing on `x ≥ 0`.** -/
theorem rvg_anti {t x y : R} (hx : R.Le (R.ofQ 0) x) (hxy : R.Le x y) : R.Le (rvg t y) (rvg t x) := by
  have hy : R.Le (R.ofQ 0) y := R.le_trans hx hxy
  have h1 : R.Le (x * x) (y * y) := rmul_le2 hxy hxy hy hx
  have h2 : R.Le (rvq t x) (rvq t y) :=
    R.mul_le_mul_nonneg (R.mul_le_mul_left' rv_pi_nn h1) (R.exp_nonneg t)
  exact R.exp_mono (R.add_le_add (R.le_refl _) (R.neg_le_neg h2))

/-- `x ↦ g(T, x)` as a complex function. -/
abbrev rvGx (T : R) (x : R) : Cx := ofR (rvg T x)

theorem rvGx_uci {M : Nat} {T : R} (hT : InM M T) : UCI (rvGx T) M (fun k => rvLg M * (k + 1)) :=
  rv_uci_lip fun _ _ hs hs' => rvg_lip_x hT hs hs'

theorem rv_eqv0_of_abs {x : R} (h : R.Le (R.abs x) (R.ofQ 0)) : R.Eqv x (R.ofQ 0) := by
  refine R.le_antisymm (R.le_trans (R.le_abs_self' _) h) ?_
  have h1 : R.Le (-x) (R.ofQ 0) := R.le_trans (R.le_trans (R.le_abs_self' _) (R.le_of_eqv (TDLean.Constructive.R.abs_neg_eqv x))) h
  exact R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .neg (.const 0)) fun v => by qrv))
    (R.le_trans (R.neg_le_neg h1) (R.le_of_eqv (RE.eqv [x] (e1 := .neg (.neg (.var 0))) (e2 := .var 0) fun v => by qrv)))

/-- The integral of a real function is real. -/
theorem intI_ofR_im {F : R → R} {M : Nat} {ω : Nat → Nat} (h : UCI (fun x => ofR (F x)) M ω) {p q : Q}
    (hp : Q.Le (Q.abs p) (mq M)) (hq : Q.Le (Q.abs q) (mq M)) : R.Eqv (intI _ h hp hq).im (R.ofQ 0) :=
  rv_eqv0_of_abs (R.le_trans (R.integral_abs_le_q (c := 0) (Q.le_refl _) (imUCI h)
    (fun _ _ => R.le_of_eqv (R.eqv_trans (R.abs_of_nonneg (R.le_refl _)) (R.eqv_refl _))) hp hq)
    (R.le_of_eqv (RE.eqv [] (e1 := .const (0 * Q.abs (q - p))) (e2 := .const 0) fun v => by qrv)))

theorem rv_le_of_rows {a d j : Nat} {y : R} (h1 : R.Le (R.ofQ (rvxL a d j)) y) :
    R.Le (R.ofQ 0) y ∧ R.Le (R.ofQ (mq j)) y :=
  ⟨R.le_trans (R.ofQ_le (rv_zero_le_xL a d j)) h1, R.le_trans (R.ofQ_le (rv_j_le_xL a d j)) h1⟩

/-- **Row lower bound**: `(1 − 2b) g(T, j + 1) ≤ ∫_{j+b}^{j+1−b} g(T, x) dx`. -/
theorem rv_row_ge {a d j M : Nat} (had : 2 * a ≤ d + 1) (hM : 1 ≤ M) {T : R} {ω : Nat → Nat} (h : UCI (rvGx T) M ω)
    (h1 : Q.Le (Q.abs (rvxL a d j)) (mq M)) (h2 : Q.Le (Q.abs (rvxR a d j)) (mq M)) :
    R.Le (rvg T (R.ofQ (mq (j + 1))) * R.ofQ (rvw a d)) (intI _ h h1 h2).re := by
  have g := intI_re_ge h hM h1 h2 (rv_xL_le_xR had j) (c := rvg T (R.ofQ (mq (j + 1)))) (C := rvg T (R.ofQ (mq j)))
    (fun y hy1 hy2 => rvg_anti (rv_le_of_rows hy1).1 (R.le_trans hy2 (R.ofQ_le (rv_xR_le_j1 a d j))))
    (fun y hy1 _ => rvg_anti (R.ofQ_le (ofInt_nonneg _)) (rv_le_of_rows hy1).2)
  exact R.le_trans (R.mul_le_mul_left' (rvg_nn _ _) (R.le_of_eqv (R.ofQ_eqv (Q.eqv_symm (rv_width a d j had))))) g

/-- **Row upper bound**: `∫_{j+b}^{j+1−b} g(T, x) dx ≤ (1 − 2b) g(T, j + b)`. -/
theorem rv_row_le {a d j M : Nat} (had : 2 * a ≤ d + 1) (hM : 1 ≤ M) {T : R} {ω : Nat → Nat} (h : UCI (rvGx T) M ω)
    (h1 : Q.Le (Q.abs (rvxL a d j)) (mq M)) (h2 : Q.Le (Q.abs (rvxR a d j)) (mq M)) :
    R.Le (intI _ h h1 h2).re (rvg T (R.ofQ (rvxL a d j)) * R.ofQ (rvw a d)) := by
  have g := intI_re_le_c h hM h1 h2 (rv_xL_le_xR had j) (C := rvg T (R.ofQ (rvxL a d j)))
    (fun _ _ _ => rvg_nn _ _) (fun y hy1 _ => rvg_anti (R.ofQ_le (rv_zero_le_xL a d j)) hy1)
  exact R.le_trans g (R.mul_le_mul_left' (rvg_nn _ _) (R.le_of_eqv (R.ofQ_eqv (rv_width a d j had))))

/-! ## 3. Finite sums of integrals -/

/-- The modulus of a finite sum of uniformly continuous functions. -/
def esω (ω : Nat → Nat) : Nat → Nat → Nat
  | 0 => fun _ => 0
  | J + 1 => fun k => esω ω J (2 * k + 1) + ω (2 * k + 1)

theorem uci_esum {F : Nat → R → Cx} {M : Nat} {ω : Nat → Nat} {J0 : Nat}
    (hF : ∀ j, j < J0 → UCI (F j) M ω) : ∀ J, J ≤ J0 → UCI (fun t => esum (fun j => F j t) J) M (esω ω J)
  | 0, _ => uciC (ofR (R.ofQ 0)) M
  | J + 1, h => uci_add (uci_esum hF J (Nat.le_of_succ_le h)) (hF J h)

theorem rv_zero_mul (z : Cx) : Eqv (ofR (R.ofQ 0) * z) (ofR (R.ofQ 0)) :=
  ⟨RE.eqv [z.re, z.im] (e1 := .add (.mul (.const 0) (.var 0)) (.neg (.mul (.const 0) (.var 1)))) (e2 := .const 0) fun v => by qrv,
   RE.eqv [z.re, z.im] (e1 := .add (.mul (.const 0) (.var 1)) (.mul (.const 0) (.var 0))) (e2 := .const 0) fun v => by qrv⟩

/-- **The integral of a finite sum is the sum of the integrals.** -/
theorem intI_esum {F : Nat → R → Cx} {M : Nat} {ω : Nat → Nat} {J0 : Nat} (hM : 1 ≤ M)
    (hF : ∀ j, j < J0 → UCI (F j) M ω) {p q : Q} (hp : Q.Le (Q.abs p) (mq M)) (hq : Q.Le (Q.abs q) (mq M))
    {v : Nat → Cx} (hv : ∀ j (h : j < J0), Eqv (intI (F j) (hF j h) hp hq) (v j)) :
    ∀ J (hJ : J ≤ J0), Eqv (intI (fun t => esum (fun j => F j t) J) (uci_esum hF J hJ) hp hq) (esum v J)
  | 0, _ => eqv_trans (intI_const (ofR (R.ofQ 0)) hM hp hq) (rv_zero_mul _)
  | J + 1, h => by
    have ih := intI_esum hM hF hp hq hv J (Nat.le_of_succ_le h)
    have e := intI_add (uci_esum hF J (Nat.le_of_succ_le h)) (hF J h) (uci_esum hF (J + 1) h) hp hq
    exact eqv_trans e (add_respects ih (hv J h))

/-- Real finite sums `Σ_{j < J} u_j`. -/
def rvsum (u : Nat → R) : Nat → R
  | 0 => R.ofQ 0
  | J + 1 => rvsum u J + u J

theorem rvsum_congr {u v : Nat → R} {J0 : Nat} (h : ∀ j, j < J0 → R.Eqv (u j) (v j)) : ∀ J, J ≤ J0 → R.Eqv (rvsum u J) (rvsum v J)
  | 0, _ => R.eqv_refl _
  | J + 1, hJ => R.add_respects (rvsum_congr h J (Nat.le_of_succ_le hJ)) (h J hJ)

theorem rvsum_le {u v : Nat → R} {J0 : Nat} (h : ∀ j, j < J0 → R.Le (u j) (v j)) : ∀ J, J ≤ J0 → R.Le (rvsum u J) (rvsum v J)
  | 0, _ => R.le_refl _
  | J + 1, hJ => R.add_le_add (rvsum_le h J (Nat.le_of_succ_le hJ)) (h J hJ)

theorem rvsum_nn {u : Nat → R} (h : ∀ j, R.Le (R.ofQ 0) (u j)) : ∀ J, R.Le (R.ofQ 0) (rvsum u J)
  | 0 => R.le_refl _
  | J + 1 => R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .add (.const 0) (.const 0)) fun v => by qrv))
      (R.add_le_add (rvsum_nn h J) (h J))

theorem rvsum_mono {u : Nat → R} (h : ∀ j, R.Le (R.ofQ 0) (u j)) {J J' : Nat} (hJ : J ≤ J') : R.Le (rvsum u J) (rvsum u J') := by
  obtain ⟨e, rfl⟩ : ∃ e, J' = J + e := ⟨J' - J, by omega⟩
  clear hJ
  induction e with
  | zero => exact R.le_refl _
  | succ e ih =>
    exact R.le_trans ih (R.le_trans (R.le_of_eqv (RE.eqv [rvsum u (J + e)] (e1 := .var 0)
      (e2 := .add (.var 0) (.const 0)) fun v => by qrv)) (R.add_le_add (R.le_refl _) (h _)))

/-- `c Σ u = Σ c u`. -/
theorem rvsum_cmul (c : R) (u : Nat → R) : ∀ J, R.Eqv (c * rvsum u J) (rvsum (fun j => c * u j) J)
  | 0 => RE.eqv [c] (e1 := .mul (.var 0) (.const 0)) (e2 := .const 0) fun v => by qrv
  | J + 1 => R.eqv_trans (RE.eqv [c, rvsum u J, u J] (e1 := .mul (.var 0) (.add (.var 1) (.var 2)))
      (e2 := .add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 2))) fun v => by qrv)
      (R.add_respects (rvsum_cmul c u J) (R.eqv_refl _))

/-- `Σ_{j<J+1} u_j = u_0 + Σ_{j<J} u_{j+1}`. -/
theorem rvsum_shift (u : Nat → R) : ∀ J, R.Eqv (rvsum u (J + 1)) (u 0 + rvsum (fun j => u (j + 1)) J)
  | 0 => RE.eqv [u 0] (e1 := .add (.const 0) (.var 0)) (e2 := .add (.var 0) (.const 0)) fun v => by qrv
  | J + 1 => R.eqv_trans (R.add_respects (rvsum_shift u J) (R.eqv_refl _))
      (RE.eqv [u 0, rvsum (fun j => u (j + 1)) J, u (J + 1)] (e1 := .add (.add (.var 0) (.var 1)) (.var 2))
        (e2 := .add (.var 0) (.add (.var 1) (.var 2))) fun v => by qrv)

/-- `Σ ofR (2 (x_j − y_j)) = ofR (2 (Σ x − Σ y))`. -/
theorem esum_two_sub (x y : Nat → R) : ∀ J,
    Eqv (esum (fun j => ofR (R.ofQ (mq 2) * (x j + -y j))) J) (ofR (R.ofQ (mq 2) * (rvsum x J + -rvsum y J)))
  | 0 => ⟨RE.eqv [] (e1 := .const 0) (e2 := .mul (.const (mq 2)) (.add (.const 0) (.neg (.const 0)))) fun v => by qrv,
      R.eqv_refl _⟩
  | J + 1 => by
    refine eqv_trans (add_respects (esum_two_sub x y J) (eqv_refl _)) ⟨?_, ?_⟩
    · exact RE.eqv [rvsum x J, rvsum y J, x J, y J]
        (e1 := .add (.mul (.const (mq 2)) (.add (.var 0) (.neg (.var 1)))) (.mul (.const (mq 2)) (.add (.var 2) (.neg (.var 3)))))
        (e2 := .mul (.const (mq 2)) (.add (.add (.var 0) (.var 2)) (.neg (.add (.var 1) (.var 3))))) fun v => by qrv
    · exact RE.eqv [] (e1 := .add (.const 0) (.const 0)) (e2 := .const 0) fun v => by qrv

/-! ## 4. The summed rectangle identity -/

theorem rv_mq_le {m n : Nat} (h : m ≤ n) : Q.Le (mq m) (mq n) := ofInt_le (Int.ofNat_le.2 h)

theorem rv_absN {N M : Nat} (h : N ≤ M) : Q.Le (Q.abs (mq N)) (mq M) := rv_mq_le h

theorem rv_absmN {N M : Nat} (h : N ≤ M) : Q.Le (Q.abs (-(mq N))) (mq M) :=
  Q.le_of_eqv_of_le (Q.eqv_symm (Q.abs_neg (mq N))) (rv_absN h)

theorem rv_mN_le_N (N : Nat) : Q.Le (-(mq N)) (mq N) := by
  unfold Q.Le; show -(N : Int) * ((1 : Nat) : Int) ≤ (N : Int) * ((1 : Nat) : Int); omega

theorem rv_xL_absB {a d j M : Nat} (hj : j + a ≤ M) : Q.Le (Q.abs (rvxL a d j)) (mq M) := by
  show Q.Le (rvxL a d j) (mq M)
  refine rv_qle_mq _ ?_
  have h1 : (j + a) * (d + 1) ≤ M * (d + 1) := Nat.mul_le_mul_right _ hj
  have h2 : a ≤ a * (d + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos d)
  rw [Nat.add_mul] at h1
  generalize j * (d + 1) = X at *
  generalize M * (d + 1) = Y at *
  generalize a * (d + 1) = Z at *
  omega

theorem rv_T_mr {T : Q} {B : Nat} (hT : Q.Le (Q.abs T) (mq B)) (a j : Nat) : Q.Le (Q.abs T) (mq ((B + j + a + 1))) :=
  Q.le_trans hT (rv_mq_le (by omega))

/-- **The row integral** `∫_{j+b}^{j+1−b} g(T, x) dx` (on the canonical box `[−(B + j + a + 1), B + j + a + 1]`). -/
def rvRow (T : Q) (B : Nat) (hT : Q.Le (Q.abs T) (mq B)) (a d j : Nat) : R :=
  (intI (rvGx (R.ofQ T)) (rvGx_uci (rv_inM_q (rv_T_mr hT a j))) (rv_xL_absB (a := a) (d := d) (j := j) (M := (B + j + a + 1)) (by omega))
    (rv_xR_abs (a := a) (d := d) (j := j) (M := (B + j + a + 1)) (by omega))).re

theorem rvRow_eq (T : Q) (B : Nat) (hT : Q.Le (Q.abs T) (mq B)) (a d j : Nat) :
    rvRow T B hT a d j = (intI (rvGx (R.ofQ T)) (rvGx_uci (rv_inM_q (rv_T_mr hT a j))) (rv_xL_absB (a := a) (d := d) (j := j) (M := (B + j + a + 1)) (by omega))
    (rv_xR_abs (a := a) (d := d) (j := j) (M := (B + j + a + 1)) (by omega))).re := rfl

/-- Any row integral of `g(T, ·)` equals `ofR` of the canonical one. -/
theorem rv_row_canon {T : Q} {B : Nat} (hT : Q.Le (Q.abs T) (mq B)) (a d j : Nat) {M : Nat} {ω : Nat → Nat}
    (h : UCI (rvGx (R.ofQ T)) M ω) (h1 : Q.Le (Q.abs (rvxL a d j)) (mq M)) (h2 : Q.Le (Q.abs (rvxR a d j)) (mq M)) :
    Eqv (intI _ h h1 h2) (ofR (rvRow T B hT a d j)) := by
  have hc : UCI (rvGx (R.ofQ T)) ((B + j + a + 1)) _ := rvGx_uci (rv_inM_q (rv_T_mr hT a j))
  have h1' : Q.Le (Q.abs (rvxL a d j)) (mq ((B + j + a + 1))) := rv_xL_absB (by omega)
  have h2' : Q.Le (Q.abs (rvxR a d j)) (mq ((B + j + a + 1))) := rv_xR_abs (by omega)
  have e := intI_congr h hc h1 h2 h1' h2' (fun _ => eqv_refl _)
  have e2 : Eqv (intI (rvGx (R.ofQ T)) hc h1' h2') (ofR (intI (rvGx (R.ofQ T)) hc h1' h2').re) :=
    ⟨R.eqv_refl _, intI_ofR_im (F := fun x => rvg (R.ofQ T) x) hc h1' h2'⟩
  rw [rvRow_eq]
  exact eqv_trans e e2

theorem rv_row_nn {T : Q} {B : Nat} (hT : Q.Le (Q.abs T) (mq B)) {a d : Nat} (had : 2 * a ≤ d + 1) (j : Nat) :
    R.Le (R.ofQ 0) (rvRow T B hT a d j) :=
  R.le_trans (R.mul_nonneg (rvg_nn _ _) (R.ofQ_le (rv_w_nn a d))) (rv_row_ge had (by omega) _ _ _)

/-- The `S₁` term `f(t, j + b) − f(t, j + 1 − b)`. -/
abbrev rvS1t (a d j : Nat) (t : R) : Cx := ofR (rvf t (R.ofQ (rvxL a d j))) + -ofR (rvf t (R.ofQ (rvxR a d j)))

/-- **The partial sums** `S₁^{(J)}(t) = Σ_{j<J} (f(t, j + b) − f(t, j + 1 − b))`. -/
def rvS1J (a d J : Nat) (t : R) : Cx := esum (fun j => rvS1t a d j t) J

abbrev rvωf (M : Nat) : Nat → Nat := fun k => (rvLf M + rvLf M) * (k + 1)

theorem rvS1t_uci (a d N J : Nat) : ∀ j, j < J → UCI (rvS1t a d j) ((N + J + a + 1)) (rvωf ((N + J + a + 1))) := fun j hj =>
  rvf_dif_uci (rv_inM_q (rv_xR_abs (a := a) (d := d) (j := j) (M := N + J + a + 1) (by omega))) (rv_inM_q (rv_xL_absB (a := a) (d := d) (j := j) (M := N + J + a + 1) (by omega)))

theorem rvS1J_uci (a d N J : Nat) : UCI (rvS1J a d J) ((N + J + a + 1)) (esω (rvωf ((N + J + a + 1))) J) :=
  uci_esum (rvS1t_uci a d N J) J (Nat.le_refl _)

theorem rv_negsub (u v : Cx) : Eqv (u + -v) (-(v + -u)) :=
  CE.eqv [u, v] (e1 := .add (.var 0) (.neg (.var 1))) (e2 := .neg (.add (.var 1) (.neg (.var 0))))
    (fun v => by cering) (fun v => by cering)

theorem rv_two_alg (X Y : R) : Eqv (-(ofR (R.ofQ (mq 2)) * (ofR X + -ofR Y))) (ofR (R.ofQ (mq 2) * (Y + -X))) :=
  ⟨RE.eqv [X, Y] (e1 := .neg (.add (.mul (.const (mq 2)) (.add (.var 0) (.neg (.var 1)))) (.neg (.mul (.const 0) (.add (.const 0) (.neg (.const 0)))))))
      (e2 := .mul (.const (mq 2)) (.add (.var 1) (.neg (.var 0)))) fun v => by qrv,
   RE.eqv [X, Y] (e1 := .neg (.add (.mul (.const (mq 2)) (.add (.const 0) (.neg (.const 0)))) (.mul (.const 0) (.add (.var 0) (.neg (.var 1))))))
      (e2 := .const 0) fun v => by qrv⟩

/-- **One row of the rectangle identity**: `∫_{−N}^{N} (f(t, j+b) − f(t, j+1−b)) dt = 2 (G_j(−N) − G_j(N))`. -/
theorem rv_row_rect {a d N J j : Nat} (had : 2 * a ≤ d + 1) (hj : j < J) :
    Eqv (intI (rvS1t a d j) (rvS1t_uci a d N J j hj) (rv_absmN (N := N) (M := (N + J + a + 1)) (by omega)) (rv_absN (N := N) (M := (N + J + a + 1)) (by omega)))
      (ofR (R.ofQ (mq 2) * (rvRow (-(mq N)) N (rv_absmN (Nat.le_refl _)) a d j + -rvRow (mq N) N (rv_absN (Nat.le_refl _)) a d j))) := by
  have hM : 1 ≤ (N + J + a + 1) := by omega
  have hT1 : Q.Le (Q.abs (-(mq N))) (mq ((N + J + a + 1))) := rv_absmN (by omega)
  have hT2 : Q.Le (Q.abs (mq N)) (mq ((N + J + a + 1))) := rv_absN (by omega)
  have hx1 : Q.Le (Q.abs (rvxL a d j)) (mq ((N + J + a + 1))) := rv_xL_absB (by omega)
  have hx2 : Q.Le (Q.abs (rvxR a d j)) (mq ((N + J + a + 1))) := rv_xR_abs (by omega)
  have R0 := rv_rect hM hT1 hT2 hx1 hx2 (rv_mN_le_N N) (rv_xL_le_xR had j)
  have U1 := rvf_dif_uci (M := (N + J + a + 1)) (rv_inM_q hx1) (rv_inM_q hx2)
  have en := intI_neg U1 (uci_neg U1) hT1 hT2
  have ec := intI_congr (rvS1t_uci a d N J j hj) (uci_neg U1) hT1 hT2 hT1 hT2 (fun t => rv_negsub _ _)
  have UN := rvGx_uci (M := (N + J + a + 1)) (rv_inM_q hT2)
  have UmN := rvGx_uci (M := (N + J + a + 1)) (rv_inM_q hT1)
  have ea := intI_add (g1 := rvGx (R.ofQ (mq N))) (g2 := fun x => -rvGx (R.ofQ (-(mq N))) x) UN (uci_neg UmN)
    (rvg_dif_uci (rv_inM_q hT1) (rv_inM_q hT2)) hx1 hx2
  have eb := intI_neg UmN (uci_neg UmN) hx1 hx2
  have cN := rv_row_canon (rv_absN (Nat.le_refl N)) a d j UN hx1 hx2
  have cmN := rv_row_canon (rv_absmN (Nat.le_refl N)) a d j UmN hx1 hx2
  refine eqv_trans ec (eqv_trans en (eqv_trans (neg_respects R0) (eqv_trans (neg_respects (mul_respects (eqv_refl _)
    (eqv_trans ea (add_respects cN (eqv_trans eb (neg_respects cmN)))))) (rv_two_alg _ _))))

/-- **The summed rectangle identity**: `∫_{−N}^{N} S₁^{(J)}(t) dt = 2 Σ_{j<J} G_j(−N) − 2 Σ_{j<J} G_j(N)`, with
`G_j(T) = ∫_{j+b}^{j+1−b} g(T, x) dx`. -/
theorem rv_sum_rect {a d : Nat} (had : 2 * a ≤ d + 1) (N J : Nat) :
    Eqv (intI (rvS1J a d J) (rvS1J_uci a d N J) (rv_absmN (N := N) (M := (N + J + a + 1)) (by omega)) (rv_absN (N := N) (M := (N + J + a + 1)) (by omega)))
      (ofR (R.ofQ (mq 2) * (rvsum (rvRow (-(mq N)) N (rv_absmN (Nat.le_refl _)) a d) J +
        -rvsum (rvRow (mq N) N (rv_absN (Nat.le_refl _)) a d) J))) :=
  eqv_trans (intI_esum (by omega) (rvS1t_uci a d N J) _ _ (fun j hj => rv_row_rect had hj) J (Nat.le_refl _))
    (esum_two_sub _ _ J)

/-! ## 5. Pointwise decay: `e^{−y} y ≤ 1` -/

/-- `e^{−y} y ≤ 1` for `y ≥ 0`. -/
theorem rv_expneg_mul {y : R} (hy : R.Le (R.ofQ 0) y) : R.Le (R.exp (-y) * y) (R.ofQ 1) := by
  have h1 : R.Le y (R.exp y) := R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv [y] (e1 := .var 0) (e2 := .add (.const 0) (.var 0))
    fun v => by qrv)) (R.add_le_add (R.ofQ_le (by unfold Q.Le; decide)) (R.le_refl _))) (R.one_add_le_exp hy)
  exact R.le_trans (R.mul_le_mul_left' (R.exp_nonneg _) h1) (R.le_of_eqv (R.eqv_trans (R.mul_comm _ _) (R.exp_mul_exp_neg y)))

/-- `(m + 1)^{−2}` as `rpowNeg 2 m` (the `DBound` weight with `j = 0`). -/
abbrev rvrp (m : Nat) : R := R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) m

theorem rv_rp2 (m : Nat) : R.Eqv (R.ofQ (mq (m + 1)) * R.ofQ (mq (m + 1)) * rvrp m) (R.ofQ 1) := by
  have e1 := R.exp_lnat m
  have e2 : R.Eqv (-((R.ofQ 1 + R.ofQ (invSucc 0)) * R.lnat m)) (-(R.lnat m + R.lnat m)) :=
    RE.eqv [R.lnat m] (e1 := .neg (.mul (.add (.const 1) (.const (invSucc 0))) (.var 0))) (e2 := .neg (.add (.var 0) (.var 0))) fun v => by qrv
  have e3 : R.Eqv (R.exp (R.lnat m + R.lnat m)) (R.ofQ (mq (m + 1)) * R.ofQ (mq (m + 1))) :=
    R.eqv_trans (R.exp_add _ _) (R.mul_respects e1 e1)
  show R.Eqv (_ * R.exp (-((R.ofQ 1 + R.ofQ (invSucc 0)) * R.lnat m))) _
  exact R.eqv_trans (R.mul_respects (R.eqv_symm e3) (R.exp_respects e2)) (R.exp_mul_exp_neg _)

/-- From `X (m+1)² ≤ c` to `X ≤ c (m+1)^{−2}`. -/
theorem rv_div_rp {X c : R} {m : Nat} (h : R.Le (X * (R.ofQ (mq (m + 1)) * R.ofQ (mq (m + 1)))) c) : R.Le X (c * rvrp m) := by
  refine R.le_trans (R.le_of_eqv ?_) (R.mul_le_mul_nonneg h (R.rpow_nonneg _ _))
  refine R.eqv_trans (RE.eqv [X] (e1 := .var 0) (e2 := .mul (.var 0) (.const 1)) fun v => by qrv)
    (R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.eqv_symm (rv_rp2 m))) ?_)
  exact RE.eqv [X, R.ofQ (mq (m + 1)), rvrp m] (e1 := .mul (.var 0) (.mul (.mul (.var 1) (.var 1)) (.var 2)))
    (e2 := .mul (.mul (.var 0) (.mul (.var 1) (.var 1))) (.var 2)) fun v => by qrv

theorem rv_one_le_pi : R.Le (R.ofQ 1) R.pi := R.le_trans (R.ofQ_le (by unfold Q.Le invSucc; decide)) R.one_le_pi

/-- `u ≤ π u` for `u ≥ 0`. -/
theorem rv_le_pi_mul {u : R} (hu : R.Le (R.ofQ 0) u) : R.Le u (R.pi * u) :=
  R.le_trans (R.le_of_eqv (RE.eqv [u] (e1 := .var 0) (e2 := .mul (.const 1) (.var 0)) fun v => by qrv))
    (R.mul_le_mul_nonneg rv_one_le_pi hu)

/-- The key step: `X (u e^s) ≤ 1` and `X ≥ 0` give `X u ≤ e^{−s}`. -/
theorem rv_strip_exp {X u s : R} (h : R.Le (X * (u * R.exp s)) (R.ofQ 1)) : R.Le (X * u) (R.exp (-s)) := by
  refine R.le_trans (R.le_of_eqv ?_) (R.le_trans (R.mul_le_mul_nonneg h (R.exp_nonneg (-s)))
    (R.le_of_eqv (RE.eqv [R.exp (-s)] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by qrv)))
  refine R.eqv_trans (RE.eqv [X, u] (e1 := .mul (.var 0) (.var 1)) (e2 := .mul (.mul (.var 0) (.var 1)) (.const 1)) fun v => by qrv)
    (R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.eqv_symm (R.exp_mul_exp_neg s))) ?_)
  exact RE.eqv [X, u, R.exp s, R.exp (-s)] (e1 := .mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 3)))
    (e2 := .mul (.mul (.var 0) (.mul (.var 1) (.var 2))) (.var 3)) fun v => by qrv

theorem rv_mm_nn (m : Nat) : R.Le (R.ofQ 0) (R.ofQ (mq (m + 1)) * R.ofQ (mq (m + 1))) := R.mul_self_nonneg _

/-- **`ψ`-terms**: `e^{−π(m+1)² e^s} ≤ e^{−s} (m + 1)^{−2}`. -/
theorem rv_qt_bd (s : R) (m : Nat) : R.Le (qt s m).re (R.exp (-s) * rvrp m) := by
  refine rv_div_rp (rv_strip_exp ?_)
  have hy0 : R.Le (R.ofQ 0) (R.exp (R.Lm m) * R.exp s) := R.mul_nonneg (R.exp_nonneg _) (R.exp_nonneg _)
  have hy := rv_expneg_mul hy0
  have hle : R.Le (R.ofQ (mq (m + 1)) * R.ofQ (mq (m + 1)) * R.exp s) (R.exp (R.Lm m) * R.exp s) :=
    R.mul_le_mul_nonneg (R.le_trans (rv_le_pi_mul (rv_mm_nn m)) (R.le_of_eqv (R.eqv_symm (R.exp_Lm m)))) (R.exp_nonneg s)
  exact R.le_trans (R.mul_le_mul_left' (R.exp_nonneg _) hle) hy

theorem rv_qt_nn (s : R) (m : Nat) : R.Le (R.ofQ 0) (qt s m).re := R.exp_nonneg _

/-- `e^{−N/2}`. -/
abbrev rvEh (N : Nat) : R := R.exp (-(R.ofQ (invSucc 1) * R.ofQ (mq N)))

theorem rv_half_split (t : R) : R.Eqv (R.ofQ (invSucc 1) * t + -t) (-(R.ofQ (invSucc 1) * t)) :=
  RE.eqv [t] (e1 := .add (.mul (.const (invSucc 1)) (.var 0)) (.neg (.var 0))) (e2 := .neg (.mul (.const (invSucc 1)) (.var 0)))
    fun v => by qrv

/-- **`g(N, ·)` at the row starts**: `g(N, j + b) ≤ (d+1)² e^{−N/2} (j + 1)^{−2}`. -/
theorem rv_g_bd {a d : Nat} (ha : 1 ≤ a) (N j : Nat) :
    R.Le (rvg (R.ofQ (mq N)) (R.ofQ (rvxL a d j))) ((R.ofQ (mq (d + 1)) * R.ofQ (mq (d + 1)) * rvEh N) * rvrp j) := by
  refine rv_div_rp ?_
  have hx0 : R.Le (R.ofQ 0) (R.ofQ (rvxL a d j)) := R.ofQ_le (rv_zero_le_xL a d j)
  have hjx : R.Le (R.ofQ (mq (j + 1))) (R.ofQ (mq (d + 1)) * R.ofQ (rvxL a d j)) :=
    R.le_trans (R.ofQ_le (rv_j1_le_xL ha j)) (R.le_of_eqv (RE.eqv [] (e1 := .const (mq (d + 1) * rvxL a d j))
      (e2 := .mul (.const (mq (d + 1))) (.const (rvxL a d j))) fun v => by qrv))
  have hJ1 := rv_mq_nn (j + 1)
  have hD := rv_mq_nn (d + 1)
  show R.Le (rvg (R.ofQ (mq N)) (R.ofQ (rvxL a d j)) * (R.ofQ (mq (j + 1)) * R.ofQ (mq (j + 1))))
    (R.ofQ (mq (d + 1)) * R.ofQ (mq (d + 1)) * R.exp (-(R.ofQ (invSucc 1) * R.ofQ (mq N))))
  generalize R.ofQ (mq N) = t
  generalize R.ofQ (rvxL a d j) = x at hx0 hjx ⊢
  generalize R.ofQ (mq (j + 1)) = J1 at hjx hJ1 ⊢
  generalize R.ofQ (mq (d + 1)) = D at hjx hD ⊢
  have hDx : R.Le (R.ofQ 0) (D * x) := R.mul_nonneg hD hx0
  have hJ : R.Le (J1 * J1) ((D * x) * (D * x)) := rmul_le2 hjx hjx hDx hJ1
  have hy0 : R.Le (R.ofQ 0) (rvq t x) := R.mul_nonneg (R.mul_nonneg rv_pi_nn (R.mul_self_nonneg x)) (R.exp_nonneg t)
  have hxx : R.Le (x * x * R.exp t) (rvq t x) :=
    R.mul_le_mul_nonneg (rv_le_pi_mul (R.mul_self_nonneg x)) (R.exp_nonneg t)
  have hc : R.Le (R.exp (-rvq t x) * (x * x)) (R.exp (-t)) :=
    rv_strip_exp (R.le_trans (R.mul_le_mul_left' (R.exp_nonneg _) hxx) (rv_expneg_mul hy0))
  have hX : R.Eqv (rvg t x) (R.exp (R.ofQ (invSucc 1) * t) * R.exp (-rvq t x)) := R.exp_add _ _
  have hE : R.Eqv (R.exp (R.ofQ (invSucc 1) * t) * R.exp (-t)) (R.exp (-(R.ofQ (invSucc 1) * t))) :=
    R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.exp_respects (rv_half_split t))
  have core : R.Le (rvg t x * (x * x)) (R.exp (-(R.ofQ (invSucc 1) * t))) := by
    refine R.le_trans (R.le_of_eqv (R.eqv_trans (R.mul_respects hX (R.eqv_refl _)) ?_))
      (R.le_trans (R.mul_le_mul_left' (R.exp_nonneg _) hc) (R.le_of_eqv hE))
    exact RE.eqv [R.exp (R.ofQ (invSucc 1) * t), R.exp (-rvq t x), x] (e1 := .mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 2)))
      (e2 := .mul (.var 0) (.mul (.var 1) (.mul (.var 2) (.var 2)))) fun v => by qrv
  refine R.le_trans (R.mul_le_mul_left' (rvg_nn t x) hJ) (R.le_trans (R.le_of_eqv ?_) (R.mul_le_mul_left' (R.mul_nonneg hD hD) core))
  exact RE.eqv [rvg t x, D, x] (e1 := .mul (.var 0) (.mul (.mul (.var 1) (.var 2)) (.mul (.var 1) (.var 2))))
    (e2 := .mul (.mul (.var 1) (.var 1)) (.mul (.var 0) (.mul (.var 2) (.var 2)))) fun v => by qrv

/-! ## 6. Partial sums against the series -/

theorem rvsum_re (f : Nat → Cx) : ∀ J, R.Eqv (rvsum (fun j => (f j).re) J) (esum f J).re
  | 0 => R.eqv_refl _
  | J + 1 => R.add_respects (rvsum_re f J) (R.eqv_refl _)

/-- `Σ_{j<n+1} (f j).re = Re dsum f n`. -/
theorem rvsum_dsum (f : Nat → Cx) (n : Nat) : R.Eqv (rvsum (fun j => (f j).re) (n + 1)) (dsum f n).re :=
  R.eqv_trans (rvsum_re f (n + 1)) (R.eqv_symm (dsum_esum f n).1)

/-- **A uniform bound for partial sums**: `0 ≤ u_j ≤ c (j+1)^{−2}` gives `Σ_{j<J} u_j ≤ 2c`. -/
theorem rv_rvsum_bd {u : Nat → R} {c : R} (hc : R.Le (R.ofQ 0) c) (hu0 : ∀ j, R.Le (R.ofQ 0) (u j))
    (hu : ∀ j, R.Le (u j) (c * rvrp j)) : ∀ J, R.Le (rvsum u J) (c + c)
  | 0 => R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .add (.const 0) (.const 0)) fun v => by qrv)) (R.add_le_add hc hc)
  | n + 1 => by
    have hg : ∀ m, R.Le (norm (ofR (u m))) (c * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) m) := fun m =>
      R.le_trans (R.le_of_eqv (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (hu0 m)))) (hu m)
    have hd := dsum_le_real hc hg n
    have hr := R.rpow_nonneg (R.ofQ (invSucc 0)) n
    have e : R.Eqv (rvsum u (n + 1)) (dsum (fun j => ofR (u j)) n).re := rvsum_dsum (fun j => ofR (u j)) n
    refine R.le_trans (R.le_of_eqv e) (R.le_trans (R.le_abs_self' _) (R.le_trans (abs_re_le _) (R.le_trans hd ?_)))
    generalize R.rpowNeg (R.ofQ (invSucc 0)) n = r at hr
    refine R.le_trans (R.le_of_eqv (RE.eqv [c, r] (e1 := .mul (.var 0) (.add (.const 1) (.mul (.const (mq (0 + 1))) (.add (.const 1) (.neg (.var 1))))))
      (e2 := .add (.add (.var 0) (.var 0)) (.neg (.mul (.var 0) (.var 1)))) fun v => by qrv)) ?_
    refine R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.mul_nonneg hc hr))) (R.le_of_eqv ?_)
    exact RE.eqv [c] (e1 := .add (.add (.var 0) (.var 0)) (.neg (.const 0))) (e2 := .add (.var 0) (.var 0)) fun v => by qrv

/-- Re-parts of partial sums are close to the limit. -/
theorem rv_dsum_close {f : Nat → Cx} {K j : Nat} (hf : DBound f K j) (k n : Nat) (hn : dμ K j k ≤ n) :
    R.Le (R.abs ((dsum f n).re + -(dLim f hf).re)) (R.ofQ (invSucc k + invSucc k)) := by
  have s := dLim_spec hf k n hn
  generalize dLim f hf = L at s ⊢
  generalize dsum f n = D at s ⊢
  exact R.le_trans (abs_re_le (D + -L)) s

theorem rv_le_of_abs_sub {x y e : R} (h : R.Le (R.abs (x + -y)) e) : R.Le x (y + e) ∧ R.Le y (x + e) := by
  have h1 := R.le_trans (R.le_abs_self' _) h
  have h2 := R.le_trans (R.le_trans (R.le_abs_self' _) (R.le_of_eqv (TDLean.Constructive.R.abs_neg_eqv _))) h
  constructor
  · exact R.le_trans (R.le_of_eqv (RE.eqv [x, y] (e1 := .var 0) (e2 := .add (.var 1) (.add (.var 0) (.neg (.var 1)))) fun v => by qrv))
      (R.add_le_add (R.le_refl _) h1)
  · exact R.le_trans (R.le_of_eqv (RE.eqv [x, y] (e1 := .var 1) (e2 := .add (.var 0) (.neg (.add (.var 0) (.neg (.var 1))))) fun v => by qrv))
      (R.add_le_add (R.le_refl _) h2)

/-- Partial sums of nonnegative real terms are below the limit, up to `2/(k+1)`. -/
theorem rv_rvsum_le_lim {f : Nat → Cx} {K j : Nat} (hf : DBound f K j) (h0 : ∀ m, R.Le (R.ofQ 0) (f m).re) (k J : Nat) :
    R.Le (rvsum (fun m => (f m).re) J) ((dLim f hf).re + R.ofQ (invSucc k + invSucc k)) := by
  have hm := rvsum_mono h0 (J := J) (J' := dμ K j k + J + 1) (by omega)
  refine R.le_trans hm (R.le_trans (R.le_of_eqv (rvsum_dsum f _)) ?_)
  exact (rv_le_of_abs_sub (rv_dsum_close hf k _ (by omega))).1

/-- ... and above it from `J ≥ μ + 1` on. -/
theorem rv_lim_le_rvsum {f : Nat → Cx} {K j : Nat} (hf : DBound f K j) (k n : Nat) (hn : dμ K j k ≤ n) :
    R.Le (dLim f hf).re (rvsum (fun m => (f m).re) (n + 1) + R.ofQ (invSucc k + invSucc k)) :=
  R.le_trans (rv_le_of_abs_sub (rv_dsum_close hf k n hn)).2 (R.add_le_add (R.le_of_eqv (R.eqv_symm (rvsum_dsum f n))) (R.le_refl _))

/-! ## 7. The algebra of the two-sided estimate -/

theorem rv_nn_add {a b : R} (ha : R.Le (R.ofQ 0) a) (hb : R.Le (R.ofQ 0) b) : R.Le (R.ofQ 0) (a + b) :=
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .add (.const 0) (.const 0)) fun v => by qrv)) (R.add_le_add ha hb)

/-- `X w ≤ Z` from `X ≤ Z`, `Z ≥ 0`, `0 ≤ w ≤ 1`. -/
theorem rv_mul_w {X Z w : R} (hw0 : R.Le (R.ofQ 0) w) (hw1 : R.Le w (R.ofQ 1)) (hX : R.Le X Z) (hZ : R.Le (R.ofQ 0) Z) :
    R.Le (X * w) Z :=
  R.le_trans (R.mul_le_mul_nonneg hX hw0) (R.le_trans (R.mul_le_mul_left' hZ hw1)
    (R.le_of_eqv (RE.eqv [Z] (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0) fun v => by qrv)))

/-- **The two-sided estimate, abstractly**: with `E(1 + 2P₁) = 1 + 2P₂` (the `θ` transformation),
`E s w ≤ A ≤ (E + E s) w`, `|s − P₁| ≤ e`, `−e ≤ P₂ ≤ 2c₂ + e`: `|2A − w| ≤ E + 4c₂ + 4e`. -/
theorem rv_two_sided {A w E s P1 P2 e c2 : R} (hw0 : R.Le (R.ofQ 0) w) (hw1 : R.Le w (R.ofQ 1))
    (hE0 : R.Le (R.ofQ 0) E) (hE1 : R.Le E (R.ofQ 1)) (he : R.Le (R.ofQ 0) e) (hc2 : R.Le (R.ofQ 0) c2)
    (hth : R.Eqv (E + (E * P1 + E * P1)) (R.ofQ 1 + (P2 + P2)))
    (hlo : R.Le ((E * s) * w) A) (hup : R.Le A ((E + E * s) * w))
    (hs1 : R.Le P1 (s + e)) (hs2 : R.Le s (P1 + e)) (hP2lo : R.Le (R.ofQ 0) (P2 + e)) (hP2up : R.Le P2 ((c2 + c2) + e)) :
    R.Le (R.abs (R.ofQ (mq 2) * A + -w)) (E + (c2 + c2 + c2 + c2) + (e + e + e + e)) := by
  have k1 := R.sub_nonneg (R.mul_le_mul_left' hE0 hs1)
  have k2 := R.sub_nonneg (R.mul_le_mul_left' hE0 hs2)
  have k3 := R.sub_nonneg (R.mul_le_mul_nonneg hE1 he)
  have k5 := R.sub_nonneg hP2up
  have k0 : R.Eqv ((E + (E * P1 + E * P1)) + -(R.ofQ 1 + (P2 + P2))) (R.ofQ 0) :=
    R.eqv_trans (R.add_respects hth (R.eqv_refl _)) (RE.eqv [R.ofQ 1 + (P2 + P2)] (e1 := .add (.var 0) (.neg (.var 0))) (e2 := .const 0) fun v => by qrv)
  have k0' : R.Eqv (-((E + (E * P1 + E * P1)) + -(R.ofQ 1 + (P2 + P2)))) (R.ofQ 0) :=
    R.eqv_trans (R.neg_respects k0) (RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun v => by qrv)
  have hZ : R.Le (R.ofQ 0) (E + (c2 + c2 + c2 + c2) + (e + e + e + e)) :=
    rv_nn_add (rv_nn_add hE0 (rv_nn_add (rv_nn_add (rv_nn_add hc2 hc2) hc2) hc2)) (rv_nn_add (rv_nn_add (rv_nn_add he he) he) he)
  -- lower side of `V = 2Es`
  have hVlo : R.Le (-((E * s + E * s) + -R.ofQ 1)) (E + (c2 + c2 + c2 + c2) + (e + e + e + e)) := by
    refine R.le_of_sub_nonneg (R.le_trans (rv_nn_add (rv_nn_add (rv_nn_add (rv_nn_add (rv_nn_add k1 k1) (R.le_of_eqv (R.eqv_symm k0)))
      (rv_nn_add hP2lo hP2lo)) (rv_nn_add k3 k3)) (rv_nn_add (rv_nn_add (rv_nn_add hc2 hc2) hc2) hc2)) (R.le_of_eqv ?_))
    exact RE.eqv [E, s, P1, P2, e, c2]
      (e1 := .add (.add (.add (.add (.add (.add (.mul (.var 0) (.add (.var 1) (.var 4))) (.neg (.mul (.var 0) (.var 2))))
          (.add (.mul (.var 0) (.add (.var 1) (.var 4))) (.neg (.mul (.var 0) (.var 2)))))
          (.add (.add (.var 0) (.add (.mul (.var 0) (.var 2)) (.mul (.var 0) (.var 2)))) (.neg (.add (.const 1) (.add (.var 3) (.var 3))))))
          (.add (.add (.var 3) (.var 4)) (.add (.var 3) (.var 4))))
          (.add (.add (.mul (.const 1) (.var 4)) (.neg (.mul (.var 0) (.var 4)))) (.add (.mul (.const 1) (.var 4)) (.neg (.mul (.var 0) (.var 4))))))
          (.add (.add (.add (.var 5) (.var 5)) (.var 5)) (.var 5)))
      (e2 := .add (.add (.add (.var 0) (.add (.add (.add (.var 5) (.var 5)) (.var 5)) (.var 5))) (.add (.add (.add (.var 4) (.var 4)) (.var 4)) (.var 4)))
        (.neg (.neg (.add (.add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1))) (.neg (.const 1)))))) fun v => by qrv
  have hVup : R.Le ((E + E) + (E * s + E * s) + -R.ofQ 1) (E + (c2 + c2 + c2 + c2) + (e + e + e + e)) := by
    refine R.le_of_sub_nonneg (R.le_trans (rv_nn_add (rv_nn_add (rv_nn_add (rv_nn_add k2 k2) (R.le_of_eqv (R.eqv_symm k0')))
      (rv_nn_add k5 k5)) (rv_nn_add k3 k3)) (R.le_of_eqv ?_))
    exact RE.eqv [E, s, P1, P2, e, c2]
      (e1 := .add (.add (.add (.add (.add (.mul (.var 0) (.add (.var 2) (.var 4))) (.neg (.mul (.var 0) (.var 1))))
          (.add (.mul (.var 0) (.add (.var 2) (.var 4))) (.neg (.mul (.var 0) (.var 1)))))
          (.neg (.add (.add (.var 0) (.add (.mul (.var 0) (.var 2)) (.mul (.var 0) (.var 2)))) (.neg (.add (.const 1) (.add (.var 3) (.var 3)))))))
          (.add (.add (.add (.add (.var 5) (.var 5)) (.var 4)) (.neg (.var 3))) (.add (.add (.add (.var 5) (.var 5)) (.var 4)) (.neg (.var 3)))))
          (.add (.add (.mul (.const 1) (.var 4)) (.neg (.mul (.var 0) (.var 4)))) (.add (.mul (.const 1) (.var 4)) (.neg (.mul (.var 0) (.var 4))))))
      (e2 := .add (.add (.add (.var 0) (.add (.add (.add (.var 5) (.var 5)) (.var 5)) (.var 5))) (.add (.add (.add (.var 4) (.var 4)) (.var 4)) (.var 4)))
        (.neg (.add (.add (.add (.var 0) (.var 0)) (.add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1)))) (.neg (.const 1))))) fun v => by qrv
  refine R.abs_le_of_both ?_ ?_
  · refine R.le_trans (R.add_le_add (R.mul_le_mul_left' (rv_mq_nn 2) hup) (R.le_refl _)) (R.le_trans (R.le_of_eqv ?_) (rv_mul_w hw0 hw1 hVup hZ))
    exact RE.eqv [E, s, w] (e1 := .add (.mul (.const (mq 2)) (.mul (.add (.var 0) (.mul (.var 0) (.var 1))) (.var 2))) (.neg (.var 2)))
      (e2 := .mul (.add (.add (.add (.var 0) (.var 0)) (.add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1)))) (.neg (.const 1))) (.var 2)) fun v => by qrv
  · refine R.le_trans (R.neg_le_neg (R.add_le_add (R.mul_le_mul_left' (rv_mq_nn 2) hlo) (R.le_refl _))) (R.le_trans (R.le_of_eqv ?_) (rv_mul_w hw0 hw1 hVlo hZ))
    exact RE.eqv [E, s, w] (e1 := .neg (.add (.mul (.const (mq 2)) (.mul (.mul (.var 0) (.var 1)) (.var 2))) (.neg (.var 2))))
      (e2 := .mul (.neg (.add (.add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1))) (.neg (.const 1)))) (.var 2)) fun v => by qrv

/-! ## 8. The lower edge `T₁ = −N`: Jacobi's `θ` transformation -/

theorem rvRow_ge {T : Q} {B : Nat} {a d : Nat} (had : 2 * a ≤ d + 1) (hT : Q.Le (Q.abs T) (mq B)) (j : Nat) :
    R.Le (rvg (R.ofQ T) (R.ofQ (mq (j + 1))) * R.ofQ (rvw a d)) (rvRow T B hT a d j) := by
  rw [rvRow_eq]; exact rv_row_ge had (by omega) _ _ _

theorem rvRow_le {T : Q} {B : Nat} {a d : Nat} (had : 2 * a ≤ d + 1) (hT : Q.Le (Q.abs T) (mq B)) (j : Nat) :
    R.Le (rvRow T B hT a d j) (rvg (R.ofQ T) (R.ofQ (rvxL a d j)) * R.ofQ (rvw a d)) := by
  rw [rvRow_eq]; exact rv_row_le had (by omega) _ _ _

/-- `g(t, m + 1) = e^{t/2} e^{−π(m+1)² eᵗ}`. -/
theorem rv_g_succ (t : R) (m : Nat) : R.Eqv (rvg t (R.ofQ (mq (m + 1)))) (R.exp (R.ofQ (invSucc 1) * t) * (qt t m).re) :=
  R.eqv_trans (R.exp_add _ _) (R.mul_respects (R.eqv_refl _) (R.exp_respects (R.neg_respects
    (R.mul_respects (R.eqv_symm (R.exp_Lm m)) (R.eqv_refl _)))))

/-- `g(t, 0) = e^{t/2}`. -/
theorem rv_g_zero (t : R) : R.Eqv (rvg t (R.ofQ (mq 0))) (R.exp (R.ofQ (invSucc 1) * t)) :=
  R.exp_respects (RE.eqv [t, R.pi, R.exp t]
    (e1 := .add (.mul (.const (invSucc 1)) (.var 0)) (.neg (.mul (.mul (.var 1) (.mul (.const (mq 0)) (.const (mq 0)))) (.var 2))))
    (e2 := .mul (.const (invSucc 1)) (.var 0)) fun v => by qrv)

theorem rvsum_cw (E w : R) (x : Nat → R) : ∀ J, R.Eqv (rvsum (fun j => (E * x j) * w) J) ((E * rvsum x J) * w)
  | 0 => RE.eqv [E, w] (e1 := .const 0) (e2 := .mul (.mul (.var 0) (.const 0)) (.var 1)) fun v => by qrv
  | J + 1 => R.eqv_trans (R.add_respects (rvsum_cw E w x J) (R.eqv_refl _))
      (RE.eqv [E, w, rvsum x J, x J] (e1 := .add (.mul (.mul (.var 0) (.var 2)) (.var 1)) (.mul (.mul (.var 0) (.var 3)) (.var 1)))
        (e2 := .mul (.mul (.var 0) (.add (.var 2) (.var 3))) (.var 1)) fun v => by qrv)

theorem rv_u_le0 (N : Nat) : R.Le (R.ofQ (invSucc 1) * R.ofQ (-(mq N))) (R.ofQ 0) := by
  have h : Q.Le (-(mq N)) 0 := by
    unfold Q.Le; show -(N : Int) * ((1 : Nat) : Int) ≤ (0 : Int) * ((1 : Nat) : Int); omega
  exact R.le_trans (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 1)) (R.ofQ_le h))
    (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (invSucc 1)) (.const 0)) (e2 := .const 0) fun v => by qrv))

/-- **The lower edge**: for `J > μ`, `|2 Σ_{j<J} G_j(−N) − (1 − 2b)| ≤ e^{−N/2} + 4e^{−N} + 8/(k+1)`
(any dominations of the two `ψ` series). -/
theorem rv_lower_core {a d : Nat} (had : 2 * a ≤ d + 1) (N k : Nat) {K K' : Nat}
    (h1 : DBound (qt (R.ofQ (-(mq N)))) K 0) (h2 : DBound (qt (-R.ofQ (-(mq N)))) K' 0)
    (hu : R.Le (R.abs (R.ofQ (-(mq N)))) (R.ofQ (mq N))) (J : Nat) (hJ : dμ K 0 k + dμ K' 0 k + 1 ≤ J) :
    R.Le (R.abs (R.ofQ (mq 2) * rvsum (rvRow (-(mq N)) N (rv_absmN (Nat.le_refl N)) a d) J + -R.ofQ (rvw a d)))
      (R.exp (R.ofQ (invSucc 1) * R.ofQ (-(mq N))) + (R.exp (-(-R.ofQ (-(mq N)))) + R.exp (-(-R.ofQ (-(mq N)))) +
        R.exp (-(-R.ofQ (-(mq N)))) + R.exp (-(-R.ofQ (-(mq N))))) +
        (R.ofQ (invSucc k + invSucc k) + R.ofQ (invSucc k + invSucc k) + R.ofQ (invSucc k + invSucc k) + R.ofQ (invSucc k + invSucc k))) := by
  obtain ⟨n, rfl⟩ : ∃ n, J = n + 1 := ⟨J - 1, by omega⟩
  have hn : dμ K 0 k ≤ n := by omega
  have hu' : R.Le (R.abs (-R.ofQ (-(mq N)))) (R.ofQ (mq N)) := R.le_of_eqv_of_le (TDLean.Constructive.R.abs_neg_eqv _) hu
  have th := theta_u hu h1 h2
  have hw0 : R.Le (R.ofQ 0) (R.ofQ (rvw a d)) := R.ofQ_le (rv_w_nn a d)
  have hth : R.Eqv (R.exp (R.ofQ (invSucc 1) * R.ofQ (-(mq N))) + (R.exp (R.ofQ (invSucc 1) * R.ofQ (-(mq N))) * (dLim _ h1).re +
      R.exp (R.ofQ (invSucc 1) * R.ofQ (-(mq N))) * (dLim _ h1).re)) (R.ofQ 1 + ((dLim _ h2).re + (dLim _ h2).re)) := by
    have t1 := th.1
    generalize dLim _ h1 = Ψ1 at t1 ⊢
    generalize dLim _ h2 = Ψ2 at t1 ⊢
    generalize R.exp (R.ofQ (invSucc 1) * R.ofQ (-(mq N))) = E at t1 ⊢
    exact R.eqv_trans (RE.eqv [E, Ψ1.re, Ψ1.im] (e1 := .add (.var 0) (.add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1))))
      (e2 := .add (.mul (.var 0) (.add (.const 1) (.add (.var 1) (.var 1)))) (.neg (.mul (.const 0) (.add (.const 0) (.add (.var 2) (.var 2))))))
      fun v => by qrv) t1
  have hgs : ∀ J', R.Eqv (rvsum (fun j => rvg (R.ofQ (-(mq N))) (R.ofQ (mq (j + 1))) * R.ofQ (rvw a d)) J')
      ((R.exp (R.ofQ (invSucc 1) * R.ofQ (-(mq N))) * rvsum (fun m => (qt (R.ofQ (-(mq N))) m).re) J') * R.ofQ (rvw a d)) := fun J' =>
    R.eqv_trans (rvsum_congr (J0 := J') (fun j _ => R.mul_respects (rv_g_succ _ j) (R.eqv_refl _)) J' (Nat.le_refl _)) (rvsum_cw _ _ _ J')
  have hlo := R.le_trans (R.le_of_eqv (R.eqv_symm (hgs (n + 1)))) (rvsum_le (J0 := n + 1) (fun j _ => rvRow_ge had (rv_absmN (Nat.le_refl N)) j) (n + 1) (Nat.le_refl _))
  have hgn : ∀ j, R.Le (R.ofQ 0) (rvg (R.ofQ (-(mq N))) (R.ofQ (mq j)) * R.ofQ (rvw a d)) := fun j => R.mul_nonneg (rvg_nn _ _) hw0
  have hup : R.Le (rvsum (rvRow (-(mq N)) N (rv_absmN (Nat.le_refl N)) a d) (n + 1))
      ((R.exp (R.ofQ (invSucc 1) * R.ofQ (-(mq N))) + R.exp (R.ofQ (invSucc 1) * R.ofQ (-(mq N))) *
        rvsum (fun m => (qt (R.ofQ (-(mq N))) m).re) (n + 1)) * R.ofQ (rvw a d)) := by
    refine R.le_trans (rvsum_le (J0 := n + 1) (fun j _ => R.le_trans (rvRow_le had (rv_absmN (Nat.le_refl N)) j)
      (R.mul_le_mul_nonneg (rvg_anti (R.ofQ_le (ofInt_nonneg _)) (R.ofQ_le (rv_j_le_xL a d j))) hw0)) (n + 1) (Nat.le_refl _)) ?_
    refine R.le_trans (rvsum_mono hgn (Nat.le_succ (n + 1))) (R.le_of_eqv (R.eqv_trans (rvsum_shift _ (n + 1))
      (R.eqv_trans (R.add_respects (R.mul_respects (rv_g_zero _) (R.eqv_refl _)) (hgs (n + 1))) ?_)))
    exact RE.eqv [R.exp (R.ofQ (invSucc 1) * R.ofQ (-(mq N))), rvsum (fun m => (qt (R.ofQ (-(mq N))) m).re) (n + 1), R.ofQ (rvw a d)]
      (e1 := .add (.mul (.var 0) (.var 2)) (.mul (.mul (.var 0) (.var 1)) (.var 2)))
      (e2 := .mul (.add (.var 0) (.mul (.var 0) (.var 1))) (.var 2)) fun v => by qrv
  have hs1 := rv_lim_le_rvsum h1 k n hn
  have hs2 := rv_rvsum_le_lim h1 (rv_qt_nn _) k (n + 1)
  have hP2lo : R.Le (R.ofQ 0) ((dLim _ h2).re + R.ofQ (invSucc k + invSucc k)) :=
    R.le_trans (R.le_trans (rvsum_nn (rv_qt_nn _) _) (R.le_of_eqv (rvsum_dsum _ (dμ K' 0 k))))
      (rv_le_of_abs_sub (rv_dsum_close h2 k _ (Nat.le_refl _))).1
  have hP2up : R.Le (dLim _ h2).re ((R.exp (-(-R.ofQ (-(mq N)))) + R.exp (-(-R.ofQ (-(mq N))))) + R.ofQ (invSucc k + invSucc k)) :=
    R.le_trans (rv_lim_le_rvsum h2 k _ (Nat.le_refl _)) (R.add_le_add (rv_rvsum_bd (R.exp_nonneg _) (rv_qt_nn _) (rv_qt_bd _) _) (R.le_refl _))
  have hE1 : R.Le (R.exp (R.ofQ (invSucc 1) * R.ofQ (-(mq N)))) (R.ofQ 1) := R.le_trans (R.exp_mono (rv_u_le0 N)) (R.le_of_eqv R.exp_zero)
  exact rv_two_sided hw0 (R.ofQ_le (rv_w_le_one a d)) (R.exp_nonneg _) hE1 (R.ofQ_le (Q.add_nonneg (invSucc_nonneg k) (invSucc_nonneg k)))
    (R.exp_nonneg _) hth hlo hup hs1 hs2 hP2lo hP2up

/-! ## 9. The upper edge `T₂ = N`, and the limit -/

/-- **The upper edge**: `0 ≤ Σ_{j<J} G_j(N) ≤ 2 (d+1)² e^{−N/2}`, uniformly in `J`. -/
theorem rv_upper {a d : Nat} (ha : 1 ≤ a) (had : 2 * a ≤ d + 1) (N J : Nat) :
    R.Le (rvsum (rvRow (mq N) N (rv_absN (Nat.le_refl N)) a d) J)
      (R.ofQ (mq (d + 1)) * R.ofQ (mq (d + 1)) * rvEh N + R.ofQ (mq (d + 1)) * R.ofQ (mq (d + 1)) * rvEh N) := by
  have hw1 : R.Le (R.ofQ (rvw a d)) (R.ofQ 1) := R.ofQ_le (rv_w_le_one a d)
  refine R.le_trans (rvsum_le (J0 := J) (v := fun j => rvg (R.ofQ (mq N)) (R.ofQ (rvxL a d j))) (fun j _ =>
    R.le_trans (rvRow_le had (rv_absN (Nat.le_refl N)) j) (R.le_trans (R.mul_le_mul_left' (rvg_nn _ _) hw1)
      (R.le_of_eqv (RE.eqv [rvg (R.ofQ (mq N)) (R.ofQ (rvxL a d j))] (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0) fun v => by qrv))))
    J (Nat.le_refl _)) ?_
  exact rv_rvsum_bd (R.mul_nonneg (R.mul_self_nonneg _) (R.exp_nonneg _)) (fun j => rvg_nn _ _) (fun j => rv_g_bd ha N j) J

theorem rv_E_eqv (N : Nat) : R.Eqv (R.exp (R.ofQ (invSucc 1) * R.ofQ (-(mq N)))) (rvEh N) :=
  R.exp_respects (RE.eqv [R.ofQ (mq N)] (e1 := .mul (.const (invSucc 1)) (.neg (.var 0))) (e2 := .neg (.mul (.const (invSucc 1)) (.var 0)))
    fun v => by qrv)

theorem rv_c2_le (N : Nat) : R.Le (R.exp (-(-R.ofQ (-(mq N))))) (rvEh N) := by
  refine R.exp_mono ?_
  have hx := rv_mq_nn N
  have h : R.Le (R.ofQ (invSucc 1) * R.ofQ (mq N)) (R.ofQ (mq N)) := R.le_of_sub_nonneg (R.le_trans (R.mul_nonneg (R.ofQ_le (invSucc_nonneg 1)) hx)
    (R.le_of_eqv (RE.eqv [R.ofQ (mq N)] (e1 := .mul (.const (invSucc 1)) (.var 0)) (e2 := .add (.var 0) (.neg (.mul (.const (invSucc 1)) (.var 0)))) fun v => by qrv)))
  exact R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .neg (.neg (.const (-(mq N))))) (e2 := .neg (.const (mq N))) fun v => by qrv)) (R.neg_le_neg h)

/-- `|2(A − B) − w| ≤ |2A − w| + 2B` for `B ≥ 0`. -/
theorem rv_comb_abs {A B w : R} (hB : R.Le (R.ofQ 0) B) :
    R.Le (R.abs (R.ofQ (mq 2) * (A + -B) + -w)) (R.abs (R.ofQ (mq 2) * A + -w) + (B + B)) := by
  refine R.le_trans (R.le_of_eqv (R.abs_respects (RE.eqv [A, B, w] (e1 := .add (.mul (.const (mq 2)) (.add (.var 0) (.neg (.var 1)))) (.neg (.var 2)))
    (e2 := .add (.add (.mul (.const (mq 2)) (.var 0)) (.neg (.var 2))) (.neg (.add (.var 1) (.var 1)))) fun v => by qrv)))
    (R.le_trans (R.abs_add_le _ _) (R.add_le_add (R.le_refl _) (R.le_of_eqv ?_)))
  exact R.eqv_trans (TDLean.Constructive.R.abs_neg_eqv _) (R.abs_of_nonneg (rv_nn_add hB hB))

/-- **The finite-`N` estimate** (any dominations of the two `ψ` series). -/
theorem rv_S1_core {a d : Nat} (ha : 1 ≤ a) (had : 2 * a ≤ d + 1) (N k : Nat) {K K' : Nat}
    (h1 : DBound (qt (R.ofQ (-(mq N)))) K 0) (h2 : DBound (qt (-R.ofQ (-(mq N)))) K' 0)
    (hu : R.Le (R.abs (R.ofQ (-(mq N)))) (R.ofQ (mq N))) (J : Nat) (hJ : dμ K 0 k + dμ K' 0 k + 1 ≤ J) :
    R.Le (norm (intI (rvS1J a d J) (rvS1J_uci a d N J) (rv_absmN (N := N) (M := N + J + a + 1) (by omega))
        (rv_absN (N := N) (M := N + J + a + 1) (by omega)) + -ofR (R.ofQ (rvw a d))))
      ((rvEh N + (rvEh N + rvEh N + rvEh N + rvEh N) + (R.ofQ (invSucc k + invSucc k) + R.ofQ (invSucc k + invSucc k) +
        R.ofQ (invSucc k + invSucc k) + R.ofQ (invSucc k + invSucc k))) +
        ((R.ofQ (mq (d + 1)) * R.ofQ (mq (d + 1)) * rvEh N + R.ofQ (mq (d + 1)) * R.ofQ (mq (d + 1)) * rvEh N) +
         (R.ofQ (mq (d + 1)) * R.ofQ (mq (d + 1)) * rvEh N + R.ofQ (mq (d + 1)) * R.ofQ (mq (d + 1)) * rvEh N))) := by
  have e := rv_sum_rect had N J
  have lo := rv_lower_core had N k h1 h2 hu J hJ
  have up := rv_upper ha had N J
  have hB := rvsum_nn (rv_row_nn (rv_absN (Nat.le_refl N)) had) J
  refine R.le_trans (R.le_of_eqv (R.eqv_trans (norm_respects (add_respects e (eqv_refl _))) (rv_norm_sub _ _)))
    (R.le_trans (rv_comb_abs hB) (R.add_le_add (R.le_trans lo ?_) (R.add_le_add up up)))
  have c2 := rv_c2_le N
  exact R.add_le_add (R.add_le_add (R.le_of_eqv (rv_E_eqv N)) (R.add_le_add (R.add_le_add (R.add_le_add c2 c2) c2) c2)) (R.le_refl _)

/-! ## 10. Smallness, and the limit statement -/

theorem rv_Eh_small (P N : Nat) (hN : 2 * (P + 1) ≤ N) : R.Le (rvEh N) (R.ofQ (invSucc P)) := by
  refine le_expneg (R.le_trans ?_ (R.one_add_le_exp (R.mul_nonneg (R.ofQ_le (invSucc_nonneg 1)) (rv_mq_nn N))))
  have h : Q.Le (mq (P + 1)) (invSucc 1 * mq N) := by
    unfold Q.Le
    show ((P + 1 : Nat) : Int) * ((2 * 1 : Nat) : Int) ≤ ((1 : Int) * (N : Int)) * ((1 : Nat) : Int)
    push_cast; omega
  refine R.le_trans (R.le_trans (R.ofQ_le h) (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc 1 * mq N))
    (e2 := .mul (.const (invSucc 1)) (.const (mq N))) fun v => by qrv))) ?_
  exact R.le_trans (R.le_of_eqv (RE.eqv [R.ofQ (invSucc 1) * R.ofQ (mq N)] (e1 := .var 0) (e2 := .add (.const 0) (.var 0)) fun v => by qrv))
    (R.add_le_add (R.ofQ_le (by unfold Q.Le; decide)) (R.le_refl _))

/-- `C x ≤ 1/(2k+2)` for `x ≤ 1/(C(2k+2))`. -/
theorem rv_small_mul (C k : Nat) {x : R} (hx : R.Le x (R.ofQ (invSucc (C * (2 * k + 2))))) :
    R.Le (R.ofQ (mq C) * x) (R.ofQ (invSucc (2 * k + 1))) :=
  R.le_trans (R.mul_le_mul_left' (rv_mq_nn C) hx) (R.le_trans (R.le_of_eqv (RE.eqv []
    (e1 := .mul (.const (mq C)) (.const (invSucc (C * (2 * k + 2))))) (e2 := .const (mq C * invSucc (C * (2 * k + 2)))) fun v => by qrv))
    (R.ofQ_le (ofInt_mul_invSucc_le (Nat.le_succ_of_le (Nat.le_refl _)))))

/-- **`∫_ℝ S₁(t, b) dt = 1 − 2b`** for `b = a/(d+1) ∈ (0, ½]`, in limit form: for every `k` there is `N₀` such that for
every `N ≥ N₀` the integrals `∫_{−N}^{N} Σ_{j<J} (f(t, j+b) − f(t, j+1−b)) dt` are eventually (in `J`) within `1/(k+1)` of
`1 − 2b`. -/
theorem rv_S1_int {a d : Nat} (ha : 1 ≤ a) (had : 2 * a ≤ d + 1) (k : Nat) :
    ∃ N0, ∀ N, N0 ≤ N → ∃ J0, ∀ J (hJ : J0 ≤ J),
      R.Le (norm (intI (rvS1J a d J) (rvS1J_uci a d N J) (rv_absmN (N := N) (M := N + J + a + 1) (by omega))
        (rv_absN (N := N) (M := N + J + a + 1) (by omega)) + -ofR (R.ofQ (rvw a d)))) (R.ofQ (invSucc k)) := by
  refine ⟨2 * ((5 + 4 * ((d + 1) * (d + 1))) * (2 * k + 2) + 1), fun N hN => ?_⟩
  have hu : R.Le (R.abs (R.ofQ (-(mq N)))) (R.ofQ (mq N)) := R.abs_ofQ_le (rv_absmN (Nat.le_refl N))
  have hu' : R.Le (R.abs (-R.ofQ (-(mq N)))) (R.ofQ (mq N)) := R.le_of_eqv_of_le (TDLean.Constructive.R.abs_neg_eqv _) hu
  have h1 := qt_dbound hu
  have h2 := qt_dbound hu'
  refine ⟨dμ (gHK (4 * (0 + 1)) 0 (eB N)) 0 (16 * k + 15) + dμ (gHK (4 * (0 + 1)) 0 (eB N)) 0 (16 * k + 15) + 1, fun J hJ => ?_⟩
  have core := rv_S1_core ha had N (16 * k + 15) h1 h2 hu J hJ
  refine R.le_trans core ?_
  have hE := rv_Eh_small ((5 + 4 * ((d + 1) * (d + 1))) * (2 * k + 2)) N hN
  have hEn : R.Le (R.ofQ 0) (rvEh N) := R.exp_nonneg _
  generalize rvEh N = E at hE hEn
  have p1 := rv_small_mul (5 + 4 * ((d + 1) * (d + 1))) k hE
  have p2 : R.Le (R.ofQ (mq 8) * R.ofQ (invSucc (16 * k + 15))) (R.ofQ (invSucc (2 * k + 1))) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq 8)) (.const (invSucc (16 * k + 15))))
      (e2 := .const (mq 8 * invSucc (16 * k + 15))) fun v => by qrv)) (R.ofQ_le (ofInt_mul_invSucc_le (by omega)))
  refine R.le_trans (R.le_of_eqv ?_) (R.le_trans (R.add_le_add p1 p2) (R.le_of_eqv (R.eqv_trans (RE.eqv []
    (e1 := .add (.const (invSucc (2 * k + 1))) (.const (invSucc (2 * k + 1)))) (e2 := .const (invSucc (2 * k + 1) + invSucc (2 * k + 1)))
      fun v => by qrv) (R.ofQ_eqv (Q.invSucc_double k)))))
  exact RE.eqv [E] (e1 := .add (.add (.add (.var 0) (.add (.add (.add (.var 0) (.var 0)) (.var 0)) (.var 0)))
      (.add (.add (.add (.add (.const (invSucc (16 * k + 15))) (.const (invSucc (16 * k + 15))))
        (.add (.const (invSucc (16 * k + 15))) (.const (invSucc (16 * k + 15)))))
        (.add (.const (invSucc (16 * k + 15))) (.const (invSucc (16 * k + 15)))))
        (.add (.const (invSucc (16 * k + 15))) (.const (invSucc (16 * k + 15))))))
      (.add (.add (.mul (.mul (.const (mq (d + 1))) (.const (mq (d + 1)))) (.var 0)) (.mul (.mul (.const (mq (d + 1))) (.const (mq (d + 1)))) (.var 0)))
        (.add (.mul (.mul (.const (mq (d + 1))) (.const (mq (d + 1)))) (.var 0)) (.mul (.mul (.const (mq (d + 1))) (.const (mq (d + 1)))) (.var 0)))))
    (e2 := .add (.mul (.const (mq (5 + 4 * ((d + 1) * (d + 1))))) (.var 0)) (.mul (.const (mq 8)) (.const (invSucc (16 * k + 15))))) fun v => by qrv

end TDLean.Millennium.BSD.RVZ

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rv_qle_nn' depends on axioms: [propext] -/
#guard_msgs in
#print axioms rv_qle_nn

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rv_qle_mq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rv_qle_mq

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rv_mq_qle' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rv_mq_qle

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rv_xL_le_xR' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rv_xL_le_xR

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rv_xL_abs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rv_xL_abs

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rv_xR_abs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rv_xR_abs

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rv_j_le_xL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rv_j_le_xL

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rv_xR_le_j1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rv_xR_le_j1

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rv_zero_le_xL' depends on axioms: [propext] -/
#guard_msgs in
#print axioms rv_zero_le_xL

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rv_width' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rv_width

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rv_w_le_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rv_w_le_one

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rv_w_nn' depends on axioms: [propext] -/
#guard_msgs in
#print axioms rv_w_nn

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rv_j1_le_xL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rv_j1_le_xL

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rvg_anti' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rvg_anti

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rvGx_uci' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rvGx_uci

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rv_eqv0_of_abs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rv_eqv0_of_abs

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.intI_ofR_im' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms intI_ofR_im

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rv_le_of_rows' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rv_le_of_rows

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rv_row_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rv_row_ge

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rv_row_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rv_row_le

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.uci_esum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms uci_esum

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rv_zero_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rv_zero_mul

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.intI_esum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms intI_esum

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rvsum_congr' depends on axioms: [propext] -/
#guard_msgs in
#print axioms rvsum_congr

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rvsum_le' depends on axioms: [propext] -/
#guard_msgs in
#print axioms rvsum_le

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rvsum_nn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rvsum_nn

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rvsum_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rvsum_mono

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rvsum_cmul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rvsum_cmul

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rvsum_shift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rvsum_shift

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.esum_two_sub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms esum_two_sub

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rv_mq_le' depends on axioms: [propext] -/
#guard_msgs in
#print axioms rv_mq_le

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rv_absN' depends on axioms: [propext] -/
#guard_msgs in
#print axioms rv_absN

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rv_absmN' depends on axioms: [propext] -/
#guard_msgs in
#print axioms rv_absmN

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rv_mN_le_N' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rv_mN_le_N

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rv_xL_absB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rv_xL_absB

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rv_T_mr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rv_T_mr

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rvRow_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rvRow_eq

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rv_row_canon' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rv_row_canon

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rv_row_nn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rv_row_nn

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rvS1t_uci' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rvS1t_uci

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rvS1J_uci' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rvS1J_uci

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rv_negsub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rv_negsub

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rv_two_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rv_two_alg

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rv_row_rect' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rv_row_rect

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rv_sum_rect' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rv_sum_rect

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rv_expneg_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rv_expneg_mul

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rv_rp2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rv_rp2

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rv_div_rp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rv_div_rp

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rv_one_le_pi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rv_one_le_pi

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rv_le_pi_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rv_le_pi_mul

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rv_strip_exp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rv_strip_exp

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rv_mm_nn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rv_mm_nn

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rv_qt_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rv_qt_bd

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rv_qt_nn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rv_qt_nn

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rv_half_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rv_half_split

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rv_g_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rv_g_bd

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rvsum_re' depends on axioms: [propext] -/
#guard_msgs in
#print axioms rvsum_re

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rvsum_dsum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rvsum_dsum

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rv_rvsum_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rv_rvsum_bd

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rv_dsum_close' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rv_dsum_close

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rv_le_of_abs_sub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rv_le_of_abs_sub

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rv_rvsum_le_lim' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rv_rvsum_le_lim

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rv_lim_le_rvsum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rv_lim_le_rvsum

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rv_nn_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rv_nn_add

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rv_mul_w' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rv_mul_w

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rv_two_sided' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rv_two_sided

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rvRow_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rvRow_ge

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rvRow_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rvRow_le

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rv_g_succ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rv_g_succ

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rv_g_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rv_g_zero

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rvsum_cw' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rvsum_cw

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rv_u_le0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rv_u_le0

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rv_lower_core' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rv_lower_core

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rv_upper' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rv_upper

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rv_E_eqv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rv_E_eqv

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rv_c2_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rv_c2_le

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rv_comb_abs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rv_comb_abs

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rv_S1_core' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rv_S1_core

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rv_Eh_small' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rv_Eh_small

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rv_small_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rv_small_mul

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rv_S1_int' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rv_S1_int
