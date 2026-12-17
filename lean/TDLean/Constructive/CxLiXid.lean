/-
  TDLean.Constructive.CxLiXid -- **W1053: ξ′/ξ near s = 1 as a power series with explicit remainders**
  (move 14, L4 step 2(a,b)).

  * `Cx.lxdE`: the sequence `e` defined by `e_m = 2((m+1)a_{m+1} − Σ_{i<m} e_i a_{m−i})` (`a = Cx.xiA`,
    `a₀ = 1/2`), so that **`Cx.lxd_conv`**: `Σ_{i≤m} e_i a_{m−i} = (m+1)a_{m+1}` (`ξ′ = (ξ′/ξ)·ξ` coefficientwise),
    and **`Cx.lxd_li`**: `Σ_{m≤n} C(n+1,m+1) e_m = λ_{n+1}` (`Cx.li_match`, W1052).
  * **`Cx.lxd_bd`**: `|e_m| ≤ 2A(2A+1)^m` if `(i+1)|a_{i+1}| ≤ A` (true for some `A`, `Cx.lxd_hA`).
  * **`Cx.lxd_xs`**: `‖ξ(1+u) − Σ_{j<K} a_j u^j‖ ≤ C_U·2^{−K}` for every `K` on `‖u‖ ≤ U` (from `Cx.li_xi_ser`).
  * **`Cx.lxd_xid`**: the derivative: `‖Xid(w) − H′_N(w)‖ ≤ 8/(KK+1)` near `w = 1/2` when `(KK+1)·C_6·2^{−N} ≤ 1`
    (Cauchy's estimate `Cx.model_deriv_err` on the model error, `H_N(w) = Σ_{j<N} a_j (2w−1)^j`), and
    `Cx.lxd_H'_D`: `H′_{N+1}(w) = 2·Σ_{j<N} (j+1)a_{j+1}u^j`.
  * `Cx.lxd_prod`, **`Cx.lxd_rem`**: `‖ξ(1+u)·Σ_{l<N} e_l u^l − Σ_{j<N}(j+1)a_{j+1}u^j‖ ≤ 4A·C·2^{−N}` on
    `‖u‖ ≤ 1/(4(2A+1))` (no reciprocal series: `Cx.lz_prod` + the recursion).
  * **`Cx.lxd_near`**, **`Cx.lxd_hconv`**: with `F = Cx.wF Xi Xid (E′+1)` (`= Xid/Xi` near `1/2`, `|Xi| ≥ 1/4`
    by `Cx.xi_near_hf`) and `f_j = 2^{j+1}e_j` (`Cx.lxdF`): for every `k`, `n` there is `N > k` with
    `‖F(w) − Σ_{j<N} f_j (w − 1/2)^j‖ ≤ 1/(n+1)` on `‖w − 1/2‖ ≤ 1/(Eb+1)` — the hypothesis `hconv` of
    `Cx.ro_resid` (W1051).

  RH is open; nothing here bears on it. Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxLiMatch
import TDLean.Constructive.CxLiRes
import TDLean.Constructive.CxZeroModel
import TDLean.Constructive.CxWeilRHMain
import TDLean.Constructive.CxWindF
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## The sequence `e` -/

/-- One step: `e_m` from `e_0, …, e_{m−1}`. -/
def lxdStep (f : Nat → R) (m : Nat) : R :=
  R.ofQ (mq 2) * (R.ofQ (mq (m + 1)) * xiA (m + 1) + -liSum (fun i => f i * xiA (m - i)) m)

/-- The table `e_0, …, e_n`. -/
def lxdV : Nat → Nat → R
  | 0 => fun _ => lxdStep (fun _ => R.ofQ 0) 0
  | n + 1 => fun i => if i = n + 1 then lxdStep (lxdV n) (n + 1) else lxdV n i

/-- **The Taylor coefficients of `ξ′/ξ` at `s = 1`** (defined by the recursion `ξ′ = (ξ′/ξ)·ξ`). -/
def lxdE (n : Nat) : R := lxdV n n

theorem lxdV_eq : ∀ n i, i ≤ n → lxdV n i = lxdE i
  | 0, i, h => by rw [Nat.le_zero.mp h]; rfl
  | n + 1, i, h => by
    by_cases hi : i = n + 1
    · rw [hi]; rfl
    · show (if i = n + 1 then _ else lxdV n i) = lxdE i
      rw [if_neg hi]; exact lxdV_eq n i (by omega)

theorem lxd_sum_congr {f g : Nat → R} : ∀ n, (∀ i, i < n → f i = g i) → liSum f n = liSum g n
  | 0, _ => rfl
  | n + 1, h => by
    show liSum f n + f n = liSum g n + g n
    rw [lxd_sum_congr n (fun i hi => h i (by omega)), h n (by omega)]

theorem lxdE_step : ∀ m, lxdE m = lxdStep lxdE m
  | 0 => rfl
  | n + 1 => by
    show (if n + 1 = n + 1 then lxdStep (lxdV n) (n + 1) else _) = _
    rw [if_pos rfl]
    unfold lxdStep
    rw [lxd_sum_congr (n + 1) (fun i hi => by rw [lxdV_eq n i (by omega)])]

theorem lxd_conv_alg (S P : R) :
    R.Eqv (S + R.ofQ (mq 2) * (P + -S) * R.ofQ (invSucc 1)) P :=
  RE.eqv [S, P] (e1 := .add (.var 0) (.mul (.mul (.const (mq 2)) (.add (.var 1) (.neg (.var 0))))
    (.const (invSucc 1)))) (e2 := .var 1) fun v => by qrc

/-- **`Σ_{i≤m} e_i a_{m−i} = (m+1) a_{m+1}`**, i.e. `ξ′ = (ξ′/ξ)·ξ` coefficientwise. -/
theorem lxd_conv (m : Nat) : R.Eqv (conv lxdE xiA m) (R.ofQ (mq (m + 1)) * xiA (m + 1)) := by
  show R.Eqv (liSum (fun i => lxdE i * xiA (m - i)) m + lxdE m * xiA (m - m)) _
  rw [Nat.sub_self, lxdE_step m]
  exact lxd_conv_alg _ _

/-- **Li's coefficients from `e`**: `Σ_{m≤n} C(n+1,m+1)·e_m = λ_{n+1}`. -/
theorem lxd_li (n : Nat) :
    R.Eqv (liSum (fun m => R.ofQ (mq (bin (n + 1) (m + 1))) * lxdE m) (n + 1)) (liL (n + 1)) :=
  li_match lxdE lxd_conv n

/-! ## The crude bound -/

/-- `Σ_{i<n} g i` in `Nat`. -/
def lxdNs (g : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => lxdNs g n + g n

theorem lxd_liSum_mq (g : Nat → Nat) : ∀ n, R.Eqv (liSum (fun i => R.ofQ (mq (g i))) n) (R.ofQ (mq (lxdNs g n)))
  | 0 => R.eqv_refl _
  | n + 1 => R.eqv_trans (R.add_respects (lxd_liSum_mq g n) (R.eqv_refl _)) (mq_add_eqv _ _)

theorem lxd_geo (A : Nat) : ∀ m, A + lxdNs (fun i => 2 * A * (2 * A + 1) ^ i * A) m = A * (2 * A + 1) ^ m
  | 0 => by simp [lxdNs]
  | m + 1 => by
    show A + (lxdNs (fun i => 2 * A * (2 * A + 1) ^ i * A) m + 2 * A * (2 * A + 1) ^ m * A) = _
    rw [← Nat.add_assoc, lxd_geo A m, Nat.pow_succ]; iring

theorem lxd_hA1 {A : Nat} (hA : ∀ i, R.Le (R.ofQ (mq (i + 1)) * R.abs (xiA (i + 1))) (R.ofQ (mq A))) (i : Nat) :
    R.Le (R.abs (xiA (i + 1))) (R.ofQ (mq A)) := by
  refine R.le_trans ?_ (hA i)
  refine R.le_trans (R.le_of_eqv (R.eqv_symm (RE.eqv [R.abs (xiA (i + 1))] (e1 := .mul (.const 1) (.var 0))
    (e2 := .var 0) fun v => by qrc))) (R.mul_le_mul_nonneg (R.ofQ_le ?_) (R.abs_nonneg _))
  unfold Q.Le mq ofInt; simp only [show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; omega

theorem lxd_abs2 (X : R) : R.Eqv (R.abs (R.ofQ (mq 2) * X)) (R.ofQ (mq 2) * R.abs X) :=
  R.eqv_trans (R.abs_mul_eqv _ _) (R.mul_respects (R.abs_of_nonneg (R.ofQ_le (ofInt_nonneg _))) (R.eqv_refl _))

theorem lxd_abs_sub (P S : R) : R.Le (R.abs (P + -S)) (R.abs P + R.abs S) :=
  R.le_trans (R.abs_add_le _ _) (R.add_le_add (R.le_refl _) (R.le_of_eqv (R.abs_neg_eqv S)))

theorem lxd_bd_step {A : Nat} (hA : ∀ i, R.Le (R.ofQ (mq (i + 1)) * R.abs (xiA (i + 1))) (R.ofQ (mq A)))
    (m : Nat) (ih : ∀ i, i < m → R.Le (R.abs (lxdE i)) (R.ofQ (mq (2 * A * (2 * A + 1) ^ i)))) :
    R.Le (R.abs (lxdE m)) (R.ofQ (mq (2 * A * (2 * A + 1) ^ m))) := by
  rw [lxdE_step m]
  unfold lxdStep
  refine R.le_of_eqv_of_le (lxd_abs2 _) ?_
  have hP : R.Le (R.abs (R.ofQ (mq (m + 1)) * xiA (m + 1))) (R.ofQ (mq A)) :=
    R.le_of_eqv_of_le (R.eqv_trans (R.abs_mul_eqv _ _) (R.mul_respects
      (R.abs_of_nonneg (R.ofQ_le (ofInt_nonneg _))) (R.eqv_refl _))) (hA m)
  have hS : R.Le (R.abs (liSum (fun i => lxdE i * xiA (m - i)) m))
      (R.ofQ (mq (lxdNs (fun i => 2 * A * (2 * A + 1) ^ i * A) m))) := by
    refine R.le_trans (lv_sum_le m (g := fun i => R.ofQ (mq (2 * A * (2 * A + 1) ^ i * A))) (fun i hi => ?_))
      (R.le_of_eqv (lxd_liSum_mq _ m))
    refine R.le_of_eqv_of_le (R.abs_mul_eqv _ _) (R.le_of_le_of_eqv (rmul_le2 (ih i hi) ?_
      (R.ofQ_le (ofInt_nonneg _)) (R.abs_nonneg _)) (lq_mul_eqv _ _))
    have e : m - i = (m - i - 1) + 1 := by omega
    rw [e]; exact lxd_hA1 hA _
  refine R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _) (R.le_trans (lxd_abs_sub _ _)
    (R.add_le_add hP hS))) (R.le_of_eqv ?_)
  refine R.eqv_trans (R.mul_respects (R.eqv_refl _) (mq_add_eqv _ _)) (R.eqv_trans (lq_mul_eqv _ _) ?_)
  rw [lxd_geo A m, show 2 * (A * (2 * A + 1) ^ m) = 2 * A * (2 * A + 1) ^ m by iring]
  exact R.eqv_refl _

/-- **`|e_m| ≤ 2A(2A+1)^m`** from `(i+1)|a_{i+1}| ≤ A`. -/
theorem lxd_bd {A : Nat} (hA : ∀ i, R.Le (R.ofQ (mq (i + 1)) * R.abs (xiA (i + 1))) (R.ofQ (mq A))) :
    ∀ m, R.Le (R.abs (lxdE m)) (R.ofQ (mq (2 * A * (2 * A + 1) ^ m))) := by
  have key : ∀ n, ∀ m, m < n → R.Le (R.abs (lxdE m)) (R.ofQ (mq (2 * A * (2 * A + 1) ^ m))) := by
    intro n
    induction n with
    | zero => intro m hm; exact absurd hm (by omega)
    | succ n ih => intro m hm; exact lxd_bd_step hA m (fun i hi => ih i (by omega))
  exact fun m => key (m + 1) m (by omega)

theorem lxd_pq0 : ∀ k, Q.Eqv (liPq (lcB 0) k * mq (2 ^ k)) 1
  | 0 => by decide
  | k + 1 => by
    have ih := lxd_pq0 k
    show Q.Eqv (liPq (lcB 0) k * lcB 0 * mq (2 ^ (k + 1))) 1
    generalize liPq (lcB 0) k = P at *
    rw [Nat.pow_succ]
    generalize 2 ^ k = T at *
    unfold Q.Eqv at *
    simp only [mul_num, mul_den, mq, ofInt, invSucc, lcB, show (1 : Q).num = 1 from rfl,
      show (1 : Q).den = 1 from rfl] at *
    push_cast at *
    rw [show P.num * 1 * (↑T * 2) * 1 = (P.num * ↑T * 1) * 2 by iring, ih]; iring

theorem lxd_hAq (G k : Nat) (P : Q) (h : Q.Eqv (P * mq k) 1) :
    Q.Eqv (mq k * (mq (4 * G) * mq (4 * (0 + 1) * (0 + 1)) * P)) (mq (4 * G * (4 * (0 + 1) * (0 + 1)))) := by
  unfold Q.Eqv at *
  simp only [mul_num, mul_den, mq, ofInt, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl] at *
  push_cast at *
  rw [show (↑k : Int) * (4 * ↑G * 4 * P.num) * 1 = (P.num * ↑k * 1) * (4 * ↑G * 4) by iring, h]
  iring

/-- The hypothesis of `Cx.lxd_bd` holds. -/
theorem lxd_hA : ∃ A, ∀ i, R.Le (R.ofQ (mq (i + 1)) * R.abs (xiA (i + 1))) (R.ofQ (mq A)) := by
  refine ⟨4 * (gvK (cxM hf) (0 + 1) + gvK (cxM (ofR (R.ofQ 0))) (0 + 1)) * (4 * (0 + 1) * (0 + 1)), fun i => ?_⟩
  have h1 := lc_xiA_bd 0 i
  have hLP : Q.Le 0 (lcA 0 * liPq (lcB 0) (i + 1)) := Q.mul_nonneg (lc_A_nonneg 0) (ls_pq_nonneg (lc_B_nonneg 0) _)
  refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) h1) ?_
  refine R.le_trans (R.mul_le_mul_nonneg (R.ofQ_le (mq_le_of (Nat.le_of_lt (Nat.lt_two_pow_self))))
    (R.ofQ_le hLP)) ?_
  refine R.le_of_eqv (R.eqv_trans (R.eqv_symm (ofQ_mul2 _ _)) (R.ofQ_eqv ?_))
  exact lxd_hAq _ _ _ (lxd_pq0 (i + 1))

/-! ## The series of `ξ` at `s = 1` for every truncation -/

theorem liSum_nonneg_norm (f : Nat → Cx) : ∀ M, R.Le (R.ofQ 0) (liSum (fun j => norm (f j)) M)
  | 0 => R.le_refl _
  | M + 1 => R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .add (.const 0) (.const 0))
      fun v => by simp only [RE.ev]; decide)) (R.add_le_add (liSum_nonneg_norm f M) (norm_nonneg _))

theorem lxd_esum_diff (f : Nat → Cx) (K : Nat) : ∀ M, K ≤ M →
    R.Le (norm (esum f M + -esum f K)) (liSum (fun j => norm (f j)) M)
  | 0, h => by
    rw [Nat.le_zero.mp h]
    exact R.le_of_eqv (norm_zero_eqv (CE.eqv [esum f 0] (e1 := .add (.var 0) (.neg (.var 0))) (e2 := .const 0)
      (fun v => by cering) (fun v => by cering)))
  | M + 1, h => by
    by_cases hK : K = M + 1
    · rw [hK]
      exact R.le_trans (R.le_of_eqv (norm_zero_eqv (CE.eqv [esum f (M + 1)] (e1 := .add (.var 0) (.neg (.var 0)))
        (e2 := .const 0) (fun v => by cering) (fun v => by cering)))) (liSum_nonneg_norm _ (M + 1))
    · have ih := lxd_esum_diff f K M (by omega)
      show R.Le (norm (esum f M + f M + -esum f K)) (liSum (fun j => norm (f j)) M + norm (f M))
      refine R.le_trans (R.le_of_eqv (norm_respects (CE.eqv [esum f M, f M, esum f K]
        (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 2))) (e2 := .add (.add (.var 0) (.neg (.var 2))) (.var 1))
        (fun v => by cering) (fun v => by cering)))) (R.le_trans (norm_add_le _ _) (R.add_le_add ih (R.le_refl _)))

/-- `|a_j| ≤ A + 1` for every `j`. -/
theorem lxd_a_bd {A : Nat} (hA : ∀ i, R.Le (R.abs (xiA (i + 1))) (R.ofQ (mq A))) :
    ∀ j, R.Le (R.abs (xiA j)) (R.ofQ (mq (A + 1)))
  | 0 => R.le_of_eqv_of_le (R.abs_of_nonneg (R.ofQ_le (invSucc_nonneg 1)))
      (R.ofQ_le (by unfold Q.Le mq ofInt invSucc; simp only; push_cast; omega))
  | j + 1 => R.le_trans (hA j) (mq_cast_le (Nat.le_succ A))

theorem lxd_term_bd {A : Nat} (hA : ∀ i, R.Le (R.abs (xiA (i + 1))) (R.ofQ (mq A))) {u : Cx} {U : Nat}
    (hU : R.Le (norm u) (R.ofQ (mq U))) (j : Nat) :
    R.Le (norm (ofR (xiA j) * pow u j)) (R.ofQ (mq ((A + 1) * U ^ j))) :=
  bd_mul (R.le_of_eqv_of_le (norm_ofR _) (lxd_a_bd hA j)) (pow_DB hU j)

/-- The constant of `Cx.lxd_xs`. -/
abbrev lxdC (U A : Nat) : Q := mq 4 * lxC U + mq (4 * lxdNs (fun j => (A + 1) * U ^ j) 3)

theorem lxd_big (X Y P : Q) (hY : Q.Le 0 Y) (hP : Q.Le 0 P) :
    R.Le (R.ofQ (X * P)) (R.ofQ ((mq 4 * X + Y) * (P * invSucc 1 * invSucc 1))) :=
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (X * P)) (e2 := .add (.const (X * P)) (.const 0))
    fun v => by qrc)) (R.le_of_le_of_eqv (R.add_le_add (R.le_refl _) (R.ofQ_le (Q.mul_nonneg hY
      (Q.mul_nonneg (Q.mul_nonneg hP (invSucc_nonneg 1)) (invSucc_nonneg 1)))))
    (RE.eqv [] (e1 := .add (.const (X * P)) (.const (Y * (P * invSucc 1 * invSucc 1))))
      (e2 := .const ((mq 4 * X + Y) * (P * invSucc 1 * invSucc 1))) fun v => by qrc))

theorem lxd_small (X Y c : Q) (hX : Q.Le 0 X) (hY : Q.Le 0 Y) (hc : Q.Le (invSucc 3) c) :
    R.Le (R.ofQ (X * invSucc 1) + R.ofQ Y) (R.ofQ ((mq 4 * X + mq 4 * Y) * c)) := by
  refine R.le_trans ?_ (R.ofQ_le (Q.mul_le_mul_left' (Q.add_nonneg (Q.mul_nonneg (ofInt_nonneg _) hX)
    (Q.mul_nonneg (ofInt_nonneg _) hY)) hc))
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (X * invSucc 1)) (.const Y))
    (e2 := .add (.add (.const (X * invSucc 1)) (.const Y)) (.const 0)) fun v => by qrc))
    (R.le_of_le_of_eqv (R.add_le_add (R.le_refl _) (R.ofQ_le (Q.mul_nonneg hX (invSucc_nonneg 1)))) ?_)
  exact RE.eqv [] (e1 := .add (.add (.const (X * invSucc 1)) (.const Y)) (.const (X * invSucc 1)))
    (e2 := .const ((mq 4 * X + mq 4 * Y) * invSucc 3)) fun v => by qrc

/-- **`ξ(1 + u) = Σ_{j<K} a_j u^j + O(2^{−K})` for every `K`** (on `‖u‖ ≤ U`). -/
theorem lxd_xs {A : Nat} (hA : ∀ i, R.Le (R.abs (xiA (i + 1))) (R.ofQ (mq A))) (u : Cx) {U : Nat}
    (hU : R.Le (norm u) (R.ofQ (mq U))) (K : Nat) :
    R.Le (norm (Xi (hf + lxP u) + -esum (fun j => ofR (xiA j) * pow u j) K))
      (R.ofQ (lxdC U A * liPq (invSucc 1) K)) := by
  have hX : Q.Le 0 (lxC U) := ofInt_nonneg _
  have hY : Q.Le 0 (mq (4 * lxdNs (fun j => (A + 1) * U ^ j) 3)) := ofInt_nonneg _
  have big : ∀ M, R.Le (norm (Xi (hf + lxP u) + -esum (fun j => ofR (xiA j) * pow u j) (M + 3)))
      (R.ofQ (lxC U * liPq (invSucc 1) (M + 1))) := fun M =>
    R.le_of_eqv_of_le (norm_respects (add_respects (eqv_refl _) (neg_respects (eqv_symm (dsum_esum _ (M + 2))))))
      (li_xi_ser u hU M)
  by_cases hK : 3 ≤ K
  · obtain ⟨M, rfl⟩ : ∃ M, K = M + 3 := ⟨K - 3, by omega⟩
    exact R.le_trans (big M) (lxd_big _ _ _ hY (ls_pq_nonneg (invSucc_nonneg 1) _))
  · have hd := lxd_esum_diff (fun j => ofR (xiA j) * pow u j) K 3 (by omega)
    have hs : R.Le (liSum (fun j => norm (ofR (xiA j) * pow u j)) 3)
        (R.ofQ (mq (lxdNs (fun j => (A + 1) * U ^ j) 3))) :=
      R.le_trans (liSum_le_of 3 (fun j _ => lxd_term_bd hA hU j)) (R.le_of_eqv (lxd_liSum_mq _ 3))
    have hc : Q.Le (invSucc 3) (liPq (invSucc 1) K) := by
      rcases (by omega : K = 0 ∨ K = 1 ∨ K = 2) with h | h | h <;> subst h <;> decide
    refine R.le_trans (R.le_of_eqv (norm_respects (CE.eqv [Xi (hf + lxP u),
      esum (fun j => ofR (xiA j) * pow u j) 3, esum (fun j => ofR (xiA j) * pow u j) K]
      (e1 := .add (.var 0) (.neg (.var 2))) (e2 := .add (.add (.var 0) (.neg (.var 1))) (.add (.var 1) (.neg (.var 2))))
      (fun v => by cering) (fun v => by cering)))) (R.le_trans (norm_add_le _ _) ?_)
    refine R.le_trans (R.add_le_add (big 0) (R.le_trans hd hs)) ?_
    have e := lxd_small (lxC U) (mq (lxdNs (fun j => (A + 1) * U ^ j) 3)) _ hX (ofInt_nonneg _) hc
    refine R.le_trans (R.le_of_eqv ?_) (R.le_of_le_of_eqv e (R.ofQ_eqv ?_))
    · exact R.add_respects (R.ofQ_eqv (by unfold Q.Eqv; simp only [mul_num, mul_den, liPq,
        show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring)) (R.eqv_refl _)
    · unfold lxdC Q.Eqv; simp only [mul_num, mul_den, add_num, add_den, mq, ofInt]; push_cast; iring


/-! ## The series of `ξ′` at `s = 1` (Cauchy's estimate) -/

/-- `u = 2(w − 1/2)`, i.e. `s − 1` for `s = 2w`. -/
abbrev lxdU (w : Cx) : Cx := ofR (R.ofQ (mq 2)) * (w + -hf)

/-- The derivative of `u^j` in `w`. -/
def lxdDp (w : Cx) : Nat → Cx
  | 0 => ofR (R.ofQ 0)
  | j + 1 => (ofR (R.ofQ (mq (j + 1))) * pow (lxdU w) j) * ofR (R.ofQ (mq 2))

/-- The model `Σ_{j<N} a_j u^j` of `Xi`. -/
abbrev lxdH (N : Nat) (w : Cx) : Cx := esum (fun j => ofR (xiA j) * pow (lxdU w) j) N

/-- Its derivative in `w`. -/
abbrev lxdH' (N : Nat) (w : Cx) : Cx := esum (fun j => ofR (xiA j) * lxdDp w j) N

theorem lxdU_resp {a b : Cx} (h : Eqv a b) : Eqv (lxdU a) (lxdU b) :=
  mul_respects (eqv_refl _) (add_respects h (eqv_refl _))

theorem lxdDp_resp {a b : Cx} (h : Eqv a b) : ∀ j, Eqv (lxdDp a j) (lxdDp b j)
  | 0 => eqv_refl _
  | j + 1 => mul_respects (mul_respects (eqv_refl _) (pow_respects (lxdU_resp h) j)) (eqv_refl _)

theorem lxdH_resp (N : Nat) {a b : Cx} (h : Eqv a b) : Eqv (lxdH N a) (lxdH N b) :=
  lp_esum_congr N (fun j _ => mul_respects (eqv_refl _) (pow_respects (lxdU_resp h) j))

theorem lxdH'_resp (N : Nat) {a b : Cx} (h : Eqv a b) : Eqv (lxdH' N a) (lxdH' N b) :=
  lp_esum_congr N (fun j _ => mul_respects (eqv_refl _) (lxdDp_resp h j))

theorem lxd_db4 {z : Cx} (hz : DB hf 0 z) : R.Le (norm (z + -hf)) (R.ofQ (mq 4)) :=
  R.le_of_le_of_eqv hz (R.ofQ_eqv (by decide))

theorem lxdU_db {z : Cx} (hz : DB hf 0 z) : DBall 8 (lxdU z) :=
  ro_bd_big (bd_mul (Kn_bd 2) (lxd_db4 hz)) (by decide)

theorem lxdU_der : ∃ ω, HasDerivOnD (DB hf 0) (fun z _ => lxdU z) (fun _ _ => ofR (R.ofQ (mq 2))) ω :=
  ⟨_, hasDerivOnD_congrG (cmulD (addD (id_hasDerivOnD _) (const_hasDerivOnD _ (-hf))) (ofR (R.ofQ (mq 2)))
    (Kn_bd 2)) (fun _ _ => eqv_trans (mul_respects (eqv_refl _) ro_c10) (ro_mul1 _))⟩

theorem lxd_term_der (j : Nat) : ∃ ω B B', HasDerivOnD (DB hf 0) (fun z _ => ofR (xiA j) * pow (lxdU z) j)
    (fun z _ => ofR (xiA j) * lxdDp z j) ω ∧ (∀ z, DB hf 0 z → R.Le (norm (ofR (xiA j) * pow (lxdU z) j)) (R.ofQ (mq B)))
    ∧ (∀ z, DB hf 0 z → R.Le (norm (ofR (xiA j) * lxdDp z j)) (R.ofQ (mq B'))) := by
  match j with
  | 0 =>
    exact ⟨_, _, 0, cmulD (const_hasDerivOnD _ (ofR (R.ofQ 1))) (ofR (xiA 0)) (norm_le_cxM _),
      fun z _ => bd_mul (norm_le_cxM _) norm_ofR_one', fun z _ => R.le_of_eqv_of_le (norm_zero_eqv
        (CE.eqv [ofR (xiA 0)] (e1 := .mul (.var 0) (.const 0)) (e2 := .const 0) (fun v => by cering)
          (fun v => by cering))) (R.ofQ_le (ofInt_nonneg 0))⟩
  | k + 1 =>
    obtain ⟨ωp, hp⟩ := pow_hasDB 8 k
    obtain ⟨ωu, hu⟩ := lxdU_der
    have hc := compD (E := DBall 8) dball_respects hp (fun e => pow_respects e _) hu
      (fun z hz => lxdU_db hz) (B := (k + 1) * 8 ^ k + 2)
      (fun z hz => ro_bd_big (bd_mul (norm_ofQ_le (k + 1)) (pow_DB (lxdU_db hz) k)) (Nat.le_add_right _ _))
      (fun z hz => ro_bd_big (Kn_bd 2) (Nat.le_add_left _ _))
    refine ⟨_, _, _, cmulD hc (ofR (xiA (k + 1))) (norm_le_cxM _), fun z hz => bd_mul (norm_le_cxM _)
      (pow_DB (lxdU_db hz) (k + 1)), fun z hz => bd_mul (norm_le_cxM _)
        (bd_mul (bd_mul (norm_ofQ_le (k + 1)) (pow_DB (lxdU_db hz) k)) (Kn_bd 2))⟩

theorem lxd_H_der : ∀ N, ∃ ω B B', HasDerivOnD (DB hf 0) (fun z _ => lxdH N z) (fun z _ => lxdH' N z) ω ∧
    (∀ z, DB hf 0 z → R.Le (norm (lxdH N z)) (R.ofQ (mq B))) ∧
    (∀ z, DB hf 0 z → R.Le (norm (lxdH' N z)) (R.ofQ (mq B')))
  | 0 => ⟨_, 0, 0, const_hasDerivOnD _ (ofR (R.ofQ 0)),
      fun z _ => R.le_of_eqv_of_le (norm_zero_eqv (eqv_refl _)) (R.ofQ_le (ofInt_nonneg 0)),
      fun z _ => R.le_of_eqv_of_le (norm_zero_eqv (eqv_refl _)) (R.ofQ_le (ofInt_nonneg 0))⟩
  | N + 1 => by
    obtain ⟨ω1, B1, B1', h1, b1, b1'⟩ := lxd_H_der N
    obtain ⟨ω2, B2, B2', h2, b2, b2'⟩ := lxd_term_der N
    exact ⟨_, B1 + B2, B1' + B2', addD h1 h2,
      fun z hz => R.le_trans (norm_add_le _ _) (R.le_of_le_of_eqv (R.add_le_add (b1 z hz) (b2 z hz)) (mq_add_eqv _ _)),
      fun z hz => R.le_trans (norm_add_le _ _) (R.le_of_le_of_eqv (R.add_le_add (b1' z hz) (b2' z hz)) (mq_add_eqv _ _))⟩

theorem lxd_back (w : Cx) : Eqv (hf + lxP (lxdU w)) w :=
  CE.eqv [w] (e1 := .add (.const (invSucc 1)) (.mul (.const (invSucc 1)) (.mul (.const (mq 2))
    (.add (.var 0) (.neg (.const (invSucc 1))))))) (e2 := .var 0) (fun v => by cering) (fun v => by cering)

theorem lxd_ds6 {w : Cx} (hw : DS hf 0 w) : R.Le (norm (lxdU w)) (R.ofQ (mq 6)) :=
  ro_bd_big (bd_mul (Kn_bd 2) (R.le_of_le_of_eqv hw (R.ofQ_eqv (show Q.Eqv (mq 3 * rho 0) (mq 3) by decide))))
    (by decide)

/-- **The derivative of the model**: `(KK+1)·‖ξ′-model error‖ ≤ 8` near `w = 1/2`, as soon as
  `(KK+1)·C·2^{−N} ≤ 1` (Cauchy's estimate, `Cx.model_deriv_err`, on the model error of `Cx.lxd_xs`). -/
theorem lxd_xid {A : Nat} (hA : ∀ i, R.Le (R.abs (xiA (i + 1))) (R.ofQ (mq A))) {KK N : Nat}
    (hK : Q.Le (mq (KK + 1) * (lxdC 6 A * liPq (invSucc 1) N)) (mq 1)) {s : Cx}
    (hs : R.Le (norm (s + -hf)) (R.ofQ (invSucc 7))) :
    R.Le (R.ofQ (mq (KK + 1)) * norm (Xid s + -lxdH' N s)) (R.ofQ (mq (2 * (1 * 2)) * mq 2)) := by
  obtain ⟨ωH, BH, BH', hH, hBH, hBH'⟩ := lxd_H_der N
  have hsub : ∀ z, DB hf 0 z → Ball 5 z := fun z hz =>
    R.le_trans (R.le_of_eqv_of_le (norm_respects (CE.eqv [z] (e1 := .var 0)
      (e2 := .add (.add (.var 0) (.neg (.const (invSucc 1)))) (.const (invSucc 1))) (fun v => by cering)
        (fun v => by cering))) (norm_add_le _ _)) (R.le_trans (R.add_le_add (lxd_db4 hz)
          (R.le_of_eqv_of_le norm_hf_eq (R.ofQ_le (q := mq 1) (by decide)))) (R.le_of_eqv (mq_add_eqv 4 1)))
  have hG := hasDerivOnD_mono (D := Ball 5) (F := fun s _ => Xi s) (F' := fun s _ => Xid s) hsub (xiEnt.der 5)
  have herr : ∀ w, DS hf 0 w → R.Le (norm (Xi w + -lxdH N w)) (R.ofQ (lxdC 6 A * liPq (invSucc 1) N)) := fun w hw =>
    R.le_of_eqv_of_le (norm_respects (add_respects (Xi_respects (eqv_symm (lxd_back w))) (eqv_refl _)))
      (lxd_xs hA (lxdU w) (lxd_ds6 hw) N)
  exact model_deriv_err hG hH (fun h => Xi_respects h) (fun h => Xid_respects h) (lxdH_resp N) (lxdH'_resp N)
    (fun v hv => xiEnt.bF 5 v (hsub v hv)) (fun v hv => xiEnt.bF' 5 v (hsub v hv)) hBH hBH' herr hK
    (r := invSucc 3) (α := invSucc 2) (β := mq 2) (Q.le_refl _) (invSucc_nonneg _) (invSucc_nonneg _)
    (ofInt_nonneg _) (by decide) (by decide) hs (j := 7) (by decide)

theorem lxd_pq_main (c : Nat) : ∀ l, Q.Eqv (mq ((c + 1) ^ l) * liPq (invSucc 1 * invSucc 1 * invSucc c) l)
    (liPq (invSucc 1) l * liPq (invSucc 1) l)
  | 0 => by
    show Q.Eqv (mq 1 * 1) (1 * 1)
    decide
  | l + 1 => by
    have ih := lxd_pq_main c l
    show Q.Eqv (mq ((c + 1) ^ (l + 1)) * (liPq (invSucc 1 * invSucc 1 * invSucc c) l * (invSucc 1 * invSucc 1 * invSucc c)))
      (liPq (invSucc 1) l * invSucc 1 * (liPq (invSucc 1) l * invSucc 1))
    rw [Nat.pow_succ]
    generalize liPq (invSucc 1 * invSucc 1 * invSucc c) l = P at *
    generalize liPq (invSucc 1) l = H at *
    generalize (c + 1) ^ l = T at *
    unfold Q.Eqv at *
    simp only [mul_num, mul_den, mq, ofInt, invSucc] at *
    push_cast at *
    rw [show (↑T : Int) * (↑c + 1) * (P.num * 1) * (↑H.den * 2 * (↑H.den * 2)) =
      (↑T * P.num * (↑H.den * ↑H.den)) * (4 * (↑c + 1)) by iring, ih]; iring

theorem lxd_pq_add (q : Q) (a : Nat) : ∀ b, Q.Eqv (liPq q a * liPq q b) (liPq q (a + b))
  | 0 => by
    show Q.Eqv (liPq q a * 1) (liPq q a)
    generalize liPq q a = P
    unfold Q.Eqv; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring
  | b + 1 => by
    have ih := lxd_pq_add q a b
    show Q.Eqv (liPq q a * (liPq q b * q)) (liPq q (a + b) * q)
    generalize liPq q a = P at *
    generalize liPq q b = B at *
    generalize liPq q (a + b) = S at *
    unfold Q.Eqv at *
    simp only [mul_num, mul_den] at *
    push_cast at *
    rw [show P.num * (B.num * q.num) * (↑S.den * ↑q.den) = (P.num * B.num * ↑S.den) * (q.num * ↑q.den) by iring, ih]; iring

theorem lxd_geo_sum (c : Q) : ∀ N, R.Eqv (liSum (fun l => R.ofQ (c * liPq (invSucc 1) l)) N +
    R.ofQ (c * (mq 2 * liPq (invSucc 1) N))) (R.ofQ (c * mq 2))
  | 0 => RE.eqv [] (e1 := .add (.const 0) (.const (c * (mq 2 * 1)))) (e2 := .const (c * mq 2)) fun v => by qrc
  | N + 1 => by
    refine R.eqv_trans ?_ (lxd_geo_sum c N)
    show R.Eqv (liSum (fun l => R.ofQ (c * liPq (invSucc 1) l)) N + R.ofQ (c * liPq (invSucc 1) N) +
      R.ofQ (c * (mq 2 * (liPq (invSucc 1) N * invSucc 1)))) _
    generalize liSum (fun l => R.ofQ (c * liPq (invSucc 1) l)) N = S
    generalize liPq (invSucc 1) N = P
    exact RE.eqv [S] (e1 := .add (.add (.var 0) (.const (c * P))) (.const (c * (mq 2 * (P * invSucc 1)))))
      (e2 := .add (.var 0) (.const (c * (mq 2 * P)))) fun v => by qrc

/-! ## The product `ξ·Σ e_l u^l` against `ξ′` -/

/-- `Σ_{j<N} (j+1) a_{j+1} u^j`, the model of `ξ′(1+u)`. -/
abbrev lxdD (N : Nat) (u : Cx) : Cx := esum (fun j => ofR (R.ofQ (mq (j + 1)) * xiA (j + 1)) * pow u j) N

/-- `Σ_{l<N} e_l u^l`, the model of `ξ′/ξ(1+u)`. -/
abbrev lxdEs (N : Nat) (u : Cx) : Cx := esum (fun l => ofR (lxdE l) * pow u l) N

theorem lxd_esum_shift (f : Nat → Cx) : ∀ N, Eqv (esum f (N + 1)) (f 0 + esum (fun j => f (j + 1)) N)
  | 0 => CE.eqv [f 0] (e1 := .add (.const 0) (.var 0)) (e2 := .add (.var 0) (.const 0)) (fun v => by cering)
      (fun v => by cering)
  | N + 1 => by
    show Eqv (esum f (N + 1) + f (N + 1)) (f 0 + (esum (fun j => f (j + 1)) N + f (N + 1)))
    refine eqv_trans (add_respects (lxd_esum_shift f N) (eqv_refl _)) ?_
    exact CE.eqv [f 0, esum (fun j => f (j + 1)) N, f (N + 1)] (e1 := .add (.add (.var 0) (.var 1)) (.var 2))
      (e2 := .add (.var 0) (.add (.var 1) (.var 2))) (fun v => by cering) (fun v => by cering)

/-- **`H′_{N+1}(w) = 2·D_N(u)`**. -/
theorem lxd_H'_D (N : Nat) (s : Cx) : Eqv (lxdH' (N + 1) s) (ofR (R.ofQ (mq 2)) * lxdD N (lxdU s)) := by
  refine eqv_trans (lxd_esum_shift _ N) ?_
  refine eqv_trans (add_respects (CE.eqv [ofR (xiA 0)] (e1 := .mul (.var 0) (.const 0)) (e2 := .const 0)
    (fun v => by cering) (fun v => by cering)) (eqv_refl _)) ?_
  refine eqv_trans (CE.eqv [esum (fun j => ofR (xiA (j + 1)) * lxdDp s (j + 1)) N] (e1 := .add (.const 0) (.var 0))
    (e2 := .var 0) (fun v => by cering) (fun v => by cering)) ?_
  refine eqv_trans (lp_esum_congr N (fun j _ => ?_)) (lp_esum_mul _ _ N)
  show Eqv (ofR (xiA (j + 1)) * ((ofR (R.ofQ (mq (j + 1))) * pow (lxdU s) j) * ofR (R.ofQ (mq 2)))) _
  refine eqv_trans ?_ (mul_respects (eqv_refl _) (mul_respects (eqv_symm (ofR_mul' _ _)) (eqv_refl _)))
  exact CE.eqv [ofR (xiA (j + 1)), pow (lxdU s) j] (e1 := .mul (.var 0) (.mul (.mul (.const (mq (j + 1))) (.var 1))
    (.const (mq 2)))) (e2 := .mul (.const (mq 2)) (.mul (.mul (.const (mq (j + 1))) (.var 0)) (.var 1)))
    (fun v => by cering) (fun v => by cering)

theorem lxd_dist (X : Cx) (T P : Nat → Cx) : ∀ N,
    Eqv (esum (fun l => T l * (X + -P l)) N) (X * esum T N + -esum (fun l => T l * P l) N)
  | 0 => CE.eqv [X] (e1 := .const 0) (e2 := .add (.mul (.var 0) (.const 0)) (.neg (.const 0)))
      (fun v => by cering) (fun v => by cering)
  | N + 1 => by
    show Eqv (esum (fun l => T l * (X + -P l)) N + T N * (X + -P N))
      (X * (esum T N + T N) + -(esum (fun l => T l * P l) N + T N * P N))
    refine eqv_trans (add_respects (lxd_dist X T P N) (eqv_refl _)) ?_
    exact CE.eqv [X, esum T N, esum (fun l => T l * P l) N, T N, P N]
      (e1 := .add (.add (.mul (.var 0) (.var 1)) (.neg (.var 2))) (.mul (.var 3) (.add (.var 0) (.neg (.var 4)))))
      (e2 := .add (.mul (.var 0) (.add (.var 1) (.var 3))) (.neg (.add (.var 2) (.mul (.var 3) (.var 4)))))
      (fun v => by cering) (fun v => by cering)

/-- **`X·E_N − D_N = Σ_{l<N} e_l u^l (X − A_{N−l})`** (`A_K = Σ_{j<K} a_j u^j`), from `Cx.lz_prod` and
  `Cx.lxd_conv`. -/
theorem lxd_prod (X u : Cx) (N : Nat) : Eqv (X * lxdEs N u + -lxdD N u)
    (esum (fun l => (ofR (lxdE l) * pow u l) * (X + -esum (fun j => ofR (xiA j) * pow u j) (N - l))) N) := by
  refine eqv_symm (eqv_trans (lxd_dist X _ _ N) (add_respects (eqv_refl _) (neg_respects ?_)))
  match N with
  | 0 => exact eqv_refl _
  | m + 1 =>
    exact eqv_trans (lz_prod u lxdE xiA m) (lp_esum_congr (m + 1) (fun k _ =>
      mul_respects (ofR_respects (lxd_conv k)) (eqv_refl _)))

theorem lxd_pow_le {u : Cx} {ρ : Q} (hρ : Q.Le 0 ρ) (hu : R.Le (norm u) (R.ofQ ρ)) :
    ∀ l, R.Le (norm (pow u l)) (R.ofQ (liPq ρ l))
  | 0 => R.le_of_eqv norm_ofR_one
  | l + 1 => R.le_trans (norm_mul_le _ _) (R.le_of_le_of_eqv (rmul_le2 (lxd_pow_le hρ hu l) hu
      (R.ofQ_le (ls_pq_nonneg hρ l)) (norm_nonneg _)) (R.eqv_symm (ofQ_mul2 _ _)))

abbrev lxdRho (A : Nat) : Q := invSucc 1 * invSucc 1 * invSucc (2 * A)

theorem lxd_rho_nonneg (A : Nat) : Q.Le 0 (lxdRho A) :=
  Q.mul_nonneg (Q.mul_nonneg (invSucc_nonneg 1) (invSucc_nonneg 1)) (invSucc_nonneg _)

/-- The term bound: `|e_l|·‖u‖^l·C 2^{−(N−l)} ≤ 2A·C·2^{−N}·2^{−l}`. -/
theorem lxd_term_le {A : Nat} (hA : ∀ i, R.Le (R.ofQ (mq (i + 1)) * R.abs (xiA (i + 1))) (R.ofQ (mq A)))
    {u : Cx} (hu : R.Le (norm u) (R.ofQ (lxdRho A))) {C : Q} {N l : Nat} (hl : l ≤ N) {Y : Cx}
    (hY : R.Le (norm Y) (R.ofQ (C * liPq (invSucc 1) (N - l)))) :
    R.Le (norm ((ofR (lxdE l) * pow u l) * Y))
      (R.ofQ (mq (2 * A) * C * liPq (invSucc 1) N * liPq (invSucc 1) l)) := by
  have hT : R.Le (norm (ofR (lxdE l) * pow u l)) (R.ofQ (mq (2 * A * (2 * A + 1) ^ l) * liPq (lxdRho A) l)) :=
    R.le_of_eqv_of_le (norm_ofR_mul _ _) (R.le_of_le_of_eqv (rmul_le2 (lxd_bd hA l)
      (lxd_pow_le (lxd_rho_nonneg A) hu l) (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _)) (R.eqv_symm (ofQ_mul2 _ _)))
  refine R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 hT hY (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _)
    (ls_pq_nonneg (lxd_rho_nonneg A) _))) (norm_nonneg _)) (R.le_of_eqv ?_))
  refine R.eqv_trans (R.eqv_symm (ofQ_mul2 _ _)) ?_
  have e1 := lxd_pq_main (2 * A) l
  have e2 := lxd_pq_add (invSucc 1) l (N - l)
  rw [show l + (N - l) = N by omega] at e2
  rw [show mq (2 * A * (2 * A + 1) ^ l) = mq (2 * A) * mq ((2 * A + 1) ^ l) by
    unfold mq ofInt; push_cast; rfl]
  generalize mq (2 * A) = a at *
  generalize mq ((2 * A + 1) ^ l) = G at *
  generalize liPq (lxdRho A) l = P at *
  generalize liPq (invSucc 1) l = H at *
  generalize liPq (invSucc 1) (N - l) = K at *
  generalize liPq (invSucc 1) N = S at *
  have E1 : R.Eqv (R.ofQ G * R.ofQ P) (R.ofQ H * R.ofQ H) :=
    R.eqv_trans (R.eqv_symm (ofQ_mul2 _ _)) (R.eqv_trans (R.ofQ_eqv e1) (ofQ_mul2 _ _))
  have E2 : R.Eqv (R.ofQ H * R.ofQ K) (R.ofQ S) := R.eqv_trans (R.eqv_symm (ofQ_mul2 _ _)) (R.ofQ_eqv e2)
  refine R.eqv_trans (RE.eqv [] (e1 := .const (a * G * P * (C * K))) (e2 := .mul (.mul (.const G) (.const P))
    (.mul (.mul (.const a) (.const C)) (.const K))) fun v => by qrc) ?_
  refine R.eqv_trans (R.mul_respects E1 (R.eqv_refl _)) ?_
  refine R.eqv_trans (RE.eqv [] (e1 := .mul (.mul (.const H) (.const H)) (.mul (.mul (.const a) (.const C)) (.const K)))
    (e2 := .mul (.mul (.const H) (.const K)) (.mul (.mul (.const a) (.const C)) (.const H))) fun v => by qrc) ?_
  refine R.eqv_trans (R.mul_respects E2 (R.eqv_refl _)) ?_
  exact RE.eqv [] (e1 := .mul (.const S) (.mul (.mul (.const a) (.const C)) (.const H)))
    (e2 := .const (a * C * S * H)) fun v => by qrc


theorem lxd_sum_le (c : Q) (hc : Q.Le 0 c) (N : Nat) :
    R.Le (liSum (fun l => R.ofQ (c * liPq (invSucc 1) l)) N) (R.ofQ (c * mq 2)) :=
  R.le_trans (R.le_of_eqv (RE.eqv [liSum (fun l => R.ofQ (c * liPq (invSucc 1) l)) N] (e1 := .var 0)
    (e2 := .add (.var 0) (.const 0)) fun v => by qrc)) (R.le_of_le_of_eqv (R.add_le_add (R.le_refl _)
      (R.ofQ_le (Q.mul_nonneg hc (Q.mul_nonneg (ofInt_nonneg _) (ls_pq_nonneg (invSucc_nonneg 1) N)))))
      (lxd_geo_sum c N))

theorem lxd_rho_le1 (A : Nat) : Q.Le (lxdRho A) (mq 1) := by
  unfold lxdRho Q.Le mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; omega

/-- **`‖ξ(1+u)·Σ_{l<N} e_l u^l − Σ_{j<N}(j+1)a_{j+1}u^j‖ ≤ 4A·C·2^{−N}`** on `‖u‖ ≤ 1/(4(2A+1))`. -/
theorem lxd_rem {A : Nat} (hA : ∀ i, R.Le (R.ofQ (mq (i + 1)) * R.abs (xiA (i + 1))) (R.ofQ (mq A)))
    {u : Cx} (hu : R.Le (norm u) (R.ofQ (lxdRho A))) (N : Nat) :
    R.Le (norm (Xi (hf + lxP u) * lxdEs N u + -lxdD N u))
      (R.ofQ (mq (2 * A) * lxdC 1 A * liPq (invSucc 1) N * mq 2)) := by
  have hu1 : R.Le (norm u) (R.ofQ (mq 1)) := R.le_trans hu (R.ofQ_le (lxd_rho_le1 A))
  have hC : Q.Le 0 (lxdC 1 A) := Q.add_nonneg (Q.mul_nonneg (ofInt_nonneg _) (ofInt_nonneg _)) (ofInt_nonneg _)
  refine R.le_of_eqv_of_le (norm_respects (lxd_prod _ u N)) (R.le_trans (lp_esum_norm N (fun l hl =>
    lxd_term_le hA hu (Nat.le_of_lt hl) (lxd_xs (lxd_hA1 hA) u hu1 (N - l)))) ?_)
  exact lxd_sum_le _ (Q.mul_nonneg (Q.mul_nonneg (ofInt_nonneg _) hC) (ls_pq_nonneg (invSucc_nonneg 1) N)) N

/-! ## The approximation of `ξ′/ξ` near `w = 1/2` -/

/-- **The coefficients** `f_j = 2^{j+1} e_j` of `ξ′/ξ` in the variable `w − 1/2` (`Xi w = ξ(2w)`). -/
abbrev lxdF (j : Nat) : Cx := ofR (R.ofQ (mq (2 ^ (j + 1))) * lxdE j)

theorem lxd_F_sum (z : Cx) (N : Nat) :
    Eqv (esum (fun j => lxdF j * pow (z + -hf) j) N) (ofR (R.ofQ (mq 2)) * lxdEs N (lxdU z)) := by
  refine eqv_trans (lp_esum_congr N (fun j _ => ?_)) (lp_esum_mul _ _ N)
  have p2 : Eqv (pow (lxdU z) j) (ofR (R.ofQ (mq (2 ^ j))) * pow (z + -hf) j) :=
    eqv_trans (pow_mul _ _ j) (mul_respects (eqv_trans (lx_powQ _ j) (ofR_respects (R.ofQ_eqv (lx_pq2 j))))
      (eqv_refl _))
  refine eqv_trans ?_ (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (eqv_symm p2)))
  refine eqv_trans (mul_respects (ofR_mul' _ _) (eqv_refl _)) ?_
  rw [show mq (2 ^ (j + 1)) = mq (2 ^ j * 2) by rw [Nat.pow_succ]]
  exact CE.eqv [ofR (lxdE j), pow (z + -hf) j] (e1 := .mul (.mul (.const (mq (2 ^ j * 2))) (.var 0)) (.var 1))
    (e2 := .mul (.const (mq 2)) (.mul (.var 0) (.mul (.const (mq (2 ^ j))) (.var 1))))
    (fun v => by cering) (fun v => by cering)

theorem lxd_div {K : Nat} {n : R} {c : Q} (h : R.Le (R.ofQ (mq (K + 1)) * n) (R.ofQ c)) :
    R.Le n (R.ofQ (c * invSucc K)) :=
  R.le_trans (R.le_of_eqv (RE.eqv [n] (e1 := .var 0) (e2 := .mul (.const (invSucc K)) (.mul (.const (mq (K + 1)))
    (.var 0))) fun v => by qrc)) (R.le_of_le_of_eqv (R.mul_le_mul_ofQ (invSucc_nonneg K) h)
      (R.eqv_trans (R.eqv_symm (ofQ_mul2 _ _)) (R.ofQ_eqv (by
        unfold Q.Eqv; simp only [mul_num, mul_den]; push_cast; iring))))

theorem lxd_inv_alg (Y X I E c : Cx) (h : Eqv (X * I) (ofR (R.ofQ 1))) :
    Eqv (Y * I + -(c * E)) ((Y + -(c * E * X)) * I) := by
  refine eqv_trans (add_respects (eqv_refl _) (neg_respects (eqv_trans (CE.eqv [c * E] (e1 := .var 0)
    (e2 := .mul (.var 0) (.const 1)) (fun v => by cering) (fun v => by cering)) (mul_respects (eqv_refl _)
      (eqv_symm h))))) ?_
  exact CE.eqv [Y, X, I, c * E] (e1 := .add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 3) (.mul (.var 1) (.var 2)))))
    (e2 := .mul (.add (.var 0) (.neg (.mul (.var 3) (.var 1)))) (.var 2)) (fun v => by cering) (fun v => by cering)

theorem lxd_three (Y H D E X : Cx) (c : Cx) (hH : Eqv H (c * D)) :
    Eqv (Y + -(c * E * X)) ((Y + -H) + c * (D + -(X * E))) := by
  refine eqv_trans ?_ (add_respects (add_respects (eqv_refl _) (neg_respects (eqv_symm hH))) (eqv_refl _))
  exact CE.eqv [Y, c, D, E, X] (e1 := .add (.var 0) (.neg (.mul (.mul (.var 1) (.var 3)) (.var 4))))
    (e2 := .add (.add (.var 0) (.neg (.mul (.var 1) (.var 2)))) (.mul (.var 1) (.add (.var 2) (.neg (.mul (.var 4) (.var 3))))))
    (fun v => by cering) (fun v => by cering)

theorem lxd_rho_q (A : Nat) : Q.Le (mq 2 * invSucc (16 * A + 7)) (lxdRho A) := by
  unfold lxdRho Q.Le; simp only [mul_num, mul_den, mq, ofInt, invSucc]; push_cast; omega

theorem lxd_nat {A W Eb : Nat} (h : 8 * (2 * A + 1) + W ≤ Eb) :
    1 ≤ Eb ∧ 7 ≤ Eb ∧ W ≤ Eb ∧ 16 * A + 7 ≤ Eb :=
  ⟨by omega, by omega, by omega, by omega⟩

/-- **`ξ′/ξ` near `w = 1/2`**: with `F = Cx.wF Xi Xid` (= `Xid/Xi` there), `‖F(z) − Σ_{j<N} f_j (z − 1/2)^j‖ ≤
  8·(8/(KK+1) + 2·4A·C·2^{−N})` whenever `‖z − 1/2‖ ≤ 1/(Eb+1)`, `8(2A+1) + ωh 1 ≤ Eb` and `(KK+1)·C′·2^{−(N+1)} ≤ 1`. -/
theorem lxd_near {A Eb E' : Nat} (hA : ∀ i, R.Le (R.ofQ (mq (i + 1)) * R.abs (xiA (i + 1))) (R.ofQ (mq A)))
    (hEb : 8 * (2 * A + 1) + ωh 1 ≤ Eb) (hE' : 2 * (2 * 3 + 1) + 1 ≤ E') {z : Cx}
    (hz : R.Le (norm (z + -hf)) (R.ofQ (invSucc Eb))) {KK N : Nat}
    (hK : Q.Le (mq (KK + 1) * (lxdC 6 A * liPq (invSucc 1) (N + 1))) (mq 1)) :
    R.Le (norm (wF Xi Xid (E' + 1) z + -esum (fun j => lxdF j * pow (z + -hf) j) N))
      (R.ofQ (mq (2 * (3 + 1)) * (mq (2 * (1 * 2)) * mq 2 * invSucc KK +
        mq 2 * (mq (2 * A) * lxdC 1 A * liPq (invSucc 1) N * mq 2)))) := by
  have hzq : ∀ c : Nat, c ≤ Eb → R.Le (norm (z + -hf)) (R.ofQ (invSucc c)) := fun c hc =>
    R.le_trans hz (R.ofQ_le (invSucc_anti hc))
  obtain ⟨n1, n7, nW, nA⟩ := lxd_nat hEb
  -- |Xi z| ≥ 1/4
  have hz1 : R.Le (norm z) (R.ofQ (mq 1)) :=
    R.le_trans (R.le_of_eqv_of_le (norm_respects (CE.eqv [z] (e1 := .var 0)
      (e2 := .add (.add (.var 0) (.neg (.const (invSucc 1)))) (.const (invSucc 1))) (fun v => by cering)
        (fun v => by cering))) (norm_add_le _ _)) (R.le_trans (R.add_le_add (hzq 1 n1)
          (R.le_of_eqv norm_hf_eq)) (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (invSucc 1)) (.const (invSucc 1)))
            (e2 := .const (mq 1)) fun v => by simp only [RE.ev]; decide)))
  have hX : R.Le (R.ofQ (invSucc 3)) (norm (Xi z)) := xi_near_hf hz1 (hzq _ nW)
  have hk := kern0_inv hE' hX
  -- u small
  have hu : R.Le (norm (lxdU z)) (R.ofQ (lxdRho A)) := by
    refine R.le_of_eqv_of_le (R.eqv_trans (norm_ofR_mul _ _) (R.mul_respects
      (R.abs_of_nonneg (R.ofQ_le (ofInt_nonneg _))) (R.eqv_refl _))) (R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _)
        (hzq (16 * A + 7) nA)) (R.le_of_eqv_of_le (R.eqv_symm (ofQ_mul2 _ _)) (R.ofQ_le (lxd_rho_q A))))
  have hD := lxd_div (lxd_xid (lxd_hA1 hA) hK (hzq 7 n7))
  have hR := lxd_rem hA hu N
  have hRz : R.Le (norm (Xi z * lxdEs N (lxdU z) + -lxdD N (lxdU z)))
      (R.ofQ (mq (2 * A) * lxdC 1 A * liPq (invSucc 1) N * mq 2)) :=
    R.le_of_eqv_of_le (norm_respects (add_respects (mul_respects (Xi_respects (eqv_symm (lxd_back z)))
      (eqv_refl _)) (eqv_refl _))) hR
  show R.Le (norm (Xid z * kern 0 0 (E' + 1) (Xi z) + -_)) _
  refine R.le_of_eqv_of_le (norm_respects (add_respects (mul_respects (eqv_refl _) hk) (neg_respects
    (lxd_F_sum z N)))) ?_
  have hmain : R.Le (norm (Xid z + -(ofR (R.ofQ (mq 2)) * lxdEs N (lxdU z) * Xi z)))
      (R.ofQ (mq (2 * (1 * 2)) * mq 2 * invSucc KK + mq 2 * (mq (2 * A) * lxdC 1 A * liPq (invSucc 1) N * mq 2))) := by
    refine R.le_of_eqv_of_le (norm_respects (lxd_three _ _ _ _ _ _ (lxd_H'_D N z))) (R.le_trans (norm_add_le _ _)
      (R.le_of_le_of_eqv (R.add_le_add hD (R.le_trans (norm_mul_le _ _) (R.le_of_le_of_eqv (rmul_le2
        (Kn_bd 2) ?_ (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _)) (R.eqv_symm (ofQ_mul2 _ _))))) R.ofQ_add))
    refine R.le_of_eqv_of_le (norm_respects (CE.eqv [lxdD N (lxdU z), Xi z * lxdEs N (lxdU z)]
      (e1 := .add (.var 0) (.neg (.var 1))) (e2 := .neg (.add (.var 1) (.neg (.var 0)))) (fun v => by cering)
        (fun v => by cering))) (R.le_of_eqv_of_le (norm_neg _) hRz)
  have hI := norm_inv_le (Xi z) ⟨3, hX⟩
  have hnn : Q.Le 0 (mq (2 * (1 * 2)) * mq 2 * invSucc KK + mq 2 * (mq (2 * A) * lxdC 1 A * liPq (invSucc 1) N * mq 2)) :=
    Q.add_nonneg (Q.mul_nonneg (Q.mul_nonneg (ofInt_nonneg _) (ofInt_nonneg _)) (invSucc_nonneg _))
      (Q.mul_nonneg (ofInt_nonneg _) (Q.mul_nonneg (Q.mul_nonneg (Q.mul_nonneg (ofInt_nonneg _)
        (Q.add_nonneg (Q.mul_nonneg (ofInt_nonneg _) (ofInt_nonneg _)) (ofInt_nonneg _)))
        (ls_pq_nonneg (invSucc_nonneg 1) N)) (ofInt_nonneg _)))
  refine R.le_of_eqv_of_le (norm_respects (lxd_inv_alg _ _ _ _ _ (mul_inv (Xi z) ⟨3, hX⟩))) ?_
  refine R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 hmain hI (R.ofQ_le hnn) (norm_nonneg _)) (R.le_of_eqv ?_))
  exact R.eqv_trans (R.mul_comm _ _) (R.eqv_symm (ofQ_mul2 _ _))

theorem lxd_pqh : ∀ k, Q.Eqv (liPq (invSucc 1) k * mq (2 ^ k)) 1
  | 0 => by decide
  | k + 1 => by
    have ih := lxd_pqh k
    show Q.Eqv (liPq (invSucc 1) k * invSucc 1 * mq (2 ^ (k + 1))) 1
    generalize liPq (invSucc 1) k = P at *
    rw [Nat.pow_succ]
    generalize 2 ^ k = T at *
    unfold Q.Eqv at *
    simp only [mul_num, mul_den, mq, ofInt, invSucc, show (1 : Q).num = 1 from rfl,
      show (1 : Q).den = 1 from rfl] at *
    push_cast at *
    rw [show P.num * 1 * (↑T * 2) * 1 = (P.num * ↑T * 1) * 2 by iring, ih]; iring

theorem lxd_pqh_le (N : Nat) : Q.Le (liPq (invSucc 1) N) (invSucc N) := by
  have e := lxd_pqh N
  have h0 := ls_pq_nonneg (invSucc_nonneg 1) N
  have hN : N + 1 ≤ 2 ^ N := Nat.lt_two_pow_self
  generalize liPq (invSucc 1) N = P at *
  generalize 2 ^ N = T at *
  unfold Q.Eqv at e; unfold Q.Le at *
  simp only [mul_num, mul_den, mq, ofInt, invSucc, show (1 : Q).num = 1 from rfl,
      show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl] at *
  push_cast at *
  have hT : ((N : Int) + 1) ≤ (T : Int) := by omega
  have hp : (0 : Int) ≤ P.num := by omega
  have := Int.mul_le_mul_of_nonneg_left hT hp
  rw [show P.num * (↑N + 1) = P.num * (↑N + 1) by rfl]
  calc P.num * (↑N + 1) ≤ P.num * ↑T := this
    _ = 1 * ↑P.den := by rw [show P.num * (T : Int) = P.num * ↑T * 1 by iring, e]; iring

theorem lxd_qfrac {a b c : Nat} {P : Q} (hP : Q.Le P (invSucc b)) (h : a * (c + 1) ≤ b + 1) :
    Q.Le (mq a * P) (invSucc c) := by
  refine Q.le_trans (Q.mul_le_mul_left' (ofInt_nonneg _) hP) ?_
  unfold Q.Le; simp only [mul_num, mul_den, mq, ofInt, invSucc]; push_cast
  have h' : ((a * (c + 1) : Nat) : Int) ≤ ((b + 1 : Nat) : Int) := Int.ofNat_le.mpr h
  push_cast at h'
  calc (a : Int) * 1 * ((c : Int) + 1) = (a : Int) * ((c : Int) + 1) := by iring
    _ ≤ (b : Int) + 1 := h'
    _ = 1 * (1 * ((b : Int) + 1)) := by iring

theorem lxd_C_nat (U A : Nat) : ∃ c : Nat, Q.Le (lxdC U A) (mq c) := by
  refine ⟨4 * (4 * (3 * U + U * U) * lxG U) + 4 * lxdNs (fun j => (A + 1) * U ^ j) 3, Q.le_of_eqv ?_⟩
  unfold lxdC lxC
  generalize lxG U = G
  generalize lxdNs (fun j => (A + 1) * U ^ j) 3 = Y
  unfold Q.Eqv; simp only [mul_num, mul_den, add_num, add_den, mq, ofInt]; push_cast; iring

theorem lxd_err_alg (A : Nat) (C P K : Q) :
    R.Eqv (R.ofQ (mq (2 * (3 + 1)) * (mq (2 * (1 * 2)) * mq 2 * K + mq 2 * (mq (2 * A) * C * P * mq 2))))
      (R.ofQ (mq 64 * K) + R.ofQ (mq (64 * A) * (C * P))) :=
  RE.eqv [] (e1 := .const (mq (2 * (3 + 1)) * (mq (2 * (1 * 2)) * mq 2 * K + mq 2 * (mq (2 * A) * C * P * mq 2))))
    (e2 := .add (.const (mq 64 * K)) (.const (mq (64 * A) * (C * P)))) fun v => by qrc

theorem lxd_half (n : Nat) : R.Eqv (R.ofQ (invSucc (2 * n + 1)) + R.ofQ (invSucc (2 * n + 1))) (R.ofQ (invSucc n)) :=
  R.eqv_trans R.ofQ_add (R.ofQ_eqv (by unfold Q.Eqv; simp only [add_num, add_den, invSucc]; push_cast; iring))

theorem lxd_cmul {a c : Nat} {C P : Q} (hC : Q.Le C (mq c)) (hP : Q.Le 0 P) :
    Q.Le (mq a * (C * P)) (mq (a * c) * P) := by
  have e1 : Q.Eqv (mq a * (C * P)) ((mq a * P) * C) := by
    unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt]; push_cast; iring
  have e2 : Q.Eqv ((mq a * P) * mq c) (mq (a * c) * P) := by
    unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt]; push_cast; iring
  exact Q.le_trans (Q.le_of_eqv e1) (Q.le_trans (Q.mul_le_mul_left' (Q.mul_nonneg (ofInt_nonneg _) hP) hC)
    (Q.le_of_eqv e2))

theorem lxd_n64 (n : Nat) : 64 * (2 * n + 1 + 1) ≤ 128 * (n + 1) + 1 := by omega

/-- **`hconv` of `Cx.ro_resid` for `ξ′/ξ` at `w = 1/2`**: for every `k` and `n` there is `N > k` with
  `‖F(z) − Σ_{j<N} f_j (z − 1/2)^j‖ ≤ 1/(n+1)` on `‖z − 1/2‖ ≤ 1/(Eb+1)` (`F = Cx.wF Xi Xid (E'+1)`,
  `f_j = 2^{j+1} e_j`). -/
theorem lxd_hconv {A Eb E' : Nat} (hA : ∀ i, R.Le (R.ofQ (mq (i + 1)) * R.abs (xiA (i + 1))) (R.ofQ (mq A)))
    (hEb : 8 * (2 * A + 1) + ωh 1 ≤ Eb) (hE' : 2 * (2 * 3 + 1) + 1 ≤ E') (k n : Nat) :
    ∃ N, k < N ∧ ∀ z, R.Le (norm (z + -hf)) (R.ofQ (invSucc Eb)) →
      R.Le (norm (wF Xi Xid (E' + 1) z + -esum (fun j => lxdF j * pow (z + -hf) j) N)) (R.ofQ (invSucc n)) := by
  obtain ⟨C1, hC1⟩ := lxd_C_nat 1 A
  obtain ⟨C6, hC6⟩ := lxd_C_nat 6 A
  refine ⟨(128 * (n + 1) + 1) * C6 * (0 + 1) + 64 * A * C1 * (2 * n + 1 + 1) + k + 1,
    Nat.lt_succ_of_le (Nat.le_add_left _ _), fun z hz => ?_⟩
  generalize hN : (128 * (n + 1) + 1) * C6 * (0 + 1) + 64 * A * C1 * (2 * n + 1 + 1) + k + 1 = N
  have hK : Q.Le (mq (128 * (n + 1) + 1) * (lxdC 6 A * liPq (invSucc 1) (N + 1))) (mq 1) := by
    refine Q.le_trans (lxd_cmul hC6 (ls_pq_nonneg (invSucc_nonneg 1) _)) (Q.le_trans (lxd_qfrac (lxd_pqh_le _) ?_)
      (Q.le_of_eqv (by decide : Q.Eqv (invSucc 0) (mq 1))))
    rw [← hN]
    clear hEb hz
    generalize (128 * (n + 1) + 1) * C6 * (0 + 1) = X
    omega
  have e := lxd_near hA hEb hE' hz hK
  refine R.le_trans e (R.le_of_eqv_of_le (lxd_err_alg A _ _ _) (R.le_of_le_of_eqv (R.add_le_add ?_ ?_) (lxd_half n)))
  · exact R.ofQ_le (lxd_qfrac (Q.le_refl _) (lxd_n64 n))
  · refine R.ofQ_le (Q.le_trans (lxd_cmul hC1 (ls_pq_nonneg (invSucc_nonneg 1) _)) (lxd_qfrac (lxd_pqh_le _) ?_))
    rw [← hN]
    clear hEb hz e
    generalize 64 * A * C1 * (2 * n + 1 + 1) = Y
    omega

end Cx

end TDLean.Constructive
