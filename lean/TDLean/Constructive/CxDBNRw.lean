/-
  TDLean.Constructive.CxDBNRw -- **W1218: the Rademacher weights tend to the heat weights; the cosine-flow series
  tends to H_t at rate 1/N** (de Bruijn plan, Part C, third module).

  With `N = n+1` steps of size `λ² = 2t/N`, the `N`-fold cosine step acts on `y^{2m}` with the weights
  `λ^{2k}c_{N,k} = tᵏ·r_{N,k}`, `r_{N,k} = (2/N)ᵏc_{N,k}` (`Cx.dbRr`, `Cx.dbRw`). From W1216:

  * `Cx.dbr_tm_mul`: `(ab)ᵏ/k! = aᵏ·bᵏ/k!`;
  * **`Cx.dbRr_up`**: `r_{N,k} ≤ 1/k!`; **`Cx.dbRr_lo`**: `1/k! ≤ r_{N,k} + (1/N)·4ᵏ/k!` (from `c_{N,k} ≥ N^{(k)}/(2ᵏk!)`
    and `Nᵏ·N ≤ N^{(k)}·N + k²Nᵏ`, `k² ≤ 4ᵏ`);
  * `Cx.dbRw_bd`: `‖tᵏr_{N,k}‖ ≤ Tᵏ/k!` (`T = R.bound t`); `Cx.dbRw_close`: `‖tᵏr_{N,k} − tᵏ/k!‖ ≤ (1/N)·(4T)ᵏ/k!`;
  * **`Cx.dbn_rad_conv`**: `‖F_{w(N)}(y) − F_t(y)‖ ≤ (1/N)·2·hdK (4T) U` for `‖y‖ ≤ U` — the moment series with the
    Rademacher weights converges to the heat flow `F_t` (`H_t(z) = F_t(iz)`) uniformly on discs, at rate `1/N`
    (`Cx.hdF_close`, W1217). For every real `t`.

  Unconditional; RH is open and nothing here bears on it. Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxDBNConv
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem dbr_tm_mul (a b : Q) : ∀ k, Q.Eqv (tm (a * b) k) (liPq a k * tm b k)
  | 0 => by show Q.Eqv 1 (1 * 1); decide
  | k + 1 => by
    have ih := dbr_tm_mul a b k
    show Q.Eqv (tm (a * b) k * (a * b) * invSucc k) (liPq a k * a * (tm b k * b * invSucc k))
    refine Q.eqv_trans (Q.mul_respects (Q.mul_respects ih (Q.eqv_refl _)) (Q.eqv_refl _)) ?_
    generalize liPq a k = p; generalize tm b k = q
    unfold Q.Eqv; simp only [mul_num, mul_den, Int.natCast_mul]; iring

/-- `r_{N,k} = (2/N)ᵏ·c_{N,k}`, `N = n+1`. -/
def dbRr (n k : Nat) : Q := liPq (mq 2 * invSucc n) k * dbrC (n + 1) k

theorem dbRr_nonneg (n k : Nat) : Q.Le 0 (dbRr n k) :=
  Q.mul_nonneg (ls_pq_nonneg (Q.mul_nonneg (ofInt_nonneg 2) (invSucc_nonneg n)) k) (dbr_nonneg _ _)

/-- **`r_{N,k} ≤ 1/k!`.** -/
theorem dbRr_up (n k : Nat) : Q.Le (dbRr n k) (tm (mq 1) k) := by
  have hL := ls_pq_nonneg (Q.mul_nonneg (ofInt_nonneg 2) (invSucc_nonneg n)) k
  refine Q.le_trans (Q.mul_le_mul_left' hL (dbr_up (n + 1) k)) (Q.le_of_eqv ?_)
  refine Q.eqv_trans (Q.eqv_symm (dbr_tm_mul _ _ k)) (tm_respects ?_ k)
  unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; iring

theorem dbRr_P (n k : Nat) : Q.Eqv (mq ((n + 1) ^ k) * liPq (invSucc n) k) 1 :=
  Q.eqv_trans (Q.mul_respects (Q.eqv_symm (jg_pq_nat (n + 1) k)) (Q.eqv_refl _))
    (Q.eqv_trans (by generalize liPq (mq (n + 1)) k = a; generalize liPq (invSucc n) k = b
                     unfold Q.Eqv; simp only [mul_num, mul_den]; iring) (lc_pq_inv n k))

theorem dbRr_low_q (n k : Nat) : Q.Le 1 (mq (dbrF (n + 1) k) * liPq (invSucc n) k + invSucc n * mq (4 ^ k)) := by
  have hX := dbRr_P n k
  have hNat : (n + 1) ^ k * (n + 1) ≤ dbrF (n + 1) k * (n + 1) + 4 ^ k * (n + 1) ^ k := by
    have h1 := dbrF_pow (n + 1) k
    have h2 : k * k * (n + 1) ^ k ≤ 4 ^ k * (n + 1) ^ k := Nat.mul_le_mul_right _ (jg_sq4 k)
    omega
  have hx0 : Q.Le 0 (liPq (invSucc n) k * invSucc n) :=
    Q.mul_nonneg (ls_pq_nonneg (invSucc_nonneg n) k) (invSucc_nonneg n)
  have m := Q.mul_le_mul (ofInt_nonneg _) (jg_mq_nat_le hNat) hx0 (Q.le_refl _)
  have e1 : Q.Eqv (mq ((n + 1) ^ k * (n + 1)) * (liPq (invSucc n) k * invSucc n))
      ((mq ((n + 1) ^ k) * liPq (invSucc n) k) * (mq (n + 1) * invSucc n)) := by
    generalize liPq (invSucc n) k = P
    unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den, Int.natCast_mul]; push_cast; iring
  have e2 : Q.Eqv (mq (dbrF (n + 1) k * (n + 1) + 4 ^ k * (n + 1) ^ k) * (liPq (invSucc n) k * invSucc n))
      (mq (dbrF (n + 1) k) * liPq (invSucc n) k * (mq (n + 1) * invSucc n) +
        invSucc n * mq (4 ^ k) * (mq ((n + 1) ^ k) * liPq (invSucc n) k)) := by
    generalize liPq (invSucc n) k = P
    unfold Q.Eqv mq ofInt invSucc; simp only [add_num, add_den, mul_num, mul_den, Int.natCast_mul,
      Int.natCast_add]; push_cast; iring
  have hN : Q.Eqv (mq (n + 1) * invSucc n) 1 := by
    unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl,
      show (1 : Q).den = 1 from rfl]; push_cast; iring
  have e1' : Q.Eqv (mq ((n + 1) ^ k * (n + 1)) * (liPq (invSucc n) k * invSucc n)) 1 :=
    Q.eqv_trans e1 (Q.eqv_trans (Q.mul_respects hX hN) (by decide))
  have e2' : Q.Eqv (mq (dbrF (n + 1) k * (n + 1) + 4 ^ k * (n + 1) ^ k) * (liPq (invSucc n) k * invSucc n))
      (mq (dbrF (n + 1) k) * liPq (invSucc n) k + invSucc n * mq (4 ^ k)) := by
    refine Q.eqv_trans e2 (Q.eqv_trans (Q.add_respects (Q.mul_respects (Q.eqv_refl _) hN)
      (Q.mul_respects (Q.eqv_refl _) hX)) ?_)
    generalize mq (dbrF (n + 1) k) * liPq (invSucc n) k = a; generalize invSucc n * mq (4 ^ k) = b
    unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, show (1 : Q).num = 1 from rfl,
      show (1 : Q).den = 1 from rfl]; iring
  exact Q.le_trans (Q.le_of_eqv (Q.eqv_symm e1')) (Q.le_trans m (Q.le_of_eqv e2'))

/-- **`1/k! ≤ r_{N,k} + (1/N)·4ᵏ/k!`.** -/
theorem dbRr_lo (n k : Nat) : Q.Le (tm (mq 1) k) (dbRr n k + invSucc n * (mq (4 ^ k) * tm (mq 1) k)) := by
  have hL := ls_pq_nonneg (Q.mul_nonneg (ofInt_nonneg 2) (invSucc_nonneg n)) k
  have hc := Q.mul_le_mul_left' hL (dbr_lo (n + 1) k)
  -- L·F·(1/2)ᵏ/k! = F·(1/N)ᵏ·(1/k!)
  have e : Q.Eqv (liPq (mq 2 * invSucc n) k * (mq (dbrF (n + 1) k) * tm (invSucc 1) k))
      (mq (dbrF (n + 1) k) * liPq (invSucc n) k * tm (mq 1) k) := by
    have a1 := dbr_tm_mul (mq 2 * invSucc n) (invSucc 1) k
    have a2 := tm_respects (show Q.Eqv (mq 2 * invSucc n * invSucc 1) (invSucc n * mq 1) by
      unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; iring) k
    have a3 := dbr_tm_mul (invSucc n) (mq 1) k
    have b : Q.Eqv (liPq (mq 2 * invSucc n) k * tm (invSucc 1) k) (liPq (invSucc n) k * tm (mq 1) k) :=
      Q.eqv_trans (Q.eqv_symm a1) (Q.eqv_trans a2 a3)
    refine Q.eqv_trans ?_ (Q.eqv_trans (Q.mul_respects (Q.eqv_refl (mq (dbrF (n + 1) k))) b) ?_)
    · generalize liPq (mq 2 * invSucc n) k = a; generalize tm (invSucc 1) k = c
      unfold Q.Eqv; simp only [mul_num, mul_den]; iring
    · generalize liPq (invSucc n) k = a; generalize tm (mq 1) k = c
      unfold Q.Eqv; simp only [mul_num, mul_den]; iring
  have hlow := dbRr_low_q n k
  have ht0 := tm_nonneg 1 k
  have m := Q.mul_le_mul (by decide : Q.Le 0 1) hlow ht0 (Q.le_refl (tm (mq 1) k))
  refine Q.le_trans (Q.le_of_eqv ?_) (Q.le_trans m (Q.le_trans (Q.le_of_eqv ?_)
    (Q.add_le_add (Q.le_trans (Q.le_of_eqv (Q.eqv_symm e)) hc) (Q.le_refl _))))
  · generalize tm (mq 1) k = c
    unfold Q.Eqv; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; iring
  · generalize tm (mq 1) k = c; generalize liPq (invSucc n) k = P
    unfold Q.Eqv mq ofInt invSucc; simp only [add_num, add_den, mul_num, mul_den, Int.natCast_mul]; push_cast; iring

/-! ## The weights -/

/-- **The Rademacher weights** `tᵏ·r_{N,k} = λ^{2k}c_{N,k}`, `λ² = 2t/N`, `N = n+1`. -/
def dbRw (t : R) (n k : Nat) : Cx := ofR (R.ofQ (dbRr n k)) * pow (ofR t) k

theorem dbRw_pow (t : R) (k : Nat) : R.Le (norm (pow (ofR t) k)) (R.ofQ (mq (R.bound t ^ k))) :=
  dbd_pow_bd (R.le_of_eqv_of_le (norm_ofR t) (R.abs_le_bound t)) k

theorem dbRw_bd (t : R) (n : Nat) : WBd (dbRw t n) (R.bound t) := fun k => by
  refine R.le_trans (norm_mul_le _ _) (R.le_trans (prod_hi (R.le_trans (R.le_of_eqv (norm_ofRq (dbRr_nonneg n k)))
    (R.ofQ_le (dbRr_up n k))) (dbRw_pow t k) (norm_nonneg _) (norm_nonneg _)) (R.le_of_eqv (R.ofQ_eqv ?_)))
  generalize tm (mq 1) k = a
  unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]; iring

theorem dbRw_sub (t : R) (n k : Nat) :
    Eqv (dbRw t n k + -dbHw t k) (ofR (R.ofQ (dbRr n k + -tm (mq 1) k)) * pow (ofR t) k) :=
  CE.eqv [pow (ofR t) k] (e1 := .add (.mul (.const (dbRr n k)) (.var 0)) (.neg (.mul (.const (tm (mq 1) k)) (.var 0))))
    (e2 := .mul (.const (dbRr n k + -tm (mq 1) k)) (.var 0)) (fun v => by dbc) (fun v => by dbc)

theorem dbRr_abs (n k : Nat) :
    R.Le (R.abs (R.ofQ (dbRr n k + -tm (mq 1) k))) (R.ofQ (invSucc n * (mq (4 ^ k) * tm (mq 1) k))) := by
  have hab : Q.Le (Q.abs (dbRr n k - tm (mq 1) k)) (invSucc n * (mq (4 ^ k) * tm (mq 1) k)) := by
    refine Q.abs_sub_le_of (Q.le_trans (dbRr_up n k) (Q.le_add_of_nonneg_right ?_)) (dbRr_lo n k)
    exact Q.mul_nonneg (invSucc_nonneg n) (Q.mul_nonneg (ofInt_nonneg _) (tm_nonneg 1 k))
  exact R.abs_ofQ_le hab

theorem dbRw_q (n k B : Nat) : Q.Eqv (invSucc n * (mq (4 ^ k) * tm (mq 1) k) * mq (B ^ k))
    (invSucc n * (mq ((4 * B) ^ k) * tm (mq 1) k)) := by
  rw [Nat.mul_pow]
  generalize tm (mq 1) k = c
  unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den, Int.natCast_mul]; push_cast; iring

theorem dbRw_close (t : R) (n : Nat) (k : Nat) :
    R.Le (norm (dbRw t n k + -dbHw t k))
      (R.ofQ (invSucc n * (mq ((4 * R.bound t) ^ k) * tm (mq 1) k))) := by
  refine R.le_trans (R.le_of_eqv (R.eqv_trans (norm_respects (dbRw_sub t n k)) (norm_ofR_mul _ _))) ?_
  refine R.le_trans (rmul_le2 (dbRr_abs n k) (dbRw_pow t k) (R.ofQ_le (Q.mul_nonneg (invSucc_nonneg n)
    (Q.mul_nonneg (ofInt_nonneg _) (tm_nonneg 1 k)))) (norm_nonneg _)) ?_
  exact R.le_trans (R.le_of_eqv (R.eqv_symm (ofQ_mul2 _ _))) (R.le_of_eqv (R.ofQ_eqv (dbRw_q n k _)))

/-- **The Rademacher (cosine-flow) series converges to the heat flow at rate `1/N`**:
`‖F_{w(N)}(y) − F_t(y)‖ ≤ (1/N)·2·hdK (4T) U` for `‖y‖ ≤ U`, `T = R.bound t`, `N = n+1`. -/
theorem dbn_rad_conv (t : R) (n U : Nat) (y : Cx) (hy : R.Le (norm y) (R.ofQ (mq U))) :
    R.Le (norm (hdF (dbRw t n) (R.bound t) U (dbRw_bd t n) y hy + -hdF (dbHw t) (R.bound t) U (dbHw_bd t) y hy))
      (R.ofQ (invSucc n * mq (2 * hdK (4 * R.bound t) U))) :=
  hdF_close (dbHw_bd t) (dbRw_bd t n) (dbRw_close t n) y hy

end Cx

end TDLean.Constructive
