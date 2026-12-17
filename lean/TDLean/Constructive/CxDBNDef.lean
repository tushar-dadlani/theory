/-
  TDLean.Constructive.CxDBNDef -- **W1215: the heat flow H_t of Ξ in moment form, and H_0 = Ξ/8** (de Bruijn plan,
  Part B, third module).

  Put `y = iz`. Then `H_0(z) = (1/8)·Xi(1/4 + iz/4) = F_0(iz)` with `F_0(y) = Σ_m a_m y^{2m}`,
  `a_m = b_m/(8·16ᵐ) ≥ 0` (`Cx.hdA`), and the backward heat flow `H_t = e^{−t∂_z²}H_0` becomes the *forward* flow
  `F_t = e^{t∂_y²}F_0`, whose coefficients are all nonnegative:

      F_t(y) = Σ_m a_m·v_m(y),   v_m(y) = Σ_{k ≤ m} (2m)!/(2m−2k)!·w_k·y^{2m−2k},   w_k = tᵏ/k!.

  The module allows any weight sequence `w` with `‖w_k‖ ≤ Tᵏ/k!` (`Cx.WBd`): the Rademacher (cosine-step) form of
  part C uses other weights.
  * `Cx.dbV w m y` (weighted heat polynomial), `Cx.dbV_term_bd`, **`Cx.dbV_bd`**: `‖v_m(y)‖ ≤ (32·V·(m+1))ᵐ` with
    `V = T + U²`, `‖y‖ ≤ U` (from `Cx.dbs_coef`);
  * `Cx.hdA`, `Cx.dbA_nonneg`, `Cx.dbTerm`, **`Cx.dbTerm_bd`**: `‖a_m v_m(y)‖ ≤ K·2^{−m}` with the explicit
    `K = hdK T U = dbmC (4V) (cxM jq + 7)` (super-geometric decay, `Cx.dbm_sg`);
  * **`Cx.hdF w T U hw y hy`** `= Σ_m a_m v_m(y)` and `Cx.hdF_congr` (independent of the bound data, respects `≈`);
  * `Cx.dbHw t k = tᵏ/k!`, `Cx.dbHw_bd`; **`Cx.Hdb t z = F_t(iz)`**, the de Bruijn–Newman heat flow `H_t(z)` in
    moment form (`H_t(z) = ∫₀^∞ e^{tu²}Φ(u)cos(zu)du` termwise);
  * **`Cx.dbn_F0`**: `F_0(y) = (1/8)·Xi(1/4 + y/4)`; **`Cx.dbn_H0`**: `Hdb 0 z = (1/8)·Xi(1/4 + iz/4)`, i.e.
    `H_0(z) = Ξ(z/2)/8` (from `Cx.jg_ser`).

  Unconditional definitions and identities about the deformations `H_t`; RH (`Λ ≤ 0`) is open and nothing here bears
  on it. Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxDBNSer
import TDLean.Constructive.CxDBNStep
import TDLean.Constructive.CxRescale
import TDLean.Constructive.CxRectInt
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Weighted heat polynomials -/

/-- Weights bounded by `Tᵏ/k!`. -/
def WBd (w : Nat → Cx) (T : Nat) : Prop := ∀ k, R.Le (norm (w k)) (R.ofQ (mq (T ^ k) * tm (mq 1) k))

/-- `(2m)!/(2m−2k)!`. -/
def dbCo (m k : Nat) : Q := mq (fact (2 * m)) * tm (mq 1) (2 * m - 2 * k)

/-- **The weighted heat polynomial** `v_m(y) = Σ_{k ≤ m} (2m)!/(2m−2k)!·w_k·y^{2m−2k}`. -/
def dbV (w : Nat → Cx) (m : Nat) (y : Cx) : Cx :=
  dsum (fun k => ofR (R.ofQ (dbCo m k)) * w k * pow y (2 * m - 2 * k)) m

theorem dbd_qpw (q : Q) : ∀ j, Constructive.qpw q j = liPq q j
  | 0 => rfl
  | j + 1 => by show Constructive.qpw q j * q = liPq q j * q; rw [dbd_qpw q j]

theorem dbd_qle {a i j X : Nat} (h : a ≤ X * fact i * fact j) :
    R.Le (R.ofQ (mq a * (tm (mq 1) i * tm (mq 1) j))) (R.ofQ (mq X)) := by
  have h0 : Q.Le 0 (tm (mq 1) i * tm (mq 1) j) := Q.mul_nonneg (tm_nonneg 1 i) (tm_nonneg 1 j)
  refine R.le_trans (jg_mq_le h h0) (R.le_of_eqv (R.ofQ_eqv ?_))
  have a1 : Q.Eqv (mq (X * fact i * fact j) * (tm (mq 1) i * tm (mq 1) j))
      (mq X * ((mq (fact i) * tm (mq 1) i) * (mq (fact j) * tm (mq 1) j))) := by
    generalize tm (mq 1) i = a; generalize tm (mq 1) j = b
    unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, Int.natCast_mul]; push_cast; iring
  refine Q.eqv_trans a1 (Q.eqv_trans (Q.mul_respects (Q.eqv_refl _) (Q.mul_respects (tm_fact i) (tm_fact j))) ?_)
  unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl]; push_cast; iring

theorem dbd_pow_bd {y : Cx} {U : Nat} (hy : R.Le (norm y) (R.ofQ (mq U))) (j : Nat) :
    R.Le (norm (pow y j)) (R.ofQ (mq (U ^ j))) :=
  R.le_trans (pow_bound_q (ofInt_nonneg U) hy j) (R.le_of_eqv (R.ofQ_eqv (by rw [dbd_qpw]; exact jg_pq_nat U j)))

theorem dbCo_nonneg (m k : Nat) : Q.Le 0 (dbCo m k) := Q.mul_nonneg (ofInt_nonneg _) (tm_nonneg 1 _)

theorem dbd_q3 (F a b : Nat) (s t : Q) : Q.Eqv (mq F * s * (mq a * t) * mq b) (mq (F * a * b) * (s * t)) := by
  unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, Int.natCast_mul]; push_cast; iring

/-- One term of the heat polynomial. -/
theorem dbV_term_bd {w : Nat → Cx} {T U : Nat} (hw : WBd w T) {y : Cx} (hy : R.Le (norm y) (R.ofQ (mq U)))
    {m k : Nat} (hk : k ≤ m) :
    R.Le (norm (ofR (R.ofQ (dbCo m k)) * w k * pow y (2 * m - 2 * k)))
      (R.ofQ (mq ((4 * 4 * (T + U ^ 2) * (m + 1)) ^ m))) := by
  have hA : R.Le (norm (ofR (R.ofQ (dbCo m k)))) (R.ofQ (dbCo m k)) := R.le_of_eqv (norm_ofRq (dbCo_nonneg m k))
  have hB := hw k
  have hC := dbd_pow_bd hy (2 * m - 2 * k)
  have p1 := prod_hi hA hB (norm_nonneg _) (norm_nonneg _)
  have p2 := prod_hi (R.le_trans (norm_mul_le _ _) p1) hC (norm_nonneg _) (norm_nonneg _)
  refine R.le_trans (R.le_trans (norm_mul_le _ _) (R.le_trans (R.mul_le_mul_nonneg (norm_mul_le _ _)
    (norm_nonneg _)) (R.le_trans (R.le_of_eqv (R.eqv_refl _)) ?_))) (R.le_trans (R.le_of_eqv (R.ofQ_eqv
      (dbd_q3 _ _ _ _ _))) (dbd_qle (dbs_coef m k (T + U ^ 2) T U hk (Nat.le_add_right _ _) (Nat.le_add_left _ _))))
  exact prod_hi (prod_hi hA hB (norm_nonneg _) (norm_nonneg _)) hC
    (R.mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)

theorem dbd_dsum_le {g : Nat → Cx} {Y : Nat} :
    ∀ m, (∀ k, k ≤ m → R.Le (norm (g k)) (R.ofQ (mq Y))) → R.Le (norm (dsum g m)) (R.ofQ (mq ((m + 1) * Y)))
  | 0, h => R.le_trans (h 0 (Nat.le_refl _)) (R.ofQ_le (jg_mq_nat_le (by omega)))
  | m + 1, h => by
    have ih := dbd_dsum_le m fun k hk => h k (by omega)
    refine R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add ih (h (m + 1) (Nat.le_refl _)))
      (R.le_of_eqv (R.eqv_trans R.ofQ_add (R.ofQ_eqv ?_))))
    unfold Q.Eqv mq ofInt; simp only [add_num, add_den, Int.natCast_mul]; push_cast; iring

theorem dbd_succ_le_two_pow : ∀ m, m + 1 ≤ 2 ^ m
  | 0 => Nat.le_refl _
  | m + 1 => by have ih := dbd_succ_le_two_pow m; rw [Nat.pow_succ]; omega

/-- **`‖v_m(y)‖ ≤ (32·V·(m+1))ᵐ`**, `V = T + U²`. -/
theorem dbV_bd {w : Nat → Cx} {T U : Nat} (hw : WBd w T) {y : Cx} (hy : R.Le (norm y) (R.ofQ (mq U))) (m : Nat) :
    R.Le (norm (dbV w m y)) (R.ofQ (mq ((2 * (4 * 4 * (T + U ^ 2) * (m + 1))) ^ m))) := by
  refine R.le_trans (dbd_dsum_le m fun k hk => dbV_term_bd hw hy hk) (R.ofQ_le (jg_mq_nat_le ?_))
  rw [show (2 * (4 * 4 * (T + U ^ 2) * (m + 1))) ^ m = 2 ^ m * (4 * 4 * (T + U ^ 2) * (m + 1)) ^ m from
    Nat.mul_pow _ _ _]
  exact Nat.mul_le_mul_right _ (dbd_succ_le_two_pow m)

/-! ## The coefficients and the series -/

/-- `a_m = b_m/(8·16ᵐ)` (nonnegative). -/
def hdA (m : Nat) : R := R.ofQ (liPq (invSucc 15) m * invSucc 7) * jb m

theorem dbA_q_nonneg (m : Nat) : Q.Le 0 (liPq (invSucc 15) m * invSucc 7) :=
  Q.mul_nonneg (ls_pq_nonneg (invSucc_nonneg 15) m) (invSucc_nonneg 7)

theorem dbA_nonneg (m : Nat) : R.Le (R.ofQ 0) (hdA m) :=
  R.mul_nonneg (R.ofQ_le (dbA_q_nonneg m)) (dbm_b_nonneg m)

/-- The `m`-th term `a_m v_m(y)`. -/
def dbTerm (w : Nat → Cx) (y : Cx) (m : Nat) : Cx := ofR (hdA m) * dbV w m y

/-- The constant of the term bound. -/
def hdK (T U : Nat) : Nat := dbmC (4 * (T + U ^ 2)) (cxM jq + 7)

theorem dbd_q16 (V m : Nat) : Q.Eqv (liPq (invSucc 15) m * invSucc 7 * mq ((2 * (4 * 4 * V * (m + 1))) ^ m))
    (invSucc 7 * (mq ((4 * V * (m + 1)) ^ m) * liPq (invSucc 1) m)) := by
  have e1 : (2 * (4 * 4 * V * (m + 1))) ^ m = 8 ^ m * (4 * V * (m + 1)) ^ m := by
    rw [← Nat.mul_pow]; congr 1; iring
  rw [e1]
  have a1 := jg_pq_nat 8 m
  have a2 := lc_pq_mul (invSucc 15) (mq 8) m
  have a3 := jg_pq_resp (show Q.Eqv (invSucc 15 * mq 8) (invSucc 1) by decide) m
  have b1 : Q.Eqv (liPq (invSucc 15) m * invSucc 7 * mq (8 ^ m * (4 * V * (m + 1)) ^ m))
      (invSucc 7 * (mq ((4 * V * (m + 1)) ^ m) * (liPq (invSucc 15) m * mq (8 ^ m)))) := by
    generalize liPq (invSucc 15) m = l
    unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den, Int.natCast_mul]; push_cast; iring
  refine Q.eqv_trans b1 (Q.mul_respects (Q.eqv_refl _) (Q.mul_respects (Q.eqv_refl _) ?_))
  exact Q.eqv_trans (Q.mul_respects (Q.eqv_refl _) (Q.eqv_symm a1)) (Q.eqv_trans a2 a3)

/-- **`‖a_m v_m(y)‖ ≤ K·2^{−m}`** with `K = hdK T U`. -/
theorem dbTerm_bd {w : Nat → Cx} {T U : Nat} (hw : WBd w T) {y : Cx} (hy : R.Le (norm y) (R.ofQ (mq U)))
    (m : Nat) : R.Le (norm (dbTerm w y m)) (R.ofQ (mq (hdK T U) * liPq (invSucc 1) m)) := by
  have hv := dbV_bd hw hy m
  have hq0 := dbA_q_nonneg m
  have habs : R.Eqv (R.abs (hdA m)) (R.ofQ (liPq (invSucc 15) m * invSucc 7) * R.abs (jb m)) :=
    R.eqv_trans (R.abs_mul_eqv _ _) (R.mul_respects (R.abs_of_nonneg (R.ofQ_le hq0)) (R.eqv_refl _))
  have hs := dbm_sg (4 * (T + U ^ 2)) m
  -- ‖a_m v‖ = |a_m|·‖v‖ ≤ q·|b|·X
  refine R.le_trans (R.le_of_eqv (norm_ofR_mul _ _)) (R.le_trans (R.mul_le_mul_left' (R.abs_nonneg _) hv) ?_)
  refine R.le_trans (R.le_of_eqv (R.mul_respects habs (R.eqv_refl _))) ?_
  -- q·|b|·X = (1/8)·(Y·|b|)·2^{−m}
  have e : R.Eqv (R.ofQ (liPq (invSucc 15) m * invSucc 7) * R.abs (jb m) *
      R.ofQ (mq ((2 * (4 * 4 * (T + U ^ 2) * (m + 1))) ^ m)))
      (R.ofQ (invSucc 7 * liPq (invSucc 1) m) * (R.ofQ (mq ((4 * (T + U ^ 2) * (m + 1)) ^ m)) * R.abs (jb m))) := by
    refine R.eqv_trans (RE.eqv [R.abs (jb m)]
      (e1 := .mul (.mul (.const (liPq (invSucc 15) m * invSucc 7)) (.var 0))
        (.const (mq ((2 * (4 * 4 * (T + U ^ 2) * (m + 1))) ^ m))))
      (e2 := .mul (.const (liPq (invSucc 15) m * invSucc 7 * mq ((2 * (4 * 4 * (T + U ^ 2) * (m + 1))) ^ m)))
        (.var 0)) fun v => by
          simp only [RE.ev]; generalize liPq (invSucc 15) m * invSucc 7 = a
          generalize mq ((2 * (4 * 4 * (T + U ^ 2) * (m + 1))) ^ m) = b; generalize v 0 = x
          unfold Q.Eqv; simp only [mul_num, mul_den, Int.natCast_mul]; iring) ?_
    refine R.eqv_trans (R.mul_respects (R.ofQ_eqv (dbd_q16 _ _)) (R.eqv_refl _)) ?_
    refine RE.eqv [R.abs (jb m)]
      (e1 := .mul (.const (invSucc 7 * (mq ((4 * (T + U ^ 2) * (m + 1)) ^ m) * liPq (invSucc 1) m))) (.var 0))
      (e2 := .mul (.const (invSucc 7 * liPq (invSucc 1) m)) (.mul (.const (mq ((4 * (T + U ^ 2) * (m + 1)) ^ m)))
        (.var 0))) fun v => by
          simp only [RE.ev]; generalize mq ((4 * (T + U ^ 2) * (m + 1)) ^ m) = a
          generalize liPq (invSucc 1) m = b; generalize v 0 = x
          unfold Q.Eqv invSucc; simp only [mul_num, mul_den, Int.natCast_mul]; iring
  have hq1 : Q.Le 0 (invSucc 7 * liPq (invSucc 1) m) :=
    Q.mul_nonneg (invSucc_nonneg 7) (ls_pq_nonneg (invSucc_nonneg 1) m)
  have hs' : R.Le (R.ofQ (mq ((4 * (T + U ^ 2) * (m + 1)) ^ m)) * R.abs (jb m)) (R.ofQ (mq (hdK T U))) := hs
  refine R.le_trans (R.le_of_eqv e) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le hq1) hs')
    (R.le_trans (R.le_of_eqv (R.eqv_symm (ofQ_mul2 _ _))) (R.ofQ_le ?_)))
  have hlk : Q.Le 0 (liPq (invSucc 1) m * mq (hdK T U)) :=
    Q.mul_nonneg (ls_pq_nonneg (invSucc_nonneg 1) m) (ofInt_nonneg _)
  have main := Q.mul_le_mul_left' hlk (by decide : Q.Le (invSucc 7) 1)
  have e1 : Q.Eqv (invSucc 7 * liPq (invSucc 1) m * mq (hdK T U)) (liPq (invSucc 1) m * mq (hdK T U) * invSucc 7) := by
    generalize liPq (invSucc 1) m = l; generalize mq (hdK T U) = K
    unfold Q.Eqv; simp only [mul_num, mul_den]; iring
  have e2 : Q.Eqv (liPq (invSucc 1) m * mq (hdK T U) * 1) (mq (hdK T U) * liPq (invSucc 1) m) := by
    generalize liPq (invSucc 1) m = l; generalize mq (hdK T U) = K
    unfold Q.Eqv; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; iring
  exact Q.le_trans (Q.le_of_eqv e1) (Q.le_trans main (Q.le_of_eqv e2))

/-- **`F(y) = Σ_m a_m v_m(y)`** for weights `‖w_k‖ ≤ Tᵏ/k!` and `‖y‖ ≤ U`. -/
def hdF (w : Nat → Cx) (T U : Nat) (hw : WBd w T) (y : Cx) (hy : R.Le (norm y) (R.ofQ (mq U))) : Cx :=
  dbG (dbTerm w y) (hdK T U) (dbTerm_bd hw hy)

theorem dbV_respects (w : Nat → Cx) (m : Nat) {y y' : Cx} (h : Eqv y y') : Eqv (dbV w m y) (dbV w m y') :=
  dsum_respects (fun _ => mul_respects (eqv_refl _) (pow_respects h _)) m

/-- **`F` does not depend on the bound data and respects `≈`.** -/
theorem hdF_congr {w : Nat → Cx} {T U T' U' : Nat} (hw : WBd w T) (hw' : WBd w T') {y y' : Cx}
    (hy : R.Le (norm y) (R.ofQ (mq U))) (hy' : R.Le (norm y') (R.ofQ (mq U'))) (h : Eqv y y') :
    Eqv (hdF w T U hw y hy) (hdF w T' U' hw' y' hy') :=
  dbG_congr _ _ fun m => mul_respects (eqv_refl _) (dbV_respects w m h)

/-! ## The heat weights and `H_t` -/

/-- **The heat weights** `w_k = tᵏ/k!`. -/
def dbHw (t : R) (k : Nat) : Cx := ofR (R.ofQ (tm (mq 1) k)) * pow (ofR t) k

theorem dbHw_bd (t : R) : WBd (dbHw t) (R.bound t) := fun k => by
  have h1 : R.Le (norm (ofR t)) (R.ofQ (mq (R.bound t))) := R.le_of_eqv_of_le (norm_ofR t) (R.abs_le_bound t)
  refine R.le_trans (norm_mul_le _ _) (R.le_trans (prod_hi (R.le_of_eqv (norm_ofRq (tm_nonneg 1 k)))
    (dbd_pow_bd h1 k) (norm_nonneg _) (norm_nonneg _)) (R.le_of_eqv (R.ofQ_eqv ?_)))
  generalize tm (mq 1) k = a
  unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]; iring

/-- **The de Bruijn–Newman heat flow** `H_t(z) = F_t(iz) = Σ_m a_m Σ_k (2m)!/((2m−2k)!k!)·(iz)^{2m−2k}tᵏ`. -/
def Hdb (t : R) (z : Cx) : Cx :=
  hdF (dbHw t) (R.bound t) (cxM (cI * z)) (dbHw_bd t) (cI * z) (norm_le_cxM _)

/-! ## `H_0 = Ξ/8` -/

theorem dbd_hw0_zero (k : Nat) : Eqv (dbHw (R.ofQ 0) (k + 1)) (ofR (R.ofQ 0)) :=
  CE.eqv [ofR (R.ofQ (tm (mq 1) (k + 1))), pow (ofR (R.ofQ 0)) k]
    (e1 := .mul (.var 0) (.mul (.var 1) (.const 0))) (e2 := .const 0) (fun v => by dbc) (fun v => by dbc)

theorem dbd_dsum_head {g : Nat → Cx} (h : ∀ k, Eqv (g (k + 1)) (ofR (R.ofQ 0))) : ∀ N, Eqv (dsum g N) (g 0)
  | 0 => eqv_refl _
  | N + 1 => eqv_trans (add_respects (dbd_dsum_head h N) (h N))
      (CE.eqv [g 0] (e1 := .add (.var 0) (.const 0)) (e2 := .var 0) (fun v => by dbc) (fun v => by dbc))

theorem dbd_ofRq {a b : Q} (h : Q.Eqv a b) : Eqv (ofR (R.ofQ a)) (ofR (R.ofQ b)) := ⟨R.ofQ_eqv h, R.eqv_refl _⟩

theorem dbd_co0 (m : Nat) : Q.Eqv (dbCo m 0) 1 := by
  unfold dbCo; rw [Nat.mul_zero, Nat.sub_zero]; exact tm_fact _

/-- At `t = 0` the heat polynomial is `y^{2m}`. -/
theorem dbV_zero (m : Nat) (y : Cx) : Eqv (dbV (dbHw (R.ofQ 0)) m y) (pow y (2 * m)) := by
  refine eqv_trans (dbd_dsum_head (fun k => ?_) m) ?_
  · exact eqv_trans (mul_respects (mul_respects (eqv_refl _) (dbd_hw0_zero k)) (eqv_refl _))
      (CE.eqv [ofR (R.ofQ (dbCo m (k + 1))), pow y (2 * m - 2 * (k + 1))]
        (e1 := .mul (.mul (.var 0) (.const 0)) (.var 1)) (e2 := .const 0) (fun v => by dbc) (fun v => by dbc))
  · show Eqv (ofR (R.ofQ (dbCo m 0)) * (ofR (R.ofQ (tm (mq 1) 0)) * pow (ofR (R.ofQ 0)) 0) * pow y (2 * m - 2 * 0))
      (pow y (2 * m))
    rw [Nat.mul_zero, Nat.sub_zero]
    exact eqv_trans (mul_respects (mul_respects (dbd_ofRq (dbd_co0 m)) (eqv_refl _)) (eqv_refl _))
      (CE.eqv [pow y (2 * m)] (e1 := .mul (.mul (.const 1) (.mul (.const 1) (.const 1))) (.var 0)) (e2 := .var 0)
        (fun v => by dbc) (fun v => by dbc))

/-- The quarter `1/4`. -/
abbrev dbQ4 : Cx := ofR (R.ofQ (invSucc 3))

/-- Term identity: `a_m y^{2m} = (1/8)·b_m·((y/4)²)ᵐ`. -/
theorem dbd_term0 (y : Cx) (n : Nat) :
    Eqv (dbTerm (dbHw (R.ofQ 0)) y n) (ofR (R.ofQ (invSucc 7)) * (ofR (jb n) * pow (dbQ4 * y * (dbQ4 * y)) n)) := by
  have hh : Eqv (dbQ4 * y * (dbQ4 * y)) (ofR (R.ofQ (invSucc 15)) * (y * y)) :=
    CE.eqv [y] (e1 := .mul (.mul (.const (invSucc 3)) (.var 0)) (.mul (.const (invSucc 3)) (.var 0)))
      (e2 := .mul (.const (invSucc 15)) (.mul (.var 0) (.var 0))) (fun v => by dbc) (fun v => by dbc)
  have hp : Eqv (pow (dbQ4 * y * (dbQ4 * y)) n) (ofR (R.ofQ (liPq (invSucc 15) n)) * pow (y * y) n) :=
    eqv_trans (pow_respects hh n) (eqv_trans (pow_mul _ _ n) (mul_respects (lx_powQ _ n) (eqv_refl _)))
  refine eqv_trans (mul_respects (ofR_mul' _ _) (eqv_trans (dbV_zero n y) (jg_pow2 y n))) ?_
  refine eqv_trans ?_ (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (eqv_symm hp)))
  exact CE.eqv [ofR (jb n), pow (y * y) n]
    (e1 := .mul (.mul (.const (liPq (invSucc 15) n * invSucc 7)) (.var 0)) (.var 1))
    (e2 := .mul (.const (invSucc 7)) (.mul (.var 0) (.mul (.const (liPq (invSucc 15) n)) (.var 1))))
    (fun v => by dbc) (fun v => by dbc)

theorem dbd_inv_anti {a b : Nat} (h : b ≤ a) : Q.Le (invSucc a) (invSucc b) := invSucc_anti h

theorem dbd_q4_bd {y : Cx} {U : Nat} (hy : R.Le (norm y) (R.ofQ (mq U))) : R.Le (norm (dbQ4 * y)) (R.ofQ (mq U)) := by
  refine R.le_trans (R.le_of_eqv (norm_ofR_mul _ _)) (R.le_trans (R.le_trans (rmul_le2
    (R.abs_ofQ_le (by decide : Q.Le (Q.abs (invSucc 3)) 1)) hy (R.ofQ_le (by decide)) (norm_nonneg _))
    (R.le_of_eqv (R.eqv_symm (ofQ_mul2 _ _)))) (R.le_of_eqv (R.ofQ_eqv ?_)))
  unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl]; push_cast; iring

/-- **`F_0(y) = (1/8)·Xi(1/4 + y/4)`**: at `t = 0` the moment series is the Taylor series of `ξ` at `1/2`. -/
theorem dbn_F0 {T U : Nat} (hw : WBd (dbHw (R.ofQ 0)) T) (y : Cx) (hy : R.Le (norm y) (R.ofQ (mq U))) :
    Eqv (hdF (dbHw (R.ofQ 0)) T U hw y hy) (ofR (R.ofQ (invSucc 7)) * Xi (jq + dbQ4 * y)) := by
  refine dbG_eqv_of _ (C := 8 * (2 * (U * U) + 3) * jK U) (fun k => k + 1) fun k N hN => ?_
  have hN' : k + 1 ≤ N := hN
  obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
  have hS := eqv_trans (dsum_respects (dbd_term0 y) (N' + 1)) (dsum_cmul _ _ (N' + 1))
  have hs := jg_ser (dbQ4 * y) (dbd_q4_bd hy) N'
  generalize dsum (fun n => ofR (jb n) * pow (dbQ4 * y * (dbQ4 * y)) n) (N' + 1) = D at hS hs
  generalize Xi (jq + dbQ4 * y) = X at hs ⊢
  have e : Eqv (dsum (dbTerm (dbHw (R.ofQ 0)) y) (N' + 1) + -(ofR (R.ofQ (invSucc 7)) * X))
      (ofR (R.ofQ (invSucc 7)) * -(X + -D)) :=
    eqv_trans (add_respects hS (eqv_refl _)) (CE.eqv [D, X]
      (e1 := .add (.mul (.const (invSucc 7)) (.var 0)) (.neg (.mul (.const (invSucc 7)) (.var 1))))
      (e2 := .mul (.const (invSucc 7)) (.neg (.add (.var 1) (.neg (.var 0))))) (fun v => by dbc) (fun v => by dbc))
  refine R.le_trans (R.le_of_eqv (R.eqv_trans (norm_respects e) (R.eqv_trans (norm_ofR_mul _ _)
    (R.mul_respects (R.eqv_refl _) (norm_neg _))))) ?_
  refine R.le_trans (rmul_le2 (R.abs_ofQ_le (by decide : Q.Le (Q.abs (invSucc 7)) 1)) hs (R.ofQ_le (by decide))
    (norm_nonneg _)) ?_
  refine R.le_trans (R.le_of_eqv (R.eqv_symm (ofQ_mul2 _ _))) ?_
  have hl := jg_pq_half (2 * N' + 1 + 1)
  have hJ : Q.Le 0 (jgC U) := ofInt_nonneg _
  have q1 : Q.Eqv (1 * (jgC U * liPq (invSucc 1) (2 * N' + 1 + 1))) (jgC U * liPq (invSucc 1) (2 * N' + 1 + 1)) := by
    generalize jgC U = a; generalize liPq (invSucc 1) (2 * N' + 1 + 1) = b
    unfold Q.Eqv; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; iring
  refine R.le_trans (R.le_of_eqv (R.ofQ_eqv q1)) (R.le_trans (R.le_of_eqv (ofQ_mul2 _ _)) (R.le_trans
    (R.mul_le_mul_left' (R.ofQ_le hJ) (R.le_trans hl (R.ofQ_le (dbd_inv_anti (a := 2 * N' + 1 + 1) (b := k) (by omega)))))
    (R.le_of_eqv (R.eqv_symm (ofQ_mul2 _ _)))))

/-- **`H_0(z) = (1/8)·Xi(1/4 + iz/4) = Ξ(z/2)/8`** (de Bruijn–Newman normalisation). -/
theorem dbn_H0 (z : Cx) : Eqv (Hdb (R.ofQ 0) z) (ofR (R.ofQ (invSucc 7)) * Xi (jq + dbQ4 * (cI * z))) :=
  dbn_F0 _ _ _

end Cx

end TDLean.Constructive
