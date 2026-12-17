/-
  TDLean.Constructive.CxDBNConv -- **W1217: the moment series depends continuously on the weights, with a rate**
  (de Bruijn plan, Part C, second module).

  For two weight sequences `w, w'` with `‖w_k‖, ‖w'_k‖ ≤ Tᵏ/k!` (`Cx.WBd`) whose difference is small,
  `‖w'_k − w_k‖ ≤ (1/(e+1))·T'ᵏ/k!`, the series `F_w(y) = Σ_m a_m v_m(y)` (`Cx.hdF`, W1215) satisfy

      ‖F_{w'}(y) − F_w(y)‖ ≤ (1/(e+1))·2·hdK T' U        (`‖y‖ ≤ U`).

  This is the convergence step of part C: the Rademacher weights `λ^{2k}c_{n,k}` (`λ² = 2t/n`, W1216) tend to the heat
  weights `tᵏ/k!` with error `O(k²/n)·tᵏ/k! ≤ O(1/n)·(4t)ᵏ/k!`, so the `n`-fold cosine flow of `H_0` tends to `H_t`
  at rate `O(1/n)`, locally uniformly.

  * `Cx.dbv_lin`: `v_m` is linear in the weights; `Cx.dbv_lin_term`;
  * `Cx.dbv_geo`: `‖Σ_{m ≤ N} f_m‖ ≤ 2K` for `‖f_m‖ ≤ K·2^{−m}`; `Cx.dbv_sum_le`: `‖Σ f‖ ≤ 2K`;
  * `Cx.dbv_G_lin`: `Σ c·(f_m − g_m) = c·(Σ f − Σ g)` for `c = E ∈ ℕ`;
  * **`Cx.hdF_close`** (the estimate above).

  Analysis of explicit series. Nothing here concerns zeros of `ξ`; RH is open. Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxDBNRad
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Linearity -/

/-- `v_m` is linear in the weights: `v_m[c·(a − b)] = c·(v_m[a] − v_m[b])`. -/
theorem dbv_lin (c : Cx) (a b : Nat → Cx) (m : Nat) (y : Cx) :
    ∀ N, Eqv (dsum (fun k => ofR (R.ofQ (dbCo m k)) * (c * (a k + -b k)) * pow y (2 * m - 2 * k)) N)
      (c * (dsum (fun k => ofR (R.ofQ (dbCo m k)) * a k * pow y (2 * m - 2 * k)) N +
        -dsum (fun k => ofR (R.ofQ (dbCo m k)) * b k * pow y (2 * m - 2 * k)) N))
  | 0 => CE.eqv [c, a 0, b 0, ofR (R.ofQ (dbCo m 0)), pow y (2 * m - 2 * 0)]
      (e1 := .mul (.mul (.var 3) (.mul (.var 0) (.add (.var 1) (.neg (.var 2))))) (.var 4))
      (e2 := .mul (.var 0) (.add (.mul (.mul (.var 3) (.var 1)) (.var 4)) (.neg (.mul (.mul (.var 3) (.var 2)) (.var 4)))))
      (fun v => by dbc) (fun v => by dbc)
  | N + 1 => by
    refine eqv_trans (add_respects (dbv_lin c a b m y N) (eqv_refl _)) ?_
    exact CE.eqv [c, a (N + 1), b (N + 1), ofR (R.ofQ (dbCo m (N + 1))), pow y (2 * m - 2 * (N + 1)),
        dsum (fun k => ofR (R.ofQ (dbCo m k)) * a k * pow y (2 * m - 2 * k)) N,
        dsum (fun k => ofR (R.ofQ (dbCo m k)) * b k * pow y (2 * m - 2 * k)) N]
      (e1 := .add (.mul (.var 0) (.add (.var 5) (.neg (.var 6))))
        (.mul (.mul (.var 3) (.mul (.var 0) (.add (.var 1) (.neg (.var 2))))) (.var 4)))
      (e2 := .mul (.var 0) (.add (.add (.var 5) (.mul (.mul (.var 3) (.var 1)) (.var 4)))
        (.neg (.add (.var 6) (.mul (.mul (.var 3) (.var 2)) (.var 4))))))
      (fun v => by dbc) (fun v => by dbc)

theorem dbv_lin_term (c : Cx) (a b : Nat → Cx) (y : Cx) (m : Nat) :
    Eqv (dbTerm (fun k => c * (a k + -b k)) y m) (c * (dbTerm a y m + -dbTerm b y m)) :=
  eqv_trans (mul_respects (eqv_refl _) (dbv_lin c a b m y m))
    (CE.eqv [c, ofR (hdA m), dbV a m y, dbV b m y]
      (e1 := .mul (.var 1) (.mul (.var 0) (.add (.var 2) (.neg (.var 3)))))
      (e2 := .mul (.var 0) (.add (.mul (.var 1) (.var 2)) (.neg (.mul (.var 1) (.var 3)))))
      (fun v => by dbc) (fun v => by dbc))

/-! ## Geometric bounds -/

theorem dbv_geo {f : Nat → Cx} {K : Nat} (hf : ∀ n, R.Le (norm (f n)) (R.ofQ (mq K * liPq (invSucc 1) n))) (N : Nat) :
    R.Le (norm (dsum f N)) (R.ofQ (mq (2 * K))) := by
  have t := dbg_tail hf 0 N
  rw [Nat.zero_add] at t
  have e : Eqv (dsum f N) ((dsum f N + -dsum f 0) + f 0) :=
    CE.eqv [dsum f N, f 0] (e1 := .var 0) (e2 := .add (.add (.var 0) (.neg (.var 1))) (.var 1))
      (fun v => by dbc) (fun v => by dbc)
  have h0 : Q.Le 0 (liPq (invSucc 1) N) := ls_pq_nonneg (invSucc_nonneg 1) N
  refine R.le_of_eqv_of_le (norm_respects e) (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add t (hf 0))
    (R.le_trans (R.le_of_eqv R.ofQ_add) (R.ofQ_le ?_))))
  have k1 : Q.Le (mq K * (liPq (invSucc 1) 0 + -liPq (invSucc 1) N)) (mq K * 1) :=
    Q.mul_le_mul_left' (ofInt_nonneg K) (Q.le_trans (sub_le_self' h0) (Q.le_refl _))
  refine Q.le_trans (Q.add_le_add k1 (Q.le_refl _)) (Q.le_of_eqv ?_)
  show Q.Eqv (mq K * 1 + mq K * 1) (mq (2 * K))
  unfold Q.Eqv mq ofInt; simp only [add_num, add_den, mul_num, mul_den, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl, Int.natCast_mul]; push_cast; iring

theorem dbv_sum_le {f : Nat → Cx} {K : Nat} (hf : ∀ n, R.Le (norm (f n)) (R.ofQ (mq K * liPq (invSucc 1) n))) :
    R.Le (norm (dbG f K hf)) (R.ofQ (mq (2 * K))) :=
  dbG_le hf (dbv_geo hf)

theorem dbd_dsum_neg (g : Nat → Cx) : ∀ N, Eqv (dsum (fun n => -g n) N) (-dsum g N)
  | 0 => eqv_refl _
  | N + 1 => eqv_trans (add_respects (dbd_dsum_neg g N) (eqv_refl _))
      (CE.eqv [dsum g N, g (N + 1)] (e1 := .add (.neg (.var 0)) (.neg (.var 1))) (e2 := .neg (.add (.var 0) (.var 1)))
        (fun v => by dbc) (fun v => by dbc))

/-- **Linear combinations of sums**: `Σ c(f − g) = c(Σ f − Σ g)` for `c = E`. -/
theorem dbv_G_lin {f g h : Nat → Cx} {Bf Bg Bh E : Nat}
    (hf : ∀ n, R.Le (norm (f n)) (R.ofQ (mq Bf * liPq (invSucc 1) n)))
    (hg : ∀ n, R.Le (norm (g n)) (R.ofQ (mq Bg * liPq (invSucc 1) n)))
    (hh : ∀ n, R.Le (norm (h n)) (R.ofQ (mq Bh * liPq (invSucc 1) n)))
    (hfg : ∀ n, Eqv (h n) (ofR (R.ofQ (mq E)) * (f n + -g n))) :
    Eqv (dbG h Bh hh) (ofR (R.ofQ (mq E)) * (dbG f Bf hf + -dbG g Bg hg)) := by
  refine dbG_eqv_of hh (C := E * 4) (fun k => dbgμ Bf k + dbgμ Bg k) fun k N hN => ?_
  have hN' : dbgμ Bf k + dbgμ Bg k ≤ N := hN
  have sf := dbG_spec hf k N (by omega)
  have sg := dbG_spec hg k N (by omega)
  have hl : Eqv (dsum h N) (ofR (R.ofQ (mq E)) * (dsum f N + -dsum g N)) := by
    refine eqv_trans (dsum_respects hfg N) (eqv_trans (dsum_cmul _ _ N) (mul_respects (eqv_refl _) ?_))
    exact eqv_trans (dsum_add' _ _ N) (add_respects (eqv_refl _) (dbd_dsum_neg g N))
  have e : Eqv (dsum h N + -(ofR (R.ofQ (mq E)) * (dbG f Bf hf + -dbG g Bg hg)))
      (ofR (R.ofQ (mq E)) * ((dsum f N + -dbG f Bf hf) + -(dsum g N + -dbG g Bg hg))) :=
    eqv_trans (add_respects hl (eqv_refl _)) (CE.eqv [ofR (R.ofQ (mq E)), dsum f N, dsum g N, dbG f Bf hf, dbG g Bg hg]
      (e1 := .add (.mul (.var 0) (.add (.var 1) (.neg (.var 2)))) (.neg (.mul (.var 0) (.add (.var 3) (.neg (.var 4))))))
      (e2 := .mul (.var 0) (.add (.add (.var 1) (.neg (.var 3))) (.neg (.add (.var 2) (.neg (.var 4))))))
      (fun v => by dbc) (fun v => by dbc))
  refine R.le_trans (R.le_of_eqv (R.eqv_trans (norm_respects e) (norm_ofR_mul _ _))) ?_
  refine R.le_trans (R.mul_le_mul_left' (R.abs_nonneg _) (R.le_trans (norm_add_le _ _)
    (R.add_le_add sf (R.le_of_eqv_of_le (norm_neg _) sg)))) ?_
  refine R.le_trans (R.le_of_eqv (R.mul_respects (R.abs_of_nonneg (R.ofQ_le (ofInt_nonneg E))) R.ofQ_add))
    (R.le_trans (R.le_of_eqv (R.eqv_symm (ofQ_mul2 _ _))) (R.le_of_eqv (R.ofQ_eqv ?_)))
  unfold Q.Eqv mq ofInt invSucc; simp only [add_num, add_den, mul_num, mul_den, Int.natCast_mul]; push_cast; iring

/-! ## The estimate -/

theorem dbv_div {X : R} {e B : Nat} (h : R.Le (R.ofQ (mq (e + 1)) * X) (R.ofQ (mq B))) :
    R.Le X (R.ofQ (invSucc e * mq B)) := by
  have h3 := R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg e)) h
  refine R.le_trans (R.le_of_eqv ?_) (R.le_trans h3 (R.le_of_eqv (R.eqv_symm (ofQ_mul2 _ _))))
  refine RE.eqv [X] (e1 := .var 0) (e2 := .mul (.const (invSucc e)) (.mul (.const (mq (e + 1))) (.var 0))) fun v => ?_
  simp only [RE.ev]; generalize v 0 = x
  unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den, show ((1 : Nat) : Int) = 1 from rfl]; push_cast; iring

theorem dbv_hU {w w' : Nat → Cx} {T' e : Nat}
    (hu : ∀ k, R.Le (norm (w' k + -w k)) (R.ofQ (invSucc e * (mq (T' ^ k) * tm (mq 1) k)))) :
    WBd (fun k => ofR (R.ofQ (mq (e + 1))) * (w' k + -w k)) T' := fun k => by
  refine R.le_trans (R.le_of_eqv (norm_ofR_mul _ _)) (R.le_trans (R.mul_le_mul_left' (R.abs_nonneg _) (hu k))
    (R.le_trans (R.le_of_eqv (R.mul_respects (R.abs_of_nonneg (R.ofQ_le (ofInt_nonneg _))) (R.eqv_refl _)))
      (R.le_trans (R.le_of_eqv (R.eqv_symm (ofQ_mul2 _ _))) (R.le_of_eqv (R.ofQ_eqv ?_)))))
  generalize mq (T' ^ k) * tm (mq 1) k = a
  unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den, show ((1 : Nat) : Int) = 1 from rfl]; push_cast; iring

/-- **Continuity of `F_w` in the weights, with a rate.** -/
theorem hdF_close {w w' : Nat → Cx} {T T' U e : Nat} (hw : WBd w T) (hw' : WBd w' T)
    (hu : ∀ k, R.Le (norm (w' k + -w k)) (R.ofQ (invSucc e * (mq (T' ^ k) * tm (mq 1) k))))
    (y : Cx) (hy : R.Le (norm y) (R.ofQ (mq U))) :
    R.Le (norm (hdF w' T U hw' y hy + -hdF w T U hw y hy)) (R.ofQ (invSucc e * mq (2 * hdK T' U))) := by
  have hU := dbv_hU hu
  have hl : Eqv (dbG (dbTerm (fun k => ofR (R.ofQ (mq (e + 1))) * (w' k + -w k)) y) (hdK T' U) (dbTerm_bd hU hy))
      (ofR (R.ofQ (mq (e + 1))) * (hdF w' T U hw' y hy + -hdF w T U hw y hy)) :=
    dbv_G_lin (dbTerm_bd hw' hy) (dbTerm_bd hw hy) (dbTerm_bd hU hy) (fun m => dbv_lin_term _ w' w y m)
  have hb := dbv_sum_le (dbTerm_bd hU hy)
  refine dbv_div (R.le_trans (R.le_of_eqv (R.eqv_symm (R.eqv_trans (norm_ofR_mul _ _)
    (R.mul_respects (R.abs_of_nonneg (R.ofQ_le (ofInt_nonneg _))) (R.eqv_refl _))))) ?_)
  exact R.le_of_eqv_of_le (norm_respects (eqv_symm hl)) hb

end Cx

end TDLean.Constructive
