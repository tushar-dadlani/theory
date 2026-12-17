/-
  TDLean.Constructive.CxDBNModel -- **W1223: the polynomial model of `H_0` in `w = z²` and its tail**
  (de Bruijn plan, Part D, steps 1–2).

  * `Cx.dbmA m = hdA m·(−1)ᵐ`, the model `Cx.dbmW N w = Σ_{m ≤ N} dbmA m·wᵐ`, and **`Cx.dbm_zz`**:
    `dbmW N (z·z) = dbzP N z` (the truncated moment series of `H_0`);
  * **`Cx.dbm_lead_pos`**: `hdA (n+1) ≥ 1/(e+1)` for some `e` (from `jg_gam_pos`), so the model can be made monic:
    `Cx.dbmL N e he` (monic, length `N+2`), **`Cx.dbmL_eval`**: `dbmA (N+1)·dbmL(w) = dbmW (N+1) w`,
    **`Cx.dbmL_real`** (real coefficients);
  * the tail with a **fixed** constant (the order-½ step needs `log(1/tail)` linear in the degree, not the
    `U`-dependent constant of `hdK 0 U`): **`Cx.dbt_term`** (`‖hdA m·y^{2m}‖ ≤ dbmC (4V) c₀·2^{−m}` once
    `U² ≤ 32·V·(m+1)`), `Cx.dbt_tail`, **`Cx.dbt_H0`**: `‖dbzP N z − H_0(z)‖ ≤ dbmC (4V) c₀·2^{−N}` for `‖z‖ ≤ U`,
    `U² ≤ 32·V·(N+1)`.

  Statements about the moment series of `Ξ` (unconditional). RH is open. Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxDBNPeel
import TDLean.Constructive.CxPolyApprox
import TDLean.Constructive.CxLogHolo
import TDLean.Constructive.CxRescale
import TDLean.Constructive.CxJgPos1
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Positivity of the leading coefficient -/

theorem dbm_num_mul {a b : Q} (ha : 0 < a.num) (hb : 0 < b.num) : 0 < (a * b).num := by
  simp only [mul_num]; exact Int.mul_pos ha hb

theorem dbm_liPq_pos {q : Q} (hq : 0 < q.num) : ∀ n, 0 < (liPq q n).num
  | 0 => by show 0 < (1 : Q).num; decide
  | n + 1 => dbm_num_mul (dbm_liPq_pos hq n) hq

theorem dbm_tm_pos : ∀ n, 0 < (tm (mq 1) n).num
  | 0 => by decide
  | n + 1 => dbm_num_mul (dbm_num_mul (dbm_tm_pos n) (by decide)) (by simp only [invSucc]; decide)

theorem dbm_jb_eq (n : Nat) :
    R.Eqv (R.ofQ (tm (mq 1) n * invSucc 7 * liPq (mq 4) n) * jgam n) (jb n) := by
  show R.Eqv (R.ofQ (tm (mq 1) n * invSucc 7 * liPq (mq 4) n) *
    (R.ofQ (mq (8 * fact n) * liPq (invSucc 3) n) * jb n)) (jb n)
  refine R.eqv_trans (RE.eqv [jb n] (e1 := .mul (.const (tm (mq 1) n * invSucc 7 * liPq (mq 4) n))
      (.mul (.const (mq (8 * fact n) * liPq (invSucc 3) n)) (.var 0)))
    (e2 := .mul (.const ((tm (mq 1) n * invSucc 7 * liPq (mq 4) n) * (mq (8 * fact n) * liPq (invSucc 3) n)))
      (.var 0)) fun v => by
        simp only [RE.ev]; generalize tm (mq 1) n * invSucc 7 * liPq (mq 4) n = a
        generalize mq (8 * fact n) * liPq (invSucc 3) n = b; generalize v 0 = x
        unfold Q.Eqv; simp only [mul_num, mul_den, Int.natCast_mul]; iring)
    (R.eqv_trans (R.mul_respects (R.ofQ_eqv (dbm_inv_q n)) (R.eqv_refl _))
      (RE.eqv [jb n] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by qrc))

/-- **The leading coefficient is apart from `0`.** -/
theorem dbm_lead_pos (N : Nat) : ∃ e, R.Le (R.ofQ (invSucc e)) (hdA (N + 1)) := by
  obtain ⟨e, he⟩ := jg_gam_pos N
  have hr0 : Q.Le 0 (tm (mq 1) (N + 1) * invSucc 7 * liPq (mq 4) (N + 1)) :=
    Q.mul_nonneg (Q.mul_nonneg (tm_nonneg 1 _) (invSucc_nonneg 7)) (ls_pq_nonneg (ofInt_nonneg 4) _)
  have hc0 : Q.Le 0 (liPq (invSucc 15) (N + 1) * invSucc 7) := dbA_q_nonneg (N + 1)
  generalize hr : tm (mq 1) (N + 1) * invSucc 7 * liPq (mq 4) (N + 1) = r at hr0
  generalize hc : liPq (invSucc 15) (N + 1) * invSucc 7 = c at hc0
  have hrp : 0 < r.num := by
    rw [← hr]; exact dbm_num_mul (dbm_num_mul (dbm_tm_pos _) (by simp only [invSucc]; decide))
      (dbm_liPq_pos (by decide) _)
  have hcp : 0 < c.num := by
    rw [← hc]; exact dbm_num_mul (dbm_liPq_pos (by simp only [invSucc]; decide) _) (by simp only [invSucc]; decide)
  have hg : Q.Lt 0 (c * r * invSucc e) := by
    unfold Q.Lt; simp only [show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl, Int.zero_mul]
    have := dbm_num_mul (dbm_num_mul hcp hrp) (show 0 < (invSucc e).num by simp only [invSucc]; decide)
    omega
  refine ⟨_, R.le_trans (R.ofQ_le (dbn_qpos hg)) ?_⟩
  have hj := dbm_jb_eq (N + 1)
  rw [hr] at hj
  have h1 : R.Le (R.ofQ (c * r * invSucc e)) (R.ofQ c * (R.ofQ r * jgam (N + 1))) := by
    refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (c * r * invSucc e))
      (e2 := .mul (.const c) (.mul (.const r) (.const (invSucc e)))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, Int.natCast_mul]; iring)) ?_
    exact R.mul_le_mul_left' (R.ofQ_le hc0) (R.mul_le_mul_left' (R.ofQ_le hr0) he)
  refine R.le_trans h1 (R.le_of_eqv ?_)
  show R.Eqv (R.ofQ c * (R.ofQ r * jgam (N + 1))) (R.ofQ (liPq (invSucc 15) (N + 1) * invSucc 7) * jb (N + 1))
  rw [hc]; exact R.mul_respects (R.eqv_refl _) hj

/-! ## The model in `w = z²` -/

/-- The coefficient `hdA m·(−1)ᵐ`. -/
def dbmA (m : Nat) : Cx := ofR (hdA m) * pow (-(ofR (R.ofQ 1))) m

/-- **The model** `Σ_{m ≤ N} hdA m·(−w)ᵐ`. -/
def dbmW (N : Nat) (w : Cx) : Cx := dsum (fun m => dbmA m * pow w m) N

theorem dbm_cI2 (z : Cx) : Eqv (pow (cI * z) 2) (-(ofR (R.ofQ 1)) * (z * z)) := by
  have hc : Eqv (cI * cI) (-(ofR (R.ofQ 1))) :=
    ⟨RE.eqv [] (e1 := .add (.mul (.const 0) (.const 0)) (.neg (.mul (.const 1) (.const 1)))) (e2 := .neg (.const 1))
      fun v => by dbq,
     RE.eqv [] (e1 := .add (.mul (.const 0) (.const 1)) (.mul (.const 1) (.const 0))) (e2 := .neg (.const 0))
      fun v => by dbq⟩
  show Eqv (ofR (R.ofQ 1) * (cI * z) * (cI * z)) _
  refine eqv_trans (CE.eqv [cI, z] (e1 := .mul (.mul (.const 1) (.mul (.var 0) (.var 1))) (.mul (.var 0) (.var 1)))
    (e2 := .mul (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) (fun v => by dbc) (fun v => by dbc)) ?_
  exact mul_respects hc (eqv_refl _)

/-- **`dbmW N (z·z) = dbzP N z`.** -/
theorem dbm_zz (N : Nat) (z : Cx) : Eqv (dbmW N (z * z)) (dbzP N z) :=
  dsum_respects (fun m => by
    show Eqv (ofR (hdA m) * pow (-(ofR (R.ofQ 1))) m * pow (z * z) m) (ofR (hdA m) * pow (cI * z) (2 * m))
    refine eqv_trans ?_ (mul_respects (eqv_refl _) (eqv_symm (eqv_trans (pow_mulN (cI * z) 2 m)
      (eqv_trans (pow_respects (dbm_cI2 z) m) (pow_mul _ _ m)))))
    exact CE.eqv [ofR (hdA m), pow (-(ofR (R.ofQ 1))) m, pow (z * z) m]
      (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2)) (e2 := .mul (.var 0) (.mul (.var 1) (.var 2)))
      (fun v => by dbc) (fun v => by dbc)) N

/-! ## The monic model -/

theorem dbm_pm1sq : ∀ N, Eqv (pow (-(ofR (R.ofQ 1))) N * pow (-(ofR (R.ofQ 1))) N) (ofR (R.ofQ 1))
  | 0 => CE.eqv [] (e1 := .mul (.const 1) (.const 1)) (e2 := .const 1) (fun v => by dbc) (fun v => by dbc)
  | N + 1 => by
    have ih := dbm_pm1sq N
    show Eqv (pow (-(ofR (R.ofQ 1))) N * -(ofR (R.ofQ 1)) * (pow (-(ofR (R.ofQ 1))) N * -(ofR (R.ofQ 1)))) _
    refine eqv_trans (CE.eqv [pow (-(ofR (R.ofQ 1))) N]
      (e1 := .mul (.mul (.var 0) (.neg (.const 1))) (.mul (.var 0) (.neg (.const 1))))
      (e2 := .mul (.var 0) (.var 0)) (fun v => by dbc) (fun v => by dbc)) ih

/-- The inverse of the leading coefficient. -/
def dbmK (N e : Nat) : Cx := ofR (R.invC e (hdA (N + 1))) * pow (-(ofR (R.ofQ 1))) (N + 1)

theorem dbm_ofR_mul (a b : R) : Eqv (ofR a * ofR b) (ofR (a * b)) :=
  ⟨RE.eqv [a, b] (e1 := .add (.mul (.var 0) (.var 1)) (.neg (.mul (.const 0) (.const 0)))) (e2 := .mul (.var 0) (.var 1))
      fun v => by dbq,
    RE.eqv [a, b] (e1 := .add (.mul (.var 0) (.const 0)) (.mul (.const 0) (.var 1))) (e2 := .const 0) fun v => by dbq⟩

theorem dbmK_inv {N e : Nat} (he : R.Le (R.ofQ (invSucc e)) (hdA (N + 1))) :
    Eqv (dbmA (N + 1) * dbmK N e) (ofR (R.ofQ 1)) := by
  have h1 : Eqv (ofR (hdA (N + 1)) * ofR (R.invC e (hdA (N + 1)))) (ofR (R.ofQ 1)) :=
    eqv_trans (dbm_ofR_mul _ _) ⟨R.mul_invC he, R.eqv_refl _⟩
  unfold dbmA dbmK
  refine eqv_trans (CE.eqv [ofR (hdA (N + 1)), ofR (R.invC e (hdA (N + 1))), pow (-(ofR (R.ofQ 1))) (N + 1)]
    (e1 := .mul (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 2)))
    (e2 := .mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 2))) (fun v => by dbc) (fun v => by dbc)) ?_
  exact eqv_trans (mul_respects h1 (dbm_pm1sq _))
    (CE.eqv [] (e1 := .mul (.const 1) (.const 1)) (e2 := .const 1) (fun v => by dbc) (fun v => by dbc))

/-- **The monic model** of degree `N+1`. -/
def dbmL (N e : Nat) : List Cx := pscale (dbmK N e) (tlist dbmA (N + 1)) ++ [ofR (R.ofQ 1)]

theorem dbmL_len (N e : Nat) : (dbmL N e).length = N + 1 + 1 := by
  unfold dbmL; rw [List.length_append, pscale_length, tlist_length]; rfl

theorem dbmL_lead (N e : Nat) : Eqv (pcoef (dbmL N e) (N + 1)) (ofR (R.ofQ 1)) := by
  unfold dbmL
  have h := pcoef_snoc (pscale (dbmK N e) (tlist dbmA (N + 1))) (ofR (R.ofQ 1))
  rw [pscale_length, tlist_length] at h
  rw [h]; exact eqv_refl _

theorem dbm_esum_dsum (f : Nat → Cx) (N : Nat) : Eqv (dsum f N) (esum f N + f N) := by
  refine eqv_trans (dsum_esum f N) (eqv_refl _)

/-- **`dbmA (N+1)·dbmL(w) = dbmW (N+1) w`.** -/
theorem dbmL_eval {N e : Nat} (he : R.Le (R.ofQ (invSucc e)) (hdA (N + 1))) (w : Cx) :
    Eqv (dbmA (N + 1) * peval (dbmL N e) w) (dbmW (N + 1) w) := by
  have e1 : Eqv (peval (dbmL N e) w) (dbmK N e * esum (fun n => pow w n * dbmA n) (N + 1) +
      ofR (R.ofQ 1) * pow w (N + 1)) := by
    unfold dbmL
    have h := peval_snoc (pscale (dbmK N e) (tlist dbmA (N + 1))) (ofR (R.ofQ 1)) w
    rw [pscale_length, tlist_length] at h
    exact eqv_trans h (add_respects (eqv_trans (peval_pscale _ _ w)
      (mul_respects (eqv_refl _) (peval_tlist dbmA w (N + 1)))) (eqv_refl _))
  have e2 : Eqv (dbmW (N + 1) w) (esum (fun n => pow w n * dbmA n) (N + 1) + dbmA (N + 1) * pow w (N + 1)) := by
    unfold dbmW
    refine eqv_trans (dsum_esum _ (N + 1)) ?_
    show Eqv (esum (fun m => dbmA m * pow w m) (N + 1) + dbmA (N + 1) * pow w (N + 1)) _
    refine add_respects ?_ (eqv_refl _)
    exact dbm_esum_resp (fun n => mul_comm _ _) (N + 1)
  refine eqv_trans (mul_respects (eqv_refl _) e1) (eqv_trans ?_ (eqv_symm e2))
  have hk := dbmK_inv he
  refine eqv_trans (CE.eqv [dbmA (N + 1), dbmK N e, esum (fun n => pow w n * dbmA n) (N + 1), pow w (N + 1)]
    (e1 := .mul (.var 0) (.add (.mul (.var 1) (.var 2)) (.mul (.const 1) (.var 3))))
    (e2 := .add (.mul (.mul (.var 0) (.var 1)) (.var 2)) (.mul (.var 0) (.var 3))) (fun v => by dbc) (fun v => by dbc)) ?_
  refine eqv_trans (add_respects (mul_respects hk (eqv_refl _)) (eqv_refl _)) ?_
  exact add_respects (CE.eqv [esum (fun n => pow w n * dbmA n) (N + 1)] (e1 := .mul (.const 1) (.var 0))
    (e2 := .var 0) (fun v => by dbc) (fun v => by dbc)) (eqv_refl _)

where
  dbm_esum_resp {f g : Nat → Cx} (h : ∀ n, Eqv (f n) (g n)) : ∀ N, Eqv (esum f N) (esum g N)
    | 0 => eqv_refl _
    | N + 1 => add_respects (dbm_esum_resp h N) (h N)

/-! ## Reality of the monic model -/

theorem dbm_real_of : ∀ (p : List Cx), (∀ c, c ∈ p → Eqv (conj c) c) → PReal p
  | [], _ => fun x => CE.eqv [] (e1 := .const 0) (e2 := .conj (.const 0)) (fun v => by dbc) (fun v => by dbc)
  | a :: p, h => fun x => by
    have ih := dbm_real_of p (fun c hc => h c (List.mem_cons_of_mem _ hc)) x
    have ha := h a List.mem_cons_self
    show Eqv (a + conj x * peval p (conj x)) (conj (a + x * peval p x))
    refine eqv_trans (add_respects (eqv_symm ha) (mul_respects (eqv_refl _) ih)) ?_
    exact CE.eqv [a, x, peval p x] (e1 := .add (.conj (.var 0)) (.mul (.conj (.var 1)) (.conj (.var 2))))
      (e2 := .conj (.add (.var 0) (.mul (.var 1) (.var 2)))) (fun v => by dbc) (fun v => by dbc)

theorem dbm_conj_ofR (r : R) : Eqv (conj (ofR r)) (ofR r) :=
  ⟨R.eqv_refl _, RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun v => by dbq⟩

theorem dbm_conj_pm1 (N : Nat) : Eqv (conj (pow (-(ofR (R.ofQ 1))) N)) (pow (-(ofR (R.ofQ 1))) N) :=
  eqv_trans (conj_pow _ N) (pow_respects (CE.eqv [] (e1 := .conj (.neg (.const 1))) (e2 := .neg (.const 1))
    (fun v => by dbc) (fun v => by dbc)) N)

theorem dbm_conj_rp (r : R) (N : Nat) : Eqv (conj (ofR r * pow (-(ofR (R.ofQ 1))) N)) (ofR r * pow (-(ofR (R.ofQ 1))) N) :=
  eqv_trans (conj_mul' _ _) (mul_respects (dbm_conj_ofR r) (dbm_conj_pm1 N))

theorem dbm_mem_tlist {a : Nat → Cx} : ∀ {N : Nat} {c : Cx}, c ∈ tlist a N → ∃ n, c = a n
  | 0, _, h => nomatch h
  | N + 1, c, h => by
    rcases List.mem_append.mp h with h1 | h1
    · exact dbm_mem_tlist h1
    · exact ⟨N, List.mem_singleton.mp h1⟩

theorem dbm_mem_pscale {k : Cx} : ∀ {p : List Cx} {c : Cx}, c ∈ pscale k p → ∃ a, a ∈ p ∧ c = k * a
  | [], _, h => nomatch h
  | a :: p, c, h => by
    rcases List.mem_cons.mp h with h1 | h1
    · exact ⟨a, List.mem_cons_self, h1⟩
    · obtain ⟨b, hb, rfl⟩ := dbm_mem_pscale h1
      exact ⟨b, List.mem_cons_of_mem _ hb, rfl⟩

/-- **The monic model is real.** -/
theorem dbmL_real (N e : Nat) : PReal (dbmL N e) := by
  refine dbm_real_of _ fun c hc => ?_
  rcases List.mem_append.mp hc with h1 | h1
  · obtain ⟨a, ha, rfl⟩ := dbm_mem_pscale h1
    obtain ⟨n, rfl⟩ := dbm_mem_tlist ha
    exact eqv_trans (conj_mul' _ _) (mul_respects (dbm_conj_rp _ _) (dbm_conj_rp _ _))
  · rw [List.mem_singleton.mp h1]; exact dbm_conj_ofR _

/-! ## The tail with a fixed constant -/

/-- **One term**: `‖hdA m·y^{2m}‖ ≤ dbmC (4V) c₀·2^{−m}` once `U² ≤ 32·V·(m+1)`. -/
theorem dbt_term {V U m : Nat} (hU : U * U ≤ 2 * (4 * 4 * V * (m + 1))) {y : Cx}
    (hy : R.Le (norm y) (R.ofQ (mq U))) :
    R.Le (norm (ofR (hdA m) * pow y (2 * m))) (R.ofQ (mq (dbmC (4 * V) (cxM jq + 7)) * liPq (invSucc 1) m)) := by
  have hv : R.Le (norm (pow y (2 * m))) (R.ofQ (mq ((2 * (4 * 4 * V * (m + 1))) ^ m))) := by
    refine R.le_trans (dbd_pow_bd hy (2 * m)) (R.ofQ_le (jg_mq_nat_le ?_))
    rw [Nat.pow_mul, Nat.pow_two]; exact Nat.pow_le_pow_left hU m
  have hq0 := dbA_q_nonneg m
  have habs : R.Eqv (R.abs (hdA m)) (R.ofQ (liPq (invSucc 15) m * invSucc 7) * R.abs (jb m)) :=
    R.eqv_trans (R.abs_mul_eqv _ _) (R.mul_respects (R.abs_of_nonneg (R.ofQ_le hq0)) (R.eqv_refl _))
  have hs := dbm_sg (4 * V) m
  refine R.le_trans (R.le_of_eqv (norm_ofR_mul _ _)) (R.le_trans (R.mul_le_mul_left' (R.abs_nonneg _) hv) ?_)
  refine R.le_trans (R.le_of_eqv (R.mul_respects habs (R.eqv_refl _))) ?_
  have e : R.Eqv (R.ofQ (liPq (invSucc 15) m * invSucc 7) * R.abs (jb m) *
      R.ofQ (mq ((2 * (4 * 4 * V * (m + 1))) ^ m)))
      (R.ofQ (invSucc 7 * liPq (invSucc 1) m) * (R.ofQ (mq ((4 * V * (m + 1)) ^ m)) * R.abs (jb m))) := by
    refine R.eqv_trans (RE.eqv [R.abs (jb m)]
      (e1 := .mul (.mul (.const (liPq (invSucc 15) m * invSucc 7)) (.var 0))
        (.const (mq ((2 * (4 * 4 * V * (m + 1))) ^ m))))
      (e2 := .mul (.const (liPq (invSucc 15) m * invSucc 7 * mq ((2 * (4 * 4 * V * (m + 1))) ^ m)))
        (.var 0)) fun v => by
          simp only [RE.ev]; generalize liPq (invSucc 15) m * invSucc 7 = a
          generalize mq ((2 * (4 * 4 * V * (m + 1))) ^ m) = b; generalize v 0 = x
          unfold Q.Eqv; simp only [mul_num, mul_den, Int.natCast_mul]; iring) ?_
    refine R.eqv_trans (R.mul_respects (R.ofQ_eqv (dbd_q16 _ _)) (R.eqv_refl _)) ?_
    refine RE.eqv [R.abs (jb m)]
      (e1 := .mul (.const (invSucc 7 * (mq ((4 * V * (m + 1)) ^ m) * liPq (invSucc 1) m))) (.var 0))
      (e2 := .mul (.const (invSucc 7 * liPq (invSucc 1) m)) (.mul (.const (mq ((4 * V * (m + 1)) ^ m)))
        (.var 0))) fun v => by
          simp only [RE.ev]; generalize mq ((4 * V * (m + 1)) ^ m) = a
          generalize liPq (invSucc 1) m = b; generalize v 0 = x
          unfold Q.Eqv invSucc; simp only [mul_num, mul_den, Int.natCast_mul]; iring
  have hq1 : Q.Le 0 (invSucc 7 * liPq (invSucc 1) m) :=
    Q.mul_nonneg (invSucc_nonneg 7) (ls_pq_nonneg (invSucc_nonneg 1) m)
  have hs' : R.Le (R.ofQ (mq ((4 * V * (m + 1)) ^ m)) * R.abs (jb m)) (R.ofQ (mq (dbmC (4 * V) (cxM jq + 7)))) := hs
  refine R.le_trans (R.le_of_eqv e) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le hq1) hs')
    (R.le_trans (R.le_of_eqv (R.eqv_symm (ofQ_mul2 _ _))) (R.ofQ_le ?_)))
  generalize dbmC (4 * V) (cxM jq + 7) = K
  have hlk : Q.Le 0 (liPq (invSucc 1) m * mq K) :=
    Q.mul_nonneg (ls_pq_nonneg (invSucc_nonneg 1) m) (ofInt_nonneg _)
  have main := Q.mul_le_mul_left' hlk (by decide : Q.Le (invSucc 7) 1)
  have e1 : Q.Eqv (invSucc 7 * liPq (invSucc 1) m * mq K) (liPq (invSucc 1) m * mq K * invSucc 7) := by
    generalize liPq (invSucc 1) m = l; generalize mq K = K
    unfold Q.Eqv; simp only [mul_num, mul_den]; iring
  have e2 : Q.Eqv (liPq (invSucc 1) m * mq K * 1) (mq K * liPq (invSucc 1) m) := by
    generalize liPq (invSucc 1) m = l; generalize mq K = K
    unfold Q.Eqv; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; iring
  exact Q.le_trans (Q.le_of_eqv e1) (Q.le_trans main (Q.le_of_eqv e2))

/-- Partial sums from `N` on, for terms dominated by `C·2^{−n}` beyond `N`. -/
theorem dbt_tail {f : Nat → Cx} {C N : Nat}
    (hf : ∀ n, N ≤ n → R.Le (norm (f n)) (R.ofQ (mq C * liPq (invSucc 1) n))) : ∀ d,
    R.Le (norm (dsum f (N + d) + -dsum f N)) (R.ofQ (mq C * (liPq (invSucc 1) N + -liPq (invSucc 1) (N + d))))
  | 0 => dbg_tail0 f C N
  | d + 1 => dbg_tail1 (dbt_tail hf d) (hf _ (by omega))

theorem dbt_aux {K N k : Nat} {P0 H P : Cx} {X : Q}
    (h1 : R.Le (norm (P + -P0)) (R.ofQ (mq K * (liPq (invSucc 1) N + -X))))
    (h2 : R.Le (norm (P + -H)) (R.ofQ (invSucc k + invSucc k))) (hX : Q.Le 0 X) :
    R.Le (norm (P0 + -H)) (R.ofQ (mq K * liPq (invSucc 1) N) + R.ofQ (ofInt ((2 : Nat) : Int) * invSucc k)) := by
  have hC : Q.Le 0 (mq K) := ofInt_nonneg _
  have h1' : R.Le (norm (P + -P0)) (R.ofQ (mq K * liPq (invSucc 1) N)) :=
    R.le_trans h1 (R.ofQ_le (Q.mul_le_mul_left' hC (sub_le_self' hX)))
  have e : Eqv (P0 + -H) (-(P + -P0) + (P + -H)) :=
    CE.eqv [P0, H, P] (e1 := .add (.var 0) (.neg (.var 1)))
      (e2 := .add (.neg (.add (.var 2) (.neg (.var 0)))) (.add (.var 2) (.neg (.var 1)))) (fun v => by dbc) (fun v => by dbc)
  refine R.le_of_eqv_of_le (norm_respects e) (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add
    (R.le_of_eqv_of_le (norm_neg _) h1') h2) (R.le_of_eqv ?_)))
  generalize mq K * liPq (invSucc 1) N = a
  exact RE.eqv [] (e1 := .add (.const a) (.const (invSucc k + invSucc k)))
    (e2 := .add (.const a) (.const (ofInt ((2 : Nat) : Int) * invSucc k))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv ofInt invSucc; simp only [add_num, add_den, mul_num, mul_den]; push_cast; iring

/-- **The tail of `H_0` with a fixed constant**: for `‖z‖ ≤ U` and `U² ≤ 32·V·(N+1)`,
  `‖dbzP N z − H_0(z)‖ ≤ dbmC (4V) c₀·2^{−N}`. -/
theorem dbt_H0 {V U N : Nat} (hN : U * U ≤ 2 * (4 * 4 * V * (N + 1))) (z : Cx)
    (hz : R.Le (norm z) (R.ofQ (mq U))) :
    R.Le (norm (dbzP N z + -Hdb (R.ofQ 0) z))
      (R.ofQ (mq (dbmC (4 * V) (cxM jq + 7)) * liPq (invSucc 1) N)) := by
  have hy := dbz_norm_cI z hz
  have hf : ∀ n, N ≤ n → R.Le (norm (ofR (hdA n) * pow (cI * z) (2 * n)))
      (R.ofQ (mq (dbmC (4 * V) (cxM jq + 7)) * liPq (invSucc 1) n)) := fun n hn =>
    dbt_term (Nat.le_trans hN (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega)))) hy
  refine R.le_of_le_add_small (c := 2) fun k => ?_
  have h1 := dbt_tail hf (dbgμ (hdK (R.bound (R.ofQ 0)) U) k)
  have h2 := dbz_tail (U := U) (k := k) (M := N + dbgμ (hdK (R.bound (R.ofQ 0)) U) k) (Nat.le_add_left _ _) z hz
  exact dbt_aux h1 h2 (ls_pq_nonneg (invSucc_nonneg 1) _)

end Cx

end TDLean.Constructive
