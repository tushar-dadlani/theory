/-
  TDLean.Constructive.CxDBNSplit -- **W1224: inner and outer roots of the model; the inner roots lie in the
  strip** (de Bruijn plan, Part D, steps 3–4 and 6 assembled).

  The roots `L = Cx.dbsL N e` of the monic model `Cx.dbmL N e` (degree `N+1`, `w = z²`) are split at a radius `r`
  read off rational approximations of the L¹ norm (`Cx.dbsV a = ⌊(‖a‖)₀ + 1⌋`, test `Cx.dbsIn r a`):
  * inner roots have `‖a‖ ≤ r` (`Cx.dbs_in`); **pigeonhole** (`Cx.dbs_pig`): for some `r ∈ [c₀, c₀ + 4n]` every
    other root has `‖a‖ ≥ r + 2` (`Cx.dbs_out`), so conjugated inner and outer roots are `2` apart (`Cx.dbs_gap`);
  * a square root `a` of an inner root has `‖a‖ ≤ U` once `2r ≤ U²` (`Cx.dbs_sqrt_norm`);
  * **`Cx.dbs_strip`**: if the tail of `H_0` beats the lower bound `dbn_low` (`τ² < 1/(K_d 3888^U + 1)`), every
    such `a` has `(Im a)² ≤ (1 + 1/(d+1))²` (by contradiction: off the strip `|H_0(a)|² ≥ 1/(K_d 3888^U + 1)`,
    while `H_0(a)` is within `τ` of the model, which vanishes at `a²`);
  * **`Cx.dbs_inner`**: `V = plin (dbrL Li)` is real (`dbp_real`, `dbrL_real`) and `PStrip V (1 + 1/(d+1))²`.

  The zeros of `ξ` are never data; only roots of polynomials are. Unconditional; RH is open.
  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxDBNModel
import TDLean.Constructive.CxZetaCover
import TDLean.Constructive.CxDBNMonoP

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Reading the norm -/

theorem dbs_u_nonneg (a : Cx) : Q.Le 0 ((norm a).seq 0 + 1) := by
  have h := R.le_trans (norm_nonneg a) (R.upper_seq (norm a) 0)
  refine R.ofQ_le_reflect (R.le_trans h (R.le_of_eqv ?_))
  exact RE.eqv [] (e1 := .add (.const ((norm a).seq 0)) (.const (invSucc 0)))
    (e2 := .const ((norm a).seq 0 + 1)) fun v => by dbq

/-- `⌊(‖a‖)₀ + 1⌋`. -/
def dbsV (a : Cx) : Nat := nfl ((norm a).seq 0 + 1)

/-- The inside test `v(a) + 1 ≤ r`. -/
def dbsIn (r : Nat) (a : Cx) : Bool := decide (dbsV a + 1 ≤ r)

theorem dbs_norm_hi (a : Cx) : R.Le (norm a) (R.ofQ (mq (dbsV a) + 1)) := by
  refine R.le_trans (R.upper_seq (norm a) 0) (R.le_trans (R.le_of_eqv (RE.eqv []
    (e1 := .add (.const ((norm a).seq 0)) (.const (invSucc 0))) (e2 := .const ((norm a).seq 0 + 1)) fun v => by dbq))
    (R.ofQ_le (nfl_spec (dbs_u_nonneg a)).2))

theorem dbs_q_lo {u : Q} {v : Nat} (h : Q.Le (mq v) u) : Q.Le (mq v + -mq 2) (u + -mq 2) :=
  Q.add_le_add h (Q.le_refl _)

theorem dbs_norm_lo (a : Cx) : R.Le (R.ofQ (mq (dbsV a) + -mq 2)) (norm a) := by
  have h := dbs_q_lo (nfl_spec (dbs_u_nonneg a)).1
  have hl := R.lower_seq (norm a) 0
  unfold dbsV
  generalize nfl ((norm a).seq 0 + 1) = v at h
  generalize (norm a).seq 0 = q at h hl
  refine R.le_trans (R.ofQ_le h) (R.le_trans (R.le_of_eqv ?_) hl)
  exact RE.eqv [] (e1 := .const (q + 1 + -mq 2)) (e2 := .add (.const q) (.neg (.const (invSucc 0)))) fun v => by dbq

/-- **Inner roots**: `‖a‖ ≤ r`. -/
theorem dbs_in {r : Nat} {a : Cx} (h : dbsIn r a = true) : R.Le (norm a) (R.ofQ (mq r)) := by
  have h1 : dbsV a + 1 ≤ r := of_decide_eq_true h
  refine R.le_trans (dbs_norm_hi a) (R.ofQ_le ?_)
  generalize dbsV a = v at h1
  unfold Q.Le mq ofInt; simp only [add_num, add_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]
  push_cast; omega

/-- **Outer roots**: `‖a‖ ≥ r + 2` when `v(a) ∉ {r, r+1, r+2, r+3}`. -/
theorem dbs_out {r : Nat} {a : Cx} (h : dbsIn r a = false) (h0 : dbsV a ≠ r) (h1 : dbsV a ≠ r + 1)
    (h2 : dbsV a ≠ r + 2) (h3 : dbsV a ≠ r + 3) : R.Le (R.ofQ (mq (r + 2))) (norm a) := by
  have hn : ¬ (dbsV a + 1 ≤ r) := by
    intro hc; unfold dbsIn at h; rw [decide_eq_true hc] at h; exact Bool.noConfusion h
  refine R.le_trans (R.ofQ_le ?_) (dbs_norm_lo a)
  have hv : r + 4 ≤ dbsV a := by omega
  generalize dbsV a = v at hv
  unfold Q.Le mq ofInt
  simp only [add_num, add_den, neg_num, neg_den]
  push_cast; omega

/-- **Pigeonhole for the radius.** -/
theorem dbs_pig (c0 : Nat) {n : Nat} (L : List Cx) (hL : L.length ≤ n) :
    ∃ i, i ≤ 4 * n ∧ ∀ a, a ∈ L → dbsV a ≠ c0 + i ∧ dbsV a ≠ c0 + i + 1 ∧ dbsV a ≠ c0 + i + 2 ∧
      dbsV a ≠ c0 + i + 3 := by
  obtain ⟨i, hi, hni⟩ := exists_not_mem (4 * n)
    (L.map (fun a => dbsV a - c0) ++ L.map (fun a => dbsV a - 1 - c0) ++ L.map (fun a => dbsV a - 2 - c0) ++
      L.map (fun a => dbsV a - 3 - c0))
    (by simp only [List.length_append, List.length_map]; omega)
  refine ⟨i, hi, fun a ha => ⟨fun e => hni ?_, fun e => hni ?_, fun e => hni ?_, fun e => hni ?_⟩⟩
  · have : dbsV a - c0 = i := by omega
    rw [← this]; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem ha)))
  · have : dbsV a - 1 - c0 = i := by omega
    rw [← this]; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem ha)))
  · have : dbsV a - 2 - c0 = i := by omega
    rw [← this]; exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem ha))
  · have : dbsV a - 3 - c0 = i := by omega
    rw [← this]; exact List.mem_append_right _ (List.mem_map_of_mem ha)

/-- **The gap**: `|ā − o|² ≥ 1` for `‖a‖ ≤ r`, `‖o‖ ≥ r + 2`. -/
theorem dbs_gap {r : Nat} {a o : Cx} (ha : R.Le (norm a) (R.ofQ (mq r))) (ho : R.Le (R.ofQ (mq (r + 2))) (norm o)) :
    R.Le (R.ofQ (invSucc 0)) (normSq (conj a + -o)) := by
  -- `‖ā − o‖ ≥ 2`
  have e1 : Eqv o (conj a + -(conj a + -o)) :=
    CE.eqv [o, conj a] (e1 := .var 0) (e2 := .add (.var 1) (.neg (.add (.var 1) (.neg (.var 0)))))
      (fun v => by dbc) (fun v => by dbc)
  have h1 : R.Le (norm o) (norm a + norm (conj a + -o)) :=
    R.le_of_eqv_of_le (norm_respects e1) (R.le_trans (norm_add_le _ _)
      (R.add_le_add (R.le_of_eqv (norm_conj a)) (R.le_of_eqv (norm_neg _))))
  have h2 : R.Le (R.ofQ (mq 2)) (norm (conj a + -o)) := by
    have h3 := R.le_trans ho (R.le_trans h1 (R.add_le_add ha (R.le_refl _)))
    have h4 := R.add_le_add h3 (R.le_refl (-R.ofQ (mq r)))
    refine R.le_trans (R.le_of_eqv ?_) (R.le_trans h4 (R.le_of_eqv ?_))
    · exact RE.eqv [] (e1 := .const (mq 2)) (e2 := .add (.const (mq (r + 2))) (.neg (.const (mq r)))) fun v => by dbq
    · exact RE.eqv [norm (conj a + -o)] (e1 := .add (.add (.const (mq r)) (.var 0)) (.neg (.const (mq r))))
        (e2 := .var 0) fun v => by dbq
  have h5 := rmul_le2 h2 h2 (R.le_trans (R.ofQ_le (ofInt_nonneg 2)) h2) (R.ofQ_le (ofInt_nonneg 2))
  have h6 := R.le_trans h5 (norm_sq_le_two _)
  -- `4 ≤ 2|·|²` gives `1 ≤ |·|²`
  have h7 := R.mul_le_mul_left' (R.ofQ_le (show Q.Le 0 (invSucc 1) by decide)) h6
  refine R.le_trans (R.le_of_eqv ?_) (R.le_trans (R.le_trans (R.ofQ_le (show Q.Le (invSucc 0) (invSucc 1 * (mq 2 * mq 2))
    by decide)) (R.le_of_eqv ?_)) (R.le_trans h7 (R.le_of_eqv ?_)))
  · exact R.eqv_refl _
  · exact RE.eqv [] (e1 := .const (invSucc 1 * (mq 2 * mq 2))) (e2 := .mul (.const (invSucc 1))
      (.mul (.const (mq 2)) (.const (mq 2)))) fun v => by dbq
  · exact RE.eqv [normSq (conj a + -o)] (e1 := .mul (.const (invSucc 1)) (.mul (.const (mq 2)) (.var 0)))
      (e2 := .var 0) fun v => by dbq

/-- **Square roots of inner roots are in the disc**: `r'·r' = α`, `‖α‖ ≤ r`, `2r ≤ U²` give `‖r'‖ ≤ U`. -/
theorem dbs_sqrt_norm {r U : Nat} (hU : 2 * r ≤ U * U) {α a : Cx} (ha : Eqv (a * a) α)
    (hα : R.Le (norm α) (R.ofQ (mq r))) : R.Le (norm a) (R.ofQ (mq U)) := by
  have h1 : R.Le (normSq a * normSq a) (R.ofQ (mq r) * R.ofQ (mq r)) := by
    refine R.le_of_eqv_of_le (R.eqv_trans (R.eqv_symm (normSq_mul a a)) (normSq_respectsL ha))
      (R.le_trans (normSq_le_norm_sq α) (rmul_le2 hα hα (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _)))
  have h2 := dbn_sqrt_le (normSq_nn a) (R.ofQ_le (ofInt_nonneg r)) h1
  have h3 : R.Le (norm a * norm a) (R.ofQ (mq U) * R.ofQ (mq U)) := by
    refine R.le_trans (norm_sq_le_two a) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 2)) h2) ?_)
    refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq 2)) (.const (mq r)))
      (e2 := .const (mq (2 * r))) fun v => by dbq)) (R.le_trans (R.ofQ_le (jg_mq_nat_le hU)) (R.le_of_eqv ?_))
    exact RE.eqv [] (e1 := .const (mq (U * U))) (e2 := .mul (.const (mq U)) (.const (mq U))) fun v => by dbq
  exact dbn_sqrt_le (norm_nonneg a) (R.ofQ_le (ofInt_nonneg U)) h3

/-! ## The roots of the model -/

/-- The roots of the monic model. -/
def dbsL (N e : Nat) : List Cx := (pfactor (N + 1) (dbmL N e) (dbmL_len N e) (dbmL_lead N e)).1

theorem dbsL_len (N e : Nat) : (dbsL N e).length = N + 1 :=
  (pfactor (N + 1) (dbmL N e) (dbmL_len N e) (dbmL_lead N e)).2.1

theorem dbsL_spec (N e : Nat) (x : Cx) : Eqv (peval (dbmL N e) x) (prodLin (dbsL N e) x) :=
  (pfactor (N + 1) (dbmL N e) (dbmL_len N e) (dbmL_lead N e)).2.2 x

theorem dbmW_respects (N : Nat) {w w' : Cx} (h : Eqv w w') : Eqv (dbmW N w) (dbmW N w') :=
  dsum_respects (fun m => mul_respects (eqv_refl _) (pow_respects h m)) N

/-- The model vanishes at its roots. -/
theorem dbs_root {N e : Nat} (he : R.Le (R.ofQ (invSucc e)) (hdA (N + 1))) {α : Cx} (hα : α ∈ dbsL N e) :
    Eqv (dbmW (N + 1) α) (ofR (R.ofQ 0)) :=
  eqv_trans (eqv_symm (dbmL_eval he α)) (eqv_trans (mul_respects (eqv_refl _)
    (eqv_trans (dbsL_spec N e α) (prodLin_mem _ α hα)))
    (CE.eqv [dbmA (N + 1)] (e1 := .mul (.var 0) (.const 0)) (e2 := .const 0) (fun v => by dbc) (fun v => by dbc)))

theorem dbs_qcontra {a b : Q} (h1 : Q.Le a b) (h2 : Q.Lt b a) : False := by
  unfold Q.Le at h1; unfold Q.Lt at h2
  exact Int.lt_irrefl _ (Int.lt_of_le_of_lt h1 h2)

theorem dbs_sign_sq {y : R} {d c : Nat}
    (hc : R.Le (R.ofQ ((1 + invSucc d) * (1 + invSucc d)) + R.ofQ (invSucc c)) (y * y)) :
    R.Le (R.ofQ (1 + invSucc d)) y ∨ R.Le (R.ofQ (1 + invSucc d)) (-y) := by
  have hq0 : Q.Le 0 (1 + invSucc d) := Q.add_nonneg (by decide) (invSucc_nonneg d)
  have hE : R.Le (R.ofQ (1 + invSucc d) * R.ofQ (1 + invSucc d)) (y * y) := by
    refine R.le_trans (R.le_of_eqv (R.eqv_symm (ofQ_mul2 _ _))) (R.le_trans ?_ hc)
    exact R.le_of_eqv_of_le (RE.eqv [] (e1 := .const ((1 + invSucc d) * (1 + invSucc d)))
      (e2 := .add (.const ((1 + invSucc d) * (1 + invSucc d))) (.const 0)) fun v => by dbq)
      (R.add_le_add (R.le_refl _) (R.ofQ_le (invSucc_nonneg c)))
  have hy2 : R.Le (R.ofQ (invSucc c)) (y * y) := by
    refine R.le_trans ?_ hc
    refine R.le_of_eqv_of_le (RE.eqv [] (e1 := .const (invSucc c)) (e2 := .add (.const 0) (.const (invSucc c)))
      fun v => by dbq) (R.add_le_add (R.ofQ_le (Q.mul_nonneg hq0 hq0)) (R.le_refl _))
  rcases dbn_sign hy2 with ⟨a, ha⟩ | ⟨a, ha⟩
  · exact Or.inl (dbn_sqrt_le (R.ofQ_le hq0) (R.le_trans (R.ofQ_le (invSucc_nonneg a)) ha) hE)
  · refine Or.inr (dbn_sqrt_le (R.ofQ_le hq0) (R.le_trans (R.ofQ_le (invSucc_nonneg a)) ha)
      (R.le_trans hE (R.le_of_eqv ?_)))
    exact RE.eqv [y] (e1 := .mul (.var 0) (.var 0)) (e2 := .mul (.neg (.var 0)) (.neg (.var 0))) fun v => by dbq

theorem dbs_small_aux {K : Nat} {H P : Cx} {τ : Q} (hτ : Q.Le 0 τ)
    (hlow : R.Le (R.ofQ (invSucc K)) (normSq H)) (hP : Eqv P (ofR (R.ofQ 0)))
    (ht : R.Le (norm (P + -H)) (R.ofQ τ)) (hs : Q.Lt (τ * τ) (invSucc K)) : False := by
  have e : Eqv H (-(P + -H) + P) :=
    CE.eqv [H, P] (e1 := .var 0) (e2 := .add (.neg (.add (.var 1) (.neg (.var 0)))) (.var 1))
      (fun v => by dbc) (fun v => by dbc)
  have h1 : R.Le (norm H) (R.ofQ τ) := by
    refine R.le_of_eqv_of_le (norm_respects e) (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add
      (R.le_of_eqv_of_le (norm_neg _) ht) (R.le_of_eqv (norm_zero_eqv hP))) (R.le_of_eqv ?_)))
    exact RE.eqv [] (e1 := .add (.const τ) (.const 0)) (e2 := .const τ) fun v => by dbq
  have h2 := R.le_trans hlow (R.le_trans (normSq_le_norm_sq H) (rmul_le2 h1 h1 (R.ofQ_le hτ) (norm_nonneg _)))
  exact dbs_qcontra (R.ofQ_le_reflect (R.le_trans h2 (R.le_of_eqv (R.eqv_symm (ofQ_mul2 _ _))))) hs

/-- **Square roots of the model's roots lie in the strip**, as soon as the tail beats the lower bound. -/
theorem dbs_strip {N e d U V : Nat} (he : R.Le (R.ofQ (invSucc e)) (hdA (N + 1)))
    (hN : U * U ≤ 2 * (4 * 4 * V * (N + 1 + 1)))
    (hs : Q.Lt ((mq (dbmC (4 * V) (cxM jq + 7)) * liPq (invSucc 1) (N + 1)) *
      (mq (dbmC (4 * V) (cxM jq + 7)) * liPq (invSucc 1) (N + 1))) (invSucc (dbLK d * 3888 ^ U)))
    {α a : Cx} (hα : α ∈ dbsL N e) (ha : Eqv (a * a) α) (hU : R.Le (norm a) (R.ofQ (mq U))) :
    R.Le (a.im * a.im) (R.ofQ ((1 + invSucc d) * (1 + invSucc d))) := by
  refine R.le_of_not_lt fun hlt => ?_
  obtain ⟨c, hc⟩ := dbn_lt_gap hlt
  have hlow := dbn_low hU (dbs_sign_sq hc)
  have hP : Eqv (dbzP (N + 1) a) (ofR (R.ofQ 0)) :=
    eqv_trans (eqv_symm (dbm_zz (N + 1) a)) (eqv_trans (dbmW_respects _ ha) (dbs_root he hα))
  have ht := dbt_H0 hN a hU
  have hτ : Q.Le 0 (mq (dbmC (4 * V) (cxM jq + 7)) * liPq (invSucc 1) (N + 1)) :=
    Q.mul_nonneg (ofInt_nonneg _) (ls_pq_nonneg (invSucc_nonneg 1) _)
  exact dbs_small_aux hτ hlow hP ht hs

/-! ## The inner factor: real, monic, in the strip -/

theorem dbs_not : ∀ {b : Bool}, (!b) = true → b = false
  | false, _ => rfl
  | true, h => Bool.noConfusion h

/-- The inner roots at radius `r`. -/
def dbsLi (N e r : Nat) : List Cx := (dbsL N e).filter (dbsIn r)

/-- **The inner model** `V = plin (dbrL Li)` (in `z`) is real and has its zeros in `(Im z)² ≤ (1 + 1/(d+1))²`,
  given an outer gap at `r`, `2r ≤ U²` and a tail that beats the lower bound. -/
theorem dbs_inner {N e d U V r : Nat} (he : R.Le (R.ofQ (invSucc e)) (hdA (N + 1)))
    (hN : U * U ≤ 2 * (4 * 4 * V * (N + 1 + 1))) (hr : 2 * r ≤ U * U)
    (hs : Q.Lt ((mq (dbmC (4 * V) (cxM jq + 7)) * liPq (invSucc 1) (N + 1)) *
      (mq (dbmC (4 * V) (cxM jq + 7)) * liPq (invSucc 1) (N + 1))) (invSucc (dbLK d * 3888 ^ U)))
    (hout : ∀ a, a ∈ dbsL N e → dbsIn r a = false → R.Le (R.ofQ (mq (r + 2))) (norm a)) :
    PReal (plin (dbrL (dbsLi N e r))) ∧
      PStrip (plin (dbrL (dbsLi N e r))) (R.ofQ ((1 + invSucc d) * (1 + invSucc d))) := by
  have hreal : PReal (plin (dbsLi N e r)) := by
    refine dbp_real (m := dbmL N e) (dbsL_spec N e) (dbmL_real N e) (dbsIn r) (k := 0) fun a o ha ho => ?_
    have ha' := List.mem_filter.mp ha
    have ho' := List.mem_filter.mp ho
    exact dbs_gap (dbs_in ha'.2) (hout o ho'.1 (dbs_not ho'.2))
  refine ⟨dbrL_real hreal, dbrL_strip fun α a hα ha => ?_⟩
  have hα' := List.mem_filter.mp hα
  have haa := dbrS_root ha
  exact dbs_strip he hN hs hα'.1 haa (dbs_sqrt_norm hr haa (dbs_in hα'.2))

end Cx

end TDLean.Constructive
