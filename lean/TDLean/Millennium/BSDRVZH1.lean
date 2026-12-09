import TDLean.Millennium.BSDRVZI7
import TDLean.Millennium.BSDRVZQ4

/-!
# Route T, M1 (piece b5): **the value identity for the real classes** `π (V₀ + (V⁺ + V⁻)) = Re 𝓔(z_{a0})`,
choice-free

For `0 < a < Q` and any `E` with `IsEcal Q a 0 E`:

    **`π (rrV0 + (rsVal⁺ + rsVal⁻)) = Re E`**        (`h_value0`, the hypothesis `hV` of `BSDRVZQ4.jl_hJ_of0`).

* the real row: `π V₀ = π cot(πa/Q)` (`rr_V0_cot`) is real (`h_V0_real`: `V₀ = ρY(e S)`, `conj e = e'`,
  `conj S = S'`) and is the cotangent witness at `z_{a0} = ā/Q` (`h_V0_cot`);
* the rows `v ≡ 0 (mod Q)`: in the block `j = nQ + i` both signs carry only the row `i = Q − 1`
  (`h_ind_pos`, `h_ind_neg`), and the `+` and `−` rows of block `n` are the Hecke rows `z ± (n+1)ω`
  (`h_rowU`, `h_rowV`), so `π(Σ_{j<NQ} V⁺_j + Σ_{j<NQ} V⁻_j) = Re(−2πi Σ_{n<N} Row_n)` (`h_rows0`;
  checked numerically to 1e-13 at `Q = 57`);
* the limits are assembled in `h_finish0` (`ie_tail`, `rc_cot_unique`).

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.BSD.RVZ

open TDLean.Constructive TDLean.Constructive.Cx Q
open TDLean.Millennium.BSD.SX TDLean.Millennium.BSD.SX.CS

set_option linter.style.longLine false
set_option linter.unusedSimpArgs false

/-! ## 1. The real row is real -/

theorem h_ee_conj (x : R) : Eqv (ee x * conj (ee x)) (ofR (R.ofQ 1)) :=
  eqv_trans (mul_respects (eqv_refl _) (conj_ee x)) (eqv_trans (ee_add _ _)
    (eqv_trans (ee_respects (RE.eqv [x] (e1 := .add (.var 0) (.neg (.var 0))) (e2 := .const 0) fun _ => by hkq)) ee_zero))

/-- `−i (e S − e' S') = ρY(e S)` when `conj e = e'` and `S, S'` invert `1 − e`, `1 − e'`. -/
theorem h_real_gen {e e' S S' : Cx} (hc : Eqv (conj e) e') (hS : Eqv ((ofR (R.ofQ 1) + -e) * S) (ofR (R.ofQ 1)))
    (hS' : Eqv ((ofR (R.ofQ 1) + -e') * S') (ofR (R.ofQ 1))) :
    Eqv (-I * (e * S + -(e' * S'))) (ρY (e * S)) := by
  have h1 : Eqv ((ofR (R.ofQ 1) + -e') * conj S) (ofR (R.ofQ 1)) := by
    refine eqv_trans (mul_respects (add_respects (eqv_refl _) (neg_respects (eqv_symm hc))) (eqv_refl _)) ?_
    refine eqv_trans (CE.eqv [e, S] (e1 := .mul (.add (.const 1) (.neg (.conj (.var 0)))) (.conj (.var 1)))
      (e2 := .conj (.mul (.add (.const 1) (.neg (.var 0))) (.var 1))) (fun _ => by hkce) (fun _ => by hkce)) ?_
    exact eqv_trans (ie_conj_respects hS) (conj_ofR' _)
  have h2 : Eqv (conj S) S' := inv_unique h1 hS'
  have h3 : Eqv (e' * S') (conj (e * S)) :=
    eqv_trans (mul_respects (eqv_symm hc) (eqv_symm h2)) (eqv_symm (conj_mul' _ _))
  exact mul_respects (eqv_refl _) (add_respects (eqv_refl _) (neg_respects h3))

/-- `π ρY(Y)` is real. -/
theorem h_re_rho (Y : Cx) : Eqv (ofR (piC * ρY Y).re) (piC * ρY Y) := by
  refine eqv_trans (ie_re_pi _) (mul_respects (eqv_refl _) (eqv_trans (ie_re_half _) ?_))
  exact CE.eqv [Y] (e1 := .mul (.const qhalf) (.add (.mul (.neg .ci) (.add (.var 0) (.neg (.conj (.var 0)))))
      (.conj (.mul (.neg .ci) (.add (.var 0) (.neg (.conj (.var 0))))))))
    (e2 := .mul (.neg .ci) (.add (.var 0) (.neg (.conj (.var 0))))) (fun _ => by hkce) (fun _ => by hkce)

/-- **`π V₀` is real.** -/
theorem h_V0_real {P c : Nat} (hc0 : 0 < c) (hc : c < P + 1) :
    Eqv (ofR (piC * rrV0 hc0 hc).re) (piC * rrV0 hc0 hc) := by
  have hcj : Eqv (conj (ee (R.ofQ (mq c * invSucc P)))) (ee (R.ofQ (mq (P * c) * invSucc P))) :=
    inv_unique (h_ee_conj _) (rr_ee_prod P c)
  have h := h_real_gen hcj (mul_inv _ (rrA hc0 hc)) (mul_inv _ (rrA' hc0 hc))
  have e : Eqv (piC * rrV0 hc0 hc) (piC * ρY (ee (R.ofQ (mq c * invSucc P)) * inv _ (rrA hc0 hc))) :=
    mul_respects (eqv_refl _) h
  exact eqv_trans (ofR_respects' e.1) (eqv_trans (h_re_rho _) (eqv_symm e))

/-! ## 2. The real row is the cotangent at `z_{a0}` -/

theorem h_q2a (q a : Nat) : Q.Eqv (qOver (q + 1) (a : Int)) (mq (2 * a) * invSucc (jP (q + 1))) := by
  rw [ie_jP]
  simp only [qOver, Nat.add_sub_cancel]
  unfold Q.Eqv
  simp only [mul_num, mul_den, mq, ofInt, invSucc]
  push_cast
  ring

theorem h_repZ0 (q : Nat) : repZ (q + 1) 0 = 0 := by
  unfold repZ
  rw [if_pos (by omega)]
  rfl

/-- `e(z_{a0}) = e(2a/2Q)`. -/
theorem h_ez0 (q a : Nat) :
    Eqv (exp (c2pi * zAB (q + 1) a 0)) (ee (R.ofQ (mq (2 * a) * invSucc (jP (q + 1))))) :=
  eqv_trans (exp_respects (mul_respects (eqv_refl _) (rc_zAB_real (h_repZ0 q))))
    (eqv_trans (rc_ee_rep q a) (ee_respects (R.ofQ_eqv (h_q2a q a))))

/-- **The real row is the cotangent witness at `z_{a0}`**, with the inverse of `1 − e(z_{a0})`. -/
theorem h_V0_cot {q a : Nat} (ha0 : 0 < a) (ha : a < q + 1) :
    Eqv ((ofR (R.ofQ 1) + -exp (c2pi * zAB (q + 1) a 0)) * inv _ (rrA (j0_hc0 ha0) (j0_hc ha))) (ofR (R.ofQ 1)) ∧
    Eqv ((piC * rrV0 (j0_hc0 ha0) (j0_hc ha)) * sin (piC * zAB (q + 1) a 0)) (piC * cos (piC * zAB (q + 1) a 0)) := by
  have hz := h_ez0 q a
  have hS : Eqv ((ofR (R.ofQ 1) + -exp (c2pi * zAB (q + 1) a 0)) * inv _ (rrA (j0_hc0 ha0) (j0_hc ha))) (ofR (R.ofQ 1)) :=
    eqv_trans (mul_respects (add_respects (eqv_refl _) (neg_respects hz)) (eqv_refl _)) (mul_inv _ _)
  refine ⟨hS, eqv_trans (mul_respects ?_ (eqv_refl _)) (rc_cot_gen hS)⟩
  refine eqv_trans (rr_V0_cot (j0_hc0 ha0) (j0_hc ha)) ?_
  unfold rcCot
  exact mul_respects (eqv_refl _) (add_respects (eqv_refl _) (mul_respects (eqv_refl _)
    (mul_respects (eqv_symm hz) (eqv_refl _))))

/-! ## 3. Index arithmetic at `b = 0` -/

theorem h_ind_pos {Q : Nat} (hQ : 0 < Q) (n i : Nat) (hi : i < Q) :
    jInd Q 0 (jS Q true (n * Q + i + 1)) = if ((i : Int) + 1 - Q) = 0 then 1 else 0 := by
  refine ie_jInd hQ ((i : Int) + 1 - Q) ((n : Int) + 1 - 2 * ((n * Q + i + 1) / (Q * 2 * 1) : Nat)) ?_ (by omega) (by omega)
  have hm := Nat.mod_add_div (n * Q + i + 1) (Q * 2 * 1)
  unfold jS
  simp only [if_true]
  generalize (n * Q + i + 1) / (Q * 2 * 1) = d at hm ⊢
  generalize (n * Q + i + 1) % (Q * 2 * 1) = s at hm ⊢
  have hz : (s : Int) + (Q : Int) * 2 * 1 * d = n * Q + i + 1 := by exact_mod_cast hm
  push_cast
  linear_combination hz

theorem h_ind_neg {Q : Nat} (hQ : 0 < Q) (n i : Nat) (hi : i < Q) :
    jInd Q 0 (jS Q false (n * Q + i + 1)) = if ((Q : Int) - (i + 1)) = 0 then 1 else 0 := by
  have hm := Nat.mod_add_div (n * Q + i + 1) (Q * 2 * 1)
  have hw := Nat.mod_lt (n * Q + i + 1) (show 0 < Q * 2 * 1 by omega)
  unfold jS
  simp only [Bool.false_eq_true, if_false]
  rw [jmod_sub hw]
  generalize (n * Q + i + 1) / (Q * 2 * 1) = d at hm ⊢
  generalize (n * Q + i + 1) % (Q * 2 * 1) = w at hm hw ⊢
  have hz : (w : Int) + (Q : Int) * 2 * 1 * d = n * Q + i + 1 := by exact_mod_cast hm
  by_cases h0 : w = 0
  · rw [if_pos h0]
    subst h0
    refine ie_jInd hQ ((Q : Int) - (i + 1)) (2 * d - n - 1) ?_ (by omega) (by omega)
    push_cast
    linear_combination -hz
  · rw [if_neg h0]
    refine ie_jInd hQ ((Q : Int) - (i + 1)) (2 * d - n + 1) ?_ (by omega) (by omega)
    have e : (((Q * 2 * 1 - w : Nat)) : Int) = (Q : Int) * 2 * 1 - w := by omega
    rw [e]
    push_cast
    linear_combination -hz

/-- The `+` rows off `i = Q − 1` vanish. -/
theorem h_h0p {q a : Nat} (n i : Nat) (hi : i < q + 1) (hne : i ≠ q) :
    Eqv (rsV (jP (q + 1)) jα0 (jφ_bd (q + 1) a 0 true) (n * (q + 1) + i)) (ofR (R.ofQ 0)) := by
  refine ie_row0 (q + 1) a 0 true _ ?_
  rw [h_ind_pos (by omega) n i hi, if_neg (by omega)]

/-- The `−` rows off `i = Q − 1` vanish. -/
theorem h_h0m {q a : Nat} (n i : Nat) (hi : i < q + 1) (hne : i ≠ q) :
    Eqv (rsV (jP (q + 1)) jα0 (jφ_bd (q + 1) a 0 false) (n * (q + 1) + i)) (ofR (R.ofQ 0)) := by
  refine ie_row0 (q + 1) a 0 false _ ?_
  rw [h_ind_neg (by omega) n i hi, if_neg (by omega)]

theorem h_h1p (q n : Nat) : jInd (q + 1) 0 (jS (q + 1) true (n * (q + 1) + q + 1)) = 1 := by
  rw [h_ind_pos (by omega) n q (by omega), if_pos (by omega)]

theorem h_h1m (q n : Nat) : jInd (q + 1) 0 (jS (q + 1) false (n * (q + 1) + q + 1)) = 1 := by
  rw [h_ind_neg (by omega) n q (by omega), if_pos (by omega)]

/-! ## 4. The rows on the class -/

/-- **The `+` row of block `n`** is the Hecke row at `z + (n+1)ω`. -/
theorem h_rowU {q a : Nat} (hz : hkStrip (zAB (q + 1) a 0)) (n : Nat) :
    Eqv (rsV (jP (q + 1)) jα0 (jφ_bd (q + 1) a 0 true) (n * (q + 1) + q))
      (ρY (hkU (zAB (q + 1) a 0) n * hkS _ (hkGeoH_U hz.1 n))) := by
  obtain ⟨e, he⟩ := ie_repa (q + 1) a
  obtain ⟨T, hT⟩ := ie_r0_pos (Q := q + 1) (by omega) a (n * (q + 1) + q + 1)
  refine ie_rowU (q + 1) a 0 true _ (h_h1p q n) (hkGeoH_U hz.1 n)
    (ie_ptU (q := q) true (repZ (q + 1) a) e T he (ie_rT hT _ rfl) ?_)
  unfold zAB
  rw [h_repZ0]
  exact CE.eqv [Wc] (e1 := .add (.add (.const (qOver (q + 1) (repZ (q + 1) a)))
      (.mul (.const (qOver (q + 1) 0)) (.var 0))) (.mul (.const (mq (n + 1))) (.var 0)))
    (e2 := .add (.const (qOver (q + 1) (repZ (q + 1) a)))
      (.mul (.const (mq (n * (q + 1) + q + 1) * invSucc q)) (.var 0)))
    (fun _ => by simp only [qOver, Nat.add_sub_cancel]; hkce) (fun _ => by simp only [qOver, Nat.add_sub_cancel]; hkce)

/-- **The `−` row of block `n`** is minus the Hecke row at `−z + (n+1)ω`. -/
theorem h_rowV {q a : Nat} (hz : hkStrip (zAB (q + 1) a 0)) (n : Nat) :
    Eqv (rsV (jP (q + 1)) jα0 (jφ_bd (q + 1) a 0 false) (n * (q + 1) + q))
      (-ρY (hkU (-zAB (q + 1) a 0) n * hkS _ (hkGeoH_U (hk_low_neg hz.2) n))) := by
  obtain ⟨e, he⟩ := ie_repa (q + 1) a
  obtain ⟨T, hT⟩ := ie_r0_neg (Q := q + 1) (by omega) a (n * (q + 1) + q + 1)
  refine ie_rowV (q + 1) a 0 false _ (h_h1m q n) (hkGeoH_U (hk_low_neg hz.2) n)
    (ie_ptV (q := q) false (repZ (q + 1) a) e T he (ie_rT' hT _ rfl) ?_)
  unfold zAB
  rw [h_repZ0]
  exact CE.eqv [Wc] (e1 := .add (.neg (.add (.const (qOver (q + 1) (repZ (q + 1) a)))
      (.mul (.const (qOver (q + 1) 0)) (.var 0)))) (.mul (.const (mq (n + 1))) (.var 0)))
    (e2 := .add (.const (qOver (q + 1) (-repZ (q + 1) a)))
      (.mul (.const (mq (n * (q + 1) + q + 1) * invSucc q)) (.var 0)))
    (fun _ => by simp only [qOver, Nat.add_sub_cancel]; hkce) (fun _ => by simp only [qOver, Nat.add_sub_cancel]; hkce)

/-- **The row identity at `b = 0`**: `π(Σ_{j<NQ} V⁺_j + Σ_{j<NQ} V⁻_j) = Re(−2πi Σ_{n<N} Row_n)`. -/
theorem h_rows0 {q a : Nat} (hz : hkStrip (zAB (q + 1) a 0)) (N : Nat) :
    Eqv (piC * (esum (rsV (jP (q + 1)) jα0 (jφ_bd (q + 1) a 0 true)) (N * (q + 1)) +
        esum (rsV (jP (q + 1)) jα0 (jφ_bd (q + 1) a 0 false)) (N * (q + 1))))
      (ofR (-c2pi * esum (hkRow _ hz) N).re) := by
  have hb := ie_blocks (rsV (jP (q + 1)) jα0 (jφ_bd (q + 1) a 0 true)) (q + 1) q (by omega)
    (fun n i hi hne => h_h0p n i hi hne) N
  have hm := ie_blocks (rsV (jP (q + 1)) jα0 (jφ_bd (q + 1) a 0 false)) (q + 1) q (by omega)
    (fun n i hi hne => h_h0m n i hi hne) N
  refine eqv_trans (mul_respects (eqv_refl _) (add_respects hb hm)) ?_
  refine eqv_trans (eqv_symm (eqv_trans (esum_smul _ _ N) (mul_respects (eqv_refl _) (ie_esum_add2 _ _ N)))) ?_
  refine eqv_trans (esum_respects' fun n _ => ?_) (ie_rows_re hz N)
  refine eqv_trans (mul_respects (eqv_refl _) (add_respects (h_rowU hz n) (h_rowV hz n))) ?_
  exact eqv_symm (ie_re_row _ _)

/-! ## 5. Assembly -/

/-- **Assembly** at `b = 0`: from the row identity and a real cotangent witness `π V₀`. -/
theorem h_finish0 {Q a : Nat} {E S0 V0 : Cx} (hz : hkStrip (zAB Q a 0)) (hE : IsEcal Q a 0 E)
    (hS0 : Eqv ((ofR (R.ofQ 1) + -exp (c2pi * zAB Q a 0)) * S0) (ofR (R.ofQ 1)))
    (hV0 : Eqv ((piC * V0) * sin (piC * zAB Q a 0)) (piC * cos (piC * zAB Q a 0)))
    (hV0r : Eqv (ofR (piC * V0).re) (piC * V0))
    (J : Nat → Nat) (hJ : ∀ N, N ≤ J N)
    (hrows : ∀ N, Eqv (piC * (esum (rsV (jP Q) jα0 (jφ_bd Q a 0 true)) (J N) + esum (rsV (jP Q) jα0 (jφ_bd Q a 0 false)) (J N)))
      (ofR (-c2pi * esum (hkRow _ hz) N).re)) :
    Eqv (piC * (V0 + (rsVal (jP Q) jα0 (jφ_bd Q a 0 true) + rsVal (jP Q) jα0 (jφ_bd Q a 0 false)))) (ofR E.re) := by
  obtain ⟨C, hC, hq⟩ := hE
  have hCC : Eqv C (piC * V0) := rc_cot_unique hS0 hC hV0
  have h1 : CvTo (fun N => piC * V0 + piC * (esum (rsV (jP Q) jα0 (jφ_bd Q a 0 true)) (J N) + esum (rsV (jP Q) jα0 (jφ_bd Q a 0 false)) (J N)))
      (piC * V0 + piC * (rsVal (jP Q) jα0 (jφ_bd Q a 0 true) + rsVal (jP Q) jα0 (jφ_bd Q a 0 false))) :=
    cv_add (cv_const _) (cv_mul _ ie_norm_pi (cv_add (cv_comp (cv_dLim (rsV_db (jP Q) jα0 (jφ_bd Q a 0 true))) J hJ)
      (cv_comp (cv_dLim (rsV_db (jP Q) jα0 (jφ_bd Q a 0 false))) J hJ)))
  have h2 := cv_re (ie_tail hz E _ C hq)
  have h3 := cv_unique h1 (cv_congr h2 (fun N => ie_re_split _ hCC _) (eqv_refl _))
    (fun N => add_respects (eqv_symm hV0r) (hrows N))
  refine eqv_trans ?_ h3
  exact CE.eqv [piC, V0, rsVal (jP Q) jα0 (jφ_bd Q a 0 true) + rsVal (jP Q) jα0 (jφ_bd Q a 0 false)]
    (e1 := .mul (.var 0) (.add (.var 1) (.var 2))) (e2 := .add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 2)))
    (fun _ => by hkce) (fun _ => by hkce)

/-- **The value identity for the real classes**: for `0 < a < Q` and every `E` with `IsEcal Q a 0 E`,
`π (V₀ + (V⁺ + V⁻)) = Re E` — the hypothesis `hV` of `BSDRVZQ4.jl_hJ_of0`. -/
theorem h_value0 {Q a : Nat} (ha0 : 0 < a) (ha : a < Q) {E : Cx} (hE : IsEcal Q a 0 E) :
    Eqv (piC * (rrV0 (j0_hc0 ha0) (j0_hc ha) + (rsVal (jP Q) jα0 (jφ_bd Q a 0 true) + rsVal (jP Q) jα0 (jφ_bd Q a 0 false))))
      (ofR E.re) := by
  obtain ⟨q, rfl⟩ : ∃ q, Q = q + 1 := ⟨Q - 1, by omega⟩
  have hz := ie_strip (Q := q + 1) (a := a) (b := 0) (by omega)
  obtain ⟨hS, hV⟩ := h_V0_cot ha0 ha
  exact h_finish0 hz hE hS hV (h_V0_real _ _) (fun N => N * (q + 1))
    (fun N => Nat.le_mul_of_pos_right N (by omega)) (h_rows0 hz)

end TDLean.Millennium.BSD.RVZ

-- guards --

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.h_ee_conj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms h_ee_conj

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.h_real_gen' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms h_real_gen

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.h_re_rho' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms h_re_rho

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.h_V0_real' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms h_V0_real

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.h_q2a' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms h_q2a

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.h_repZ0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms h_repZ0

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.h_ez0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms h_ez0

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.h_V0_cot' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms h_V0_cot

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.h_ind_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms h_ind_pos

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.h_ind_neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms h_ind_neg

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.h_h0p' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms h_h0p

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.h_h0m' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms h_h0m

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.h_h1p' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms h_h1p

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.h_h1m' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms h_h1m

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.h_rowU' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms h_rowU

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.h_rowV' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms h_rowV

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.h_rows0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms h_rows0

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.h_finish0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms h_finish0

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.h_value0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms h_value0
