import TDLean.Millennium.BSDRVZP3

/-!
# Route T, M1, piece (b3), part 3: **`∫_ℝ Σ_j Σ_m φ_{jm} β_m f_{α_j, β_m} = Σ_j Σ_m φ_{jm} e^{−2π α_j β_m}`**, choice-free

The `F#` part of the class Mellin integral (`docs/rvz_scoping.md` §4.1, T1a). After the row-wise Poisson sum
(`BSDRVZP1.rp_row`) the trace-weighted class theta, in the Mellin variable `t`, is a double series of `K_{1/2}`
integrands: rows `j` with heights `α_j`, dual frequencies `β_m = (m+1)/(E+1)`, bounded phases `φ_{jm}`. Here, for

* `α_j ≥ (j+1)/(D+1)` and `|α_j| ≤ U(j+1)` (rows grow linearly: the real classes `b ≡ 0`, where a row has height
  `0`, are excluded, as in `BSDRVZ4`),
* `‖φ_{jm}‖ ≤ 4`,

the terms `T_{jm}(t) = φ_{jm} β_m f_{α_j, β_m}(t)` (`rsT`, clamped to the box `[−N, N]`), the rows
`Σ_m T_{jm}` and the full sum `G_N(t) = Σ_j Σ_m T_{jm}(t)` (`rsG`) satisfy

    **`‖∫_{−N}^{N} G_N − Σ_j Σ_m φ_{jm} e^{−2π α_j β_m}‖ ≤ 1/(k+1)`** for all `N ≥ N₀(k)`       (`rs_lim`),

i.e. `∫_ℝ Σ_j Σ_m = Σ_j Σ_m ∫_ℝ`, the inner `∫_ℝ T_{jm} = φ_{jm} e^{−2π α_j β_m}` being `BSDRVZK3.rkK_lim`. The value
is the explicit double series **`rsV = Σ_j Σ_m φ_{jm} e^{−2π α_j β_m}`** (`dLim` of `dLim`s), absolutely convergent
with `‖φ_{jm} e^{−2π α_j β_m}‖ ≤ 4 K_C (j+1)^{−2} (m+1)^{−2}` (`BSDRVZP3.rk_ebd`).

Both interchanges are `BSDRVZP2.sdc_lim`: once for the `m`-series of a row, once for the `j`-series of rows; the
row truncations are bounded through `rkK_le` (`β ∫_{−N}^{N} f ≤ e^{−2παβ}`) and `sdc_bd`.

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.BSD.RVZ

open TDLean.Constructive TDLean.Constructive.Cx Q

set_option linter.style.longLine false
set_option linter.unusedSimpArgs false

/-! ## 1. Generic helpers -/

/-- Uniform continuity from a Lipschitz bound on the box. -/
theorem uci_of_boxlip {g : R → Cx} {B M : Nat}
    (hg : ∀ t t', R.Le (R.abs t) (R.ofQ (mq M)) → R.Le (R.abs t') (R.ofQ (mq M)) →
      R.Le (norm (g t + -g t')) (R.ofQ (mq B) * R.abs (t + -t'))) :
    UCI g M (fun k => B * (k + 1)) :=
  fun k t t' ht ht' h => R.le_trans (hg t t' ht ht') (R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _) h)
    (R.le_trans (R.le_of_eqv (RE.eqv []
      (e1 := .mul (.const (mq B)) (.const (invSucc (B * (k + 1)))))
      (e2 := .const (ofInt ((B : Nat) : Int) * invSucc (B * (k + 1)))) fun _ => Q.eqv_refl _))
      (R.ofQ_le (ofInt_mul_invSucc_le (Nat.le_succ _)))))

/-- `(j+1)^{−2} ≤ 1`. -/
theorem rvrp_le_one (j : Nat) : R.Le (rvrp j) (R.ofQ 1) := by
  have e := rv_rp2 j
  have h1 : R.Le (R.ofQ 1) (R.ofQ (mq (j + 1)) * R.ofQ (mq (j + 1))) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 1) (e2 := .const (mq 1)) fun v => by rkq))
      (R.le_trans (rv_mq_mono (Nat.mul_pos (Nat.succ_pos j) (Nat.succ_pos j))) (R.le_of_eqv (R.eqv_symm (rv_mqmul _ _))))
  refine R.le_trans (R.le_of_eqv (RE.eqv [rvrp j] (e1 := .var 0) (e2 := .mul (.const 1) (.var 0)) fun v => by rkq))
    (R.le_trans (R.mul_le_mul_nonneg h1 (R.rpow_nonneg _ _)) (R.le_of_eqv e))

/-- **Bounded truncations of the sum function**: if every partial sum of the term integrals is `≤ B`, so is the
integral of the sum. -/
theorem sdc_bd {F : Nat → Nat → R → Cx} {KD : Nat → Nat} (hD : ∀ N t, DBound (fun j => F N j t) (KD N) 0)
    {ω : Nat → Nat → Nat → Nat} (hU : ∀ N j, UCI (F N j) N (ω N j)) {N : Nat} {B : R}
    (hb : ∀ J, R.Le (norm (dsum (fun j => intI (F N j) (hU N j) (negmq_abs_le N) (mq_abs_le N)) J)) B) :
    R.Le (norm (intI (sdG hD N) (sdG_uci hD hU N) (negmq_abs_le N) (mq_abs_le N))) B := by
  refine R.le_of_le_add_small (c := 1) fun k => ?_
  have hS := uci_dsum (hU N) (dμ (KD N) 0 (8 * N * (2 * k + 2)))
  have c1 := intI_close (sdG_uci hD hU N) hS (negmq_abs_le N) (mq_abs_le N)
    (c := invSucc (8 * N * (2 * k + 2)) + invSucc (8 * N * (2 * k + 2)))
    (Q.add_nonneg (invSucc_nonneg _) (invSucc_nonneg _)) (fun y _ => by
      have s := dLim_spec (hD N y) (8 * N * (2 * k + 2)) (dμ (KD N) 0 (8 * N * (2 * k + 2))) (Nat.le_refl _)
      exact R.le_of_eqv_of_le (norm_sub_comm _ _) s)
  have c1' := R.le_trans c1 (rv_len_err N k)
  have c2 := intI_dsum (hU N) (negmq_abs_le N) (mq_abs_le N) (dμ (KD N) 0 (8 * N * (2 * k + 2)))
  have c3 := hb (dμ (KD N) 0 (8 * N * (2 * k + 2)))
  generalize intI (sdG hD N) (sdG_uci hD hU N) (negmq_abs_le N) (mq_abs_le N) = X at c1' ⊢
  generalize intI _ hS (negmq_abs_le N) (mq_abs_le N) = Y at c1' c2
  generalize dsum _ (dμ (KD N) 0 (8 * N * (2 * k + 2))) = Z at c2 c3
  have e : Eqv X ((X + -Y) + Y) := CE.eqv [X, Y] (e1 := .var 0) (e2 := .add (.add (.var 0) (.neg (.var 1))) (.var 1))
    (fun v => by cering) (fun v => by cering)
  refine R.le_of_eqv_of_le (norm_respects e) (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add c1'
    (R.le_of_eqv_of_le (norm_respects c2) c3)) (R.le_trans (R.add_le_add (R.ofQ_le (invSucc_anti (show k ≤ 2 * k + 1 by omega)))
      (R.le_refl B)) (R.le_of_eqv ?_))))
  exact RE.eqv [B] (e1 := .add (.const (invSucc k)) (.var 0)) (e2 := .add (.var 0) (.const (ofInt ((1 : Nat) : Int) * invSucc k)))
    fun v => by rkq

theorem rk_lipc {α β : R} {A : Nat} (hα : R.Le (R.abs α) (R.ofQ (mq A))) (hβ : R.Le (R.abs β) (R.ofQ (mq A)))
    {c : Cx} {C : Nat} (hc : R.Le (norm c) (R.ofQ (mq C))) {N : Nat} {x y : R}
    (hx : R.Le (R.abs x) (R.ofQ (mq N))) (hy : R.Le (R.abs y) (R.ofQ (mq N))) :
    R.Le (norm (c * ofR (rkf α β x) + -(c * ofR (rkf α β y)))) (R.ofQ (mq (C * rkL A N)) * R.abs (x + -y)) := by
  have e : Eqv (c * ofR (rkf α β x) + -(c * ofR (rkf α β y))) (c * ofR (rkf α β x + -rkf α β y)) :=
    eqv_trans (CE.eqv [c, ofR (rkf α β x), ofR (rkf α β y)] (e1 := .add (.mul (.var 0) (.var 1)) (.neg (.mul (.var 0) (.var 2))))
      (e2 := .mul (.var 0) (.add (.var 1) (.neg (.var 2)))) (fun v => by cering) (fun v => by cering))
      (mul_respects (eqv_refl _) (eqv_symm (rk_ofR_sub _ _)))
  refine R.le_of_eqv_of_le (norm_respects e) (R.le_trans (norm_mul_le_of hc) (R.le_trans (R.mul_le_mul_left' (rv_mq_nn C)
    (R.le_of_eqv_of_le (norm_ofR _) (rkf_lip hα hβ hx hy))) (R.le_of_eqv ?_)))
  exact RE.eqv [R.abs (x + -y)] (e1 := .mul (.const (mq C)) (.mul (.const (mq (rkL A N))) (.var 0)))
    (e2 := .mul (.const (mq (C * rkL A N))) (.var 0)) fun v => by rkq

/-! ## 2. The double series -/

section
variable (E : Nat) (α : Nat → R) (φ : Nat → Nat → Cx)

/-- The coefficient `c_{jm} = φ_{jm} β_m`. -/
abbrev rsC (j m : Nat) : Cx := φ j m * ofR (rpB E m)

/-- **The `(j, m)` term** `T_{jm}(t) = φ_{jm} β_m f_{α_j, β_m}(t)`, clamped to the box `[−N, N]`. -/
def rsT (j N m : Nat) (t : R) : Cx := rsC E φ j m * ofR (rkf (α j) (rpB E m) (clM N t))

/-- **The value of the `(j, m)` term**: `φ_{jm} e^{−2π α_j β_m}`. -/
def rsI (j m : Nat) : Cx := φ j m * ofR (R.exp (-rkc (α j) (rpB E m)))

/-- The bound `A_{jm} = D + E + U(j+1) + (m+1)` for `rkK_lim`. -/
abbrev rsA (D U j m : Nat) : Nat := D + E + U * (j + 1) + (m + 1)

/-- The modulus of `T_{jm}` on `[−N, N]`. -/
abbrev rsω (D U j N m : Nat) : Nat → Nat := fun k => 4 * (m + 1) * rkL (rsA E D U j m) N * (k + 1)

end

section
variable {E D U : Nat} {α : Nat → R} {φ : Nat → Nat → Cx}
  (hα0 : ∀ j, R.Le (R.ofQ (mq (j + 1) * invSucc D)) (α j)) (hα1 : ∀ j, R.Le (R.abs (α j)) (R.ofQ (mq (U * (j + 1)))))
  (hφ : ∀ j m, R.Le (norm (φ j m)) (R.ofQ (mq 4)))

theorem rs_le_inv (A D : Nat) (hD : D ≤ A) (j : Nat) : R.Le (R.ofQ (invSucc A)) (R.ofQ (mq (j + 1) * invSucc D)) :=
  R.le_trans (R.ofQ_le (invSucc_anti hD)) (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc D))
    (e2 := .mul (.const (mq 1)) (.const (invSucc D))) fun v => by rkq)) (R.le_trans (R.mul_le_mul_nonneg
      (rv_mq_mono (Nat.succ_pos j)) (R.ofQ_le (invSucc_nonneg D))) (R.le_of_eqv (R.eqv_symm (rk_ofQ_mul _ _)))))

include hα0 in
theorem rs_a0 (j m : Nat) : R.Le (R.ofQ (invSucc (rsA E D U j m))) (α j) :=
  R.le_trans (rs_le_inv _ D (by unfold rsA; omega) j) (hα0 j)

include hα1 in
theorem rs_a1 (j m : Nat) : R.Le (R.abs (α j)) (R.ofQ (mq (rsA E D U j m))) :=
  R.le_trans (hα1 j) (rv_mq_mono (by unfold rsA; omega))

theorem rs_b0 (D U j m : Nat) : R.Le (R.ofQ (invSucc (rsA E D U j m))) (rpB E m) :=
  rs_le_inv _ E (by unfold rsA; omega) m

theorem rs_b1 (D U j m : Nat) : R.Le (R.abs (rpB E m)) (R.ofQ (mq (rsA E D U j m))) :=
  R.le_trans (R.le_of_eqv (R.abs_of_nonneg (rpB_nn E m))) (R.le_trans (rpB_le E m) (rv_mq_mono (by unfold rsA; omega)))

include hφ in
theorem rsC_bd (j m : Nat) : R.Le (norm (rsC E φ j m)) (R.ofQ (mq (4 * (m + 1)))) :=
  R.le_trans (norm_mul_le_of (hφ j m)) (R.le_trans (R.mul_le_mul_left' (rv_mq_nn 4) (R.le_of_eqv_of_le (norm_ofR _)
    (R.le_trans (R.le_of_eqv (R.abs_of_nonneg (rpB_nn E m))) (rpB_le E m)))) (R.le_of_eqv (rv_mqmul _ _)))

include hα1 hφ in
/-- `T_{jm}` is uniformly continuous on `[−N, N]` with the explicit modulus `rsω`. -/
theorem rsT_uci (j N m : Nat) : UCI (rsT E α φ j N m) N (rsω E D U j N m) := by
  refine lip_uci fun t t' => ?_
  have hl := rk_lipc (rs_a1 (E := E) (D := D) hα1 j m) (rs_b1 (E := E) D U j m) (rsC_bd (E := E) hφ j m) (clM_abs N t) (clM_abs N t')
  exact R.le_trans hl (R.mul_le_mul_left' (rv_mq_nn _) (R.abs_clampQ_sub _ _ t t'))

include hα0 hφ in
/-- **Domination of `T_{jm}`**: `‖T_{jm}(t)‖ ≤ 4 K_F (j+1)^{−2} (m+1)^{−2}` for all `t`. -/
theorem rsT_bd (j N m : Nat) (t : R) :
    R.Le (norm (rsT E α φ j N m t)) (R.ofQ (mq (4 * rkKF D E N)) * (rvrp j * rvrp m)) := by
  have hb := rk_box (E := E) (m := m) (hα0 j) (clM_abs N t)
  have hp : R.Le (R.ofQ 0) (rpB E m * rkf (α j) (rpB E m) (clM N t)) := R.mul_nonneg (rpB_nn E m) (R.exp_nonneg _)
  have e : Eqv (rsT E α φ j N m t) (φ j m * ofR (rpB E m * rkf (α j) (rpB E m) (clM N t))) := by
    unfold rsT
    refine eqv_trans ?_ (mul_respects (eqv_refl _) (eqv_symm (ofR_mul' _ _)))
    exact CE.eqv [φ j m, ofR (rpB E m), ofR (rkf (α j) (rpB E m) (clM N t))]
      (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2)) (e2 := .mul (.var 0) (.mul (.var 1) (.var 2))) (fun v => by cering) (fun v => by cering)
  refine R.le_of_eqv_of_le (norm_respects e) (R.le_trans (norm_mul_le_of (hφ j m)) (R.le_trans (R.mul_le_mul_left' (rv_mq_nn 4)
    (R.le_of_eqv_of_le (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg hp)) hb)) (R.le_of_eqv ?_)))
  exact RE.eqv [rvrp j, rvrp m] (e1 := .mul (.const (mq 4)) (.mul (.const (mq (rkKF D E N))) (.mul (.var 0) (.var 1))))
    (e2 := .mul (.const (mq (4 * rkKF D E N))) (.mul (.var 0) (.var 1))) fun v => by rkq

/-- Dropping the row factor `(j+1)^{−2} ≤ 1`. -/
theorem rs_drop {X : R} {K j m : Nat} (h : R.Le X (R.ofQ (mq K) * (rvrp j * rvrp m))) : R.Le X (R.ofQ (mq K) * rvrp m) :=
  R.le_trans h (R.mul_le_mul_left' (rv_mq_nn K) (R.le_trans (R.mul_le_mul_nonneg (rvrp_le_one j) (R.rpow_nonneg _ _))
    (R.le_of_eqv (RE.eqv [rvrp m] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by rkq))))

include hα0 hφ in
/-- The `m`-series of a row is dominated uniformly in `t`. -/
theorem rsT_db (j N : Nat) (t : R) : DBound (fun m => rsT E α φ j N m t) (4 * rkKF D E N) 0 :=
  fun m => rs_drop (rsT_bd hα0 hφ j N m t)

include hα0 hφ in
/-- **`‖φ_{jm} e^{−2π α_j β_m}‖ ≤ 4 K_C (j+1)^{−2} (m+1)^{−2}`**. -/
theorem rsI_bd (j m : Nat) : R.Le (norm (rsI E α φ j m)) (R.ofQ (mq (4 * rkKC D E)) * (rvrp j * rvrp m)) := by
  refine R.le_trans (norm_mul_le_of (hφ j m)) (R.le_trans (R.mul_le_mul_left' (rv_mq_nn 4) (R.le_of_eqv_of_le
    (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (R.exp_nonneg _))) (rk_ebd (E := E) (m := m) (hα0 j)))) (R.le_of_eqv ?_))
  exact RE.eqv [rvrp j, rvrp m] (e1 := .mul (.const (mq 4)) (.mul (.const (mq (rkKC D E))) (.mul (.var 0) (.var 1))))
    (e2 := .mul (.const (mq (4 * rkKC D E))) (.mul (.var 0) (.var 1))) fun v => by rkq

include hα0 hφ in
theorem rsI_db (j : Nat) : DBound (rsI E α φ j) (4 * rkKC D E) 0 := fun m => rs_drop (rsI_bd hα0 hφ j m)

/-! ## 3. One term: `∫_{−N}^{N} T_{jm} = φ_{jm} · β_m ∫_{−N}^{N} f` -/

include hα1 hφ in
theorem rs_int (j N m : Nat) {ω' : Nat → Nat} (hg : UCI (fun u => ofR (rkf (α j) (rpB E m) u)) N ω') :
    Eqv (intI (rsT E α φ j N m) (rsT_uci (D := D) hα1 hφ j N m) (negmq_abs_le N) (mq_abs_le N))
      (φ j m * (ofR (rpB E m) * intI (fun u => ofR (rkf (α j) (rpB E m) u)) hg (negmq_abs_le N) (mq_abs_le N))) := by
  have w1 : UCI (fun u => rsC E φ j m * ofR (rkf (α j) (rpB E m) u)) N _ :=
    uci_of_boxlip fun t t' ht ht' => rk_lipc (rs_a1 (E := E) (D := D) hα1 j m) (rs_b1 (E := E) D U j m) (rsC_bd (E := E) hφ j m) ht ht'
  have c1 := intI_congr_on (rsT_uci (D := D) hα1 hφ j N m) w1 (negmq_abs_le N) (mq_abs_le N) (negmq_abs_le N) (mq_abs_le N)
    (rv_mN_le_N N) (fun q h1 h2 => mul_respects (eqv_refl _) (ofR_respects (rkf_resp _ _ (clM_fix (rv_q_in h1 h2)))))
  have c2 := intI_cmul (rsC E φ j m) hg w1 (negmq_abs_le N) (mq_abs_le N)
  refine eqv_trans c1 (eqv_trans c2 ?_)
  exact CE.eqv [φ j m, ofR (rpB E m), intI (fun u => ofR (rkf (α j) (rpB E m) u)) hg (negmq_abs_le N) (mq_abs_le N)]
    (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2)) (e2 := .mul (.var 0) (.mul (.var 1) (.var 2))) (fun v => by cering) (fun v => by cering)

/-- The raw (unclamped) witness for `f` on the box. -/
theorem rs_raw_uci {a b : R} {A : Nat} (ha : R.Le (R.abs a) (R.ofQ (mq A))) (hb : R.Le (R.abs b) (R.ofQ (mq A))) (N : Nat) :
    UCI (fun u => ofR (rkf a b u)) N (fun k => 1 * rkL A N * (k + 1)) := by
  have h1 : R.Le (norm (ofR (R.ofQ 1))) (R.ofQ (mq 1)) :=
    R.le_of_eqv_of_le (norm_ofR _) (R.abs_ofQ_le (by unfold Q.Le Q.abs mq ofInt; decide))
  refine uci_congr (uci_of_boxlip fun t t' ht ht' => rk_lipc ha hb h1 ht ht') fun t => ?_
  exact CE.eqv [ofR (rkf a b t)] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) (fun v => by cering) (fun v => by cering)

include hα0 hα1 hφ in
/-- **Truncations of one term are dominated**: `‖∫_{−N}^{N} T_{jm}‖ ≤ 4 K_C (j+1)^{−2} (m+1)^{−2}`, `N ≥ 1`. -/
theorem rsT_int_bd (j N m : Nat) (hN : 1 ≤ N) :
    R.Le (norm (intI (rsT E α φ j N m) (rsT_uci (D := D) hα1 hφ j N m) (negmq_abs_le N) (mq_abs_le N)))
      (R.ofQ (mq (4 * rkKC D E)) * (rvrp j * rvrp m)) := by
  have hg := rs_raw_uci (rs_a1 (E := E) (D := D) hα1 j m) (rs_b1 (E := E) D U j m) N
  have c := rs_int (D := D) hα1 hφ j N m hg
  have hn := rk_cx_norm hg hN (rpB E m) (R.ofQ 0)
  have hK := rkK_le (rs_a0 (E := E) hα0 j m) (rs_a1 (E := E) (D := D) hα1 j m) (rs_b0 (E := E) D U j m) (rs_b1 (E := E) D U j m) hN (rk_reUCI hg)
  have h0 := rkK_nonneg (α := α j) (rs_b0 (E := E) D U j m) hN (rk_reUCI hg)
  generalize R.integral (rk_reUCI hg) (negmq_abs_le N) (mq_abs_le N) = J at hn hK h0
  generalize intI (fun u => ofR (rkf (α j) (rpB E m) u)) hg (negmq_abs_le N) (mq_abs_le N) = Ic at c hn
  have hn' : R.Le (norm (ofR (rpB E m) * Ic)) (R.exp (-rkc (α j) (rpB E m))) := by
    have e1 : Eqv (ofR (rpB E m) * Ic) (ofR (rpB E m) * Ic + -ofR (R.ofQ 0)) :=
      CE.eqv [ofR (rpB E m) * Ic] (e1 := .var 0) (e2 := .add (.var 0) (.neg (.const 0))) (fun v => by cering) (fun v => by cering)
    refine R.le_of_eqv_of_le (R.eqv_trans (norm_respects e1) hn) (R.le_of_eqv_of_le (R.abs_respects (RE.eqv [rpB E m * J]
      (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0) fun v => by rkq)) (R.le_of_eqv_of_le (R.abs_of_nonneg h0) hK))
  refine R.le_of_eqv_of_le (norm_respects c) (R.le_trans (norm_mul_le_of (hφ j m)) (R.le_trans (R.mul_le_mul_left' (rv_mq_nn 4)
    (R.le_trans hn' (rk_ebd (E := E) (m := m) (hα0 j)))) (R.le_of_eqv ?_)))
  exact RE.eqv [rvrp j, rvrp m] (e1 := .mul (.const (mq 4)) (.mul (.const (mq (rkKC D E))) (.mul (.var 0) (.var 1))))
    (e2 := .mul (.const (mq (4 * rkKC D E))) (.mul (.var 0) (.var 1))) fun v => by rkq

include hα0 hα1 hφ in
/-- **One term converges**: `∫_{−N}^{N} T_{jm} → φ_{jm} e^{−2π α_j β_m}` (`rkK_lim_cx`). -/
theorem rsT_lim (j m k : Nat) : ∃ N0, ∀ N, N0 ≤ N →
    R.Le (norm (intI (rsT E α φ j N m) (rsT_uci (D := D) hα1 hφ j N m) (negmq_abs_le N) (mq_abs_le N) + -rsI E α φ j m))
      (R.ofQ (invSucc k)) := by
  obtain ⟨N0, hN0⟩ := rkK_lim_cx (rs_a0 (E := E) hα0 j m) (rs_a1 (E := E) (D := D) hα1 j m) (rs_b0 (E := E) D U j m) (rs_b1 (E := E) D U j m) (4 * k + 3)
  refine ⟨N0, fun N hN => ?_⟩
  have hg := rs_raw_uci (rs_a1 (E := E) (D := D) hα1 j m) (rs_b1 (E := E) D U j m) N
  have c := rs_int (D := D) hα1 hφ j N m hg
  have l := hN0 N hN hg
  generalize intI (fun u => ofR (rkf (α j) (rpB E m) u)) hg (negmq_abs_le N) (mq_abs_le N) = Ic at c l
  have e : Eqv (φ j m * (ofR (rpB E m) * Ic) + -rsI E α φ j m)
      (φ j m * (ofR (rpB E m) * Ic + -ofR (R.exp (-rkc (α j) (rpB E m))))) := by
    unfold rsI
    exact CE.eqv [φ j m, ofR (rpB E m) * Ic, ofR (R.exp (-rkc (α j) (rpB E m)))]
      (e1 := .add (.mul (.var 0) (.var 1)) (.neg (.mul (.var 0) (.var 2)))) (e2 := .mul (.var 0) (.add (.var 1) (.neg (.var 2))))
      (fun v => by cering) (fun v => by cering)
  refine R.le_of_eqv_of_le (norm_respects (eqv_trans (add_respects c (eqv_refl _)) e)) (R.le_trans (norm_mul_le_of (hφ j m))
    (R.le_trans (R.mul_le_mul_left' (rv_mq_nn 4) l) (R.le_trans (R.le_of_eqv (RE.eqv []
      (e1 := .mul (.const (mq 4)) (.const (invSucc (4 * k + 3)))) (e2 := .const (ofInt ((4 : Nat) : Int) * invSucc (4 * k + 3)))
      fun v => by rkq)) (R.ofQ_le (ofInt_mul_invSucc_le (Nat.le_refl _))))))

variable (E)

/-! ## 4. The rows -/

/-- **The row `j`**: `R_j(t) = Σ_m T_{jm}(t)` on the box `[−N, N]`. -/
def rsRow (j N : Nat) (t : R) : Cx := sdG (F := fun N m t => rsT E α φ j N m t) (KD := fun N => 4 * rkKF D E N) (fun N t => rsT_db (E := E) hα0 hφ j N t) N t

include hα1 in
theorem rsRow_uci (j N : Nat) : UCI (rsRow E hα0 hφ j N) N
    (fun k => ωDS (rsω E D U j N) (dμ (4 * rkKF D E N) 0 (6 * k + 5)) (3 * k + 2)) :=
  sdG_uci (F := fun N m t => rsT E α φ j N m t) (KD := fun N => 4 * rkKF D E N) (fun N t => rsT_db (E := E) hα0 hφ j N t)
    (ω := fun N m => rsω E D U j N m) (fun N m => rsT_uci (E := E) (D := D) hα1 hφ j N m) N

/-- **The row value** `V_j = Σ_m φ_{jm} e^{−2π α_j β_m}`. -/
def rsV (j : Nat) : Cx := dLim (rsI E α φ j) (rsI_db (E := E) hα0 hφ j)

/-- `‖R_j(t)‖ ≤ 8 K_F (j+1)^{−2}`. -/
theorem rsRow_bd (j N : Nat) (t : R) : R.Le (norm (rsRow E hα0 hφ j N t)) (R.ofQ (mq (8 * rkKF D E N)) * rvrp j) := by
  unfold rsRow sdG
  refine dLim_le_part _ fun M => R.le_trans (dsum_le_real' (j := 0) (c := R.ofQ (mq (4 * rkKF D E N)) * rvrp j)
    (R.mul_nonneg (rv_mq_nn _) (R.rpow_nonneg _ _)) (fun m => R.le_trans (rsT_bd (E := E) hα0 hφ j N m t) (R.le_of_eqv ?_)) M) (R.le_of_eqv ?_)
  · exact RE.eqv [rvrp j, rvrp m] (e1 := .mul (.const (mq (4 * rkKF D E N))) (.mul (.var 0) (.var 1)))
      (e2 := .mul (.mul (.const (mq (4 * rkKF D E N))) (.var 0)) (.var 1)) fun v => by rkq
  · exact RE.eqv [rvrp j] (e1 := .mul (.mul (.const (mq (4 * rkKF D E N))) (.var 0)) (.const (mq (0 + 2))))
      (e2 := .mul (.const (mq (8 * rkKF D E N))) (.var 0)) fun v => by rkq

theorem rsRow_db (N : Nat) (t : R) : DBound (fun j => rsRow E hα0 hφ j N t) (8 * rkKF D E N) 0 :=
  fun j => rsRow_bd E hα0 hφ j N t

/-- `‖V_j‖ ≤ 8 K_C (j+1)^{−2}`. -/
theorem rsV_bd (j : Nat) : R.Le (norm (rsV E hα0 hφ j)) (R.ofQ (mq (8 * rkKC D E)) * rvrp j) := by
  unfold rsV
  refine dLim_le_part _ fun M => R.le_trans (dsum_le_real' (j := 0) (c := R.ofQ (mq (4 * rkKC D E)) * rvrp j)
    (R.mul_nonneg (rv_mq_nn _) (R.rpow_nonneg _ _)) (fun m => R.le_trans (rsI_bd (E := E) hα0 hφ j m) (R.le_of_eqv ?_)) M) (R.le_of_eqv ?_)
  · exact RE.eqv [rvrp j, rvrp m] (e1 := .mul (.const (mq (4 * rkKC D E))) (.mul (.var 0) (.var 1)))
      (e2 := .mul (.mul (.const (mq (4 * rkKC D E))) (.var 0)) (.var 1)) fun v => by rkq
  · exact RE.eqv [rvrp j] (e1 := .mul (.mul (.const (mq (4 * rkKC D E))) (.var 0)) (.const (mq (0 + 2))))
      (e2 := .mul (.const (mq (8 * rkKC D E))) (.var 0)) fun v => by rkq

theorem rsV_db : DBound (rsV E hα0 hφ) (8 * rkKC D E) 0 := fun j => rsV_bd E hα0 hφ j

/-- **A row converges**: `∫_{−N}^{N} R_j → V_j` (the inner interchange). -/
theorem rsRow_lim (j k : Nat) : ∃ N0, ∀ N, N0 ≤ N →
    R.Le (norm (intI (rsRow E hα0 hφ j N) (rsRow_uci E hα0 hα1 hφ j N) (negmq_abs_le N) (mq_abs_le N) + -rsV E hα0 hφ j))
      (R.ofQ (invSucc k)) :=
  sdc_lim (F := fun N m t => rsT E α φ j N m t) (KD := fun N => 4 * rkKF D E N) (fun N t => rsT_db (E := E) hα0 hφ j N t)
    (ω := fun N m => rsω E D U j N m) (fun N m => rsT_uci (E := E) (D := D) hα1 hφ j N m) (rsI_db (E := E) hα0 hφ j)
    (fun N m hN => rs_drop (rsT_int_bd (E := E) hα0 hα1 hφ j N m hN)) (fun m k => rsT_lim (E := E) hα0 hα1 hφ j m k) k

/-- **Row truncations are dominated**: `‖∫_{−N}^{N} R_j‖ ≤ 8 K_C (j+1)^{−2}`, `N ≥ 1`. -/
theorem rsRow_int_bd (j N : Nat) (hN : 1 ≤ N) :
    R.Le (norm (intI (rsRow E hα0 hφ j N) (rsRow_uci E hα0 hα1 hφ j N) (negmq_abs_le N) (mq_abs_le N)))
      (R.ofQ (mq (8 * rkKC D E)) * rvrp j) := by
  refine sdc_bd (F := fun N m t => rsT E α φ j N m t) (KD := fun N => 4 * rkKF D E N) (fun N t => rsT_db (E := E) hα0 hφ j N t)
    (ω := fun N m => rsω E D U j N m) (fun N m => rsT_uci (E := E) (D := D) hα1 hφ j N m) fun J => ?_
  refine R.le_trans (dsum_le_real' (j := 0) (c := R.ofQ (mq (4 * rkKC D E)) * rvrp j)
    (R.mul_nonneg (rv_mq_nn _) (R.rpow_nonneg _ _)) (fun m => R.le_trans (rsT_int_bd (E := E) hα0 hα1 hφ j N m hN) (R.le_of_eqv ?_)) J) (R.le_of_eqv ?_)
  · exact RE.eqv [rvrp j, rvrp m] (e1 := .mul (.const (mq (4 * rkKC D E))) (.mul (.var 0) (.var 1)))
      (e2 := .mul (.mul (.const (mq (4 * rkKC D E))) (.var 0)) (.var 1)) fun v => by rkq
  · exact RE.eqv [rvrp j] (e1 := .mul (.mul (.const (mq (4 * rkKC D E))) (.var 0)) (.const (mq (0 + 2))))
      (e2 := .mul (.const (mq (8 * rkKC D E))) (.var 0)) fun v => by rkq

/-! ## 5. The double series -/

/-- **The sum function** `G_N(t) = Σ_j Σ_m φ_{jm} β_m f_{α_j, β_m}(t)` on the box `[−N, N]`. -/
def rsG (N : Nat) (t : R) : Cx :=
  sdG (F := fun N j t => rsRow E hα0 hφ j N t) (KD := fun N => 8 * rkKF D E N) (fun N t => rsRow_db E hα0 hφ N t) N t

include hα1 in
theorem rsG_uci (N : Nat) : UCI (rsG E hα0 hφ N) N
    (fun k => ωDS (fun j k => ωDS (rsω E D U j N) (dμ (4 * rkKF D E N) 0 (6 * k + 5)) (3 * k + 2))
      (dμ (8 * rkKF D E N) 0 (6 * k + 5)) (3 * k + 2)) :=
  sdG_uci (F := fun N j t => rsRow E hα0 hφ j N t) (KD := fun N => 8 * rkKF D E N) (fun N t => rsRow_db E hα0 hφ N t)
    (ω := fun N j k => ωDS (rsω E D U j N) (dμ (4 * rkKF D E N) 0 (6 * k + 5)) (3 * k + 2))
    (fun N j => rsRow_uci E hα0 hα1 hφ j N) N

/-- **The value** `Σ_j Σ_m φ_{jm} e^{−2π α_j β_m}`. -/
def rsVal : Cx := dLim (rsV E hα0 hφ) (rsV_db E hα0 hφ)

/-- **(b3): `∫_ℝ Σ_j Σ_m φ_{jm} β_m f_{α_j, β_m} = Σ_j Σ_m φ_{jm} e^{−2π α_j β_m}`**: for every `k` there is `N₀` with
`‖∫_{−N}^{N} G_N − Σ_j Σ_m φ_{jm} e^{−2π α_j β_m}‖ ≤ 1/(k+1)` for all `N ≥ N₀`. -/
theorem rs_lim (k : Nat) : ∃ N0, ∀ N, N0 ≤ N →
    R.Le (norm (intI (rsG E hα0 hφ N) (rsG_uci E hα0 hα1 hφ N) (negmq_abs_le N) (mq_abs_le N) + -rsVal E hα0 hφ))
      (R.ofQ (invSucc k)) :=
  sdc_lim (F := fun N j t => rsRow E hα0 hφ j N t) (KD := fun N => 8 * rkKF D E N) (fun N t => rsRow_db E hα0 hφ N t)
    (ω := fun N j k => ωDS (rsω E D U j N) (dμ (4 * rkKF D E N) 0 (6 * k + 5)) (3 * k + 2))
    (fun N j => rsRow_uci E hα0 hα1 hφ j N) (rsV_db E hα0 hφ)
    (fun N j hN => rsRow_int_bd E hα0 hα1 hφ j N hN) (fun j k => rsRow_lim E hα0 hα1 hφ j k) k

end

end TDLean.Millennium.BSD.RVZ

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.uci_of_boxlip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms uci_of_boxlip

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rvrp_le_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rvrp_le_one

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.sdc_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms sdc_bd

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rk_lipc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rk_lipc

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rs_le_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rs_le_inv

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rs_a0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rs_a0

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rs_a1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rs_a1

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rs_b0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rs_b0

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rs_b1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rs_b1

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rsC_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rsC_bd

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rsT_uci' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rsT_uci

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rsT_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rsT_bd

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rs_drop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rs_drop

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rsT_db' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rsT_db

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rsI_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rsI_bd

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rsI_db' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rsI_db

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rs_int' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rs_int

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rs_raw_uci' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rs_raw_uci

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rsT_int_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rsT_int_bd

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rsT_lim' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rsT_lim

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rsRow_uci' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rsRow_uci

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rsRow_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rsRow_bd

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rsRow_db' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rsRow_db

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rsV_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rsV_bd

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rsV_db' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rsV_db

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rsRow_lim' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rsRow_lim

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rsRow_int_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rsRow_int_bd

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rsG_uci' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rsG_uci

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rs_lim' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rs_lim
