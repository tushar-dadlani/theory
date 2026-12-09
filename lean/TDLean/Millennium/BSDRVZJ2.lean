import TDLean.Millennium.BSDRVZJ1

/-!
# Route T, M1 (non-real classes), part 2: the class integrand as the double series of `K_{1/2}` integrands, and
its truncated integrals, choice-free

For a class `g = a + bω mod Q` with `b ≢ 0` (`0 < b < Q`), `N = 2Q`, `P = N − 1`:

* **`jrows`**: for `|t| ≤ M`, `eᵗ LatS (2Q) 0 2 T (t) = (1/N) (G⁺_M(t) + G⁻_M(t))`, where
  `G^±_M = rsG P jα (jφ ±)` is the double series `Σ_j Σ_m φ^±_{jm} β_m f_{α_j, β_m}(t)` of `BSDRVZP4`, with the rows
  `α_j = √3 (j+1)` and the phases **`jφ`** `φ^±_{jm} = [±(j+1) ≡ b (Q)] · rpPh(r^±_{j+1}, m)`
  (`r^±_v ≡ 2a ∓ v (mod 2Q)`). This is the row decomposition (`BSDRVZJ1.jcomb`) followed by the row Poisson sum
  `BSDRVZP1.rp_row` in every row.
* **`jG_lim`**: the truncated integrals `∫_{−M}^{M} (1/N)(G⁺_M + G⁻_M)` converge to
  **`jV = (1/N)(Σ_j Σ_m φ⁺_{jm} e^{−2π α_j β_m} + Σ_j Σ_m φ⁻_{jm} e^{−2π α_j β_m})`** (`BSDRVZP4.rs_lim`, twice).

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.BSD.RVZ

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Millennium.BSD.SX TDLean.Millennium.BSD.SX.CS

set_option linter.style.longLine false
set_option linter.unusedSimpArgs false

/-- `P = 2Q − 1`. -/
abbrev jP (Q : ℕ) : ℕ := Q * 2 * 1 - 1

/-- **The row phases** `φ^{sg}_{jm} = [σ(j+1) ≡ b (Q)] · rpPh(r₀(σ(j+1)), m)`. -/
def jφ (Q a b : ℕ) (sg : Bool) (j m : ℕ) : Cx :=
  ofZ (jInd Q b (jS Q sg (j + 1))) * rpPh (jP Q) (jR0 Q a (jS Q sg (j + 1))) m

theorem jφ_bd (Q a b : ℕ) (sg : Bool) (j m : ℕ) : R.Le (norm (jφ Q a b sg j m)) (R.ofQ (mq 4)) :=
  R.le_trans (norm_mul_le_of (ofZ_le1 (jInd_bd Q b _).1 (jInd_bd Q b _).2)) (R.le_trans
    (R.mul_le_mul_ofQ (ofInt_nonneg _) (rpPh_bd _ _ m)) (R.le_of_eqv (RE.eqv []
      (e1 := .mul (.const (mq 1)) (.const (mq 4))) (e2 := .const (mq 4)) fun _ => by hkq)))

/-- The phases without the row indicator (for the row bounds). -/
abbrev jφ' (Q a : ℕ) (sg : Bool) (j m : ℕ) : Cx := rpPh (jP Q) (jR0 Q a (jS Q sg (j + 1))) m

theorem jind_zero {Q b : ℕ} (hb0 : 0 < b) (hbQ : b < Q) : jInd Q b 0 = 0 := by
  unfold jInd
  rw [if_neg]
  intro h
  have e := Int.ediv_add_emod (((0 : ℕ) : ℤ) - b) (Q : ℤ)
  rw [h] at e
  generalize (((0 : ℕ) : ℤ) - b) / (Q : ℤ) = q at e
  have h0 := jwin_lo (Q := (Q : ℤ)) (q := q) (by omega) (by omega)
  have := Int.mul_nonneg (show (0 : ℤ) ≤ Q by omega) h0
  omega

/-! ## 1. One row -/

section Row

variable {Q a b : ℕ} (hQ : 0 < Q) (ha : a < Q) (sg : Bool)

theorem jrsT_eq (φ : ℕ → ℕ → Cx) (j : ℕ) {M : ℕ} {t : R} (ht : R.Le (R.abs t) (R.ofQ (mq M))) (m : ℕ) (X : Cx)
    (hX : Eqv (φ j m) (X * rpPh (jP Q) (jR0 Q a (jS Q sg (j + 1))) m)) :
    Eqv (rsT (jP Q) jα φ j M m t) (X * rpT (jP Q) (jR0 Q a (jS Q sg (j + 1))) (jα j) t m) := by
  unfold rsT rpT
  refine eqv_trans (mul_respects (mul_respects hX (eqv_refl _)) (ofR_respects' (rkf_resp _ _ (clM_fix ht)))) ?_
  refine eqv_trans ?_ (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (eqv_symm (ofR_mul' _ _))))
  exact CE.eqv [X, rpPh (jP Q) (jR0 Q a (jS Q sg (j + 1))) m, ofR (rpB (jP Q) m), ofR (rkf (jα j) (rpB (jP Q) m) t)]
    (e1 := .mul (.mul (.mul (.var 0) (.var 1)) (.var 2)) (.var 3))
    (e2 := .mul (.var 0) (.mul (.var 1) (.mul (.var 2) (.var 3)))) (fun _ => by cering) (fun _ => by cering)

include hQ ha in
/-- **One row**: `eᵗ ρ_j Ocl(r_j, t + log 1) e^{−π(j+1)²e^{t + log 3}} = (1/N) Σ_m φ_{jm} β_m f_{α_j, β_m}(t)`
(the row `R_j` of `BSDRVZP4`), `|t| ≤ M`. -/
theorem jrow_one (b : ℕ) (j M : ℕ) {t : R} (ht : R.Le (R.abs t) (R.ofQ (mq M))) :
    Eqv (ofR (R.exp t) * (ofZ (jInd Q b (jS Q sg (j + 1))) *
        (Ocl41 (jP Q) (jR0 Q a (jS Q sg (j + 1))) (t + R.lnat 0) * qt (t + R.lnat 2) j)))
      (ofR (R.ofQ (invSucc (jP Q))) * rsRow (jP Q) jα0 (jφ_bd Q a b sg) j M t) := by
  have hr : jR0 Q a (jS Q sg (j + 1)) < jP Q + 1 := by
    have := jR0_lt ha (jS_lt hQ sg (j + 1)); show _ < Q * 2 * 1 - 1 + 1; omega
  generalize hρ : ofZ (jInd Q b (jS Q sg (j + 1))) = ρ
  have hT0 := rsT_db (E := jP Q) (α := jα) (φ := jφ' Q a sg) jα0 (fun j m => rpPh_bd _ _ m) j M t
  have hT : DBound (rpT (jP Q) (jR0 Q a (jS Q sg (j + 1))) (jα j) t) (4 * rkKF 1 (jP Q) M) 0 :=
    dbound_of_eqv hT0 fun m => eqv_symm (eqv_trans (jrsT_eq sg (jφ' Q a sg) j ht m (ofR (R.ofQ 1))
      (eqv_symm (one_mul_eqv _))) (one_mul_eqv _))
  have hrow := rp_row (jP Q) _ hr (jα j) t hT
  have e0 : Eqv (Ocl41 (jP Q) (jR0 Q a (jS Q sg (j + 1))) (t + R.lnat 0)) (Ocl41 (jP Q) (jR0 Q a (jS Q sg (j + 1))) t) :=
    rp_Ocl41_resp _ _ (R.eqv_trans (R.add_respects (R.eqv_refl _) R.lnat_zero)
      (RE.eqv [t] (e1 := .add (.var 0) (.const 0)) (e2 := .var 0) fun _ => by hkq))
  -- left side: `ρ (rpE · Ocl)`
  have L : Eqv (ofR (R.exp t) * (ρ * (Ocl41 (jP Q) (jR0 Q a (jS Q sg (j + 1))) (t + R.lnat 0) * qt (t + R.lnat 2) j)))
      (ρ * (ofR (rpE (jα j) t) * Ocl41 (jP Q) (jR0 Q a (jS Q sg (j + 1))) t)) := by
    refine eqv_trans (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (mul_respects e0 (eqv_refl _)))) ?_
    refine eqv_trans ?_ (mul_respects (eqv_refl _) (mul_respects (jqt_rpE t j) (eqv_refl _)))
    exact CE.eqv [ofR (R.exp t), ρ, Ocl41 (jP Q) (jR0 Q a (jS Q sg (j + 1))) t, qt (t + R.lnat 2) j]
      (e1 := .mul (.var 0) (.mul (.var 1) (.mul (.var 2) (.var 3))))
      (e2 := .mul (.var 1) (.mul (.mul (.var 0) (.var 3)) (.var 2))) (fun _ => by cering) (fun _ => by cering)
  refine eqv_trans L (eqv_trans (mul_respects (eqv_refl _) hrow) ?_)
  have hC := DBound_cmul ρ hT
  have e1 := dLim_cmul ρ hT hC
  refine eqv_trans (CE.eqv [ρ, ofR (R.ofQ (invSucc (jP Q))), dLim _ hT] (e1 := .mul (.var 0) (.mul (.var 1) (.var 2)))
    (e2 := .mul (.var 1) (.mul (.var 0) (.var 2))) (fun _ => by cering) (fun _ => by cering)) ?_
  refine mul_respects (eqv_refl _) (eqv_trans (eqv_symm e1) ?_)
  unfold rsRow sdG
  refine dLim_congr _ _ fun m => eqv_symm (jrsT_eq sg (jφ Q a b sg) j ht m ρ ?_)
  unfold jφ
  rw [hρ]
  exact eqv_refl _

end Row

/-! ## 2. All rows -/

section Sum

variable {Q a b : ℕ} (hQ : 0 < Q) (ha : a < Q)

include hQ ha in
/-- **One sign of the row split**: `eᵗ Σ_{r,s} T(r,s) Ocl_r(t) Σ_{v ≥ 1, v ≡ ±s} e^{−3πv²eᵗ} = (1/N) G^±_M(t)`. -/
theorem jsign (sg : Bool) (M : ℕ) {t : R} (ht : R.Le (R.abs t) (R.ofQ (mq M))) :
    Eqv (ofR (R.exp t) * esum (fun r => esum (fun s => ofZ (AD.TL (lamI Q a b) r s) *
        (Ocl41 (jP Q) r (t + R.lnat 0) * Psw41 (jW Q sg s) (jW_bd Q sg s) (t + R.lnat 2))) (Q * 2 * 1)) (Q * 2 * 1))
      (ofR (R.ofQ (invSucc (jP Q))) * rsG (jP Q) jα0 (jφ_bd Q a b sg) M t) := by
  have hq := qt_dbound (R.abs_le_bound1 (t + R.lnat 2))
  have hP : ∀ s, DBound (fun j => ofZ (jW Q sg s (j + 1)) * qt (t + R.lnat 2) j) _ 0 := fun s =>
    dbound_ofZ_mul (z := fun i => jW Q sg s (i + 1)) (fun i => jW_bd Q sg s (i + 1)) hq
  have hf : ∀ r s, DBound (fun j => Ocl41 (jP Q) r (t + R.lnat 0) * (ofZ (jW Q sg s (j + 1)) * qt (t + R.lnat 2) j)) _ 0 :=
    fun r s => DBound_cmul (Ocl41 (jP Q) r (t + R.lnat 0)) (hP s)
  have s1 : ∀ r s, Eqv (Ocl41 (jP Q) r (t + R.lnat 0) * Psw41 (jW Q sg s) (jW_bd Q sg s) (t + R.lnat 2))
      (dLim _ (hf r s)) := fun r s => eqv_symm (dLim_cmul (Ocl41 (jP Q) r (t + R.lnat 0)) (hP s) (hf r s))
  have hg : ∀ r, DBound (fun j => esum (fun s => ofZ (AD.TL (lamI Q a b) r s) *
      (Ocl41 (jP Q) r (t + R.lnat 0) * (ofZ (jW Q sg s (j + 1)) * qt (t + R.lnat 2) j))) (Q * 2 * 1)) _ 0 :=
    fun r => lw_dbound (hf r) (fun s => ofZ (AD.TL (lamI Q a b) r s)) (Q * 2 * 1)
  have s2 : ∀ r, Eqv (esum (fun s => ofZ (AD.TL (lamI Q a b) r s) *
      (Ocl41 (jP Q) r (t + R.lnat 0) * Psw41 (jW Q sg s) (jW_bd Q sg s) (t + R.lnat 2))) (Q * 2 * 1)) (dLim _ (hg r)) :=
    fun r => eqv_trans (esum_respects' fun s _ => mul_respects (eqv_refl _) (s1 r s))
      (eqv_symm (dLim_wesum (hf r) _ (Q * 2 * 1) (hg r)))
  have hgg : DBound (fun j => esum (fun r => esum (fun s => ofZ (AD.TL (lamI Q a b) r s) *
      (Ocl41 (jP Q) r (t + R.lnat 0) * (ofZ (jW Q sg s (j + 1)) * qt (t + R.lnat 2) j))) (Q * 2 * 1)) (Q * 2 * 1)) _ 0 :=
    dbound_of_eqv (lw_dbound hg (fun _ => ofR (R.ofQ 1)) (Q * 2 * 1))
      (fun m => esum_respects' fun r _ => eqv_symm (one_mul_eqv _))
  have s3 := eqv_symm (jesum_dLim hg (Q * 2 * 1) hgg)
  have hE := DBound_cmul (ofR (R.exp t)) hgg
  have s4 := dLim_cmul (ofR (R.exp t)) hgg hE
  have hR := DBound_cmul (ofR (R.ofQ (invSucc (jP Q)))) (rsRow_db (jP Q) jα0 (jφ_bd Q a b sg) M t)
  have s5 : Eqv (dLim _ hE) (dLim _ hR) := dLim_congr hE hR fun j =>
    eqv_trans (mul_respects (eqv_refl _) (jcomb hQ ha sg (j + 1) (fun r => Ocl41 (jP Q) r (t + R.lnat 0))
      (qt (t + R.lnat 2) j))) (jrow_one hQ ha sg b j M ht)
  have s6 := dLim_cmul (ofR (R.ofQ (invSucc (jP Q)))) (rsRow_db (jP Q) jα0 (jφ_bd Q a b sg) M t) hR
  refine eqv_trans (mul_respects (eqv_refl _) (eqv_trans (esum_respects' fun r _ => s2 r) s3)) ?_
  refine eqv_trans (eqv_symm s4) (eqv_trans s5 (eqv_trans s6 ?_))
  unfold rsG sdG
  exact eqv_refl _

include hQ ha in
theorem jTL_zero (hb0 : 0 < b) (hbQ : b < Q) {r : ℕ} (hr : r < Q * 2 * 1) : AD.TL (lamI Q a b) r 0 = 0 := by
  rw [jTL hQ ha hr (by omega), jind_zero hb0 hbQ]
  by_cases h : r = jR0 Q a 0
  · rw [if_pos h]
  · rw [if_neg h]

include hQ ha in
/-- The `Ecl` factor of a row class `s ≠ 0` splits into its two signs. -/
theorem jEcl_split (hb0 : 0 < b) (hbQ : b < Q) {r s : ℕ} (hr : r < Q * 2 * 1) (O : Cx) (t' : R) :
    Eqv (ofZ (AD.TL (lamI Q a b) r s) * (O * Ecl41 (jP Q) s t'))
      (ofZ (AD.TL (lamI Q a b) r s) * (O * Psw41 (jW Q true s) (jW_bd Q true s) t') +
        ofZ (AD.TL (lamI Q a b) r s) * (O * Psw41 (jW Q false s) (jW_bd Q false s) t')) := by
  by_cases hs : s = 0
  · subst hs
    rw [jTL_zero hQ ha hb0 hbQ hr]
    exact eqv_trans (CF.ofZ_zero_mul _) (eqv_symm (eqv_trans (add_respects (CF.ofZ_zero_mul _) (CF.ofZ_zero_mul _))
      (zero_add' _)))
  · unfold Ecl41
    rw [if_neg hs]
    exact CE.eqv [ofZ (AD.TL (lamI Q a b) r s), O, Psw41 (jW Q true s) (jW_bd Q true s) t',
        Psw41 (jW Q false s) (jW_bd Q false s) t']
      (e1 := .mul (.var 0) (.mul (.var 1) (.add (.const 0) (.add (.var 2) (.var 3)))))
      (e2 := .add (.mul (.var 0) (.mul (.var 1) (.var 2))) (.mul (.var 0) (.mul (.var 1) (.var 3))))
      (fun _ => by cering) (fun _ => by cering)

include hQ ha in
/-- **The class integrand, row by row** (`b ≢ 0`): for `|t| ≤ M`,
`eᵗ LatS (2Q) 0 2 T (t) = (1/N) (G⁺_M(t) + G⁻_M(t))`. -/
theorem jrows (hb0 : 0 < b) (hbQ : b < Q) (M : ℕ) {t : R} (ht : R.Le (R.abs t) (R.ofQ (mq M))) :
    Eqv (ofR (R.exp t) * SXT.LatS (Q * 2 * 1) 0 2 (AD.TL (lamI Q a b)) t)
      (ofR (R.ofQ (invSucc (jP Q))) * (rsG (jP Q) jα0 (jφ_bd Q a b true) M t + rsG (jP Q) jα0 (jφ_bd Q a b false) M t)) := by
  unfold SXT.LatS
  refine eqv_trans (mul_respects (eqv_refl _) (eqv_trans (esum_respects' fun r hr => eqv_trans
    (esum_respects' fun s _ => jEcl_split hQ ha hb0 hbQ hr _ _) (esum_plus _ _ _)) (esum_plus _ _ _))) ?_
  refine eqv_trans (CE.eqv [ofR (R.exp t), esum (fun r => esum (fun s => ofZ (AD.TL (lamI Q a b) r s) *
        (Ocl41 (jP Q) r (t + R.lnat 0) * Psw41 (jW Q true s) (jW_bd Q true s) (t + R.lnat 2))) (Q * 2 * 1)) (Q * 2 * 1),
      esum (fun r => esum (fun s => ofZ (AD.TL (lamI Q a b) r s) *
        (Ocl41 (jP Q) r (t + R.lnat 0) * Psw41 (jW Q false s) (jW_bd Q false s) (t + R.lnat 2))) (Q * 2 * 1)) (Q * 2 * 1)]
    (e1 := .mul (.var 0) (.add (.var 1) (.var 2))) (e2 := .add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 2)))
    (fun _ => by cering) (fun _ => by cering)) ?_
  refine eqv_trans (add_respects (jsign hQ ha true M ht) (jsign hQ ha false M ht)) ?_
  exact CE.eqv [ofR (R.ofQ (invSucc (jP Q))), rsG (jP Q) jα0 (jφ_bd Q a b true) M t, rsG (jP Q) jα0 (jφ_bd Q a b false) M t]
    (e1 := .add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 2))) (e2 := .mul (.var 0) (.add (.var 1) (.var 2)))
    (fun _ => by cering) (fun _ => by cering)

end Sum

/-! ## 3. The truncated integrals -/

/-- `1/N`, `N = 2Q`. -/
abbrev jc (Q : ℕ) : Cx := ofR (R.ofQ (invSucc (jP Q)))

/-- **The class integrand in the Mellin variable** on the box `[−M, M]`: `(1/N)(G⁺_M + G⁻_M)`. -/
abbrev jG (Q a b M : ℕ) (t : R) : Cx :=
  jc Q * (rsG (jP Q) jα0 (jφ_bd Q a b true) M t + rsG (jP Q) jα0 (jφ_bd Q a b false) M t)

/-- **The value** `(1/N) (Σ_j Σ_m φ⁺_{jm} e^{−2π α_j β_m} + Σ_j Σ_m φ⁻_{jm} e^{−2π α_j β_m})`. -/
abbrev jV (Q a b : ℕ) : Cx := jc Q * (rsVal (jP Q) jα0 (jφ_bd Q a b true) + rsVal (jP Q) jα0 (jφ_bd Q a b false))

/-- The modulus of `G^±_M` on `[−M, M]` (it does not depend on the phases). -/
abbrev jωR (Q M : ℕ) : ℕ → ℕ := fun k => ωDS (fun j k => ωDS (rsω (jP Q) 1 3 j M) (dμ (4 * rkKF 1 (jP Q) M) 0 (6 * k + 5))
  (3 * k + 2)) (dμ (8 * rkKF 1 (jP Q) M) 0 (6 * k + 5)) (3 * k + 2)

/-- The modulus of the class integrand on `[−M, M]`. -/
abbrev jω (Q M : ℕ) : ℕ → ℕ := fun k =>
  jωR Q M (2 * (cxM (jc Q) * (k + 1)) + 1) + jωR Q M (2 * (cxM (jc Q) * (k + 1)) + 1)

theorem jG_uci (Q a b M : ℕ) : UCI (jG Q a b M) M (jω Q M) := by
  have h :=
    uci_cmul (jc Q) (uci_add (rsG_uci (jP Q) jα0 jα1 (jφ_bd Q a b true) M) (rsG_uci (jP Q) jα0 jα1 (jφ_bd Q a b false) M))
  exact h

theorem jq_inv_le1 (n : ℕ) : Q.Le (invSucc n) 1 := by
  unfold Q.Le invSucc; simp only [show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; omega

theorem jq01 : Q.Le 0 1 := by unfold Q.Le; decide

theorem jc_norm (Q : ℕ) : R.Le (norm (jc Q)) (R.ofQ 1) :=
  R.le_of_eqv_of_le (norm_ofR _) (R.le_of_eqv_of_le (R.abs_of_nonneg (R.ofQ_le (invSucc_nonneg _)))
    (R.ofQ_le (jq_inv_le1 _)))

theorem jG_alg (c I1 I2 V1 V2 : Cx) :
    Eqv (c * (I1 + I2) + -(c * (V1 + V2))) (c * ((I1 + -V1) + (I2 + -V2))) :=
  CE.eqv [c, I1, I2, V1, V2] (e1 := .add (.mul (.var 0) (.add (.var 1) (.var 2))) (.neg (.mul (.var 0) (.add (.var 3) (.var 4)))))
    (e2 := .mul (.var 0) (.add (.add (.var 1) (.neg (.var 3))) (.add (.var 2) (.neg (.var 4))))) (fun _ => by cering) (fun _ => by cering)

/-- **The truncated class integrals converge**: `∫_{−M}^{M} (1/N)(G⁺_M + G⁻_M) → jV`. -/
theorem jG_lim (Q a b k : ℕ) : ∃ N0, ∀ N, N0 ≤ N →
    R.Le (norm (intI (jG Q a b N) (jG_uci Q a b N) (negmq_abs_le N) (mq_abs_le N) + -jV Q a b)) (R.ofQ (invSucc k)) := by
  obtain ⟨N1, h1⟩ := rs_lim (jP Q) jα0 jα1 (jφ_bd Q a b true) (2 * k + 1)
  obtain ⟨N2, h2⟩ := rs_lim (jP Q) jα0 jα1 (jφ_bd Q a b false) (2 * k + 1)
  refine ⟨N1 + N2, fun N hN => ?_⟩
  have U1 := rsG_uci (jP Q) jα0 jα1 (jφ_bd Q a b true) N
  have U2 := rsG_uci (jP Q) jα0 jα1 (jφ_bd Q a b false) N
  have e1 := intI_cmul (jc Q) (uci_add U1 U2) (jG_uci Q a b N) (negmq_abs_le N) (mq_abs_le N)
  have e2 := intI_add U1 U2 (uci_add U1 U2) (negmq_abs_le N) (mq_abs_le N)
  have b1 := h1 N (by omega)
  have b2 := h2 N (by omega)
  generalize intI _ U1 (negmq_abs_le N) (mq_abs_le N) = I1 at e2 b1
  generalize intI _ U2 (negmq_abs_le N) (mq_abs_le N) = I2 at e2 b2
  refine R.le_of_eqv_of_le (norm_respects (eqv_trans (add_respects (eqv_trans e1 (mul_respects (eqv_refl _) e2))
    (eqv_refl _)) (jG_alg _ _ _ _ _))) (R.le_trans (norm_mul_le_of (jc_norm Q)) (R.le_trans
      (R.mul_le_mul_ofQ jq01 (R.le_trans (norm_add_le _ _) (R.add_le_add b1 b2))) (R.le_of_eqv ?_)))
  exact RE.eqv [] (e1 := .mul (.const 1) (.add (.const (invSucc (2 * k + 1))) (.const (invSucc (2 * k + 1)))))
    (e2 := .const (invSucc k)) fun _ => by hkq

end TDLean.Millennium.BSD.RVZ

-- guards --

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.jφ_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jφ_bd

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.jind_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jind_zero

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.jrsT_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jrsT_eq

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.jrow_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jrow_one

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.jsign' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jsign

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.jTL_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jTL_zero

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.jEcl_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jEcl_split

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.jrows' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jrows

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.jG_uci' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jG_uci

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.jq_inv_le1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jq_inv_le1

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.jq01' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms jq01

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.jc_norm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jc_norm

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.jG_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jG_alg

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.jG_lim' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jG_lim
