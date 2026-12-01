import TDLean.Constructive.CxBSDpQ1
import TDLean.Millennium.BSD41ThetaQ1

/-!
# BSD for `E_p : y² = x³ − p²x`: the lattice sums as `q`-series, for a variable modulus, choice-free

The generic analogue of `BSD41ThetaQ1` (modulus `164`), for any modulus `N > 0` (later `N = 4p`). At
`t = tU41 v = v − (3/2) log 2` one has `π eᵗ = λ = e^{lB} e^v`, so the class sums of `CxBSD41Defs` (already generic
in the modulus) are power series in `q = e^{−λ}`:

* `LatN N U t = Σ_{r,s < N} U(r,s) Ocl(r) Ecl(s)`; `Cx.LatP p U t = LatN (4p) U t` (`LatP_N`, by definition);
* `Ep_qP`, `Ocl_qP`: `Ecl41 (N−1) s t = Σ_n eSP N s n qⁿ`, `Ocl41 (N−1) r t = Σ_n oSP N r n qⁿ`;
* **`Lat_qP`**: for every table `|U| ≤ 1` on `(ℤ/N)²`, `LatN N U t = Σ_n cUP N U n qⁿ`, with the lattice coefficient
  `cUP N U n = Σ_{a² + b² = n} U(a, b) a` (`CUP_eq`).

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q

set_option linter.unusedSimpArgs false

/-- **The lattice sum for the modulus `N`.** -/
def LatN (N : Nat) (U : Nat → Nat → Int) (t : R) : Cx :=
  esum (fun r => esum (fun s => ofZ (U r s) * (Ocl41 (N - 1) r t * Ecl41 (N - 1) s t)) N) N

theorem LatP_N (p : Nat) (U : Nat → Nat → Int) (t : R) : LatP p U t = LatN (4 * p) U t := rfl

/-- The coefficients of the class sum without its constant. -/
abbrev eSpP (N s n : Nat) : Int := pw41 (wcl41 (N - 1) s) n + pw41 (wcl41 (N - 1) (cng41 (N - 1) s)) n

theorem eSpP_zero (N s : Nat) : eSpP N s 0 = 0 := rfl

theorem dEpP (N s : Nat) (v : R) : DBound (g41 (eSpP N s) (lamU v)) (2 * (10321920 * (Lv41 v + 1) ^ 8)) 0 :=
  CF.qe_dbound (Lv41 v) (lamU_ge v) (fun n => by
    unfold eSpP
    have h1 := pw41_wcl_bd (N - 1) s n
    have h2 := pw41_wcl_bd (N - 1) (cng41 (N - 1) s) n
    have h3 := Int.natAbs_add_le (pw41 (wcl41 (N - 1) s) n) (pw41 (wcl41 (N - 1) (cng41 (N - 1) s)) n)
    omega) (eSpP_zero N s)

theorem oSP_bd {N : Nat} (hN : 0 < N) (r n : Nat) (hr : r < N) : (oSP N r n).natAbs ≤ 2 * (n + 1) ^ 6 := by
  rw [oSP_split hN r hr, Int.sub_eq_add_neg]
  have h1 := pw41_wm_bd (N - 1) r n
  have h2 := pw41_wm_bd (N - 1) (cng41 (N - 1) r) n
  have h3 := Int.natAbs_add_le (pw41 (wm41 (wcl41 (N - 1) r)) n) (-pw41 (wm41 (wcl41 (N - 1) (cng41 (N - 1) r))) n)
  rw [Int.natAbs_neg] at h3
  omega

theorem oSP_zero (N r : Nat) : oSP N r 0 = 0 := by
  unfold oSP
  exact zbx41_zero fun a h1 h2 => by
    have e : a = 0 := by omega
    subst e; exact ite_self _

theorem dOP {N : Nat} (hN : 0 < N) (r : Nat) (hr : r < N) (v : R) :
    DBound (g41 (oSP N r) (lamU v)) (2 * (10321920 * (Lv41 v + 1) ^ 8)) 0 :=
  CF.qe_dbound (Lv41 v) (lamU_ge v) (oSP_bd hN r · hr) (oSP_zero N r)

theorem Ep_qP (N s : Nat) (v : R) :
    Eqv (Psw41 (wcl41 (N - 1) s) (wcl41_bd (N - 1) s) (tU41 v) +
        Psw41 (wcl41 (N - 1) (cng41 (N - 1) s)) (wcl41_bd (N - 1) _) (tU41 v))
      (dLim _ (dEpP N s v)) := by
  have h1 := CF.qe_dbound (Lv41 v) (lamU_ge v) (pw41_wcl_bd (N - 1) s) (pw41_zero _)
  have h2 := CF.qe_dbound (Lv41 v) (lamU_ge v) (pw41_wcl_bd (N - 1) (cng41 (N - 1) s)) (pw41_zero _)
  exact eqv_trans (add_respects (Psw_q41 (N - 1) s v h1) (Psw_q41 (N - 1) _ v h2)) (eqv_symm (g41_dadd h1 h2 _))

theorem Ocl_qP {N : Nat} (hN : 0 < N) (r : Nat) (hr : r < N) (v : R) :
    Eqv (Ocl41 (N - 1) r (tU41 v)) (dLim _ (dOP hN r hr v)) := by
  have h1 := CF.qe_dbound (Lv41 v) (lamU_ge v) (pw41_wm_bd (N - 1) r) (pw41_zero _)
  have h2 := CF.qe_dbound (Lv41 v) (lamU_ge v) (pw41_wm_bd (N - 1) (cng41 (N - 1) r)) (pw41_zero _)
  have hs : DBound (g41 (fun n => pw41 (wm41 (wcl41 (N - 1) r)) n -
      pw41 (wm41 (wcl41 (N - 1) (cng41 (N - 1) r))) n) (lamU v)) _ 0 :=
    dbound_of_eqv (dOP hN r hr v) fun n => by
      show Eqv (ofZ (pw41 (wm41 (wcl41 (N - 1) r)) n - pw41 (wm41 (wcl41 (N - 1) (cng41 (N - 1) r))) n) * _)
        (ofZ (oSP N r n) * _)
      rw [oSP_split hN r hr]; exact eqv_refl _
  unfold Ocl41
  refine eqv_trans (add_respects (Pso_q41 (N - 1) r v h1) (neg_respects (Pso_q41 (N - 1) _ v h2))) ?_
  refine eqv_trans (eqv_symm (g41_dsub h1 h2 hs)) (dLim_congr _ _ fun n => ?_)
  show Eqv (ofZ (pw41 (wm41 (wcl41 (N - 1) r)) n - pw41 (wm41 (wcl41 (N - 1) (cng41 (N - 1) r))) n) * _)
    (ofZ (oSP N r n) * _)
  rw [oSP_split hN r hr]; exact eqv_refl _

/-! ## Bounds -/

theorem eSpP_bd2 (N s n : Nat) : (eSpP N s n).natAbs ≤ 2 * (n + 1) := by
  unfold eSpP
  have hw : ∀ c, (pw41 (wcl41 (N - 1) c) n).natAbs ≤ n * 1 := fun c => pw41_abs (fun m => by
    unfold wcl41; by_cases h : m % (N - 1 + 1) = c
    · rw [if_pos h]; decide
    · rw [if_neg h]; decide) n
  have h1 := hw s
  have h2 := hw (cng41 (N - 1) s)
  have h3 := Int.natAbs_add_le (pw41 (wcl41 (N - 1) s) n) (pw41 (wcl41 (N - 1) (cng41 (N - 1) s)) n)
  omega

theorem oSP_bd3 (N r n : Nat) : (oSP N r n).natAbs ≤ 2 * ((n + 1) * (n + 1)) := by
  unfold oSP
  have h := zbx41_abs (f := fun a => if a * a = (n : Int) ∧ mdP N a = r then a else 0) (B := n) (n := n)
    fun a h1 h2 => by
      beta_reduce
      by_cases hc : a * a = (n : Int) ∧ mdP N a = r
      · rw [if_pos hc]; omega
      · rw [if_neg hc]; exact Nat.zero_le _
  refine Nat.le_trans h ?_
  have : (2 * n + 1) * n ≤ 2 * ((n + 1) * (n + 1)) := by
    have e : 2 * ((n + 1) * (n + 1)) = (2 * n + 1) * n + (3 * n + 2) := by ring
    omega
  exact this

theorem cvOEP_bd (N r s n : Nat) : (cv41 (oSP N r) (eSpP N s) n).natAbs ≤ 4 * (n + 1) ^ 6 := by
  unfold cv41
  have h := cs41_abs (f := fun d => oSP N r d * eSpP N s (n - d)) (N := n + 1)
    (B := 4 * ((n + 1) * (n + 1) * (n + 1))) fun d hd => by
      rw [Int.natAbs_mul]
      have h1 := oSP_bd3 N r d
      have h2 := eSpP_bd2 N s (n - d)
      have h1' : (oSP N r d).natAbs ≤ 2 * ((n + 1) * (n + 1)) :=
        Nat.le_trans h1 (Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega)))
      have h2' : (eSpP N s (n - d)).natAbs ≤ 2 * (n + 1) := Nat.le_trans h2 (by omega)
      calc (oSP N r d).natAbs * (eSpP N s (n - d)).natAbs ≤ (2 * ((n + 1) * (n + 1))) * (2 * (n + 1)) :=
            Nat.mul_le_mul h1' h2'
        _ = 4 * ((n + 1) * (n + 1) * (n + 1)) := by ring
  refine Nat.le_trans h ?_
  have e : (n + 1) * (4 * ((n + 1) * (n + 1) * (n + 1))) = 4 * ((n + 1) ^ 4) := by ring
  rw [e]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))

/-- The constant part of the class sums contributes `Σ_r U(r,0) O_r`. -/
theorem CUP_alt {N : Nat} (hN : 0 < N) (U : Nat → Nat → Int) (n : Nat) :
    CUP N U n = chIsum (fun r => chIsum (fun s => U r s * cv41 (oSP N r) (eSpP N s) n) N + U r 0 * oSP N r n) N := by
  unfold CUP
  refine cs41_congr fun r _ => ?_
  have hin : ∀ s, s < N → U r s * chIsum (fun d => oSP N r d * eSP N s (n - d)) (n + 1) =
      U r s * cv41 (oSP N r) (eSpP N s) n + (if s = 0 then U r s * oSP N r n else 0) := by
    intro s hs
    have e1 : chIsum (fun d => oSP N r d * eSP N s (n - d)) (n + 1) =
        cv41 (oSP N r) (eSpP N s) n +
          chIsum (fun d => if d = n then (if s = 0 then oSP N r d else 0) else 0) (n + 1) := by
      unfold cv41
      rw [← cs41_add]
      refine cs41_congr fun d hd => ?_
      rw [eSP_split hN s hs]
      by_cases h1 : d = n
      · rw [if_pos h1]
        by_cases h2 : s = 0
        · rw [if_pos ⟨h2, by omega⟩, if_pos h2]; unfold eSpP; ring
        · rw [if_neg (fun h => h2 h.1), if_neg h2]; unfold eSpP; ring
      · rw [if_neg h1, if_neg (fun h => h1 (by omega))]; unfold eSpP; ring
    rw [e1, cs41_pick (fun d => if s = 0 then oSP N r d else 0) (by omega)]
    by_cases h2 : s = 0
    · rw [if_pos h2, if_pos h2]; ring
    · rw [if_neg h2, if_neg h2]; ring
  rw [cs41_congr hin, cs41_add, cs41_pick (fun s => U r s * oSP N r n) hN]

/-- The truncated table. -/
abbrev UtP (N : Nat) (U : Nat → Nat → Int) (r s : Nat) : Int := if r < N ∧ s < N then U r s else 0

/-- **The lattice sum is the `q`-series of the lattice coefficients**, for any modulus `N > 0`. -/
theorem Lat_qP {N : Nat} (hN : 0 < N) (U : Nat → Nat → Int) (hU : ∀ r, r < N → ∀ s, s < N → (U r s).natAbs ≤ 1)
    (v : R) {K j : Nat} (h : DBound (g41 (cUP N U) (lamU v)) K j) : Eqv (LatN N U (tU41 v)) (dLim _ h) := by
  have hU' : ∀ r s, (UtP N U r s).natAbs ≤ 1 := fun r s => by
    unfold UtP
    by_cases h : r < N ∧ s < N
    · rw [if_pos h]; exact hU r h.1 s h.2
    · rw [if_neg h]; decide
  have hUr : ∀ r s n, (UtP N U r s * cv41 (oSP N r) (eSpP N s) n).natAbs ≤ 4 * (n + 1) ^ 6 := fun r s n => by
    rw [Int.natAbs_mul]
    calc (UtP N U r s).natAbs * _ ≤ 1 * (4 * (n + 1) ^ 6) := Nat.mul_le_mul (hU' r s) (cvOEP_bd N r s n)
      _ = 4 * (n + 1) ^ 6 := Nat.one_mul _
  have hYr : ∀ r n, (UtP N U r 0 * oSP N r n).natAbs ≤ 2 * (n + 1) ^ 6 := fun r n => by
    rw [Int.natAbs_mul]
    have h1 := oSP_bd3 N r n
    have h2 : (n + 1) * (n + 1) ≤ (n + 1) ^ 6 := by
      have h4 : (n + 1) ^ 6 = (n + 1) * (n + 1) * (n + 1) ^ 4 := by ring
      rw [h4]; exact Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (by omega))
    calc (UtP N U r 0).natAbs * (oSP N r n).natAbs ≤ 1 * (2 * (n + 1) ^ 6) :=
          Nat.mul_le_mul (hU' r 0) (Nat.le_trans h1 (Nat.mul_le_mul_left _ h2))
      _ = 2 * (n + 1) ^ 6 := Nat.one_mul _
  have cv0 : ∀ r s, cv41 (oSP N r) (eSpP N s) 0 = 0 := fun r s => by
    show 0 + oSP N r 0 * eSpP N s (0 - 0) = 0
    rw [Nat.sub_self, eSpP_zero]; ring
  have hcv0 : ∀ r s, UtP N U r s * cv41 (oSP N r) (eSpP N s) 0 = 0 := fun r s => by
    rw [cv0]; ring
  have hX : ∀ r s, DBound (g41 (fun n => UtP N U r s * cv41 (oSP N r) (eSpP N s) n) (lamU v))
      (4 * (10321920 * (Lv41 v + 1) ^ 8)) 0 := fun r s =>
    CF.qe_dbound (Lv41 v) (lamU_ge v) (hUr r s) (hcv0 r s)
  have hY : ∀ r, DBound (g41 (fun n => UtP N U r 0 * oSP N r n) (lamU v)) (2 * (10321920 * (Lv41 v + 1) ^ 8)) 0 :=
    fun r => CF.qe_dbound (Lv41 v) (lamU_ge v) (hYr r) (by
      show UtP N U r 0 * oSP N r 0 = 0
      rw [oSP_zero, Int.mul_zero])
  -- one product
  have hOE : ∀ r s, r < N → s < N →
      Eqv (ofZ (UtP N U r s) * (Ocl41 (N - 1) r (tU41 v) * Ecl41 (N - 1) s (tU41 v)))
        (dLim _ (hX r s) + ofZ (UtP N U r s) * (Ocl41 (N - 1) r (tU41 v) *
          (if s = 0 then ofR (R.ofQ 1) else ofR (R.ofQ 0)))) := by
    intro r s hr hs
    have hcv := CF.qe_dbound (Lv41 v) (lamU_ge v) (cvOEP_bd N r s) (cv0 r s)
    have hc : DBound (aconv (g41 (oSP N r) (lamU v)) (g41 (eSpP N s) (lamU v))) _ 0 :=
      dbound_of_eqv hcv (aconv41 _ _ _)
    have eP : Eqv (Ocl41 (N - 1) r (tU41 v) * (Psw41 (wcl41 (N - 1) s) (wcl41_bd (N - 1) s) (tU41 v) +
        Psw41 (wcl41 (N - 1) (cng41 (N - 1) s)) (wcl41_bd (N - 1) _) (tU41 v))) (dLim _ hcv) :=
      eqv_trans (mul_respects (Ocl_qP hN r hr v) (Ep_qP N s v)) (eqv_trans (cmul_lim (dOP hN r hr v) (dEpP N s v) hc)
        (dLim_congr _ _ (aconv41 _ _ _)))
    have eU : Eqv (ofZ (UtP N U r s) * dLim _ hcv) (dLim _ (hX r s)) :=
      eqv_trans (eqv_symm (dLim_cmul _ hcv (DBound_cmul _ hcv))) (dLim_congr _ _ fun n => ofZcx41 _ _ _)
    unfold Ecl41
    generalize Psw41 (wcl41 (N - 1) s) (wcl41_bd (N - 1) s) (tU41 v) +
      Psw41 (wcl41 (N - 1) (cng41 (N - 1) s)) (wcl41_bd (N - 1) _) (tU41 v) = E at eP
    generalize (if s = 0 then ofR (R.ofQ 1) else ofR (R.ofQ 0)) = C
    refine eqv_trans ?_ (add_respects (eqv_trans (mul_respects (eqv_refl _) eP) eU) (eqv_refl _))
    exact CE.eqv [ofZ (UtP N U r s), Ocl41 (N - 1) r (tU41 v), C, E]
      (e1 := .mul (.var 0) (.mul (.var 1) (.add (.var 2) (.var 3))))
      (e2 := .add (.mul (.var 0) (.mul (.var 1) (.var 3))) (.mul (.var 0) (.mul (.var 1) (.var 2))))
      (fun v => by cering) (fun v => by cering)
  -- the constant column
  have hC : ∀ r, r < N → Eqv (esum (fun s => ofZ (UtP N U r s) * (Ocl41 (N - 1) r (tU41 v) *
      (if s = 0 then ofR (R.ofQ 1) else ofR (R.ofQ 0)))) N) (dLim _ (hY r)) := by
    intro r hr
    refine eqv_trans (esum_single1 (l := 0) hN fun k _ hk => ?_) ?_
    · show Eqv (ofZ (UtP N U r k) * (Ocl41 (N - 1) r (tU41 v) * (if k = 0 then ofR (R.ofQ 1) else ofR (R.ofQ 0)))) _
      rw [if_neg hk]
      exact eqv_trans (mul_respects (eqv_refl _) (mul_zero_eqv _)) (mul_zero_eqv _)
    · show Eqv (ofZ (UtP N U r 0) * (Ocl41 (N - 1) r (tU41 v) *
        (if (0 : Nat) = 0 then ofR (R.ofQ 1) else ofR (R.ofQ 0)))) _
      rw [if_pos rfl]
      refine eqv_trans (mul_respects (eqv_refl _) (eqv_trans (CE.eqv [Ocl41 (N - 1) r (tU41 v)]
        (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0) (fun v => by cering) (fun v => by cering))
        (Ocl_qP hN r hr v))) ?_
      exact eqv_trans (eqv_symm (dLim_cmul _ (dOP hN r hr v) (DBound_cmul _ (dOP hN r hr v))))
        (dLim_congr _ _ fun n => ofZcx41 _ _ _)
  -- the rows
  have hrow : ∀ r, DBound (fun i => esum (fun s => g41 (fun n => UtP N U r s * cv41 (oSP N r) (eSpP N s) n)
      (lamU v) i) N + g41 (fun n => UtP N U r 0 * oSP N r n) (lamU v) i) _ 0 :=
    fun r => DBound_add (dbound_esum (fun s => hX r s) N) (hY r)
  have hR : ∀ r, r < N → Eqv (esum (fun s => ofZ (UtP N U r s) *
      (Ocl41 (N - 1) r (tU41 v) * Ecl41 (N - 1) s (tU41 v))) N) (dLim _ (hrow r)) := by
    intro r hr
    refine eqv_trans (esum_respects' fun s hs => hOE r s hr hs) (eqv_trans (esum_add2 _ _ _) ?_)
    refine eqv_trans (add_respects (esum_dLim (fun s => hX r s) N) (hC r hr)) ?_
    exact eqv_symm (dLim_add _ _ _)
  have hU1 : Eqv (LatN N U (tU41 v)) (LatN N (UtP N U) (tU41 v)) :=
    esum_respects' fun r hr => esum_respects' fun s hs => by
      show Eqv (ofZ (U r s) * _) (ofZ (UtP N U r s) * _)
      unfold UtP; rw [if_pos ⟨hr, hs⟩]; exact eqv_refl _
  have hcU : ∀ n, cUP N (UtP N U) n = cUP N U n := fun n => by
    unfold cUP
    exact zbx41_congr fun a _ _ => zbx41_congr fun b _ _ => by
      unfold UtP; rw [if_pos (show mdP N a < N ∧ mdP N b < N from ⟨mdP_lt hN a, mdP_lt hN b⟩)]
  refine eqv_trans hU1 ?_
  unfold LatN
  refine eqv_trans (esum_respects' fun r hr => hR r hr) (eqv_trans (esum_dLim hrow N) (dLim_congr _ _ fun n => ?_))
  refine eqv_trans (esum_respects' fun r _ => add_respects (esum_ofZC41 _ _ _) (eqv_refl _)) ?_
  refine eqv_trans (esum_respects' fun r _ => eqv_symm (rd_alg _ _ _)) ?_
  refine eqv_trans (esum_respects' fun r _ => mul_respects (ofZ_add _ _) (eqv_refl _)) ?_
  refine eqv_trans (esum_ofZC41 _ _ _) ?_
  show Cx.Eqv (ofZ _ * _) (ofZ (cUP N U n) * _)
  rw [← CUP_alt hN, CUP_eq hN, hcU]
  exact eqv_refl _

end TDLean.Millennium.BSD.MCx
