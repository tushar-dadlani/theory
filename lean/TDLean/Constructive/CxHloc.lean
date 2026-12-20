/-
  TDLean.Constructive.CxHloc -- **A6f (Selberg): the multiplicative weight of `ρ` in `S(ε)`**.

  The weight `h(ρ) = σ*(ρ)B_ρ²(∏N_p/D_ρ)²` of `ρ` in `Σ_ρ |J_ε(ρ)|Ŷ_ρ²` is `mulN hNum ρ / mulN hDen ρ` with local factors
  `hNum(pᵉ) = (pᵉ + p^{e−1})p²N_p(e)²`, `hDen(pᵉ) = (p − 1)²(pᵉD_p(e))²`. With `f_N(p) = 241`, `f_N(pᵏ) = 6(2k+4)²pᵏ`:
  **`ρ² h(ρ) ≤ (f_N ⋆ id)(ρ)`** (`h_pt`), from the local inequalities `(p+1)(p+7)² ≤ (p−1)²(p+241)` and
  `p(p+1) ≤ 6(p−1)²` (`loc_h`). Also `|J_ε(ρ)| ≤ σ*(ρ) = Σ_{d∣ρ}|μ(d)|ρ/d` (`Jf_abs_le`), the bookkeeping identity
  `σ*·(B_ρ∏N_p)²·hDen = hNum·(F_S D_ρ)²` (`h_ident`), and so **`|J_ε(ρ)|Ŷ_ρ² ≤ K²h(ρ)`**,
  `K = 64η(e^{2η log(N+1)}C₁₃)²e^{ε log(N+1)}` (`JY_le`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxSdec
import TDLean.Core.Ring
import TDLean.Core.SetTac

namespace TDLean.Constructive

open Q TDLean.Factor TDLean.Factor.FactorGraph

set_option linter.unusedSimpArgs false

namespace Cx

/-- Local numerator of `h`. -/
abbrev hNum (i e : Nat) : Int :=
  if e = 0 then 1 else ((nthPrime i : Int) ^ e + (nthPrime i : Int) ^ (e - 1)) * (nthPrime i : Int) ^ 2 * hNl (nthPrime i) e ^ 2

/-- Local denominator of `h`. -/
abbrev hDen (i e : Nat) : Int :=
  if e = 0 then 1 else ((nthPrime i : Int) - 1) ^ 2 * ((nthPrime i : Int) ^ e * hDl (nthPrime i) e) ^ 2

/-- `f_N(p) = 241`, `f_N(pᵏ) = 6(2k+4)²pᵏ` (`k ≥ 2`). -/
abbrev fNc (i k : Nat) : Int :=
  if k = 0 then 1 else if k = 1 then 241 else 6 * (2 * (k : Int) + 4) ^ 2 * (nthPrime i : Int) ^ k

theorem isq_nonneg (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos h h

theorem fNc_nonneg (i k : Nat) : 0 ≤ fNc i k := by
  have hp := nthPrime_two i
  show 0 ≤ (if k = 0 then (1 : Int) else if k = 1 then 241 else 6 * (2 * (k : Int) + 4) ^ 2 * (nthPrime i : Int) ^ k)
  split
  · decide
  · split
    · decide
    · exact Int.mul_nonneg (Int.mul_nonneg (by decide) (Int.pow_nonneg (by omega))) (Int.pow_nonneg (by omega))

theorem cid_nonneg (i k : Nat) : 0 ≤ cid i k := Int.pow_nonneg (by have := nthPrime_two i; omega)

theorem hDen_pos (i e : Nat) : 0 < hDen i e := by
  have hp := nthPrime_two i
  show 0 < (if e = 0 then (1 : Int) else ((nthPrime i : Int) - 1) ^ 2 * ((nthPrime i : Int) ^ e * hDl (nthPrime i) e) ^ 2)
  split
  · decide
  · refine Int.mul_pos (Int.pow_pos (by omega)) (Int.pow_pos (Int.mul_pos (Int.pow_pos (by omega)) (hDl_pos i e)))

theorem hNum_nonneg (i e : Nat) : 0 ≤ hNum i e := by
  have hp := nthPrime_two i
  show 0 ≤ (if e = 0 then (1 : Int) else ((nthPrime i : Int) ^ e + (nthPrime i : Int) ^ (e - 1)) * (nthPrime i : Int) ^ 2 *
    hNl (nthPrime i) e ^ 2)
  split
  · decide
  · exact Int.mul_nonneg (Int.mul_nonneg (Int.add_nonneg (Int.pow_nonneg (by omega)) (Int.pow_nonneg (by omega)))
      (Int.pow_nonneg (by omega))) (by rw [Int.pow_succ, Int.pow_one]; exact isq_nonneg _)

theorem cconv_last_le (c c' : Nat → Nat → Int) (hc : ∀ i k, 0 ≤ c i k) (hc' : ∀ i k, 0 ≤ c' i k) (i e : Nat) :
    c i e * c' i 0 ≤ cconv c c' i e := by
  unfold cconv
  rw [lsum_range_succ, Nat.sub_self]
  have := lsum_range_nonneg (f := fun k => c i k * c' i (e - k)) e fun k _ => Int.mul_nonneg (hc i k) (hc' i _)
  omega

/-- **The local inequality** `hNum(e)·p^{2e} ≤ hDen(e)·(f_N ⋆ id)(pᵉ)`. -/
theorem loc_h (i e : Nat) : hNum i e * (cid i e * cid i e) ≤ hDen i e * cconv fNc cid i e := by
  have hp := nthPrime_two i
  iset p : Int := (nthPrime i : Int)
  have hp0 : 0 ≤ p := by omega
  by_cases he0 : e = 0
  · subst he0
    show (if 0 = 0 then (1 : Int) else _) * (p ^ 0 * p ^ 0) ≤ (if 0 = 0 then (1 : Int) else _) * (fNc i 0 * cid i 0 + 0)
    rw [if_pos rfl, if_pos rfl]; exact Int.le_of_eq rfl
  by_cases he1 : e = 1
  · subst he1
    have hc : cconv fNc cid i 1 = p + 241 := by
      show fNc i 0 * cid i (1 - 0) + (fNc i 1 * cid i (1 - 1) + 0) = p + 241
      show 1 * p ^ 1 + (241 * p ^ 0 + 0) = p + 241
      rw [Int.pow_one, Int.pow_zero]; iring
    rw [hc]
    show (if 1 = 0 then (1 : Int) else (p ^ 1 + p ^ (1 - 1)) * p ^ 2 * (if 1 = 0 then (1 : Int) else if 1 = 1 then p + 7 else _) ^ 2) *
        (p ^ 1 * p ^ 1) ≤ (if 1 = 0 then (1 : Int) else (p - 1) ^ 2 * (p ^ 1 * (if 1 = 1 then p else 1)) ^ 2) * (p + 241)
    rw [if_neg (by decide), if_neg (by decide), if_pos rfl, if_neg (by decide), if_pos rfl]
    have key : (p - 1) ^ 2 * (p + 241) - (p + 1) * (p + 7) ^ 2 = 32 * ((7 * p - 3) * (p - 2)) := by iring
    have hk : 0 ≤ (7 * p - 3) * (p - 2) := Int.mul_nonneg (by omega) (by omega)
    have hp4 : 0 ≤ p ^ 4 := Int.pow_nonneg hp0
    have e1 : (p ^ 1 + p ^ (1 - 1)) * p ^ 2 * (p + 7) ^ 2 * (p ^ 1 * p ^ 1) = p ^ 4 * ((p + 1) * (p + 7) ^ 2) := by
      rw [show 1 - 1 = 0 from rfl]; iring
    have e2 : (p - 1) ^ 2 * (p ^ 1 * p) ^ 2 * (p + 241) = p ^ 4 * ((p - 1) ^ 2 * (p + 241)) := by iring
    rw [e1, e2]
    exact Int.mul_le_mul_of_nonneg_left (by omega) hp4
  -- `e ≥ 2`
  have hc : fNc i e * cid i 0 ≤ cconv fNc cid i e := cconv_last_le _ _ fNc_nonneg cid_nonneg i e
  have hfe : fNc i e = 6 * (2 * (e : Int) + 4) ^ 2 * p ^ e := by
    show (if e = 0 then (1 : Int) else if e = 1 then 241 else _) = _; rw [if_neg he0, if_neg he1]
  rw [hfe, show cid i 0 = 1 from Int.pow_zero _, Int.mul_one] at hc
  have hD : hDen i e = (p - 1) ^ 2 * (p ^ e) ^ 2 := by
    show (if e = 0 then (1 : Int) else (p - 1) ^ 2 * (p ^ e * (if e = 1 then p else 1)) ^ 2) = _
    rw [if_neg he0, if_neg he1, Int.mul_one]
  have hN : hNum i e = (p ^ e + p ^ (e - 1)) * p ^ 2 * (2 * (e : Int) + 4) ^ 2 := by
    show (if e = 0 then (1 : Int) else (p ^ e + p ^ (e - 1)) * p ^ 2 *
      (if e = 0 then (1 : Int) else if e = 1 then p + 7 else 2 * (e : Int) + 4) ^ 2) = _
    rw [if_neg he0, if_neg he0, if_neg he1]
  rw [hN, hD]
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
  rw [show k + 1 - 1 = k from rfl]
  iset q := p ^ k
  have hq : 0 ≤ q := Int.pow_nonneg hp0
  have hpe : p ^ (k + 1) = q * p := Int.pow_succ p k
  have hcid : cid i (k + 1) = q * p := hpe
  rw [hcid]
  have hD0 : 0 ≤ (p - 1) ^ 2 * (q * p) ^ 2 := Int.mul_nonneg (Int.pow_nonneg (by omega)) (Int.pow_nonneg (Int.mul_nonneg hq hp0))
  refine Int.le_trans ?_ (Int.mul_le_mul_of_nonneg_left hc hD0)
  rw [hpe]
  have key : 6 * (p - 1) ^ 2 - p * (p + 1) = (5 * p - 3) * (p - 2) := by iring
  have hk : 0 ≤ (5 * p - 3) * (p - 2) := Int.mul_nonneg (by omega) (by omega)
  have hA : 0 ≤ (2 * ((k + 1 : Nat) : Int) + 4) ^ 2 * (q * p) ^ 2 * q := by
    refine Int.mul_nonneg (Int.mul_nonneg ?_ (Int.pow_nonneg (Int.mul_nonneg hq hp0))) hq
    rw [Int.pow_succ, Int.pow_one]; exact isq_nonneg _
  have e1 : (q * p + q) * p ^ 2 * (2 * ((k + 1 : Nat) : Int) + 4) ^ 2 * (q * p * (q * p)) =
      ((2 * ((k + 1 : Nat) : Int) + 4) ^ 2 * (q * p) ^ 2 * q) * (p * (p + 1)) * p := by iring
  have e2 : (p - 1) ^ 2 * (q * p) ^ 2 * (6 * (2 * ((k + 1 : Nat) : Int) + 4) ^ 2 * (q * p)) =
      ((2 * ((k + 1 : Nat) : Int) + 4) ^ 2 * (q * p) ^ 2 * q) * (6 * (p - 1) ^ 2) * p := by iring
  rw [e1, e2]
  exact Int.mul_le_mul_of_nonneg_right (Int.mul_le_mul_of_nonneg_left (by omega) hA) hp0

/-- **`h(ρ)ρ² ≤ (f_N ⋆ id)(ρ)·hDen(ρ)`**, i.e. `ρ² h(ρ) ≤ (f_N ⋆ id)(ρ)`. -/
theorem h_pt {ρ : Nat} (hρ : 0 < ρ) :
    mulN hNum ρ * ((ρ : Int) * (ρ : Int)) ≤ mulN hDen ρ * mulN (cconv fNc cid) ρ := by
  rw [← mulN_cid hρ]
  unfold mulN mulV
  rw [← zprod_mul, ← zprod_mul, ← zprod_mul]
  exact zprod_le (fun i => Int.mul_nonneg (hNum_nonneg _ _) (Int.mul_nonneg (cid_nonneg _ _) (cid_nonneg _ _)))
    (fun i => loc_h i _) ρ

/-! ## `|J_ε(ρ)| ≤ σ*(ρ) = Σ_{d∣ρ} |μ(d)| ρ/d` -/

/-- `|μ|` locally. -/
abbrev cAbsMu (_ : Nat) (k : Nat) : Int := if k ≤ 1 then 1 else 0

theorem zprod_natAbs (f : Nat → Int) : ∀ n, ((zprod f n).natAbs : Int) = zprod (fun i => ((f i).natAbs : Int)) n
  | 0 => rfl
  | n + 1 => by
    show (((zprod f n) * f n).natAbs : Int) = zprod _ n * _
    rw [Int.natAbs_mul, Int.natCast_mul, zprod_natAbs f n]

theorem natAbs_muNat {n : Nat} (hn : 0 < n) : ((muNat n).natAbs : Int) = mulN cAbsMu n := by
  rw [← mulN_cMu hn]
  unfold mulN mulV
  rw [zprod_natAbs]
  refine zprod_congr n fun i _ => ?_
  show ((cMu i (FactorGraph.exp (ofNat n) i)).natAbs : Int) = cAbsMu i (FactorGraph.exp (ofNat n) i)
  generalize FactorGraph.exp (ofNat n) i = k
  unfold cMu cAbsMu
  by_cases h0 : k = 0
  · subst h0; rfl
  · by_cases h1 : k = 1
    · subst h1; rfl
    · rw [if_neg h0, if_neg h1, if_neg (by omega)]; rfl

theorem zsum_eq_lsum (f : Nat → Int) : ∀ n, TDLean.Factor.zsum f n = lsum (fun d => f (d + 1)) (List.range n)
  | 0 => rfl
  | n + 1 => by rw [lsum_range_succ, ← zsum_eq_lsum f n]; rfl

/-- `m^{1−ε} ≤ m`. -/
theorem fpow_le {ε : Q} (hε0 : Q.Le 0 ε) {m : Nat} (hm : 0 < m) :
    R.Le (R.abs (fpow (w0e ε) m)) (R.ofQ (ofInt (m : Int))) := by
  have hnn : R.Le (R.ofQ 0) (fpow (w0e ε) m) := R.exp_nonneg _
  refine R.le_of_eqv_of_le (R.abs_of_nonneg hnn) ?_
  show R.Le (R.exp (-(R.ofQ (-(w0e ε)) * R.lnat (m - 1)))) _
  iset L := R.lnat (m - 1)
  have e1 : R.Eqv (-(R.ofQ (-(w0e ε)) * L)) (L + -(R.ofQ ε * L)) :=
    RE.eqv [L] (e1 := .neg (.mul (.const (-(w0e ε))) (.var 0))) (e2 := .add (.var 0) (.neg (.mul (.const ε) (.var 0))))
      fun _ => by simp only [RE.ev]; unfold w0e; qeqA
  have h1 : R.Le (L + -(R.ofQ ε * L)) L := by
    have hx : R.Le (R.ofQ 0) (R.ofQ ε * L) := R.mul_nonneg (R.ofQ_le hε0) (R.lnat_nonneg _)
    refine R.le_trans (R.add_le_add (R.le_refl L) (R.le_trans (R.neg_le_neg hx) (R.le_of_eqv (RE.eqv []
      (e1 := .neg (.const 0)) (e2 := .const 0) fun _ => by simp only [RE.ev]; decide)))) (R.le_of_eqv ?_)
    exact RE.eqv [L] (e1 := .add (.var 0) (.const 0)) (e2 := .var 0) fun _ => by simp only [RE.ev]; qeqA
  refine R.le_trans (R.exp_mono (R.le_trans (R.le_of_eqv e1) h1)) (R.le_of_eqv (R.eqv_trans (R.exp_lnat (m - 1)) ?_))
  rw [Nat.sub_add_cancel hm]; exact R.eqv_refl _

/-- **`|J_ε(ρ)| ≤ σ*(ρ)`**, `σ* = |μ| ⋆ id`. -/
theorem Jf_abs_le {ε : Q} (hε0 : Q.Le 0 ε) {ρ : Nat} (hρ : 0 < ρ) :
    R.Le (R.abs (Jf (fpow (w0e ε)) ρ)) (R.ofQ (ofInt (mulN (cconv cAbsMu cid) ρ))) := by
  unfold Jf
  refine R.le_trans (abs_sumR_le _ _) ?_
  have hterm : ∀ d, d ≤ ρ - 1 → R.Le (R.abs (if (d + 1) ∣ ρ then R.ofQ (ofInt (muNat (d + 1))) * fpow (w0e ε) (ρ / (d + 1))
      else R.ofQ 0)) (R.ofQ (ofInt (if (d + 1) ∣ ρ then ((muNat (d + 1)).natAbs : Int) * ((ρ / (d + 1) : Nat) : Int) else 0))) := by
    intro d _
    by_cases hd : (d + 1) ∣ ρ
    · rw [if_pos hd, if_pos hd]
      have hq : 0 < ρ / (d + 1) := Nat.div_pos (Nat.le_of_dvd hρ hd) (Nat.succ_pos d)
      have hmu : R.Le (R.abs (R.ofQ (ofInt (muNat (d + 1))))) (R.ofQ (ofInt ((muNat (d + 1)).natAbs : Int))) :=
        absQle (by unfold Q.Le Q.abs ofInt; exact Int.le_refl _)
      refine R.le_trans (R.le_of_eqv (R.abs_mul_eqv _ _)) (R.le_trans (rmul_le2 hmu (fpow_le hε0 hq)
        (R.ofQ_le (ofInt_nonneg _)) (R.abs_nonneg _)) (R.le_of_eqv ?_))
      exact R.eqv_symm (ofQ_mulA (ofInt _) (ofInt _))
    · rw [if_neg hd, if_neg hd]; exact R.le_of_eqv (R.abs_of_nonneg (R.le_refl _))
  refine R.le_trans (R.sumR_le hterm) (R.le_of_eqv (R.eqv_trans (sumR_ofInt _ _) ?_))
  rw [Nat.sub_add_cancel hρ, ← conv_range _ _ (fun _ => rfl) (fun _ => rfl) hρ, zsum_eq_lsum]
  have e : ∀ d, d < ρ → (if (d + 1) ∣ ρ then ((muNat (d + 1)).natAbs : Int) * ((ρ / (d + 1) : Nat) : Int) else 0) =
      (if ρ % (d + 1) = 0 then mulN cAbsMu (d + 1) * mulN cid (ρ / (d + 1)) else 0) := fun d _ => by
    by_cases hd : (d + 1) ∣ ρ
    · rw [if_pos hd, if_pos (Nat.mod_eq_zero_of_dvd hd), natAbs_muNat (Nat.succ_pos d),
        mulN_cid (Nat.div_pos (Nat.le_of_dvd hρ hd) (Nat.succ_pos d))]
    · rw [if_neg hd, if_neg (fun h => hd (Nat.dvd_of_mod_eq_zero h))]
  rw [lsum_range_congr _ e]; exact R.eqv_refl _

/-! ## The weight `h(ρ)` -/

theorem cconv_absmu (i : Nat) {e : Nat} (he : 0 < e) :
    cconv cAbsMu cid i e = (nthPrime i : Int) ^ e + (nthPrime i : Int) ^ (e - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
  unfold cconv
  rw [lsum_range_succ', lsum_range_succ', lsum_range_congr (g := fun _ => (0 : Int)) _ fun j _ => by
    show cAbsMu i (j + 1 + 1) * _ = 0; unfold cAbsMu; rw [if_neg (by omega), Int.zero_mul], lsum_range_const, Int.mul_zero]
  show cAbsMu i 0 * cid i (k + 1 - 0) + (cAbsMu i (0 + 1) * cid i (k + 1 - (0 + 1)) + 0) = _
  rw [show cAbsMu i 0 = 1 from rfl, show cAbsMu i (0 + 1) = 1 from rfl, Nat.sub_zero, show k + 1 - (0 + 1) = k by omega,
    Int.one_mul, Int.one_mul, Int.add_zero]; rfl

/-- `∏_{i<M} N_{pᵢ}(eᵢ(ρ))`. -/
abbrev hNP (ρ M : Nat) : Int := zprod (fun i => hNl (nthPrime i) (FactorGraph.exp (ofNat ρ) i)) M

/-- **The weight identity** `σ*·(R_S ∏N)²·hDen = hNum·(F_S D_ρ)²`. -/
theorem h_ident {ρ : Nat} (hρ : 0 < ρ) (N : Nat) :
    mulN (cconv cAbsMu cid) ρ * (RSp (Sρ ρ) ρ * hNP ρ (Mρ ρ N)) * (RSp (Sρ ρ) ρ * hNP ρ (Mρ ρ N)) * mulN hDen ρ =
      mulN hNum ρ * (FSp (Sρ ρ) ρ * Dρ ρ (Mρ ρ N)) * (FSp (Sρ ρ) ρ * Dρ ρ (Mρ ρ N)) := by
  iset M := Mρ ρ N
  iset L := ρ + M
  have hst1 : ∀ i, ρ ≤ i → FactorGraph.exp (ofNat ρ) i = 0 := fun i hi => ofNat_stage hρ i hi
  have hst2 : ∀ i, M ≤ i → FactorGraph.exp (ofNat ρ) i = 0 := fun i hi => by
    have := supp_lt_Mρ (N := N) hρ i
    by_cases h : 0 < FactorGraph.exp (ofNat ρ) i
    · exact absurd (this h) (by omega)
    · omega
  have hS : ∀ i, ρ ≤ i → Sρ ρ i = false := Sρ_bound hρ
  have hσ : mulN (cconv cAbsMu cid) ρ = zprod (fun i => cconv cAbsMu cid i (FactorGraph.exp (ofNat ρ) i)) L :=
    (zprod_stableL (fun i hi => by rw [hst1 i hi]; rfl) (Nat.le_add_right ρ M)).symm
  have hR : RSp (Sρ ρ) ρ = zprod (fun i => cRs (Sρ ρ) i 0) L :=
    (zprod_stableL (fun i hi => by show (if Sρ ρ i = true then _ else _) = _; rw [hS i hi]; rfl) (Nat.le_add_right ρ M)).symm
  have hF : FSp (Sρ ρ) ρ = zprod (fun i => cFs (Sρ ρ) i 0) L :=
    (zprod_stableL (fun i hi => by show (if Sρ ρ i = true then _ else _) = _; rw [hS i hi]; rfl) (Nat.le_add_right ρ M)).symm
  have hN : hNP ρ M = zprod (fun i => hNl (nthPrime i) (FactorGraph.exp (ofNat ρ) i)) L :=
    (zprod_stableL (fun i hi => by rw [hst2 i hi]; rfl) (Nat.le_add_left M ρ)).symm
  have hDl' : zprod (fun i => hDl (nthPrime i) (FactorGraph.exp (ofNat ρ) i)) M =
      zprod (fun i => hDl (nthPrime i) (FactorGraph.exp (ofNat ρ) i)) L :=
    (zprod_stableL (fun i hi => by rw [hst2 i hi]; rfl) (Nat.le_add_left M ρ)).symm
  have hρv : (ρ : Int) = zprod (fun i => ((nthPrime i : Nat) : Int) ^ FactorGraph.exp (ofNat ρ) i) L := by
    have h1 := zprod_cast (fun i => nthPrime i ^ FactorGraph.exp (ofNat ρ) i) L
    push_cast at h1
    rw [h1, ← eval_eq (fun i hi => hst1 i (by omega)), eval_ofNat ρ hρ]
  have hNum' : mulN hNum ρ = zprod (fun i => hNum i (FactorGraph.exp (ofNat ρ) i)) L :=
    (zprod_stableL (fun i hi => by rw [hst1 i hi]; rfl) (Nat.le_add_right ρ M)).symm
  have hDen' : mulN hDen ρ = zprod (fun i => hDen i (FactorGraph.exp (ofNat ρ) i)) L :=
    (zprod_stableL (fun i hi => by rw [hst1 i hi]; rfl) (Nat.le_add_right ρ M)).symm
  show _ = _ * (_ * ((ρ : Int) * zprod (fun i => hDl (nthPrime i) (FactorGraph.exp (ofNat ρ) i)) M)) *
    (_ * ((ρ : Int) * zprod (fun i => hDl (nthPrime i) (FactorGraph.exp (ofNat ρ) i)) M))
  rw [hσ, hR, hF, hN, hDl', hρv, hNum', hDen']
  simp only [← zprod_mul]
  refine zprod_congr L fun i _ => ?_
  have hp := nthPrime_two i
  by_cases he : FactorGraph.exp (ofNat ρ) i = 0
  · have hSi : Sρ ρ i = false := by show decide _ = false; rw [he]; rfl
    show cconv cAbsMu cid i _ * ((if Sρ ρ i = true then _ else 1) * _) * ((if Sρ ρ i = true then _ else 1) * _) * hDen i _ =
      hNum i _ * ((if Sρ ρ i = true then _ else 1) * (_ * _)) * ((if Sρ ρ i = true then _ else 1) * (_ * _))
    rw [hSi, he]; rfl
  · have he0 : 0 < FactorGraph.exp (ofNat ρ) i := by omega
    have hSi : Sρ ρ i = true := by show decide _ = true; exact decide_eq_true he0
    show cconv cAbsMu cid i _ * ((if Sρ ρ i = true then _ else 1) * _) * ((if Sρ ρ i = true then _ else 1) * _) * hDen i _ =
      hNum i _ * ((if Sρ ρ i = true then _ else 1) * (_ * _)) * ((if Sρ ρ i = true then _ else 1) * (_ * _))
    rw [hSi, cconv_absmu i he0]
    show _ = (if FactorGraph.exp (ofNat ρ) i = 0 then (1 : Int) else _) * _ * _
    unfold hDen
    rw [if_neg he, if_neg he]
    simp only [ite_true]
    iring

theorem zprod_nonneg' {f : Nat → Int} (h : ∀ i, 0 ≤ f i) : ∀ n, 0 ≤ zprod f n
  | 0 => show (0 : Int) ≤ 1 by decide
  | n + 1 => Int.mul_nonneg (zprod_nonneg' h n) (h n)

theorem hNl_pos (p e : Nat) : 0 < hNl p e := by
  show 0 < (if e = 0 then (1 : Int) else if e = 1 then (p : Int) + 7 else 2 * (e : Int) + 4)
  split
  · decide
  · split <;> omega

theorem mulN_hDen_pos (ρ : Nat) : 0 < mulN hDen ρ := zprod_pos' (fun i => hDen_pos i _) ρ

/-- `h(ρ) = hNum(ρ)/hDen(ρ)`. -/
abbrev hQ (ρ : Nat) : Q := ⟨mulN hNum ρ, (mulN hDen ρ).toNat, by have := mulN_hDen_pos ρ; omega⟩

/-- The `Q` factor `∏N_p/D_ρ` of `W_le_loc`. -/
abbrev wq (ρ N : Nat) (hρ : 0 < ρ) : Q :=
  ⟨hNP ρ (Mρ ρ N), (Dρ ρ (Mρ ρ N)).toNat, by have := Dρ_pos hρ (Mρ ρ N); omega⟩

theorem hq_le {ρ : Nat} (hρ : 0 < ρ) (N : Nat) :
    Q.Le (ofInt (mulN (cconv cAbsMu cid) ρ) * (BS (Sρ ρ) ρ * wq ρ N hρ) * (BS (Sρ ρ) ρ * wq ρ N hρ)) (hQ ρ) := by
  have hD := Dρ_pos hρ (Mρ ρ N)
  have hF := FSp_pos (Sρ ρ) ρ
  have hH := mulN_hDen_pos ρ
  unfold Q.Le
  simp only [mul_num, mul_den]
  show _ * (((mulN hDen ρ).toNat : Nat) : Int) ≤ mulN hNum ρ * ((1 * ((FSp (Sρ ρ) ρ).toNat * (Dρ ρ (Mρ ρ N)).toNat) *
    ((FSp (Sρ ρ) ρ).toNat * (Dρ ρ (Mρ ρ N)).toNat) : Nat) : Int)
  push_cast
  rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]
  refine Int.le_of_eq ?_
  have := h_ident hρ N
  show mulN (cconv cAbsMu cid) ρ * (RSp (Sρ ρ) ρ * hNP ρ (Mρ ρ N)) * (RSp (Sρ ρ) ρ * hNP ρ (Mρ ρ N)) * mulN hDen ρ = _
  rw [this]; iring

/-- **The `ρ`-term of `S(ε)`**: `|J_ε(ρ)|·|Ŷ_ρ|² ≤ K²·h(ρ)` with `K = 64η(e^{2ηℓ}C₁₃)²e^{εℓ}`. -/
theorem JY_le (ρ : Nat) (hρ : 0 < ρ) {m : Nat} {ε : Q} (hε0 : Q.Le 0 ε) (hε : Q.Le (ε + ε) (invSucc m)) (N : Nat) :
    R.Le (R.abs (Jf (fpow (w0e ε)) ρ) * (R.abs (Yhat ρ (w0e ε) (invSucc m) N) * R.abs (Yhat ρ (w0e ε) (invSucc m) N)))
      (((R.ofQ (mq 64 * invSucc m) * ((R.exp (R.ofQ 2 * (R.ofQ (invSucc m) * R.lnat N)) * R.ofQ C13q) *
        (R.exp (R.ofQ 2 * (R.ofQ (invSucc m) * R.lnat N)) * R.ofQ C13q)) * R.exp (R.ofQ ε * R.lnat N)) *
       (R.ofQ (mq 64 * invSucc m) * ((R.exp (R.ofQ 2 * (R.ofQ (invSucc m) * R.lnat N)) * R.ofQ C13q) *
        (R.exp (R.ofQ 2 * (R.ofQ (invSucc m) * R.lnat N)) * R.ofQ C13q)) * R.exp (R.ofQ ε * R.lnat N))) * R.ofQ (hQ ρ)) := by
  iset E := R.exp (R.ofQ 2 * (R.ofQ (invSucc m) * R.lnat N)) * R.ofQ C13q
  iset X := R.exp (R.ofQ ε * R.lnat N)
  iset K := R.ofQ (mq 64 * invSucc m) * (E * E) * X
  iset B := BS (Sρ ρ) ρ
  iset w := wq ρ N hρ
  have hE0 : R.Le (R.ofQ 0) E := R.mul_nonneg (R.exp_nonneg _) (R.ofQ_le (ofInt_nonneg _))
  have hB0 : Q.Le 0 B := by
    unfold Q.Le; show 0 * _ ≤ RSp (Sρ ρ) ρ * 1
    have : 0 ≤ RSp (Sρ ρ) ρ := Int.le_of_lt (zprod_pos' (fun i => by
      have := nthPrime_two i; show 0 < (if Sρ ρ i = true then _ else _ : Int); split <;> omega) ρ)
    omega
  have hw0 : Q.Le 0 w := by
    unfold Q.Le; show 0 * _ ≤ hNP ρ (Mρ ρ N) * 1
    have : 0 ≤ hNP ρ (Mρ ρ N) := Int.le_of_lt (zprod_pos' (fun i => hNl_pos _ _) _)
    omega
  have hη0 : Q.Le 0 (invSucc m) := invSucc_nonneg m
  have hK0 : R.Le (R.ofQ 0) K := R.mul_nonneg (R.mul_nonneg (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg 64) hη0))
    (R.mul_nonneg hE0 hE0)) (R.exp_nonneg _)
  have hbq0 : R.Le (R.ofQ 0) (R.ofQ (B * w)) := R.ofQ_le (Q.mul_nonneg hB0 hw0)
  -- `|Ŷ| ≤ K·(B w)`
  have hY : R.Le (R.abs (Yhat ρ (w0e ε) (invSucc m) N)) (K * R.ofQ (B * w)) := by
    have hA0 : R.Le (R.ofQ 0) (R.ofQ (mq 64 * B * invSucc m) * (E * E)) :=
      R.mul_nonneg (R.ofQ_le (Q.mul_nonneg (Q.mul_nonneg (ofInt_nonneg 64) hB0) hη0)) (R.mul_nonneg hE0 hE0)
    refine R.le_trans (Yhat_le ρ hρ hε0 hε N) (R.le_trans (R.mul_le_mul_left' hA0 (W_le_loc ρ hρ hε0 N)) (R.le_of_eqv ?_))
    refine R.eqv_trans (R.mul_respects (R.mul_respects (R.eqv_trans (ofQ_mulA _ _) (R.mul_respects (ofQ_mulA _ _) (R.eqv_refl _)))
      (R.eqv_refl _)) (R.eqv_refl _)) ?_
    refine R.eqv_trans ?_ (R.mul_respects (R.mul_respects (R.mul_respects (R.eqv_symm (ofQ_mulA _ _)) (R.eqv_refl _)) (R.eqv_refl _))
      (R.eqv_symm (ofQ_mulA _ _)))
    exact RE.eqv [R.ofQ (mq 64), R.ofQ B, R.ofQ (invSucc m), E, X, R.ofQ w]
      (e1 := .mul (.mul (.mul (.mul (.var 0) (.var 1)) (.var 2)) (.mul (.var 3) (.var 3))) (.mul (.var 4) (.var 5)))
      (e2 := .mul (.mul (.mul (.mul (.var 0) (.var 2)) (.mul (.var 3) (.var 3))) (.var 4)) (.mul (.var 1) (.var 5)))
      fun _ => by simp only [RE.ev]; qeqA
  have hJ := Jf_abs_le hε0 hρ
  have hKb0 : R.Le (R.ofQ 0) (K * R.ofQ (B * w)) := R.mul_nonneg hK0 hbq0
  have hσ0 : Q.Le 0 (ofInt (mulN (cconv cAbsMu cid) ρ)) := by
    have : 0 ≤ mulN (cconv cAbsMu cid) ρ := zprod_nonneg' (fun i => lsum_range_nonneg _ fun k _ =>
      Int.mul_nonneg (by show 0 ≤ (if k ≤ 1 then (1 : Int) else 0); split <;> decide) (cid_nonneg _ _)) ρ
    unfold Q.Le ofInt; show (0 : Int) * 1 ≤ mulN (cconv cAbsMu cid) ρ * 1; omega
  refine R.le_trans (rmul_le2 hJ (rmul_le2 hY hY hKb0 (R.abs_nonneg _)) (R.ofQ_le hσ0) (R.mul_nonneg
    (R.abs_nonneg _) (R.abs_nonneg _))) ?_
  refine R.le_trans (R.le_of_eqv ?_) (R.mul_le_mul_left' (R.mul_nonneg hK0 hK0) (R.ofQ_le (hq_le hρ N)))
  refine R.eqv_trans ?_ (R.mul_respects (R.eqv_refl _) (R.eqv_symm (R.eqv_trans (ofQ_mulA _ _) (R.mul_respects (ofQ_mulA _ _)
    (R.eqv_refl _)))))
  exact RE.eqv [R.ofQ (ofInt (mulN (cconv cAbsMu cid) ρ)), K, R.ofQ (B * w)]
    (e1 := .mul (.var 0) (.mul (.mul (.var 1) (.var 2)) (.mul (.var 1) (.var 2))))
    (e2 := .mul (.mul (.var 1) (.var 1)) (.mul (.mul (.var 0) (.var 2)) (.var 2))) fun _ => by simp only [RE.ev]; qeqA

end Cx

end TDLean.Constructive
