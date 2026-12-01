import TDLean.Millennium.BSDpThetaQ1
import TDLean.Millennium.BSD41ThetaQ2
import TDLean.Constructive.CxBSDpQ2
import TDLean.Millennium.BSDGauss

/-!
# BSD for `E_p : y² = x³ − p²x`: Euler's criterion is multiplicative, the rotated dual lattice sum, and the
Mellin-side theta function, uniform in the odd prime `p`, choice-free

* `eulerP`: `x^{(p−1)/2} ≡ ±1 (mod p)` for `0 < x < p` (Fermat `CF.flt`, Euclid `CF.zdvd_mul`);
* **`chiP_mulP`**: `χ_p(ab) = χ_p(a) χ_p(b)` for the Legendre symbol `Cx.chiP` of `CxBSDpDefs` (defined by
  Euler's criterion), every odd prime `p`; hence `chiMul2P : ChiMul2P p`;
* **`LatRotP`**: `LatP p (TqP p) t = 4 χ_p(2) · LatP p (TP p) (t + log 2)` (at `t = tU41 v`): the dual lattice sum
  is a power series in `q²` (`rotP_odd`, `rotP_even`);
* **`Phi_latP`**: for any `c` with `c(m+1) = cPL p (m+1)` and `hc : CBd c B`, `Phi c hc v = LatP p (TP p) (tU41 v)`.

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.unusedSimpArgs false

/-! ## Euler's criterion is multiplicative -/

theorem oddP {p : Nat} (hp : IsPrime p) (h3 : 3 ≤ p) : p % 2 = 1 := by
  rcases Nat.mod_two_eq_zero_or_one p with h | h
  · exfalso
    rcases hp.2 2 ⟨p / 2, by omega⟩ with h' | h'
    · omega
    · omega
  · exact h

theorem nat_mod_ofIntP {X p r : Nat} (hp : 0 < p) (hr : r < p) (d : Int) (h : (X : Int) = r + p * d) :
    X % p = r := by
  have e : ((X % p : Nat) : Int) = (X : Int) % (p : Int) := Int.natCast_mod _ _
  rw [h, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)] at e
  omega

theorem not_dvd_posP {p x : Nat} (hx0 : 0 < x) (hxp : x < p) : ¬ (p : Int) ∣ (x : Int) := by
  intro ⟨d, hd⟩
  rcases Int.lt_or_le d 1 with h | h
  · have h' : d ≤ 0 := by omega
    have := Int.mul_le_mul_of_nonneg_left h' (show (0 : Int) ≤ p by omega)
    omega
  · have := Int.mul_le_mul_of_nonneg_left h (show (0 : Int) ≤ p by omega)
    omega

/-- **Euler**: `x^{(p−1)/2} ≡ ±1 (mod p)` for `0 < x < p`. -/
theorem eulerP {p : Nat} (hp : IsPrime p) (h3 : 3 ≤ p) {x : Nat} (hx0 : 0 < x) (hxp : x < p) :
    x ^ ((p - 1) / 2) % p = 1 ∨ x ^ ((p - 1) / 2) % p = p - 1 := by
  obtain ⟨h, hh⟩ : ∃ h, p = 2 * h + 1 := ⟨p / 2, by have := oddP hp h3; omega⟩
  have eh : (p - 1) / 2 = h := by omega
  rw [eh]
  obtain ⟨c, hc⟩ := CF.flt hp (x : Int)
  have e : (x : Int) ^ p - x = (x : Int) * (((x : Int) ^ h - 1) * ((x : Int) ^ h + 1)) := by rw [hh]; ring
  rw [e] at hc
  have hX : ((x ^ h : Nat) : Int) = (x : Int) ^ h := by push_cast; rfl
  rcases CF.zdvd_mul hp _ _ ⟨c, hc⟩ with h1 | h1
  · exact absurd h1 (not_dvd_posP hx0 hxp)
  rcases CF.zdvd_mul hp _ _ h1 with h2 | h2
  · left
    obtain ⟨d, hd⟩ := h2
    exact nat_mod_ofIntP (by omega) (by omega) d (by rw [hX]; push_cast; omega)
  · right
    obtain ⟨d, hd⟩ := h2
    refine nat_mod_ofIntP (by omega) (by omega) (d - 1) ?_
    rw [hX]
    have e2 : ((p - 1 : Nat) : Int) = (p : Int) - 1 := by omega
    rw [e2]
    have e3 : (p : Int) * (d - 1) = (p : Int) * d - p := by ring
    rw [e3]; omega

theorem sqm1P {p : Nat} (h3 : 3 ≤ p) : ((p - 1) * (p - 1)) % p = 1 := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 2 := ⟨p - 2, by omega⟩
  have e : (q + 2 - 1) * (q + 2 - 1) = 1 + (q + 2) * q := by
    rw [show q + 2 - 1 = q + 1 by omega]; ring
  rw [e, Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt (by omega)

theorem chiP_eq {p r : Nat} (hp0 : 0 < p) (hr : r % p ≠ 0) :
    chiP p r = if (r % p) ^ ((p - 1) / 2) % p = 1 then 1 else -1 := by
  unfold chiP; rw [if_neg hr]

/-- **Euler's criterion is multiplicative**: `χ_p(ab) = χ_p(a) χ_p(b)` for every odd prime `p`. -/
theorem chiP_mulP {p : Nat} (hp : IsPrime p) (h3 : 3 ≤ p) (a b : Nat) : chiP p (a * b) = chiP p a * chiP p b := by
  have hp0 : 0 < p := by omega
  have hab : (a * b) % p = ((a % p) * (b % p)) % p := Nat.mul_mod a b p
  have hA := Nat.mod_lt a hp0
  have hB := Nat.mod_lt b hp0
  by_cases ha : a % p = 0
  · have : (a * b) % p = 0 := by rw [hab, ha, Nat.zero_mul, Nat.zero_mod]
    unfold chiP; rw [if_pos this, if_pos ha, Int.zero_mul]
  by_cases hb : b % p = 0
  · have : (a * b) % p = 0 := by rw [hab, hb, Nat.mul_zero, Nat.zero_mod]
    unfold chiP; rw [if_pos this, if_pos hb, Int.mul_zero]
  have hne : (a * b) % p ≠ 0 := by
    intro h0
    rw [hab] at h0
    rcases TDLean.Factor.Pure.euclid_lemma hp _ _ (Nat.dvd_of_mod_eq_zero h0) with h | h
    · have := Nat.le_of_dvd (by omega) h; omega
    · have := Nat.le_of_dvd (by omega) h; omega
  rw [chiP_eq hp0 ha, chiP_eq hp0 hb, chiP_eq hp0 hne]
  have key : ((a * b) % p) ^ ((p - 1) / 2) % p =
      (((a % p) ^ ((p - 1) / 2) % p) * ((b % p) ^ ((p - 1) / 2) % p)) % p := by
    rw [hab, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, Nat.mul_pow, Nat.mul_mod]
  rw [key]
  have ea := eulerP hp h3 (Nat.pos_of_ne_zero ha) hA
  have eb := eulerP hp h3 (Nat.pos_of_ne_zero hb) hB
  generalize (a % p) ^ ((p - 1) / 2) % p = X at *
  generalize (b % p) ^ ((p - 1) / 2) % p = Y at *
  have h1p : 1 % p = 1 := Nat.mod_eq_of_lt (by omega)
  have hpp : (p - 1) % p = p - 1 := Nat.mod_eq_of_lt (by omega)
  have hne1 : p - 1 ≠ 1 := by omega
  rcases ea with rfl | rfl <;> rcases eb with rfl | rfl
  · rw [Nat.one_mul, h1p, if_pos rfl]; rfl
  · rw [Nat.one_mul, hpp, if_pos rfl, if_neg hne1]; rfl
  · rw [Nat.mul_one, hpp, if_pos rfl, if_neg hne1]; rfl
  · rw [sqm1P h3, if_neg hne1, if_pos rfl]; rfl

/-- **`χ_p(2n) = χ_p(2) χ_p(n)`** on integers, for every odd prime `p`. -/
theorem chiMul2P {p : Nat} (hp : IsPrime p) (h3 : 3 ≤ p) : ChiMul2P p := fun n => by
  have hp0 : 0 < p := by omega
  have h1 := Int.emod_nonneg n (show (p : Int) ≠ 0 by omega)
  have h2 := Int.emod_nonneg (2 * n) (show (p : Int) ≠ 0 by omega)
  have e : ((2 * n) % (p : Int)).toNat = (2 * (n % (p : Int)).toNat) % p := by
    have e1 : (((2 * (n % (p : Int)).toNat) % p : Nat) : Int) = (2 * n) % (p : Int) := by
      rw [Int.natCast_mod]
      push_cast
      rw [Int.toNat_of_nonneg h1, Int.mul_emod, Int.emod_emod_of_dvd _ (Int.dvd_refl _), ← Int.mul_emod]
    omega
  unfold chZP
  rw [e, chiP_mod, chiP_mulP hp h3]

/-! ## The tables are bounded by `1` -/

theorem chiP_abs (p r : Nat) : (chiP p r).natAbs ≤ 1 := by
  unfold chiP
  by_cases h1 : r % p = 0
  · rw [if_pos h1]; decide
  · rw [if_neg h1]
    by_cases h2 : (r % p) ^ ((p - 1) / 2) % p = 1
    · rw [if_pos h2]; decide
    · rw [if_neg h2]; decide

theorem P41_abs : ∀ r s : Nat, (P41 r s).natAbs ≤ 1 := by
  intro r s; unfold P41
  by_cases h : r % 2 = 1 ∧ s % 2 = 0 ∧ (r + s) % 4 = 1
  · rw [if_pos h]; decide
  · rw [if_neg h]; decide

theorem gq41_abs (a b : Nat) : (gq41 a b).natAbs ≤ 1 := by
  unfold gq41
  by_cases h : b % 2 = 1
  · rw [if_pos h]
    by_cases h1 : a = 1
    · rw [if_pos h1]; decide
    · rw [if_neg h1]
      by_cases h2 : a = 3
      · rw [if_pos h2]; decide
      · rw [if_neg h2]; decide
  · rw [if_neg h]; decide

theorem TP_bd (p r s : Nat) : (TP p r s).natAbs ≤ 1 := by
  unfold TP CP
  rw [Int.natAbs_mul]
  exact Nat.le_trans (Nat.mul_le_mul (P41_abs _ _) (chiP_abs _ _)) (by decide)

theorem TqP_bd (p r s : Nat) : (TqP p r s).natAbs ≤ 1 := by
  unfold TqP
  rw [Int.natAbs_mul]
  exact Nat.le_trans (Nat.mul_le_mul (gq41_abs _ _) (chiP_abs _ _)) (by decide)

/-! ## The canonical domination -/

theorem cUP_bd6 {N : Nat} (hN : 0 < N) (U : Nat → Nat → Int) (hU : ∀ r, r < N → ∀ s, s < N → (U r s).natAbs ≤ 1)
    (n : Nat) : (cUP N U n).natAbs ≤ 9 * (n + 1) ^ 6 := by
  refine Nat.le_trans (cUP_bd hN U hU n) ?_
  have h1 : (2 * n + 1) * ((2 * n + 1) * n) ≤ 9 * ((n + 1) * (n + 1) * (n + 1)) := by
    have e : 9 * ((n + 1) * (n + 1) * (n + 1)) = (2 * n + 1) * ((2 * n + 1) * n) +
        (5 * n * n * n + 23 * n * n + 26 * n + 9) := by ring
    omega
  refine Nat.le_trans h1 (Nat.mul_le_mul_left _ ?_)
  have e : (n + 1) ^ 6 = (n + 1) * (n + 1) * (n + 1) * (n + 1) ^ 3 := by ring
  rw [e]; exact Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (by omega))

theorem cUP_zero (N : Nat) (U : Nat → Nat → Int) : cUP N U 0 = 0 := by
  unfold cUP
  exact zbx41_zero fun a h1 h2 => zbx41_zero fun b h3 h4 => by
    have ea : a = 0 := by omega
    subst ea
    by_cases h : (0 : Int) * 0 + b * b = ((0 : Nat) : Int)
    · rw [if_pos h, Int.mul_zero]
    · rw [if_neg h]

/-- The canonical domination of `Σ cUP N U n qⁿ`. -/
theorem dUP {N : Nat} (hN : 0 < N) (U : Nat → Nat → Int) (hU : ∀ r, r < N → ∀ s, s < N → (U r s).natAbs ≤ 1)
    (v : R) : DBound (g41 (cUP N U) (lamU v)) (9 * (10321920 * (Lv41 v + 1) ^ 8)) 0 :=
  CF.qe_dbound (Lv41 v) (lamU_ge v) (cUP_bd6 hN U hU) (cUP_zero N U)

/-! ## The rotation -/

/-- **The rotation**: `LatP p (TqP p) t = 4 χ_p(2) · LatP p (TP p) (t + log 2)`, for every odd prime `p`. -/
theorem LatRotP {p : Nat} (hp : IsPrime p) (h3 : 3 ≤ p) (v : R) :
    Eqv (LatP p (TqP p) (tU41 v)) (ofZ (4 * chiP p 2) * LatP p (TP p) (tU41 (v + R.lnat 1))) := by
  have hp0 : 0 < p := by omega
  have hN : 0 < 4 * p := by omega
  have bT : ∀ r, r < 4 * p → ∀ s, s < 4 * p → (TP p r s).natAbs ≤ 1 := fun r _ s _ => TP_bd p r s
  have bTq : ∀ r, r < 4 * p → ∀ s, s < 4 * p → (TqP p r s).natAbs ≤ 1 := fun r _ s _ => TqP_bd p r s
  rw [LatP_N, LatP_N]
  refine eqv_trans (Lat_qP hN (TqP p) bTq v (dUP hN (TqP p) bTq v)) ?_
  refine eqv_trans ?_ (mul_respects (eqv_refl _) (eqv_symm (Lat_qP hN (TP p) bT (v + R.lnat 1)
    (dUP hN (TP p) bT (v + R.lnat 1)))))
  have hT := dUP hN (TP p) bT (v + R.lnat 1)
  have hT1 : DBound (fun m => g41 (cUP (4 * p) (TP p)) (lamU (v + R.lnat 1)) (m + 1)) _ 0 := dbound_succ hT
  have e1 : Eqv (dLim _ hT) (dLim _ hT1) := by
    refine eqv_trans (dLim_succ hT hT1) (eqv_trans (add_respects ?_ (eqv_refl _)) (zero_add' _))
    show Eqv (ofZ (cUP (4 * p) (TP p) 0) * _) _
    rw [cUP_zero]; exact CF.ofZ_zero_mul _
  have h4 := DBound_cmul (ofZ (4 * chiP p 2)) hT1
  have hg : DBound (fun m => ofZ ((4 * chiP p 2) * cUP (4 * p) (TP p) (m + 1)) * CF.qe (lamU v) (2 * (m + 1))) _ 0 :=
    dbound_of_eqv h4 fun m => eqv_trans (mul_respects (ofZ_mul _ _) (qe_two41 v m)) (Cx.mul_assoc _ _ _)
  have hσ : ∀ m, 2 * (m + 1) < 2 * (m + 1 + 1) := fun m => by omega
  have sp := dLim_sparse (σ := fun m => 2 * (m + 1)) hσ (dUP hN (TqP p) bTq v) hg (fun m => by
      show Eqv _ (ofZ (cUP (4 * p) (TqP p) (2 * (m + 1))) * _)
      rw [rotP_even hp0 (chiMul2P hp h3)]; exact eqv_refl _) (fun n hn => by
      show Eqv (ofZ (cUP (4 * p) (TqP p) n) * _) _
      have : cUP (4 * p) (TqP p) n = 0 := by
        rcases Nat.mod_two_eq_zero_or_one n with h | h
        · have hk : n = 2 * (n / 2) := by omega
          generalize n / 2 = k at hk
          rcases k with _ | k
          · rw [hk]; exact cUP_zero _ _
          · exact absurd hk.symm (hn k)
        · have hk : n = 2 * (n / 2) + 1 := by omega
          rw [hk]; exact rotP_odd hp0 _
      rw [this]; exact CF.ofZ_zero_mul _)
  refine eqv_trans (eqv_symm sp) ?_
  refine eqv_trans (dLim_congr hg h4 fun m => eqv_trans (mul_respects (ofZ_mul _ _) (qe_two41 v m))
    (Cx.mul_assoc _ _ _)) ?_
  exact eqv_trans (dLim_cmul _ hT1 h4) (mul_respects (eqv_refl _) (eqv_symm e1))

/-- **The Mellin-side theta function is the lattice sum**: `Phi c hc v = LatP p (TP p) (v − (3/2) log 2)`. -/
theorem Phi_latP {p : Nat} (hp0 : 0 < p) {c : Nat → Int} (hcc : ∀ m, c (m + 1) = cPL p (m + 1)) {B : Nat}
    (hc : CBd c B) (v : R) : Eqv (Phi c hc v) (LatP p (TP p) (tU41 v)) := by
  have hN : 0 < 4 * p := by omega
  have bT : ∀ r, r < 4 * p → ∀ s, s < 4 * p → (TP p r s).natAbs ≤ 1 := fun r _ s _ => TP_bd p r s
  have hT := dUP hN (TP p) bT v
  have hT1 : DBound (fun m => g41 (cUP (4 * p) (TP p)) (lamU v) (m + 1)) _ 0 := dbound_succ hT
  rw [LatP_N]
  refine eqv_trans ?_ (eqv_symm (Lat_qP hN (TP p) bT v hT))
  refine eqv_trans (dLim_congr _ hT1 fun m => ?_) ?_
  · show Eqv (ofZ (c (m + 1)) * exp (-ofR (R.exp (Lb m) * R.exp v)))
      (ofZ (cUP (4 * p) (TP p) (m + 1)) * ofR (R.exp (-(R.ofQ (mq (m + 1)) * lamU v))))
    rw [hcc, cPL_eq]
    refine mul_respects (eqv_refl _) (eqv_trans (exp_respects (neg_ofR_eqv _)) (eqv_trans (exp_ofR _)
      (ofR_respects' (R.exp_respects (R.neg_respects ?_)))))
    refine R.eqv_trans (R.mul_respects (expLb m) (R.eqv_refl _)) ?_
    exact RE.eqv [R.exp lB, R.exp v] (e1 := .mul (.mul (.var 0) (.const (mq (m + 1)))) (.var 1))
      (e2 := .mul (.const (mq (m + 1))) (.mul (.var 0) (.var 1))) fun v => by qring
  · refine eqv_symm (eqv_trans (dLim_succ hT hT1) (eqv_trans (add_respects ?_ (eqv_refl _)) (zero_add' _)))
    show Eqv (ofZ (cUP (4 * p) (TP p) 0) * _) _
    rw [cUP_zero]; exact CF.ofZ_zero_mul _

end TDLean.Millennium.BSD.MCx
