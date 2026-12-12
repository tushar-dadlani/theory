/-
  TDLean.Audit.RVZCollapse -- **the mod-3 collapse of `T_p` for an abstract cubic character** (Classical, Audit only).

  `RVZInert4.Tp_main5` and `RVZInert7.Tp_main2` restated over an abstract `χ : ℤ → ℤ → ℂ` with

  * `Per2 p χ`, `χ = 0` on `p ∣ (a, b)`, `χ(y) ∈ {1, ω, ω²}` otherwise,
  * `χ(ω y) = ω^e χ(y)` (`htw`),

  and the `φ`-stable torsion set `TX u p` (`hT`). So the collapse is available for every character with these
  properties, e.g. `χ_p` (`RVZInert4/7`) and `χ̄_p = χ_p²` (the curves `x³ + y³ = p²`, `RVZInertSq1`):

  * `sq2_twistG`: `Σ_y χ(y)^j H(X(y)) = 0` whenever `H(ωX) = ω^m H(X)` and `e j + m ≢ 0 (mod 3)`;
  * `sq2_chi_cubeG`: `Σ_y χ(y)³ = p² − 1`;
  * **`Tp_mainG2`** (`e = 2`): `36 T = Σ_y (χ + χ² + χ³)(48X/(X³ − 64) + 4) − 4(p² − 1)`;
  * **`Tp_mainG1`** (`e = 1`): `144 T = Σ_y (χ + χ² + χ³)(48X²/(X³ − 64) + 4) − 4(p² − 1)`;
  * **`Tp_ne_zeroG2`**, **`Tp_ne_zeroG1`**: `T ≠ 0` for `p ≡ 2, 5 (mod 9)` (`v(4(p² − 1)) = v 3`, while the
    weighted sum has valuation `< v 3` by `dyn_t4`/`dyn_t4b`).
-/
import TDLean.Audit.RVZInert7

open ComplexConjugate Finset

noncomputable section

namespace RVZInert

open PeriodPair RVZRed TDLean.Millennium.BSD.SX TDLean.Millennium.BSD.SX.CS TDLean.Millennium.BSD.CF

set_option linter.style.longLine false
set_option linter.unusedSectionVars false

section Gen

variable {p : ℕ} (hp0 : 0 < p) {χ : ℤ → ℤ → ℂ} (hper : Per2 p χ)
  (hzero : ∀ a b : ℤ, (p : ℤ) ∣ a → (p : ℤ) ∣ b → χ a b = 0)
  (hvals : ∀ a b : ℤ, ¬ ((p : ℤ) ∣ a ∧ (p : ℤ) ∣ b) → χ a b = 1 ∨ χ a b = omegaHex ∨ χ a b = omegaHex ^ 2)

include hp0 hper in
/-- **Twisted sums vanish** (`χ(ω y) = ω^e χ(y)`). -/
theorem sq2_twistG (e : ℕ) (htw : ∀ a b : ℤ, χ (uW 2 * ⟨a, b⟩ + 0).re (uW 2 * ⟨a, b⟩ + 0).im = omegaHex ^ e * χ a b)
    (u : ℂ) (H : ℂ → ℂ) (j m : ℕ) (hH : ∀ X, H (omegaHex * X) = omegaHex ^ m * H X)
    (hjm : (e * j + m) % 3 ≠ 0) :
    sq2 p (fun a b => χ a b ^ j * H (Xs u (zC a b / p))) = 0 := by
  have hper' : Per2 p (fun a b => χ a b ^ j * H (Xs u (zC a b / p))) := fun a b => by
    simp only [Xs]
    rw [hper a b, wp_emod hp0]
  have key := sq2_mulW' hp0 _ hper' (uW 2) (uW 4) 0
    (by rw [show (uW 4 * uW 2).re = 1 by decide]; simp) (by rw [show (uW 4 * uW 2).im = 0 by decide]; simp)
  have pt : ∀ a b : ℤ, χ (uW 2 * ⟨a, b⟩ + 0).re (uW 2 * ⟨a, b⟩ + 0).im ^ j *
      H (Xs u (zC (uW 2 * ⟨a, b⟩ + 0).re (uW 2 * ⟨a, b⟩ + 0).im / p)) =
      omegaHex ^ (e * j + m) * (χ a b ^ j * H (Xs u (zC a b / p))) := fun a b => by
    rw [htw, X_tw, hH, mul_pow, ← pow_mul, pow_add]
    ring
  rw [sq2_ext pt, sq2_mul_left] at key
  have : (omegaHex ^ (e * j + m) - 1) * sq2 p (fun a b => χ a b ^ j * H (Xs u (zC a b / p))) = 0 := by
    linear_combination key
  rcases mul_eq_zero.1 this with h | h
  · exact absurd (sub_eq_zero.1 h) (omega_pow_ne_one hjm)
  · exact h

include hzero hvals in
theorem chi_cubeG (a b : ℤ) : χ a b ^ 3 = if (p : ℤ) ∣ a ∧ (p : ℤ) ∣ b then 0 else 1 := by
  split_ifs with hd
  · rw [hzero a b hd.1 hd.2]; ring
  · rcases hvals a b hd with h | h | h <;> rw [h]
    · ring
    · exact omegaHex_cube
    · rw [← pow_mul, show 2 * 3 = 3 * 2 by rfl, pow_mul, omegaHex_cube, one_pow]

include hp0 hzero hvals in
/-- `Σ_y χ(y)³ = p² − 1`. -/
theorem sq2_chi_cubeG : sq2 p (fun a b => χ a b ^ 3) = (p : ℂ) ^ 2 - 1 := by
  unfold sq2
  have e : ∀ a ∈ range p, ∑ b ∈ range p, χ (a : ℤ) (b : ℤ) ^ 3 =
      (p : ℂ) - if a = 0 then 1 else 0 := by
    intro a ha
    have ha' := mem_range.1 ha
    have e2 : ∀ b ∈ range p, χ (a : ℤ) (b : ℤ) ^ 3 = 1 - if a = 0 then (if b = 0 then 1 else 0) else 0 := by
      intro b hb
      have hb' := mem_range.1 hb
      rw [chi_cubeG hzero hvals]
      have iffa : (p : ℤ) ∣ (a : ℤ) ↔ a = 0 := ⟨fun h => Nat.eq_zero_of_dvd_of_lt (Int.natCast_dvd_natCast.1 h) ha',
        fun h => by rw [h]; simp⟩
      have iffb : (p : ℤ) ∣ (b : ℤ) ↔ b = 0 := ⟨fun h => Nat.eq_zero_of_dvd_of_lt (Int.natCast_dvd_natCast.1 h) hb',
        fun h => by rw [h]; simp⟩
      simp only [iffa, iffb]
      by_cases h1 : a = 0 <;> by_cases h2 : b = 0 <;> simp [h1, h2]
    rw [sum_congr rfl e2, sum_sub_distrib, sum_const, card_range]
    by_cases h1 : a = 0
    · simp [h1, hp0]
    · simp [h1]
  rw [sum_congr rfl e, sum_sub_distrib, sum_const, card_range]
  simp [hp0]
  ring

include hzero in
theorem Tp_sq2G (u : ℂ) :
    Tp u χ p = sq2 p (fun a b => χ a b / (3 * Xs u (zC a b / p) - 12)) := by
  unfold Tp sq2
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  by_cases h : (a, b) = (0, 0)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    simp [hzero 0 0 (dvd_zero _) (dvd_zero _)]
  · rw [if_neg h]
    congr 1
    unfold Xs zC
    push_cast
    ring

variable {u : ℂ} (hT : ∀ X ∈ TX u p, X ≠ 0 ∧ X ^ 3 ≠ 16 ∧ -(X ^ 3 - 64) / (3 * X ^ 2) ∈ TX u p)

include hp0 hper hzero hvals hT in
/-- **`χ(ω) = ω²`**: `36 T = Σ_y (χ + χ² + χ³)(48X/(X³ − 64) + 4) − 4(p² − 1)`. -/
theorem Tp_mainG2 (htw : ∀ a b : ℤ, χ (uW 2 * ⟨a, b⟩ + 0).re (uW 2 * ⟨a, b⟩ + 0).im = omegaHex ^ 2 * χ a b) :
    36 * Tp u χ p = sq2 p (fun a b => (χ a b + χ a b ^ 2 + χ a b ^ 3) *
      (48 * Xs u (zC a b / p) / (Xs u (zC a b / p) ^ 3 - 64) + 4)) - 4 * ((p : ℂ) ^ 2 - 1) := by
  let H0 : ℂ → ℂ := fun X => 1 / (X ^ 3 - 64)
  let H1 : ℂ → ℂ := fun X => X / (X ^ 3 - 64)
  let H3 : ℂ → ℂ := fun X => X ^ 2 / (X ^ 3 - 64)
  let H' : ℂ → ℂ := fun _ => 1
  have hc : ∀ X : ℂ, (omegaHex * X) ^ 3 = X ^ 3 := fun X => by rw [mul_pow, omegaHex_cube, one_mul]
  have Z1 := sq2_twistG hp0 hper 2 htw u H' 1 0 (fun X => by simp [H']) (by norm_num)
  have Z2 := sq2_twistG hp0 hper 2 htw u H' 2 0 (fun X => by simp [H']) (by norm_num)
  have Z3 := sq2_twistG hp0 hper 2 htw u H3 1 2 (fun X => by simp only [H3]; rw [hc]; ring) (by norm_num)
  have Z4 := sq2_twistG hp0 hper 2 htw u H0 1 0 (fun X => by simp only [H0]; rw [hc]; ring) (by norm_num)
  have Z5 := sq2_twistG hp0 hper 2 htw u H1 2 1 (fun X => by simp only [H1]; rw [hc]; ring) (by norm_num)
  have Z6 := sq2_twistG hp0 hper 2 htw u H1 3 1 (fun X => by simp only [H1]; rw [hc]; ring) (by norm_num)
  have C := sq2_chi_cubeG hp0 hzero hvals
  have pt : ∀ a b : ℤ, 36 * (χ a b / (3 * Xs u (zC a b / p) - 12)) =
      (χ a b + χ a b ^ 2 + χ a b ^ 3) * (48 * Xs u (zC a b / p) / (Xs u (zC a b / p) ^ 3 - 64) + 4)
      - 4 * (χ a b ^ 1 * H' (Xs u (zC a b / p))) - 4 * (χ a b ^ 2 * H' (Xs u (zC a b / p))) - 4 * χ a b ^ 3
      + 12 * (χ a b ^ 1 * H3 (Xs u (zC a b / p))) + 192 * (χ a b ^ 1 * H0 (Xs u (zC a b / p)))
      - 48 * (χ a b ^ 2 * H1 (Xs u (zC a b / p))) - 48 * (χ a b ^ 3 * H1 (Xs u (zC a b / p))) := fun a b => by
    simp only [H0, H1, H3, H']
    by_cases hd : (p : ℤ) ∣ a ∧ (p : ℤ) ∣ b
    · rw [hzero a b hd.1 hd.2]; ring
    · have hX := (hT _ ⟨a, b, hd, rfl⟩).2.2
      obtain ⟨hX0, -, -⟩ := hT _ hX
      set X := Xs u (zC a b / p)
      have h64 : X ^ 3 - 64 ≠ 0 := fun h => hX0 (by rw [h]; simp)
      have h4 : 3 * X - 12 ≠ 0 := fun h => h64 (by
        have : X = 4 := by linear_combination h / 3
        rw [this]; norm_num)
      field_simp
      ring
  rw [Tp_sq2G hzero u, ← sq2_mul_left, sq2_ext pt]
  simp only [sq2_add, sq2_sub, sq2_mul_left]
  rw [Z1, Z2, Z3, Z4, Z5, Z6, C]
  ring

include hp0 hper hzero hvals hT in
/-- **`χ(ω) = ω`**: `144 T = Σ_y (χ + χ² + χ³)(48X²/(X³ − 64) + 4) − 4(p² − 1)`. -/
theorem Tp_mainG1 (htw : ∀ a b : ℤ, χ (uW 2 * ⟨a, b⟩ + 0).re (uW 2 * ⟨a, b⟩ + 0).im = omegaHex ^ 1 * χ a b) :
    144 * Tp u χ p = sq2 p (fun a b => (χ a b + χ a b ^ 2 + χ a b ^ 3) *
      (48 * Xs u (zC a b / p) ^ 2 / (Xs u (zC a b / p) ^ 3 - 64) + 4)) - 4 * ((p : ℂ) ^ 2 - 1) := by
  let H0 : ℂ → ℂ := fun X => 1 / (X ^ 3 - 64)
  let H1 : ℂ → ℂ := fun X => X / (X ^ 3 - 64)
  let H3 : ℂ → ℂ := fun X => X ^ 2 / (X ^ 3 - 64)
  let H' : ℂ → ℂ := fun _ => 1
  have hc : ∀ X : ℂ, (omegaHex * X) ^ 3 = X ^ 3 := fun X => by rw [mul_pow, omegaHex_cube, one_mul]
  have Z1 := sq2_twistG hp0 hper 1 htw u H' 1 0 (fun X => by simp [H']) (by norm_num)
  have Z2 := sq2_twistG hp0 hper 1 htw u H' 2 0 (fun X => by simp [H']) (by norm_num)
  have Z3 := sq2_twistG hp0 hper 1 htw u H3 2 2 (fun X => by simp only [H3]; rw [hc]; ring) (by norm_num)
  have Z4 := sq2_twistG hp0 hper 1 htw u H3 3 2 (fun X => by simp only [H3]; rw [hc]; ring) (by norm_num)
  have Z5 := sq2_twistG hp0 hper 1 htw u H1 1 1 (fun X => by simp only [H1]; rw [hc]; ring) (by norm_num)
  have Z6 := sq2_twistG hp0 hper 1 htw u H0 1 0 (fun X => by simp only [H0]; rw [hc]; ring) (by norm_num)
  have C := sq2_chi_cubeG hp0 hzero hvals
  have pt : ∀ a b : ℤ, 144 * (χ a b / (3 * Xs u (zC a b / p) - 12)) =
      (χ a b + χ a b ^ 2 + χ a b ^ 3) * (48 * Xs u (zC a b / p) ^ 2 / (Xs u (zC a b / p) ^ 3 - 64) + 4)
      - 4 * (χ a b ^ 1 * H' (Xs u (zC a b / p))) - 4 * (χ a b ^ 2 * H' (Xs u (zC a b / p))) - 4 * χ a b ^ 3
      - 48 * (χ a b ^ 2 * H3 (Xs u (zC a b / p))) - 48 * (χ a b ^ 3 * H3 (Xs u (zC a b / p)))
      + 192 * (χ a b ^ 1 * H1 (Xs u (zC a b / p))) + 768 * (χ a b ^ 1 * H0 (Xs u (zC a b / p))) := fun a b => by
    simp only [H0, H1, H3, H']
    by_cases hd : (p : ℤ) ∣ a ∧ (p : ℤ) ∣ b
    · rw [hzero a b hd.1 hd.2]; ring
    · have hX := (hT _ ⟨a, b, hd, rfl⟩).2.2
      obtain ⟨hX0, -, -⟩ := hT _ hX
      set X := Xs u (zC a b / p)
      have h64 : X ^ 3 - 64 ≠ 0 := fun h => hX0 (by rw [h]; simp)
      have h4 : 3 * X - 12 ≠ 0 := fun h => h64 (by
        have : X = 4 := by linear_combination h / 3
        rw [this]; norm_num)
      field_simp
      ring
  rw [Tp_sq2G hzero u, ← sq2_mul_left, sq2_ext pt]
  simp only [sq2_add, sq2_sub, sq2_mul_left]
  rw [Z1, Z2, Z3, Z4, Z5, Z6, C]
  ring

/-! ### The `3`-adic step -/

section Val

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] (v : Valuation ℂ Γ) (h3 : v 3 < 1) (h2 : v 2 = 1)
  (hint : ∀ n : ℤ, v (n : ℂ) ≤ 1)

include h3 h2 hint in
/-- `v(4(p² − 1)) = v 3` for `p ≡ 2, 5 (mod 9)`. -/
theorem v_p2m1 (h9 : p % 9 = 2 ∨ p % 9 = 5) : v (4 * ((p : ℂ) ^ 2 - 1)) = v 3 := by
  rcases h9 with h9 | h9
  · obtain ⟨q, hq⟩ : ∃ q : ℤ, (p : ℤ) = 9 * q + 2 := ⟨(p : ℤ) / 9, by omega⟩
    have hm : ¬ (3 : ℤ) ∣ 27 * q ^ 2 + 12 * q + 1 := fun ⟨r, hr⟩ => by
      have : (1 : ℤ) = 3 * (r - 9 * q ^ 2 - 4 * q) := by linear_combination hr
      omega
    have e4 : 4 * ((p : ℂ) ^ 2 - 1) = 4 * 3 * (((27 * q ^ 2 + 12 * q + 1 : ℤ)) : ℂ) := by
      have : (p : ℂ) = ((9 * q + 2 : ℤ) : ℂ) := by rw [← hq]; simp
      rw [this]; push_cast; ring
    rw [e4, map_mul, map_mul, v4 v h3 h2, val3_unit v h3 h2 hint hm, one_mul, mul_one]
  · obtain ⟨q, hq⟩ : ∃ q : ℤ, (p : ℤ) = 9 * q + 5 := ⟨(p : ℤ) / 9, by omega⟩
    have hm : ¬ (3 : ℤ) ∣ 27 * q ^ 2 + 30 * q + 8 := fun ⟨r, hr⟩ => by
      have : (2 : ℤ) = 3 * (r - 9 * q ^ 2 - 10 * q - 2) := by linear_combination hr
      omega
    have e4 : 4 * ((p : ℂ) ^ 2 - 1) = 4 * 3 * (((27 * q ^ 2 + 30 * q + 8 : ℤ)) : ℂ) := by
      have : (p : ℂ) = ((9 * q + 5 : ℤ) : ℂ) := by rw [← hq]; simp
      rw [this]; push_cast; ring
    rw [e4, map_mul, map_mul, v4 v h3 h2, val3_unit v h3 h2 hint hm, one_mul, mul_one]

include hzero hvals in
/-- The weighted sum has valuation `< v 3` when every weight-`3` term `F(X)` has `v(F X) < 1`. -/
theorem sum_w_lt (F : ℂ → ℂ) (hF : ∀ X ∈ TX u p, v (F X) < 1) :
    v (sq2 p (fun a b => (χ a b + χ a b ^ 2 + χ a b ^ 3) * F (Xs u (zC a b / p)))) < v 3 := by
  have hγ := v3_pos v
  unfold sq2
  refine Valuation.map_sum_lt _ (ne_of_gt hγ) fun a _ => Valuation.map_sum_lt _ (ne_of_gt hγ) fun b _ => ?_
  beta_reduce
  by_cases hd : (p : ℤ) ∣ (a : ℤ) ∧ (p : ℤ) ∣ (b : ℤ)
  · rw [hzero _ _ hd.1 hd.2]; simpa using hγ
  · have ht := hF _ ⟨a, b, hd, rfl⟩
    rcases hvals _ _ hd with h | h | h <;> rw [h]
    · rw [show (1 : ℂ) + 1 ^ 2 + 1 ^ 3 = 3 by norm_num, map_mul]
      calc v 3 * v (F (Xs u (zC a b / p))) < v 3 * 1 := mul_lt_mul_of_pos_left ht hγ
        _ = v 3 := mul_one _
    · rw [show omegaHex + omegaHex ^ 2 + omegaHex ^ 3 = 0 by
        rw [omegaHex_cube]; linear_combination omegaHex_sq]
      simpa using hγ
    · rw [show omegaHex ^ 2 + (omegaHex ^ 2) ^ 2 + (omegaHex ^ 2) ^ 3 = 0 by
        have h3' := omegaHex_cube
        linear_combination (omegaHex ^ 3 + omegaHex + 1) * h3' + omegaHex_sq]
      simpa using hγ

end Val

include hp0 hper hzero hvals hT in
/-- **`T ≠ 0`** for `χ(ω) = ω²`, `p ≡ 2, 5 (mod 9)`. -/
theorem Tp_ne_zeroG2 (htw : ∀ a b : ℤ, χ (uW 2 * ⟨a, b⟩ + 0).re (uW 2 * ⟨a, b⟩ + 0).im = omegaHex ^ 2 * χ a b)
    (h9 : p % 9 = 2 ∨ p % 9 = 5) : Tp u χ p ≠ 0 := by
  intro h0
  obtain ⟨B, h3, h2, hint⟩ := exists_val3
  set v := B.valuation
  have key := Tp_mainG2 hp0 hper hzero hvals hT htw
  rw [h0, mul_zero] at key
  have hSv := sum_w_lt hzero hvals v (fun X => 48 * X / (X ^ 3 - 64) + 4) (fun X hX =>
    (dyn_t4 v h3 h2 (TX u p) (TX_finite u hp0) (fun X hX => (hT X hX).1) (fun X hX => (hT X hX).2.1)
      (fun X hX => (hT X hX).2.2) X hX).2)
  rw [show sq2 p (fun a b => (χ a b + χ a b ^ 2 + χ a b ^ 3) *
      (48 * Xs u (zC a b / p) / (Xs u (zC a b / p) ^ 3 - 64) + 4)) = 4 * ((p : ℂ) ^ 2 - 1) by
    linear_combination -key, v_p2m1 v h3 h2 hint h9] at hSv
  exact lt_irrefl _ hSv

include hp0 hper hzero hvals hT in
/-- **`T ≠ 0`** for `χ(ω) = ω`, `p ≡ 2, 5 (mod 9)`. -/
theorem Tp_ne_zeroG1 (htw : ∀ a b : ℤ, χ (uW 2 * ⟨a, b⟩ + 0).re (uW 2 * ⟨a, b⟩ + 0).im = omegaHex ^ 1 * χ a b)
    (h9 : p % 9 = 2 ∨ p % 9 = 5) : Tp u χ p ≠ 0 := by
  intro h0
  obtain ⟨B, h3, h2, hint⟩ := exists_val3
  set v := B.valuation
  have key := Tp_mainG1 hp0 hper hzero hvals hT htw
  rw [h0, mul_zero] at key
  have hSv := sum_w_lt hzero hvals v (fun X => 48 * X ^ 2 / (X ^ 3 - 64) + 4) (fun X hX =>
    (dyn_t4b v h3 h2 (TX u p) (TX_finite u hp0) (fun X hX => (hT X hX).1) (fun X hX => (hT X hX).2.1)
      (fun X hX => (hT X hX).2.2) X hX).2)
  rw [show sq2 p (fun a b => (χ a b + χ a b ^ 2 + χ a b ^ 3) *
      (48 * Xs u (zC a b / p) ^ 2 / (Xs u (zC a b / p) ^ 3 - 64) + 4)) = 4 * ((p : ℂ) ^ 2 - 1) by
    linear_combination -key, v_p2m1 v h3 h2 hint h9] at hSv
  exact lt_irrefl _ hSv

end Gen

end RVZInert

/-- info: 'RVZInert.Tp_mainG2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RVZInert.Tp_mainG2

/-- info: 'RVZInert.Tp_mainG1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RVZInert.Tp_mainG1

/-- info: 'RVZInert.Tp_ne_zeroG2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RVZInert.Tp_ne_zeroG2

/-- info: 'RVZInert.Tp_ne_zeroG1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RVZInert.Tp_ne_zeroG1
