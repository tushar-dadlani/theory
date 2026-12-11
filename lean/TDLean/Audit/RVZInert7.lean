/-
  TDLean.Audit.RVZInert7 -- **`T_p ≠ 0` and `Λ_p(1) ≠ 0` for every prime `p ≡ 2 (mod 9)`, `p ≠ 2`**
  (Classical, Audit only).

  The `p ≡ 2 (mod 9)` analogue of `RVZInert4`. With `X(y) = u² ℘(y/p)/3` (`u⁶ g₃ = 1728`) and `χ = χ_p`, now
  `χ(ω) = ω`:

  * `sq2_twist2`: `Σ_y χ(y)^j H(X(y)) = 0` whenever `H(ωX) = ω^m H(X)` and `j + m ≢ 0 (mod 3)`;
  * `chiC_vals2`, `sq2_chi_cube2`: `Σ_y χ(y)³ = p² − 1`;
  * `dyn_t4b`: `v(48X²/(X³ − 64) + 4) < 1` on a finite `φ`-stable set (from `RVZInert3.dyn_unit`, `dyn_eps`);
  * **`Tp_main2`**: `144 T_p = Σ_y (χ + χ² + χ³)(y) · (48X²/(X³ − 64) + 4) − 4(p² − 1)` (the collapse uses
    `℘²`: `Σ_j ω^j/(ω^j X − 4) = 3X²/(X³ − 64)`);
  * **`Tp_ne_zero2`**: `T_p ≠ 0` (`p² − 1 = 3(27q² + 12q + 1)` for `p = 9q + 2`);
  * **`lam_cube2_ne'`**: `Λ_p(1) ≠ 0` (unconditional, via `RVZInert6.lam_cube2_ne`).
-/
import TDLean.Audit.RVZInert6

open ComplexConjugate Finset

noncomputable section

namespace RVZInert

open PeriodPair RVZRed TDLean.Millennium.BSD.SX TDLean.Millennium.BSD.SX.CS TDLean.Millennium.BSD.CF
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false

/-! ## The valuation of the `p ≡ 2` term -/

section Val

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] (v : Valuation ℂ Γ)
  (h3 : v 3 < 1) (h2 : v 2 = 1)
include h3 h2

omit h3 in
theorem v8b : v 8 = 1 := by simpa [show (8 : ℂ) = 2 ^ 3 * 3 ^ 0 by norm_num] using v23 v h2 3 0

/-- **`v(48X²/(X³ − 64) + 4) < 1`** on a finite `φ`-stable set `T ∌ 0` with `X³ ≠ 16`. -/
theorem dyn_t4b (T : Set ℂ) (hT : T.Finite) (h0 : ∀ X ∈ T, X ≠ 0) (h16 : ∀ X ∈ T, X ^ 3 ≠ 16)
    (hφ : ∀ X ∈ T, -(X ^ 3 - 64) / (3 * X ^ 2) ∈ T) :
    ∀ X ∈ T, X ^ 3 ≠ 64 ∧ v (48 * X ^ 2 / (X ^ 3 - 64) + 4) < 1 := by
  have hγ := v3_pos v
  intro X hX
  have hu := dyn_unit v h3 h2 T hT h0 hφ X hX
  have he := dyn_eps v h3 h2 T hT h0 h16 hφ X hX
  have hden : v (X ^ 3 - 64) = v 3 := by
    rw [show X ^ 3 - 64 = -48 + (X ^ 3 - 16) by ring, Valuation.map_add_eq_of_lt_left _ (by
      rwa [Valuation.map_neg, v48 v h3 h2]), Valuation.map_neg, v48 v h3 h2]
  have hne : X ^ 3 - 64 ≠ 0 := (Valuation.ne_zero_iff v).1 (by rw [hden]; exact ne_of_gt hγ)
  refine ⟨fun h => hne (by rw [h]; ring), ?_⟩
  -- `v(X − 4) < 1`
  have hX4 : v (X - 4) < 1 := by
    have hc : v ((X - 4) ^ 3) < 1 := by
      rw [show (X - 4) ^ 3 = (X ^ 3 - 16) + (-48) + (-(12 * X ^ 2)) + 48 * X by ring]
      refine Valuation.map_add_lt _ (Valuation.map_add_lt _ (Valuation.map_add_lt _
        (lt_trans he h3) ?_) ?_) ?_
      · rw [Valuation.map_neg, v48 v h3 h2]; exact h3
      · rw [Valuation.map_neg, map_mul, map_pow, v12 v h3 h2, hu, one_pow, mul_one]; exact h3
      · rw [map_mul, v48 v h3 h2, hu, mul_one]; exact h3
    by_contra hge
    push_neg at hge
    rw [map_pow] at hc
    exact absurd hc (not_lt.2 (one_le_pow₀ hge))
  -- `v(X² − 4) < 1`
  have hX2 : v (X ^ 2 - 4) < 1 := by
    rw [show X ^ 2 - 4 = (X - 4) ^ 2 + 8 * (X - 4) + 12 by ring]
    refine Valuation.map_add_lt _ (Valuation.map_add_lt _ ?_ ?_) ?_
    · rw [map_pow]
      calc v (X - 4) ^ 2 < 1 ^ 2 := pow_lt_pow_left₀ hX4 zero_le' (by norm_num)
        _ = 1 := one_pow 2
    · rw [map_mul, v8b v h2, one_mul]; exact hX4
    · rw [v12 v h3 h2]; exact h3
  have hnum : v (4 * (X ^ 3 - 16) + 48 * (X ^ 2 - 4)) < v 3 := by
    refine Valuation.map_add_lt _ ?_ ?_
    · rw [map_mul, v4 v h3 h2, one_mul]; exact he
    · rw [map_mul, v48 v h3 h2]
      calc v 3 * v (X ^ 2 - 4) < v 3 * 1 := mul_lt_mul_of_pos_left hX2 hγ
        _ = v 3 := mul_one _
  have e : 48 * X ^ 2 / (X ^ 3 - 64) + 4 = (4 * (X ^ 3 - 16) + 48 * (X ^ 2 - 4)) / (X ^ 3 - 64) := by
    field_simp
    ring
  rw [e, map_div₀, hden]
  rw [div_lt_one₀ hγ]
  exact hnum

end Val

section Inert2

variable {p : ℕ} (hp : IsPrime p) (hp9 : p % 9 = 2) (hp2 : p ≠ 2)
include hp hp9 hp2

theorem p_odd2 : ¬ (2 : ℤ) ∣ (p : ℤ) := fun h => by
  have h2' : (2 : ℕ) ∣ p := by exact_mod_cast h
  rcases hp.2 2 h2' with e | e <;> omega

theorem cop2' : IsCoprime (p : ℤ) 2 := by
  have := p_odd2 hp hp9 hp2
  refine ⟨1, -((p : ℤ) / 2), ?_⟩
  omega

omit hp hp2 in
theorem cop3' : IsCoprime (p : ℤ) 3 := by
  refine ⟨2, -((2 * (p : ℤ) - 1) / 3), ?_⟩
  omega

omit hp hp2 in
theorem nmul_notMem2 {n c d : ℤ} (hc : IsCoprime (p : ℤ) n) (hcd : ¬ ((p : ℤ) ∣ c ∧ (p : ℤ) ∣ d)) :
    (n : ℂ) * (zC c d / p) ∉ hexPair.lattice := by
  have hp0 : 0 < p := by omega
  have e : (n : ℂ) * (zC c d / p) = zC (n * c) (n * d) / p := by unfold zC; push_cast; ring
  rw [e]
  exact div_notMem hp0 (fun ⟨h1, h2⟩ => hcd ⟨hc.dvd_of_dvd_mul_left h1, hc.dvd_of_dvd_mul_left h2⟩)

theorem sqrt3_ndvd2 {c d : ℤ} (hcd : ¬ ((p : ℤ) ∣ c ∧ (p : ℤ) ∣ d)) :
    ¬ ((p : ℤ) ∣ c - 2 * d ∧ (p : ℤ) ∣ 2 * c - d) := fun ⟨h1, h2⟩ => by
  have hc3 := cop3' hp9
  refine hcd ⟨hc3.dvd_of_dvd_mul_left ?_, hc3.dvd_of_dvd_mul_left ?_⟩
  · have := dvd_sub h1 (dvd_mul_of_dvd_right h2 2)
    have e : c - 2 * d - 2 * (2 * c - d) = -(3 * c) := by ring
    rw [e, dvd_neg] at this; exact this
  · have := dvd_sub (dvd_mul_of_dvd_right h1 2) h2
    have e : 2 * (c - 2 * d) - (2 * c - d) = -(3 * d) := by ring
    rw [e, dvd_neg] at this; exact this

variable {u : ℂ} (hu6 : u ^ 6 * hexPair.g₃ = 1728)
include hu6

theorem TX_props2 : ∀ X ∈ TX u p, X ≠ 0 ∧ X ^ 3 ≠ 16 ∧ -(X ^ 3 - 64) / (3 * X ^ 2) ∈ TX u p := by
  have hp0 : 0 < p := by omega
  rintro X ⟨c, d, hcd, rfl⟩
  have hz : zC c d / p ∉ hexPair.lattice := div_notMem hp0 hcd
  have h3 : 3 * (zC c d / p) ∉ hexPair.lattice := by
    have := nmul_notMem2 hp9 (cop3' hp9) hcd; push_cast at this; exact this
  have h2 : 2 * (zC c d / p) ∉ hexPair.lattice := by
    have := nmul_notMem2 hp9 (cop2' hp hp9 hp2) hcd; push_cast at this; exact this
  refine ⟨Xs_ne_zero hu6 hz h3, Xs_cube_ne hu6 hz h3 h2, ⟨c - 2 * d, 2 * c - d, sqrt3_ndvd2 hp hp9 hp2 hcd, ?_⟩⟩
  rw [← Xs_phi hu6 hz h3]
  congr 1
  unfold zC
  push_cast
  linear_combination (2 * (d : ℂ) / p) * omegaHex_sq

/-! ### Reindexing by `ω` -/

omit hu6 in
theorem chi_tw2 (a b : ℤ) : RVZRed.chiC p (uW 2 * ⟨a, b⟩ + 0).re (uW 2 * ⟨a, b⟩ + 0).im =
    omegaHex * RVZRed.chiC p a b := by
  unfold RVZRed.chiC
  rw [add_zero, show (⟨(uW 2 * ⟨a, b⟩).re, (uW 2 * ⟨a, b⟩).im⟩ : ZW) = uW 2 * ⟨a, b⟩ from rfl,
    chiL_mul hp (p_ne3' hp (p_ge5_2 hp hp9 hp2)), toCW_mul, chiC_omega2 hp hp9 hp2]

omit hu6 in
/-- **Twisted sums vanish** (`χ(ω) = ω`). -/
theorem sq2_twist2 (H : ℂ → ℂ) (j m : ℕ) (hH : ∀ X, H (omegaHex * X) = omegaHex ^ m * H X)
    (hjm : (j + m) % 3 ≠ 0) :
    sq2 p (fun a b => RVZRed.chiC p a b ^ j * H (Xs u (zC a b / p))) = 0 := by
  have h5 := p_ge5_2 hp hp9 hp2
  have hp0 : 0 < p := by omega
  have hper : Per2 p (fun a b => RVZRed.chiC p a b ^ j * H (Xs u (zC a b / p))) := fun a b => by
    simp only [Xs]
    rw [chiC_per2 hp h5 a b, wp_emod hp0]
  have key := sq2_mulW' hp0 _ hper (uW 2) (uW 4) 0
    (by rw [show (uW 4 * uW 2).re = 1 by decide]; simp) (by rw [show (uW 4 * uW 2).im = 0 by decide]; simp)
  have pt : ∀ a b : ℤ, RVZRed.chiC p (uW 2 * ⟨a, b⟩ + 0).re (uW 2 * ⟨a, b⟩ + 0).im ^ j *
      H (Xs u (zC (uW 2 * ⟨a, b⟩ + 0).re (uW 2 * ⟨a, b⟩ + 0).im / p)) =
      omegaHex ^ (j + m) * (RVZRed.chiC p a b ^ j * H (Xs u (zC a b / p))) := fun a b => by
    rw [chi_tw2 hp hp9 hp2, X_tw, hH, mul_pow]
    ring
  rw [sq2_ext pt, sq2_mul_left] at key
  have : (omegaHex ^ (j + m) - 1) * sq2 p (fun a b => RVZRed.chiC p a b ^ j * H (Xs u (zC a b / p))) = 0 := by
    linear_combination key
  rcases mul_eq_zero.1 this with h | h
  · exact absurd (sub_eq_zero.1 h) (omega_pow_ne_one hjm)
  · exact h

/-! ### Values of `χ` -/

omit hu6 hp2 in
theorem chiC_vals2 {a b : ℤ} (hd : ¬ ((p : ℤ) ∣ a ∧ (p : ℤ) ∣ b)) :
    RVZRed.chiC p a b = 1 ∨ RVZRed.chiC p a b = omegaHex ∨ RVZRed.chiC p a b = omegaHex ^ 2 := by
  have hw : ¬ WDvd (p : ℤ) ⟨a, b⟩ := fun h => hd (wdvd_iff.1 h)
  obtain ⟨hk, -⟩ := chiKI_spec hp (by omega) hw
  unfold RVZRed.chiC chiL
  rw [if_neg (by omega), if_pos (by omega)]
  unfold chiI
  rcases hk with h | h | h <;> rw [h]
  · exact Or.inl toCW_uW0
  · exact Or.inr (Or.inl toCW_uW2)
  · exact Or.inr (Or.inr toCW_uW4)

omit hu6 in
theorem chiC_cube2 (a b : ℤ) :
    RVZRed.chiC p a b ^ 3 = if (p : ℤ) ∣ a ∧ (p : ℤ) ∣ b then 0 else 1 := by
  have h5 := p_ge5_2 hp hp9 hp2
  split_ifs with hd
  · rw [chiC_zero hp h5 a b hd.1 hd.2]; ring
  · rcases chiC_vals2 hp hp9 hd with h | h | h <;> rw [h]
    · ring
    · exact omegaHex_cube
    · rw [← pow_mul, show 2 * 3 = 3 * 2 by rfl, pow_mul, omegaHex_cube, one_pow]

omit hu6 in
theorem sq2_chi_cube2 : sq2 p (fun a b => RVZRed.chiC p a b ^ 3) = (p : ℂ) ^ 2 - 1 := by
  have hp0 : 0 < p := by omega
  unfold sq2
  have e : ∀ a ∈ range p, ∑ b ∈ range p, RVZRed.chiC p (a : ℤ) (b : ℤ) ^ 3 =
      (p : ℂ) - if a = 0 then 1 else 0 := by
    intro a ha
    have ha' := mem_range.1 ha
    have e2 : ∀ b ∈ range p, RVZRed.chiC p (a : ℤ) (b : ℤ) ^ 3 = 1 - if a = 0 then (if b = 0 then 1 else 0) else 0 := by
      intro b hb
      have hb' := mem_range.1 hb
      rw [chiC_cube2 hp hp9 hp2]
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

/-! ### The main identity -/

omit hu6 in
theorem Tp_sq2b (u : ℂ) :
    Tp u (RVZRed.chiC p) p = sq2 p (fun a b => RVZRed.chiC p a b / (3 * Xs u (zC a b / p) - 12)) := by
  have h5 := p_ge5_2 hp hp9 hp2
  unfold Tp sq2
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  by_cases h : (a, b) = (0, 0)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    simp [chiC_zero hp h5 0 0 (dvd_zero _) (dvd_zero _)]
  · rw [if_neg h]
    congr 1
    unfold Xs zC
    push_cast
    ring

/-- **`144 T_p = Σ_y (χ + χ² + χ³)(48X²/(X³ − 64) + 4) − 4(p² − 1)`** (`p ≡ 2 mod 9`). -/
theorem Tp_main2 :
    144 * Tp u (RVZRed.chiC p) p = sq2 p (fun a b => (RVZRed.chiC p a b + RVZRed.chiC p a b ^ 2 + RVZRed.chiC p a b ^ 3) *
      (48 * Xs u (zC a b / p) ^ 2 / (Xs u (zC a b / p) ^ 3 - 64) + 4)) - 4 * ((p : ℂ) ^ 2 - 1) := by
  have h5 := p_ge5_2 hp hp9 hp2
  set χ := RVZRed.chiC p with hχ
  let H0 : ℂ → ℂ := fun X => 1 / (X ^ 3 - 64)
  let H1 : ℂ → ℂ := fun X => X / (X ^ 3 - 64)
  let H3 : ℂ → ℂ := fun X => X ^ 2 / (X ^ 3 - 64)
  let H' : ℂ → ℂ := fun _ => 1
  have hc : ∀ X : ℂ, (omegaHex * X) ^ 3 = X ^ 3 := fun X => by rw [mul_pow, omegaHex_cube, one_mul]
  have Z1 := sq2_twist2 hp hp9 hp2 (u := u) H' 1 0 (fun X => by simp [H']) (by norm_num)
  have Z2 := sq2_twist2 hp hp9 hp2 (u := u) H' 2 0 (fun X => by simp [H']) (by norm_num)
  have Z3 := sq2_twist2 hp hp9 hp2 (u := u) H3 2 2 (fun X => by simp only [H3]; rw [hc]; ring) (by norm_num)
  have Z4 := sq2_twist2 hp hp9 hp2 (u := u) H3 3 2 (fun X => by simp only [H3]; rw [hc]; ring) (by norm_num)
  have Z5 := sq2_twist2 hp hp9 hp2 (u := u) H1 1 1 (fun X => by simp only [H1]; rw [hc]; ring) (by norm_num)
  have Z6 := sq2_twist2 hp hp9 hp2 (u := u) H0 1 0 (fun X => by simp only [H0]; rw [hc]; ring) (by norm_num)
  have C := sq2_chi_cube2 hp hp9 hp2
  have hT := TX_props2 hp hp9 hp2 hu6
  have pt : ∀ a b : ℤ, 144 * (χ a b / (3 * Xs u (zC a b / p) - 12)) =
      (χ a b + χ a b ^ 2 + χ a b ^ 3) * (48 * Xs u (zC a b / p) ^ 2 / (Xs u (zC a b / p) ^ 3 - 64) + 4)
      - 4 * (χ a b ^ 1 * H' (Xs u (zC a b / p))) - 4 * (χ a b ^ 2 * H' (Xs u (zC a b / p))) - 4 * χ a b ^ 3
      - 48 * (χ a b ^ 2 * H3 (Xs u (zC a b / p))) - 48 * (χ a b ^ 3 * H3 (Xs u (zC a b / p)))
      + 192 * (χ a b ^ 1 * H1 (Xs u (zC a b / p))) + 768 * (χ a b ^ 1 * H0 (Xs u (zC a b / p))) := fun a b => by
    simp only [H0, H1, H3, H']
    by_cases hd : (p : ℤ) ∣ a ∧ (p : ℤ) ∣ b
    · rw [hχ, chiC_zero hp h5 a b hd.1 hd.2]; ring
    · have hX := (hT _ ⟨a, b, hd, rfl⟩).2.2
      obtain ⟨hX0, -, -⟩ := hT _ hX
      set X := Xs u (zC a b / p)
      have h64 : X ^ 3 - 64 ≠ 0 := fun h => hX0 (by rw [h]; simp)
      have h4 : 3 * X - 12 ≠ 0 := fun h => h64 (by
        have : X = 4 := by linear_combination h / 3
        rw [this]; norm_num)
      field_simp
      ring
  rw [Tp_sq2b hp hp9 hp2 u, ← sq2_mul_left, sq2_ext pt]
  simp only [sq2_add, sq2_sub, sq2_mul_left]
  rw [Z1, Z2, Z3, Z4, Z5, Z6, C]
  ring

/-- **`T_p ≠ 0`** for every prime `p ≡ 2 (mod 9)`, `p ≠ 2`. -/
theorem Tp_ne_zero2 : Tp u (RVZRed.chiC p) p ≠ 0 := by
  intro h0
  have h5 := p_ge5_2 hp hp9 hp2
  have hp0 : 0 < p := by omega
  obtain ⟨B, h3, h2, hint⟩ := exists_val3
  set v := B.valuation
  have hγ := v3_pos v
  have key := Tp_main2 hp hp9 hp2 hu6
  rw [h0, mul_zero] at key
  set S := sq2 p (fun a b => (RVZRed.chiC p a b + RVZRed.chiC p a b ^ 2 + RVZRed.chiC p a b ^ 3) *
      (48 * Xs u (zC a b / p) ^ 2 / (Xs u (zC a b / p) ^ 3 - 64) + 4)) with hS
  have hSv : v S < v 3 := by
    rw [hS]; unfold sq2
    refine Valuation.map_sum_lt _ (ne_of_gt hγ) fun a _ => Valuation.map_sum_lt _ (ne_of_gt hγ) fun b _ => ?_
    beta_reduce
    by_cases hd : (p : ℤ) ∣ (a : ℤ) ∧ (p : ℤ) ∣ (b : ℤ)
    · rw [chiC_zero hp h5 _ _ hd.1 hd.2]; simpa using hγ
    · have hX : Xs u (zC a b / p) ∈ TX u p := ⟨a, b, hd, rfl⟩
      have ht := (dyn_t4b v h3 h2 (TX u p) (TX_finite u hp0) (fun X hX => (TX_props2 hp hp9 hp2 hu6 X hX).1)
        (fun X hX => (TX_props2 hp hp9 hp2 hu6 X hX).2.1) (fun X hX => (TX_props2 hp hp9 hp2 hu6 X hX).2.2) _ hX).2
      rcases chiC_vals2 hp hp9 hd with h | h | h <;> rw [h]
      · rw [show (1 : ℂ) + 1 ^ 2 + 1 ^ 3 = 3 by norm_num, map_mul]
        calc v 3 * v (48 * Xs u (zC a b / p) ^ 2 / (Xs u (zC a b / p) ^ 3 - 64) + 4) < v 3 * 1 :=
              mul_lt_mul_of_pos_left ht hγ
          _ = v 3 := mul_one _
      · rw [show omegaHex + omegaHex ^ 2 + omegaHex ^ 3 = 0 by
          rw [omegaHex_cube]; linear_combination omegaHex_sq]
        simpa using hγ
      · rw [show omegaHex ^ 2 + (omegaHex ^ 2) ^ 2 + (omegaHex ^ 2) ^ 3 = 0 by
          have h3' := omegaHex_cube
          linear_combination (omegaHex ^ 3 + omegaHex + 1) * h3' + omegaHex_sq]
        simpa using hγ
  -- `v(4(p² − 1)) = v 3`
  obtain ⟨q, hq⟩ : ∃ q : ℤ, (p : ℤ) = 9 * q + 2 := ⟨(p : ℤ) / 9, by omega⟩
  have hm : ¬ (3 : ℤ) ∣ 27 * q ^ 2 + 12 * q + 1 := fun ⟨r, hr⟩ => by
    have : (1 : ℤ) = 3 * (r - 9 * q ^ 2 - 4 * q) := by linear_combination hr
    omega
  have e4 : 4 * ((p : ℂ) ^ 2 - 1) = 4 * 3 * (((27 * q ^ 2 + 12 * q + 1 : ℤ)) : ℂ) := by
    have : (p : ℂ) = ((9 * q + 2 : ℤ) : ℂ) := by rw [← hq]; simp
    rw [this]; push_cast; ring
  have hv4 : v (4 * ((p : ℂ) ^ 2 - 1)) = v 3 := by
    rw [e4, map_mul, map_mul, v4 v h3 h2, val3_unit v h3 h2 hint hm, one_mul, mul_one]
  have : S = 4 * ((p : ℂ) ^ 2 - 1) := by linear_combination -key
  rw [this, hv4] at hSv
  exact lt_irrefl _ hSv

end Inert2

section Lam

open TDLean.Audit TDLean.Constructive TDLean.Audit.BridgeCx TDLean.Audit.RVZT1b RVZFinal RVZGap
open TDLean.Millennium.BSD

/-- **`Λ_p(1) ≠ 0`** for every prime `p ≡ 2 (mod 9)`, `p ≠ 2` (`E_p : x³ + y³ = p`, conductor `9p²`). -/
theorem lam_cube2_ne' {p : ℕ} (hp : IsPrime p) (hp9 : p % 9 = 2) (hp2 : p ≠ 2) {k : ℤ}
    (hk : 4 * k + 1 = SX.CS.Ec p) : toC (LamK2 p (SX.CS.p_ge5K hp hp9 hp2) k) ≠ 0 :=
  lam_cube2_ne hp hp9 hp2 hk fun _ _ hu6 => Tp_ne_zero2 hp hp9 hp2 hu6

end Lam

end RVZInert

/-- info: 'RVZInert.dyn_t4b' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RVZInert.dyn_t4b

/-- info: 'RVZInert.Tp_main2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RVZInert.Tp_main2

/-- info: 'RVZInert.Tp_ne_zero2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RVZInert.Tp_ne_zero2

/-- info: 'RVZInert.lam_cube2_ne'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RVZInert.lam_cube2_ne'
