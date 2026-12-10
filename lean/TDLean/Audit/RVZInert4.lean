/-
  TDLean.Audit.RVZInert4 -- **`T_p ≠ 0` and `Λ_p(1) ≠ 0` for every prime `p ≡ 5 (mod 9)`** (Classical, Audit only).

  With `X(y) = u² ℘(y/p)/3` (`u⁶ g₃ = 1728`) and `χ = χ_p` the cubic residue symbol of `F_{p²}`:

  * `sq2_twist`: `Σ_y χ(y)^j H(X(y)) = 0` whenever `H(ωX) = ω^m H(X)` and `2j + m ≢ 0 (mod 3)`
    (reindex `y ↦ ωy`, `χ(ω) = ω²`, `X(ωy) = ωX(y)`);
  * `chiC_vals5`: `χ(y) ∈ {1, ω, ω²}` for `y ≢ 0`; `sq2_chi_cube`: `Σ_y χ(y)³ = p² − 1`;
  * **`Tp_main5`**: `36 T_p = Σ_y (χ + χ² + χ³)(y) · (48X/(X³ − 64) + 4) − 4(p² − 1)`;
  * **`Tp_ne_zero5`**: `T_p ≠ 0` -- the weights `χ + χ² + χ³ ∈ {0, 3}` and `v(48X/(X³ − 64) + 4) < 1`
    (`RVZInert3.dyn_t4` on the finite `φ`-stable set of `X(y)`, `y ≢ 0`) make the sum `< v 3`, while
    `v(4(p² − 1)) = v 3` as `p² − 1 ≡ 6 (mod 9)`;
  * **`lam_cube5_ne'`**: `Λ_p(1) ≠ 0` (unconditional, via `lam_cube5_ne`).
-/
import TDLean.Audit.RVZInert3

open ComplexConjugate Finset

noncomputable section

namespace RVZInert

open PeriodPair RVZRed TDLean.Millennium.BSD.SX TDLean.Millennium.BSD.SX.CS TDLean.Millennium.BSD.CF
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false

theorem omega_pow_ne_one {n : ℕ} (hn : n % 3 ≠ 0) : omegaHex ^ n ≠ 1 := by
  have e : omegaHex ^ n = omegaHex ^ (n % 3) := by
    conv_lhs => rw [← Nat.mod_add_div n 3, pow_add, pow_mul, omegaHex_cube, one_pow, mul_one]
  rw [e]
  have : n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases this with h | h <;> rw [h]
  · rw [pow_one]; exact omega_ne_one
  · exact omega_sq_ne_one

theorem toCW_uW0 : toCW (uW 0) = 1 := by simp [uW, toCW, zC]
theorem toCW_uW2 : toCW (uW 2) = omegaHex := by simp [uW, toCW, zC]

section Inert

variable {p : ℕ} (hp : IsPrime p) (h5 : 5 ≤ p) (h9 : p % 9 = 5)
include hp h5 h9

theorem p_odd5 : ¬ (2 : ℤ) ∣ (p : ℤ) := fun h => by
  have h2 : (2 : ℕ) ∣ p := by exact_mod_cast h
  rcases hp.2 2 h2 with e | e <;> omega

theorem cop2 : IsCoprime (p : ℤ) 2 := by
  have := p_odd5 hp h5 h9
  refine ⟨1, -((p : ℤ) / 2), ?_⟩
  omega

theorem cop3 : IsCoprime (p : ℤ) 3 := by
  refine ⟨2, -((2 * (p : ℤ) - 1) / 3), ?_⟩
  omega

theorem ndvd_mul {n c d : ℤ} (hc : IsCoprime (p : ℤ) n) (hcd : ¬ ((p : ℤ) ∣ c ∧ (p : ℤ) ∣ d)) :
    ¬ ((p : ℤ) ∣ n * c ∧ (p : ℤ) ∣ n * d) := fun ⟨h1, h2⟩ => hcd
  ⟨hc.dvd_of_dvd_mul_left h1, hc.dvd_of_dvd_mul_left h2⟩

theorem nmul_notMem {n c d : ℤ} (hc : IsCoprime (p : ℤ) n) (hcd : ¬ ((p : ℤ) ∣ c ∧ (p : ℤ) ∣ d)) :
    (n : ℂ) * (zC c d / p) ∉ hexPair.lattice := by
  have hp0 : 0 < p := by omega
  have e : (n : ℂ) * (zC c d / p) = zC (n * c) (n * d) / p := by unfold zC; push_cast; ring
  rw [e]
  exact div_notMem hp0 (ndvd_mul hp h5 h9 hc hcd)

theorem sqrt3_ndvd {c d : ℤ} (hcd : ¬ ((p : ℤ) ∣ c ∧ (p : ℤ) ∣ d)) :
    ¬ ((p : ℤ) ∣ c - 2 * d ∧ (p : ℤ) ∣ 2 * c - d) := fun ⟨h1, h2⟩ => by
  have hc3 := cop3 hp h5 h9
  refine hcd ⟨hc3.dvd_of_dvd_mul_left ?_, hc3.dvd_of_dvd_mul_left ?_⟩
  · have := dvd_sub h1 (dvd_mul_of_dvd_right h2 2)
    have e : c - 2 * d - 2 * (2 * c - d) = -(3 * c) := by ring
    rw [e, dvd_neg] at this; exact this
  · have := dvd_sub (dvd_mul_of_dvd_right h1 2) h2
    have e : 2 * (c - 2 * d) - (2 * c - d) = -(3 * d) := by ring
    rw [e, dvd_neg] at this; exact this

/-- The finite set of `X(y)`, `y ≢ 0 (mod p)`. -/
def TX (u : ℂ) (p : ℕ) : Set ℂ := {X | ∃ c d : ℤ, ¬ ((p : ℤ) ∣ c ∧ (p : ℤ) ∣ d) ∧ X = Xs u (zC c d / p)}

omit hp h5 h9 in
theorem TX_finite (u : ℂ) (hp0 : 0 < p) : (TX u p).Finite := by
  refine Set.Finite.subset (Set.finite_range (fun ij : Fin p × Fin p => Xs u (zC (ij.1 : ℕ) (ij.2 : ℕ) / p))) ?_
  rintro X ⟨c, d, -, rfl⟩
  have hp' : (0 : ℤ) < p := by exact_mod_cast hp0
  have hc0 := Int.emod_nonneg c hp'.ne'
  have hd0 := Int.emod_nonneg d hp'.ne'
  have hc1 := Int.emod_lt_of_pos c hp'
  have hd1 := Int.emod_lt_of_pos d hp'
  refine ⟨(⟨(c % p).toNat, by omega⟩, ⟨(d % p).toNat, by omega⟩), ?_⟩
  simp only
  rw [Int.toNat_of_nonneg hc0, Int.toNat_of_nonneg hd0]
  unfold Xs
  rw [wp_emod hp0]

variable {u : ℂ} (hu6 : u ^ 6 * hexPair.g₃ = 1728)
include hu6

theorem TX_props : ∀ X ∈ TX u p, X ≠ 0 ∧ X ^ 3 ≠ 16 ∧ -(X ^ 3 - 64) / (3 * X ^ 2) ∈ TX u p := by
  have hp0 : 0 < p := by omega
  rintro X ⟨c, d, hcd, rfl⟩
  have hz : zC c d / p ∉ hexPair.lattice := div_notMem hp0 hcd
  have h3 : 3 * (zC c d / p) ∉ hexPair.lattice := by
    have := nmul_notMem hp h5 h9 (cop3 hp h5 h9) hcd; push_cast at this; exact this
  have h2 : 2 * (zC c d / p) ∉ hexPair.lattice := by
    have := nmul_notMem hp h5 h9 (cop2 hp h5 h9) hcd; push_cast at this; exact this
  refine ⟨Xs_ne_zero hu6 hz h3, Xs_cube_ne hu6 hz h3 h2, ⟨c - 2 * d, 2 * c - d, sqrt3_ndvd hp h5 h9 hcd, ?_⟩⟩
  rw [← Xs_phi hu6 hz h3]
  congr 1
  unfold zC
  push_cast
  linear_combination (2 * (d : ℂ) / p) * omegaHex_sq

/-! ### Reindexing by `ω` -/

omit hu6 in
theorem chi_tw (a b : ℤ) : RVZRed.chiC p (uW 2 * ⟨a, b⟩ + 0).re (uW 2 * ⟨a, b⟩ + 0).im =
    omegaHex ^ 2 * RVZRed.chiC p a b := by
  unfold RVZRed.chiC
  rw [add_zero, show (⟨(uW 2 * ⟨a, b⟩).re, (uW 2 * ⟨a, b⟩).im⟩ : ZW) = uW 2 * ⟨a, b⟩ from rfl,
    chiL_mul hp (p_ne3' hp h5), toCW_mul, chiC_omega5 hp h5 h9]

omit hp h5 h9 hu6 in
theorem X_tw (u : ℂ) (p : ℕ) (a b : ℤ) : Xs u (zC (uW 2 * ⟨a, b⟩ + 0).re (uW 2 * ⟨a, b⟩ + 0).im / p) =
    omegaHex * Xs u (zC a b / p) := by
  have hz : zC (uW 2 * ⟨a, b⟩ + 0).re (uW 2 * ⟨a, b⟩ + 0).im = toCW (uW 2) * zC a b := by
    rw [add_zero]; show toCW (uW 2 * ⟨a, b⟩) = _; rw [toCW_mul]; rfl
  rw [hz, toCW_uW2, mul_div_assoc, Xs_omega]

omit hu6 in
/-- **Twisted sums vanish**. -/
theorem sq2_twist (H : ℂ → ℂ) (j m : ℕ) (hH : ∀ X, H (omegaHex * X) = omegaHex ^ m * H X)
    (hjm : (2 * j + m) % 3 ≠ 0) :
    sq2 p (fun a b => RVZRed.chiC p a b ^ j * H (Xs u (zC a b / p))) = 0 := by
  have hp0 : 0 < p := by omega
  have hper : Per2 p (fun a b => RVZRed.chiC p a b ^ j * H (Xs u (zC a b / p))) := fun a b => by
    simp only [Xs]
    rw [chiC_per2 hp h5 a b, wp_emod hp0]
  have key := sq2_mulW' hp0 _ hper (uW 2) (uW 4) 0
    (by rw [show (uW 4 * uW 2).re = 1 by decide]; simp) (by rw [show (uW 4 * uW 2).im = 0 by decide]; simp)
  have pt : ∀ a b : ℤ, RVZRed.chiC p (uW 2 * ⟨a, b⟩ + 0).re (uW 2 * ⟨a, b⟩ + 0).im ^ j *
      H (Xs u (zC (uW 2 * ⟨a, b⟩ + 0).re (uW 2 * ⟨a, b⟩ + 0).im / p)) =
      omegaHex ^ (2 * j + m) * (RVZRed.chiC p a b ^ j * H (Xs u (zC a b / p))) := fun a b => by
    rw [chi_tw hp h5 h9, X_tw, hH, mul_pow, ← pow_mul]
    ring
  rw [sq2_ext pt, sq2_mul_left] at key
  have : (omegaHex ^ (2 * j + m) - 1) * sq2 p (fun a b => RVZRed.chiC p a b ^ j * H (Xs u (zC a b / p))) = 0 := by
    linear_combination key
  rcases mul_eq_zero.1 this with h | h
  · exact absurd (sub_eq_zero.1 h) (omega_pow_ne_one hjm)
  · exact h

/-! ### Values of `χ` -/

omit hu6 in
theorem chiC_vals5 {a b : ℤ} (hd : ¬ ((p : ℤ) ∣ a ∧ (p : ℤ) ∣ b)) :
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
theorem chiC_cube5 (a b : ℤ) :
    RVZRed.chiC p a b ^ 3 = if (p : ℤ) ∣ a ∧ (p : ℤ) ∣ b then 0 else 1 := by
  split_ifs with hd
  · rw [chiC_zero hp h5 a b hd.1 hd.2]; ring
  · rcases chiC_vals5 hp h5 h9 hd with h | h | h <;> rw [h]
    · ring
    · exact omegaHex_cube
    · rw [← pow_mul, show 2 * 3 = 3 * 2 by rfl, pow_mul, omegaHex_cube, one_pow]

omit hu6 in
theorem sq2_chi_cube : sq2 p (fun a b => RVZRed.chiC p a b ^ 3) = (p : ℂ) ^ 2 - 1 := by
  have hp0 : 0 < p := by omega
  unfold sq2
  have e : ∀ a ∈ range p, ∑ b ∈ range p, RVZRed.chiC p (a : ℤ) (b : ℤ) ^ 3 =
      (p : ℂ) - if a = 0 then 1 else 0 := by
    intro a ha
    have ha' := mem_range.1 ha
    have e2 : ∀ b ∈ range p, RVZRed.chiC p (a : ℤ) (b : ℤ) ^ 3 = 1 - if a = 0 then (if b = 0 then 1 else 0) else 0 := by
      intro b hb
      have hb' := mem_range.1 hb
      rw [chiC_cube5 hp h5 h9]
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
theorem Tp_sq2 (u : ℂ) :
    Tp u (RVZRed.chiC p) p = sq2 p (fun a b => RVZRed.chiC p a b / (3 * Xs u (zC a b / p) - 12)) := by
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

/-- **`36 T_p = Σ_y (χ + χ² + χ³)(48X/(X³ − 64) + 4) − 4(p² − 1)`**. -/
theorem Tp_main5 :
    36 * Tp u (RVZRed.chiC p) p = sq2 p (fun a b => (RVZRed.chiC p a b + RVZRed.chiC p a b ^ 2 + RVZRed.chiC p a b ^ 3) *
      (48 * Xs u (zC a b / p) / (Xs u (zC a b / p) ^ 3 - 64) + 4)) - 4 * ((p : ℂ) ^ 2 - 1) := by
  set χ := RVZRed.chiC p with hχ
  let H0 : ℂ → ℂ := fun X => 1 / (X ^ 3 - 64)
  let H1 : ℂ → ℂ := fun X => X / (X ^ 3 - 64)
  let H3 : ℂ → ℂ := fun X => X ^ 2 / (X ^ 3 - 64)
  let H' : ℂ → ℂ := fun _ => 1
  have hc : ∀ X : ℂ, (omegaHex * X) ^ 3 = X ^ 3 := fun X => by rw [mul_pow, omegaHex_cube, one_mul]
  have Z1 := sq2_twist hp h5 h9 (u := u) H' 1 0 (fun X => by simp [H']) (by norm_num)
  have Z2 := sq2_twist hp h5 h9 (u := u) H' 2 0 (fun X => by simp [H']) (by norm_num)
  have Z3 := sq2_twist hp h5 h9 (u := u) H3 1 2 (fun X => by simp only [H3]; rw [hc]; ring) (by norm_num)
  have Z4 := sq2_twist hp h5 h9 (u := u) H0 1 0 (fun X => by simp only [H0]; rw [hc]; ring) (by norm_num)
  have Z5 := sq2_twist hp h5 h9 (u := u) H1 2 1 (fun X => by simp only [H1]; rw [hc]; ring) (by norm_num)
  have Z6 := sq2_twist hp h5 h9 (u := u) H1 3 1 (fun X => by simp only [H1]; rw [hc]; ring) (by norm_num)
  have C := sq2_chi_cube hp h5 h9
  have hT := TX_props hp h5 h9 hu6
  have pt : ∀ a b : ℤ, 36 * (χ a b / (3 * Xs u (zC a b / p) - 12)) =
      (χ a b + χ a b ^ 2 + χ a b ^ 3) * (48 * Xs u (zC a b / p) / (Xs u (zC a b / p) ^ 3 - 64) + 4)
      - 4 * (χ a b ^ 1 * H' (Xs u (zC a b / p))) - 4 * (χ a b ^ 2 * H' (Xs u (zC a b / p))) - 4 * χ a b ^ 3
      + 12 * (χ a b ^ 1 * H3 (Xs u (zC a b / p))) + 192 * (χ a b ^ 1 * H0 (Xs u (zC a b / p)))
      - 48 * (χ a b ^ 2 * H1 (Xs u (zC a b / p))) - 48 * (χ a b ^ 3 * H1 (Xs u (zC a b / p))) := fun a b => by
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
  rw [Tp_sq2 hp h5 h9 u, ← sq2_mul_left, sq2_ext pt]
  simp only [sq2_add, sq2_sub, sq2_mul_left]
  rw [Z1, Z2, Z3, Z4, Z5, Z6, C]
  ring

/-- **`T_p ≠ 0`** for every prime `p ≡ 5 (mod 9)`. -/
theorem Tp_ne_zero5 : Tp u (RVZRed.chiC p) p ≠ 0 := by
  intro h0
  have hp0 : 0 < p := by omega
  obtain ⟨B, h3, h2, hint⟩ := exists_val3
  set v := B.valuation
  have hγ := v3_pos v
  have key := Tp_main5 hp h5 h9 hu6
  rw [h0, mul_zero] at key
  set S := sq2 p (fun a b => (RVZRed.chiC p a b + RVZRed.chiC p a b ^ 2 + RVZRed.chiC p a b ^ 3) *
      (48 * Xs u (zC a b / p) / (Xs u (zC a b / p) ^ 3 - 64) + 4)) with hS
  have hSv : v S < v 3 := by
    rw [hS]; unfold sq2
    refine Valuation.map_sum_lt _ (ne_of_gt hγ) fun a _ => Valuation.map_sum_lt _ (ne_of_gt hγ) fun b _ => ?_
    beta_reduce
    by_cases hd : (p : ℤ) ∣ (a : ℤ) ∧ (p : ℤ) ∣ (b : ℤ)
    · rw [chiC_zero hp h5 _ _ hd.1 hd.2]; simpa using hγ
    · have hX : Xs u (zC a b / p) ∈ TX u p := ⟨a, b, hd, rfl⟩
      have ht := (dyn_t4 v h3 h2 (TX u p) (TX_finite u hp0) (fun X hX => (TX_props hp h5 h9 hu6 X hX).1)
        (fun X hX => (TX_props hp h5 h9 hu6 X hX).2.1) (fun X hX => (TX_props hp h5 h9 hu6 X hX).2.2) _ hX).2
      rcases chiC_vals5 hp h5 h9 hd with h | h | h <;> rw [h]
      · rw [show (1 : ℂ) + 1 ^ 2 + 1 ^ 3 = 3 by norm_num, map_mul]
        calc v 3 * v (48 * Xs u (zC a b / p) / (Xs u (zC a b / p) ^ 3 - 64) + 4) < v 3 * 1 :=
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
  obtain ⟨q, hq⟩ : ∃ q : ℤ, (p : ℤ) = 9 * q + 5 := ⟨(p : ℤ) / 9, by omega⟩
  have hm : ¬ (3 : ℤ) ∣ 27 * q ^ 2 + 30 * q + 8 := fun ⟨r, hr⟩ => by
    have : (2 : ℤ) = 3 * (r - 9 * q ^ 2 - 10 * q - 2) := by linear_combination hr
    omega
  have e4 : 4 * ((p : ℂ) ^ 2 - 1) = 4 * 3 * (((27 * q ^ 2 + 30 * q + 8 : ℤ)) : ℂ) := by
    have : (p : ℂ) = ((9 * q + 5 : ℤ) : ℂ) := by rw [← hq]; simp
    rw [this]; push_cast; ring
  have hv4 : v (4 * ((p : ℂ) ^ 2 - 1)) = v 3 := by
    rw [e4, map_mul, map_mul, v4 v h3 h2, val3_unit v h3 h2 hint hm, one_mul, mul_one]
  have : S = 4 * ((p : ℂ) ^ 2 - 1) := by linear_combination -key
  rw [this, hv4] at hSv
  exact lt_irrefl _ hSv

end Inert

section Lam

open TDLean.Audit TDLean.Constructive TDLean.Audit.BridgeCx TDLean.Audit.RVZT1b RVZFinal RVZGap
open TDLean.Millennium.BSD

/-- **`Λ_p(1) ≠ 0`** for every prime `p ≡ 5 (mod 9)` (`E_p : x³ + y³ = p`). -/
theorem lam_cube5_ne' {p : ℕ} (hp : IsPrime p) (h5 : 5 ≤ p) {k : ℤ} (hk : 4 * k + 1 = Ec p) (h9 : p % 9 = 5) :
    toC (LamC p h5 k) ≠ 0 :=
  lam_cube5_ne hp h5 hk h9 fun _ _ hu6 => Tp_ne_zero5 hp h5 h9 hu6

end Lam

end RVZInert

/-- info: 'RVZInert.Tp_ne_zero5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RVZInert.Tp_ne_zero5

/-- info: 'RVZInert.lam_cube5_ne'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RVZInert.lam_cube5_ne'
