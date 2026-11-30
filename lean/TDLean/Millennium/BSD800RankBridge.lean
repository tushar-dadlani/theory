import TDLean.Millennium.BSD800Step
import TDLean.Millennium.BSD
import TDLean.Millennium.BSD800Coeff
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Bridge: `y² = x³ − 25x` has rank `1` over `ℚ`

For mathlib's curve `E800 : y² = x³ − 25x` (Cremona 800, the congruent-number curve for `5`):

* **`E800_good`**: for every rational point `R`, `2R ∈ ℤP`, `P = (−4, 6)` (strong induction on the
  naive height: `BSD800Step.good_step` above `157`, the enumeration `good_small` below);
* **`P_not_torsion`**: `nP ≠ 0` for `n ≠ 0` (the heights of `2ᵏP` increase: `ht(2R) ≥ ht(R)⁴/4`
  while `5 ∤ num x`, which `2R` inherits);
* **`E800_rank`**: `Module.rank ℤ E800(ℚ) = 1`;
* **`W800_minimal`**: `y² = x³ − 25x` over `ℤ` (`Δ = 2⁶ · 5⁶`) is a global minimal model of `E800`.

Classical tier (mathlib's `ℚ`, point group and `Module.rank`).
-/

namespace TDLean.Millennium.BSD

open WeierstrassCurve WeierstrassCurve.Affine

namespace E8

/-- **Every rational point is good: `2R ∈ ℤP`.** -/
theorem E800_good (R : Pt) : Good R := by
  rcases R with _ | ⟨x, y, h⟩
  · exact good_zero
  · induction hn : ht x using Nat.strong_induction_on generalizing x y with
    | _ n ih =>
      by_cases hH : ht x ≤ 157
      · exact good_small h hH
      · exact good_step h (by omega) fun x' y' h' hlt => ih (ht x') (hn ▸ hlt) x' y' h' rfl

/-- The height of a point (`0` at infinity). -/
def htP : Pt → ℕ
  | .zero => 0
  | .some x _ _ => ht x

theorem dbl_chain (k : ℕ) : ∃ (x y : ℚ) (h : E800.toAffine.Nonsingular x y),
    (2 ^ k) • P = Point.some x y h ∧ y ≠ 0 ∧ ¬ (5 : ℤ) ∣ x.num ∧ k + 4 ≤ ht x := by
  induction k with
  | zero =>
    refine ⟨-4, 6, ns (by norm_num), by simp [P, mk], by norm_num, by decide, ?_⟩
    decide +kernel
  | succ k ih =>
    obtain ⟨x, y, h, e, hy, h5, hk⟩ := ih
    obtain ⟨y2, h2, e2⟩ := dbl_x h hy
    have hx3 : x ^ 3 - 25 * x ≠ 0 := by rw [← eqn_of_ns h]; exact pow_ne_zero 2 hy
    obtain ⟨hd, h5'⟩ := ht_dbl_ge hx3 h5
    set X := (x ^ 2 + 25) ^ 2 / (4 * (x ^ 3 - 25 * x))
    have hk' : (k : ℤ) + 4 ≤ ht x := by exact_mod_cast hk
    have h4 : (4 : ℤ) ≤ ht x := by omega
    have hgrow : (ht x : ℤ) * 16 ≤ ht X := by
      have : (ht x : ℤ) * 64 ≤ (ht x : ℤ) ^ 4 := by
        have : (64 : ℤ) ≤ (ht x : ℤ) ^ 3 := by
          calc (64 : ℤ) = 4 ^ 3 := by norm_num
            _ ≤ (ht x : ℤ) ^ 3 := pow_le_pow_left₀ (by norm_num) h4 3
        nlinarith
      linarith
    refine ⟨X, y2, h2, ?_, ?_, h5', ?_⟩
    · rw [pow_succ, mul_two, add_nsmul, e, e2]
    · intro hy2
      have hX : X ^ 3 - 25 * X = 0 := by rw [← eqn_of_ns h2, hy2]; ring
      have : X = 0 ∨ X = 5 ∨ X = -5 := by
        have : X * (X - 5) * (X + 5) = 0 := by linear_combination hX
        rcases mul_eq_zero.mp this with h0 | h0
        · rcases mul_eq_zero.mp h0 with h0 | h0
          · exact Or.inl h0
          · exact Or.inr (Or.inl (by linear_combination h0))
        · exact Or.inr (Or.inr (by linear_combination h0))
      have hsm : (ht X : ℤ) ≤ 5 := by
        rcases this with h0 | h0 | h0 <;> rw [h0] <;> norm_cast
      omega
    · have : ((k + 1 + 4 : ℕ) : ℤ) ≤ ht X := by push_cast; omega
      exact_mod_cast this

theorem htP_dbl (k : ℕ) : k + 4 ≤ htP ((2 ^ k) • P) := by
  obtain ⟨x, y, h, e, -, -, hk⟩ := dbl_chain k
  rw [e]; exact hk

/-- **`P = (−4, 6)` has infinite order.** -/
theorem P_not_torsion {n : ℤ} (hn : n • P = 0) : n = 0 := by
  by_contra h0
  have hN : n.natAbs • P = 0 := by
    rcases Int.natAbs_eq n with h | h
    · rw [h] at hn; exact_mod_cast hn
    · rw [h, neg_smul, neg_eq_zero] at hn; exact_mod_cast hn
  have hpos : 0 < n.natAbs := Int.natAbs_pos.mpr h0
  set M := (Finset.range n.natAbs).sup fun m => htP (m • P)
  have hb : ∀ k, htP ((2 ^ k) • P) ≤ M := by
    intro k
    rw [nsmul_eq_mod_nsmul _ hN]
    exact Finset.le_sup (f := fun m => htP (m • P)) (Finset.mem_range.mpr (Nat.mod_lt _ hpos))
  have := htP_dbl M
  have := hb M
  omega

end E8

open E8

/-- **`y² = x³ − 25x` has rank `1` over `ℚ`.** -/
theorem E800_rank : Module.rank ℤ E800.toAffine.Point = 1 := by
  apply le_antisymm
  · have := rank_le (R := ℤ) (M := E800.toAffine.Point) (n := 1) ?_
    · simpa using this
    intro s hs
    by_contra hc
    push_neg at hc
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hc
    have hli : LinearIndependent ℤ ![a, b] := by
      have := hs.comp (fun i : Fin 2 => if i = 0 then (⟨a, ha⟩ : s) else ⟨b, hb⟩) (by
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp_all [Subtype.ext_iff])
      convert this using 1
      ext i; fin_cases i <;> simp
    obtain ⟨m, hm⟩ := E800_good a
    obtain ⟨n, hn⟩ := E800_good b
    have key := LinearIndependent.pair_iff.mp hli
    have ea : (2 * n) • a = (m * n) • P := by rw [mul_zsmul', two_zsmul, hm, ← mul_zsmul']
    have eb : (-(2 * m)) • b = -((n * m) • P) := by
      rw [neg_zsmul, mul_zsmul', two_zsmul, hn, ← mul_zsmul']
    have h1 := key (2 * n) (-(2 * m)) (by rw [ea, eb, mul_comm m n, add_neg_cancel])
    have hm0 : m = 0 := by omega
    have := key 2 0 (by rw [two_zsmul, hm, hm0, zero_zsmul, zero_zsmul, add_zero])
    omega
  · rw [Cardinal.one_le_iff_ne_zero]
    intro h0
    obtain ⟨a, ha, h⟩ := (rank_eq_zero_iff.mp h0) P
    exact ha (P_not_torsion h)

/-! ## The minimal model -/

/-- `y² = x³ − 25x` over `ℤ`. -/


theorem W800_model : IsModelOf CF.W800 E800 := by
  refine ⟨1, ?_⟩
  rw [one_smul]
  ext <;> simp [E800, CF.W800, WeierstrassCurve.baseChange, WeierstrassCurve.map]

lemma val_prime_le (p q : ℕ) [hp : Fact p.Prime] (hq : q.Prime) :
    padicValNat p q = if p = q then 1 else 0 := by
  split_ifs with h
  · subst h; exact padicValNat.self hp.out.one_lt
  · exact padicValNat.eq_zero_of_not_dvd fun hd => h ((Nat.prime_dvd_prime_iff_eq hp.out hq).mp hd)

lemma val_1e6_le (p : ℕ) [hp : Fact p.Prime] : padicValNat p 1000000 ≤ 6 := by
  rw [show (1000000 : ℕ) = 2 ^ 6 * 5 ^ 6 by norm_num, padicValNat.mul (by norm_num) (by norm_num),
    padicValNat.pow _ (by norm_num), padicValNat.pow _ (by norm_num),
    val_prime_le p 2 Nat.prime_two, val_prime_le p 5 Nat.prime_five]
  split_ifs <;> omega

/-- **`y² = x³ − 25x` is a global minimal model of `E800`.** -/
theorem W800_minimal : IsMinimalModel CF.W800 E800 := by
  refine ⟨W800_model, fun W' ⟨C, hC⟩ p hp => ?_⟩
  haveI : Fact p.Prime := ⟨hp⟩
  have hΔ := congrArg WeierstrassCurve.Δ hC
  rw [variableChange_Δ, E8.E800_Δ, WeierstrassCurve.baseChange, map_Δ] at hΔ
  set u : ℚ := ((C.u⁻¹ : ℚˣ) : ℚ)
  have hu : u ≠ 0 := Units.ne_zero _
  have hD : ((W'.Δ : ℤ) : ℚ) = u ^ 12 * 1000000 := by
    rw [hΔ]; simp
  have hv := congrArg (padicValRat p) hD
  rw [padicValRat.of_int, padicValRat.mul (pow_ne_zero _ hu) (by norm_num),
    padicValRat.pow hu] at hv
  have h6 : padicValRat p (1000000 : ℚ) = (padicValNat p 1000000 : ℤ) := by
    exact_mod_cast padicValRat.of_nat (p := p) (n := 1000000)
  rw [h6] at hv
  have hle := val_1e6_le p
  have hW : padicValInt p CF.W800.Δ = padicValNat p 1000000 := by
    rw [CF.W800_disc]; rfl
  rw [hW]
  have hu0 : 0 ≤ padicValRat p u := by
    by_contra h
    push_neg at h
    have : (0 : ℤ) ≤ (padicValInt p W'.Δ : ℤ) := Int.natCast_nonneg _
    omega
  omega

end TDLean.Millennium.BSD
