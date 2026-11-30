import TDLean.Millennium.BSD800Step
import TDLean.Millennium.BSD
import TDLean.Millennium.BSD800Coeff
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Bridge: `y² = x³ − 25x` has rank `1` over `ℚ`

For mathlib's curve `E800 : y² = x³ − 25x` (Cremona 800, the congruent-number curve for `5`):

* **`E800_good`**: for every rational point `R`, `2R ∈ ℤP`, `P = (−4, 6)` (strong induction on the
  naive height of the reduced integer triple of `R`, `BSD800Step.good_red`; the number theory is
  the choice-free `CF800.step800` above `157` and the enumeration `CF800.small800` below);
* **`P_not_torsion`**: `nP ≠ 0` for `n ≠ 0` (the heights of `2ᵏP` increase, `CF800.grow800`:
  `ht(2R) ≥ ht(R)⁴/4` while `5 ∤ a`, which `2R` inherits);
* **`E800_rank`**: `Module.rank ℤ E800(ℚ) = 1`;
* **`W800_minimal`**: `y² = x³ − 25x` over `ℤ` (`Δ = 2⁶ · 5⁶`) is a global minimal model of `E800`.

Classical tier (mathlib's `ℚ`, point group and `Module.rank`); the classical part is only the
translation between mathlib's points and integer triples and the group-theoretic induction.
-/

namespace TDLean.Millennium.BSD

open WeierstrassCurve WeierstrassCurve.Affine

namespace E8

/-- **Every rational point is good: `2R ∈ ℤP`** (`good_red`: the choice-free descent
`CF800.step800`, `CF800.small800` on the reduced triple of the point). -/
theorem E800_good (R : Pt) : Good R := by
  rcases R with _ | ⟨x, y, h⟩
  · exact good_zero
  · obtain ⟨t, ht, e⟩ := exists_red h
    rw [e]; exact good_red _ t ht rfl

/-- The height of a point (`0` at infinity). -/
def htP : Pt → ℕ
  | .zero => 0
  | .some x _ _ => ht x

theorem htP_pm {R : Pt} {t : CF800.Tr800} (ht : CF800.Red800 t) (h : PM R (ptT t ht.1)) :
    htP R = CF800.ht800 t := by
  rcases h with rfl | rfl
  · exact ht_red ht
  · simp only [ptT]; rw [Point.neg_some]; exact ht_red ht

/-- The height chain of `2ᵏP` (`CF800.grow800`). -/
theorem dbl_chain (k : ℕ) : ∃ (t : CF800.Tr800) (ht : CF800.Red800 t), t.b ≠ 0 ∧
    ¬ (5 : ℤ) ∣ t.a ∧ k + 4 ≤ CF800.ht800 t ∧ PM ((2 ^ k) • P) (ptT t ht.1) := by
  induction k with
  | zero =>
    obtain ⟨h, hb, h5, h4⟩ := CF800.P800_red
    refine ⟨CF800.P800, h, hb, h5, by rw [h4], ?_⟩
    rw [pow_zero, one_smul]
    exact pm_of_x _ _ (by simp only [xT, CF800.P800]; norm_num)
  | succ k ih =>
    obtain ⟨t, ht, hb, h5, hk, hp⟩ := ih
    obtain ⟨t', ht', hb', h5', hk', e'⟩ := CF800.grow800 ht hb h5 (by omega)
    refine ⟨t', ht', hb', h5', by omega, ?_⟩
    rw [pow_succ, mul_two, add_nsmul]
    exact pm_trans (pm_trans (pm_dbl hp) (pt_dbl ht.1 hb))
      (pt_eqv (CF800.onc_dbl800 ht.1 hb) ht'.1 (CF800.eqv_symm800 e'))

theorem htP_dbl (k : ℕ) : k + 4 ≤ htP ((2 ^ k) • P) := by
  obtain ⟨t, ht, -, -, hk, hp⟩ := dbl_chain k
  rw [htP_pm ht hp]; exact hk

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
