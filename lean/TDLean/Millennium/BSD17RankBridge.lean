import TDLean.Millennium.BSD17Step
import TDLean.Millennium.BSD
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Bridge: `y² = x³ − 17x` has rank `2` over `ℚ`

For mathlib's curve `E17 : y² = x³ − 17x` (conductor `9248 = 2⁵ · 17²`, CM by `ℤ[i]`):

* **`E17_good`**: for every rational point `R`, `2R ∈ ℤP₁ + ℤP₂`, `P₁ = (−1, 4)`,
  `P₂ = (−4, 2)` (strong induction on the naive height: `Q17.good_step` above `184`, the
  enumeration `good_small` below);
* `tors2`: `E(ℚ)[2] = {0, T}`, `T = (0, 0)`;
* `no_half`: none of `T, P₁, P₂, P₁ + T, P₂ + T, P₁ + P₂, P₁ + P₂ + T` is a double (the
  `x`-coordinate of a double is `r² = c² + 17e²` with `2ce = −1`, `Q17.dbl_data`);
* **`P12_indep`**: `aP₁ + bP₂ = 0 ⇒ a = b = 0` (infinite descent on `|a| + |b|`);
* **`E17_rank`**: `Module.rank ℤ E17(ℚ) = 2`;
* **`W17_minimal`**: `y² = x³ − 17x` over `ℤ` (`Δ = 2⁶ · 17³`) is a global minimal model of `E17`.

Classical tier (mathlib's `ℚ`, `ℝ` for `ℚ(√17)`, the point group and `Module.rank`).
-/

namespace TDLean.Millennium.BSD

open WeierstrassCurve WeierstrassCurve.Affine

namespace Q17

/-- **Every rational point is good: `2R ∈ ℤP₁ + ℤP₂`.** -/
theorem E17_good (R : Pt) : Good R := by
  rcases R with _ | ⟨x, y, h⟩
  · exact good_zero
  · induction hn : ht x using Nat.strong_induction_on generalizing x y with
    | _ n ih =>
      by_cases hH : ht x ≤ 184
      · exact good_small h hH
      · exact good_step h (by omega) fun x' y' h' hlt => ih (ht x') (hn ▸ hlt) x' y' h' rfl

/-! ## Independence of `P₁, P₂` -/

/-- `E(ℚ)[2] = {0, T}`. -/
theorem tors2 {Y : Pt} (h : Y + Y = 0) : Y = 0 ∨ Y = T := by
  rcases Y with _ | ⟨x, y, hY⟩
  · exact Or.inl rfl
  · right
    have hy := (two_tors_iff hY).mp h
    subst hy
    have e := eqn_of_ns hY
    have hx : x = 0 := by
      have : x * (x ^ 2 - 17) = 0 := by linear_combination -e
      rcases mul_eq_zero.mp this with h0 | h0
      · exact h0
      · exact absurd (by linear_combination h0) (no_sq17 x)
    simp only [T, mk]; exact some_eq _ _ hx rfl

/-- The `x`-coordinate of a double. -/
theorem half_data {x₀ y₀ : ℚ} {h₀ : E17.toAffine.Nonsingular x₀ y₀} {W : Pt}
    (hW : W + W = Point.some x₀ y₀ h₀) :
    ∃ r c e : ℚ, r ^ 2 = x₀ ∧ c ^ 2 + 17 * e ^ 2 = x₀ ∧ 2 * c * e = -1 := by
  rcases W with _ | ⟨x, y, h⟩
  · change (0 : Pt) + 0 = _ at hW
    rw [zero_add] at hW; exact absurd hW.symm (Point.some_ne_zero _)
  · by_cases hy : y = 0
    · subst hy; rw [tors_of_y0] at hW; exact absurd hW.symm (Point.some_ne_zero _)
    obtain ⟨x₁, y₁, h₁, e₁, r, c, e, h1, h2, h3⟩ := dbl_data h hy
    rw [e₁] at hW
    simp only [Point.some.injEq] at hW
    rw [← hW.1]
    exact ⟨r, c, e, h1, h2, h3⟩

theorem no_half_mk {x₀ y₀ : ℚ} (h₀ : y₀ ^ 2 = x₀ ^ 3 - 17 * x₀)
    (hn : ∀ r c e : ℚ, r ^ 2 = x₀ → c ^ 2 + 17 * e ^ 2 = x₀ → 2 * c * e = -1 → False)
    (W : Pt) : W + W ≠ mk x₀ y₀ h₀ := by
  intro hW
  obtain ⟨r, c, e, h1, h2, h3⟩ := half_data hW
  exact hn r c e h1 h2 h3

theorem neg_x {x₀ : ℚ} (hx : x₀ < 0) (r _c _e : ℚ) (h1 : r ^ 2 = x₀) : False := by
  nlinarith [sq_nonneg r]

/-- **The seven nonzero classes `ε₀T + ε₁P₁ + ε₂P₂` are not doubles.** -/
theorem no_half (W : Pt) :
    W + W ≠ T ∧ W + W ≠ P1 ∧ W + W ≠ P2 ∧ W + W ≠ P1T ∧ W + W ≠ P2T ∧ W + W ≠ P12 ∧
      W + W ≠ P12T := by
  refine ⟨no_half_mk _ ?_ W, no_half_mk _ ?_ W, no_half_mk _ ?_ W, no_half_mk _ ?_ W,
    no_half_mk _ ?_ W, no_half_mk _ ?_ W, no_half_mk _ ?_ W⟩
  · intro r c e _ h2 h3
    have hc : c ≠ 0 := by rintro rfl; norm_num at h3
    have : 0 < c ^ 2 := by positivity
    nlinarith [sq_nonneg e]
  · intro r c e h1 _ _; exact neg_x (by norm_num) r c e h1
  · intro r c e h1 _ _; exact neg_x (by norm_num) r c e h1
  · intro r c e h1 _ _; exact no_sq17 r h1
  · intro r c e h1 _ _; exact no_sq17 (2 * r) (by linear_combination 4 * h1)
  · intro r c e _ h2 h3
    have key : (c ^ 2 - 9 / 2) * (c ^ 2 - 17 / 18) = 0 := by
      linear_combination c ^ 2 * h2 - 17 / 4 * (2 * c * e - 1) * h3
    rcases mul_eq_zero.mp key with h | h
    · exact no_sq2 (2 * c / 3) (by linear_combination 4 / 9 * h)
    · exact no_sq34 (6 * c) (by linear_combination 36 * h)
  · intro r c e h1 _ _; exact neg_x (by norm_num) r c e h1

theorem P1T_eq : P1T = P1 + T := P1_T.symm
theorem P2T_eq : P2T = P2 + T := P2_T.symm
theorem P12_eq : P12 = P1 + P2 := P1_P2.symm
theorem P12T_eq : P12T = P1 + P2 + T := by rw [← P12_T, P1_P2]

theorem T_ne : T ≠ 0 := by simp [T, mk]

/-- **The classes mod `2E(ℚ)`**: `aP₁ + bP₂ + t` (`t ∈ {0, T}`) is a double only for `a, b` even,
`t = 0`. -/
theorem mod2 {a b : ℤ} {t : Pt} (ht : t = 0 ∨ t = T) {W : Pt}
    (hW : W + W = a • P1 + b • P2 + t) : 2 ∣ a ∧ 2 ∣ b ∧ t = 0 := by
  obtain ⟨a', ea⟩ : ∃ a', a = 2 * a' + a % 2 := ⟨a / 2, (Int.mul_ediv_add_emod a 2).symm⟩
  obtain ⟨b', eb⟩ : ∃ b', b = 2 * b' + b % 2 := ⟨b / 2, (Int.mul_ediv_add_emod b 2).symm⟩
  set W' := W - a' • P1 - b' • P2
  have hW' : W' + W' = (a % 2) • P1 + (b % 2) • P2 + t := by
    have : W' + W' = (W + W) - (2 * a') • P1 - (2 * b') • P2 := by
      simp only [W', mul_zsmul, two_zsmul]; abel
    rw [this, hW]
    conv_lhs => rw [ea, eb]
    simp only [add_zsmul]; abel
  have hnh := no_half W'
  have ha2 : a % 2 = 0 ∨ a % 2 = 1 := Int.emod_two_eq_zero_or_one a
  have hb2 : b % 2 = 0 ∨ b % 2 = 1 := Int.emod_two_eq_zero_or_one b
  rcases ha2 with ha2 | ha2 <;> rcases hb2 with hb2 | hb2 <;> rw [ha2, hb2] at hW' <;>
    simp only [zero_zsmul, one_zsmul, zero_add, add_zero] at hW' <;> rcases ht with rfl | rfl
  · exact ⟨Int.dvd_of_emod_eq_zero ha2, Int.dvd_of_emod_eq_zero hb2, rfl⟩
  · exact absurd hW' hnh.1
  · exact absurd hW' hnh.2.2.1
  · exact absurd (hW'.trans P2T_eq.symm) hnh.2.2.2.2.1
  · exact absurd hW' hnh.2.1
  · exact absurd (hW'.trans P1T_eq.symm) hnh.2.2.2.1
  · exact absurd (hW'.trans P12_eq.symm) hnh.2.2.2.2.2.1
  · exact absurd (hW'.trans P12T_eq.symm) hnh.2.2.2.2.2.2

/-- **`P₁, P₂` are independent.** -/
theorem P12_indep : ∀ n : ℕ, ∀ a b : ℤ, a.natAbs + b.natAbs ≤ n → a • P1 + b • P2 = 0 →
    a = 0 ∧ b = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a b hn h0
    obtain ⟨⟨a', rfl⟩, ⟨b', rfl⟩, -⟩ := mod2 (t := 0) (Or.inl rfl) (W := 0)
      (by rw [add_zero, add_zero, h0])
    set Y := a' • P1 + b' • P2
    have hY : Y + Y = 0 := by
      rw [← h0]; simp only [Y, mul_zsmul, two_zsmul]; abel
    rcases tors2 hY with hY0 | hYT
    · by_cases hz : a' = 0 ∧ b' = 0
      · obtain ⟨rfl, rfl⟩ := hz; simp
      · have hlt : a'.natAbs + b'.natAbs < n := by
          rw [Int.natAbs_mul, Int.natAbs_mul] at hn
          have : 0 < a'.natAbs + b'.natAbs := by
            by_contra hc; apply hz; constructor <;> omega
          simp at hn; omega
        obtain ⟨h1, h2⟩ := ih _ hlt a' b' le_rfl hY0
        exact ⟨by rw [h1]; ring, by rw [h2]; ring⟩
    · exfalso
      obtain ⟨-, -, hT⟩ := mod2 (a := a') (b := b') (t := T) (Or.inr rfl) (W := 0)
        (by rw [add_zero, show a' • P1 + b' • P2 = T from hYT, T_T])
      exact T_ne hT

end Q17

open Q17

/-- **`y² = x³ − 17x` has rank `2` over `ℚ`.** -/
theorem E17_rank : Module.rank ℤ E17.toAffine.Point = 2 := by
  apply le_antisymm
  · set N := Submodule.span ℤ ({P1, P2} : Set Pt)
    have hN : Module.rank ℤ N ≤ 2 := by
      refine (rank_span_le _).trans ?_
      refine (Cardinal.mk_insert_le).trans ?_
      rw [Cardinal.mk_singleton]; norm_num
    have hmem : ∀ R : Pt, R + R ∈ N := by
      intro R
      obtain ⟨a, b, h⟩ := E17_good R
      rw [h]
      exact N.add_mem (N.smul_mem a (Submodule.subset_span (by simp)))
        (N.smul_mem b (Submodule.subset_span (by simp)))
    have := rank_le (R := ℤ) (M := E17.toAffine.Point) (n := 2) ?_
    · simpa using this
    intro s hs
    let w : s → N := fun i => ⟨(i : Pt) + (i : Pt), hmem i⟩
    have hw : LinearIndependent ℤ w := by
      rw [linearIndependent_iff'] at hs ⊢
      intro t g hg i hi
      have h2 : ∑ j ∈ t, (2 * g j) • (j : Pt) = 0 := by
        have := congrArg Subtype.val hg
        simp only [w, Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_zero] at this
        rw [← this]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_comm, mul_zsmul, two_zsmul]
      have := hs t (fun j => 2 * g j) h2 i hi
      simp only at this
      omega
    have hc := hw.cardinal_le_rank
    have : (s.card : Cardinal) ≤ 2 := by
      rw [← Cardinal.mk_coe_finset]; exact hc.trans hN
    exact_mod_cast this
  · have hli : LinearIndependent ℤ ![P1, P2] :=
      LinearIndependent.pair_iff.mpr fun s t h => P12_indep _ s t le_rfl h
    have := hli.cardinal_le_rank
    simpa using this

/-! ## The minimal model -/

/-- `y² = x³ − 17x` over `ℤ`. -/
def W17 : WeierstrassCurve ℤ := ⟨0, 0, 0, -17, 0⟩

theorem W17_disc : W17.Δ = 314432 := by decide

theorem W17_model : IsModelOf W17 E17 := by
  refine ⟨1, ?_⟩
  rw [one_smul]
  ext <;> simp [E17, W17, WeierstrassCurve.baseChange, WeierstrassCurve.map]

lemma val_prime_le17 (p q : ℕ) [hp : Fact p.Prime] (hq : q.Prime) :
    padicValNat p q = if p = q then 1 else 0 := by
  split_ifs with h
  · subst h; exact padicValNat.self hp.out.one_lt
  · exact padicValNat.eq_zero_of_not_dvd fun hd => h ((Nat.prime_dvd_prime_iff_eq hp.out hq).mp hd)

lemma val_disc17_le (p : ℕ) [hp : Fact p.Prime] : padicValNat p 314432 ≤ 6 := by
  rw [show (314432 : ℕ) = 2 ^ 6 * 17 ^ 3 by norm_num, padicValNat.mul (by norm_num) (by norm_num),
    padicValNat.pow _ (by norm_num), padicValNat.pow _ (by norm_num),
    val_prime_le17 p 2 Nat.prime_two, val_prime_le17 p 17 (by norm_num)]
  split_ifs <;> omega

/-- **`y² = x³ − 17x` is a global minimal model of `E17`.** -/
theorem W17_minimal : IsMinimalModel W17 E17 := by
  refine ⟨W17_model, fun W' ⟨C, hC⟩ p hp => ?_⟩
  haveI : Fact p.Prime := ⟨hp⟩
  have hΔ := congrArg WeierstrassCurve.Δ hC
  rw [variableChange_Δ, Q17.E17_Δ, WeierstrassCurve.baseChange, map_Δ] at hΔ
  set u : ℚ := ((C.u⁻¹ : ℚˣ) : ℚ)
  have hu : u ≠ 0 := Units.ne_zero _
  have hD : ((W'.Δ : ℤ) : ℚ) = u ^ 12 * 314432 := by
    rw [hΔ]; simp
  have hv := congrArg (padicValRat p) hD
  rw [padicValRat.of_int, padicValRat.mul (pow_ne_zero _ hu) (by norm_num),
    padicValRat.pow hu] at hv
  have h6 : padicValRat p (314432 : ℚ) = (padicValNat p 314432 : ℤ) := by
    exact_mod_cast padicValRat.of_nat (p := p) (n := 314432)
  rw [h6] at hv
  have hle := val_disc17_le p
  have hW : padicValInt p W17.Δ = padicValNat p 314432 := by
    rw [W17_disc]; rfl
  rw [hW]
  have hu0 : 0 ≤ padicValRat p u := by
    by_contra h
    push_neg at h
    have : (0 : ℤ) ≤ (padicValInt p W'.Δ : ℤ) := Int.natCast_nonneg _
    omega
  omega

end TDLean.Millennium.BSD
