import TDLean.Millennium.BSD41Curve
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.Abel

/-!
# `y² = x³ − 1681x`: `P₁ = (−9, 120)` and `P₂ = (841, 24360)` are independent (classical)

* `tors2`: `E(ℚ)[2] = {0, T₁, T₂, T₃}`;
* `dbl_sq`: the `x`-coordinate of a double satisfies `x = r²`, `x − 41 = s²` in `ℚ`;
* `no_half`: none of the fifteen points `ε₁P₁ + ε₂P₂ + t` (`εᵢ ∈ {0, 1}`, `t ∈ {0, T₁, T₂, T₃}`,
  not all trivial) is a double (in each case `x < 0`, or `x` or `x − 41` is not a rational square);
* `mod2`: `aP₁ + bP₂ + t` is a double only for `a, b` even and `t = 0`;
* **`P12_indep`**: `aP₁ + bP₂ = 0 ⇒ a = b = 0` (infinite descent on `|a| + |b|`).

Classical tier (mathlib's `ℚ` and point group).
-/

namespace TDLean.Millennium.BSD.Q41

open WeierstrassCurve WeierstrassCurve.Affine

/-- `E(ℚ)[2] = {0, T₁, T₂, T₃}`. -/
theorem tors2 {Y : Pt} (h : Y + Y = 0) : Y = 0 ∨ Y = T1 ∨ Y = T2 ∨ Y = T3 := by
  rcases Y with _ | ⟨x, y, hY⟩
  · exact Or.inl rfl
  · right
    have hy := (two_tors_iff hY).mp h
    subst hy
    have e := eqn_of_ns hY
    have : x * ((x - 41) * (x + 41)) = 0 := by linear_combination -e
    rcases mul_eq_zero.mp this with h0 | h0
    · left; simp only [T1, mk]; exact some_eq _ _ h0 rfl
    · rcases mul_eq_zero.mp h0 with h0 | h0
      · right; left; simp only [T2, mk]; exact some_eq _ _ (by linear_combination h0) rfl
      · right; right; simp only [T3, mk]; exact some_eq _ _ (by linear_combination h0) rfl

/-- **The `x`-coordinate of a double**: `x = r²`, `x − 41 = s²`. -/
theorem dbl_sq {x₀ y₀ : ℚ} {h₀ : E41.toAffine.Nonsingular x₀ y₀} {W : Pt}
    (hW : W + W = Point.some x₀ y₀ h₀) : ∃ r s : ℚ, x₀ = r ^ 2 ∧ x₀ - 41 = s ^ 2 := by
  rcases W with _ | ⟨x, y, h⟩
  · change (0 : Pt) + 0 = _ at hW
    rw [zero_add] at hW; exact absurd hW.symm (Point.some_ne_zero _)
  · by_cases hy : y = 0
    · subst hy; rw [tors_of_y0] at hW; exact absurd hW.symm (Point.some_ne_zero _)
    obtain ⟨y₃, h₃, e⟩ := dbl_x h hy
    rw [e] at hW
    simp only [Point.some.injEq] at hW
    rw [← hW.1]
    have e1 := eqn_of_ns h
    have hd : x ^ 3 - 1681 * x ≠ 0 := by rw [← e1]; exact pow_ne_zero 2 hy
    refine ⟨(x ^ 2 + 1681) / (2 * y), (x ^ 2 - 82 * x - 1681) / (2 * y), ?_, ?_⟩
    · rw [div_pow, mul_pow, e1]; ring
    · have h4 : (4 : ℚ) * (x ^ 3 - 1681 * x) ≠ 0 := mul_ne_zero (by norm_num) hd
      have h4' : (2 : ℚ) ^ 2 * (x ^ 3 - 1681 * x) ≠ 0 := mul_ne_zero (by norm_num) hd
      rw [div_pow, mul_pow, e1, eq_div_iff h4', sub_mul, div_mul_eq_mul_div,
        show (2 : ℚ) ^ 2 = 4 by norm_num, mul_div_assoc, div_self h4, mul_one]
      ring

theorem nh_some {x y : ℚ} {h : E41.toAffine.Nonsingular x y}
    (hn : ¬ IsSquare x ∨ ¬ IsSquare (x - 41)) (W : Pt) : W + W ≠ Point.some x y h := by
  intro hW
  obtain ⟨r, s, h1, h2⟩ := dbl_sq hW
  rcases hn with hn | hn
  · exact hn ⟨r, by rw [h1]; ring⟩
  · exact hn ⟨s, by rw [h2]; ring⟩

theorem nh_pm {Q : Pt} {x y : ℚ} {h : E41.toAffine.Nonsingular x y} (hQ : PM Q (Point.some x y h))
    (hn : ¬ IsSquare x ∨ ¬ IsSquare (x - 41)) (W : Pt) : W + W ≠ Q := by
  rcases hQ with rfl | rfl
  · exact nh_some hn W
  · intro hW
    apply nh_some hn (-W)
    rw [← neg_add, hW, neg_neg]

/-- `x(P₁ + P₂) = −135424/7225`. -/
theorem P1P2_x : ∃ y h, P1 + P2 = Point.some (-135424 / 7225) y h := by
  simp only [P1, P2, mk]
  obtain ⟨y₃, h₃, e⟩ := add_x (ns (x := -9) (y := 120) (by norm_num))
    (ns (x := 841) (y := 24360) (by norm_num)) (by norm_num)
  rw [e]
  obtain ⟨h', e'⟩ := some_congr h₃ (x' := -135424 / 7225) (by norm_num) rfl
  exact ⟨_, h', e'⟩

theorem pm_T1 {x y : ℚ} (h : E41.toAffine.Nonsingular x y) (hx : x ≠ 0) {x' : ℚ}
    (e : -1681 / x = x') : ∃ y' h', Point.some x y h + T1 = Point.some x' y' h' := by
  obtain ⟨y', h', e'⟩ := addT1 h hx
  subst e; exact ⟨y', h', e'⟩

theorem pm_T2 {x y : ℚ} (h : E41.toAffine.Nonsingular x y) (hx : x ≠ 41) {x' : ℚ}
    (e : 41 * (x + 41) / (x - 41) = x') : ∃ y' h', Point.some x y h + T2 = Point.some x' y' h' := by
  obtain ⟨y', h', e'⟩ := addT2 h hx
  subst e; exact ⟨y', h', e'⟩

theorem pm_T3 {x y : ℚ} (h : E41.toAffine.Nonsingular x y) (hx : x ≠ -41) {x' : ℚ}
    (e : -41 * (x - 41) / (x + 41) = x') :
    ∃ y' h', Point.some x y h + T3 = Point.some x' y' h' := by
  obtain ⟨y', h', e'⟩ := addT3 h hx
  subst e; exact ⟨y', h', e'⟩

theorem nh_eq {Q : Pt} {x y : ℚ} {h : E41.toAffine.Nonsingular x y} (hQ : Q = Point.some x y h)
    (hn : ¬ IsSquare x ∨ ¬ IsSquare (x - 41)) (W : Pt) : W + W ≠ Q := by
  rw [hQ]; exact nh_some hn W

/-- **The fifteen nonzero classes `ε₁P₁ + ε₂P₂ + t` are not doubles.** -/
theorem no_half (W : Pt) :
    W + W ≠ T1 ∧ W + W ≠ T2 ∧ W + W ≠ T3 ∧
    W + W ≠ P1 ∧ W + W ≠ P1 + T1 ∧ W + W ≠ P1 + T2 ∧ W + W ≠ P1 + T3 ∧
    W + W ≠ P2 ∧ W + W ≠ P2 + T1 ∧ W + W ≠ P2 + T2 ∧ W + W ≠ P2 + T3 ∧
    W + W ≠ P1 + P2 ∧ W + W ≠ P1 + P2 + T1 ∧ W + W ≠ P1 + P2 + T2 ∧ W + W ≠ P1 + P2 + T3 := by
  have hP1 : P1 = Point.some (-9) 120 (ns (by norm_num)) := rfl
  have hP2 : P2 = Point.some 841 24360 (ns (by norm_num)) := rfl
  obtain ⟨y12, h12, e12⟩ := P1P2_x
  refine ⟨nh_eq rfl (by right; norm_num) W, nh_eq rfl (by left; norm_num) W,
    nh_eq rfl (by left; norm_num) W, nh_eq rfl (by left; norm_num) W, ?_, ?_, ?_,
    nh_eq rfl (by right; norm_num) W, ?_, ?_, ?_, nh_eq e12 (by left; norm_num) W, ?_, ?_, ?_⟩
  · obtain ⟨y', h', e'⟩ := pm_T1 (ns (x := -9) (y := 120) (by norm_num)) (by norm_num)
      (x' := 1681 / 9) (by norm_num)
    rw [hP1]; exact nh_eq e' (by right; norm_num) W
  · obtain ⟨y', h', e'⟩ := pm_T2 (ns (x := -9) (y := 120) (by norm_num)) (by norm_num)
      (x' := -656 / 25) (by norm_num)
    rw [hP1]; exact nh_eq e' (by left; norm_num) W
  · obtain ⟨y', h', e'⟩ := pm_T3 (ns (x := -9) (y := 120) (by norm_num)) (by norm_num)
      (x' := 1025 / 16) (by norm_num)
    rw [hP1]; exact nh_eq e' (by left; norm_num) W
  · obtain ⟨y', h', e'⟩ := pm_T1 (ns (x := 841) (y := 24360) (by norm_num)) (by norm_num)
      (x' := -1681 / 841) (by norm_num)
    rw [hP2]; exact nh_eq e' (by left; norm_num) W
  · obtain ⟨y', h', e'⟩ := pm_T2 (ns (x := 841) (y := 24360) (by norm_num)) (by norm_num)
      (x' := 18081 / 400) (by norm_num)
    rw [hP2]; exact nh_eq e' (by left; norm_num) W
  · obtain ⟨y', h', e'⟩ := pm_T3 (ns (x := 841) (y := 24360) (by norm_num)) (by norm_num)
      (x' := -32800 / 882) (by norm_num)
    rw [hP2]; exact nh_eq e' (by left; norm_num) W
  · obtain ⟨y', h', e'⟩ := pm_T1 h12 (by norm_num) (x' := 12145225 / 135424) (by norm_num)
    rw [e12]; exact nh_eq e' (by right; norm_num) W
  · obtain ⟨y', h', e'⟩ := pm_T2 h12 (by norm_num) (x' := -6592841 / 431649) (by norm_num)
    rw [e12]; exact nh_eq e' (by left; norm_num) W
  · obtain ⟨y', h', e'⟩ := pm_T3 h12 (by norm_num) (x' := 17697609 / 160801) (by norm_num)
    rw [e12]; exact nh_eq e' (by left; norm_num) W

theorem T1_ne : T1 ≠ 0 := by simp [T1, mk]
theorem T2_ne : T2 ≠ 0 := by simp [T2, mk]
theorem T3_ne : T3 ≠ 0 := by simp [T3, mk]

/-- **The classes mod `2E(ℚ)`**: `aP₁ + bP₂ + t` (`t ∈ E[2]`) is a double only for `a, b` even,
`t = 0`. -/
theorem mod2 {a b : ℤ} {t : Pt} (ht : t = 0 ∨ t = T1 ∨ t = T2 ∨ t = T3) {W : Pt}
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
    simp only [zero_zsmul, one_zsmul, zero_add, add_zero] at hW' <;>
    rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨Int.dvd_of_emod_eq_zero ha2, Int.dvd_of_emod_eq_zero hb2, rfl⟩
  · exact absurd hW' hnh.1
  · exact absurd hW' hnh.2.1
  · exact absurd hW' hnh.2.2.1
  · exact absurd hW' hnh.2.2.2.2.2.2.2.1
  · exact absurd hW' hnh.2.2.2.2.2.2.2.2.1
  · exact absurd hW' hnh.2.2.2.2.2.2.2.2.2.1
  · exact absurd hW' hnh.2.2.2.2.2.2.2.2.2.2.1
  · exact absurd hW' hnh.2.2.2.1
  · exact absurd hW' hnh.2.2.2.2.1
  · exact absurd hW' hnh.2.2.2.2.2.1
  · exact absurd hW' hnh.2.2.2.2.2.2.1
  · exact absurd hW' hnh.2.2.2.2.2.2.2.2.2.2.2.1
  · exact absurd hW' hnh.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact absurd hW' hnh.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact absurd hW' hnh.2.2.2.2.2.2.2.2.2.2.2.2.2.2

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
    have fin : ∀ T : Pt, T + T = 0 → T ≠ 0 → (T = T1 ∨ T = T2 ∨ T = T3) → Y = T → False := by
      intro T hTT hT0 hT hYT
      obtain ⟨-, -, hT'⟩ := mod2 (a := a') (b := b') (t := T) (Or.inr hT) (W := 0)
        (by rw [add_zero, show a' • P1 + b' • P2 = T from hYT, hTT])
      exact hT0 hT'
    rcases tors2 hY with hY0 | hYT | hYT | hYT
    · by_cases hz : a' = 0 ∧ b' = 0
      · obtain ⟨rfl, rfl⟩ := hz; simp
      · have hlt : a'.natAbs + b'.natAbs < n := by
          rw [Int.natAbs_mul, Int.natAbs_mul] at hn
          have : 0 < a'.natAbs + b'.natAbs := by
            by_contra hc; apply hz; constructor <;> omega
          simp at hn; omega
        obtain ⟨h1, h2⟩ := ih _ hlt a' b' le_rfl hY0
        exact ⟨by rw [h1]; ring, by rw [h2]; ring⟩
    · exact (fin T1 T1_T1 T1_ne (Or.inl rfl) hYT).elim
    · exact (fin T2 T2_T2 T2_ne (Or.inr (Or.inl rfl)) hYT).elim
    · exact (fin T3 T3_T3 T3_ne (Or.inr (Or.inr rfl)) hYT).elim

end TDLean.Millennium.BSD.Q41
