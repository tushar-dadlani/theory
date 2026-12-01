import TDLean.Millennium.BSD41Step
import Mathlib.Tactic.Abel

/-!
# `y² = x³ − 1681x`: `P₁ = (−9, 120)` and `P₂ = (841, 24360)` are independent (classical)

The arithmetic is choice-free on integer triples (`BSD41DescentCF6`: `tors41`, `dbl_sq41`,
`no_half41`); this file translates it to mathlib's points and does the group theory:

* `tors2`: `E(ℚ)[2] = {0, T₁, T₂, T₃}` (from `CF41.tors41`);
* `nh_ptT`: a point `±ptT Q` with `Q` not (`x`-equal to) a double of a triple is not a double;
* `pm_cls`: the classes `ε₁P₁ + ε₂P₂ + Tₖ` (`clsP`) are `±ptT (CF41.cls41 j k)`;
* `no_half`: none of the fifteen points `ε₁P₁ + ε₂P₂ + t` (`εᵢ ∈ {0, 1}`, `t ∈ {0, T₁, T₂, T₃}`,
  not all trivial) is a double (`CF41.no_half41`);
* `mod2`: `aP₁ + bP₂ + t` is a double only for `a, b` even and `t = 0`;
* **`P12_indep`**: `aP₁ + bP₂ = 0 ⇒ a = b = 0` (infinite descent on `|a| + |b|`).

Classical tier (mathlib's `ℚ` and point group).
-/

namespace TDLean.Millennium.BSD.Q41

open WeierstrassCurve WeierstrassCurve.Affine
open CF800 (Tr800 XE800)
open CF41 (OnC41 Red41 dbl41 tPt41 trT41 cls41)

/-- `E(ℚ)[2] = {0, T₁, T₂, T₃}`. -/
theorem tors2 {Y : Pt} (h : Y + Y = 0) : Y = 0 ∨ Y = T1 ∨ Y = T2 ∨ Y = T3 := by
  rcases Y with _ | ⟨x, y, hY⟩
  · exact Or.inl rfl
  · right
    have hy := (two_tors_iff hY).mp h
    obtain ⟨t, ht, e⟩ := exists_red hY
    have hb : t.b = 0 := by
      have hd : (t.d : ℚ) ≠ 0 := by exact_mod_cast ht.1.2
      have : yT t = 0 := by
        simp only [ptT, Point.some.injEq] at e; rw [← e.2, hy]
      simp only [yT] at this
      exact_mod_cast (div_eq_zero_iff.mp this).resolve_right (pow_ne_zero 3 hd)
    rw [e]
    rcases CF41.tors41 ht hb with rfl | rfl | rfl
    · left; exact ptT_tPt (k := 1) (by decide) (by decide)
    · right; left; exact ptT_tPt (k := 2) (by decide) (by decide)
    · right; right; exact ptT_tPt (k := 3) (by decide) (by decide)

/-- **`±ptT Q` is not a double** when `Q` is not `x`-equal to the double of a triple. -/
theorem nh_ptT {Q : Tr800} (hQ : OnC41 Q)
    (hn : ∀ R : Tr800, OnC41 R → R.b ≠ 0 → ¬ XE800 Q (dbl41 R)) {C : Pt} (hC : PM C (ptT Q hQ))
    (W : Pt) : W + W ≠ C := by
  intro hW
  have hne : ∀ D : Pt, PM D (ptT Q hQ) → D ≠ 0 := by
    intro D hD h0
    rcases hD with hD | hD
    · rw [h0] at hD; exact Point.some_ne_zero _ hD.symm
    · rw [h0] at hD; exact Point.some_ne_zero _ (neg_eq_zero.mp hD.symm)
  rcases W with _ | ⟨x, y, h⟩
  · exact hne C hC (by rw [← hW]; rfl)
  · by_cases hy : y = 0
    · subst hy; exact hne C hC (by rw [← hW]; exact tors_of_y0 h)
    obtain ⟨R, hR, e⟩ := exists_red h
    have hb : R.b ≠ 0 := by
      intro hb0; apply hy
      simp only [ptT, Point.some.injEq] at e; rw [e.2]; simp only [yT, hb0, Int.cast_zero, zero_div]
    rw [e] at hW
    have p := pt_dbl hR.1 hb
    rw [hW] at p
    exact hn R hR.1 hb (CF800.xe_symm800 (xe_of_pm _ _ (pm_trans (pm_symm p) hC)))

/-- The class `ε₁P₁ + ε₂P₂ + Tₖ` (`j = 0, 1, 2, 3`: `0, P₁, P₂, P₁ + P₂`). -/
noncomputable def clsP : ℕ → ℕ → Pt
  | 0, k => Tk k
  | 1, k => P1 + Tk k
  | 2, k => P2 + Tk k
  | _, k => P1 + P2 + Tk k

theorem onc_cls {j k : ℕ} (hk : k < 4) : OnC41 (cls41 j k) := by
  match j with
  | 0 => exact CF41.onc_tPt41 k
  | 1 => exact (CF41.onc_tr41 CF41.gens41.1.1.1 CF41.gens41.1.2 hk).1
  | 2 => exact (CF41.onc_tr41 CF41.gens41.2.1.1.1 CF41.gens41.2.1.2 hk).1
  | j + 3 => exact (CF41.onc_tr41 CF41.gens41.2.2.2.1.1 CF41.gens41.2.2.2.1.2 hk).1

/-- **The classes as triples.** -/
theorem pm_cls {j k : ℕ} (hj : j < 4) (hk : k < 4) (h0 : j ≠ 0 ∨ k ≠ 0) :
    PM (clsP j k) (ptT (cls41 j k) (onc_cls hk)) := by
  rcases CF41.lt4_41 hj with rfl | rfl | rfl | rfl
  · have hk0 : k ≠ 0 := h0.resolve_left (by decide)
    exact Or.inl (ptT_tPt hk hk0).symm
  · have := pt_tr CF41.gens41.1.1.1 CF41.gens41.1.2 hk
    rw [ptT_P1] at this; exact this
  · have := pt_tr CF41.gens41.2.1.1.1 CF41.gens41.2.1.2 hk
    rw [ptT_P2] at this; exact this
  · exact pm_trans (pm_add_tors pm_P12 Tk_tors)
      (pt_tr CF41.gens41.2.2.2.1.1 CF41.gens41.2.2.2.1.2 hk)

theorem nh_cls {j k : ℕ} (hj : j < 4) (hk : k < 4) (h0 : j ≠ 0 ∨ k ≠ 0) (W : Pt) :
    W + W ≠ clsP j k :=
  nh_ptT (onc_cls hk) (fun _ hR hb => CF41.no_half41 hj hk hR hb) (pm_cls hj hk h0) W

/-- **The fifteen nonzero classes `ε₁P₁ + ε₂P₂ + t` are not doubles.** -/
theorem no_half (W : Pt) :
    W + W ≠ T1 ∧ W + W ≠ T2 ∧ W + W ≠ T3 ∧
    W + W ≠ P1 ∧ W + W ≠ P1 + T1 ∧ W + W ≠ P1 + T2 ∧ W + W ≠ P1 + T3 ∧
    W + W ≠ P2 ∧ W + W ≠ P2 + T1 ∧ W + W ≠ P2 + T2 ∧ W + W ≠ P2 + T3 ∧
    W + W ≠ P1 + P2 ∧ W + W ≠ P1 + P2 + T1 ∧ W + W ≠ P1 + P2 + T2 ∧ W + W ≠ P1 + P2 + T3 := by
  have n : ∀ j k : ℕ, j < 4 → k < 4 → j ≠ 0 ∨ k ≠ 0 → W + W ≠ clsP j k :=
    fun j k hj hk h0 => nh_cls hj hk h0 W
  have z : ∀ X : Pt, X + Tk 0 = X := fun X => add_zero X
  refine ⟨n 0 1 (by decide) (by decide) (by decide), n 0 2 (by decide) (by decide) (by decide),
    n 0 3 (by decide) (by decide) (by decide), ?_,
    n 1 1 (by decide) (by decide) (by decide), n 1 2 (by decide) (by decide) (by decide),
    n 1 3 (by decide) (by decide) (by decide), ?_,
    n 2 1 (by decide) (by decide) (by decide), n 2 2 (by decide) (by decide) (by decide),
    n 2 3 (by decide) (by decide) (by decide), ?_,
    n 3 1 (by decide) (by decide) (by decide), n 3 2 (by decide) (by decide) (by decide),
    n 3 3 (by decide) (by decide) (by decide)⟩
  · have := n 1 0 (by decide) (by decide) (by decide)
    rwa [show clsP 1 0 = P1 from z P1] at this
  · have := n 2 0 (by decide) (by decide) (by decide)
    rwa [show clsP 2 0 = P2 from z P2] at this
  · have := n 3 0 (by decide) (by decide) (by decide)
    rwa [show clsP 3 0 = P1 + P2 from z (P1 + P2)] at this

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
