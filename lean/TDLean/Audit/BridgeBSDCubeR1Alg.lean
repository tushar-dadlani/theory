import TDLean.Audit.BridgeBSDCubeR1Trip
import TDLean.Audit.BridgeBSDCubeR1Group
import Mathlib.Tactic.NormNum.Prime

/-!
# `x³ + y³ = p`, root number `−1`: `rank E(ℚ) = 1` from the image bound and Mordell–Weil (classical)

Assembly of the 3-isogeny descent for `Ecs p : Y² = X³ − 432p²` (`p` an odd prime):

* `BridgeBSDCubeR1Low`: **`rank ≥ 1`** unconditionally for `p = 7, 13, 17, 31, 43, 53, 61, 67, 71,
  79, 89, 97` (`rank_ge_one_E<p>`);
* `BridgeBSDCubeR1Kum`: the class `κ(R) = Y + 12p√−3 ∈ K^×/K^×³` is additive (`cls_add`);
* `BridgeBSDCubeR1Trip`: trivial class means `R ∈ 3E(ℚ)` (`cls_zero_trip`, the second descent,
  uniform in `p`);
* here: **`cover3`**: if every affine point has a class `ξᵏ` and one point `S` has class `ξ`, then
  every `R` satisfies `R + kS ∈ 3E(ℚ)`, `k ∈ {0, 1, 2}`; **`rank_one_of_img`**: with Mordell–Weil
  (`AddGroup.FG`) and one point of infinite order, `rank E(ℚ) = 1`;
* **`rank_one_E17`, `rank_one_E53`, `rank_one_E71`, `rank_one_E89`** (`p ≡ 8 mod 9`, inert in
  `ℤ[ω]`): `rank = 1` from two hypotheses, `AddGroup.FG E(ℚ)` and the image bound
  `∀ R, ∃ k, Cls p (y R) k` (`Y + δ ∈ ⟨ω⟩ K^×³`). Both are standard (Mordell–Weil; unique
  factorisation in `ℤ[ω]` with `2`, `p`, `1 − ω` self-conjugate) but not formalised here.

Classical tier.
-/

namespace TDLean.Audit.BridgeBSDCubeR1Alg

open WeierstrassCurve WeierstrassCurve.Affine TDLean.Audit.BSDSMinimal
open TDLean.Audit.BridgeBSDCubeRank (Ecs)

theorem clsX_zero_of_mod {xi : KQ} {p : ℕ} {Y : ℚ} {k : ℕ} (hc : ClsX xi p Y k)
    (hk : k % 3 = 0) : ClsX xi p Y 0 := by
  obtain ⟨g, hg⟩ := hc
  obtain ⟨t, rfl⟩ : 3 ∣ k := Nat.dvd_of_mod_eq_zero hk
  exact ⟨xi ^ t * g, by rw [hg, pow_zero, one_mul, mul_pow, ← pow_mul, mul_comm t 3]⟩

/-- **The weak Mordell–Weil cover**: `|E(ℚ)/3E(ℚ)| ≤ 3`. -/
theorem cover3 {xi : KQ} {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (himg : ∀ X Y : ℚ, (Ecs p).toAffine.Nonsingular X Y → ∃ k, ClsX xi p Y k)
    {XS YS : ℚ} (hS : (Ecs p).toAffine.Nonsingular XS YS) (hSc : ClsX xi p YS 1) :
    ∀ R : PtC p, ∃ k : Fin 3, ∃ Q : PtC p,
      R + (k : ℕ) • Point.some XS YS hS = Q + Q + Q := by
  intro R
  set S := Point.some XS YS hS
  have done : ∀ (j : Fin 3) (P : PtC p), R + (j : ℕ) • S = P →
      (P = 0 ∨ ∃ X Y h, P = Point.some X Y h ∧ ∃ c, ClsX xi p Y c ∧ c % 3 = 0) →
      ∃ k : Fin 3, ∃ Q : PtC p, R + (k : ℕ) • S = Q + Q + Q := by
    rintro j P hP (h0 | ⟨X, Y, h, rfl, c, hc, hc3⟩)
    · exact ⟨j, 0, by rw [hP, h0]; simp⟩
    · obtain ⟨Q, hQ⟩ := cls_zero_trip hp hp2 h (clsX_zero_of_mod hc hc3)
      exact ⟨j, Q, by rw [hP, hQ]⟩
  have n1 : ((1 : Fin 3) : ℕ) = 1 := rfl
  have n2 : ((2 : Fin 3) : ℕ) = 2 := rfl
  cases R with
  | zero => exact ⟨0, 0, by show (0 : PtC p) + _ = _; simp⟩
  | some X0 Y0 h0 =>
    obtain ⟨k0, hk0⟩ := himg X0 Y0 h0
    by_cases c0 : k0 % 3 = 0
    · exact done 0 _ (by simp) (Or.inr ⟨X0, Y0, h0, rfl, k0, hk0, c0⟩)
    rcases hR1 : Point.some X0 Y0 h0 + S with _ | ⟨X1, Y1, h1⟩
    · exact done 1 0 (by rw [n1, one_nsmul]; exact hR1) (Or.inl rfl)
    have hk1 : ClsX xi p Y1 (k0 + 1) := cls_add hp.ne_zero hR1 hk0 hSc
    by_cases c1 : (k0 + 1) % 3 = 0
    · exact done 1 _ (by rw [n1, one_nsmul]; exact hR1) (Or.inr ⟨X1, Y1, h1, rfl, _, hk1, c1⟩)
    rcases hR2 : Point.some X1 Y1 h1 + S with _ | ⟨X2, Y2, h2⟩
    · exact done 2 0 (by rw [n2, two_nsmul, ← add_assoc, hR1]; exact hR2) (Or.inl rfl)
    have hk2 : ClsX xi p Y2 (k0 + 1 + 1) := cls_add hp.ne_zero hR2 hk1 hSc
    exact done 2 _ (by rw [n2, two_nsmul, ← add_assoc, hR1]; exact hR2)
      (Or.inr ⟨X2, Y2, h2, rfl, _, hk2, by omega⟩)

/-- **`rank E(ℚ) = 1`** from Mordell–Weil, the image bound `κ(E(ℚ)) ⊆ ⟨ξ⟩`, a point of class `ξ`
and `rank ≥ 1`. -/
theorem rank_one_of_img {xi : KQ} {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hFG : AddGroup.FG (PtC p))
    (himg : ∀ X Y : ℚ, (Ecs p).toAffine.Nonsingular X Y → ∃ k, ClsX xi p Y k)
    {XS YS : ℚ} (hS : (Ecs p).toAffine.Nonsingular XS YS) (hSc : ClsX xi p YS 1)
    (h1 : 1 ≤ Module.rank ℤ (PtC p)) : Module.rank ℤ (PtC p) = 1 :=
  rank_eq_one_of_cover3 _ (cover3 hp hp2 himg hS hSc) h1

/-! ## `p ≡ 8 (mod 9)` -/

theorem cls_om2 {p : ℕ} {Y : ℚ} {k : ℕ} (h : Cls p Y k) : ClsX (omK ^ 2) p Y (2 * k) := by
  obtain ⟨g, hg⟩ := h
  refine ⟨g, ?_⟩
  rw [hg, ← pow_mul, show 2 * (2 * k) = k + 3 * k by ring, pow_add, pow_mul, om_cube, one_pow,
    mul_one]

theorem rank_one_E17 (hFG : AddGroup.FG (PtC 17))
    (himg : ∀ X Y : ℚ, (Ecs 17).toAffine.Nonsingular X Y → ∃ k, Cls 17 Y k) :
    Module.rank ℤ (PtC 17) = 1 :=
  rank_one_of_img (xi := omK ^ 2) (by norm_num) (by norm_num) hFG
    (fun X Y h => (himg X Y h).elim fun k hk => ⟨2 * k, cls_om2 hk⟩)
    (XS := 84) (YS := 684) (nsC (by norm_num) (by norm_num))
    ⟨⟨3, -5⟩, by rw [pow_one]; ext <;> simp [kap, omK, pow_succ] <;> norm_num⟩ rank_ge_one_E17

theorem rank_one_E53 (hFG : AddGroup.FG (PtC 53))
    (himg : ∀ X Y : ℚ, (Ecs 53).toAffine.Nonsingular X Y → ∃ k, Cls 53 Y k) :
    Module.rank ℤ (PtC 53) = 1 :=
  rank_one_of_img (xi := omK ^ 2) (by norm_num) (by norm_num) hFG
    (fun X Y h => (himg X Y h).elim fun k hk => ⟨2 * k, cls_om2 hk⟩)
    (XS := 2604) (YS := 132876) (nsC (by norm_num) (by norm_num))
    ⟨⟨9, -29⟩, by rw [pow_one]; ext <;> simp [kap, omK, pow_succ] <;> norm_num⟩ rank_ge_one_E53

theorem rank_one_E71 (hFG : AddGroup.FG (PtC 71))
    (himg : ∀ X Y : ℚ, (Ecs 71).toAffine.Nonsingular X Y → ∃ k, Cls 71 Y k) :
    Module.rank ℤ (PtC 71) = 1 :=
  rank_one_of_img (xi := omK) (by norm_num) (by norm_num) hFG himg
    (XS := 516) (YS := 11628) (nsC (by norm_num) (by norm_num))
    ⟨⟨-21, -5⟩, by rw [pow_one]; ext <;> simp [kap, omK, pow_succ] <;> norm_num⟩ rank_ge_one_E71

theorem rank_one_E89 (hFG : AddGroup.FG (PtC 89))
    (himg : ∀ X Y : ℚ, (Ecs 89).toAffine.Nonsingular X Y → ∃ k, Cls 89 Y k) :
    Module.rank ℤ (PtC 89) = 1 :=
  rank_one_of_img (xi := omK) (by norm_num) (by norm_num) hFG himg
    (XS := 156) (YS := 612) (nsC (by norm_num) (by norm_num))
    ⟨⟨-9, -5⟩, by rw [pow_one]; ext <;> simp [kap, omK, pow_succ] <;> norm_num⟩ rank_ge_one_E89

end TDLean.Audit.BridgeBSDCubeR1Alg

/-- info: 'TDLean.Audit.BridgeBSDCubeR1Alg.rank_one_of_img' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDCubeR1Alg.rank_one_of_img

/-- info: 'TDLean.Audit.BridgeBSDCubeR1Alg.rank_one_E17' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDCubeR1Alg.rank_one_E17
