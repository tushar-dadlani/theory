import TDLean.Millennium.BSDp1Descent
import TDLean.Audit.BridgeBSDpRank

/-!
# Bridge: `y² = x³ − p²x` has rank `0` over `ℚ` for every prime `p ≡ 1 (mod 8)` with `Zhao p` (classical)

`Zhao p` is `(−4)^{(p−1)/8} ≢ 1 (mod p)`, equivalently `p ≠ x² + 32y²` (Barrucand–Cohn 1969; see
`docs/rank0_p1mod8_scoping.md`). The choice-free `P1.curve_pointsP1` (Genocchi's descent plus the
second descent `P1.killA/B/C`) gives, for mathlib's `Ep p : y² = x³ − p²x` over `ℚ`:

* `Ep1_affine`: every affine rational point is `(0, 0)`, `(p, 0)` or `(−p, 0)`;
* `Ep1_two_torsion`: `P + P = 0` for every rational point;
* **`Ep1_rank`**: `Module.rank ℤ (Ep p)(ℚ) = 0` (`p` is not a congruent number);
* **`rank_Ep1`**: `∃ W, IsMinimalModel W (Ep p) ∧ Module.rank ℤ (Ep p)(ℚ) = 0`, with the minimal
  model `CF.Wp p` (`BridgeBSDpRank.Wp_minimal`);
* `rank_Ep17`: the instance `p = 17`.

Mirrors `BridgeBSDpRank` (`p ≡ 3 mod 8`). Classical tier.
-/

namespace TDLean.Audit.BridgeBSDp1Rank

open WeierstrassCurve WeierstrassCurve.Affine TDLean.Millennium.BSD
open TDLean.Audit.BridgeBSDpRank
open TDLean.Factor.EuclidLoop (IsPrime)

theorem Ep1_affine {p : ℕ} (hp : IsPrime p) (h8 : p % 8 = 1) (hQ : P1.Zhao p) {x y : ℚ}
    (h : (Ep p).toAffine.Equation x y) :
    y = 0 ∧ (x = 0 ∨ x = p ∨ x = -(p : ℚ)) := by
  rw [Affine.equation_iff] at h
  simp only [Ep] at h
  have hy2 : y ^ 2 = x ^ 3 - (p : ℚ) ^ 2 * x := by linear_combination h
  set X : ℤ := x.num * y.den
  set Y : ℤ := y.num * x.den
  set Z : ℤ := x.den * y.den
  have hZ0 : (Z : ℚ) ≠ 0 := by simp [Z]
  have hZ : Z ≠ 0 := by exact_mod_cast hZ0
  have hX : (X : ℚ) = x * Z := by
    simp only [X, Z]; push_cast; rw [← Rat.mul_den_eq_num x]; ring
  have hY : (Y : ℚ) = y * Z := by
    simp only [Y, Z]; push_cast; rw [← Rat.mul_den_eq_num y]; ring
  have heq : Y ^ 2 * Z = X ^ 3 - (p : ℤ) ^ 2 * X * Z ^ 2 := by
    have : ((Y ^ 2 * Z : ℤ) : ℚ) = ((X ^ 3 - (p : ℤ) ^ 2 * X * Z ^ 2 : ℤ) : ℚ) := by
      push_cast; rw [hX, hY]; linear_combination (Z : ℚ) ^ 3 * hy2
    exact_mod_cast this
  obtain ⟨hY0, hXc⟩ := P1.curve_pointsP1 hp h8 hQ X Y Z hZ heq
  have hxZ : x = X / Z := by rw [hX]; field_simp
  refine ⟨?_, ?_⟩
  · have : (Y : ℚ) = 0 := by rw [hY0]; simp
    rw [hY] at this
    exact (mul_eq_zero.mp this).resolve_right hZ0
  · rcases hXc with h0 | h0 | h0
    · left; rw [hxZ, h0]; simp
    · right; left; rw [hxZ, h0]; push_cast; field_simp
    · right; right; rw [hxZ, h0]; push_cast; field_simp

/-- Every rational point of `y² = x³ − p²x` is `2`-torsion (`p ≡ 1 mod 8` prime, `Zhao p`). -/
theorem Ep1_two_torsion {p : ℕ} (hp : IsPrime p) (h8 : p % 8 = 1) (hQ : P1.Zhao p)
    (P : (Ep p).toAffine.Point) : P + P = 0 := by
  cases P with
  | zero => rfl
  | some x y h =>
    have hy := (Ep1_affine hp h8 hQ h.1).1
    have hneg : -(Point.some x y h) = Point.some x y h := by
      rw [Point.neg_some]
      congr 1
      simp [Affine.negY, Ep, hy]
    calc Point.some x y h + Point.some x y h = Point.some x y h + -(Point.some x y h) := by
          rw [hneg]
      _ = 0 := add_neg_cancel _

/-- **`y² = x³ − p²x` has rank `0` over `ℚ` for every prime `p ≡ 1 (mod 8)` with
`(−4)^{(p−1)/8} ≢ 1 (mod p)`** (i.e. `p ≠ x² + 32y²`). -/
theorem Ep1_rank {p : ℕ} (hp : IsPrime p) (h8 : p % 8 = 1) (hQ : P1.Zhao p) :
    Module.rank ℤ (Ep p).toAffine.Point = 0 :=
  rank_eq_zero_iff.mpr fun P => ⟨2, by decide, by rw [two_smul]; exact Ep1_two_torsion hp h8 hQ P⟩

/-- **Rank `0` for `y² = x³ − p²x`, `p ≡ 1 (mod 8)` prime with `Zhao p`**, in the form of
`rank_Ep`: a global minimal model exists and `rank E(ℚ) = 0`. -/
theorem rank_Ep1 {p : ℕ} (hp : IsPrime p) (h8 : p % 8 = 1) (hQ : P1.Zhao p) :
    ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (Ep p) ∧
      Module.rank ℤ (Ep p).toAffine.Point = 0 :=
  ⟨CF.Wp p, Wp_minimal hp (by omega), Ep1_rank hp h8 hQ⟩

/-- `y² = x³ − 289x` (`p = 17`) has rank `0`. -/
theorem rank_Ep17 : ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (Ep 17) ∧
    Module.rank ℤ (Ep 17).toAffine.Point = 0 :=
  rank_Ep1 P1.isPrime17 (by decide) P1.zhao_17

/-- info: 'TDLean.Millennium.BSD.P1.curve_pointsP1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms P1.curve_pointsP1

/-- info: 'TDLean.Millennium.BSD.P1.triP1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms P1.triP1

/-- info: 'TDLean.Millennium.BSD.P1.killA' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms P1.killA

/-- info: 'TDLean.Millennium.BSD.P1.killB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms P1.killB

/-- info: 'TDLean.Millennium.BSD.P1.killC' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms P1.killC

/-- info: 'TDLean.Millennium.BSD.P1.zhao_leg_i' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms P1.zhao_leg_i

/-- info: 'TDLean.Millennium.BSD.P1.zhao_leg_2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms P1.zhao_leg_2

/-- info: 'TDLean.Millennium.BSD.P1.leg_dvd_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms P1.leg_dvd_one

/-- info: 'TDLean.Millennium.BSD.P1.curve_points17' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms P1.curve_points17

/-- info: 'TDLean.Audit.BridgeBSDp1Rank.rank_Ep1' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rank_Ep1

/-- info: 'TDLean.Audit.BridgeBSDp1Rank.rank_Ep17' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rank_Ep17

end TDLean.Audit.BridgeBSDp1Rank
