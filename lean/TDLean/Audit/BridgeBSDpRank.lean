import TDLean.Millennium.BSDpGenocchi
import TDLean.Millennium.BSDpCoeff
import TDLean.Millennium.BSD
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Bridge: `y² = x³ − p²x` has rank `0` over `ℚ` for every prime `p ≡ 3 (mod 8)` (classical)

The choice-free `CF.curve_pointsP` (Genocchi: integer projective points of `Y²Z = X³ − p²XZ²`)
gives, for mathlib's curve `Ep p : y² = x³ − p²x` over `ℚ` and every prime `p ≡ 3 (mod 8)`:

* `Ep_affine`: every affine rational point is `(0, 0)`, `(p, 0)` or `(−p, 0)`;
* `Ep_two_torsion`: `P + P = 0` for every rational point;
* **`Ep_rank`**: `Module.rank ℤ (Ep p)(ℚ) = 0` (`p` is not a congruent number);
* **`Wp_minimal`**: `CF.Wp p : y² = x³ − p²x` over `ℤ` (`Δ = 2⁶ p⁶`) is a global minimal model of
  `Ep p` (every valuation of `Δ` is at most `6 < 12`; for any odd prime `p`);
* **`rank_Ep`**: `∃ W, IsMinimalModel W (Ep p) ∧ Module.rank ℤ (Ep p)(ℚ) = 0`, the rank statement
  in the form used for `E32` (`BSD_E32`).

Classical tier (mathlib's `ℚ`, point group, `Module.rank`, `padicValRat`).
-/

namespace TDLean.Audit.BridgeBSDpRank

open WeierstrassCurve WeierstrassCurve.Affine TDLean.Millennium.BSD
open TDLean.Factor.EuclidLoop (IsPrime)

/-- `y² = x³ − p²x` over `ℚ`. -/
def Ep (p : ℕ) : WeierstrassCurve ℚ := ⟨0, 0, 0, -((p : ℚ) * p), 0⟩

theorem Ep_affine {p : ℕ} (hp : IsPrime p) (h8 : p % 8 = 3) {x y : ℚ}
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
  obtain ⟨hY0, hXc⟩ := CF.curve_pointsP hp h8 X Y Z hZ heq
  have hxZ : x = X / Z := by rw [hX]; field_simp
  refine ⟨?_, ?_⟩
  · have : (Y : ℚ) = 0 := by rw [hY0]; simp
    rw [hY] at this
    exact (mul_eq_zero.mp this).resolve_right hZ0
  · rcases hXc with h0 | h0 | h0
    · left; rw [hxZ, h0]; simp
    · right; left; rw [hxZ, h0]; push_cast; field_simp
    · right; right; rw [hxZ, h0]; push_cast; field_simp

/-- Every rational point of `y² = x³ − p²x` is `2`-torsion (`p ≡ 3 mod 8` prime). -/
theorem Ep_two_torsion {p : ℕ} (hp : IsPrime p) (h8 : p % 8 = 3) (P : (Ep p).toAffine.Point) :
    P + P = 0 := by
  cases P with
  | zero => rfl
  | some x y h =>
    have hy := (Ep_affine hp h8 h.1).1
    have hneg : -(Point.some x y h) = Point.some x y h := by
      rw [Point.neg_some]
      congr 1
      simp [Affine.negY, Ep, hy]
    calc Point.some x y h + Point.some x y h = Point.some x y h + -(Point.some x y h) := by
          rw [hneg]
      _ = 0 := add_neg_cancel _

/-- **`y² = x³ − p²x` has rank `0` over `ℚ` for every prime `p ≡ 3 (mod 8)`.** -/
theorem Ep_rank {p : ℕ} (hp : IsPrime p) (h8 : p % 8 = 3) :
    Module.rank ℤ (Ep p).toAffine.Point = 0 :=
  rank_eq_zero_iff.mpr fun P => ⟨2, by decide, by rw [two_smul]; exact Ep_two_torsion hp h8 P⟩

/-! ## The minimal model -/

theorem Ep_disc (p : ℕ) : (Ep p).Δ = 2 ^ 6 * (p : ℚ) ^ 6 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈, Ep]
  ring

theorem Wp_model (p : ℕ) : IsModelOf (CF.Wp p) (Ep p) := by
  refine ⟨1, ?_⟩
  rw [one_smul]
  ext <;> simp [Ep, CF.Wp, WeierstrassCurve.baseChange, WeierstrassCurve.map]

theorem isPrime_nat {p : ℕ} (hp : IsPrime p) : p.Prime := Nat.prime_def.mpr hp

lemma val_prime_leP (q r : ℕ) [hq : Fact q.Prime] (hr : r.Prime) :
    padicValNat q r = if q = r then 1 else 0 := by
  split_ifs with h
  · subst h; exact padicValNat.self hq.out.one_lt
  · exact padicValNat.eq_zero_of_not_dvd fun hd => h ((Nat.prime_dvd_prime_iff_eq hq.out hr).mp hd)

lemma val_disc_leP {p : ℕ} (hp : p.Prime) (hodd : p ≠ 2) (q : ℕ) [Fact q.Prime] :
    padicValNat q (2 ^ 6 * p ^ 6) ≤ 6 := by
  rw [padicValNat.mul (by positivity) (pow_ne_zero _ hp.ne_zero),
    padicValNat.pow _ (by norm_num), padicValNat.pow _ hp.ne_zero,
    val_prime_leP q 2 Nat.prime_two, val_prime_leP q p hp]
  split_ifs with h1 h2 <;> omega

/-- **`y² = x³ − p²x` is a global minimal model of `Ep p`** for every odd prime `p`. -/
theorem Wp_minimal {p : ℕ} (hp : IsPrime p) (hodd : p % 2 = 1) :
    IsMinimalModel (CF.Wp p) (Ep p) := by
  have hpP := isPrime_nat hp
  have hp2 : p ≠ 2 := by omega
  refine ⟨Wp_model p, fun W' ⟨C, hC⟩ q hq => ?_⟩
  haveI : Fact q.Prime := ⟨hq⟩
  have hΔ := congrArg WeierstrassCurve.Δ hC
  rw [variableChange_Δ, Ep_disc, WeierstrassCurve.baseChange, map_Δ] at hΔ
  set u : ℚ := ((C.u⁻¹ : ℚˣ) : ℚ)
  have hu : u ≠ 0 := Units.ne_zero _
  have hD : ((W'.Δ : ℤ) : ℚ) = u ^ 12 * ((2 ^ 6 * p ^ 6 : ℕ) : ℚ) := by
    rw [show ((W'.Δ : ℤ) : ℚ) = algebraMap ℤ ℚ W'.Δ from (eq_intCast _ _).symm, ← hΔ]
    push_cast; ring
  have hN : (2 ^ 6 * p ^ 6 : ℕ) ≠ 0 := Nat.mul_ne_zero (by norm_num) (pow_ne_zero _ hpP.ne_zero)
  have hv := congrArg (padicValRat q) hD
  rw [padicValRat.of_int, padicValRat.mul (pow_ne_zero _ hu) (by exact_mod_cast hN),
    padicValRat.pow hu, padicValRat.of_nat] at hv
  have hle := val_disc_leP hpP hp2 q
  have hW : padicValInt q (CF.Wp p).Δ = padicValNat q (2 ^ 6 * p ^ 6) := by
    rw [CF.Wp_disc, show (2 : ℤ) ^ 6 * (p : ℤ) ^ 6 = ((2 ^ 6 * p ^ 6 : ℕ) : ℤ) by push_cast; rfl,
      padicValInt.of_nat]
  rw [hW]
  have hu0 : 0 ≤ padicValRat q u := by
    by_contra h
    push_neg at h
    have : (0 : ℤ) ≤ (padicValInt q W'.Δ : ℤ) := Int.natCast_nonneg _
    omega
  omega

/-- **Rank `0` for `y² = x³ − p²x`, `p ≡ 3 (mod 8)` prime**, in the form of `BSD_E32`: a global
minimal model exists and `rank E(ℚ) = 0`. -/
theorem rank_Ep {p : ℕ} (hp : IsPrime p) (h8 : p % 8 = 3) :
    ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (Ep p) ∧
      Module.rank ℤ (Ep p).toAffine.Point = 0 :=
  ⟨CF.Wp p, Wp_minimal hp (by omega), Ep_rank hp h8⟩

/-- The same over `(CF.Wp p).baseChange ℚ`, mathlib's base change of the integral model. -/
theorem rank_Wp {p : ℕ} (hp : IsPrime p) (h8 : p % 8 = 3) :
    Module.rank ℤ ((CF.Wp p).baseChange ℚ).toAffine.Point = 0 := by
  have : (CF.Wp p).baseChange ℚ = Ep p := by
    ext <;> simp [Ep, CF.Wp, WeierstrassCurve.baseChange, WeierstrassCurve.map]
  rw [this]; exact Ep_rank hp h8

/-- info: 'TDLean.Millennium.BSD.CF.curve_pointsP' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CF.curve_pointsP

/-- info: 'TDLean.Millennium.BSD.CF.triP' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CF.triP

/-- info: 'TDLean.Audit.BridgeBSDpRank.rank_Ep' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rank_Ep

/-- info: 'TDLean.Audit.BridgeBSDpRank.rank_Wp' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rank_Wp

end TDLean.Audit.BridgeBSDpRank
