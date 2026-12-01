import TDLean.Millennium.BSDnGenocchi
import TDLean.Audit.BridgeBSDpRank

/-!
# Bridge: `y² = x³ − (pq)²x` has rank `0` over `ℚ` for distinct primes `p, q ≡ 3 (mod 8)` (classical)

The choice-free `CF.curve_pointsPQ` (Genocchi for two primes: integer projective points of
`Y²Z = X³ − (pq)²XZ²`) gives, for mathlib's curve `Ep (p * q) : y² = x³ − (pq)²x` over `ℚ`
(`BridgeBSDpRank.Ep`, which takes any natural number):

* `EN_affine`, `EN_two_torsion`, `EN_rank`: the argument of `BridgeBSDpRank` for any `N` whose
  integer projective points are the 2-torsion ones;
* **`Epq_rank`**: `Module.rank ℤ (Ep (p * q))(ℚ) = 0` (`pq` is not a congruent number);
* **`Wpq_minimal`**: `CF.Wp (p * q) : y² = x³ − (pq)²x` over `ℤ` (`Δ = 2⁶ (pq)⁶`) is a global minimal
  model of `Ep (p * q)` (every valuation of `Δ` is at most `6 < 12`; for distinct odd primes);
* **`rank_Epq`**: `∃ W, IsMinimalModel W (Ep (p * q)) ∧ Module.rank ℤ (Ep (p * q))(ℚ) = 0`.

Classical tier (mathlib's `ℚ`, point group, `Module.rank`, `padicValRat`).
-/

namespace TDLean.Audit.BridgeBSDnRank

open WeierstrassCurve WeierstrassCurve.Affine TDLean.Millennium.BSD TDLean.Audit.BridgeBSDpRank
open TDLean.Factor.EuclidLoop (IsPrime)

/-- The integer projective points of `Y²Z = X³ − N²XZ²` are the 2-torsion ones. -/
def PtsTors (N : ℕ) : Prop :=
  ∀ X Y Z : ℤ, Z ≠ 0 → Y ^ 2 * Z = X ^ 3 - (N : ℤ) ^ 2 * X * Z ^ 2 →
    Y = 0 ∧ (X = 0 ∨ X = (N : ℤ) * Z ∨ X = -(N : ℤ) * Z)

theorem EN_affine {N : ℕ} (hN : PtsTors N) {x y : ℚ} (h : (Ep N).toAffine.Equation x y) :
    y = 0 ∧ (x = 0 ∨ x = N ∨ x = -(N : ℚ)) := by
  rw [Affine.equation_iff] at h
  simp only [Ep] at h
  have hy2 : y ^ 2 = x ^ 3 - (N : ℚ) ^ 2 * x := by linear_combination h
  set X : ℤ := x.num * y.den
  set Y : ℤ := y.num * x.den
  set Z : ℤ := x.den * y.den
  have hZ0 : (Z : ℚ) ≠ 0 := by simp [Z]
  have hZ : Z ≠ 0 := by exact_mod_cast hZ0
  have hX : (X : ℚ) = x * Z := by
    simp only [X, Z]; push_cast; rw [← Rat.mul_den_eq_num x]; ring
  have hY : (Y : ℚ) = y * Z := by
    simp only [Y, Z]; push_cast; rw [← Rat.mul_den_eq_num y]; ring
  have heq : Y ^ 2 * Z = X ^ 3 - (N : ℤ) ^ 2 * X * Z ^ 2 := by
    have : ((Y ^ 2 * Z : ℤ) : ℚ) = ((X ^ 3 - (N : ℤ) ^ 2 * X * Z ^ 2 : ℤ) : ℚ) := by
      push_cast; rw [hX, hY]; linear_combination (Z : ℚ) ^ 3 * hy2
    exact_mod_cast this
  obtain ⟨hY0, hXc⟩ := hN X Y Z hZ heq
  have hxZ : x = X / Z := by rw [hX]; field_simp
  refine ⟨?_, ?_⟩
  · have : (Y : ℚ) = 0 := by rw [hY0]; simp
    rw [hY] at this
    exact (mul_eq_zero.mp this).resolve_right hZ0
  · rcases hXc with h0 | h0 | h0
    · left; rw [hxZ, h0]; simp
    · right; left; rw [hxZ, h0]; push_cast; field_simp
    · right; right; rw [hxZ, h0]; push_cast; field_simp

theorem EN_two_torsion {N : ℕ} (hN : PtsTors N) (P : (Ep N).toAffine.Point) : P + P = 0 := by
  cases P with
  | zero => rfl
  | some x y h =>
    have hy := (EN_affine hN h.1).1
    have hneg : -(Point.some x y h) = Point.some x y h := by
      rw [Point.neg_some]
      congr 1
      simp [Affine.negY, Ep, hy]
    calc Point.some x y h + Point.some x y h = Point.some x y h + -(Point.some x y h) := by
          rw [hneg]
      _ = 0 := add_neg_cancel _

theorem EN_rank {N : ℕ} (hN : PtsTors N) : Module.rank ℤ (Ep N).toAffine.Point = 0 :=
  rank_eq_zero_iff.mpr fun P => ⟨2, by decide, by rw [two_smul]; exact EN_two_torsion hN P⟩

/-- **`y² = x³ − (pq)²x` has rank `0` over `ℚ` for distinct primes `p, q ≡ 3 (mod 8)`.** -/
theorem Epq_rank {p q : ℕ} (hp : IsPrime p) (hq : IsPrime q) (hp8 : p % 8 = 3) (hq8 : q % 8 = 3)
    (hpq : p ≠ q) : Module.rank ℤ (Ep (p * q)).toAffine.Point = 0 :=
  EN_rank (CF.curve_pointsPQ hp hq hp8 hq8 hpq)

/-! ## The minimal model -/

/-- `y² = x³ − N²x` over `ℤ` is a global minimal model of `Ep N` when every valuation of
`Δ = 2⁶N⁶` is at most `6`. -/
theorem WN_minimal {N : ℕ} (hN : N ≠ 0)
    (hle : ∀ (q : ℕ) [Fact q.Prime], padicValNat q (2 ^ 6 * N ^ 6) ≤ 6) :
    IsMinimalModel (CF.Wp N) (Ep N) := by
  refine ⟨Wp_model N, fun W' ⟨C, hC⟩ q hq => ?_⟩
  haveI : Fact q.Prime := ⟨hq⟩
  have hΔ := congrArg WeierstrassCurve.Δ hC
  rw [variableChange_Δ, Ep_disc, WeierstrassCurve.baseChange, map_Δ] at hΔ
  set u : ℚ := ((C.u⁻¹ : ℚˣ) : ℚ)
  have hu : u ≠ 0 := Units.ne_zero _
  have hD : ((W'.Δ : ℤ) : ℚ) = u ^ 12 * ((2 ^ 6 * N ^ 6 : ℕ) : ℚ) := by
    rw [show ((W'.Δ : ℤ) : ℚ) = algebraMap ℤ ℚ W'.Δ from (eq_intCast _ _).symm, ← hΔ]
    push_cast; ring
  have hN' : (2 ^ 6 * N ^ 6 : ℕ) ≠ 0 := Nat.mul_ne_zero (by norm_num) (pow_ne_zero _ hN)
  have hv := congrArg (padicValRat q) hD
  rw [padicValRat.of_int, padicValRat.mul (pow_ne_zero _ hu) (by exact_mod_cast hN'),
    padicValRat.pow hu, padicValRat.of_nat] at hv
  have hle' := hle q
  have hW : padicValInt q (CF.Wp N).Δ = padicValNat q (2 ^ 6 * N ^ 6) := by
    rw [CF.Wp_disc, show (2 : ℤ) ^ 6 * (N : ℤ) ^ 6 = ((2 ^ 6 * N ^ 6 : ℕ) : ℤ) by push_cast; rfl,
      padicValInt.of_nat]
  rw [hW]
  have hu0 : 0 ≤ padicValRat q u := by
    by_contra h
    push_neg at h
    have : (0 : ℤ) ≤ (padicValInt q W'.Δ : ℤ) := Int.natCast_nonneg _
    omega
  omega

lemma val_disc_lePQ {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hpq : p ≠ q)
    (l : ℕ) [Fact l.Prime] : padicValNat l (2 ^ 6 * (p * q) ^ 6) ≤ 6 := by
  rw [mul_pow, ← mul_assoc,
    padicValNat.mul (Nat.mul_ne_zero (by norm_num) (pow_ne_zero _ hp.ne_zero)) (pow_ne_zero _ hq.ne_zero),
    padicValNat.mul (by norm_num) (pow_ne_zero _ hp.ne_zero),
    padicValNat.pow _ (by norm_num), padicValNat.pow _ hp.ne_zero, padicValNat.pow _ hq.ne_zero,
    val_prime_leP l 2 Nat.prime_two, val_prime_leP l p hp, val_prime_leP l q hq]
  split_ifs with h1 h2 h3 <;> omega

/-- **`y² = x³ − (pq)²x` is a global minimal model of `Ep (p * q)`** for distinct odd primes. -/
theorem Wpq_minimal {p q : ℕ} (hp : IsPrime p) (hq : IsPrime q) (hp2 : p % 2 = 1) (hq2 : q % 2 = 1)
    (hpq : p ≠ q) : IsMinimalModel (CF.Wp (p * q)) (Ep (p * q)) :=
  WN_minimal (Nat.mul_ne_zero (isPrime_nat hp).ne_zero (isPrime_nat hq).ne_zero)
    fun l _ => val_disc_lePQ (isPrime_nat hp) (isPrime_nat hq) (by omega) (by omega) hpq l

/-- **Rank `0` for `y² = x³ − (pq)²x`, `p ≠ q` primes `≡ 3 (mod 8)`**, in the form of `rank_Ep`:
a global minimal model exists and `rank E(ℚ) = 0`. -/
theorem rank_Epq {p q : ℕ} (hp : IsPrime p) (hq : IsPrime q) (hp8 : p % 8 = 3) (hq8 : q % 8 = 3)
    (hpq : p ≠ q) :
    ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (Ep (p * q)) ∧
      Module.rank ℤ (Ep (p * q)).toAffine.Point = 0 :=
  ⟨CF.Wp (p * q), Wpq_minimal hp hq (by omega) (by omega) hpq, Epq_rank hp hq hp8 hq8 hpq⟩

/-- Sanity instance: `33 = 3 · 11` is not a congruent number. -/
theorem rank_E33 : ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (Ep (3 * 11)) ∧
    Module.rank ℤ (Ep (3 * 11)).toAffine.Point = 0 :=
  rank_Epq MCx.isPrime3P (Nat.prime_def.mp (by decide)) (by decide) (by decide) (by decide)

end TDLean.Audit.BridgeBSDnRank

/-- info: 'TDLean.Audit.BridgeBSDnRank.Epq_rank' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDnRank.Epq_rank

/-- info: 'TDLean.Audit.BridgeBSDnRank.Wpq_minimal' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDnRank.Wpq_minimal

/-- info: 'TDLean.Audit.BridgeBSDnRank.rank_Epq' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDnRank.rank_Epq
