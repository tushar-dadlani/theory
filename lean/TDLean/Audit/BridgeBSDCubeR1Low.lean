import TDLean.Audit.BridgeBSDCubeRank
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# `x³ + y³ = p`: a point with `v₂(x) ≤ 0` has infinite order, so `rank ≥ 1` (classical)

For `Ecs p : Y² = X³ − 432p²` (`BridgeBSDCubeRank`, `p ≠ 0`):

* `dbl_v2`: doubling a point with `v₂(x) ≤ 0` gives `v₂(x(2P)) = v₂(x(P)) − 2`
  (`x(2P) = x(x³ + 3456p²) / (4(x³ − 432p²))`, and `v₂(432p²) ≥ 4`, `v₂(3456p²) ≥ 7`);
* **`not_torsion_v2`**: such a point has infinite order (the `x`-coordinates of `2ᵐP` have
  pairwise different `2`-adic valuations), and **`rank_ge_one_v2`**: `1 ≤ rank E(ℚ)`;
* **`rank_ge_one_E<p>`** for `p = 7, 13, 17, 31, 43, 53, 61, 67, 71, 79, 89, 97`: an explicit point
  (`S` for `p = 31, 43`, `3S` otherwise, `S` the smallest solution of `x³ + y³ = p` found by search,
  `scripts/explore/cubesum/descent_r1.py`) with odd `x`-numerator.

Classical tier (mathlib's `ℚ`, `padicValRat`, point group, `Module.rank`).
-/

namespace TDLean.Audit.BridgeBSDCubeR1Alg

open WeierstrassCurve WeierstrassCurve.Affine TDLean.Audit.BSDSMinimal
open TDLean.Audit.BridgeBSDCubeRank (Ecs)

variable {p : ℕ}

abbrev PtC (p : ℕ) := (Ecs p).toAffine.Point

theorem eqnC {x y : ℚ} : (Ecs p).toAffine.Equation x y ↔ y ^ 2 = x ^ 3 - 432 * (p : ℚ) ^ 2 := by
  rw [Affine.equation_iff]; simp only [Ecs, EQ]; push_cast
  constructor <;> intro h <;> linear_combination h

theorem Ecs_Δ_ne (hp : p ≠ 0) : (Ecs p).Δ ≠ 0 := by
  unfold Ecs; rw [EQ_disc]
  have : (p : ℚ) ≠ 0 := by exact_mod_cast hp
  push_cast
  exact mul_ne_zero (by norm_num) (pow_ne_zero _ (mul_ne_zero (by norm_num) (pow_ne_zero _ this)))

theorem nsC (hp : p ≠ 0) {x y : ℚ} (h : y ^ 2 = x ^ 3 - 432 * (p : ℚ) ^ 2) :
    (Ecs p).toAffine.Nonsingular x y :=
  (Affine.equation_iff_nonsingular_of_Δ_ne_zero (Ecs_Δ_ne hp)).mp (eqnC.mpr h)

theorem eqn_of_nsC {x y : ℚ} (h : (Ecs p).toAffine.Nonsingular x y) :
    y ^ 2 = x ^ 3 - 432 * (p : ℚ) ^ 2 :=
  eqnC.mp h.1

theorem some_congrC {x y x' y' : ℚ} (h : (Ecs p).toAffine.Nonsingular x y) (hx : x = x')
    (hy : y = y') : ∃ h' : (Ecs p).toAffine.Nonsingular x' y',
      Point.some x y h = Point.some x' y' h' := by
  subst hx hy; exact ⟨h, rfl⟩

/-- Doubling on `Ecs p`, `y ≠ 0`. -/
theorem dblC {x y : ℚ} (h : (Ecs p).toAffine.Nonsingular x y) (hy : y ≠ 0) :
    ∃ y₃ h₃, Point.some x y h + Point.some x y h =
      Point.some ((3 * x ^ 2 / (2 * y)) ^ 2 - 2 * x) y₃ h₃ := by
  have hne : y ≠ (Ecs p).toAffine.negY x y := by
    simp only [negY, Ecs, EQ]; intro h'; apply hy; linear_combination h' / 2
  have hs : (Ecs p).toAffine.slope x x y y = 3 * x ^ 2 / (2 * y) := by
    rw [slope_of_Y_ne rfl hne]; simp only [negY, Ecs, EQ]; congr 1 <;> ring
  rw [Point.add_self_of_Y_ne hne]
  generalize_proofs hN
  obtain ⟨h', e'⟩ := some_congrC hN (x' := (3 * x ^ 2 / (2 * y)) ^ 2 - 2 * x)
    (by simp only [addX]; rw [hs]; simp only [Ecs, EQ]; ring) rfl
  exact ⟨_, h', e'⟩

/-! ## 2-adic valuations -/

local notation "v2" => padicValRat 2

instance fact2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

theorem v2_two : v2 (2 : ℚ) = 1 := by
  simpa using padicValRat.self (p := 2) (by norm_num)

theorem v2_kp (k : ℕ) (hk : k ≠ 0) (hp : p ≠ 0) :
    v2 k ≤ v2 ((k : ℚ) * (p : ℚ) ^ 2) := by
  have hk' : (k : ℚ) ≠ 0 := by exact_mod_cast hk
  have hp' : (p : ℚ) ≠ 0 := by exact_mod_cast hp
  rw [padicValRat.mul hk' (pow_ne_zero _ hp'), padicValRat.pow hp', padicValRat.of_nat (n := p)]
  have : (0 : ℤ) ≤ (padicValNat 2 p : ℤ) := Int.natCast_nonneg _
  omega

theorem v2_432 : v2 (432 : ℚ) = 4 := by
  rw [show (432 : ℚ) = (2 : ℚ) ^ 4 * (27 : ℕ) by norm_num,
    padicValRat.mul (by norm_num) (by norm_num), padicValRat.pow (by norm_num),
    v2_two, padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd (by norm_num)]
  norm_num

theorem v2_3456 : v2 (3456 : ℚ) = 7 := by
  rw [show (3456 : ℚ) = (2 : ℚ) ^ 7 * (27 : ℕ) by norm_num,
    padicValRat.mul (by norm_num) (by norm_num), padicValRat.pow (by norm_num),
    v2_two, padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd (by norm_num)]
  norm_num

/-- `v₂(x³ + c) = 3 v₂(x)` when `v₂(c) > 3 v₂(x)`, `c ≠ 0`. -/
theorem v2_cube_add {x c : ℚ} (hx : x ≠ 0) (hc : c ≠ 0) (hv : 3 * v2 x < v2 c) :
    x ^ 3 + c ≠ 0 ∧ v2 (x ^ 3 + c) = 3 * v2 x := by
  have hx3 : x ^ 3 ≠ 0 := pow_ne_zero _ hx
  have e3 : v2 (x ^ 3) = 3 * v2 x := by rw [padicValRat.pow hx]; push_cast; ring
  have hne : x ^ 3 + c ≠ 0 := by
    intro h0
    have : x ^ 3 = -c := by linear_combination h0
    rw [this, padicValRat.neg] at e3
    omega
  refine ⟨hne, ?_⟩
  rw [padicValRat.add_eq_of_lt hne hx3 hc (by rw [e3]; exact hv), e3]

theorem x_ne_zeroC (hp : p ≠ 0) {x y : ℚ} (h : y ^ 2 = x ^ 3 - 432 * (p : ℚ) ^ 2) : x ≠ 0 := by
  intro hx
  rw [hx] at h
  have hp' : (0 : ℚ) < (p : ℚ) := by exact_mod_cast Nat.pos_of_ne_zero hp
  nlinarith [sq_nonneg y]

theorem c432_ne (hp : p ≠ 0) : -(432 * (p : ℚ) ^ 2) ≠ 0 := by
  have hp' : (p : ℚ) ≠ 0 := by exact_mod_cast hp
  exact neg_ne_zero.mpr (mul_ne_zero (by norm_num) (pow_ne_zero _ hp'))

theorem c3456_ne (hp : p ≠ 0) : 3456 * (p : ℚ) ^ 2 ≠ 0 := by
  have hp' : (p : ℚ) ≠ 0 := by exact_mod_cast hp
  exact mul_ne_zero (by norm_num) (pow_ne_zero _ hp')

theorem v_c432 (hp : p ≠ 0) : 4 ≤ v2 (-(432 * (p : ℚ) ^ 2)) := by
  rw [padicValRat.neg]
  have := v2_kp 432 (by norm_num) hp
  push_cast at this
  rw [v2_432] at this; exact this

theorem v_c3456 (hp : p ≠ 0) : 7 ≤ v2 (3456 * (p : ℚ) ^ 2) := by
  have := v2_kp 3456 (by norm_num) hp
  push_cast at this
  rw [v2_3456] at this; exact this

/-- A point with `v₂(x) ≤ 0` has `y ≠ 0`, and its double has `v₂ = v₂(x) − 2`. -/
theorem dbl_v2 (hp : p ≠ 0) {x y : ℚ} (h : (Ecs p).toAffine.Nonsingular x y) (hv : v2 x ≤ 0) :
    ∃ x₃ y₃ h₃, Point.some x y h + Point.some x y h = Point.some x₃ y₃ h₃ ∧
      v2 x₃ = v2 x - 2 := by
  have e := eqn_of_nsC h
  have hx := x_ne_zeroC hp e
  obtain ⟨hA, vA⟩ := v2_cube_add hx (c432_ne hp) (by have := v_c432 hp; omega)
  obtain ⟨hB, vB⟩ := v2_cube_add hx (c3456_ne hp) (by have := v_c3456 hp; omega)
  have hy2 : y ^ 2 = x ^ 3 + -(432 * (p : ℚ) ^ 2) := by rw [e]; ring
  have hy : y ≠ 0 := by
    intro h0; apply hA; rw [← hy2, h0]; ring
  obtain ⟨y₃, h₃, e₃⟩ := dblC h hy
  refine ⟨_, y₃, h₃, e₃, ?_⟩
  have k : (3 * x ^ 2 / (2 * y)) ^ 2 - 2 * x =
      x * (x ^ 3 + 3456 * (p : ℚ) ^ 2) / (2 ^ 2 * (x ^ 3 + -(432 * (p : ℚ) ^ 2))) := by
    rw [← hy2]; field_simp; rw [e]; ring
  rw [k, padicValRat.div (mul_ne_zero hx hB) (mul_ne_zero (by norm_num) hA),
    padicValRat.mul hx hB, padicValRat.mul (by norm_num) hA, padicValRat.pow (by norm_num),
    v2_two, vA, vB]
  push_cast; ring

/-- **A point with `v₂(x) ≤ 0` has infinite order.** -/
theorem not_torsion_v2 (hp : p ≠ 0) {x y : ℚ} (h : (Ecs p).toAffine.Nonsingular x y)
    (hv : v2 x ≤ 0) {n : ℕ} (hn : 0 < n) : n • Point.some x y h ≠ 0 := by
  classical
  set P := Point.some x y h
  let f : ℕ → PtC p := fun m => (2 ^ m : ℕ) • P
  have hf : ∀ m, ∃ x' y' h', f m = Point.some x' y' h' ∧ v2 x' = v2 x - 2 * m := by
    intro m
    induction m with
    | zero => exact ⟨x, y, h, by simp [f, P], by simp⟩
    | succ m ih =>
      obtain ⟨x', y', h', e', hv'⟩ := ih
      obtain ⟨x₃, y₃, h₃, e₃, hv₃⟩ := dbl_v2 hp h' (by rw [hv']; omega)
      refine ⟨x₃, y₃, h₃, ?_, by rw [hv₃, hv']; push_cast; ring⟩
      rw [← e₃, ← e']
      simp only [f, pow_succ, mul_two, add_smul]
  have hinj : Function.Injective f := by
    intro a b hab
    obtain ⟨xa, ya, ha, ea, va⟩ := hf a
    obtain ⟨xb, yb, hb, eb, vb⟩ := hf b
    rw [ea, eb] at hab
    have hx : xa = xb := by simp only [Point.some.injEq] at hab; exact hab.1
    rw [hx] at va
    have : (a : ℤ) = b := by omega
    exact_mod_cast this
  intro h0
  have hfin : (Set.range f).Finite := by
    refine ((Finset.range n).finite_toSet.image (fun r => r • P)).subset ?_
    rintro _ ⟨m, rfl⟩
    refine ⟨2 ^ m % n, Finset.mem_range.mpr (Nat.mod_lt _ hn), ?_⟩
    simp only [f]
    conv_rhs => rw [← Nat.mod_add_div (2 ^ m) n]
    rw [add_nsmul, mul_nsmul, h0, nsmul_zero, add_zero]
  exact (Set.infinite_range_of_injective hinj) hfin

/-- **`rank E(ℚ) ≥ 1`** from one point with `v₂(x) ≤ 0`. -/
theorem rank_ge_one_v2 (hp : p ≠ 0) {x y : ℚ} (h : (Ecs p).toAffine.Nonsingular x y)
    (hv : v2 x ≤ 0) : 1 ≤ Module.rank ℤ (PtC p) := by
  have li : LinearIndependent ℤ (fun _ : Unit => Point.some x y h) := by
    refine Fintype.linearIndependent_iff.mpr fun g hg i => ?_
    simp only [Finset.univ_unique, Finset.sum_singleton] at hg
    by_contra hne
    have hn : 0 < (g default).natAbs := Int.natAbs_pos.mpr hne
    apply not_torsion_v2 hp h hv hn
    rcases Int.natAbs_eq (g default) with he | he
    · rw [← natCast_zsmul, ← he]; exact hg
    · rw [← natCast_zsmul, show ((g default).natAbs : ℤ) = -g default by omega, neg_smul, hg,
        neg_zero]
  have := li.cardinal_le_rank
  simpa using this

/-- `v₂(a / b) ≤ 0` for an odd integer `a` and a natural `b ≠ 0`. -/
theorem v2_odd (a : ℤ) (b : ℕ) (ha : a % 2 = 1) (hb : b ≠ 0) : v2 ((a : ℚ) / (b : ℚ)) ≤ 0 := by
  have ha0 : a ≠ 0 := by intro e; rw [e] at ha; norm_num at ha
  have ha' : (a : ℚ) ≠ 0 := by exact_mod_cast ha0
  have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb
  have h2 : ¬ (2 : ℤ) ∣ a := by omega
  have e1 : v2 (a : ℚ) = 0 := by
    rw [padicValRat.of_int, padicValInt.eq_zero_of_not_dvd h2]; rfl
  have e2 : v2 (b : ℚ) = (padicValNat 2 b : ℤ) := padicValRat.of_nat
  rw [padicValRat.div ha' hb', e1, e2]
  have : (0 : ℤ) ≤ (padicValNat 2 b : ℤ) := Int.natCast_nonneg _
  omega

/-- The concrete form: a rational point `(a/b, c/d)` with `a` odd gives `rank ≥ 1`. -/
theorem rank_ge_one_of (hp : p ≠ 0) (a c : ℤ) (b d : ℕ) (ha : a % 2 = 1) (hb : b ≠ 0)
    (h : ((c : ℚ) / d) ^ 2 = ((a : ℚ) / b) ^ 3 - 432 * (p : ℚ) ^ 2) :
    1 ≤ Module.rank ℤ (PtC p) :=
  rank_ge_one_v2 hp (nsC hp h) (v2_odd a b ha hb)

/-! ## The twelve targets -/

theorem rank_ge_one_E7 : 1 ≤ Module.rank ℤ (PtC 7) :=
  rank_ge_one_of (by norm_num) 57 (-405) 1 1 (by norm_num) (by norm_num) (by norm_num)

theorem rank_ge_one_E13 : 1 ≤ Module.rank ℤ (PtC 13) :=
  rank_ge_one_of (by norm_num) 120457 41731955 441 9261 (by norm_num) (by norm_num) (by norm_num)

theorem rank_ge_one_E17 : 1 ≤ Module.rank ℤ (PtC 17) :=
  rank_ge_one_of (by norm_num) 34006393 (-198308263285) 3969 250047 (by norm_num) (by norm_num)
    (by norm_num)

theorem rank_ge_one_E31 : 1 ≤ Module.rank ℤ (PtC 31) :=
  rank_ge_one_of (by norm_num) 217 3131 1 1 (by norm_num) (by norm_num) (by norm_num)

theorem rank_ge_one_E43 : 1 ≤ Module.rank ℤ (PtC 43) :=
  rank_ge_one_of (by norm_num) 129 1161 1 1 (by norm_num) (by norm_num) (by norm_num)

theorem rank_ge_one_E53 : 1 ≤ Module.rank ℤ (PtC 53) :=
  rank_ge_one_of (by norm_num) 39776797504782708553 244639010005456518647384381765
    136501229534289984 50431843636633878451748352 (by norm_num) (by norm_num) (by norm_num)

theorem rank_ge_one_E61 : 1 ≤ Module.rank ℤ (PtC 61) :=
  rank_ge_one_of (by norm_num) 11721 52731 100 1000 (by norm_num) (by norm_num) (by norm_num)

theorem rank_ge_one_E67 : 1 ≤ Module.rank ℤ (PtC 67) :=
  rank_ge_one_of (by norm_num) 23801414582860263253297 3670394595908159826506739133807145
    18297343968738354576 78267611132228821614125242176 (by norm_num) (by norm_num) (by norm_num)

theorem rank_ge_one_E71 : 1 ≤ Module.rank ℤ (PtC 71) :=
  rank_ge_one_of (by norm_num) 47159611790257 (-233612138981309938865) 284806870929
    151993737229292217 (by norm_num) (by norm_num) (by norm_num)

theorem rank_ge_one_E79 : 1 ≤ Module.rank ℤ (PtC 79) :=
  rank_ge_one_of (by norm_num) 4690297 (-10127889485) 6084 474552 (by norm_num) (by norm_num)
    (by norm_num)

theorem rank_ge_one_E89 : 1 ≤ Module.rank ℤ (PtC 89) :=
  rank_ge_one_of (by norm_num) 31287148777 4263245048630645 153809604 1907546708808 (by norm_num)
    (by norm_num) (by norm_num)

theorem rank_ge_one_E97 : 1 ≤ Module.rank ℤ (PtC 97) :=
  rank_ge_one_of (by norm_num) 7202161 (-19186899409) 11025 1157625 (by norm_num) (by norm_num)
    (by norm_num)

end TDLean.Audit.BridgeBSDCubeR1Alg

/-- info: 'TDLean.Audit.BridgeBSDCubeR1Alg.rank_ge_one_v2' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDCubeR1Alg.rank_ge_one_v2

/-- info: 'TDLean.Audit.BridgeBSDCubeR1Alg.rank_ge_one_E67' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDCubeR1Alg.rank_ge_one_E67
