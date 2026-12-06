import TDLean.Millennium.HeckeC3AxisAn
import TDLean.Millennium.BSDGaussMain

set_option linter.style.longLine false

/-!
# PairCong consolidation L2.3 (closure): `RootPoly` for route C, unconditionally

`HeckeC3AxisAn.axisAn` proves the analytic remainder `AxisAn P a b` for every prime `p = 2P + 1 = a² + b²`.
Here `a, b` come from Fermat's two-squares theorem (`BSD.CF.fermat_two_sq`, choice-free), so

* **`rootPoly_route`**: for every prime `p = 2P + 1` and `m + 1 = 2P²` there is an `F_off` datum `D` with
  `RootPoly P (fx D) (lcx D) m`. (For `p ≡ 3 (mod 4)` `RootPoly` is vacuous: its normalisation binder
  `p = 4⌊P/2⌋ + 1` cannot hold.)

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.HeckeC3AxisRoute

open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Millennium.HeckeC3FOff (FOffData fx lcx)
open TDLean.Millennium.HeckeC3LocalPC (RootPoly)

/-- `p = a² + b²` with `a, b ≥ 1` (naturals) for a prime `p ≡ 1 (mod 4)` -/
theorem two_sq_nat {p : ℕ} (hp : IsPrime p) (h4 : p % 4 = 1) :
    ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ a * a + b * b = p := by
  obtain ⟨a, b, hs, hb2, _, _⟩ := TDLean.Millennium.BSD.CF.fermat_two_sq hp h4
  have ea : ((a.natAbs * a.natAbs : ℕ) : ℤ) = a * a := Int.natAbs_mul_self
  have eb : ((b.natAbs * b.natAbs : ℕ) : ℤ) = b * b := Int.natAbs_mul_self
  have hsum : a.natAbs * a.natAbs + b.natAbs * b.natAbs = p := by
    apply Int.ofNat_inj.mp
    rw [Nat.cast_add, ea, eb, hs]; ring
  have hp2 := hp.1
  refine ⟨a.natAbs, b.natAbs, ?_, ?_, hsum⟩
  · rcases Nat.eq_zero_or_pos a.natAbs with h | h
    · exfalso
      rw [h, Nat.zero_mul, Nat.zero_add] at hsum
      have hb := Int.mul_ediv_add_emod b 2
      rw [hb2, add_zero] at hb
      have e : ((b.natAbs * b.natAbs : ℕ) : ℤ) = 4 * ((b / 2) * (b / 2)) := by
        rw [eb]; conv_lhs => rw [← hb]
        ring
      rw [hsum] at e
      generalize (b / 2) * (b / 2) = c at e
      omega
    · exact h
  · rcases Nat.eq_zero_or_pos b.natAbs with h | h
    · exfalso
      rw [h, Nat.zero_mul, Nat.add_zero] at hsum
      rcases hp.2 a.natAbs ⟨a.natAbs, hsum.symm⟩ with h1 | h1
      · rw [h1] at hsum; omega
      · rw [h1] at hsum
        have : 2 * p ≤ p * p := Nat.mul_le_mul_right p hp2
        omega
    · exact h

/-- **`RootPoly` for route C** (no hypothesis beyond `p = 2P + 1` prime): the `F_off` datum built from the
EDS and the now proved axis factor. -/
theorem rootPoly_route {P : ℕ} (hp : IsPrime (2 * P + 1)) (hP : 1 ≤ P) {m : ℕ} (hmP : m + 1 = 2 * P * P) :
    ∃ D : FOffData P, RootPoly P (fx D) (lcx D) m := by
  by_cases h4 : (2 * P + 1) % 4 = 1
  · obtain ⟨a, b, ha, hb, hab⟩ := two_sq_nat hp h4
    exact HeckeC3AxisAn.rootPoly_ab hp hP hmP ha hb hab
  · refine ⟨⟨fun _ => 0, 1, by decide, fun r hP' hm _ _ _ _ _ _ _ _ _ => (show False by omega).elim⟩, ?_⟩
    intro r hP' hm _ _ _
    exact (show False by omega).elim

end TDLean.Millennium.HeckeC3AxisRoute

/-! ## Axiom guards -/

/-- info: 'TDLean.Millennium.HeckeC3AxisRoute.two_sq_nat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3AxisRoute.two_sq_nat

/-- info: 'TDLean.Millennium.HeckeC3AxisRoute.rootPoly_route' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3AxisRoute.rootPoly_route
