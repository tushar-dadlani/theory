import TDLean.Millennium.BSDCount
import TDLean.Millennium.BSDHasse

/-!
# Bridge: the choice-free counts of `BSDCount` are the coefficients of `BSD.L`

`BSDCount.lean` works without `ZMod`: integer residues, literal counts over `[0, p)²`, tier
`[propext, Quot.sound]`. This file (classical tier, like every bridge in the repository) proves
that its objects are the ones of `BSD.lean`:

* `cntW_eq`: the literal count is `#{(x, y) ∈ 𝔽_p² : EqnModP}`;
* **`apZ_eq`**: `CF.apZ W p = BSD.ap W p`;
* **`apkZ_eq`**: `CF.apkZ W p k = BSD.apk W p k`.

So the choice-free theorems `CF.hasseZ`, `CF.apZ_bound`, `CF.apkZ_good_sq`, `CF.apkZ_bad_sq` are
statements about the coefficients of the L-function in `BSD.BirchSwinnertonDyer`
(`ap_sq_le_cf` restates Hasse that way).
-/

namespace TDLean.Millennium.BSD

open Finset

theorem sumN_eq_sum (g : ℕ → ℕ) : ∀ m, CF.sumN g m = ∑ i ∈ range m, g i
  | 0 => rfl
  | m + 1 => by rw [sum_range_succ, ← sumN_eq_sum g m]; rfl

theorem zmodz_iff_zmod (p : ℕ) (u : ℤ) : CF.zmodz p u = true ↔ ((u : ZMod p) = 0) := by
  rw [CF.zmodz_iff, ZMod.intCast_zmod_eq_zero_iff_dvd]

theorem eqn_iff (W : WeierstrassCurve ℤ) (p : ℕ) (x y : ℕ) :
    CF.zmodz p (CF.eqnZ W x y) = true ↔ EqnModP W p ((x : ZMod p), (y : ZMod p)) := by
  rw [zmodz_iff_zmod, EqnModP]
  unfold CF.eqnZ
  push_cast
  constructor <;> intro h <;> linear_combination h

theorem cntW_eq (W : WeierstrassCurve ℤ) (p : ℕ) [NeZero p] :
    CF.cntW W p = (univ.filter (EqnModP W p)).card := by
  rw [card_filter, Fintype.sum_prod_type, sum_zmod_eq_range]
  unfold CF.cntW
  rw [sumN_eq_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_zmod_eq_range]
  unfold CF.cntY
  rw [sumN_eq_sum]
  refine sum_congr rfl fun y _ => ?_
  have h := eqn_iff W p x y
  push_cast at h
  unfold CF.ind
  by_cases hy : EqnModP W p ((x : ZMod p), (y : ZMod p))
  · rw [if_pos hy, h.mpr hy]; rfl
  · rw [if_neg hy]
    cases hz : CF.zmodz p (CF.eqnZ W x y)
    · rfl
    · exact absurd (h.mp hz) hy

/-- **The choice-free `a_p` is `BSD.ap`.** -/
theorem apZ_eq (W : WeierstrassCurve ℤ) (p : ℕ) [NeZero p] : CF.apZ W p = ap W p := by
  unfold CF.apZ ap pointCount
  rw [cntW_eq]; push_cast; ring

theorem goodZ_eq (W : WeierstrassCurve ℤ) (p : ℕ) :
    (if CF.goodZ W p then (p : ℤ) else 0) = goodIndicator W p * p := by
  unfold goodIndicator
  by_cases h : (p : ℤ) ∣ W.Δ
  · have : CF.goodZ W p = false := by
      cases hg : CF.goodZ W p
      · rfl
      · exact absurd h ((CF.goodZ_iff W p).mp hg)
    rw [this, if_pos h]; simp
  · rw [(CF.goodZ_iff W p).mpr h, if_neg h]; simp

/-- **The choice-free `a_{pᵏ}` is `BSD.apk`.** -/
theorem apkZ_eq (W : WeierstrassCurve ℤ) (p : ℕ) [NeZero p] : ∀ k, CF.apkZ W p k = apk W p k
  | 0 => by change (1 : ℤ) = apk W p 0; rw [apk]
  | 1 => by rw [apk, dif_neg (NeZero.ne p)]; exact apZ_eq W p
  | k + 2 => by
    rw [apk.eq_3, ← apkZ_eq W p (k + 1), ← apkZ_eq W p k, ← apkZ_eq W p 1, ← goodZ_eq]
    rfl

/-- Hasse for `BSD.ap`, through the choice-free proof. -/
theorem ap_sq_le_cf (W : WeierstrassCurve ℤ) (p : ℕ) [NeZero p] (hp : p.Prime)
    (hgood : ¬ (p : ℤ) ∣ W.Δ) : ap W p ^ 2 ≤ 4 * p := by
  rw [← apZ_eq]
  exact CF.hasseZ W ((TDLean.Factor.EuclidLoop.isPrime_iff p).mpr hp) hgood

end TDLean.Millennium.BSD
