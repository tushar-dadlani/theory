import TDLean.Millennium.BSDCountBridge
import TDLean.Millennium.BSDConv
import TDLean.Millennium.BSDThetaCoeffBridge
import TDLean.Millennium.BSD17CoeffBridge
import TDLean.Millennium.BSD41CoeffBridge
import TDLean.Millennium.BSD800CoeffBridge
import TDLean.NumberTheory.ZModEnumeration
import TDLean.Core.FiniteBridge

/-!
# Millennium (BSD): constructive counterparts of the `ZMod`/`Finset` point counts (step 4)

`BSD.pointCount`, `BSD.ap`, `BSD.shortCount`, `BSD.cntZ` count with `Finset.univ` over
`ZMod p × ZMod p` (mathlib's `ZMod.fintype`, choice), and `countY_eq`, `countXY_eq`,
`thetaCoeff_eq_finset` sum over `Finset.range`/`Finset.Icc`. Here the same objects are defined
with the core count over the choice-free enumeration of `ZMod p`
(`TDLean.NumberTheory.ZModEnumeration`):

* `pointCountC`, `apC`, `apkC`, `shortCountC`, `cntZC`: `pointCount`, `ap`, `apk`, `shortCount`,
  `cntZ` with `count` in place of `(Finset.univ.filter _).card`;
* `cntW_eq_constructive`, `apZ_eq_constructive`, `apkZ_eq_constructive`: the choice-free
  counts of `BSDCount` are these (so `CF.hasseZ`, `CF.ap_W17`, `CF.ap_W41`, `CF.ap_W800` are
  statements about `apC`);
* counterparts of `ap11_*`, `ap_sq_le_cf`, `apk_inv`, `ap_W17'`, `ap_W41'`, `ap_W800'`,
  `countY_eq`, `countXY_eq`, `ptN_eq`, `small_two`, `small_three`, `sum_zmod_eq_range`,
  `thetaCoeff_eq_finset`.

All `…_constructive` results are within `[propext, Quot.sound]`. Primality hypotheses are
stated with `TDLean.Factor.EuclidLoop.IsPrime` (`Nat.Prime` is linked to it by the classical
`EuclidBridge.isPrime_iff`). The bridges `pointCount_eq_pointCountC`, `ap_eq_apC`,
`apk_eq_apkC`, `shortCount_eq_shortCountC`, `cntZ_eq_cntZC` and the `…_of_constructive` lemmas
use choice, as the originals do.
-/

namespace TDLean.Millennium.ConstructiveCount

open TDLean.Core.Finite TDLean.Millennium.BSD TDLean.NumberTheory.ZModEnumeration
open TDLean.Factor.EuclidLoop (IsPrime)

/-! ## The counts with the core library -/

/-- `#Ẽ(𝔽_p)` with the core count. -/
def pointCountC (W : WeierstrassCurve ℤ) (p : ℕ) [NeZero p] : ℕ := count (EqnModP W p) + 1

/-- `a_p = p + 1 − #Ẽ(𝔽_p)` with the core count. -/
def apC (W : WeierstrassCurve ℤ) (p : ℕ) [NeZero p] : ℤ := (p : ℤ) + 1 - (pointCountC W p : ℤ)

/-- `a_p` with `apC` (`0` for `p = 0`), the `k = 1` value of `apkC`. -/
def apk1C (W : WeierstrassCurve ℤ) (p : ℕ) : ℤ :=
  if h : p = 0 then 0 else haveI : NeZero p := ⟨h⟩; apC W p

/-- `(apkC W p k, apkC W p (k + 1))`, by structural recursion (the two-step recursion of `apk`
  compiles to well-founded recursion, whose decreasing proofs use choice). -/
def apkPairC (W : WeierstrassCurve ℤ) (p : ℕ) : ℕ → ℤ × ℤ
  | 0 => (1, apk1C W p)
  | k + 1 => ((apkPairC W p k).2,
      apk1C W p * (apkPairC W p k).2 - goodIndicator W p * p * (apkPairC W p k).1)

/-- `apk` with `apC`. -/
def apkC (W : WeierstrassCurve ℤ) (p : ℕ) (k : ℕ) : ℤ := (apkPairC W p k).1

theorem apkC_zero (W : WeierstrassCurve ℤ) (p : ℕ) : apkC W p 0 = 1 := rfl

theorem apkC_one (W : WeierstrassCurve ℤ) (p : ℕ) :
    apkC W p 1 = if h : p = 0 then 0 else haveI : NeZero p := ⟨h⟩; apC W p := rfl

theorem apkC_add_two (W : WeierstrassCurve ℤ) (p k : ℕ) :
    apkC W p (k + 2) = apkC W p 1 * apkC W p (k + 1) - goodIndicator W p * p * apkC W p k :=
  rfl

/-- `shortCount` with the core count. -/
def shortCountC (p : ℕ) [NeZero p] (A B : ZMod p) : ℕ := count (ShortEq p A B)

/-- `cntZ` with the core count. -/
def cntZC (p : ℕ) [NeZero p] (a₁ a₂ a₃ a₄ a₆ : ZMod p) : ℕ :=
  count (fun xy : ZMod p × ZMod p =>
    xy.2 ^ 2 + a₁ * xy.1 * xy.2 + a₃ * xy.2 = xy.1 ^ 3 + a₂ * xy.1 ^ 2 + a₄ * xy.1 + a₆) + 1

/-! ## Choice-free residue facts -/

/-- `(u : ZMod p) = 0 ↔ p ∣ u`, choice-free. -/
theorem intCast_eq_zero_iff (p : ℕ) [NeZero p] (u : ℤ) : ((u : ZMod p) = 0) ↔ (p : ℤ) ∣ u := by
  have hp : (0 : ℤ) < p := Int.ofNat_lt.2 (Nat.pos_of_ne_zero (NeZero.ne p))
  have h0 : 0 ≤ u % (p : ℤ) := Int.emod_nonneg u (Int.ne_of_gt hp)
  have hlt : u % (p : ℤ) < p := Int.emod_lt_of_pos u hp
  have hr : (((u % (p : ℤ)).toNat : ℕ) : ℤ) = u % (p : ℤ) := Int.toNat_of_nonneg h0
  have hcast : (u : ZMod p) = (((u % (p : ℤ)).toNat : ℕ) : ZMod p) := by
    have e : u = u % (p : ℤ) + (p : ℤ) * (u / (p : ℤ)) := (Int.emod_add_ediv u p).symm
    calc (u : ZMod p) = ((u % (p : ℤ) + (p : ℤ) * (u / (p : ℤ)) : ℤ) : ZMod p) :=
          congrArg _ e
      _ = (((u % (p : ℤ)).toNat : ℕ) : ZMod p) := by
          rw [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero]
          exact (congrArg (fun z : ℤ => (z : ZMod p)) hr.symm).trans (Int.cast_natCast _)
  rw [hcast, NumberTheory.ZModChoiceFree.natCast_eq_zero_iff, Int.dvd_iff_emod_eq_zero]
  constructor
  · intro hd
    have : (u % (p : ℤ)).toNat < p := by omega
    have := Nat.eq_zero_of_dvd_of_lt hd this
    omega
  · intro h
    have : (u % (p : ℤ)).toNat = 0 := by omega
    rw [this]; exact Nat.dvd_zero p

theorem eqnModP_iff (W : WeierstrassCurve ℤ) (p : ℕ) [NeZero p] (x y : ℕ) :
    EqnModP W p ((x : ZMod p), (y : ZMod p)) ↔ CF.zmodz p (CF.eqnZ W x y) = true := by
  rw [CF.zmodz_iff, ← intCast_eq_zero_iff]
  unfold EqnModP CF.eqnZ
  push_cast
  constructor
  · intro h; linear_combination h
  · intro h; linear_combination h

theorem sumN_eq_sumRange (g : ℕ → ℕ) : ∀ m, CF.sumN g m = sumRange m g
  | 0 => rfl
  | m + 1 => by rw [sumRange_succ, ← sumN_eq_sumRange g m]; rfl

theorem ind_eq_ite (b : Bool) : CF.ind b = if b = true then 1 else 0 := by cases b <;> rfl

/-! ## The choice-free counts of `BSDCount` are the core counts -/

/-- **`cntW_eq`, constructively**: the literal count is the core count over `𝔽_p²`. -/
theorem cntW_eq_constructive (W : WeierstrassCurve ℤ) (p : ℕ) [NeZero p] :
    CF.cntW W p = count (EqnModP W p) := by
  rw [count_prod, sum_zmod_eq_sumRange]
  unfold CF.cntW
  rw [sumN_eq_sumRange]
  refine sumRange_congr fun x _ => ?_
  rw [count_zmod_eq_countRange, countRange_eq_sumRange]
  unfold CF.cntY
  rw [sumN_eq_sumRange]
  refine sumRange_congr fun y _ => ?_
  rw [ind_eq_ite]
  cases h : CF.zmodz p (CF.eqnZ W x y) with
  | true => rw [if_pos rfl, if_pos ((eqnModP_iff W p x y).2 h)]
  | false =>
    rw [if_neg (by decide), if_neg (fun e => absurd ((eqnModP_iff W p x y).1 e) (by rw [h]; decide))]

/-- **`apZ_eq`, constructively**: the choice-free `a_p` is `apC`. -/
theorem apZ_eq_constructive (W : WeierstrassCurve ℤ) (p : ℕ) [NeZero p] :
    CF.apZ W p = apC W p := by
  unfold CF.apZ apC pointCountC
  rw [cntW_eq_constructive, Int.natCast_add, Int.natCast_one]
  omega

theorem goodZ_ite (W : WeierstrassCurve ℤ) (p : ℕ) :
    (if CF.goodZ W p then (p : ℤ) else 0) = goodIndicator W p * p := by
  unfold goodIndicator
  cases Int.decidableDvd (p : ℤ) W.Δ with
  | isTrue h =>
    rw [if_pos h, Int.zero_mul]
    have : CF.goodZ W p = false := by
      cases hg : CF.goodZ W p with
      | false => rfl
      | true => exact absurd h ((CF.goodZ_iff W p).1 hg)
    rw [this]; rfl
  | isFalse h =>
    rw [if_neg h, Int.one_mul, if_pos ((CF.goodZ_iff W p).2 h)]

/-- **`apkZ_eq`, constructively.** -/
theorem apkZ_eq_constructive (W : WeierstrassCurve ℤ) (p : ℕ) [NeZero p] (k : ℕ) :
    CF.apkZ W p k = apkC W p k := by
  have h1 : CF.apZ W p = apkC W p 1 := by
    rw [apkC_one, dif_neg (NeZero.ne p), apZ_eq_constructive]
  have key : ∀ k, CF.apkZ W p k = apkC W p k ∧ CF.apkZ W p (k + 1) = apkC W p (k + 1) := by
    intro k
    induction k with
    | zero => exact ⟨by rw [CF.apkZ.eq_1, apkC_zero], by rw [CF.apkZ.eq_2, h1]⟩
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      rw [CF.apkZ.eq_3, apkC_add_two, ih.1, ih.2, goodZ_ite, h1]
  exact (key k).1

/-! ## Counterparts -/

theorem ap11_2_constructive : apC W11 2 = -2 := by rw [← apZ_eq_constructive]; decide
theorem ap11_3_constructive : apC W11 3 = -1 := by rw [← apZ_eq_constructive]; decide
theorem ap11_5_constructive : apC W11 5 = 1 := by rw [← apZ_eq_constructive]; decide
theorem ap11_7_constructive : apC W11 7 = -2 := by rw [← apZ_eq_constructive]; decide
theorem ap11_11_constructive : apC W11 11 = 1 := by rw [← apZ_eq_constructive]; decide

/-- `ap_sq_le_cf`, constructively: Hasse's bound for `apC` (from `CF.hasseZ`). -/
theorem ap_sq_le_cf_constructive (W : WeierstrassCurve ℤ) (p : ℕ) [NeZero p] (hp : IsPrime p)
    (hgood : ¬ (p : ℤ) ∣ W.Δ) : apC W p ^ 2 ≤ 4 * p := by
  rw [← apZ_eq_constructive]
  exact CF.hasseZ W hp hgood

/-- `apk_inv`, constructively: the determinant invariant of the good recursion for `apkC`. -/
theorem apk_inv_constructive (W : WeierstrassCurve ℤ) (p : ℕ) (hgood : ¬ (p : ℤ) ∣ W.Δ)
    (k : ℕ) : apkC W p (k + 1) ^ 2 - apkC W p 1 * apkC W p (k + 1) * apkC W p k +
      p * apkC W p k ^ 2 = (p : ℤ) ^ (k + 1) := by
  induction k with
  | zero => rw [apkC_zero]; ring
  | succ k ih =>
    have hrec : apkC W p (k + 2) = apkC W p 1 * apkC W p (k + 1) - p * apkC W p k := by
      rw [apkC_add_two]
      unfold goodIndicator; rw [if_neg hgood, Int.one_mul]
    rw [hrec, pow_succ]; linear_combination (p : ℤ) * ih

theorem ap_W17'_constructive {p : ℕ} [NeZero p] (hp : IsPrime p) (h1 : p % 4 = 1)
    (h17 : p ≠ 17) (a b : ℤ) (hab : (p : ℤ) = a ^ 2 + b ^ 2) (hb : b % 2 = 0)
    (h4 : (a + b) % 4 = 1) : apC CF.W17 p = 2 * CF.psiRe17 a b := by
  rw [← apZ_eq_constructive]
  exact CF.ap_W17 p hp h1 h17 a b hab hb h4

theorem ap_W41'_constructive {p : ℕ} [NeZero p] (hp : IsPrime p) :
    apC CF.W41 p = CF.chi41 p * apC CF.W32 p := by
  rw [← apZ_eq_constructive, ← apZ_eq_constructive]
  exact CF.ap_W41 hp

theorem ap_W800'_constructive {p : ℕ} [NeZero p] (hp : IsPrime p) :
    apC CF.W800 p = CF.chi5 p * apC CF.W32 p := by
  rw [← apZ_eq_constructive, ← apZ_eq_constructive]
  exact CF.ap_W800 hp

theorem countY_eq_constructive (p a b x : ℕ) : ∀ m : ℕ,
    PureReal.Hasse.countY p a b x m =
      sumRange m fun y => if PureReal.Hasse.onCurve p a b x y = true then 1 else 0
  | 0 => rfl
  | m + 1 => by
    rw [sumRange_succ, ← countY_eq_constructive p a b x m]
    change _ + cond (PureReal.Hasse.onCurve p a b x m) 1 0 = _
    cases PureReal.Hasse.onCurve p a b x m <;> rfl

theorem countXY_eq_constructive (p a b : ℕ) : ∀ m : ℕ,
    PureReal.Hasse.countXY p a b m = sumRange m fun x => PureReal.Hasse.countY p a b x p
  | 0 => rfl
  | m + 1 => by
    rw [sumRange_succ, ← countXY_eq_constructive p a b m]
    rfl

theorem onCurve_iff_constructive (p : ℕ) [NeZero p] (a b x y : ℕ) :
    PureReal.Hasse.onCurve p a b x y = true ↔
      ShortEq p (a : ZMod p) (b : ZMod p) ((x : ZMod p), (y : ZMod p)) := by
  unfold PureReal.Hasse.onCurve ShortEq
  rw [show ∀ m n : ℕ, Nat.beq m n = true ↔ m = n from
    fun m n => ⟨Nat.eq_of_beq_eq_true, fun h => h ▸ Nat.beq_refl m⟩,
    ← NumberTheory.ZModChoiceFree.natCast_eq_natCast_iff']
  push_cast
  constructor
  · intro h; linear_combination h
  · intro h; linear_combination h

/-- **`ptN_eq`, constructively**: PureReal's point count is the core count over `𝔽_p²`. -/
theorem ptN_eq_constructive (p : ℕ) [NeZero p] (a b : ℕ) :
    PureReal.Hasse.ptN p a b = shortCountC p (a : ZMod p) (b : ZMod p) + 1 := by
  unfold PureReal.Hasse.ptN PureReal.Hasse.affN shortCountC
  congr 1
  rw [count_prod, sum_zmod_eq_sumRange, countXY_eq_constructive]
  refine sumRange_congr fun x _ => ?_
  rw [countY_eq_constructive, count_zmod_eq_countRange, countRange_eq_sumRange]
  refine sumRange_congr fun y _ => ?_
  cases h : PureReal.Hasse.onCurve p a b x y with
  | true => rw [if_pos rfl, if_pos ((onCurve_iff_constructive p a b x y).1 h)]
  | false =>
    rw [if_neg (by decide), if_neg (fun e => absurd ((onCurve_iff_constructive p a b x y).2 e)
      (by rw [h]; decide))]

section Small
attribute [local instance high] TDLean.Core.Finite.decForall

/-- `small_two`, with the core count: Hasse's bound for every Weierstrass equation over `𝔽₂`. -/
theorem small_two_constructive : ∀ a₁ a₂ a₃ a₄ a₆ : ZMod 2,
    ((2 : ℤ) + 1 - cntZC 2 a₁ a₂ a₃ a₄ a₆) ^ 2 ≤ 4 * 2 := by decide

/-- `small_three`, with the core count. -/
theorem small_three_constructive : ∀ a₁ a₂ a₃ a₄ a₆ : ZMod 3,
    ((3 : ℤ) + 1 - cntZC 3 a₁ a₂ a₃ a₄ a₆) ^ 2 ≤ 4 * 3 := by decide

end Small

/-- `sum_zmod_eq_range`, constructively (for any `[Add M] [Zero M]`). -/
theorem sum_zmod_eq_range_constructive {M : Type} [Add M] [Zero M] (p : ℕ) [NeZero p]
    (f : ZMod p → M) : sum f = sumRange p fun i => f (i : ZMod p) :=
  sum_zmod_eq_sumRange p f

section Theta

/-- `0 : ℤ` through core's `OfNat` (with the analysis imports, instance search finds `Zero ℤ`
  through `Int.instNormedCommRing`, which uses choice). -/
local instance (priority := high) intZeroCore : Zero ℤ := ⟨(0 : ℤ)⟩

theorem tcS_eq_sumRange (f : ℕ → ℤ) : ∀ m, CF.tcS f m = sumRange m f
  | 0 => rfl
  | m + 1 => by rw [sumRange_succ, ← tcS_eq_sumRange f m]; rfl

/-- `thetaCoeff_eq_finset`, constructively: `c_n` is the iterated sum over the core interval
  `[−n, n]` of `ℤ`. -/
theorem thetaCoeff_eq_finset_constructive (n : ℕ) : CF.thetaCoeff n =
    sumIccInt (-(n : ℤ)) n fun a => sumIccInt (-(n : ℤ)) n fun c => CF.tcTerm n a c := by
  have hlen : ((n : ℤ) + 1 - -(n : ℤ)).toNat = 2 * n + 1 := by omega
  unfold CF.thetaCoeff
  rw [sumIccInt_eq_sumRange, hlen, tcS_eq_sumRange]
  refine sumRange_congr fun i _ => ?_
  rw [sumIccInt_eq_sumRange, hlen, tcS_eq_sumRange]
  refine sumRange_congr fun j _ => ?_
  have e1 : (i : ℤ) - n = -(n : ℤ) + i := by omega
  have e2 : (j : ℤ) - n = -(n : ℤ) + j := by omega
  rw [e1, e2]

end Theta

/-! ## Bridges (classical, as the originals) -/

theorem pointCount_eq_pointCountC (W : WeierstrassCurve ℤ) (p : ℕ) [NeZero p] :
    pointCount W p = pointCountC W p := by
  rw [pointCount, pointCountC, count_eq_card_filter]

theorem ap_eq_apC (W : WeierstrassCurve ℤ) (p : ℕ) [NeZero p] : ap W p = apC W p := by
  rw [ap, apC, pointCount_eq_pointCountC]

theorem apk_eq_apkC (W : WeierstrassCurve ℤ) (p : ℕ) : ∀ k, apk W p k = apkC W p k
  | 0 => by rw [apk.eq_1, apkC_zero]
  | 1 => by
    rw [apk.eq_2, apkC_one]
    by_cases h : p = 0
    · rw [dif_pos h, dif_pos h]
    · rw [dif_neg h, dif_neg h]
      haveI : NeZero p := ⟨h⟩
      exact ap_eq_apC W p
  | k + 2 => by
    rw [apk.eq_3, apkC_add_two, apk_eq_apkC W p 1, apk_eq_apkC W p (k + 1), apk_eq_apkC W p k]

theorem shortCount_eq_shortCountC (p : ℕ) [NeZero p] (A B : ZMod p) :
    shortCount p A B = shortCountC p A B := by
  rw [shortCount, shortCountC, count_eq_card_filter]

theorem cntZ_eq_cntZC (p : ℕ) [NeZero p] (a₁ a₂ a₃ a₄ a₆ : ZMod p) :
    cntZ p a₁ a₂ a₃ a₄ a₆ = cntZC p a₁ a₂ a₃ a₄ a₆ := by
  rw [cntZ, cntZC, count_eq_card_filter]

theorem ap11_2_of_constructive : ap W11 2 = -2 := by rw [ap_eq_apC]; exact ap11_2_constructive
theorem ap11_3_of_constructive : ap W11 3 = -1 := by rw [ap_eq_apC]; exact ap11_3_constructive
theorem ap11_5_of_constructive : ap W11 5 = 1 := by rw [ap_eq_apC]; exact ap11_5_constructive
theorem ap11_7_of_constructive : ap W11 7 = -2 := by rw [ap_eq_apC]; exact ap11_7_constructive
theorem ap11_11_of_constructive : ap W11 11 = 1 := by
  rw [ap_eq_apC]; exact ap11_11_constructive

theorem cntW_eq_of_constructive (W : WeierstrassCurve ℤ) (p : ℕ) [NeZero p] :
    CF.cntW W p = (Finset.univ.filter (EqnModP W p)).card := by
  rw [cntW_eq_constructive, count_eq_card_filter]

theorem apZ_eq_of_constructive (W : WeierstrassCurve ℤ) (p : ℕ) [NeZero p] :
    CF.apZ W p = ap W p := by
  rw [apZ_eq_constructive, ap_eq_apC]

theorem apkZ_eq_of_constructive (W : WeierstrassCurve ℤ) (p : ℕ) [NeZero p] (k : ℕ) :
    CF.apkZ W p k = apk W p k := by
  rw [apkZ_eq_constructive, apk_eq_apkC]

theorem ap_sq_le_cf_of_constructive (W : WeierstrassCurve ℤ) (p : ℕ) [NeZero p] (hp : p.Prime)
    (hgood : ¬ (p : ℤ) ∣ W.Δ) : ap W p ^ 2 ≤ 4 * p := by
  rw [ap_eq_apC]
  exact ap_sq_le_cf_constructive W p ((TDLean.Factor.EuclidLoop.isPrime_iff p).2 hp) hgood

theorem apk_inv_of_constructive (W : WeierstrassCurve ℤ) (p : ℕ) (hgood : ¬ (p : ℤ) ∣ W.Δ)
    (k : ℕ) : apk W p (k + 1) ^ 2 - apk W p 1 * apk W p (k + 1) * apk W p k +
      p * apk W p k ^ 2 = (p : ℤ) ^ (k + 1) := by
  rw [apk_eq_apkC, apk_eq_apkC, apk_eq_apkC]
  exact apk_inv_constructive W p hgood k

theorem ap_W17'_of_constructive {p : ℕ} [NeZero p] (hp : p.Prime) (h1 : p % 4 = 1)
    (h17 : p ≠ 17) (a b : ℤ) (hab : (p : ℤ) = a ^ 2 + b ^ 2) (hb : b % 2 = 0)
    (h4 : (a + b) % 4 = 1) : ap CF.W17 p = 2 * CF.psiRe17 a b := by
  rw [ap_eq_apC]
  exact ap_W17'_constructive ((TDLean.Factor.EuclidLoop.isPrime_iff p).2 hp) h1 h17 a b hab hb h4

theorem ap_W41'_of_constructive {p : ℕ} [NeZero p] (hp : p.Prime) :
    ap CF.W41 p = CF.chi41 p * ap CF.W32 p := by
  rw [ap_eq_apC, ap_eq_apC]
  exact ap_W41'_constructive ((TDLean.Factor.EuclidLoop.isPrime_iff p).2 hp)

theorem ap_W800'_of_constructive {p : ℕ} [NeZero p] (hp : p.Prime) :
    ap CF.W800 p = CF.chi5 p * ap CF.W32 p := by
  rw [ap_eq_apC, ap_eq_apC]
  exact ap_W800'_constructive ((TDLean.Factor.EuclidLoop.isPrime_iff p).2 hp)

theorem countY_eq_of_constructive (p a b x m : ℕ) :
    PureReal.Hasse.countY p a b x m =
      ∑ y ∈ Finset.range m, if PureReal.Hasse.onCurve p a b x y = true then 1 else 0 := by
  rw [countY_eq_constructive, sumRange_eq_sum_range]

theorem countXY_eq_of_constructive (p a b m : ℕ) :
    PureReal.Hasse.countXY p a b m = ∑ x ∈ Finset.range m, PureReal.Hasse.countY p a b x p := by
  rw [countXY_eq_constructive, sumRange_eq_sum_range]

theorem ptN_eq_of_constructive (p : ℕ) [NeZero p] (a b : ℕ) :
    PureReal.Hasse.ptN p a b = shortCount p (a : ZMod p) (b : ZMod p) + 1 := by
  rw [ptN_eq_constructive, shortCount_eq_shortCountC]

theorem small_two_of_constructive : ∀ a₁ a₂ a₃ a₄ a₆ : ZMod 2,
    ((2 : ℤ) + 1 - cntZ 2 a₁ a₂ a₃ a₄ a₆) ^ 2 ≤ 4 * 2 := fun a₁ a₂ a₃ a₄ a₆ => by
  rw [cntZ_eq_cntZC]; exact small_two_constructive a₁ a₂ a₃ a₄ a₆

theorem small_three_of_constructive : ∀ a₁ a₂ a₃ a₄ a₆ : ZMod 3,
    ((3 : ℤ) + 1 - cntZ 3 a₁ a₂ a₃ a₄ a₆) ^ 2 ≤ 4 * 3 := fun a₁ a₂ a₃ a₄ a₆ => by
  rw [cntZ_eq_cntZC]; exact small_three_constructive a₁ a₂ a₃ a₄ a₆

theorem sum_zmod_eq_range_of_constructive {M : Type} [AddCommMonoid M] (p : ℕ) [NeZero p]
    (f : ZMod p → M) : ∑ x : ZMod p, f x = ∑ i ∈ Finset.range p, f (i : ZMod p) := by
  rw [← sum_eq_finset_sum, sum_zmod_eq_range_constructive, sumRange_eq_sum_range]

theorem thetaCoeff_eq_finset_of_constructive (n : ℕ) : CF.thetaCoeff n =
    ∑ p ∈ Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n, CF.tcTerm n p.1 p.2 := by
  rw [thetaCoeff_eq_finset_constructive, Finset.sum_product]
  exact (sumIccInt_eq_sum_Icc _ _ _).trans
    (Finset.sum_congr rfl fun a _ => sumIccInt_eq_sum_Icc _ _ _)

end TDLean.Millennium.ConstructiveCount
