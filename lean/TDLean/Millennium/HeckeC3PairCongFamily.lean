import TDLean.Millennium.HeckeC3TorBridgeU
import TDLean.Millennium.HeckeC3AxisRoute

/-!
# `PairCong p` for every prime `p ≡ 1 (mod 8)` (consolidation step L3.4)

* **`localPC_family`**: for `p ≡ 1 (mod 8)` prime and every `F_off` datum `D`, `LocalPC p (fx D) (lcx D) m`
  (`m + 1 = 2(p/2)²`): each `r` with `r² ≡ −1 (mod p)` gets the local witness
  `HeckeC3TorBridgeU.localWit_of_torAct_u` (L3.3).
* **`pairCong_family`**: `IsPrime p → p % 8 = 1 → PairCong p`, with no further hypothesis: `RootPoly` from
  `HeckeC3AxisRoute.rootPoly_route` and `LocalPC` from `localPC_family` on the same datum, combined by
  `HeckeC3LocalPC.pairCong_of_localPC`.
* **`S_ne_family`**: `IsPrime p → p % 8 = 1 → (∀ x y, p ≠ x² + 32y²) → K41.S p ≠ (0, 0)`. Route C's global
  data are produced here: `a₀, b₀` by `BSD.CF.fermat_two_sq`, `r` by `HeckeC3AxisAn.r_exists` (reduced
  mod `p`). The only hypothesis left is the family condition `p ≠ x² + 32y²`, which is needed because
  `S_p = 0` does happen off the family.

Everything here is choice-free: the footprint is `[propext, Quot.sound]`.
-/

namespace TDLean.Millennium.HeckeC3PairCongFamily

open TDLean.Constructive
open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Millennium.HeckeC3FOff (FOffData fx lcx)
open TDLean.Millennium.HeckeC3LocalPC (LocalPC RootPoly pairCong_of_localPC')
open TDLean.Millennium.HeckeC3PairCong (PairCong S_ne_of_pairCong)
open TDLean.Millennium.HeckeC3Cx (one_le_of_p8 four_of_p8 odd_of_p8)
open TDLean.Millennium.HeckeC3Digit (per2_tP)
open TDLean.Millennium.BSD

/-! ## 1. `LocalPC` and `PairCong` at `p = 2P + 1` -/

section P

variable {P : ℕ} (hp : IsPrime (2 * P + 1)) (h8 : (2 * P + 1) % 8 = 1)

include hp h8 in
/-- **`LocalPC` on route C's family** (`p = 2P + 1`), for every `F_off` datum -/
theorem localPC_family' (Fd : FOffData P) {m : ℕ} (hmP : m + 1 = 2 * P * P) :
    LocalPC (2 * P + 1) (fx Fd) (lcx Fd) m := by
  intro r hrp hr
  have hr' : ((2 * P + 1 : ℕ) : ℤ) ∣ (r : ℤ) * r + 1 := by rw [← pow_two]; exact hr
  exact HeckeC3TorBridgeU.localWit_of_torAct_u hp (one_le_of_p8 h8 hp.1) (four_of_p8 h8) hr'
    (per2_tP hp h8) hrp Fd hmP

theorem pp_pred {P : ℕ} (hP : 1 ≤ P) : 2 * P * P - 1 + 1 = 2 * P * P :=
  Nat.sub_add_cancel (Nat.mul_le_mul (Nat.le_trans hP (Nat.le_mul_of_pos_left P (by decide))) hP)

include hp h8 in
/-- **`PairCong` on route C's family** (`p = 2P + 1`) -/
theorem pairCong_family' : PairCong (2 * P + 1) := by
  have hP := one_le_of_p8 h8 hp.1
  obtain ⟨Fd, hR⟩ := HeckeC3AxisRoute.rootPoly_route hp hP (pp_pred hP)
  exact pairCong_of_localPC' hp h8 hR (localPC_family' hp h8 Fd (pp_pred hP))

end P

/-! ## 2. The statements at a prime `p ≡ 1 (mod 8)` -/

/-- **L3.4: `LocalPC p (fx D) (lcx D) m`** for every prime `p ≡ 1 (mod 8)` and every `F_off` datum `D`. -/
theorem localPC_family {p : ℕ} (hp : IsPrime p) (h8 : p % 8 = 1) (Fd : FOffData (p / 2)) {m : ℕ}
    (hmP : m + 1 = 2 * (p / 2) * (p / 2)) : LocalPC p (fx Fd) (lcx Fd) m := by
  have hP2 := odd_of_p8 h8
  have hp' : IsPrime (2 * (p / 2) + 1) := by rw [← hP2]; exact hp
  have h8' : (2 * (p / 2) + 1) % 8 = 1 := by rw [← hP2]; exact h8
  have h := localPC_family' hp' h8' Fd hmP
  rwa [← hP2] at h

/-- **L3.4: `PairCong p` for every prime `p ≡ 1 (mod 8)`**, unconditionally. -/
theorem pairCong_family {p : ℕ} (hp : IsPrime p) (h8 : p % 8 = 1) : PairCong p := by
  obtain ⟨P, rfl⟩ : ∃ P, p = 2 * P + 1 := ⟨p / 2, odd_of_p8 h8⟩
  exact pairCong_family' hp h8

/-! ## 3. Route C's global data and `S_p ≠ 0` -/

/-- a square root of `−1` mod `p`, as a natural number below `p` -/
theorem sqrt_neg_one {p : ℕ} (hp : IsPrime p) (h8 : p % 8 = 1) :
    ∃ r : ℕ, r < p ∧ (p : ℤ) ∣ (r : ℤ) ^ 2 + 1 := by
  obtain ⟨a, b, ha, hb, hab⟩ := HeckeC3AxisRoute.two_sq_nat hp (by omega)
  obtain ⟨P, rfl⟩ : ∃ P, p = 2 * P + 1 := ⟨p / 2, odd_of_p8 h8⟩
  obtain ⟨z, hz⟩ := HeckeC3AxisAn.r_exists hp ha hb hab
  have hp0 : (0 : ℤ) < ((2 * P + 1 : ℕ) : ℤ) := by omega
  have hnn : 0 ≤ z % ((2 * P + 1 : ℕ) : ℤ) := Int.emod_nonneg z (by omega)
  have hlt : z % ((2 * P + 1 : ℕ) : ℤ) < ((2 * P + 1 : ℕ) : ℤ) := Int.emod_lt_of_pos z hp0
  have hn : ((z % ((2 * P + 1 : ℕ) : ℤ)).toNat : ℤ) = z % ((2 * P + 1 : ℕ) : ℤ) := Int.toNat_of_nonneg hnn
  have hzq : z = z % ((2 * P + 1 : ℕ) : ℤ) + ((2 * P + 1 : ℕ) : ℤ) * (z / ((2 * P + 1 : ℕ) : ℤ)) :=
    (Int.emod_add_mul_ediv z _).symm
  refine ⟨(z % ((2 * P + 1 : ℕ) : ℤ)).toNat, ?_, ?_⟩
  · omega
  · obtain ⟨c, hc⟩ := hz
    refine ⟨c - 2 * z * (z / ((2 * P + 1 : ℕ) : ℤ))
      + ((2 * P + 1 : ℕ) : ℤ) * (z / ((2 * P + 1 : ℕ) : ℤ)) ^ 2, ?_⟩
    rw [hn]
    linear_combination hc - (z + z % ((2 * P + 1 : ℕ) : ℤ)
      - ((2 * P + 1 : ℕ) : ℤ) * (z / ((2 * P + 1 : ℕ) : ℤ))) * hzq

/-- **`S_p ≠ 0` on route C's family**, choice-free: every prime `p ≡ 1 (mod 8)` with `p ≠ x² + 32y²`. -/
theorem S_ne_family {p : ℕ} (hp : IsPrime p) (h8 : p % 8 = 1) (hne : ∀ x y : ℕ, p ≠ x ^ 2 + 32 * y ^ 2) :
    K41.S p ≠ (0, 0) := by
  obtain ⟨a₀, b₀, hsum, hb2, hprim, -⟩ := CF.fermat_two_sq hp (by omega)
  obtain ⟨r, hrp, hr⟩ := sqrt_neg_one hp h8
  exact S_ne_of_pairCong hp h8 hne (pairCong_family hp h8) hsum hb2 hprim hrp hr

end TDLean.Millennium.HeckeC3PairCongFamily

/-! ## Axiom guards -/

/-- info: 'TDLean.Millennium.HeckeC3PairCongFamily.localPC_family'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3PairCongFamily.localPC_family'

/-- info: 'TDLean.Millennium.HeckeC3PairCongFamily.pairCong_family'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3PairCongFamily.pairCong_family'

/-- info: 'TDLean.Millennium.HeckeC3PairCongFamily.localPC_family' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3PairCongFamily.localPC_family

/-- info: 'TDLean.Millennium.HeckeC3PairCongFamily.pairCong_family' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3PairCongFamily.pairCong_family

/-- info: 'TDLean.Millennium.HeckeC3PairCongFamily.sqrt_neg_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3PairCongFamily.sqrt_neg_one

/-- info: 'TDLean.Millennium.HeckeC3PairCongFamily.S_ne_family' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3PairCongFamily.S_ne_family
