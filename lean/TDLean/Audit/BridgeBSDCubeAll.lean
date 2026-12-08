/-
  TDLean.Audit.BridgeBSDCubeAll -- **the functional equation with explicit root number of every cube sum
  `x³ + y³ = N`, from the finite-adelic local data** (classical; item F3).

  * **`cube_FE2_eps`** (`p ≡ 2 mod 9`): `sextic_FE_X` at `E = −27p²` reproduces
    `BridgeBSDCube2FE.cube_FE2` exactly, root number `ε = s₃ · λ̃₃(p) · λ_T(−√−3) = (−1)(−1)(1) = +1`
    computed from the local data (`BSDAdelCubeAll1.lamTm_Ec_kap`: `tameF p (−√−3)² = tameF p (−3) = 1`);
  * `FEAt W N ε`: the completed `L(W, s)` of conductor `N` with sign `ε`;
  * the two routes for `N = 2^a 3^j m` (`m` prime to 6, cube-free): **`cubeX_FE`** (`a = 0`, `y² + y = x³ + k`,
    via `BridgeBSDSexticAll.sextic_FE_X2`, so `N = 1`, conductor `27`, is included) and **`cubeD_FE`**
    (`a = 1, 2`, `y² = x³ + D`, `e₂(D) = 1`, via `sextic_FE`), with `ε = rootCS a j m` and conductor
    `condCS a j m` (`BSDAdelCubeAll2.epsX_CS`, `epsD_CS`); `minX_CS`, `minD_CS`: these are global minimal
    models of `Y² = X³ − 432N²` (`u = 1, 2, 3, 6` rescalings);
  * **`cube_FE_all`** (every cube-free `N > 0`), **`cube_FE_every`** (every `N ≠ 0`, via `N = c³N₀`),
    **`cube_FE_prime`** (primes `p ≥ 5`: `ε = +1` iff `p ≡ 1, 2, 5 mod 9`, conductor `9p²` iff `p ≡ 2, 7`),
    **`ledger_cubesum_FE`**: `ContFEHyp (EQ (−432N²))`.

  Classical (Audit only).
-/
import TDLean.Audit.BridgeBSDSexticAll
import TDLean.Millennium.BSDAdelCubeAll2

namespace TDLean.Audit.BridgeBSDCubeAll

set_option linter.style.longLine false
set_option linter.style.show false

open TDLean.Constructive TDLean.Audit.BridgeCx
open TDLean.Millennium.BSD
open TDLean.Audit.BSDHyp
open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Millennium.BSD.SX.CS.AD (SF6 tcond tW lam3X lamTm s3X f3X k3X e3X k3cX k3v lam3c chi3W
  lam3X_eq lam3c_int lamTm_Ec_kap)
open TDLean.Millennium.BSD.SX.CS (delC delK Ec kapW)
open TDLean.Audit.BridgeBSDSexticAll (sextic_FE_X2 ContFEHyp)
open TDLean.Audit.BridgeBSDSexticFE (QX sextic_FE_X sextic_FE sf6_27p2 tcond_27p2 v3_Ec tW_Ec)
open TDLean.Millennium.BSD.SX.CS.AD (ECS DCS rootCS condCS QCS bCS cCS v3E k3cb e2 e3c epsX_CS QX_ECS cls_ECS
  ECS_mod4 ECS_odd sf6_ECS epsD_CS QD_DCS cls_DCS e2_DCS sf6_DCS DCS_ne ECS_ne rootCS_val val_split)

/-! ## 1. `p ≡ 2 (mod 9)`: the root number `+1` from the local data -/

section Two

variable {p : ℕ} (hp : IsPrime p) (h5 : 5 ≤ p) (hp9 : p % 9 = 2)
include hp h5 hp9

theorem k3cX_EcK : k3cX (Ec p) = 2 := by
  unfold k3cX
  rw [(v3_Ec hp h5).2]
  have h9 : (p * p) % 9 = 4 := by rw [Nat.mul_mod, hp9]
  generalize p * p = m at h9 ⊢
  have : ((m : ℤ) % 9) = 4 := by omega
  unfold SX.e9
  rw [this]
  decide

theorem cls_EcK2 : s3X (Ec p) = -1 ∧ f3X (Ec p) = -kapW := by
  have hc := k3cX_EcK hp h5 hp9
  have hv := (v3_Ec hp h5).1
  exact ⟨by unfold s3X; rw [hc, hv]; rfl, by unfold f3X; rw [hc, hv]; decide⟩

/-- `λ̃₃(p) = χ₋₃(p) = −1` in the class `(2, 0)`. -/
theorem lam3X_EcK : lam3X (Ec p) (tW (Ec p)) = -1 := by
  have hE : Ec p ≠ 0 := Int.natAbs_pos.mp (by rw [SX.CS.Ec_natAbs]; positivity)
  rw [tW_Ec hp h5, lam3X_eq hE, k3cX_EcK hp h5 hp9, (v3_Ec hp h5).1,
    show ((p : ℕ) : SX.ZW) = (((p : ℤ)) : SX.ZW) from (Int.cast_natCast p).symm,
    lam3c_int (by decide) (by decide) (by omega)]
  unfold chi3W
  rw [if_neg (by omega)]

/-- **The root number of `x³ + y³ = p`, `p ≡ 2 (mod 9)`, from the local data**: `ε = +1`. -/
theorem eps_EcK {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (h : (ε : SX.ZW) = s3X (Ec p) * lam3X (Ec p) (tW (Ec p)) * lamTm (Ec p) (f3X (Ec p))) : ε = 1 := by
  obtain ⟨hs, hf⟩ := cls_EcK2 hp h5 hp9
  rw [hs, lam3X_EcK hp h5 hp9, hf, lamTm_Ec_kap h5] at h
  rcases hε with e | e
  · exact e
  · exfalso; rw [e] at h; revert h; decide

end Two

/-- **Acceptance (`p ≡ 2 mod 9`), with the root number**: `sextic_FE_X` at `E = −27p²` (class `(2, 0)`,
`κ₃ = √−3`, `Q = 3p`) gives exactly `BridgeBSDCube2FE.cube_FE2`: conductor `Q² = 9p²` and
`ε = s₃ λ̃₃(p) λ_T(−√−3) = (−1)(−1)(1) = +1`. -/
theorem cube_FE2_eps (p : ℕ) (hp : IsPrime p) (hp9 : p % 9 = 2) (hp2 : p ≠ 2) :
    ∃ Λ : ℂ → ℂ, Differentiable ℂ Λ ∧ (∀ s, Λ (2 - s) = Λ s) ∧
      ∀ s : ℂ, 3 / 2 < s.re →
        Λ s = ((Real.sqrt (9 * (p : ℝ) ^ 2) / (2 * Real.pi) : ℝ) : ℂ) ^ s * Complex.Gamma s *
          L (BSDSMinimal.WX (-(27 * (p : ℤ) ^ 2 + 1) / 4)) s := by
  have h5 := SX.CS.p_ge5K hp hp9 hp2
  have hE := BridgeBSDCube2FE.kC_eqK hp hp2
  obtain ⟨hk, he⟩ := BridgeBSDSexticFE.cls_EcK hp h5 hp9
  have hsf : SF6 (4 * BridgeBSDCubeFE.kC p + 1).natAbs := by
    rw [hE, SX.CS.Ec_natAbs]; exact sf6_27p2 hp h5
  have hQ : QX (Ec p) = 3 * p := by
    unfold QX; rw [he, SX.CS.Ec_natAbs, tcond_27p2 hp h5, pow_one]
  have h1 : k3X (4 * BridgeBSDCubeFE.kC p + 1) = false →
      R.Eqv (BridgeBSDCube2FE.scPK hp hp9 hp2).ℓ (R.lnat (2 * QX (4 * BridgeBSDCubeFE.kC p + 1) - 1) + delC) := by
    intro h; rw [hE, hk] at h; exact absurd h (by decide)
  have hK : k3X (4 * BridgeBSDCubeFE.kC p + 1) = true →
      R.Eqv (BridgeBSDCube2FE.scPK hp hp9 hp2).ℓ (R.lnat (2 * QX (4 * BridgeBSDCubeFE.kC p + 1) - 1) + delK) := by
    intro _
    rw [hE, hQ]
    have e := eqv_iff.1 (SX.CS.shiftLK hp hp9 hp2 (R.ofQ 0))
    refine eqv_iff.2 ?_
    rw [show 2 * (3 * p) - 1 = 2 * (p * 3) - 1 by ring_nf]
    show toReal (SX.CS.ellK p) = _
    generalize SX.CS.ellK p = X at e ⊢
    generalize R.lnat (2 * (p * 3) - 1) = Y at e ⊢
    generalize delK = d at e ⊢
    rw [toReal_add, toReal_neg, toReal_neg, toReal_add, toReal_neg, toReal_add, toReal_neg] at e
    rw [toReal_add]
    linarith
  obtain ⟨ε, hε, hεu, Λ, hd, hfe, hL⟩ := sextic_FE_X (BridgeBSDCubeFE.kC p) hsf _ h1 hK
  rw [hE] at hεu
  have hε1 := eps_EcK hp h5 hp9 hε hεu
  refine ⟨Λ, hd, fun s => by rw [hfe, hε1]; simp, fun s hs' => ?_⟩
  rw [hL s hs', hE, hk, if_pos rfl, hQ]
  have e : (((3 * p : ℕ) : ℝ)) ^ 2 = 9 * (p : ℝ) ^ 2 := by push_cast; ring
  rw [e]
  rfl

/-! ## 2. The functional equation as a ledger predicate -/

/-- **`L(W, s)` has a completed `L`-function of conductor `N` and root number `ε`**:
`Λ(s) = (√N/2π)^s Γ(s) L(W, s)` on `Re s > 3/2` extends to an entire `Λ` with `Λ(2 − s) = ε Λ(s)`. -/
def FEAt (W : WeierstrassCurve ℤ) (N : ℕ) (ε : ℤ) : Prop :=
  ∃ Λ : ℂ → ℂ, Differentiable ℂ Λ ∧ (∀ s, Λ (2 - s) = (ε : ℂ) * Λ s) ∧
    ∀ s : ℂ, 3 / 2 < s.re →
      Λ s = ((Real.sqrt (N : ℝ) / (2 * Real.pi) : ℝ) : ℂ) ^ s * Complex.Gamma s * L W s

/-! ## 3. The two routes -/

/-- `k` with `4k + 1 = E`: the model `y² + y = x³ + k` of `x³ + y³ = 3^j m`. -/
def kCS (j m : ℕ) : ℤ := (ECS j m - 1) / 4

theorem kCS_eq {j m : ℕ} (h2 : m % 2 = 1) : 4 * kCS j m + 1 = ECS j m := by
  have := ECS_mod4 h2 j; unfold kCS; omega

theorem condCS_real (a j m : ℕ) {b : Bool} (hb : b = k3cb (cCS a m) (bCS j)) :
    (if b then (QCS a j m : ℝ) ^ 2 else 3 * (QCS a j m : ℝ) ^ 2) = (condCS a j m : ℝ) := by
  unfold condCS
  rw [← hb]
  cases b
  · rw [if_neg (by decide), if_neg (by decide)]; push_cast; ring
  · rw [if_pos rfl, if_pos rfl]; push_cast; ring

theorem eps_of_ZW {ε r : ℤ} (h : (ε : SX.ZW) = (r : SX.ZW)) : ε = r := by
  have := congrArg SX.ZW.re h
  rwa [SX.ZW.re_intCast, SX.ZW.re_intCast] at this

section Routes

variable {m : ℕ} (hm : 0 < m) (h2 : m % 2 = 1) (h3 : m % 3 ≠ 0) (hcf : ∀ l, IsPrime l → ¬ l ^ 3 ∣ m)
include hm h2 h3 hcf

/-- **Route `λ̃_E` (`a = 0`)**: the functional equation of `y² + y = x³ + k`, `4k + 1 = E(j, m)`, with
conductor `condCS 0 j m` and root number `rootCS 0 j m` (via `sextic_FE_X2`: no bound on `Q`). -/
theorem cubeX_FE (j : ℕ) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ε = rootCS 0 j m ∧ FEAt (BSDSMinimal.WX (kCS j m)) (condCS 0 j m) ε := by
  have hk := kCS_eq (j := j) h2
  have hQX : QX (ECS j m) = QCS 0 j m := QX_ECS hm h2 h3 j
  have hsf : SF6 (4 * kCS j m + 1).natAbs := by rw [hk]; exact sf6_ECS hm hcf j
  obtain ⟨ε, hε, hεu, Λ, hd, hfe, hL⟩ := sextic_FE_X2 (kCS j m) hsf
  rw [hk, epsX_CS hm h2 h3] at hεu
  refine ⟨ε, hε, eps_of_ZW hεu, Λ, hd, hfe, fun s hs => ?_⟩
  rw [hL s hs, hk, hQX, condCS_real 0 j m (cls_ECS hm h2 h3 j).2.2.1]
  rfl

/-- **Route `e₂ = 1` (`a = 1, 2`)**: the functional equation of `y² = x³ + D(a, j, m)`, conductor
`condCS a j m`, root number `rootCS a j m` (here `Q ≥ 6` always). -/
theorem cubeD_FE {a : ℕ} (ha : a = 1 ∨ a = 2) (j : ℕ) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ε = rootCS a j m ∧ FEAt (SX.ED (DCS a j m)) (condCS a j m) ε := by
  have hD := DCS_ne hm a j
  have h0 : e2 (DCS a j m) ≠ 0 := by rw [e2_DCS ha h2]; decide
  have hQD := QD_DCS ha hm h2 h3 j
  have hQ : 6 ≤ 2 ^ e2 (DCS a j m) * (3 ^ SX.CS.AD.e3 (DCS a j m) * tcond (DCS a j m).natAbs) := by
    rw [hQD]
    have ha0 : a ≠ 0 := by rcases ha with rfl | rfl <;> decide
    unfold QCS
    rw [if_neg ha0]
    have h3e : 3 ≤ 3 ^ e3c (bCS j) := Nat.le_self_pow (by unfold e3c; split_ifs <;> decide) 3
    have ht := SX.CS.AD.tcond_pos m
    have := Nat.mul_le_mul h3e ht
    omega
  obtain ⟨ε, hε, hεu, Λ, hd, hfe, hL⟩ := sextic_FE hD h0 (sf6_DCS hm hcf j) hQ
  rw [epsD_CS ha hm h2 h3] at hεu
  refine ⟨ε, hε, eps_of_ZW hεu, Λ, hd, hfe, fun s hs => ?_⟩
  rw [hL s hs, hQD, condCS_real a j m (cls_DCS ha hm h3 j).2.2.1]

end Routes

/-! ## 4. Minimal models -/

theorem isPrime_of_prime {p : ℕ} (hp : p.Prime) : IsPrime p := Nat.prime_def.mp hp

/-- `2^i 3^k m²` (`i, k ≤ 5`, `m` prime to `6` and cube-free) is sixth-power free. -/
theorem sixfree_CS {i k m : ℕ} (hi : i ≤ 5) (hk : k ≤ 5) (hm : 0 < m) (h2 : m % 2 = 1) (h3 : m % 3 ≠ 0)
    (hcf : ∀ l, IsPrime l → ¬ l ^ 3 ∣ m) :
    BSDSMinimal.SixthPowerFree (-((2 ^ i * 3 ^ k * (m * m) : ℕ) : ℤ)) := by
  intro p hp hd
  have hd' : p ^ 6 ∣ 2 ^ i * 3 ^ k * (m * m) := by
    have := Int.natAbs_dvd_natAbs.mpr hd
    rwa [Int.natAbs_pow, Int.natAbs_natCast, Int.natAbs_neg, Int.natAbs_natCast] at this
  have hmm2 : (m * m) % 2 = 1 := by rw [Nat.mul_mod, h2]
  have hmm3 : ¬ 3 ∣ m * m := fun h => by
    rcases (Nat.Prime.dvd_mul Nat.prime_three).mp h with h' | h' <;> exact h3 (Nat.mod_eq_zero_of_dvd h')
  by_cases hp2 : p = 2
  · subst hp2
    have h1 : 2 ^ i * 2 ^ (6 - i) ∣ 2 ^ i * (3 ^ k * (m * m)) := by
      rw [← pow_add, show i + (6 - i) = 6 by omega, ← Nat.mul_assoc]; exact hd'
    have h2' := Nat.dvd_of_mul_dvd_mul_left (by positivity) h1
    have h3' : 2 ∣ 3 ^ k * (m * m) := Nat.dvd_trans (dvd_pow_self 2 (by omega)) h2'
    rcases (Nat.Prime.dvd_mul Nat.prime_two).mp h3' with h | h
    · exact absurd (Nat.Prime.dvd_of_dvd_pow Nat.prime_two h) (by decide)
    · omega
  by_cases hp3 : p = 3
  · subst hp3
    have h1 : 3 ^ k * 3 ^ (6 - k) ∣ 3 ^ k * (2 ^ i * (m * m)) := by
      rw [← pow_add, show k + (6 - k) = 6 by omega]
      have e : 3 ^ k * (2 ^ i * (m * m)) = 2 ^ i * 3 ^ k * (m * m) := by ring
      rw [e]; exact hd'
    have h2' := Nat.dvd_of_mul_dvd_mul_left (by positivity) h1
    have h3' : 3 ∣ 2 ^ i * (m * m) := Nat.dvd_trans (dvd_pow_self 3 (by omega)) h2'
    rcases (Nat.Prime.dvd_mul Nat.prime_three).mp h3' with h | h
    · exact absurd (Nat.Prime.dvd_of_dvd_pow Nat.prime_three h) (by decide)
    · exact hmm3 h
  have h5 : 5 ≤ p := by
    have := hp.two_le
    rcases Nat.lt_or_ge p 5 with h | h
    · exfalso
      have e : p = 4 := by omega
      subst e; exact absurd hp (by decide)
    · exact h
  exact SX.CS.AD.sf6_sq (u := 2 ^ i * 3 ^ k) hm (fun l hl hd => SX.CS.AD.lt5_of_dvd23 hl hd) hcf p
    (isPrime_of_prime hp) h5 hd'

theorem v3E_le (j : ℕ) : v3E j ≤ 5 := by unfold v3E; split_ifs <;> decide

theorem ECS_eq (j m : ℕ) : ECS j m = -((3 ^ v3E j * (m * m) : ℕ) : ℤ) := rfl

/-- `−432 N² = c⁶ · 16E` with `c = 1` (`j ≤ 1`) or `c = 3` (`j = 2`). -/
theorem cube_X_rel {j : ℕ} (hj : j ≤ 2) (m : ℕ) :
    -432 * ((3 ^ j * m : ℕ) : ℤ) ^ 2 = (if j = 2 then 3 else 1) ^ 6 * (16 * ECS j m) := by
  unfold ECS v3E
  rcases Nat.lt_or_ge j 1 with h | h
  · rw [show j = 0 by omega]; push_cast; ring
  rcases Nat.lt_or_ge j 2 with h' | h'
  · rw [show j = 1 by omega]; push_cast; ring
  · rw [show j = 2 by omega]; push_cast; ring

/-- `−432 N² = c⁶ · D` with `c = 2` (`j ≤ 1`) or `c = 6` (`j = 2`), `N = 2^a 3^j m`. -/
theorem cube_D_rel {a j : ℕ} (ha : a = 1 ∨ a = 2) (hj : j ≤ 2) (m : ℕ) :
    -432 * ((2 ^ a * 3 ^ j * m : ℕ) : ℤ) ^ 2 = (if j = 2 then 6 else 2) ^ 6 * DCS a j m := by
  unfold DCS ECS v3E
  rcases ha with rfl | rfl <;>
  · rcases Nat.lt_or_ge j 1 with h | h
    · rw [show j = 0 by omega]; push_cast; ring
    rcases Nat.lt_or_ge j 2 with h' | h'
    · rw [show j = 1 by omega]; push_cast; ring
    · rw [show j = 2 by omega]; push_cast; ring

theorem EQ_scale {c : ℤ} (hc : c ≠ 0) {W : WeierstrassCurve ℤ} {D : ℤ} (h : IsMinimalModel W (BSDSMinimal.EQ D)) :
    IsMinimalModel W (BSDSMinimal.EQ (c ^ 6 * D)) := by
  rw [← BridgeBSDSexticGap.EQ_change c hc D]
  exact (BridgeBSDSexticGap.isMinimalModel_smul _).2 h

section Min

variable {m : ℕ} (hm : 0 < m) (h2 : m % 2 = 1) (h3 : m % 3 ≠ 0) (hcf : ∀ l, IsPrime l → ¬ l ^ 3 ∣ m)
include hm h2 h3 hcf

/-- **`y² + y = x³ + k(j, m)` is a global minimal model of `x³ + y³ = 3^j m`.** -/
theorem minX_CS {j : ℕ} (hj : j ≤ 2) :
    IsMinimalModel (BSDSMinimal.WX (kCS j m)) (BSDSMinimal.EQ (-432 * ((3 ^ j * m : ℕ) : ℤ) ^ 2)) := by
  have hk := kCS_eq (j := j) h2
  have e16 : 64 * kCS j m + 16 = -((2 ^ 4 * 3 ^ v3E j * (m * m) : ℕ) : ℤ) := by
    rw [show 64 * kCS j m + 16 = 16 * (4 * kCS j m + 1) by ring, hk, ECS_eq]; push_cast; ring
  have h6 := sixfree_CS (i := 4) (k := v3E j) (by decide) (v3E_le j) hm h2 h3 hcf
  rw [← e16] at h6
  have hW := BSDSMinimal.WX_minimal (kCS j m) h6
  rw [cube_X_rel hj, show 16 * ECS j m = 64 * kCS j m + 16 by rw [← hk]; ring]
  exact EQ_scale (by split_ifs <;> decide) hW

/-- **`y² = x³ + D(a, j, m)` is a global minimal model of `x³ + y³ = 2^a 3^j m`** (`a = 1, 2`). -/
theorem minD_CS {a j : ℕ} (ha : a = 1 ∨ a = 2) (hj : j ≤ 2) :
    IsMinimalModel (SX.ED (DCS a j m)) (BSDSMinimal.EQ (-432 * ((2 ^ a * 3 ^ j * m : ℕ) : ℤ) ^ 2)) := by
  have eD : DCS a j m = -((2 ^ (2 * (a - 1)) * 3 ^ v3E j * (m * m) : ℕ) : ℤ) := by
    unfold DCS; rw [ECS_eq]; push_cast; ring
  have h6 := sixfree_CS (i := 2 * (a - 1)) (k := v3E j) (by rcases ha with rfl | rfl <;> decide) (v3E_le j)
    hm h2 h3 hcf
  rw [← eD] at h6
  have hex : ¬ DCS a j m % 64 = 16 := by
    have hE := ECS_odd h2 j
    unfold DCS
    rcases ha with rfl | rfl
    · intro h; norm_num at h; omega
    · intro h; norm_num at h; omega
  have hW := BSDSMinimal.ED_minimal _ (DCS_ne hm a j) h6 hex
  rw [cube_D_rel ha hj]
  exact EQ_scale (by split_ifs <;> decide) hW

end Min

/-! ## 5. Every cube-free `N` -/

theorem tcond_ge5 {m : ℕ} (hm : 1 < m) (h2 : m % 2 = 1) (h3 : m % 3 ≠ 0) : 5 ≤ tcond m := by
  have hm2 : 2 ≤ m := hm
  have hlp := TDLean.Factor.EuclidLoop.lf_prime hm2
  obtain ⟨hl2, hld, -⟩ := TDLean.Factor.EuclidLoop.lf_spec hm2
  obtain ⟨e, m', hm', hlm, hnm⟩ := val_split hl2 m m (le_refl _) (by omega)
  have he : 1 ≤ e := by
    rcases Nat.eq_zero_or_pos e with h | h
    · exfalso; rw [h, pow_zero, Nat.one_mul] at hnm; exact hlm (hnm ▸ hld)
    · exact h
  have h5 : 5 ≤ TDLean.Factor.EuclidLoop.lf m := by
    rcases SX.CS.AD.prime_cases hlp with h | h | h
    · exfalso; rw [h] at hld; omega
    · exfalso; rw [h] at hld; exact h3 (Nat.mod_eq_zero_of_dvd hld)
    · exact h
  rw [SX.CS.AD.tcond_peel hm2 rfl he hnm hlm hm', if_pos h5]
  have := SX.CS.AD.tcond_pos m'
  calc 5 ≤ TDLean.Factor.EuclidLoop.lf m := h5
    _ ≤ _ := Nat.le_mul_of_pos_right _ this

/-- Every cube-free `N > 0` is `2^a 3^j m` with `a, j ≤ 2`, `m` prime to `6` and cube-free. -/
theorem decomp_CS {N : ℕ} (hN : 0 < N) (hcf : ∀ l, IsPrime l → ¬ l ^ 3 ∣ N) :
    ∃ a j m, N = 2 ^ a * 3 ^ j * m ∧ a ≤ 2 ∧ j ≤ 2 ∧ 0 < m ∧ m % 2 = 1 ∧ m % 3 ≠ 0 ∧
      ∀ l, IsPrime l → ¬ l ^ 3 ∣ m := by
  obtain ⟨a, N1, hN1, h2, e1⟩ := val_split (l := 2) (by decide) N N (le_refl _) hN
  obtain ⟨j, m, hm, h3, e2⟩ := val_split (l := 3) (by decide) N1 N1 (le_refl _) hN1
  have hNm : N = 2 ^ a * 3 ^ j * m := by rw [e1, e2]; ring
  have hmN : m ∣ N := ⟨2 ^ a * 3 ^ j, by rw [hNm]; ring⟩
  refine ⟨a, j, m, hNm, ?_, ?_, hm, ?_, fun h => h3 (Nat.dvd_of_mod_eq_zero h), fun l hl hd => hcf l hl (Nat.dvd_trans hd hmN)⟩
  · rcases Nat.lt_or_ge a 3 with h | h
    · omega
    · exfalso
      exact hcf 2 SX.isPrime2 (Nat.dvd_trans (pow_dvd_pow 2 h) ⟨3 ^ j * m, by rw [hNm]; ring⟩)
  · rcases Nat.lt_or_ge j 3 with h | h
    · omega
    · exfalso
      exact hcf 3 SX.isPrime3 (Nat.dvd_trans (pow_dvd_pow 3 h) ⟨2 ^ a * m, by rw [hNm]; ring⟩)
  · have hm2 : ¬ 2 ∣ m := fun h => h2 (Nat.dvd_trans h ⟨3 ^ j, by rw [e2]; ring⟩)
    rcases Nat.mod_two_eq_zero_or_one m with h | h
    · exact absurd (Nat.dvd_of_mod_eq_zero h) hm2
    · exact h

/-- **F3: the functional equation of every cube sum `x³ + y³ = N`, `N > 1` cube-free**, from the
finite-adelic local data: with `N = 2^a 3^j m` (`m` prime to `6`), some global minimal model `W` of
`Y² = X³ − 432N²` has `Λ(s) = (√C/2π)^s Γ(s) L(W, s)` entire with `Λ(2 − s) = ε Λ(s)`, where

* `C = condCS a j m = 4^{[a>0]} · (1 or 3) · (3^{e₃} tcond m)²` (`1` iff `3 ∤ N` and `4^a m² ≡ ±2 mod 9`),
* `ε = rootCS a j m = s₃(c, b) χ₋₃(2^{[a>0]} tcond m)` (`b = 0, 2, 1` for `j = 0, 1, 2`,
  `c = e₉(4^a m²) mod 3`).

`W = y² + y = x³ + k` (`a = 0`, `4k + 1 = −3^{v} m²`) or `y² = x³ + D` (`a > 0`, `D = 4^{a−1}·(−3^{v} m²)`).
`N = 1` included (conductor `27`, `ε = +1`, through the dilated scale of `sextic_FE_X2`). -/
theorem cube_FE_all {N : ℕ} (hN : 0 < N) (hcf : ∀ l, IsPrime l → ¬ l ^ 3 ∣ N) :
    ∃ a j m, N = 2 ^ a * 3 ^ j * m ∧ a ≤ 2 ∧ j ≤ 2 ∧ m % 2 = 1 ∧ m % 3 ≠ 0 ∧
      ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (BSDSMinimal.EQ (-432 * (N : ℤ) ^ 2)) ∧
        ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ε = rootCS a j m ∧ FEAt W (condCS a j m) ε := by
  obtain ⟨a, j, m, hNm, ha, hj, hm, h2, h3, hcfm⟩ := decomp_CS hN hcf
  refine ⟨a, j, m, hNm, ha, hj, h2, h3, ?_⟩
  have hNc : (N : ℤ) = ((2 ^ a * 3 ^ j * m : ℕ) : ℤ) := by rw [hNm]
  rcases Nat.eq_zero_or_pos a with h0 | hpos
  · subst h0
    have hN' : (N : ℤ) = ((3 ^ j * m : ℕ) : ℤ) := by rw [hNc]; push_cast; ring
    obtain ⟨ε, hε, hr, hF⟩ := cubeX_FE hm h2 h3 hcfm j
    exact ⟨BSDSMinimal.WX (kCS j m), by rw [hN']; exact minX_CS hm h2 h3 hcfm hj, ε, hε, hr, hF⟩
  · have ha' : a = 1 ∨ a = 2 := by
      rcases Nat.lt_or_ge a 2 with h | h
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    obtain ⟨ε, hε, hr, hF⟩ := cubeD_FE hm h2 h3 hcfm ha' j
    exact ⟨SX.ED (DCS a j m), by rw [hNc]; exact minD_CS hm h2 h3 hcfm ha' hj, ε, hε, hr, hF⟩

/-- **The ledger**: `ContFEHyp` for every cube sum `x³ + y³ = N`, `N > 0` cube-free, with the conductor
`condCS` and the sign `rootCS` explicit. -/
theorem ledger_cubesum_FE {N : ℕ} (hN : 0 < N) (hcf : ∀ l, IsPrime l → ¬ l ^ 3 ∣ N) :
    ContFEHyp (BSDSMinimal.EQ (-432 * (N : ℤ) ^ 2)) := by
  obtain ⟨a, j, m, -, -, -, -, -, W, hW, ε, hε, -, Λ, hd, hfe, hL⟩ := cube_FE_all hN hcf
  refine ⟨W, hW, condCS a j m, ?_, ε, hε, Λ, hd, hfe, hL⟩
  have hQ : 0 < QCS a j m := by
    unfold QCS
    exact Nat.mul_pos (by split_ifs <;> decide) (Nat.mul_pos (Nat.pow_pos (by decide)) (SX.CS.AD.tcond_pos m))
  unfold condCS
  split_ifs
  · exact Nat.pow_pos hQ
  · exact Nat.mul_pos (by decide) (Nat.pow_pos hQ)

/-- **Primes**: `x³ + y³ = p`, `p ≥ 5`, has conductor `9p²` (`p ≡ 2, 7 mod 9`) or `27p²` and root number
`+1` (`p ≡ 1, 2, 5 mod 9`) or `−1` (`p ≡ 4, 7, 8`), at the minimal model `y² + y = x³ − (27p² + 1)/4`. -/
theorem cube_FE_prime {p : ℕ} (hp : IsPrime p) (h5 : 5 ≤ p) :
    FEAt (BSDSMinimal.WX (-(27 * (p : ℤ) ^ 2 + 1) / 4))
      (if p % 9 = 2 ∨ p % 9 = 7 then 9 * p ^ 2 else 27 * p ^ 2)
      (if p % 9 = 1 ∨ p % 9 = 2 ∨ p % 9 = 5 then 1 else -1) := by
  have hp2 : p % 2 = 1 := CF.prime_odd hp (by omega)
  have hp3 : p % 3 ≠ 0 := fun h => by
    rcases hp.2 3 (Nat.dvd_of_mod_eq_zero h) with e | e <;> omega
  have hcf : ∀ l, IsPrime l → ¬ l ^ 3 ∣ p := fun l hl hd => by
    rcases hp.2 l (Nat.dvd_trans (dvd_pow_self l (by decide)) hd) with e | e
    · have := hl.1; omega
    · subst e
      have h := Nat.le_of_dvd (by omega) hd
      have h25 : 25 ≤ l ^ 2 := by nlinarith
      have e3 : l ^ 3 = l * l ^ 2 := by ring
      rw [e3] at h
      nlinarith
  obtain ⟨ε, -, hr, hF⟩ := cubeX_FE (m := p) (by omega) hp2 hp3 hcf 0
  obtain ⟨hr', hc'⟩ := SX.CS.AD.rootCS_prime hp h5
  have hk : kCS 0 p = -(27 * (p : ℤ) ^ 2 + 1) / 4 := by
    unfold kCS ECS v3E; rw [if_pos rfl]; push_cast; congr 1; ring
  rw [hr, hr', hc', hk] at hF
  exact hF


/-! ## 6. Every `N ≠ 0`: the cube-free part -/

/-- `N = c³ N₀` with `N₀` cube-free. -/
theorem cubefree_part : ∀ N : ℕ, 0 < N → ∃ c N₀ : ℕ, 0 < c ∧ 0 < N₀ ∧ N = c ^ 3 * N₀ ∧
    ∀ l, IsPrime l → ¬ l ^ 3 ∣ N₀ := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro hN
    by_cases h : ∀ l, IsPrime l → ¬ l ^ 3 ∣ N
    · exact ⟨1, N, by decide, hN, by ring, h⟩
    · push_neg at h
      obtain ⟨l, hl, k, hk⟩ := h
      have hl2 := hl.1
      have hk0 : 0 < k := Nat.pos_of_ne_zero (fun e => by rw [e, Nat.mul_zero] at hk; omega)
      have h8 : 8 ≤ l ^ 3 := by
        have := Nat.pow_le_pow_left hl2 3; simpa using this
      have hlt : k < N := by rw [hk]; nlinarith
      obtain ⟨c, N₀, hc, hN₀, e, hcf⟩ := ih k hlt hk0
      exact ⟨l * c, N₀, Nat.mul_pos (by omega) hc, hN₀, by rw [hk, e]; ring, hcf⟩

/-- **The functional equation with explicit root number of every cube sum `x³ + y³ = N`, `N ≠ 0`**:
`|N| = c³ · 2^a 3^j m` (`m` prime to `6`, cube-free), and some global minimal model of
`Y² = X³ − 432N²` has conductor `condCS a j m` and root number `rootCS a j m`. -/
theorem cube_FE_every (N : ℤ) (hN : N ≠ 0) :
    ∃ c a j m : ℕ, N.natAbs = c ^ 3 * (2 ^ a * 3 ^ j * m) ∧ a ≤ 2 ∧ j ≤ 2 ∧ m % 2 = 1 ∧ m % 3 ≠ 0 ∧
      ∃ W : WeierstrassCurve ℤ, IsMinimalModel W (BSDSMinimal.EQ (-432 * N ^ 2)) ∧
        ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ε = rootCS a j m ∧ FEAt W (condCS a j m) ε := by
  obtain ⟨c, N₀, hc, hN₀, e, hcf⟩ := cubefree_part N.natAbs (Int.natAbs_pos.mpr hN)
  obtain ⟨a, j, m, hNm, ha, hj, h2, h3, W, hW, ε, hε, hr, hF⟩ := cube_FE_all hN₀ hcf
  refine ⟨c, a, j, m, by rw [e, hNm], ha, hj, h2, h3, W, ?_, ε, hε, hr, hF⟩
  have hsq : N ^ 2 = ((N.natAbs : ℕ) : ℤ) ^ 2 := (Int.natAbs_sq N).symm
  have e' : -432 * N ^ 2 = (c : ℤ) ^ 6 * (-432 * (N₀ : ℤ) ^ 2) := by rw [hsq, e]; push_cast; ring
  rw [e']
  exact EQ_scale (by exact_mod_cast hc.ne') hW

end TDLean.Audit.BridgeBSDCubeAll

/-- info: 'TDLean.Audit.BridgeBSDCubeAll.cube_FE2_eps' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDCubeAll.cube_FE2_eps

/-- info: 'TDLean.Audit.BridgeBSDCubeAll.cube_FE_all' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDCubeAll.cube_FE_all

/-- info: 'TDLean.Audit.BridgeBSDCubeAll.ledger_cubesum_FE' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDCubeAll.ledger_cubesum_FE

/-- info: 'TDLean.Audit.BridgeBSDCubeAll.cube_FE_prime' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDCubeAll.cube_FE_prime

/-- info: 'TDLean.Audit.BridgeBSDCubeAll.cube_FE_every' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDCubeAll.cube_FE_every
