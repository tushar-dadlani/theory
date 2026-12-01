import TDLean.Millennium.BSD41ThetaQ3
import TDLean.Millennium.BSD800LOneCx4
import TDLean.Millennium.BSD41LTwoCx

/-!
# BSD rank 2, `y² = x³ − 1681x`: the sign table of `c41 n` for `n ≤ 250`, choice-free

`c41 n = χ₄₁(n) aₙ(32a2)` and `aₙ(32a2) = Σ_{a ≡ 1 (4), a² + 4c² = n} (−1)^c a` (`CF.aN_W32_eq`).
* `thetaCoeff_box16_41`: for `1 ≤ n ≤ 288` the box `[−n, n]²` of `CF.thetaCoeff n` shrinks to `[−16, 16]²`
  (`CF.tcBox_reindex` along the identity), so each value is a `1089`-cell kernel computation;
* `c41_mod4_41`: `c41 n = 0` unless `n ≡ 1 mod 4`;
* **`hneg41`**: `c41 n ≥ −tN41 n` for `2 ≤ n ≤ 250`, `tN41` the twenty-three `n ≤ 250` with `c41 n < 0`, at
  `−c41 n` (`decide +kernel`, in four blocks of sixteen residues `n ≡ 1 mod 4`).

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q

/-- `x² ≤ 288 → |x| ≤ 16`. -/
theorem tcIn16_41 {x : Int} (h : x ^ 2 ≤ 288) : CF.tcIn 16 x := by
  unfold CF.tcIn
  rw [sq] at h
  constructor
  · by_cases hx : x ≤ -17
    · have h1 : 17 * 17 ≤ (-x) * (-x) := Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
      rw [Int.neg_mul_neg] at h1
      omega
    · omega
  · by_cases hx : 17 ≤ x
    · have h1 : 17 * 17 ≤ x * x := Int.mul_le_mul hx hx (by omega) (by omega)
      omega
    · omega

theorem tcTerm_ne41 {n : Nat} {a c : Int} (h : CF.tcTerm n a c ≠ 0) : a ^ 2 + (2 * c) ^ 2 = (n : Int) := by
  unfold CF.tcTerm at h
  by_cases hc : a % 4 = 1 ∧ a ^ 2 + 4 * c ^ 2 = (n : Int)
  · rw [← hc.2]; ring
  · exact absurd (if_neg hc) h

theorem tcIn_half41 {M : Nat} {c : Int} (h : CF.tcIn M (2 * c)) : CF.tcIn M c := by
  unfold CF.tcIn at h ⊢
  constructor <;> omega

theorem sq_nonneg41 (x : Int) : 0 ≤ x ^ 2 := by rw [sq]; exact CF.sq_nonneg' x

theorem tcTerm_box41 {n : Nat} (hn : n ≤ 288) {a c : Int} (h : CF.tcTerm n a c ≠ 0) :
    CF.tcIn n a ∧ CF.tcIn n c ∧ CF.tcIn 16 a ∧ CF.tcIn 16 c := by
  have e := tcTerm_ne41 h
  have nb := CF.norm_box e
  have h0 := sq_nonneg41 a
  have h1 := sq_nonneg41 (2 * c)
  generalize hA : a ^ 2 = A at e h0
  generalize hC : (2 * c) ^ 2 = C at e h1
  have hA' : a ^ 2 ≤ 288 := by omega
  have hC' : (2 * c) ^ 2 ≤ 288 := by omega
  exact ⟨nb.1, tcIn_half41 nb.2, tcIn16_41 hA', tcIn_half41 (tcIn16_41 hC')⟩

/-- **The box of `thetaCoeff n` shrinks to `[−16, 16]²`** for `n ≤ 288`. -/
theorem thetaCoeff_box16_41 {n : Nat} (hn : n ≤ 288) : CF.thetaCoeff n = CF.tcBox 16 (CF.tcTerm n) := by
  rw [CF.thetaCoeff_eq_box]
  exact CF.tcBox_reindex (fun a _ => a) (fun _ c => c) (fun a _ => a) (fun _ c => c)
    (fun a c h => ⟨(tcTerm_box41 hn h).2.2.1, (tcTerm_box41 hn h).2.2.2, rfl, rfl, rfl⟩)
    (fun a c h => ⟨(tcTerm_box41 hn h).1, (tcTerm_box41 hn h).2.1, rfl, rfl, rfl⟩)

theorem c41_box41 {n : Nat} (hn0 : 0 < n) (hn : n ≤ 288) :
    c41 n = chi41v (n % 41) * CF.tcBox 16 (CF.tcTerm n) := by
  unfold c41
  rw [CF.aN_W32_eq n hn0, thetaCoeff_box16_41 hn]

/-- `c41 n = 0` unless `n ≡ 1 mod 4`. -/
theorem c41_mod4_41 {n : Nat} (hn0 : 0 < n) (h : n % 4 ≠ 1) : c41 n = 0 := by
  unfold c41
  rw [CF.aN_W32_eq n hn0, CF.thetaCoeff_eq_box]
  unfold CF.tcBox
  rw [tcS_zero' _ (fun i => tcS_zero' _ (fun j => tcTerm_zero h _ _) _) _, Int.mul_zero]

/-- The finite check on `n = 4(i + 16k) + 1`. -/
abbrev sgn41 (n : Nat) : Prop := -((tN41 n : Nat) : Int) ≤ chi41v (n % 41) * CF.tcBox 16 (CF.tcTerm n)

set_option maxRecDepth 100000 in
theorem sgnB0_41 : ∀ i, i < 16 → sgn41 (4 * i + 1) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnB1_41 : ∀ i, i < 16 → sgn41 (4 * (i + 16) + 1) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnB2_41 : ∀ i, i < 16 → sgn41 (4 * (i + 32) + 1) := by decide +kernel
set_option maxRecDepth 100000 in
theorem sgnB3_41 : ∀ i, i < 15 → sgn41 (4 * (i + 48) + 1) := by decide +kernel

theorem sgn_all41 : ∀ i, i < 63 → sgn41 (4 * i + 1) := fun i hi => by
  by_cases h0 : i < 16
  · exact sgnB0_41 i h0
  by_cases h1 : i < 32
  · have h := sgnB1_41 (i - 16) (by omega); rwa [show i - 16 + 16 = i by omega] at h
  by_cases h2 : i < 48
  · have h := sgnB2_41 (i - 32) (by omega); rwa [show i - 32 + 32 = i by omega] at h
  · have h := sgnB3_41 (i - 48) (by omega); rwa [show i - 48 + 48 = i by omega] at h

/-- **The sign table**: `c41 n ≥ −tN41 n` for `2 ≤ n ≤ 250`. -/
theorem hneg41 : ∀ n, 2 ≤ n → n ≤ 250 → -((tN41 n : Nat) : Int) ≤ c41 n := fun n h2 h250 => by
  by_cases h4 : n % 4 = 1
  · rw [c41_box41 (by omega) (by omega)]
    have h := sgn_all41 (n / 4) (by omega)
    rwa [show 4 * (n / 4) + 1 = n by omega] at h
  · rw [c41_mod4_41 (by omega) h4]
    omega

end TDLean.Millennium.BSD.MCx
