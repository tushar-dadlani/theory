import TDLean.Millennium.BSDAdelTwo3

/-!
# Adelic-lite layer over `ℤ[ω]`, place `2`, IV: the class of `D` from `v₂(D)` and `D' mod 4`, choice-free

For `D = 2^v m`, `m` odd (`BSDAdelTwo1` reads the class off `q₂(3)`, `q₂(5)`, `P₂(ω)`):

* `q2_five_pow`: `q₂(5) = (−1)^v`; `q2_three_pow`: `q₂(3) = (−1)^v χ₄(m)`; `pt2_om_pow`: `P₂(ω) = ω^{v+2}`;
* hence `cl5 = v mod 2`, `cl3 = v + [m ≡ 3 (4)] mod 2`, `clk = v + 2 mod 3`, and **`e2_pow`**:

      e2(2^v m) = 3 if v odd;  2 if v even, m ≡ 3 (4);  0 if v ≡ 4 (mod 6), m ≡ 1 (4);  1 otherwise.

Acceptance tests: **`e2_sixteen`**: `e2(16E) = 0` for `E ≡ 1 (mod 4)` — the class of `lamX_regroup` (good
reduction at `2`, no factor at `2`); **`e2_cube`**: `e2(−432 N²) = 0` for odd `N` (the cube sums
`x³ + y³ = N`); `e2_twoPow`: e.g. `y² = x³ + 1` (`e2 1 = 1`), `y² = x³ − 1` (`e2 (−1) = 2`),
`y² = x³ + 2` (`e2 2 = 3`). These agree with `scripts/explore/adelic/local_global.out` (class `(v mod 6,
D' mod 8)` ↦ conductor exponent `N_2 = 4^{e2}`).

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Millennium.BSD.CF
open ZW

set_option linter.unusedSectionVars false
set_option linter.style.show false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

/-! ## 1. Splitting off the power of `2` -/

theorem natAbs_two_powP2 (v : ℕ) (m : ℤ) : (2 ^ v * m).natAbs = 2 ^ v * m.natAbs := by
  rw [Int.natAbs_mul, Int.natAbs_pow]; rfl

theorem natAbs_oddP2 {m : ℤ} (hm : m % 2 = 1) : m.natAbs % 2 = 1 := by
  rcases Int.natAbs_eq m with h | h <;> omega

theorem ne2_of_dvd_oddP2 {n l : ℕ} (hn : n % 2 = 1) (h : l ∣ n) : l ≠ 2 := by
  rintro rfl; obtain ⟨c, hc⟩ := h; omega

theorem pf_odd_oneP2 {M : Type*} [CommRing M] (g : ℕ → M) (hg : ∀ l, l ≠ 2 → g l = 1) {n : ℕ} (hn : n % 2 = 1) :
    pf g n n = 1 :=
  pf_prop (fun x : M => x = 1) rfl (fun a b ha hb => by
      show a * b = 1
      rw [show a = 1 from ha, show b = 1 from hb, _root_.mul_one]) g n n (le_refl _)
    (fun l _ hl => show g l = 1 from hg l (ne2_of_dvd_oddP2 hn hl))

theorem pf_split2P2 {M : Type*} [CommRing M] (g : ℕ → M) (v : ℕ) {m : ℤ} (hm : m % 2 = 1) :
    pf g (2 ^ v * m).natAbs (2 ^ v * m).natAbs = g 2 ^ v * pf g m.natAbs m.natAbs := by
  rw [natAbs_two_powP2]
  have h0 : 0 < m.natAbs := by have := natAbs_oddP2 hm; omega
  exact pf_pow2X g h0 v _ _ (le_refl _) (le_refl _)

theorem neg_one_pow_iteP2 : ∀ v : ℕ, ((-1 : ℤ)) ^ v = if v % 2 = 0 then 1 else -1
  | 0 => rfl
  | v + 1 => by
    rw [pow_succ, neg_one_pow_iteP2 v]
    by_cases h : v % 2 = 0
    · rw [if_pos h, if_neg (by omega)]; rfl
    · rw [if_neg h, if_pos (by omega)]; rfl

theorem two_pow_pos_intP2 (v : ℕ) : (0 : ℤ) < 2 ^ v := by
  have h : ((2 ^ v : ℕ) : ℤ) = (2 : ℤ) ^ v := by push_cast; rfl
  rw [← h]; exact Int.ofNat_lt.mpr (Nat.two_pow_pos v)

theorem sign_two_powP2 (v : ℕ) (m : ℤ) : (2 ^ v * m < 0) ↔ m < 0 := by
  have hp := two_pow_pos_intP2 v
  constructor
  · intro h
    rcases Int.lt_or_le m 0 with h1 | h1
    · exact h1
    · exact absurd (Int.mul_nonneg (Int.le_of_lt hp) h1) (Int.not_le.mpr h)
  · intro h; exact Int.mul_neg_of_pos_of_neg hp h

/-! ## 2. The three invariants -/

theorem q2_five_pow (v : ℕ) {m : ℤ} (hm : m % 2 = 1) : q2 (2 ^ v * m) 5 = (-1) ^ v := by
  unfold q2
  rw [pf_split2P2 _ v hm]
  have h1 := pf_odd_oneP2 (M := ℤ) (fun l => if l = 2 then c8s 5 else if l % 4 = 3 then chi4s 5 else 1)
    (fun l hl => by
      show (if l = 2 then c8s 5 else if l % 4 = 3 then chi4s 5 else 1) = 1
      rw [if_neg hl]; split_ifs <;> rfl) (natAbs_oddP2 hm)
  rw [h1]
  show (if 2 ^ v * m < 0 then chi4s 5 else 1) * ((if (2 : ℕ) = 2 then c8s 5 else _) ^ v * 1) = _
  rw [if_pos rfl, show chi4s 5 = 1 from rfl, show c8s 5 = -1 from rfl]
  split_ifs <;> ring

theorem chi4s_nat_oddP2 {l : ℕ} (hl : l % 2 = 1) : chi4s (l : ℤ) = if l % 4 = 3 then -1 else 1 := by
  unfold chi4s c4r
  have e : ((l : ℤ) % 4).toNat = l % 4 := by omega
  rw [e]
  by_cases h3 : l % 4 = 3
  · rw [if_pos h3, if_neg (by omega), if_pos h3]
  · rw [if_pos (show l % 4 = 1 by omega), if_neg h3]

theorem chi4s_oddP2 (m : ℤ) (hm : m % 2 = 1) : chi4s m = if m % 4 = 3 then -1 else 1 := by
  unfold chi4s c4r
  by_cases h3 : m % 4 = 3
  · rw [if_pos h3, h3]; rfl
  · rw [if_neg h3, show m % 4 = 1 by omega]; rfl

theorem chi4s_natAbsP2 {m : ℤ} (hm : m % 2 = 1) :
    (if m < 0 then chi4s 3 else 1) * chi4s (m.natAbs : ℤ) = chi4s m := by
  by_cases h0 : m < 0
  · rw [if_pos h0, show (m.natAbs : ℤ) = -m by omega, show m = (-1) * -m by ring, chi4s_mul,
      show -((-1) * -m) = -m by ring]
    rfl
  · rw [if_neg h0, show (m.natAbs : ℤ) = m by omega, _root_.one_mul]

theorem q2_three_pow (v : ℕ) {m : ℤ} (hm : m % 2 = 1) : q2 (2 ^ v * m) 3 = (-1) ^ v * chi4s m := by
  unfold q2
  rw [pf_split2P2 _ v hm]
  have h1 : pf (fun l => if l = 2 then c8s 3 else if l % 4 = 3 then chi4s 3 else 1) m.natAbs m.natAbs =
      chi4s (m.natAbs : ℤ) :=
    pf_eval (φ := fun x : ℕ => chi4s (x : ℤ)) rfl (fun x y => by push_cast; exact chi4s_mul _ _) _ _
      (le_refl _) (by have := natAbs_oddP2 hm; omega) (fun l _ hl => by
        have hl2 := ne2_of_dvd_oddP2 (natAbs_oddP2 hm) hl
        have hlo : l % 2 = 1 := by
          obtain ⟨c, hc⟩ := hl
          have := natAbs_oddP2 hm
          rw [hc] at this
          rcases Nat.mod_two_eq_zero_or_one l with h | h
          · exfalso; rw [Nat.mul_mod, h] at this; simp at this
          · exact h
        show (if l = 2 then c8s 3 else if l % 4 = 3 then chi4s 3 else 1) = chi4s (l : ℤ)
        rw [if_neg hl2, chi4s_nat_oddP2 hlo]
        rfl)
  rw [h1, ← chi4s_natAbsP2 hm]
  show (if 2 ^ v * m < 0 then chi4s 3 else 1) * ((if (2 : ℕ) = 2 then c8s 3 else _) ^ v * _) = _
  rw [if_pos rfl, show c8s 3 = -1 from rfl]
  by_cases h0 : m < 0
  · rw [if_pos ((sign_two_powP2 v m).mpr h0), if_pos h0]; ring
  · rw [if_neg (fun h => h0 ((sign_two_powP2 v m).mp h)), if_neg h0]; ring

theorem uW2_powP2 : ∀ j : ℕ, uW 2 ^ j = uW ((2 * j) % 6)
  | 0 => rfl
  | j + 1 => by
    rw [pow_succ, uW2_powP2 j, ← uW_mul _ (Nat.mod_lt _ (by decide)) 2 (by decide)]
    congr 1; omega

theorem chiL2_om : chiL 2 (uW 2) = uW 2 := by decide +kernel

theorem pt2_om_pow (v : ℕ) {m : ℤ} (hm : m % 2 = 1) : pt2 (2 ^ v * m) (uW 2) = uW ((2 * (v + 2)) % 6) := by
  unfold pt2
  rw [natAbs_two_powP2, show 4 * (2 ^ v * m.natAbs) = 2 ^ (v + 2) * m.natAbs by ring]
  have h0 : 0 < m.natAbs := by have := natAbs_oddP2 hm; omega
  rw [pf_pow2X _ h0 (v + 2) _ _ (le_refl _) (le_refl _),
    pf_odd_oneP2 (fun l => if l = 2 then chiL 2 (uW 2) else 1) (fun l hl => by
      show (if l = 2 then chiL 2 (uW 2) else 1) = 1
      rw [if_neg hl]) (natAbs_oddP2 hm)]
  show (if (2 : ℕ) = 2 then chiL 2 (uW 2) else 1) ^ (v + 2) * 1 = _
  rw [if_pos rfl, chiL2_om, _root_.mul_one, uW2_powP2]

theorem cl5_pow (v : ℕ) {m : ℤ} (hm : m % 2 = 1) : cl5 (2 ^ v * m) = v % 2 := by
  unfold cl5
  rw [q2_five_pow v hm, neg_one_pow_iteP2]
  by_cases h : v % 2 = 0
  · rw [if_pos h, if_pos rfl, h]
  · rw [if_neg h, if_neg (by decide)]; omega

theorem cl3_pow (v : ℕ) {m : ℤ} (hm : m % 2 = 1) :
    cl3 (2 ^ v * m) = (v + if m % 4 = 3 then 1 else 0) % 2 := by
  unfold cl3
  rw [q2_three_pow v hm, neg_one_pow_iteP2, chi4s_oddP2 m hm]
  by_cases h : v % 2 = 0 <;> by_cases h3 : m % 4 = 3
  · rw [if_pos h, if_pos h3, if_pos h3, if_neg (by decide)]; omega
  · rw [if_pos h, if_neg h3, if_neg h3, if_pos (by decide)]; omega
  · rw [if_neg h, if_pos h3, if_pos h3, if_pos (by decide)]; omega
  · rw [if_neg h, if_neg h3, if_neg h3, if_neg (by decide)]; omega

theorem uW_idx3P2 : ∀ j, j < 3 → (if uW ((2 * (j + 2)) % 6) = uW 0 then 0 else
    if uW ((2 * (j + 2)) % 6) = uW 2 then 1 else 2) = (j + 2) % 3 := by decide +kernel

theorem clk_pow (v : ℕ) {m : ℤ} (hm : m % 2 = 1) : clk (2 ^ v * m) = (v + 2) % 3 := by
  unfold clk
  rw [pt2_om_pow v hm, show (2 * (v + 2)) % 6 = (2 * (v % 3 + 2)) % 6 by omega,
    show (v + 2) % 3 = (v % 3 + 2) % 3 by omega]
  exact uW_idx3P2 (v % 3) (Nat.mod_lt _ (by decide))

/-- **The conductor exponent at `2` of `y² = x³ + 2^v m`, `m` odd.** -/
theorem e2_pow (v : ℕ) {m : ℤ} (hm : m % 2 = 1) :
    e2 (2 ^ v * m) = if v % 2 = 1 then 3 else if m % 4 = 3 then 2 else if v % 3 = 1 then 0 else 1 := by
  unfold e2 e2c
  rw [cl3_pow v hm, cl5_pow v hm, clk_pow v hm]
  by_cases h : v % 2 = 1
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h]
    by_cases h3 : m % 4 = 3
    · rw [if_pos h3, if_pos h3, if_pos (by omega)]
    · rw [if_neg h3, if_neg h3, if_neg (by omega)]
      by_cases hk : v % 3 = 1
      · rw [if_pos hk, if_pos (by omega)]
      · rw [if_neg hk, if_neg (by omega)]

/-! ## 3. Acceptance tests -/

/-- **`e2(16E) = 0` for `E ≡ 1 (mod 4)`**: the class of `lamX_regroup` (no factor at `2`). -/
theorem e2_sixteen {E : ℤ} (hE : E % 4 = 1) : e2 (16 * E) = 0 := by
  rw [show (16 : ℤ) * E = 2 ^ 4 * E by ring, e2_pow 4 (by omega), if_neg (by decide), if_neg (by omega),
    if_pos (by decide)]

/-- **The cube sums `x³ + y³ = N`, `N` odd** (`D = −432 N²`): unramified at `2`. -/
theorem e2_cube {N : ℤ} (hN : N % 2 = 1) : e2 (-432 * N ^ 2) = 0 := by
  obtain ⟨a, ha⟩ : ∃ a, N = 2 * a + 1 := ⟨N / 2, by omega⟩
  have e : (-432 : ℤ) * N ^ 2 = 16 * (-27 * N ^ 2) := by ring
  have h4 : (-27 * N ^ 2) % 4 = 1 := by
    rw [ha, show -27 * (2 * a + 1) ^ 2 = 1 + 4 * (-27 * a * a - 27 * a - 7) by ring,
      Int.add_mul_emod_self_left]; rfl
  rw [e]; exact e2_sixteen h4

/-- Small cases: `y² = x³ + 1`, `x³ − 1`, `x³ + 2`, `x³ − 432` (`= −432 · 1²`). -/
theorem e2_small : e2 1 = 1 ∧ e2 (-1) = 2 ∧ e2 2 = 3 ∧ e2 (-432) = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := e2_pow 0 (m := 1) (by decide); rw [show (2 : ℤ) ^ 0 * 1 = 1 by rfl] at h; rw [h]; rfl
  · have h := e2_pow 0 (m := -1) (by decide); rw [show (2 : ℤ) ^ 0 * (-1) = -1 by rfl] at h; rw [h]; rfl
  · have h := e2_pow 1 (m := 1) (by decide); rw [show (2 : ℤ) ^ 1 * 1 = 2 by rfl] at h; rw [h]; rfl
  · have h := e2_cube (N := 1) (by decide); rw [show (-432 : ℤ) * 1 ^ 2 = -432 by rfl] at h; exact h

end TDLean.Millennium.BSD.SX.CS.AD

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.e2_pow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.e2_pow

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.e2_sixteen' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.e2_sixteen

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.e2_cube' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.e2_cube

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.e2_small' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.e2_small

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.loc2_lam' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.loc2_lam

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.loc2_κ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.loc2_κ

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.loc2_q' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.loc2_q

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.loc2_good' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.loc2_good

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.s2_UZ' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.s2_UZ

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.lam2_good' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.lam2_good

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.e2_pow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.e2_pow

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.cl3_pow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.cl3_pow

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.cl5_pow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.cl5_pow

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.clk_pow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.clk_pow
