/-
  TDLean.Millennium.BSDp5Gen2 -- **BSD rank 1 for `E_p : y² = x³ − p²x`: the coefficient sign tables,
  generic in `p`** (choice-free).

  `cP p n = χ_p(n) aₙ(32a2)` and `aₙ(32a2) = Σ_{a ≡ 1 (4), a² + 4c² = n} (−1)^c a` (`CF.aN_W32_eq`).
  * `thetaCoeff_boxG`: for `n < (M+1)²` the box `[−n, n]²` of `CF.thetaCoeff n` shrinks to `[−M, M]²`
    (`CF.tcBox_reindex` along the identity), so each value is a `(2M+1)²`-cell kernel computation;
  * `cP_eqG`, `cP_mod4G`: `cP p n = χ_p(n) · tcBox M (tcTerm n)`, and `= 0` unless `n ≡ 1 (mod 4)`;
  * **`hnegG`**: `cP p n ≥ −tN n` for `2 ≤ n ≤ 4I` from the finite checks `sgnG p tN M (4i + 1)`, `i < I`
    (one `decide +kernel` per block of residues, per curve).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDp5LOne4

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q

/-- `x² < (M+1)² → |x| ≤ M`. -/
theorem tcIn_of_sqG {M : Nat} {x : Int} (h : x * x < ((M : Int) + 1) * ((M : Int) + 1)) : CF.tcIn M x := by
  unfold CF.tcIn
  constructor
  · by_cases hx : x ≤ -((M : Int) + 1)
    · exfalso
      have h1 : ((M : Int) + 1) * ((M : Int) + 1) ≤ (-x) * (-x) :=
        Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
      rw [Int.neg_mul_neg] at h1
      exact absurd h (Int.not_lt.mpr h1)
    · clear h; omega
  · by_cases hx : (M : Int) + 1 ≤ x
    · exfalso
      have h1 := Int.mul_le_mul hx hx (by omega) (by omega)
      exact absurd h (Int.not_lt.mpr h1)
    · clear h; omega

theorem tcTerm_neG {n : Nat} {a c : Int} (h : CF.tcTerm n a c ≠ 0) : a ^ 2 + (2 * c) ^ 2 = (n : Int) := by
  unfold CF.tcTerm at h
  by_cases hc : a % 4 = 1 ∧ a ^ 2 + 4 * c ^ 2 = (n : Int)
  · rw [← hc.2]; ring
  · exact absurd (if_neg hc) h

theorem tcIn_halfG {M : Nat} {c : Int} (h : CF.tcIn M (2 * c)) : CF.tcIn M c := by
  unfold CF.tcIn at h ⊢
  constructor <;> omega

theorem tcTerm_boxG {M n : Nat} (hn : (n : Int) < ((M : Int) + 1) * ((M : Int) + 1)) {a c : Int}
    (h : CF.tcTerm n a c ≠ 0) : CF.tcIn n a ∧ CF.tcIn n c ∧ CF.tcIn M a ∧ CF.tcIn M c := by
  have e := tcTerm_neG h
  have nb := CF.norm_box e
  have h0 := CF.sq_nonneg' a
  have h1 := CF.sq_nonneg' (2 * c)
  rw [sq, sq] at e
  have hA : a * a < ((M : Int) + 1) * ((M : Int) + 1) := by
    generalize a * a = A at *; generalize (2 * c) * (2 * c) = C at *
    generalize ((M : Int) + 1) * ((M : Int) + 1) = S at *; omega
  have hC : (2 * c) * (2 * c) < ((M : Int) + 1) * ((M : Int) + 1) := by
    generalize a * a = A at *; generalize (2 * c) * (2 * c) = C at *
    generalize ((M : Int) + 1) * ((M : Int) + 1) = S at *; omega
  exact ⟨nb.1, tcIn_halfG nb.2, tcIn_of_sqG hA, tcIn_halfG (tcIn_of_sqG hC)⟩

/-- **The box of `thetaCoeff n` shrinks to `[−M, M]²`** for `n < (M+1)²`. -/
theorem thetaCoeff_boxG {M n : Nat} (hn : (n : Int) < ((M : Int) + 1) * ((M : Int) + 1)) :
    CF.thetaCoeff n = CF.tcBox M (CF.tcTerm n) := by
  rw [CF.thetaCoeff_eq_box]
  exact CF.tcBox_reindex (fun a _ => a) (fun _ c => c) (fun a _ => a) (fun _ c => c)
    (fun a c h => ⟨(tcTerm_boxG hn h).2.2.1, (tcTerm_boxG hn h).2.2.2, rfl, rfl, rfl⟩)
    (fun a c h => ⟨(tcTerm_boxG hn h).1, (tcTerm_boxG hn h).2.1, rfl, rfl, rfl⟩)

theorem cP_eqG (p : Nat) {n : Nat} (hn : 0 < n) : cP p n = chiP p (n % p) * CF.thetaCoeff n := by
  unfold cP
  rw [CF.aN_W32_eq _ hn]

theorem cP_boxG (p M : Nat) {n : Nat} (hn0 : 0 < n) (hn : (n : Int) < ((M : Int) + 1) * ((M : Int) + 1)) :
    cP p n = chiP p (n % p) * CF.tcBox M (CF.tcTerm n) := by
  rw [cP_eqG p hn0, thetaCoeff_boxG hn]

/-- `cP p n = 0` unless `n ≡ 1 mod 4`. -/
theorem cP_mod4G (p : Nat) {n : Nat} (hn0 : 0 < n) (h : n % 4 ≠ 1) : cP p n = 0 := by
  rw [cP_eqG p hn0, thetaCoeff_mod4_13 h, Int.mul_zero]

/-- The finite check at `n`. -/
abbrev sgnG (p : Nat) (tN : Nat → Nat) (M n : Nat) : Prop :=
  -((tN n : Nat) : Int) ≤ chiP p (n % p) * CF.tcBox M (CF.tcTerm n)

/-- **The sign table**: `cP p n ≥ −tN n` for `2 ≤ n ≤ 4I`, from the checks at `n = 4i + 1`, `i < I`. -/
theorem hnegG (p : Nat) (tN : Nat → Nat) (M I : Nat)
    (hMI : ((4 * I : Nat) : Int) < ((M : Int) + 1) * ((M : Int) + 1))
    (hs : ∀ i, i < I → sgnG p tN M (4 * i + 1)) :
    ∀ n, 2 ≤ n → n ≤ 4 * I → -((tN n : Nat) : Int) ≤ cP p n := fun n h2 hn => by
  by_cases h4 : n % 4 = 1
  · have hn' : (n : Int) < ((M : Int) + 1) * ((M : Int) + 1) := by
      generalize ((M : Int) + 1) * ((M : Int) + 1) = S at *; omega
    rw [cP_boxG p M (by omega) hn']
    have h := hs (n / 4) (by omega)
    rwa [show 4 * (n / 4) + 1 = n by omega] at h
  · rw [cP_mod4G p (by omega) h4]
    exact Int.neg_nonpos_of_nonneg (Int.natCast_nonneg _)

end TDLean.Millennium.BSD.MCx

/-- info: 'TDLean.Millennium.BSD.MCx.thetaCoeff_boxG' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.thetaCoeff_boxG

/-- info: 'TDLean.Millennium.BSD.MCx.hnegG' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.hnegG
