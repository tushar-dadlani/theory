/-
  TDLean.Spectral.PadicUncountable

  ORACLE: spectral-theory/PadicUncountable.v

  WHAT IS PROVED. Cantor's diagonal for Boolean streams (`stream_uncountable`); a binary stream
  `s` gives the coherent 2-adic residue sequence `bits_to_nat s` (`bits_lt`, `redcoh_bits`),
  hence `ofbits : (ℕ → Bool) → Zp 2`, with the digit read-out `bit` as a retraction
  (`bit_ofbits`, `ofbits_inj`); and no `g : ℕ → Zp 2` is onto (`Zp2_uncountable`).

  MATHLIB IDENTIFICATIONS (the cardinality statement the Rocq header describes).
  * `stream_uncountable` is `¬ Surjective g`, an instance of mathlib's
    `Function.cantor_surjective` (`stream_uncountable_of_cantor`).
  * `mk_Zp2 : #(Zp 2) = 𝔠` (sharp: `ofbits` gives `≥ 2^ℵ₀`, `Subtype.val : Zp 2 ↪ (ℕ → ℕ)`
    gives `≤ ℵ₀^ℵ₀`), so `¬ Countable (Zp 2)` (`Zp2_not_countable`).
  * Along `PadicIntegers.zpEquivPadicInt`: `#ℤ_[2] = 𝔠` and `¬ Countable ℤ_[2]`
    (`mk_padicInt_two`, `padicInt_two_not_countable`).

  FINDINGS.
  * Correct as stated. "No surjection from ℕ" is uncountability; the header's `|ℤ₂| = 2^ℵ₀`
    (not just `> ℵ₀`) is not in the Rocq file and is proved here (`mk_Zp2`).
  * Rocq: "Closed under the global context" (the diagonal is run pointwise). Here
    `stream_uncountable` uses only `propext`; `Zp2_uncountable` and the cardinal statements
    are tier L1 (`propext, Classical.choice, Quot.sound`).
-/
import TDLean.Spectral.PadicIntegers
import Mathlib.SetTheory.Cardinal.Continuum

namespace TDLean.Spectral.PadicUncountable

open TDLean.Spectral.PadicIntegers Cardinal

/-- ORACLE: spectral-theory/PadicUncountable.v : stream_uncountable. -/
theorem stream_uncountable (g : ℕ → (ℕ → Bool)) : ¬ ∀ s, ∃ n, g n = s := by
  intro h
  obtain ⟨n, hn⟩ := h (fun m => !(g m m))
  have hd := congrFun hn n
  cases hgn : g n n <;> simp [hgn] at hd

open Classical in
/-- `stream_uncountable` as an instance of mathlib's `Function.cantor_surjective`. -/
theorem stream_uncountable_of_cantor (g : ℕ → (ℕ → Bool)) : ¬ Function.Surjective g := by
  intro hg
  let e : (ℕ → Bool) ≃ Set ℕ :=
    { toFun := fun s => {n | s n = true}
      invFun := fun S n => decide (n ∈ S)
      left_inv := fun s => by funext n; simp
      right_inv := fun S => by ext n; simp }
  exact Function.cantor_surjective (fun n => e (g n)) (e.surjective.comp hg)

/-- ORACLE: spectral-theory/PadicUncountable.v : bits_to_nat. -/
def bits_to_nat (s : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | k + 1 => bits_to_nat s k + (if s k then 2 ^ k else 0)

/-- ORACLE: spectral-theory/PadicUncountable.v : bits_lt. -/
theorem bits_lt (s : ℕ → Bool) (n : ℕ) : bits_to_nat s n < 2 ^ n := by
  induction n with
  | zero => simp [bits_to_nat]
  | succ n ih => rw [bits_to_nat, pow_succ]; split_ifs <;> omega

/-- ORACLE: spectral-theory/PadicUncountable.v : redcoh_bits. -/
theorem redcoh_bits (s : ℕ → Bool) : redcoh 2 (bits_to_nat s) := fun n => by
  rw [bits_to_nat]
  split_ifs
  · rw [Nat.add_mod_right, Nat.mod_eq_of_lt (bits_lt s n)]
  · rw [Nat.add_zero, Nat.mod_eq_of_lt (bits_lt s n)]

/-- ORACLE: spectral-theory/PadicUncountable.v : ofbits. -/
def ofbits (s : ℕ → Bool) : Zp 2 := ⟨bits_to_nat s, redcoh_bits s⟩

/-- ORACLE: spectral-theory/PadicUncountable.v : bit. -/
def bit (z : Zp 2) (n : ℕ) : Bool := decide (z.1 (n + 1) / 2 ^ n % 2 = 1)

/-- ORACLE: spectral-theory/PadicUncountable.v : bit_ofbits. -/
theorem bit_ofbits (s : ℕ → Bool) (n : ℕ) : bit (ofbits s) n = s n := by
  have hpos : 0 < 2 ^ n := by positivity
  simp only [bit, ofbits, bits_to_nat]
  rcases Bool.eq_false_or_eq_true (s n) with h | h
  · simp [h, Nat.add_div_right _ hpos, Nat.div_eq_of_lt (bits_lt s n)]
  · simp [h, Nat.div_eq_of_lt (bits_lt s n)]

/-- ORACLE: spectral-theory/PadicUncountable.v : ofbits_inj. -/
theorem ofbits_inj (s t : ℕ → Bool) (h : ofbits s = ofbits t) (n : ℕ) : s n = t n := by
  rw [← bit_ofbits s n, ← bit_ofbits t n, h]

theorem ofbits_injective : Function.Injective ofbits := fun s t h =>
  funext (ofbits_inj s t h)

/-- ORACLE: spectral-theory/PadicUncountable.v : Zp2_uncountable. -/
theorem Zp2_uncountable (g : ℕ → Zp 2) : ¬ ∀ z, ∃ n, g n = z := by
  intro h
  obtain ⟨n, hn⟩ := h (ofbits fun m => !(bit (g m) m))
  have hd := congrArg (fun z => bit z n) hn
  simp only [bit_ofbits] at hd
  cases hb : bit (g n) n <;> simp [hb] at hd

/-! ## Cardinality: `Zp 2` and `ℤ_[2]` have the cardinality of the continuum -/

/-- `#(Zp 2) = 𝔠`. -/
theorem mk_Zp2 : #(Zp 2) = 𝔠 := by
  apply le_antisymm
  · have h1 : #(Zp 2) ≤ #(ℕ → ℕ) := mk_le_of_injective (f := Subtype.val) Subtype.val_injective
    rw [← power_def, mk_nat, aleph0_power_aleph0] at h1
    exact h1
  · have h2 : #(ℕ → Bool) ≤ #(Zp 2) := mk_le_of_injective ofbits_injective
    rw [← power_def, mk_nat, mk_bool, two_power_aleph0] at h2
    exact h2

/-- `Zp 2` is uncountable. -/
theorem Zp2_not_countable : ¬ Countable (Zp 2) := by
  rw [← mk_le_aleph0_iff, mk_Zp2, not_le]
  exact aleph0_lt_continuum

/-- mathlib's `ℤ_[2]` has the cardinality of the continuum. -/
theorem mk_padicInt_two : #ℤ_[2] = 𝔠 := by
  rw [← mk_Zp2]
  exact (mk_congr (zpEquivPadicInt 2).toEquiv).symm

/-- mathlib's `ℤ_[2]` is uncountable. -/
theorem padicInt_two_not_countable : ¬ Countable ℤ_[2] := by
  rw [← mk_le_aleph0_iff, mk_padicInt_two, not_le]
  exact aleph0_lt_continuum

end TDLean.Spectral.PadicUncountable
