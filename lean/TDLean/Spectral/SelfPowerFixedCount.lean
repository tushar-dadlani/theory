/-
  TDLean.Spectral.SelfPowerFixedCount

  ORACLE: spectral-theory/SelfPowerFixedCount.v

  WHAT IS PROVED. All 13 Rocq results and both definitions. `fixed_pts p` is the list of
  `x ∈ [1, p−1]` with `x^x ≡ x (mod p)` (`selfpow`), `nfix p` its length:
  * `fixed_pts_spec`, `fixed_pts_ord` (`x` fixed ↔ `ord p x ∣ x − 1`), `fixed_pts_nodup`;
  * `one_fixed`, `nfix_pos` (`1 ≤ nfix p`); `pm1_not_fixed` (`p − 1` is not fixed, `p ≥ 3`),
    `nfix_ub`, `nfix_ub_odd`, `nfix_sandwich` (`1 ≤ nfix p ≤ p − 2`);
  * the table `nfix 2 = nfix 3 = nfix 5 = 1`, `nfix 7 = 2` (by `decide`);
  * `self_power_fixed_count` bundles them.

  MATHLIB IDENTIFICATIONS. `nfix_eq_card_zmod`: `nfix p` is the cardinality of the `Finset`
  `{x ∈ Icc 1 (p−1) | (x : ZMod p)^x = x}`; `fixed_pts_orderOf`: the criterion with
  `orderOf (x : ZMod p)`.

  BEYOND ROCQ. The table extends (kernel `decide`): `nfix 11 = 1`, `nfix 13 = 2`,
  `nfix 17 = 3`; so the count is not bounded by `2`, nor monotone in `p`.

  FINDINGS. All true as stated, none vacuous. The restriction "feasible only up to `p = 7`"
  is an artifact of unary `nat` in Rocq; Lean's kernel uses GMP arithmetic.
  Axioms: `[propext, Classical.choice, Quot.sound]` or fewer.
-/
import TDLean.Spectral.SelfPowerDynamics

namespace TDLean.Spectral.SelfPowerFixedCount

open TDLean.Spectral.ZmodPStar TDLean.Spectral.ZmodOrder TDLean.Spectral.FpField
  TDLean.Spectral.SelfPowerDynamics

/-- ORACLE (definition): spectral-theory/SelfPowerFixedCount.v : fixed_pts.
The `x ∈ [1, p−1]` (Rocq `seq 1 (p−1)`) with `selfpow p x = x`. -/
def fixed_pts (p : ℕ) : List ℕ :=
  (List.range' 1 (p - 1)).filter fun x => selfpow p x == x

/-- ORACLE (definition): spectral-theory/SelfPowerFixedCount.v : nfix. -/
def nfix (p : ℕ) : ℕ := (fixed_pts p).length

/-- ORACLE: spectral-theory/SelfPowerFixedCount.v : fixed_pts_spec. -/
theorem fixed_pts_spec (p x : ℕ) :
    x ∈ fixed_pts p ↔ (1 ≤ x ∧ x ≤ p - 1) ∧ selfpow p x = x := by
  simp only [fixed_pts, List.mem_filter, List.mem_range'_1, beq_iff_eq]
  constructor
  · rintro ⟨⟨h1, h2⟩, h⟩; exact ⟨⟨h1, by omega⟩, h⟩
  · rintro ⟨⟨h1, h2⟩, h⟩; exact ⟨⟨h1, by omega⟩, h⟩

/-- ORACLE: spectral-theory/SelfPowerFixedCount.v : fixed_pts_ord. -/
theorem fixed_pts_ord (p x : ℕ) (hp : p.Prime) :
    x ∈ fixed_pts p ↔ (1 ≤ x ∧ x ≤ p - 1) ∧ ord p x ∣ x - 1 := by
  rw [fixed_pts_spec]
  constructor
  · rintro ⟨hr, h⟩; exact ⟨hr, (selfpow_fixed_ord p x hp hr).1 h⟩
  · rintro ⟨hr, h⟩; exact ⟨hr, (selfpow_fixed_ord p x hp hr).2 h⟩

/-- The criterion with mathlib's `orderOf` in `ZMod p`. -/
theorem fixed_pts_orderOf (p x : ℕ) (hp : p.Prime) :
    x ∈ fixed_pts p ↔ (1 ≤ x ∧ x ≤ p - 1) ∧ orderOf (x : ZMod p) ∣ x - 1 := by
  rw [fixed_pts_ord p x hp]
  constructor
  · rintro ⟨hr, h⟩; exact ⟨hr, ord_eq_orderOf p x hp hr ▸ h⟩
  · rintro ⟨hr, h⟩; exact ⟨hr, (ord_eq_orderOf p x hp hr).symm ▸ h⟩

/-- ORACLE: spectral-theory/SelfPowerFixedCount.v : fixed_pts_nodup. -/
theorem fixed_pts_nodup (p : ℕ) : (fixed_pts p).Nodup :=
  (List.nodup_range' ..).filter _

/-- ORACLE: spectral-theory/SelfPowerFixedCount.v : one_fixed. -/
theorem one_fixed (p : ℕ) (hp : p.Prime) : 1 ∈ fixed_pts p := by
  have := hp.two_le
  exact (fixed_pts_spec p 1).2 ⟨⟨le_rfl, by omega⟩, selfpow_1 p this⟩

/-- ORACLE: spectral-theory/SelfPowerFixedCount.v : nfix_pos. -/
theorem nfix_pos (p : ℕ) (hp : p.Prime) : 1 ≤ nfix p :=
  List.length_pos_of_mem (one_fixed p hp)

/-- ORACLE: spectral-theory/SelfPowerFixedCount.v : pm1_not_fixed. -/
theorem pm1_not_fixed (p : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) : p - 1 ∉ fixed_pts p := by
  intro h
  have h2 := ((fixed_pts_spec p _).1 h).2
  rw [selfpow_pm1 p hp] at h2
  omega

/-- ORACLE: spectral-theory/SelfPowerFixedCount.v : nfix_ub. -/
theorem nfix_ub (p : ℕ) : nfix p ≤ p - 1 := by
  unfold nfix fixed_pts
  exact (List.length_filter_le _ _).trans (List.length_range' ..).le

/-- ORACLE: spectral-theory/SelfPowerFixedCount.v : nfix_ub_odd. -/
theorem nfix_ub_odd (p : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) : nfix p ≤ p - 2 := by
  have hsub : (fixed_pts p).toFinset ⊆ Finset.Icc 1 (p - 2) := by
    intro x hx
    rw [List.mem_toFinset] at hx
    have hne : x ≠ p - 1 := fun e => pm1_not_fixed p hp hp3 (e ▸ hx)
    have := ((fixed_pts_spec p x).1 hx).1
    rw [Finset.mem_Icc]; omega
  have := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup (fixed_pts_nodup p), Nat.card_Icc] at this
  unfold nfix; omega

/-- ORACLE: spectral-theory/SelfPowerFixedCount.v : nfix_sandwich. -/
theorem nfix_sandwich (p : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) : 1 ≤ nfix p ∧ nfix p ≤ p - 2 :=
  ⟨nfix_pos p hp, nfix_ub_odd p hp hp3⟩

/-- ORACLE: spectral-theory/SelfPowerFixedCount.v : nfix_2. -/
theorem nfix_2 : nfix 2 = 1 := by decide

/-- ORACLE: spectral-theory/SelfPowerFixedCount.v : nfix_3. -/
theorem nfix_3 : nfix 3 = 1 := by decide

/-- ORACLE: spectral-theory/SelfPowerFixedCount.v : nfix_5. -/
theorem nfix_5 : nfix 5 = 1 := by decide

/-- ORACLE: spectral-theory/SelfPowerFixedCount.v : nfix_7. The extra fixed point is `x = 4`. -/
theorem nfix_7 : nfix 7 = 2 := by decide

/-- Beyond Rocq: `nfix 11 = 1`, `nfix 13 = 2`, `nfix 17 = 3` (not bounded by 2, not monotone). -/
theorem nfix_11_13_17 : nfix 11 = 1 ∧ nfix 13 = 2 ∧ nfix 17 = 3 := by decide +kernel

/-- `nfix p` is the number of `x ∈ [1, p−1]` with `(x : ZMod p)^x = x` in `ZMod p`. -/
theorem nfix_eq_card_zmod (p : ℕ) :
    nfix p = ((Finset.Icc 1 (p - 1)).filter fun x : ℕ => (x : ZMod p) ^ x = x).card := by
  rw [nfix, ← List.toFinset_card_of_nodup (fixed_pts_nodup p)]
  congr 1
  ext x
  rw [List.mem_toFinset, fixed_pts_spec, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨hr, h⟩
    exact ⟨hr, (selfpow_cast_eq_self_iff p x (by omega)).1 h⟩
  · rintro ⟨hr, h⟩
    exact ⟨hr, (selfpow_cast_eq_self_iff p x (by omega)).2 h⟩

/-- ORACLE: spectral-theory/SelfPowerFixedCount.v : self_power_fixed_count. -/
theorem self_power_fixed_count (p : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) :
    (∀ x, x ∈ fixed_pts p ↔ (1 ≤ x ∧ x ≤ p - 1) ∧ ord p x ∣ x - 1) ∧
    1 ∈ fixed_pts p ∧ p - 1 ∉ fixed_pts p ∧ (1 ≤ nfix p ∧ nfix p ≤ p - 2) :=
  ⟨fun x => fixed_pts_ord p x hp, one_fixed p hp, pm1_not_fixed p hp hp3,
    nfix_sandwich p hp hp3⟩

end TDLean.Spectral.SelfPowerFixedCount
