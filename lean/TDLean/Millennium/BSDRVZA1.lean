import TDLean.Millennium.BSDRVZC3
import TDLean.Millennium.BSDAdelFE2

/-!
# Route T, M1: the linear bound of the class tables, and `T1aAgg` from the per-class identities without the
bound hypothesis, choice-free

* **`lamI Q a b`**: the class indicator `z ↦ [z ≡ a + bω (mod Q)]` (values `0, 1 ∈ ℤ[ω]`), periodic mod `Q`.
* **`clsT_circ`**: `c_{ab}(n) = Σ_{N z = n} (lamI z).re · Tr z`, so the class table is the circle sum of the
  `λ`-parametric adapter `BSDAdelFE2.cUK_TL_circ`.
* **`clsT_bd`**: `|c_{ab}(m)| ≤ 24 m` (`CBd (clsT Q a b) 24`, every `Q ≥ 1`), from
  `cUK 0 2 (2Q) T (4m) = c_{ab}(m)` and the lattice-point count `|cUK n| ≤ 6n` (`SXT.cUK_lin`, `|T| ≤ 1`).
* **`t1aAgg_of_classes'`**: `t1aAgg_of_classes` with the bound discharged.

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.BSD.RVZ

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Millennium.BSD.SX TDLean.Millennium.BSD.SX.CS

set_option linter.style.longLine false

/-- **The class indicator** `[z ≡ a + bω (mod Q)]`. -/
def lamI (Q a b : ℕ) (z : ZW) : ZW :=
  if (z.re - a) % (Q : ℤ) = 0 ∧ (z.im - b) % (Q : ℤ) = 0 then 1 else 0

theorem emod_shiftQ {Q x x' a : ℤ} (h : Q ∣ x - x') : (x - a) % Q = (x' - a) % Q := by
  exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
    (by rw [show x - a - (x' - a) = x - x' by omega]; exact Int.emod_eq_zero_of_dvd h)

theorem lamI_per (Q a b : ℕ) {z z' : ZW} (h : WDvd (Q : ℤ) (z - z')) : lamI Q a b z = lamI Q a b z' := by
  obtain ⟨h1, h2⟩ := wdvd_iff.mp h
  unfold lamI
  rw [emod_shiftQ (a := (a : ℤ)) h1, emod_shiftQ (a := (b : ℤ)) h2]

/-- **The class table is a `λ`-circle sum**: `c_{ab}(n) = Σ_{N z = n} (lamI z).re Tr z`. -/
theorem clsT_circ (Q a b n : ℕ) : clsT Q a b n = circ n (fun z => (lamI Q a b z).re * trW z) := by
  unfold clsT
  congr 1
  funext z
  unfold lamI
  by_cases h : (z.re - a) % (Q : ℤ) = 0 ∧ (z.im - b) % (Q : ℤ) = 0
  · rw [if_pos h, if_pos h]; exact (Int.one_mul _).symm
  · rw [if_neg h, if_neg h]; exact (Int.zero_mul _).symm

theorem TLI_bd (Q a b r s : ℕ) : (AD.TL (lamI Q a b) r s).natAbs ≤ 1 := by
  unfold AD.TL lamI
  split
  · split
    · exact Nat.le_refl _
    · exact Nat.zero_le _
  · exact Nat.zero_le _

/-- **The linear bound of the class tables**: `|c_{ab}(m)| ≤ 24 m`. -/
theorem clsT_bd {Q : ℕ} (hQ : 0 < Q) (a b : ℕ) : CBd (clsT Q a b) 24 := fun m => by
  have h := SXT.cUK_lin (N := Q * 2 * 1) (by omega) 0 2 (fun r _ s _ => TLI_bd Q a b r s) (4 * (m + 1))
  rw [AD.cUK_TL_circ (Q := Q) (lam := lamI Q a b) hQ (fun hz => lamI_per Q a b hz) (by decide) (m + 1),
    ← clsT_circ] at h
  show (clsT Q a b (m + 1)).natAbs ≤ 24 * (m + 1)
  generalize (clsT Q a b (m + 1)).natAbs = X at h ⊢
  omega

/-- **`T1aAgg` from the per-class identities** (class-table bound discharged by `clsT_bd`). -/
theorem t1aAgg_of_classes' (sc : ScaleE) (c : Nat → Int) {B : Nat} (hc : CBd c B) (K : Int) {Q : Nat} (hQ : 0 < Q)
    (lam : ZW → ZW) (hlam : ∀ z : ZW, lam z = lam ⟨z.re % (Q : ℤ), z.im % (Q : ℤ)⟩)
    (hcirc : ∀ m, CS.circ m (fun z => (lam z).re * trW z) = K * c m) (E : Nat → Nat → Cx)
    (hE : ∀ a b, a < Q → b < Q → lam ⟨(a : ℤ), (b : ℤ)⟩ ≠ 0 → IsEcal Q a b (E a b))
    (hJ : ∀ a b, a < Q → b < Q → lam ⟨(a : ℤ), (b : ℤ)⟩ ≠ 0 →
      Eqv (piC * LamPE sc 1 (clsT Q a b) (clsT_bd hQ a b) oneB) (ofR s3 * ofR (E a b).re)) :
    T1aAgg sc c hc Q lam K :=
  t1aAgg_of_classes sc c hc K hQ lam hlam hcirc (fun a b => clsT_bd hQ a b) E hE hJ

end TDLean.Millennium.BSD.RVZ
-- guards --

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.lamI_per' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lamI_per

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.clsT_circ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms clsT_circ

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.clsT_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms clsT_bd

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.t1aAgg_of_classes'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms t1aAgg_of_classes'
