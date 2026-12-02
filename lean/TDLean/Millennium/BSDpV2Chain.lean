import TDLean.Millennium.BSDpMod8
import TDLean.Millennium.ClassNoBC4

/-!
# `v₂(S_p) = 4` and `L(E_p, 1) ≠ 0` for primes `p ≡ 1 (mod 8)`, `p ≠ x² + 32y²`, from C1 (choice-free)

The chain of `docs/conjectures.md` (C1), with each link explicit:

* **C1** (conjecture, tested on all primes `p ≡ 1 (8)` below 12000): `S_p ≡ 4·h(−4p) (mod 32)`, stated as the
  proposition `C1 p` about Birch's sum `K41.S p` and the class number `ClassNo.classNo (4p)` (reduced forms).
* **Barrucand–Cohn** (one direction): `p ≢ x² + 32y² ⟹ h(−4p) ≡ 4 (mod 8)`. Taken as a hypothesis in the
  uniform statement; **discharged for `p < 20000`** by the kernel check `ClassNo.bc_lt_20000`.
* **Birch** (`LamP_one_zero_iff`, uniform for root number `1`): `Λ_p(1) = 0 ↔ S_p = 0`.

Results:
* `S_mod32_of_C1`: C1 + Barrucand–Cohn ⟹ `Re S_p ≡ 16 (mod 32)`, i.e. `v₂(S_p) = 4` (the excess `e(p) = 2` of
  `docs/patterns.md`, D11).
* `LamP_one_ne_of_C1`: C1 + Barrucand–Cohn ⟹ `Λ_p(1) ≠ 0`, uniformly.
* `LamP_one_ne_of_C1_lt20000`: for `p < 20000` only C1 is assumed.

So C1 is the single missing input for a uniform nonvanishing theorem on a family of primes with Selmer rank 2.

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.BSD.V2

open TDLean.Millennium.BSD.K41 TDLean.Millennium.BSD.KM8
open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Constructive TDLean.Constructive.Cx TDLean.Millennium.BSD.MCx

/-- **C1**: `Re S_p ≡ 4·h(−4p) (mod 32)`. -/
def C1 (p : Nat) : Prop := ((K41.S p).1 - 4 * (ClassNo.classNo (4 * p) : Int)) % 32 = 0

theorem three_le1 {p : Nat} (hp : IsPrime p) (h8 : p % 8 = 1) : 3 ≤ p := by
  rcases (show p = 1 ∨ 3 ≤ p by omega) with h | h
  · subst h; exact absurd hp.1 (by decide)
  · exact h

theorem rootNP_p1 {p : Nat} (hp : IsPrime p) (h8 : p % 8 = 1) : rootNP p = 1 := by
  rw [rootNP_mod8 hp (three_le1 hp h8), if_pos (Or.inl h8)]

/-- **C1 + `h(−4p) ≡ 4 (mod 8)` ⟹ `Re S_p ≡ 16 (mod 32)`**, i.e. `v₂(Re S_p) = 4`. -/
theorem S_mod32_of_C1 {p : Nat} (hC : C1 p) (hBC : ClassNo.classNo (4 * p) % 8 = 4) :
    (K41.S p).1 % 32 = 16 := by
  unfold C1 at hC; omega

theorem S_ne_of_C1 {p : Nat} (hC : C1 p) (hBC : ClassNo.classNo (4 * p) % 8 = 4) : K41.S p ≠ (0, 0) := by
  intro h
  have h16 := S_mod32_of_C1 hC hBC
  rw [h] at h16
  exact absurd h16 (by decide)

/-- **`Λ_p(1) ≠ 0` from C1 and Barrucand–Cohn**, uniformly in the prime `p ≡ 1 (mod 8)`. -/
theorem LamP_one_ne_of_C1 {p : Nat} (hp : IsPrime p) (h8 : p % 8 = 1) (hC : C1 p)
    (hBC : ClassNo.classNo (4 * p) % 8 = 4) :
    ¬ Eqv (LamP p (rootNP p) (cP p) (cP_bd (by omega)) oneB) (ofR (R.ofQ 0)) := fun h =>
  S_ne_of_C1 hC hBC ((LamP_one_zero_iff hp (three_le1 hp h8) (rootNP_p1 hp h8)).1 h)

/-- **`Λ_p(1) ≠ 0` for `p ≡ 1 (8)`, `p ≠ x² + 32y²`, `p < 20000`, from C1 alone** (Barrucand–Cohn by kernel check). -/
theorem LamP_one_ne_of_C1_lt20000 {p : Nat} (hp : IsPrime p) (h8 : p % 8 = 1) (hlt : p < 20000)
    (hne : ∀ x y : Nat, p ≠ x ^ 2 + 32 * y ^ 2) (hC : C1 p) :
    ¬ Eqv (LamP p (rootNP p) (cP p) (cP_bd (by omega)) oneB) (ofR (R.ofQ 0)) :=
  LamP_one_ne_of_C1 hp h8 hC (ClassNo.bc_lt_20000 hp h8 hlt hne)

/-- info: 'TDLean.Millennium.BSD.V2.S_mod32_of_C1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms S_mod32_of_C1

/-- info: 'TDLean.Millennium.BSD.V2.LamP_one_ne_of_C1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LamP_one_ne_of_C1

/-- info: 'TDLean.Millennium.BSD.V2.LamP_one_ne_of_C1_lt20000' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LamP_one_ne_of_C1_lt20000

end TDLean.Millennium.BSD.V2
