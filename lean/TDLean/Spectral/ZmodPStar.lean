/-
  TDLean.Spectral.ZmodPStar

  ORACLE: spectral-theory/ZmodPStar.v

  WHAT IS PROVED. For a prime `p`, on residues `1 ≤ x ≤ p − 1` (natural numbers):
  `p ∤ x`; cancellation `c x ≡ c y ⇒ x ≡ y (mod p)` for `p ∤ c`; closure and injectivity of
  `x ↦ (a x) mod p` on `[1, p−1]`, hence it permutes `[1, p−1]` (`units_perm`); `(p−1)!` is
  prime to `p` (`Pi_coprime`); and Fermat's little theorem `a^(p−1) mod p = 1` for
  `1 ≤ a ≤ p−1` (`fermat`). Generic list facts (injective maps keep `Nodup`, products are
  permutation invariant, products commute with `mod`, `∏ (a x) = a^len · ∏ x`).

  TRANSCRIPTION. Coq's `prime (Z.of_nat p)` (Znumtheory) ↦ `Nat.Prime p`; the two agree by
  `Nat.prime_iff_prime_int`. `Nat.divide` ↦ `∣`; `seq 1 (p-1)` ↦ `List.range' 1 (p-1)`;
  `fold_right Nat.mul 1` ↦ `List.prod` (equal by definition up to `List.prod_eq_foldr`);
  `Permutation` ↦ `List.Perm`; `Exists P l` ↦ `∃ x ∈ l, P x`.

  MATHLIB IDENTIFICATIONS.
  * `fermat` is `ZMod.pow_card_sub_one_eq_one` read through `ZMod.val_natCast`; the
    residues `[1, p−1]` are the `x` with `(x : ZMod p) ≠ 0`, i.e. units of `ZMod p`
    (`units_iff_ne_zero`); `Nat.card (ZMod p)ˣ = p − 1` (`card_units`), and the units form
    a cyclic group (`units_isCyclic`, mathlib's instance for finite subgroups of a field's
    units).
  * `units_perm` is the bijection `(ZMod p)ˣ → (ZMod p)ˣ`, `u ↦ a u` (`mulLeft_bijective`).
  * `cancel_mod` is cancellation in the field `ZMod p`; `prime_mult_nat` is
    `Nat.Prime.dvd_mul`; `prime_div_prod` is `Prime.dvd_prod_iff`.

  FINDINGS. All statements true as stated. `unit_not_div` needs no primality and holds for
  every `p` (for `p = 0` the range is empty).

  AXIOMS: `[propext, Classical.choice, Quot.sound]` (Coq: closed; LEDGER §2).
-/
import TDLean.Spectral.ProfiniteCRT
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.List.Perm.Subperm
import Mathlib.Algebra.BigOperators.Associated

namespace TDLean.Spectral.ZmodPStar

/-- ORACLE: spectral-theory/ZmodPStar.v : Zof_nat_divide_inv. -/
theorem Zof_nat_divide_inv (p a : ℕ) (h : (p : ℤ) ∣ (a : ℤ)) : p ∣ a :=
  Int.natCast_dvd_natCast.mp h

/-- ORACLE: spectral-theory/ZmodPStar.v : prime_mult_nat. -/
theorem prime_mult_nat (p a b : ℕ) (hp : p.Prime) (h : p ∣ a * b) : p ∣ a ∨ p ∣ b :=
  hp.dvd_mul.mp h

/-- ORACLE: spectral-theory/ZmodPStar.v : unit_not_div. -/
theorem unit_not_div (p x : ℕ) (h1 : 1 ≤ x) (h2 : x ≤ p - 1) : ¬ p ∣ x := by
  rintro ⟨k, rfl⟩
  rcases k with _ | k
  · omega
  · have : p ≤ p * (k + 1) := Nat.le_mul_of_pos_right p (by omega)
    omega

theorem natCast_ne_zero {p c : ℕ} (hc : ¬ p ∣ c) : (c : ZMod p) ≠ 0 := by
  rwa [Ne, ZMod.natCast_eq_zero_iff]

/-- ORACLE: spectral-theory/ZmodPStar.v : cancel_mod. -/
theorem cancel_mod (p c x y : ℕ) (hp : p.Prime) (hc : ¬ p ∣ c)
    (h : (c * x) % p = (c * y) % p) : x % p = y % p := by
  haveI := Fact.mk hp
  rw [← ZMod.natCast_eq_natCast_iff'] at h ⊢
  push_cast at h
  exact mul_left_cancel₀ (natCast_ne_zero hc) h

/-- ORACLE: spectral-theory/ZmodPStar.v : mulmod_in_units. -/
theorem mulmod_in_units (p a x : ℕ) (hp : p.Prime) (ha : ¬ p ∣ a) (hx : ¬ p ∣ x) :
    1 ≤ (a * x) % p ∧ (a * x) % p ≤ p - 1 := by
  have hne : (a * x) % p ≠ 0 := fun h0 =>
    (prime_mult_nat p a x hp (Nat.dvd_of_mod_eq_zero h0)).elim ha hx
  have := Nat.mod_lt (a * x) hp.pos
  omega

/-- ORACLE: spectral-theory/ZmodPStar.v : mulmod_inj. -/
theorem mulmod_inj (p a x y : ℕ) (hp : p.Prime) (ha : ¬ p ∣ a)
    (hx : 1 ≤ x ∧ x ≤ p - 1) (hy : 1 ≤ y ∧ y ≤ p - 1) (h : (a * x) % p = (a * y) % p) :
    x = y := by
  have hm := cancel_mod p a x y hp ha h
  have := hp.two_le
  rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hm

/-- ORACLE: spectral-theory/ZmodPStar.v : NoDup_map_inj. -/
theorem NoDup_map_inj {A B : Type*} (f : A → B) (l : List A)
    (hinj : ∀ x y, x ∈ l → y ∈ l → f x = f y → x = y) (hnd : l.Nodup) : (l.map f).Nodup :=
  hnd.map_on fun x hx y hy => hinj x y hx hy

/-- ORACLE: spectral-theory/ZmodPStar.v : fold_mul_perm. -/
theorem fold_mul_perm (l1 l2 : List ℕ) (h : l1.Perm l2) : l1.prod = l2.prod := h.prod_eq

/-- ORACLE: spectral-theory/ZmodPStar.v : prod_map_mod. -/
theorem prod_map_mod (p : ℕ) (g : ℕ → ℕ) (l : List ℕ) :
    (l.map fun x => g x % p).prod % p = (l.map g).prod % p := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [List.map_cons, List.prod_cons, Nat.mul_mod, ih, Nat.mod_mod]

/-- ORACLE: spectral-theory/ZmodPStar.v : prod_scale. -/
theorem prod_scale (a : ℕ) (l : List ℕ) :
    (l.map fun x => a * x).prod = a ^ l.length * l.prod := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.prod_cons, ih, List.length_cons]; ring

/-- ORACLE: spectral-theory/ZmodPStar.v : units_perm. -/
theorem units_perm (p a : ℕ) (hp : p.Prime) (ha : ¬ p ∣ a) :
    ((List.range' 1 (p - 1)).map fun x => (a * x) % p).Perm (List.range' 1 (p - 1)) := by
  have hnd : ((List.range' 1 (p - 1)).map fun x => (a * x) % p).Nodup := by
    refine NoDup_map_inj _ _ (fun x y hx hy hxy => ?_) List.nodup_range'
    rw [List.mem_range'_1] at hx hy
    exact mulmod_inj p a x y hp ha ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hxy
  refine (List.subperm_of_subset hnd fun z hz => ?_).perm_of_length_le (by simp)
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
  rw [List.mem_range'_1] at hx ⊢
  have := mulmod_in_units p a x hp ha (unit_not_div p x (by omega) (by omega))
  omega

/-- ORACLE: spectral-theory/ZmodPStar.v : prime_div_prod. -/
theorem prime_div_prod (p : ℕ) (l : List ℕ) (hp : p.Prime) (h : p ∣ l.prod) :
    ∃ x ∈ l, p ∣ x :=
  (Nat.prime_iff.mp hp).dvd_prod_iff.mp h

/-- ORACLE: spectral-theory/ZmodPStar.v : Pi_coprime. -/
theorem Pi_coprime (p : ℕ) (hp : p.Prime) : ¬ p ∣ (List.range' 1 (p - 1)).prod := by
  intro hd
  obtain ⟨x, hx, hdx⟩ := prime_div_prod p _ hp hd
  rw [List.mem_range'_1] at hx
  exact unit_not_div p x (by omega) (by omega) hdx

/-- ORACLE: spectral-theory/ZmodPStar.v : fermat. `a^(p−1) mod p = 1` for `1 ≤ a ≤ p−1`. -/
theorem fermat (p a : ℕ) (hp : p.Prime) (ha1 : 1 ≤ a) (ha2 : a ≤ p - 1) :
    a ^ (p - 1) % p = 1 := by
  haveI := Fact.mk hp
  have hne : (a : ZMod p) ≠ 0 := natCast_ne_zero (unit_not_div p a ha1 ha2)
  have h := ZMod.pow_card_sub_one_eq_one hne
  rw [← ZMod.val_natCast, Nat.cast_pow, h, ZMod.val_one]

/-- `fermat` by the Coq route: the permutation `units_perm` fixes `(p−1)!` mod `p`, which then
  cancels by `Pi_coprime`. -/
theorem fermat_by_permutation (p a : ℕ) (hp : p.Prime) (ha1 : 1 ≤ a) (ha2 : a ≤ p - 1) :
    a ^ (p - 1) % p = 1 := by
  have ha := unit_not_div p a ha1 ha2
  set Pi := (List.range' 1 (p - 1)).prod
  have hA : ((List.range' 1 (p - 1)).map fun x => (a * x) % p).prod = Pi :=
    fold_mul_perm _ _ (units_perm p a hp ha)
  have hB := prod_map_mod p (fun x => a * x) (List.range' 1 (p - 1))
  rw [hA, prod_scale, List.length_range'] at hB
  have hc : (Pi * a ^ (p - 1)) % p = (Pi * 1) % p := by rw [mul_one, mul_comm, ← hB]
  have hf := cancel_mod p Pi _ 1 hp (Pi_coprime p hp) hc
  rw [hf, Nat.mod_eq_of_lt hp.one_lt]

/-! ## The units of `ZMod p` -/

/-- The residues `1 ≤ x ≤ p−1` are exactly those whose class is a unit of `ZMod p`. -/
theorem units_iff_ne_zero (p x : ℕ) (hp : p.Prime) (hx : x < p) :
    (1 ≤ x ∧ x ≤ p - 1) ↔ IsUnit (x : ZMod p) := by
  haveI := Fact.mk hp
  rw [isUnit_iff_ne_zero, Ne, ZMod.natCast_eq_zero_iff]
  constructor
  · rintro ⟨h1, h2⟩; exact unit_not_div p x h1 h2
  · intro h
    refine ⟨Nat.one_le_iff_ne_zero.mpr fun h0 => h (h0 ▸ dvd_zero p), by omega⟩

/-- `|(ZMod p)ˣ| = p − 1`. -/
theorem card_units (p : ℕ) (hp : p.Prime) : Nat.card (ZMod p)ˣ = p - 1 := by
  haveI := Fact.mk hp
  rw [Nat.card_eq_fintype_card, ZMod.card_units]

/-- `(ZMod p)ˣ` is cyclic. -/
theorem units_isCyclic (p : ℕ) (hp : p.Prime) : IsCyclic (ZMod p)ˣ := by
  haveI := Fact.mk hp
  infer_instance

/-- `units_perm` in group form: left multiplication by a unit is a bijection. -/
theorem mulLeft_bijective (p : ℕ) (u : (ZMod p)ˣ) : Function.Bijective (fun v => u * v) :=
  (Equiv.mulLeft u).bijective

end TDLean.Spectral.ZmodPStar
