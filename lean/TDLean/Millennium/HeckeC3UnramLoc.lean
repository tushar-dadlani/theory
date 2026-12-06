import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

set_option linter.style.longLine false

/-!
# Route C+ (unramified half, U3): the localisation `A[1/u]`, hand-rolled and choice-free

For a commutative ring `A` and `u ∈ A`, `Loc u` is the ring of fractions `x / uᵏ`, the quotient of
`A × ℕ` by `(x, k) ~ (y, l) ⟺ ∃ m, uᵐ (uˡ x − uᵏ y) = 0`. The ring structure is built by hand (no
Mathlib `Localization`, no `Ideal.Quotient`), so nothing depends on `Classical.choice`.

Results used by `HeckeC3Unram`:
* `Loc.of : A →+* Loc u`, `Loc.of_u_mul_inv` (`u` becomes invertible);
* `Loc.can2`: if `2` is cancellable in `A`, it is in `Loc u`;
* `Loc.nondeg`: if no power of `u` lies in `(1+i)A`, then `1 ∉ (1+i)·Loc u`;
* `Loc.two_dvd`: `u·z ∈ 2A` ⟹ `of z ∈ 2·Loc u`.
-/

namespace TDLean.Millennium.HeckeC3UnramLoc

variable {A : Type} [CommRing A] (u : A)

/-- the fraction relation -/
def rel (a b : A × ℕ) : Prop := ∃ m : ℕ, u ^ m * (u ^ b.2 * a.1 - u ^ a.2 * b.1) = 0

theorem rel_refl (a : A × ℕ) : rel u a a := ⟨0, by ring⟩

theorem rel_symm {a b : A × ℕ} (h : rel u a b) : rel u b a := by
  obtain ⟨m, hm⟩ := h
  exact ⟨m, by linear_combination (-1 : A) * hm⟩

theorem rel_trans {a b c : A × ℕ} (h1 : rel u a b) (h2 : rel u b c) : rel u a c := by
  obtain ⟨m, hm⟩ := h1
  obtain ⟨n, hn⟩ := h2
  refine ⟨m + n + b.2, ?_⟩
  linear_combination (u ^ n * u ^ c.2) * hm + (u ^ m * u ^ a.2) * hn

/-- the setoid -/
def setoid : Setoid (A × ℕ) := ⟨rel u, ⟨rel_refl u, rel_symm u, rel_trans u⟩⟩

def addF (a b : A × ℕ) : A × ℕ := (u ^ b.2 * a.1 + u ^ a.2 * b.1, a.2 + b.2)
def mulF (a b : A × ℕ) : A × ℕ := (a.1 * b.1, a.2 + b.2)
def negF (a : A × ℕ) : A × ℕ := (-a.1, a.2)

theorem addF_resp {a a' b b' : A × ℕ} (ha : rel u a a') (hb : rel u b b') :
    rel u (addF u a b) (addF u a' b') := by
  obtain ⟨m, hm⟩ := ha
  obtain ⟨n, hn⟩ := hb
  refine ⟨m + n, ?_⟩
  simp only [addF, pow_add]
  linear_combination (u ^ n * u ^ b.2 * u ^ b'.2) * hm + (u ^ m * u ^ a.2 * u ^ a'.2) * hn

theorem mulF_resp {a a' b b' : A × ℕ} (ha : rel u a a') (hb : rel u b b') :
    rel u (mulF a b) (mulF a' b') := by
  obtain ⟨m, hm⟩ := ha
  obtain ⟨n, hn⟩ := hb
  refine ⟨m + n, ?_⟩
  simp only [mulF, pow_add]
  linear_combination (u ^ n * u ^ b'.2 * b.1) * hm + (u ^ m * u ^ a.2 * a'.1) * hn

theorem negF_resp {a a' : A × ℕ} (ha : rel u a a') : rel u (negF a) (negF a') := by
  obtain ⟨m, hm⟩ := ha
  exact ⟨m, by simp only [negF]; linear_combination (-1 : A) * hm⟩

/-- **`A[1/u]`** -/
def Loc : Type := Quotient (setoid u)

namespace Loc

variable {u}

/-- the fraction `x / uᵏ` -/
def mk (x : A) (k : ℕ) : Loc u := Quotient.mk (setoid u) (x, k)

theorem mk_eq {x y : A} {k l : ℕ} (m : ℕ) (h : u ^ m * (u ^ l * x - u ^ k * y) = 0) :
    (mk x k : Loc u) = mk y l := Quotient.sound ⟨m, h⟩

theorem eq_rel {x y : A} {k l : ℕ} (h : (mk x k : Loc u) = mk y l) :
    ∃ m : ℕ, u ^ m * (u ^ l * x - u ^ k * y) = 0 := Quotient.exact h

theorem ind {P : Loc u → Prop} (h : ∀ x k, P (mk x k)) : ∀ z, P z :=
  Quotient.ind fun a => h a.1 a.2

instance : Zero (Loc u) := ⟨mk 0 0⟩
instance : One (Loc u) := ⟨mk 1 0⟩
instance : Add (Loc u) :=
  ⟨Quotient.map₂ (addF u) fun _ _ ha _ _ hb => addF_resp u ha hb⟩
instance : Mul (Loc u) :=
  ⟨Quotient.map₂ mulF fun _ _ ha _ _ hb => mulF_resp u ha hb⟩
instance : Neg (Loc u) := ⟨Quotient.map negF fun _ _ ha => negF_resp u ha⟩

theorem mk_add (x y : A) (k l : ℕ) :
    (mk x k : Loc u) + mk y l = mk (u ^ l * x + u ^ k * y) (k + l) := rfl
theorem mk_mul (x y : A) (k l : ℕ) : (mk x k : Loc u) * mk y l = mk (x * y) (k + l) := rfl
theorem mk_neg (x : A) (k : ℕ) : -(mk x k : Loc u) = mk (-x) k := rfl
theorem zero_def : (0 : Loc u) = mk 0 0 := rfl
theorem one_def : (1 : Loc u) = mk 1 0 := rfl

instance : Sub (Loc u) := ⟨fun a b => a + -b⟩

/-- `Loc u` is a commutative ring. -/
instance instCommRing : CommRing (Loc u) where
  add_assoc := by
    refine ind fun x k => ind fun y l => ind fun z n => ?_
    simp only [mk_add]; exact mk_eq 0 (by ring)
  zero_add := by
    refine ind fun x k => ?_
    simp only [zero_def, mk_add]; exact mk_eq 0 (by ring)
  add_zero := by
    refine ind fun x k => ?_
    simp only [zero_def, mk_add]; exact mk_eq 0 (by ring)
  nsmul := nsmulRec
  add_comm := by
    refine ind fun x k => ind fun y l => ?_
    simp only [mk_add]; exact mk_eq 0 (by ring)
  left_distrib := by
    refine ind fun x k => ind fun y l => ind fun z n => ?_
    simp only [mk_add, mk_mul]; exact mk_eq 0 (by ring)
  right_distrib := by
    refine ind fun x k => ind fun y l => ind fun z n => ?_
    simp only [mk_add, mk_mul]; exact mk_eq 0 (by ring)
  zero_mul := by
    refine ind fun x k => ?_
    simp only [zero_def, mk_mul]; exact mk_eq 0 (by ring)
  mul_zero := by
    refine ind fun x k => ?_
    simp only [zero_def, mk_mul]; exact mk_eq 0 (by ring)
  mul_assoc := by
    refine ind fun x k => ind fun y l => ind fun z n => ?_
    simp only [mk_mul]; exact mk_eq 0 (by ring)
  one_mul := by
    refine ind fun x k => ?_
    simp only [one_def, mk_mul]; exact mk_eq 0 (by ring)
  mul_one := by
    refine ind fun x k => ?_
    simp only [one_def, mk_mul]; exact mk_eq 0 (by ring)
  zsmul := zsmulRec
  neg_add_cancel := by
    refine ind fun x k => ?_
    change mk _ _ + mk _ _ = mk 0 0
    simp only [mk_add]; exact mk_eq 0 (by ring)
  mul_comm := by
    refine ind fun x k => ind fun y l => ?_
    simp only [mk_mul]; exact mk_eq 0 (by ring)

/-- the structure map `A → A[1/u]` -/
def of : A →+* Loc u where
  toFun x := mk x 0
  map_one' := rfl
  map_mul' x y := by change mk _ _ = mk _ _; exact mk_eq 0 (by ring)
  map_zero' := rfl
  map_add' x y := by change mk _ _ = mk _ _; exact mk_eq 0 (by ring)

theorem of_apply (x : A) : (of x : Loc u) = mk x 0 := rfl

theorem mk_eq_of_mul (x : A) (k : ℕ) : (mk x k : Loc u) * of (u ^ k) = of x := by
  rw [of_apply, of_apply, mk_mul]; exact mk_eq 0 (by ring)

/-- `u` is invertible in `A[1/u]`. -/
theorem of_u_mul_inv : (of u : Loc u) * mk 1 1 = 1 := by
  rw [of_apply, mk_mul, one_def]; exact mk_eq 0 (by ring)

theorem two_mk (x : A) (k : ℕ) : (2 : Loc u) * mk x k = mk (2 * x) k := by
  have h2 : (2 : Loc u) = of 2 := by rw [map_ofNat]
  rw [h2, of_apply, mk_mul]; exact mk_eq 0 (by ring)

/-- `2` cancellable in `A` ⟹ cancellable in `A[1/u]`. -/
theorem can2 (hA : ∀ x : A, 2 * x = 0 → x = 0) : ∀ z : Loc u, 2 * z = 0 → z = 0 := by
  refine ind fun x k h => ?_
  rw [two_mk, zero_def] at h
  obtain ⟨m, hm⟩ := eq_rel h
  have h0 : u ^ m * x = 0 := hA _ (by linear_combination hm)
  exact mk_eq m (by linear_combination h0)

/-- No power of `u` in `(1+i)A` ⟹ `1 ∉ (1+i)·A[1/u]`. -/
theorem nondeg (i : A) (hu : ∀ (n : ℕ) (x : A), u ^ n ≠ (1 + i) * x) :
    ∀ w : Loc u, (1 + of i) * w = 1 → False := by
  refine ind fun x k h => ?_
  have e : (1 + of i : Loc u) * mk x k = mk ((1 + i) * x) k := by
    rw [of_apply, one_def, mk_add, mk_mul]; exact mk_eq 0 (by ring)
  rw [e, one_def] at h
  obtain ⟨m, hm⟩ := eq_rel h
  exact hu (m + k) (u ^ m * x) (by linear_combination (-1 : A) * hm)

/-- `u·z ∈ 2A` ⟹ `of z ∈ 2·A[1/u]`. -/
theorem two_dvd {z s : A} (h : u * z = 2 * s) : (of z : Loc u) = 2 * mk s 1 := by
  rw [two_mk, of_apply]; exact mk_eq 0 (by linear_combination h)

end Loc

end TDLean.Millennium.HeckeC3UnramLoc

/-! ## Axiom guards -/
open TDLean.Millennium.HeckeC3UnramLoc

/-- info: 'TDLean.Millennium.HeckeC3UnramLoc.Loc.instCommRing' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Loc.instCommRing

/-- info: 'TDLean.Millennium.HeckeC3UnramLoc.Loc.can2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Loc.can2

/-- info: 'TDLean.Millennium.HeckeC3UnramLoc.Loc.nondeg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Loc.nondeg

/-- info: 'TDLean.Millennium.HeckeC3UnramLoc.Loc.two_dvd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Loc.two_dvd
