import TDLean.Millennium.HeckeC3TorU
import TDLean.Millennium.HeckeC3Label
import TDLean.Millennium.HeckeC3PseudoInv

set_option linter.style.longLine false
set_option linter.unusedSectionVars false

/-!
# PairCong consolidation L3.1 (ladder): the integral elements `L g ∈ A` of `RouteCHyp`

`docs/paircong_consolidation.md` §3 (the integrality lemma and how it is applied), §8 (L0.3, L3.1).
`A = AF Fd.Q = ℤ₍₂₎[i][T]/F_off`. Choice-free.

**Route** (§3, as designed): route C's own multiplication ladder, pushed to `u`, pseudo-inverted, and made
integral by `HeckeC3Frob.integral_of_root`.
* §1 `Q2 B t = B[S]/(S² − t)` (hand-rolled `CommRing`), the value maps `S ↦ x` (`x² = φ t`), and the
  **parity** of the ladder: `emMul i (S, 1) a b` has one coordinate in `B` and the other in `B·S`
  (`typ_emMul`), so `Φ²`, `Ψ²` lie in `B` (`sq_ev`).
* §2 `1 − 4T` is a unit of `A` (`inv14`: `4^n F(T) = 0` rewritten at `Y = 4T`, `G(1) = 1 + 4w` odd).
* §3 the Frobenius from `φ = [1 + i]` alone: `σ_φ T = T(T − 1 + i)/(1 − 4T)`, `σ_φ^{e+1} = id` by values,
  hence `z^{2^{e+1}} ≡ z` and **`A/(1 + i)` is reduced** (`red_of_phi`). (This only needs `hfrob`, not
  the other ladder elements, so there is no circularity.)
* §4 **`lift_of_ratio`**: if `N, z ∈ A`, the values of `z` are invertible and `val N = val z · ρ(g·h)` at every
  root, then some `L ∈ A` has values `ρ(g·h)` (`pinv_of_values`, `decomp`, `integral_of_root`).
* §5 route C: for `g = [(g₁, g₂)]`, `(Φ, Ψ) = emMul i (S, 1) a b` over `Q2 A (D⁻¹(1 − 4T))` with
  `a ≡ dlU(g)`, `b ≡ −dlV(g)` (`HeckeC3Label.ab_exists`); `N = Ψ² − DΦ²`, `z = 4Ψ²`; the values are
  `HeckeC3Label.wlab_relabel`. **`ladder_exists`** (finite choice over the enumeration of `G`).

Why not Lagrange interpolation from values: the values `u(g·h_k)` lie in `CxQ`, and the interpolation
coefficients are symmetric functions of them only after the Galois action is known (which is what is
being built); there is no way to see that they lie in `ℤ₍₂₎[i]` without descent. The ladder gives the
coefficients over `ℤ[i]` by construction.
-/

namespace TDLean.Millennium.HeckeC3Ladder

open TDLean.Constructive (CxQ)
open TDLean.TorsorAlg (Fev vsum vsum_succ vsum_zero vsum_congr vsum_mul_left vsum_eq_zero vsum_add)
open TDLean.Millennium.HeckeC3Unram (rh_sub rh_neg)
open TDLean.Millennium.HeckeC3OddLoc (OL)
open TDLean.Millennium.HeckeC3PolyQuot (QD AF Fev_map vsum_map vsum_sub fin_choice)
open TDLean.Millennium.HeckeC3Frob
open TDLean.Millennium.HeckeC3PseudoInv (pinv_of_values vsum_mul_right)
open TDLean.Millennium.HeckeC3TorU (FData TorVals)
open TDLean.Millennium.HeckeC3GroupG (Enum)
open TDLean.Constructive.EllGoodModel (Dt)
open TDLean.EllMul

/-! ## 1. `B[S]/(S² − t)` and the parity of the ladder -/

/-- `a + bS`, `S² = t` -/
structure Q2 (B : Type) (t : B) where
  a : B
  b : B

namespace Q2

variable {B : Type} [CommRing B] {t : B}

theorem ext' {x y : Q2 B t} (h1 : x.a = y.a) (h2 : x.b = y.b) : x = y := by
  cases x; cases y; simp only at h1 h2; rw [h1, h2]

instance : Zero (Q2 B t) := ⟨⟨0, 0⟩⟩
instance : One (Q2 B t) := ⟨⟨1, 0⟩⟩
instance : Add (Q2 B t) := ⟨fun x y => ⟨x.a + y.a, x.b + y.b⟩⟩
instance : Mul (Q2 B t) := ⟨fun x y => ⟨x.a * y.a + t * (x.b * y.b), x.a * y.b + x.b * y.a⟩⟩
instance : Neg (Q2 B t) := ⟨fun x => ⟨-x.a, -x.b⟩⟩
instance : Sub (Q2 B t) := ⟨fun x y => ⟨x.a - y.a, x.b - y.b⟩⟩
instance : NatCast (Q2 B t) := ⟨fun n => ⟨n, 0⟩⟩
instance : IntCast (Q2 B t) := ⟨fun n => ⟨n, 0⟩⟩

@[simp] theorem zero_a : (0 : Q2 B t).a = 0 := rfl
@[simp] theorem zero_b : (0 : Q2 B t).b = 0 := rfl
@[simp] theorem one_a : (1 : Q2 B t).a = 1 := rfl
@[simp] theorem one_b : (1 : Q2 B t).b = 0 := rfl
@[simp] theorem add_a (x y : Q2 B t) : (x + y).a = x.a + y.a := rfl
@[simp] theorem add_b (x y : Q2 B t) : (x + y).b = x.b + y.b := rfl
@[simp] theorem mul_a (x y : Q2 B t) : (x * y).a = x.a * y.a + t * (x.b * y.b) := rfl
@[simp] theorem mul_b (x y : Q2 B t) : (x * y).b = x.a * y.b + x.b * y.a := rfl
@[simp] theorem neg_a (x : Q2 B t) : (-x).a = -x.a := rfl
@[simp] theorem neg_b (x : Q2 B t) : (-x).b = -x.b := rfl
@[simp] theorem sub_a (x y : Q2 B t) : (x - y).a = x.a - y.a := rfl
@[simp] theorem sub_b (x y : Q2 B t) : (x - y).b = x.b - y.b := rfl
@[simp] theorem natCast_a (n : ℕ) : (n : Q2 B t).a = n := rfl
@[simp] theorem natCast_b (n : ℕ) : (n : Q2 B t).b = 0 := rfl
@[simp] theorem intCast_a (n : ℤ) : (n : Q2 B t).a = n := rfl
@[simp] theorem intCast_b (n : ℤ) : (n : Q2 B t).b = 0 := rfl

instance instCommRing : CommRing (Q2 B t) where
  add_assoc x y z := ext' (by simp only [add_a]; ring) (by simp only [add_b]; ring)
  zero_add x := ext' (by simp only [add_a, zero_a]; ring) (by simp only [add_b, zero_b]; ring)
  add_zero x := ext' (by simp only [add_a, zero_a]; ring) (by simp only [add_b, zero_b]; ring)
  nsmul := nsmulRec
  add_comm x y := ext' (by simp only [add_a]; ring) (by simp only [add_b]; ring)
  left_distrib x y z := ext' (by simp only [add_a, add_b, mul_a]; ring) (by simp only [add_a, add_b, mul_b]; ring)
  right_distrib x y z := ext' (by simp only [add_a, add_b, mul_a]; ring) (by simp only [add_a, add_b, mul_b]; ring)
  zero_mul x := ext' (by simp only [mul_a, zero_a, zero_b]; ring) (by simp only [mul_b, zero_a, zero_b]; ring)
  mul_zero x := ext' (by simp only [mul_a, zero_a, zero_b]; ring) (by simp only [mul_b, zero_a, zero_b]; ring)
  mul_assoc x y z := ext' (by simp only [mul_a, mul_b]; ring) (by simp only [mul_a, mul_b]; ring)
  one_mul x := ext' (by simp only [mul_a, one_a, one_b]; ring) (by simp only [mul_b, one_a, one_b]; ring)
  mul_one x := ext' (by simp only [mul_a, one_a, one_b]; ring) (by simp only [mul_b, one_a, one_b]; ring)
  natCast_zero := ext' (by simp only [natCast_a, zero_a, Nat.cast_zero]) rfl
  natCast_succ n := ext' (by simp only [natCast_a, add_a, one_a, Nat.cast_succ])
    (by simp only [natCast_b, add_b, one_b, add_zero])
  intCast_ofNat n := ext' (by simp only [intCast_a, natCast_a, Int.cast_natCast]) rfl
  intCast_negSucc n := ext' (by simp only [intCast_a, neg_a, natCast_a, Int.cast_negSucc])
    (by simp only [intCast_b, neg_b, natCast_b, neg_zero])
  zsmul := zsmulRec
  neg_add_cancel x := ext' (by simp only [add_a, neg_a, zero_a]; ring) (by simp only [add_b, neg_b, zero_b]; ring)
  sub_eq_add_neg x y := ext' (by simp only [sub_a, add_a, neg_a]; ring) (by simp only [sub_b, add_b, neg_b]; ring)
  mul_comm x y := ext' (by simp only [mul_a]; ring) (by simp only [mul_b]; ring)

/-- `B → B[S]` -/
def inl : B →+* Q2 B t where
  toFun r := ⟨r, 0⟩
  map_one' := rfl
  map_mul' x y := ext' (by simp only [mul_a]; ring) (by simp only [mul_b]; ring)
  map_zero' := rfl
  map_add' x y := ext' rfl (by simp only [add_b]; ring)

@[simp] theorem inl_a (r : B) : (inl r : Q2 B t).a = r := rfl
@[simp] theorem inl_b (r : B) : (inl r : Q2 B t).b = 0 := rfl

/-- `S` -/
def S : Q2 B t := ⟨0, 1⟩

section ev

variable {C : Type} [CommRing C] (φ : B →+* C) (x : C) (hx : x * x = φ t)

/-- **the value map** `a + bS ↦ φ a + x·φ b` (`x² = φ t`) -/
def ev : Q2 B t →+* C where
  toFun q := φ q.a + x * φ q.b
  map_one' := by simp only [one_a, one_b, map_one, map_zero, mul_zero, add_zero]
  map_mul' p q := by
    simp only [mul_a, mul_b, map_add, map_mul]
    linear_combination (-(φ p.b * φ q.b)) * hx
  map_zero' := by simp only [zero_a, zero_b, map_zero, mul_zero, add_zero]
  map_add' p q := by simp only [add_a, add_b, map_add]; ring

theorem ev_apply (q : Q2 B t) : ev φ x hx q = φ q.a + x * φ q.b := rfl

theorem ev_inl (r : B) : ev φ x hx (inl r) = φ r := by
  rw [ev_apply, inl_a, inl_b, map_zero, mul_zero, add_zero]

theorem ev_S : ev φ x hx S = x := by
  rw [ev_apply]; show φ 0 + x * φ 1 = x; rw [map_zero, map_one, mul_one, zero_add]

theorem ev_even {q : Q2 B t} (hq : q.b = 0) : ev φ x hx q = φ q.a := by
  rw [ev_apply, hq, map_zero, mul_zero, add_zero]

end ev

/-! ### Parity -/

/-- `false`: in `B`; `true`: in `B·S` -/
def Par : Bool → Q2 B t → Prop
  | false, x => x.b = 0
  | true, x => x.a = 0

theorem par_mul : ∀ {e f : Bool} {x y : Q2 B t}, Par e x → Par f y → Par (xor e f) (x * y)
  | false, false, x, y, hx, hy => by
    show (x * y).b = 0; rw [mul_b]; rw [show x.b = 0 from hx, show y.b = 0 from hy]; ring
  | false, true, x, y, hx, hy => by
    show (x * y).a = 0; rw [mul_a]; rw [show x.b = 0 from hx, show y.a = 0 from hy]; ring
  | true, false, x, y, hx, hy => by
    show (x * y).a = 0; rw [mul_a]; rw [show x.a = 0 from hx, show y.b = 0 from hy]; ring
  | true, true, x, y, hx, hy => by
    show (x * y).b = 0; rw [mul_b]; rw [show x.a = 0 from hx, show y.a = 0 from hy]; ring

theorem par_add : ∀ {e : Bool} {x y : Q2 B t}, Par e x → Par e y → Par e (x + y)
  | false, x, y, hx, hy => by
    show (x + y).b = 0; rw [add_b]; rw [show x.b = 0 from hx, show y.b = 0 from hy]; ring
  | true, x, y, hx, hy => by
    show (x + y).a = 0; rw [add_a]; rw [show x.a = 0 from hx, show y.a = 0 from hy]; ring

theorem par_sub : ∀ {e : Bool} {x y : Q2 B t}, Par e x → Par e y → Par e (x - y)
  | false, x, y, hx, hy => by
    show (x - y).b = 0; rw [sub_b]; rw [show x.b = 0 from hx, show y.b = 0 from hy]; ring
  | true, x, y, hx, hy => by
    show (x - y).a = 0; rw [sub_a]; rw [show x.a = 0 from hx, show y.a = 0 from hy]; ring

theorem par_neg : ∀ {e : Bool} {x : Q2 B t}, Par e x → Par e (-x)
  | false, x, hx => by show (-x).b = 0; rw [neg_b]; rw [show x.b = 0 from hx]; ring
  | true, x, hx => by show (-x).a = 0; rw [neg_a]; rw [show x.a = 0 from hx]; ring

theorem par_cast {e f : Bool} {x : Q2 B t} (h : Par e x) (hef : e = f) : Par f x := hef ▸ h

theorem par_sq {e : Bool} {x : Q2 B t} (h : Par e x) : Par false (x ^ 2) := by
  rw [pow_two]; exact par_cast (par_mul h h) (by cases e <;> rfl)

theorem par_nat (n : ℕ) : Par false (n : Q2 B t) := natCast_b n

theorem par_ofNat (n : ℕ) [n.AtLeastTwo] : Par false (OfNat.ofNat n : Q2 B t) := natCast_b n

theorem par_one : Par false (1 : Q2 B t) := one_b

theorem par_zero : ∀ e, Par e (0 : Q2 B t)
  | false => zero_b
  | true => zero_a

theorem par_inl (r : B) : Par false (inl r : Q2 B t) := inl_b r

/-- a homogeneous pair: one coordinate in `B`, the other in `B·S` -/
def Typ (P : Q2 B t × Q2 B t) : Prop := ∃ e, Par e P.1 ∧ Par (!e) P.2

variable {i : Q2 B t} (hi : Par false i)

theorem typ_dbl {P : Q2 B t × Q2 B t} (h : Typ P) : Typ (emDbl P) := by
  obtain ⟨e, h1, h2⟩ := h
  refine ⟨false, par_sq (par_add (par_sq h1) (par_sq h2)), ?_⟩
  exact par_cast (par_mul (par_mul (par_mul (par_ofNat 4) h1) h2) (par_sub (par_sq h1) (par_sq h2)))
    (by cases e <;> rfl)

theorem typ_I {P : Q2 B t × Q2 B t} (h : Typ P) : Typ (emI P) := by
  obtain ⟨e, h1, h2⟩ := h
  exact ⟨e, par_neg h1, h2⟩

include hi in
theorem typ_1i {P : Q2 B t × Q2 B t} (h : Typ P) : Typ (em1i i P) := by
  obtain ⟨e, h1, h2⟩ := h
  refine ⟨false, par_sub (par_sq h1) (par_sq h2), ?_⟩
  exact par_cast (par_mul (par_mul (par_mul (par_ofNat 2) hi) h1) h2) (by cases e <;> rfl)

theorem typ_DA {P Q M : Q2 B t × Q2 B t} (hP : Typ P) (hQ : Typ Q) (hM : Typ M) : Typ (emDA P Q M) := by
  obtain ⟨e, p1, p2⟩ := hP
  obtain ⟨f, q1, q2⟩ := hQ
  obtain ⟨g, m1, m2⟩ := hM
  refine ⟨!g, ?_, ?_⟩
  · exact par_cast (par_mul (par_sq (par_add (par_mul p1 q1)
      (par_cast (par_mul p2 q2) (by cases e <;> cases f <;> rfl)))) m2) (by cases g <;> rfl)
  · exact par_cast (par_mul (par_sq (par_sub (par_mul p2 q1)
      (par_cast (par_mul p1 q2) (by cases e <;> cases f <;> rfl)))) m1) (by cases g <;> rfl)

theorem typ_emN {P : Q2 B t × Q2 B t} (hP : Typ P) :
    ∀ n, Typ (emN P n) ∧ Typ (emN P (n + 1)) ∧ Typ (emN P (n + 2))
  | 0 => ⟨⟨false, par_one, par_zero true⟩, hP, typ_dbl hP⟩
  | n + 1 => by
    obtain ⟨_, h1, h2⟩ := typ_emN hP n
    exact ⟨h1, h2, by rw [emN_succ_succ_succ]; exact typ_DA h2 hP h1⟩

include hi in
theorem typ_emH {P : Q2 B t × Q2 B t} (hP : Typ P) : ∀ k, Typ (emH i P k) ∧ Typ (emH i P (k + 1))
  | 0 => ⟨hP, typ_1i hi hP⟩
  | k + 1 => by
    obtain ⟨h0, h1⟩ := typ_emH hP k
    exact ⟨h1, by rw [emH_succ_succ]; exact typ_DA h1 (typ_I hP) h0⟩

include hi in
theorem typ_emC {P : Q2 B t × Q2 B t} (hP : Typ P) (b : ℕ) : ∀ a, Typ (emC i P b a) ∧ Typ (emC i P b (a + 1))
  | 0 => ⟨typ_I (typ_emN hP b).1, (typ_emH hi hP b).1⟩
  | a + 1 => by
    obtain ⟨h0, h1⟩ := typ_emC hP b a
    exact ⟨h1, by rw [emC_succ_succ]; exact typ_DA h1 hP h0⟩

include hi in
/-- **the ladder is homogeneous** -/
theorem typ_emMul {P : Q2 B t × Q2 B t} (hP : Typ P) (a : ℕ) : ∀ b, Typ (emMul i P a b)
  | 0 => (typ_emN hP a).1
  | b + 1 => (typ_emC hi hP (b + 1) a).1

/-- the square of a homogeneous element lies in `B` -/
theorem sq_ev {e : Bool} {x : Q2 B t} (h : Par e x) : (x * x).b = 0 := by
  have := par_sq h; rw [pow_two] at this; exact this

theorem typ_S1 : Typ ((S, 1) : Q2 B t × Q2 B t) := ⟨true, rfl, one_b⟩

end Q2

open Q2

/-! ## 2. `1 − 4T` is a unit -/

section inv14

variable {A : Type} [CommRing A]

theorem one_sub_pow (x : A) : ∀ k, 1 - x ^ k = (1 - x) * vsum (fun j => x ^ j) k
  | 0 => by rw [pow_zero, vsum_zero]; ring
  | k + 1 => by rw [vsum_succ, pow_succ, mul_add, ← one_sub_pow x k]; ring

theorem four_pow (n k : ℕ) (hk : k ≤ n) : (4 : A) ^ (n - k) * 4 ^ k = 4 ^ n := by
  rw [← pow_add, Nat.sub_add_cancel hk]

/-- `(1 − 4t)·H = κ(G(1)) − 4^n F(t)` with `G(1) = Σ f_k 4^{n−k} + 1` -/
theorem inv14_id {R : Type} [CommRing R] (κ : R →+* A) (f : ℕ → R) (n : ℕ) (t : A) :
    (1 - 4 * t) * (vsum (fun k => κ (f k) * 4 ^ (n - k) * vsum (fun j => (4 * t) ^ j) k) n
      + vsum (fun j => (4 * t) ^ j) n)
      = κ (vsum (fun k => f k * 4 ^ (n - k)) n + 1) - 4 ^ n * Fev κ f 1 n t := by
  unfold Fev
  rw [mul_add, ← vsum_mul_left, ← one_sub_pow, map_add, map_one, vsum_map, one_mul, mul_add,
    ← vsum_mul_left]
  have e : ∀ k, k < n → (1 - 4 * t) * (κ (f k) * 4 ^ (n - k) * vsum (fun j => (4 * t) ^ j) k)
      = κ (f (k)) * 4 ^ (n - k) - 4 ^ n * (κ (f k) * t ^ k) := by
    intro k hk
    have h := one_sub_pow (4 * t) k
    have h4 := four_pow (A := A) n k (Nat.le_of_lt hk)
    rw [mul_pow] at h
    linear_combination (κ (f k) * 4 ^ (n - k)) * h.symm - (κ (f k) * t ^ k) * h4
  rw [vsum_congr n e, vsum_sub, mul_pow]
  have e2 : vsum (fun k => κ (f k * 4 ^ (n - k))) n = vsum (fun k => κ (f k) * 4 ^ (n - k)) n :=
    vsum_congr n fun k _ => by rw [map_mul, map_pow, map_ofNat]
  rw [e2]; ring

/-- `1 + 4w` is a unit of `ℤ₍₂₎[i]` -/
theorem unit_one_add_four (w : OL) : ∃ y, (1 + 4 * w) * y = 1 := by
  refine TDLean.Millennium.HeckeC3OddLoc.OL.odd_isUnit _ fun ⟨y, hy⟩ => ?_
  refine TDLean.Millennium.HeckeC3OddLoc.OL.nondeg (y - 2 * (1 - OL.iR) * w) ?_
  have h4 : (4 : OL) = (1 + OL.iR) * (2 * (1 - OL.iR)) := by linear_combination 2 * OL.iR_sq
  linear_combination -hy + w * h4

variable {G : Type} [CommGroup G] [DecidableEq G] {E : Enum G}

/-- **`1 − 4T` is a unit of `A`** -/
theorem inv14 (Fd : FData E) : ∃ y : AF Fd.Q, (1 - 4 * AF.T) * y = 1 := by
  have hid := inv14_id (AF.of : OL →+* AF Fd.Q) Fd.f (Fd.m + 1) AF.T
  have hF : Fev AF.of Fd.f 1 (Fd.m + 1) (AF.T : AF Fd.Q) = 0 := AF.F_T
  rw [hF, mul_zero, sub_zero] at hid
  have hw : vsum (fun k => Fd.f k * 4 ^ (Fd.m + 1 - k)) (Fd.m + 1) + 1
      = 1 + 4 * vsum (fun k => Fd.f k * 4 ^ (Fd.m + 1 - k - 1)) (Fd.m + 1) := by
    rw [← vsum_mul_left, add_comm]
    congr 1
    refine vsum_congr _ fun k hk => ?_
    rw [show Fd.m + 1 - k = (Fd.m + 1 - k - 1) + 1 by omega, pow_succ, Nat.add_sub_cancel]; ring
  obtain ⟨y, hy⟩ := unit_one_add_four (vsum (fun k => Fd.f k * 4 ^ (Fd.m + 1 - k - 1)) (Fd.m + 1))
  rw [hw] at hid
  refine ⟨(vsum (fun k => AF.of (Fd.f k) * 4 ^ (Fd.m + 1 - k) * vsum (fun j => (4 * AF.T) ^ j) k) (Fd.m + 1)
    + vsum (fun j => (4 * (AF.T : AF Fd.Q)) ^ j) (Fd.m + 1)) * AF.of y, ?_⟩
  rw [← mul_assoc, hid, ← map_mul, hy, map_one]

end inv14

/-! ## 3. The Frobenius from `φ` alone: `A/(1 + i)` is reduced -/

section frob

variable {G : Type} [CommGroup G] [DecidableEq G] {E : Enum G} (Fd : FData E)

theorem val_of' (k : ℕ) (hk : k < Fd.m + 1) (c : OL) : AF.val (Q := Fd.Q) k hk (AF.of c) = OL.toCxQ c :=
  AF.val_of k hk c

theorem val_T' (k : ℕ) (hk : k < Fd.m + 1) : AF.val (Q := Fd.Q) k hk AF.T = Fd.ρ (E.en k) := AF.val_T k hk

/-- `σ` from an element `L` with values `ρ(φ·h)` -/
theorem hF_of (φ : G) (L : AF Fd.Q) (hL : ∀ k (hk : k < Fd.m + 1), AF.val k hk L = Fd.ρ (φ * E.en k)) :
    Fev AF.of Fd.f 1 (Fd.m + 1) L = 0 := by
  refine AF.eq_of_val fun k hk => ?_
  rw [Fev_map, map_zero, TorVals.val_comp_of, hL]
  exact Fd.hroot _

/-- `σ : T ↦ L` -/
def sgL (φ : G) (L : AF Fd.Q) (hL : ∀ k (hk : k < Fd.m + 1), AF.val k hk L = Fd.ρ (φ * E.en k)) :
    AF Fd.Q →+* AF Fd.Q :=
  AF.lift (Q := Fd.Q) AF.of L (hF_of Fd φ L hL)

theorem sgL_T (φ : G) (L : AF Fd.Q) (hL : ∀ k (hk : k < Fd.m + 1), AF.val k hk L = Fd.ρ (φ * E.en k)) :
    sgL Fd φ L hL AF.T = L := AF.lift_T _ _ _

theorem sgL_of (φ : G) (L : AF Fd.Q) (hL : ∀ k (hk : k < Fd.m + 1), AF.val k hk L = Fd.ρ (φ * E.en k))
    (c : OL) : sgL Fd φ L hL (AF.of c) = AF.of c := AF.lift_of _ _ _ c

/-- `val_k ∘ σ = val_{φ·k}` -/
theorem val_sgL (φ : G) (L : AF Fd.Q) (hL : ∀ k (hk : k < Fd.m + 1), AF.val k hk L = Fd.ρ (φ * E.en k))
    (k : ℕ) (hk : k < Fd.m + 1) (z : AF Fd.Q) :
    AF.val k hk (sgL Fd φ L hL z) = AF.val (E.ix (φ * E.en k)) (Fd.ixl _) z := by
  have h := AF.hom_ext ((AF.val k hk).comp (sgL Fd φ L hL))
    (AF.val (E.ix (φ * E.en k)) (Fd.ixl _))
    (fun c => by
      change AF.val k hk (sgL Fd φ L hL (AF.of c)) = _
      rw [sgL_of, AF.val_of, AF.val_of])
    (by
      change AF.val k hk (sgL Fd φ L hL AF.T) = _
      rw [sgL_T, hL, AF.val_T]
      change _ = Fd.ρ (E.en (E.ix _))
      rw [E.en_ix]) z
  exact h

theorem val_itr (φ : G) (L : AF Fd.Q) (hL : ∀ k (hk : k < Fd.m + 1), AF.val k hk L = Fd.ρ (φ * E.en k))
    (z : AF Fd.Q) : ∀ (j k : ℕ) (hk : k < Fd.m + 1),
    AF.val (Q := Fd.Q) k hk (itr (sgL Fd φ L hL) j z) = AF.val (E.ix (φ ^ j * E.en k)) (Fd.ixl _) z
  | 0, k, hk => TorVals.val_congr hk (Fd.ixl _) (by rw [E.en_ix, pow_zero, one_mul]) z
  | j + 1, k, hk => by
    change AF.val k hk (sgL Fd φ L hL (itr (sgL Fd φ L hL) j z)) = _
    rw [val_sgL Fd φ L hL k hk, val_itr φ L hL z j _ (Fd.ixl _)]
    exact TorVals.val_congr _ _ (by simp only [E.en_ix]; rw [pow_succ, mul_assoc]) z

/-- **`A/(1 + i)` is reduced**, from `[1 + i]` on the roots (`hfrob`) and `φ^{e+1} = 1` -/
theorem red_of_phi (φ : G) (e : ℕ) (hφ : φ ^ (e + 1) = 1)
    (hfrob : ∀ h, Fd.ρ (φ * h) * (1 - 4 * Fd.ρ h) = Fd.ρ h * (Fd.ρ h - 1 + CxQ.i)) :
    ∀ (z : AF Fd.Q) (k : ℕ), (∃ w, z ^ k = (1 + AF.of OL.iR) * w) → ∃ w, z = (1 + AF.of OL.iR) * w := by
  obtain ⟨y, hy⟩ := inv14 Fd
  let L : AF Fd.Q := AF.T * (AF.T - 1 + AF.of OL.iR) * y
  have hL : ∀ k (hk : k < Fd.m + 1), AF.val k hk L = Fd.ρ (φ * E.en k) := by
    intro k hk
    have h1 := congrArg (AF.val k hk) hy
    rw [map_mul, rh_sub, map_one, map_mul, map_ofNat, val_T'] at h1
    have h2 := hfrob (E.en k)
    show AF.val (Q := Fd.Q) k hk (AF.T * (AF.T - 1 + AF.of OL.iR) * y) = _
    rw [map_mul, map_mul, map_add, rh_sub, map_one, val_T', val_of',
      TDLean.Millennium.HeckeC3OddLoc.OL.toCxQ_iR]
    linear_combination (-(AF.val k hk y)) * h2 + Fd.ρ (φ * E.en k) * h1
  let σ := sgL Fd φ L hL
  have hLf : L * (1 - 4 * AF.T) = AF.T * (AF.T - 1 + AF.of OL.iR) := by
    change AF.T * (AF.T - 1 + AF.of OL.iR) * y * (1 - 4 * AF.T) = _
    linear_combination (AF.T * (AF.T - 1 + AF.of OL.iR)) * hy
  have hσT : Cong (1 + (presOL Fd.Q).i) (σ (presOL Fd.Q).T) ((presOL Fd.Q).T * (presOL Fd.Q).T) := by
    change Cong (1 + AF.of OL.iR) (σ AF.T) (AF.T * AF.T)
    rw [show σ AF.T = L from sgL_T Fd φ L hL]
    exact ⟨_, TDLean.Millennium.HeckeC3GoodU.frob_res (presOL Fd.Q).hi hLf⟩
  have hfr : ∀ z : AF Fd.Q, Cong (1 + (presOL Fd.Q).i) (z ^ (2 ^ (e + 1))) z := fun z =>
    pow_two_pow_cong σ (frob_of_sq (presOL Fd.Q) (hRc_OL Fd.Q) σ (by
      rintro r ⟨r0, rfl⟩
      exact cong_of_eq (sgL_of Fd φ L hL r0)) hσT) (e + 1)
      (fun z => AF.eq_of_val fun k hk => by
        rw [val_itr Fd φ L hL z (e + 1) k hk]
        exact TorVals.val_congr _ _ (by rw [E.en_ix, hφ, one_mul]) z) z
  exact reduced_of_frob _ (frob_shift e hfr)

end frob

/-! ## 4. From a ratio of values to an integral element -/

section lift

variable {A : Type} [CommRing A]

theorem hom_root {R : Type} [CommRing R] (κ : R →+* A) (f : ℕ → R) (n : ℕ) (c w : A) :
    hom κ f n (c * w) c = c ^ n * Fev κ f 1 n w := by
  unfold hom Fev
  rw [map_one, one_mul, mul_add, ← vsum_mul_left, mul_pow]
  congr 1
  refine vsum_congr n fun k hk => ?_
  have e : c ^ k * c ^ (n - k) = c ^ n := by rw [← pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hk)]
  rw [mul_pow]
  linear_combination (κ (f k) * w ^ k) * e

theorem hom_map {R B : Type} [CommRing R] [CommRing B] (κ : R →+* A) (φ : A →+* B) (f : ℕ → R) (n : ℕ)
    (V c : A) : φ (hom κ f n V c) = hom (φ.comp κ) f n (φ V) (φ c) := by
  unfold hom
  rw [map_add, vsum_map, map_pow]
  congr 1
  exact vsum_congr n fun k _ => by rw [map_mul, map_mul, map_pow, map_pow]; rfl

end lift

theorem cx_two : (2 : CxQ) * CxQ.invInt 2 = 1 := by
  have hi := CxQ.intCast_mul_invInt (d := 2) (by decide)
  rw [Int.cast_ofNat] at hi
  exact hi

theorem cx_four : (4 : CxQ) * CxQ.invInt 4 = 1 := by
  have hi := CxQ.intCast_mul_invInt (d := 4) (by decide)
  rw [Int.cast_ofNat] at hi
  exact hi

theorem cx_1i : OL.toCxQ (1 + OL.iR) * ((1 - CxQ.i) * CxQ.invInt 2) = 1 := by
  rw [map_add, map_one, TDLean.Millennium.HeckeC3OddLoc.OL.toCxQ_iR]
  linear_combination cx_two - CxQ.invInt 2 * CxQ.i_sq

/-- `toCxQ ((1 + i)^e·u)` is invertible -/
theorem cx_unit (e : ℕ) {u u' : OL} (hu : u * u' = 1) :
    OL.toCxQ ((1 + OL.iR) ^ e * u) * (((1 - CxQ.i) * CxQ.invInt 2) ^ e * OL.toCxQ u') = 1 := by
  have h1 := cx_1i
  have h2 := congrArg OL.toCxQ hu
  rw [map_mul, map_one] at h2
  rw [map_mul, map_pow]
  generalize (1 - CxQ.i) * CxQ.invInt 2 = Y at h1 ⊢
  calc OL.toCxQ (1 + OL.iR) ^ e * OL.toCxQ u * (Y ^ e * OL.toCxQ u')
      = (OL.toCxQ (1 + OL.iR) * Y) ^ e * (OL.toCxQ u * OL.toCxQ u') := by ring
    _ = 1 := by rw [h1, h2, one_pow, one_mul]

section lift2

variable {G : Type} [CommGroup G] [DecidableEq G] {E : Enum G} (Fd : FData E)


/-- `1 + i` is cancellable in `A` -/
theorem can1i_A (x : AF Fd.Q) (h : (1 + AF.of OL.iR) * x = 0) : x = 0 := by
  refine AF.eq_of_val fun k hk => ?_
  have h1 := congrArg (AF.val k hk) h
  rw [map_mul, map_zero, map_add, map_one, val_of'] at h1
  have h2 := cx_1i
  rw [map_add, map_one] at h2
  rw [map_zero]
  linear_combination ((1 - CxQ.i) * CxQ.invInt 2) * h1 - (AF.val k hk x) * h2

/-- **`lift_of_ratio`**: `val N = val z · ρ(g·h)` with invertible `val z` at every root ⟹ an integral `L`
with `val L = ρ(g·h)` -/
theorem lift_of_ratio
    (hred : ∀ (z : AF Fd.Q) (k : ℕ), (∃ w, z ^ k = (1 + AF.of OL.iR) * w) → ∃ w, z = (1 + AF.of OL.iR) * w)
    (g : G) (N z : AF Fd.Q) (hz : ∀ k (hk : k < Fd.m + 1), ∃ w, AF.val k hk z * w = 1)
    (hN : ∀ k (hk : k < Fd.m + 1), AF.val k hk N = AF.val k hk z * Fd.ρ (g * E.en k)) :
    ∃ L : AF Fd.Q, ∀ k (hk : k < Fd.m + 1), AF.val k hk L = Fd.ρ (g * E.en k) := by
  obtain ⟨V, c, hc, hzV⟩ := pinv_of_values TDLean.Millennium.HeckeC3PseudoInv.OLF.one_ne_zero'
    TDLean.Millennium.HeckeC3PseudoInv.OLF.dom z hz
  obtain ⟨e, u, u', rfl, hu⟩ := TDLean.Millennium.HeckeC3PseudoInv.OLF.decomp c hc
  have hval : ∀ k (hk : k < Fd.m + 1), AF.val k hk (N * V)
      = OL.toCxQ ((1 + OL.iR) ^ e * u) * Fd.ρ (g * E.en k) := by
    intro k hk
    have h := congrArg (AF.val k hk) hzV
    rw [map_mul, val_of'] at h
    rw [map_mul, hN k hk, ← h]; ring
  have hc' : (AF.of ((1 + OL.iR) ^ e * u) : AF Fd.Q) = (1 + AF.of OL.iR) ^ e * AF.of u := by
    rw [map_mul, map_pow, map_add, map_one]
  have hhom : hom AF.of Fd.f (Fd.m + 1) (N * V) ((1 + AF.of OL.iR) ^ e * AF.of u) = 0 := by
    refine AF.eq_of_val fun k hk => ?_
    rw [hom_map, TorVals.val_comp_of, hval k hk, ← hc', val_of', hom_root, map_zero, Fd.hroot, mul_zero]
  have hu' : (AF.of u : AF Fd.Q) * AF.of u' = 1 := by rw [← map_mul, hu, map_one]
  obtain ⟨W, hW⟩ := integral_of_root AF.of Fd.f (Fd.m + 1) (can1i_A Fd) hred (Nat.succ_le_succ (Nat.zero_le _))
    hu' e (N * V) hhom
  refine ⟨W, fun k hk => ?_⟩
  rw [← hc'] at hW
  have h1 := congrArg (AF.val k hk) hW
  rw [hval k hk, show AF.val k hk (AF.of ((1 + OL.iR) ^ e * u) * W)
    = OL.toCxQ ((1 + OL.iR) ^ e * u) * AF.val k hk W from by rw [map_mul, val_of']] at h1
  have h2 := cx_unit e hu
  linear_combination (-(((1 - CxQ.i) * CxQ.invInt 2) ^ e * OL.toCxQ u')) * h1
    + (Fd.ρ (g * E.en k) - AF.val k hk W) * h2

end lift2


/-! ## 5. Route C: the ladder elements -/

namespace RouteC

open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Millennium.HeckeC3TorU (Dinv Dinv_cx)
open TDLean.Millennium.HeckeC3TorU.RouteC (uOf uG uG_mk FOff UApart fdata)
open TDLean.Millennium.HeckeC3GroupG (K K_val K_dom K_one_ne K_two_ne K_of_dvd K_p' rho_sq Un G enumG phi
  phi_pow val_pos unit_ne umul mkU enT)
open TDLean.Millennium.HeckeC3Cx (Per2)
open TDLean.Millennium.HeckeC3Digit (obB tP)
open TDLean.Millennium.HeckeC3Label (wlab_relabel ab_exists)
open TDLean.Millennium.HeckeC3CxMul (QUnit)

variable {P r : ℕ} (hp : IsPrime (2 * P + 1)) (hP : 1 ≤ P)
  (hm : ((2 * P + 1 : ℕ) : ℤ) = 4 * ((P / 2 : ℕ) : ℤ) + 1) (hr' : ((2 * P + 1 : ℕ) : ℤ) ∣ (r : ℤ) * r + 1)
  (h2k : Per2 P P (tP P)) (hrp : r < 2 * P + 1)

theorem K_dlU (x y : ℕ) (h : ((2 * P + 1 : ℕ) : ℤ) ∣ TDLean.Constructive.Cx.dlU (2 * P + 1) x y) :
    ((x : K P) + y) * ((P + 1 : ℕ) : K P) = 0 := by
  have e := TDLean.Constructive.Cx.emod_dvd_sub (((x : ℤ) + y) * (((2 * P + 1 + 1) / 2 : ℕ) : ℤ))
    ((2 * P + 1 : ℕ) : ℤ)
  unfold TDLean.Constructive.Cx.dlU at h
  have h2 := K_of_dvd P (Int.dvd_sub h e)
  rw [show (2 * P + 1 + 1) / 2 = P + 1 by omega] at h2
  push_cast at h2 ⊢
  linear_combination h2

theorem K_dlV (x y : ℕ) (h : ((2 * P + 1 : ℕ) : ℤ) ∣ TDLean.Constructive.Cx.dlV (2 * P + 1) r x y) :
    ((y : K P) - x) * (r : K P) * ((P + 1 : ℕ) : K P) = 0 := by
  have e := TDLean.Constructive.Cx.emod_dvd_sub (((y : ℤ) - x) * r * (((2 * P + 1 + 1) / 2 : ℕ) : ℤ))
    ((2 * P + 1 : ℕ) : ℤ)
  unfold TDLean.Constructive.Cx.dlV at h
  have h2 := K_of_dvd P (Int.dvd_sub h e)
  rw [show (2 * P + 1 + 1) / 2 = P + 1 by omega] at h2
  push_cast at h2 ⊢
  linear_combination h2

include hp hP hr' in
/-- the ladder index `a + bi` of a unit is not `0` -/
theorem ab_ne (u : Un P) {a b : ℕ}
    (hca : ((2 * P + 1 : ℕ) : ℤ) ∣ (a : ℤ) - TDLean.Constructive.Cx.dlU (2 * P + 1) u.a.val u.b.val)
    (hcb : ((2 * P + 1 : ℕ) : ℤ) ∣ (b : ℤ) + TDLean.Constructive.Cx.dlV (2 * P + 1) r u.a.val u.b.val) :
    a ≠ 0 ∨ b ≠ 0 := by
  by_cases ha : a = 0
  · by_cases hb : b = 0
    · exfalso
      rw [ha, Nat.cast_zero, zero_sub] at hca
      rw [hb, Nat.cast_zero, zero_add] at hcb
      have hU := K_dlU u.a.val u.b.val (Int.dvd_neg.mp hca)
      have hV := K_dlV u.a.val u.b.val hcb
      rw [K_val, K_val] at hU hV
      have hP1 : ((P + 1 : ℕ) : K P) ≠ 0 := fun h0 => K_one_ne P hP (by
        have := K_p' P; push_cast at h0; linear_combination 2 * h0 - this)
      have hr0 : (r : K P) ≠ 0 := fun h0 => K_one_ne P hP (by
        have := rho_sq P hr'; rw [h0, zero_mul] at this; linear_combination this)
      have e1 : u.a + u.b = 0 := by
        rcases K_dom P hp hU with h | h
        · exact h
        · exact absurd h hP1
      have e2 : u.b - u.a = 0 := by
        rcases K_dom P hp hV with h | h
        · rcases K_dom P hp h with h' | h'
          · exact h'
          · exact absurd h' hr0
        · exact absurd h hP1
      have e3 : 2 * u.b = 0 := by linear_combination e1 + e2
      rcases K_dom P hp e3 with h | h
      · exact K_two_ne P hP h
      · exact unit_ne u.hb hP h
    · exact Or.inr hb
  · exact Or.inl ha

/-- the representative of `en k` -/
def rep (P r : ℕ) (hp : IsPrime (2 * P + 1)) (k : ℕ) : Un P :=
  mkU P hp (enT P r (k / (2 * P))) (k % (2 * P) + 1)

/-- `t = x² = (1 − 4u)/D` -/
def tA (F : FOff P r hP hm hr' h2k) (hap : UApart hp hP hm hr' h2k hrp) :
    AF (fdata hp hP hm hr' h2k hrp F hap).Q :=
  AF.of Dinv * (1 - 4 * AF.T)

/-- **route C's ladder** `(Φ, Ψ) = emMul i (S, 1) a b` over `A[S]/(S² − t)` -/
def ladM (F : FOff P r hP hm hr' h2k) (hap : UApart hp hP hm hr' h2k hrp) (a b : ℕ) :
    Q2 (AF (fdata hp hP hm hr' h2k hrp F hap).Q) (tA hp hP hm hr' h2k hrp F hap) ×
      Q2 (AF (fdata hp hP hm hr' h2k hrp F hap).Q) (tA hp hP hm hr' h2k hrp F hap) :=
  emMul (inl (AF.of OL.iR)) (S, 1) a b

theorem uOf_sq (x : CxQ) : OL.toCxQ Dinv * (1 - 4 * uOf x) = x * x := by
  unfold uOf Dt
  have h1 := Dinv_cx
  have h4 := cx_four
  unfold Dt at h1
  linear_combination ((1 + 2 * CxQ.i) * OL.toCxQ Dinv * x * x - OL.toCxQ Dinv) * h4 + x * x * h1

/-- the values of the ladder at the root `k`: `Φ²`, `Ψ²` with `(Φ, Ψ) = emMul i (x₀(h_k), 1) a b` -/
theorem ladM_vals (F : FOff P r hP hm hr' h2k) (hap : UApart hp hP hm hr' h2k hrp) (a b k : ℕ)
    (hk : k < F.m + 1) :
    AF.val k hk ((ladM hp hP hm hr' h2k hrp F hap a b).1 * (ladM hp hP hm hr' h2k hrp F hap a b).1).a
        = (emMul CxQ.i ((obB P r hP hm hr' h2k (rep P r hp k).a.val (rep P r hp k).b.val).xs 0, 1) a b).1
          * (emMul CxQ.i ((obB P r hP hm hr' h2k (rep P r hp k).a.val (rep P r hp k).b.val).xs 0, 1) a b).1 ∧
      AF.val k hk ((ladM hp hP hm hr' h2k hrp F hap a b).2 * (ladM hp hP hm hr' h2k hrp F hap a b).2).a
        = (emMul CxQ.i ((obB P r hP hm hr' h2k (rep P r hp k).a.val (rep P r hp k).b.val).xs 0, 1) a b).2
          * (emMul CxQ.i ((obB P r hP hm hr' h2k (rep P r hp k).a.val (rep P r hp k).b.val).xs 0, 1) a b).2 := by
  have hx : (obB P r hP hm hr' h2k (rep P r hp k).a.val (rep P r hp k).b.val).xs 0
      * (obB P r hP hm hr' h2k (rep P r hp k).a.val (rep P r hp k).b.val).xs 0
      = AF.val k hk (tA hp hP hm hr' h2k hrp F hap) := by
    have hT0 : AF.val (Q := (fdata hp hP hm hr' h2k hrp F hap).Q) k hk AF.T
        = uOf ((obB P r hP hm hr' h2k (rep P r hp k).a.val (rep P r hp k).b.val).xs 0) := AF.val_T k hk
    unfold tA
    rw [map_mul, rh_sub, map_one, map_mul, map_ofNat, val_of' (fdata hp hP hm hr' h2k hrp F hap), hT0]
    exact (uOf_sq _).symm
  have hT := typ_emMul (par_inl (AF.of OL.iR)) (typ_S1 (B := AF (fdata hp hP hm hr' h2k hrp F hap).Q)
    (t := tA hp hP hm hr' h2k hrp F hap)) a b
  obtain ⟨ε, h1, h2⟩ := hT
  have hmap := emMul_map (ev (AF.val k hk) _ hx) (inl (AF.of OL.iR)) (S, 1) a b
  have ei : ev (AF.val k hk) _ hx (inl (AF.of OL.iR)) = CxQ.i := by
    rw [ev_inl, AF.val_of]; exact TDLean.Millennium.HeckeC3OddLoc.OL.toCxQ_iR
  have eS : emMap (ev (AF.val k hk) _ hx) ((S, 1) : Q2 (AF (fdata hp hP hm hr' h2k hrp F hap).Q)
      (tA hp hP hm hr' h2k hrp F hap) × _)
      = ((obB P r hP hm hr' h2k (rep P r hp k).a.val (rep P r hp k).b.val).xs 0, 1) := by
    unfold emMap; rw [ev_S, map_one]
  rw [ei, eS] at hmap
  have hm1 := congrArg Prod.fst hmap
  have hm2 := congrArg Prod.snd hmap
  unfold emMap at hm1 hm2
  simp only at hm1 hm2
  constructor
  · unfold ladM; rw [← ev_even (AF.val k hk) _ hx (sq_ev h1), map_mul, hm1]
  · unfold ladM; rw [← ev_even (AF.val k hk) _ hx (sq_ev h2), map_mul, hm2]

include hrp in
/-- **the ratio data for `g = [u]`**: `N = Ψ² − DΦ²`, `z = 4Ψ²` -/
theorem ratio (F : FOff P r hP hm hr' h2k) (hap : UApart hp hP hm hr' h2k hrp) (u : Un P) :
    ∃ N z : AF (fdata hp hP hm hr' h2k hrp F hap).Q,
      (∀ k (hk : k < F.m + 1), ∃ w, AF.val k hk z * w = 1) ∧
      ∀ k (hk : k < F.m + 1), AF.val k hk N
        = AF.val k hk z * uG P r hp hP hm hr' h2k hrp (G.mk u * (enumG P r hp hP hr' hrp).en k) := by
  obtain ⟨a, b, ha, hb, hca, hcb⟩ := ab_exists P r u.a.val u.b.val
  have hab := ab_ne hp hP hr' u hca hcb
  refine ⟨((ladM hp hP hm hr' h2k hrp F hap a b).2 * (ladM hp hP hm hr' h2k hrp F hap a b).2).a
      - AF.of (1 + 2 * OL.iR) * ((ladM hp hP hm hr' h2k hrp F hap a b).1 * (ladM hp hP hm hr' h2k hrp F hap a b).1).a,
    4 * ((ladM hp hP hm hr' h2k hrp F hap a b).2 * (ladM hp hP hm hr' h2k hrp F hap a b).2).a, ?_⟩
  -- the relabelling at root `k`
  have key : ∀ k (_ : k < F.m + 1),
      QUnit (emMul CxQ.i ((obB P r hP hm hr' h2k (rep P r hp k).a.val (rep P r hp k).b.val).xs 0, 1) a b).2 ∧
      uG P r hp hP hm hr' h2k hrp (G.mk u * (enumG P r hp hP hr' hrp).en k)
        * (emMul CxQ.i ((obB P r hP hm hr' h2k (rep P r hp k).a.val (rep P r hp k).b.val).xs 0, 1) a b).2
        * (emMul CxQ.i ((obB P r hP hm hr' h2k (rep P r hp k).a.val (rep P r hp k).b.val).xs 0, 1) a b).2 * 4
      = (emMul CxQ.i ((obB P r hP hm hr' h2k (rep P r hp k).a.val (rep P r hp k).b.val).xs 0, 1) a b).2
          * (emMul CxQ.i ((obB P r hP hm hr' h2k (rep P r hp k).a.val (rep P r hp k).b.val).xs 0, 1) a b).2
        - Dt CxQ.i * ((emMul CxQ.i ((obB P r hP hm hr' h2k (rep P r hp k).a.val (rep P r hp k).b.val).xs 0, 1) a b).1
          * (emMul CxQ.i ((obB P r hP hm hr' h2k (rep P r hp k).a.val (rep P r hp k).b.val).xs 0, 1) a b).1) := by
    intro k _
    have hv := (rep P r hp k).ha
    have hw := (umul u (rep P r hp k)).ha
    have hx0 : (rep P r hp k).a.val ≠ 0 := Nat.pos_iff_ne_zero.mp (val_pos hv hP)
    have hy0 : (rep P r hp k).b.val ≠ 0 := Nat.pos_iff_ne_zero.mp (val_pos (rep P r hp k).hb hP)
    have hne : u.a.val * (rep P r hp k).a.val % (2 * P + 1) ≠ 0 ∨
        u.b.val * (rep P r hp k).b.val % (2 * P + 1) ≠ 0 := by
      left
      rw [← ZMod.val_mul]
      exact Nat.pos_iff_ne_zero.mp (val_pos hw hP)
    obtain ⟨hU, hX, -⟩ := wlab_relabel hp hP hm hr' h2k (ZMod.val_lt _) (ZMod.val_lt _) hx0 hy0 ha hb hab
      hca hcb hne
    have hu : uG P r hp hP hm hr' h2k hrp (G.mk u * (enumG P r hp hP hr' hrp).en k)
        = uOf ((obB P r hP hm hr' h2k ((u.a * (rep P r hp k).a).val) ((u.b * (rep P r hp k).b).val)).xs 0) :=
      rfl
    rw [ZMod.val_mul, ZMod.val_mul] at hu
    refine ⟨hU, ?_⟩
    rw [hu]
    unfold uOf
    have h4 := cx_four
    generalize (emMul CxQ.i ((obB P r hP hm hr' h2k (rep P r hp k).a.val (rep P r hp k).b.val).xs 0, 1) a b).1
      = Φ at hX ⊢
    generalize (emMul CxQ.i ((obB P r hP hm hr' h2k (rep P r hp k).a.val (rep P r hp k).b.val).xs 0, 1) a b).2
      = Ψ at hX ⊢
    generalize (obB P r hP hm hr' h2k (u.a.val * (rep P r hp k).a.val % (2 * P + 1))
      (u.b.val * (rep P r hp k).b.val % (2 * P + 1))).xs 0 = X at hX ⊢
    linear_combination (-(Dt CxQ.i) * (X * Ψ + Φ)) * hX + (Ψ * Ψ - Dt CxQ.i * X * X * Ψ * Ψ) * h4
  constructor
  · intro k hk
    obtain ⟨⟨w, hw⟩, -⟩ := key k hk
    refine ⟨CxQ.invInt 4 * w * w, ?_⟩
    rw [map_mul, map_ofNat, (ladM_vals hp hP hm hr' h2k hrp F hap a b k hk).2]
    generalize (emMul CxQ.i ((obB P r hP hm hr' h2k (rep P r hp k).a.val (rep P r hp k).b.val).xs 0, 1) a b).2
      = Ψ at hw ⊢
    linear_combination (w * w * Ψ * Ψ) * cx_four + (w * Ψ + 1) * hw
  · intro k hk
    obtain ⟨-, hK⟩ := key k hk
    obtain ⟨e1, e2⟩ := ladM_vals hp hP hm hr' h2k hrp F hap a b k hk
    rw [rh_sub, map_mul, map_mul, map_ofNat, e1, e2, val_of' (fdata hp hP hm hr' h2k hrp F hap), map_add,
      map_one, map_mul, map_ofNat,
      TDLean.Millennium.HeckeC3OddLoc.OL.toCxQ_iR]
    unfold Dt at hK
    linear_combination -hK


include hrp in
/-- **the ladder elements of `RouteCHyp`**: for every `g ∈ G` an integral `L g ∈ A = ℤ₍₂₎[i][T]/F_off`
whose value at the root `u(h_k)` is `u(g·h_k)`. Needs only the apartness `hap` (through `fdata`) and
`[1 + i]` on `u` (`hfrob`, for reducedness of `A/(1 + i)`). -/
theorem ladder_exists (F : FOff P r hP hm hr' h2k) (hap : UApart hp hP hm hr' h2k hrp)
    (hfrob : ∀ h, uG P r hp hP hm hr' h2k hrp (phi P r hr' * h) * (1 - 4 * uG P r hp hP hm hr' h2k hrp h)
      = uG P r hp hP hm hr' h2k hrp h * (uG P r hp hP hm hr' h2k hrp h - 1 + CxQ.i)) :
    ∃ L : G P r hr' → AF (fdata hp hP hm hr' h2k hrp F hap).Q, ∀ g k (hk : k < F.m + 1),
      AF.val k hk (L g) = uG P r hp hP hm hr' h2k hrp (g * (enumG P r hp hP hr' hrp).en k) := by
  have hred := red_of_phi (fdata hp hP hm hr' h2k hrp F hap) (phi P r hr') (4 * P - 1)
    (by rw [show 4 * P - 1 + 1 = 4 * P by omega]; exact phi_pow hp hP hr' hrp) hfrob
  have hg : ∀ g : G P r hr', ∃ L : AF (fdata hp hP hm hr' h2k hrp F hap).Q, ∀ k (hk : k < F.m + 1),
      AF.val k hk L = uG P r hp hP hm hr' h2k hrp (g * (enumG P r hp hP hr' hrp).en k) := by
    intro g
    obtain ⟨u, rfl⟩ := G.exists_mk g
    obtain ⟨N, z, hz, hN⟩ := ratio hp hP hm hr' h2k hrp F hap u
    exact lift_of_ratio (fdata hp hP hm hr' h2k hrp F hap) hred (G.mk u) N z hz hN
  obtain ⟨f, hf⟩ := fin_choice (p := fun j (L : AF (fdata hp hP hm hr' h2k hrp F hap).Q) =>
      ∀ k (hk : k < F.m + 1), AF.val k hk L
        = uG P r hp hP hm hr' h2k hrp ((enumG P r hp hP hr' hrp).en j * (enumG P r hp hP hr' hrp).en k))
    (P * P) (fun j _ => hg ((enumG P r hp hP hr' hrp).en j))
  refine ⟨fun g => f ((enumG P r hp hP hr' hrp).ix g), fun g k hk => ?_⟩
  have h := hf _ ((enumG P r hp hP hr' hrp).ix_lt g) k hk
  rwa [(enumG P r hp hP hr' hrp).en_ix] at h

include hrp in
/-- **`RouteCHyp` from its three remaining `Prop` fields** (`hap`, `hconj`, `hfrob`): the data `L`, `hL`
are `ladder_exists`. (A `Nonempty`, since `L` comes out of a proof; every consumer proves a `Prop`.) -/
theorem routeCHyp_nonempty (F : FOff P r hP hm hr' h2k) (hap : UApart hp hP hm hr' h2k hrp)
    (hconj : ∀ h, Dt CxQ.i * TDLean.Millennium.HeckeC3Conj.cjQ (uG P r hp hP hm hr' h2k hrp (G.bar h))
      = CxQ.i + (1 - 2 * CxQ.i) * uG P r hp hP hm hr' h2k hrp h)
    (hfrob : ∀ h, uG P r hp hP hm hr' h2k hrp (phi P r hr' * h) * (1 - 4 * uG P r hp hP hm hr' h2k hrp h)
      = uG P r hp hP hm hr' h2k hrp h * (uG P r hp hP hm hr' h2k hrp h - 1 + CxQ.i)) :
    Nonempty (TDLean.Millennium.HeckeC3TorU.RouteC.RouteCHyp hp hP hm hr' h2k hrp F) := by
  obtain ⟨L, hL⟩ := ladder_exists hp hP hm hr' h2k hrp F hap hfrob
  exact ⟨⟨hap, L, hL, hconj, hfrob⟩⟩

end RouteC

/-! ## Axiom guards (route C) -/

/-- info: 'TDLean.Millennium.HeckeC3Ladder.RouteC.ab_ne' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RouteC.ab_ne

/-- info: 'TDLean.Millennium.HeckeC3Ladder.RouteC.ladM_vals' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RouteC.ladM_vals

/-- info: 'TDLean.Millennium.HeckeC3Ladder.RouteC.ratio' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RouteC.ratio

/-- info: 'TDLean.Millennium.HeckeC3Ladder.RouteC.ladder_exists' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RouteC.ladder_exists

/-- info: 'TDLean.Millennium.HeckeC3Ladder.RouteC.routeCHyp_nonempty' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RouteC.routeCHyp_nonempty


/-! ## Axiom guards (generic part) -/

/-- info: 'TDLean.Millennium.HeckeC3Ladder.Q2.typ_emMul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Q2.typ_emMul

/-- info: 'TDLean.Millennium.HeckeC3Ladder.inv14' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms inv14

/-- info: 'TDLean.Millennium.HeckeC3Ladder.red_of_phi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms red_of_phi

/-- info: 'TDLean.Millennium.HeckeC3Ladder.lift_of_ratio' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lift_of_ratio

end TDLean.Millennium.HeckeC3Ladder
