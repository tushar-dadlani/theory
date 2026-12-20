/-
  TDLean.PureReal.Bridge -- **R8: the bridge from the axiom-free reals to the constructive reals**.

  `TDLean.PureReal` (no axioms at all: integers as pairs of naturals, rationals over them, regular
  sequences) and `TDLean.Constructive` (choice-free, Lean's `Int`, `propext` allowed) build the same
  reals. This file says so, as data:

  * `zInt : Z → Int`, an injective ring map on classes (`zInt_eqv`, `zInt_le`);
  * `toQ`, `ofQ` between the two rationals: equality and order are **the same relation**
    (`qeqv_iff`, `qle_iff`), `toQ` respects `+ − × |·|`, and `toQ ∘ ofQ = id`;
  * `toR`, `ofR` between the two reals: **mutually inverse up to equality** (`toR_ofR`, `ofR_toR`),
    equality and order the same (`eqv_iffR`, `le_iffR`), `toR` a homomorphism for
    `+ − × |·|` and rationals (the product through a re-indexing estimate, `mul_reindex`);
  * **`exp` agrees on both sides** (`toR_exp`), proved by uniqueness: `toR ∘ exp ∘ ofR` is a
    normalised multiplicative flow on the constructive reals (`pureExp`), so wave 5's
    `MulFlow.eq_exp` identifies it with the constructive `exp`; hence `e` agrees too (`toR_e`).

  Like the Factor bridges, this is the one place where `propext` enters (through `omega`, `ring`,
  `Int` lemmas); `Classical.choice` does not.

  Guards: `TDLean/Audit/PureRealWave8.lean` (no `Classical.choice`).
-/
import TDLean.PureReal.ExpDeriv
import TDLean.Factor.PureFlow
import TDLean.Factor.Flow

namespace TDLean.Constructive.PureBridge

open Q

/-! ### Integers -/

/-- The value of a pair `p − n`. -/
def zInt (a : PureReal.Z) : Int := (a.p : Int) - (a.n : Int)

/-- An integer as a pair. -/
def zOf (i : Int) : PureReal.Z := ⟨i.toNat, (-i).toNat⟩

theorem zInt_zOf (i : Int) : zInt (zOf i) = i := by
  show ((i.toNat : Nat) : Int) - (((-i).toNat : Nat) : Int) = i
  omega

theorem zInt_eqv {a b : PureReal.Z} : PureReal.Z.Eqv a b ↔ zInt a = zInt b := by
  unfold PureReal.Z.Eqv zInt
  -- one direction at a time: `omega` on an `↔` goal brings in `Classical.choice`
  exact ⟨fun h => by omega, fun h => by omega⟩

theorem zInt_le {a b : PureReal.Z} : PureReal.Z.Le a b ↔ zInt a ≤ zInt b := by
  unfold PureReal.Z.Le zInt
  -- one direction at a time: `omega` on an `↔` goal brings in `Classical.choice`
  exact ⟨fun h => by omega, fun h => by omega⟩

theorem zInt_add (a b : PureReal.Z) : zInt (a + b) = zInt a + zInt b := by
  show ((a.p + b.p : Nat) : Int) - ((a.n + b.n : Nat) : Int) = _
  unfold zInt; push_cast; iring

theorem zInt_neg (a : PureReal.Z) : zInt (-a) = -zInt a := by
  show (a.n : Int) - a.p = _
  unfold zInt; iring

theorem zInt_mul (a b : PureReal.Z) : zInt (a * b) = zInt a * zInt b := by
  show ((a.p * b.p + a.n * b.n : Nat) : Int) - ((a.p * b.n + b.p * a.n : Nat) : Int) = _
  unfold zInt; push_cast; iring

theorem zInt_ofNat (k : Nat) : zInt (PureReal.Z.ofNat k) = k := by
  show (k : Int) - ((0 : Nat) : Int) = k
  omega

theorem zInt_absZ (a : PureReal.Z) : zInt (PureReal.Z.absZ a) = ((zInt a).natAbs : Int) := by
  show (((a.p - a.n) + (a.n - a.p) : Nat) : Int) - ((0 : Nat) : Int) = _
  unfold zInt
  rcases Int.natAbs_eq ((a.p : Int) - (a.n : Int)) with h | h <;> omega

/-! ### Rationals -/

theorem den_lt (q : PureReal.Q) : q.den.n < q.den.p := by
  have h : 0 + q.den.n < q.den.p + 0 := q.pos
  omega

/-- A pure rational as a constructive one. -/
def toQ (q : PureReal.Q) : Q := ⟨zInt q.num, q.den.p - q.den.n, Nat.sub_pos_of_lt (den_lt q)⟩

/-- A constructive rational as a pure one. -/
def ofQ (c : Q) : PureReal.Q :=
  ⟨zOf c.num, PureReal.Z.ofNat c.den, by
    show 0 + 0 < c.den + 0
    have := c.den_pos
    omega⟩

theorem toQ_num (q : PureReal.Q) : (toQ q).num = zInt q.num := rfl

theorem den_cast (q : PureReal.Q) : ((toQ q).den : Int) = zInt q.den := by
  show ((q.den.p - q.den.n : Nat) : Int) = _
  have := den_lt q
  unfold zInt; omega

/-- **Equality of rationals is the same relation on both sides.** -/
theorem qeqv_iff {a b : PureReal.Q} : PureReal.Q.Eqv a b ↔ Q.Eqv (toQ a) (toQ b) := by
  unfold PureReal.Q.Eqv Q.Eqv
  rw [zInt_eqv, zInt_mul, zInt_mul, toQ_num, toQ_num, den_cast, den_cast]

/-- **The order of rationals is the same relation on both sides.** -/
theorem qle_iff {a b : PureReal.Q} : PureReal.Q.Le a b ↔ Q.Le (toQ a) (toQ b) := by
  unfold PureReal.Q.Le Q.Le
  rw [zInt_le, zInt_mul, zInt_mul, toQ_num, toQ_num, den_cast, den_cast]

theorem padd_num (a b : PureReal.Q) : (a + b).num = a.num * b.den + b.num * a.den := rfl
theorem padd_den (a b : PureReal.Q) : (a + b).den = a.den * b.den := rfl
theorem pmul_num (a b : PureReal.Q) : (a * b).num = a.num * b.num := rfl
theorem pmul_den (a b : PureReal.Q) : (a * b).den = a.den * b.den := rfl
theorem pneg_num (a : PureReal.Q) : (-a).num = -a.num := rfl
theorem pneg_den (a : PureReal.Q) : (-a).den = a.den := rfl

theorem toQ_add (a b : PureReal.Q) : Q.Eqv (toQ (a + b)) (toQ a + toQ b) := by
  unfold Q.Eqv
  simp only [Q.add_num, Q.add_den, Int.natCast_mul, den_cast, toQ_num, padd_num, padd_den, zInt_add, zInt_mul]

theorem toQ_mul (a b : PureReal.Q) : Q.Eqv (toQ (a * b)) (toQ a * toQ b) := by
  unfold Q.Eqv
  simp only [Q.mul_num, Q.mul_den, Int.natCast_mul, den_cast, toQ_num, pmul_num, pmul_den, zInt_mul]

theorem toQ_neg (a : PureReal.Q) : Q.Eqv (toQ (-a)) (-toQ a) := by
  unfold Q.Eqv
  simp only [Q.neg_num, Q.neg_den, den_cast, toQ_num, pneg_num, pneg_den, zInt_neg]

theorem toQ_abs (a : PureReal.Q) : Q.Eqv (toQ (PureReal.Q.abs a)) (Q.abs (toQ a)) := by
  unfold Q.Eqv
  rw [show (toQ (PureReal.Q.abs a)).num = (Q.abs (toQ a)).num from zInt_absZ a.num]
  rfl

theorem toQ_invSucc (n : Nat) : Q.Eqv (toQ (PureReal.Q.invSucc n)) (invSucc n) := by
  show zInt 1 * ((n + 1 : Nat) : Int) = 1 * (((n + 1) - 0 : Nat) : Int)
  rw [Nat.sub_zero, show zInt 1 = 1 by decide]

theorem toQ_one : Q.Eqv (toQ 1) 1 := by decide

theorem toQ_ofQ (c : Q) : Q.Eqv (toQ (ofQ c)) c := by
  unfold Q.Eqv
  rw [toQ_num, den_cast]
  show zInt (zOf c.num) * c.den = c.num * zInt (PureReal.Z.ofNat c.den)
  rw [zInt_zOf, zInt_ofNat]

theorem abs_sub_toQ (a b : PureReal.Q) :
    Q.Eqv (toQ (PureReal.Q.abs (a - b))) (Q.abs (toQ a - toQ b)) :=
  Q.eqv_trans (toQ_abs _) (abs_respects (Q.eqv_trans (toQ_add _ _) (add_respects (Q.eqv_refl _) (toQ_neg _))))

theorem two_toQ (m n : Nat) :
    Q.Eqv (toQ (PureReal.Q.invSucc m + PureReal.Q.invSucc n)) (invSucc m + invSucc n) :=
  Q.eqv_trans (toQ_add _ _) (add_respects (toQ_invSucc m) (toQ_invSucc n))

/-! ### Reals -/

/-- A pure real as a constructive one: the same sequence, read through `toQ`. -/
def toR (x : PureReal.R) : R :=
  ⟨fun n => toQ (x.seq n), fun m n =>
    le_of_le_of_eqv (le_of_eqv_of_le (abs_sub_toQ _ _) (qle_iff.mp (x.reg m n))) (two_toQ m n)⟩

/-- A constructive real as a pure one. -/
def ofR (y : R) : PureReal.R :=
  ⟨fun n => ofQ (y.seq n), fun m n => qle_iff.mpr (le_of_le_of_eqv (le_of_eqv_of_le
    (Q.eqv_trans (abs_respects (add_respects (Q.eqv_symm (toQ_ofQ _)) (neg_respects (Q.eqv_symm (toQ_ofQ _)))))
      (Q.eqv_symm (abs_sub_toQ _ _))) (y.reg m n)) (Q.eqv_symm (two_toQ m n)))⟩

theorem eqv_of_pw {x y : R} (h : ∀ n, Q.Eqv (x.seq n) (y.seq n)) : R.Eqv x y := fun n =>
  le_of_eqv_of_le (abs_respects (add_respects (Q.eqv_symm (h n)) (Q.eqv_refl _)))
    (abs_sub_self_le (add_nonneg (invSucc_nonneg n) (invSucc_nonneg n)))

/-- **Equality of reals is the same relation on both sides.** -/
theorem eqv_iffR {x y : PureReal.R} : PureReal.R.Eqv x y ↔ R.Eqv (toR x) (toR y) :=
  ⟨fun h n => le_of_le_of_eqv (le_of_eqv_of_le (abs_sub_toQ _ _) (qle_iff.mp (h n))) (two_toQ n n),
   fun h n => qle_iff.mpr (le_of_le_of_eqv (le_of_eqv_of_le (Q.eqv_symm (abs_sub_toQ _ _)) (h n))
     (Q.eqv_symm (two_toQ n n)))⟩

/-- **The order of reals is the same relation on both sides.** -/
theorem le_iffR {x y : PureReal.R} : PureReal.R.Le x y ↔ R.Le (toR x) (toR y) :=
  ⟨fun h n => le_of_le_of_eqv (qle_iff.mp (h n)) (Q.eqv_trans (toQ_add _ _) (add_respects (Q.eqv_refl _) (two_toQ n n))),
   fun h n => qle_iff.mpr (le_of_le_of_eqv (h n)
     (Q.eqv_symm (Q.eqv_trans (toQ_add _ _) (add_respects (Q.eqv_refl _) (two_toQ n n)))))⟩

/-- **`toR ∘ ofR = id`**, up to equality. -/
theorem toR_ofR (y : R) : R.Eqv (toR (ofR y)) y := eqv_of_pw fun _ => toQ_ofQ _

/-- **`ofR ∘ toR = id`**, up to equality. -/
theorem ofR_toR (x : PureReal.R) : PureReal.R.Eqv (ofR (toR x)) x := eqv_iffR.mpr (toR_ofR (toR x))

theorem ofR_eqv_iff {y y' : R} : R.Eqv y y' ↔ PureReal.R.Eqv (ofR y) (ofR y') :=
  ⟨fun h => eqv_iffR.mpr (R.eqv_trans (toR_ofR y) (R.eqv_trans h (R.eqv_symm (toR_ofR y')))),
   fun h => R.eqv_trans (R.eqv_symm (toR_ofR y)) (R.eqv_trans (eqv_iffR.mp h) (toR_ofR y'))⟩

theorem ofR_respects {y y' : R} (h : R.Eqv y y') : PureReal.R.Eqv (ofR y) (ofR y') := ofR_eqv_iff.mp h

theorem toR_add (x y : PureReal.R) : R.Eqv (toR (x + y)) (toR x + toR y) :=
  eqv_of_pw fun n => toQ_add (x.seq (2 * n + 1)) (y.seq (2 * n + 1))

theorem toR_neg (x : PureReal.R) : R.Eqv (toR (-x)) (-toR x) := eqv_of_pw fun n => toQ_neg (x.seq n)

theorem toR_abs (x : PureReal.R) : R.Eqv (toR (PureReal.R.abs x)) (R.abs (toR x)) :=
  eqv_of_pw fun n => toQ_abs (x.seq n)

theorem toR_ofQ (q : PureReal.Q) : R.Eqv (toR (PureReal.R.ofQ q)) (R.ofQ (toQ q)) := eqv_of_pw fun _ => Q.eqv_refl _

theorem four_K_eqv (K m : Nat) :
    Q.Eqv (ofInt (K : Int) * (invSucc m + invSucc m) + ofInt (K : Int) * (invSucc m + invSucc m))
      (ofInt ((4 * K : Nat) : Int) * invSucc m) := by
  unfold Q.Eqv; simp only [Q.add_num, Q.add_den, Q.mul_num, Q.mul_den, ofInt, invSucc, Int.natCast_mul]
  push_cast; iring

/-- **Re-indexing a product**: two reals that read the same product `uᵢ vᵢ` at indices `a m, b m ≥ m`
are equal. -/
theorem mul_reindex {X Y u v : R} {a b : Nat → Nat} (ha : ∀ m, m ≤ a m) (hb : ∀ m, m ≤ b m)
    (hX : ∀ m, Q.Eqv (X.seq m) (u.seq (a m) * v.seq (a m)))
    (hY : ∀ m, Q.Eqv (Y.seq m) (u.seq (b m) * v.seq (b m))) : R.Eqv X Y :=
  R.eqv_of_eventually _ _ (fun j => 4 * (R.bound u + R.bound v) * (j + 1)) fun j m hm => by
    have hu : ∀ k, Q.Le (abs (u.seq k)) (ofInt ((R.bound u + R.bound v : Nat) : Int)) := fun k =>
      Q.le_trans (R.bound_spec u k) (ofInt_le (Int.ofNat_le.2 (Nat.le_add_right _ _)))
    have hv : ∀ k, Q.Le (abs (v.seq k)) (ofInt ((R.bound u + R.bound v : Nat) : Int)) := fun k =>
      Q.le_trans (R.bound_spec v k) (ofInt_le (Int.ofNat_le.2 (Nat.le_add_left _ _)))
    generalize R.bound u + R.bound v = K at hu hv hm
    have e : Q.Eqv (abs (X.seq m - Y.seq m)) (abs (u.seq (a m) * v.seq (a m) - u.seq (b m) * v.seq (b m))) :=
      abs_respects (add_respects (hX m) (neg_respects (hY m)))
    have p1 := le_of_eqv_of_le (Q.eqv_symm (abs_mul _ _))
      (Q.mul_le_mul (abs_nonneg _) (hu (a m)) (abs_nonneg _) (v.reg (a m) (b m)))
    have p2 := le_of_eqv_of_le (Q.eqv_symm (abs_mul _ _))
      (Q.mul_le_mul (abs_nonneg _) (hv (b m)) (abs_nonneg _) (u.reg (a m) (b m)))
    have s := le_of_eqv_of_le (Q.eqv_symm (abs_respects (mul_sub_mul _ _ _ _)))
      (Q.le_trans (Q.abs_add_le _ _) (Q.add_le_add p1 p2))
    have hI : Q.Le (invSucc (a m) + invSucc (b m)) (invSucc m + invSucc m) :=
      Q.add_le_add (invSucc_anti (ha m)) (invSucc_anti (hb m))
    have s2 := Q.le_trans s (Q.add_le_add
      (Q.mul_le_mul (ofInt_nonneg _) (Q.le_refl _) (add_nonneg (invSucc_nonneg _) (invSucc_nonneg _)) hI)
      (Q.mul_le_mul (ofInt_nonneg _) (Q.le_refl _) (add_nonneg (invSucc_nonneg _) (invSucc_nonneg _)) hI))
    have hm' : 4 * K * (j + 1) ≤ m + 1 := Nat.le_succ_of_le hm
    exact le_of_eqv_of_le (Q.eqv_symm e)
      (Q.le_trans (le_of_le_of_eqv s2 (four_K_eqv K m)) (ofInt_mul_invSucc_le hm'))

/-- **`toR` is multiplicative**: the two products read their factors at different indices. -/
theorem toR_mul (x y : PureReal.R) : R.Eqv (toR (x * y)) (toR x * toR y) :=
  mul_reindex (u := toR x) (v := toR y)
    (a := fun m => PureReal.R.midx (PureReal.R.bound x + PureReal.R.bound y) m)
    (b := fun m => 2 * (R.bound (toR x) + R.bound (toR y)) * m + 2 * (R.bound (toR x) + R.bound (toR y)) - 1)
    (fun m => PureReal.R.le_midx m (Nat.le_trans (PureReal.R.one_le_bound x) (Nat.le_add_right _ _)))
    (fun m => by
      show m ≤ 2 * (R.bound (toR x) + R.bound (toR y)) * m + 2 * (R.bound (toR x) + R.bound (toR y)) - 1
      have h2 : 2 ≤ R.bound (toR x) := R.two_le_bound _
      have h1 : m ≤ 2 * (R.bound (toR x) + R.bound (toR y)) * m :=
        Nat.le_mul_of_pos_left m (by omega)
      omega)
    (fun m => toQ_mul _ _) (fun _ => Q.eqv_refl _)

theorem ofR_add (s t : R) : PureReal.R.Eqv (ofR (s + t)) (ofR s + ofR t) :=
  eqv_iffR.mpr (R.eqv_trans (toR_ofR _) (R.eqv_trans
    (R.add_respects (R.eqv_symm (toR_ofR s)) (R.eqv_symm (toR_ofR t))) (R.eqv_symm (toR_add _ _))))

/-! ### `exp` agrees, by uniqueness of the flow -/

/-- **The pure `exp`, transported, is a normalised multiplicative flow** on the constructive reals. -/
def pureExp : TDLean.Factor.MulFlow where
  F t := toR (PureReal.R.exp (ofR t))
  resp h := eqv_iffR.mp (PureReal.R.exp_respects (ofR_respects h))
  hom s t := R.eqv_trans (eqv_iffR.mp (PureReal.R.exp_respects (ofR_add s t)))
    (R.eqv_trans (eqv_iffR.mp (PureReal.R.exp_add _ _)) (toR_mul _ _))
  ω := TDLean.Factor.Pure.expFlow.ω
  d0 k h hh := by
    have hh' : PureReal.R.Le (PureReal.R.abs (ofR h))
        (PureReal.R.ofQ (PureReal.Q.invSucc (TDLean.Factor.Pure.expFlow.ω k))) :=
      le_iffR.mpr (R.le_of_eqv_of_le (R.eqv_trans (toR_abs _) (R.abs_respects (toR_ofR h)))
        (R.le_of_le_of_eqv hh (R.eqv_symm (R.eqv_trans (toR_ofQ _) (R.ofQ_eqv (toQ_invSucc _))))))
    have D := le_iffR.mp (TDLean.Factor.Pure.expFlow.d0 k (ofR h) hh')
    have eL : R.Eqv (toR (PureReal.R.abs (PureReal.R.exp (ofR h) + -PureReal.R.ofQ 1 + -ofR h)))
        (R.abs (toR (PureReal.R.exp (ofR h)) + -R.ofQ 1 + -h)) :=
      R.eqv_trans (toR_abs _) (R.abs_respects (R.eqv_trans (toR_add _ _) (R.add_respects
        (R.eqv_trans (toR_add _ _) (R.add_respects (R.eqv_refl _)
          (R.eqv_trans (toR_neg _) (R.neg_respects (R.eqv_trans (toR_ofQ _) (R.ofQ_eqv toQ_one))))))
        (R.eqv_trans (toR_neg _) (R.neg_respects (toR_ofR h))))))
    have eR : R.Eqv (toR (PureReal.R.ofQ (PureReal.Q.invSucc k) * PureReal.R.abs (ofR h)))
        (R.ofQ (invSucc k) * R.abs h) :=
      R.eqv_trans (toR_mul _ _) (R.mul_respects (R.eqv_trans (toR_ofQ _) (R.ofQ_eqv (toQ_invSucc k)))
        (R.eqv_trans (toR_abs _) (R.abs_respects (toR_ofR h))))
    exact R.le_of_eqv_of_le (R.eqv_symm eL) (R.le_of_le_of_eqv D eR)

/-- **`exp` agrees on both sides**: `toR (exp x) = exp (toR x)`. -/
theorem toR_exp (x : PureReal.R) : R.Eqv (toR (PureReal.R.exp x)) (R.exp (toR x)) :=
  R.eqv_trans (eqv_iffR.mp (PureReal.R.exp_respects (PureReal.R.eqv_symm (ofR_toR x))))
    (pureExp.eq_exp (toR x))

theorem ofR_exp (y : R) : PureReal.R.Eqv (ofR (R.exp y)) (PureReal.R.exp (ofR y)) :=
  eqv_iffR.mpr (R.eqv_trans (toR_ofR _) (R.eqv_trans (R.exp_respects (R.eqv_symm (toR_ofR y)))
    (R.eqv_symm (toR_exp (ofR y)))))

/-- **`e` agrees on both sides.** -/
theorem toR_e : R.Eqv (toR (PureReal.R.exp (PureReal.R.ofQ 1))) (R.exp (R.ofQ 1)) :=
  R.eqv_trans (toR_exp _) (R.exp_respects (R.eqv_trans (toR_ofQ _) (R.ofQ_eqv toQ_one)))

end TDLean.Constructive.PureBridge
