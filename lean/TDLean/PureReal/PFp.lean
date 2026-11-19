/-
  TDLean.PureReal.PFp -- **H486: the prime field `F_p` as a discrete field, with Fermat's little theorem, with no
  axioms at all** (move 12).

  Elements of `F_p`, `p = q + 1`, are natural numbers; `a ≡ b` when `a + k·p = b + l·p` for some `k, l`, and
  `−a := q·a`. So all the arithmetic is in `Nat`, identities by `nring`, and no quotient is used.
  * **`Fp.fpCR q : CR Nat`**; `Fp.nc_eq` (`k·1 = k`), so `p = 0` in it;
  * own division with remainder `Fp.dm` (`a = Q·p + r`, `r < p`), the reduction `Fp.red`, and the decidable test
    `Fp.isZ` with soundness both ways; `a ≡ 0 ↔ p ∣ a` (`zero_of_dvd`, `dvd_of_zero`);
  * **`Fp.fermat`**: `a^p ≡ a` (Frobenius `CR.frob` on `a + 1`);
  * cancellation `Fp.cancel` (`x·a ≡ y·a`, `a ≢ 0` ⇒ `x ≡ y`, through `Factor.Pure.euclid_lemma`), the inverse
    `a^{p−2}`, and **`Fp.fpDF`: `F_p` is a discrete field** (`DF`: a `CR` with a decidable zero test and inverses).

  Guards: `TDLean/Audit/PureRealWave586.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.PFrob

set_option autoImplicit false

namespace TDLean.PureReal

/-- **A discrete field**: a commutative ring with a decidable zero test and inverses of nonzero elements. -/
structure DF (α : Type) where
  R : CR α
  isZ : α → Bool
  isZ_t : ∀ a, isZ a = true → R.eqv a R.zero
  isZ_f : ∀ a, isZ a = false → ¬ R.eqv a R.zero
  inv : α → α
  mul_inv : ∀ a, ¬ R.eqv a R.zero → R.eqv (R.mul a (inv a)) R.one
  one_ne_zero : ¬ R.eqv R.one R.zero

namespace Fp

variable (q : Nat)

/-- `a ≡ b (mod q + 1)`. -/
def FE (a b : Nat) : Prop := ∃ k l : Nat, a + k * (q + 1) = b + l * (q + 1)

theorem fe_of_eq {a b : Nat} (h : a = b) : FE q a b := ⟨0, 0, by rw [h]⟩

theorem fe_refl (a : Nat) : FE q a a := ⟨0, 0, rfl⟩

theorem fe_symm {a b : Nat} : FE q a b → FE q b a
  | ⟨k, l, h⟩ => ⟨l, k, h.symm⟩

theorem fe_trans {a b c : Nat} : FE q a b → FE q b c → FE q a c
  | ⟨k, l, h1⟩, ⟨k', l', h2⟩ => ⟨k + k', l' + l, by
    calc a + (k + k') * (q + 1) = (a + k * (q + 1)) + k' * (q + 1) := by nring
      _ = (b + l * (q + 1)) + k' * (q + 1) := by rw [h1]
      _ = (b + k' * (q + 1)) + l * (q + 1) := by nring
      _ = (c + l' * (q + 1)) + l * (q + 1) := by rw [h2]
      _ = c + (l' + l) * (q + 1) := by nring⟩

theorem fe_add {a a' b b' : Nat} : FE q a a' → FE q b b' → FE q (a + b) (a' + b')
  | ⟨k, l, h1⟩, ⟨k', l', h2⟩ => ⟨k + k', l + l', by
    calc a + b + (k + k') * (q + 1) = (a + k * (q + 1)) + (b + k' * (q + 1)) := by nring
      _ = (a' + l * (q + 1)) + (b' + l' * (q + 1)) := by rw [h1, h2]
      _ = a' + b' + (l + l') * (q + 1) := by nring⟩

theorem fe_mul {a a' b b' : Nat} : FE q a a' → FE q b b' → FE q (a * b) (a' * b')
  | ⟨k, l, h1⟩, ⟨k', l', h2⟩ => ⟨a * k' + k * b + k * k' * (q + 1), a' * l' + l * b' + l * l' * (q + 1), by
    calc a * b + (a * k' + k * b + k * k' * (q + 1)) * (q + 1) = (a + k * (q + 1)) * (b + k' * (q + 1)) := by nring
      _ = (a' + l * (q + 1)) * (b' + l' * (q + 1)) := by rw [h1, h2]
      _ = a' * b' + (a' * l' + l * b' + l * l' * (q + 1)) * (q + 1) := by nring⟩

/-- **`F_p` as a commutative ring** (`p = q + 1`). -/
def fpCR : CR Nat where
  eqv := FE q
  zero := 0
  one := 1
  add := Nat.add
  mul := Nat.mul
  neg := fun a => q * a
  refl := fe_refl q
  symm := fe_symm q
  trans := fe_trans q
  add_resp := fe_add q
  mul_resp := fe_mul q
  neg_resp := fun h => fe_mul q (fe_refl q q) h
  add_assoc := fun a b c => fe_of_eq q (by show a + b + c = a + (b + c); nring)
  add_comm := fun a b => fe_of_eq q (by show a + b = b + a; nring)
  zero_add := fun a => fe_of_eq q (by show 0 + a = a; nring)
  add_neg := fun a => ⟨0, a, by show a + q * a + 0 * (q + 1) = 0 + a * (q + 1); nring⟩
  mul_assoc := fun a b c => fe_of_eq q (by show a * b * c = a * (b * c); nring)
  mul_comm := fun a b => fe_of_eq q (by show a * b = b * a; nring)
  one_mul := fun a => fe_of_eq q (by show 1 * a = a; nring)
  mul_add := fun a b c => fe_of_eq q (by show a * (b + c) = a * b + a * c; nring)

theorem nc_eq : ∀ k : Nat, (fpCR q).nc k = k
  | 0 => rfl
  | 1 => rfl
  | k + 2 => by
    show (fpCR q).nc (k + 1) + 1 = k + 2
    rw [nc_eq (k + 1)]

theorem char_p : (fpCR q).eqv ((fpCR q).nc (q + 1)) (fpCR q).zero := by
  rw [nc_eq]; exact ⟨0, 1, by show q + 1 + 0 * (q + 1) = 0 + 1 * (q + 1); nring⟩

/-! ## Division with remainder, reduction, the zero test -/

def dstep (p : Nat) (r : Nat × Nat) : Nat × Nat := cond (Nat.beq (r.2 + 1) p) (r.1 + 1, 0) (r.1, r.2 + 1)

/-- `a ↦ (a / p, a % p)`, by counting. -/
def dm (p : Nat) : Nat → Nat × Nat
  | 0 => (0, 0)
  | a + 1 => dstep p (dm p a)

theorem dstep_spec {p a : Nat} (hp : 0 < p) (r : Nat × Nat) (h : a = r.1 * p + r.2 ∧ r.2 < p) :
    a + 1 = (dstep p r).1 * p + (dstep p r).2 ∧ (dstep p r).2 < p := by
  obtain ⟨r1, r2⟩ := r
  obtain ⟨h1, h2⟩ := h
  cases hb : Nat.beq (r2 + 1) p with
  | true =>
    have e : r2 + 1 = p := Nat.eq_of_beq_eq_true hb
    show a + 1 = (cond (Nat.beq (r2 + 1) p) (r1 + 1, 0) (r1, r2 + 1)).1 * p +
      (cond (Nat.beq (r2 + 1) p) (r1 + 1, 0) (r1, r2 + 1)).2 ∧
      (cond (Nat.beq (r2 + 1) p) (r1 + 1, 0) (r1, r2 + 1)).2 < p
    rw [hb]
    refine ⟨?_, hp⟩
    show a + 1 = (r1 + 1) * p + 0
    rw [h1, ← e]
    show r1 * (r2 + 1) + r2 + 1 = (r1 + 1) * (r2 + 1) + 0
    nring
  | false =>
    have e : r2 + 1 ≠ p := Nat.ne_of_beq_eq_false hb
    show a + 1 = (cond (Nat.beq (r2 + 1) p) (r1 + 1, 0) (r1, r2 + 1)).1 * p +
      (cond (Nat.beq (r2 + 1) p) (r1 + 1, 0) (r1, r2 + 1)).2 ∧
      (cond (Nat.beq (r2 + 1) p) (r1 + 1, 0) (r1, r2 + 1)).2 < p
    rw [hb]
    refine ⟨?_, Nat.lt_of_le_of_ne h2 e⟩
    show a + 1 = r1 * p + (r2 + 1)
    rw [h1]
    exact rfl

theorem dm_spec {p : Nat} (hp : 0 < p) : ∀ a, a = (dm p a).1 * p + (dm p a).2 ∧ (dm p a).2 < p
  | 0 => ⟨by show 0 = 0 * p + 0; rw [Nat.zero_mul], hp⟩
  | a + 1 => dstep_spec hp _ (dm_spec hp a)

/-- The reduction `a mod p`. -/
def red (a : Nat) : Nat := (dm (q + 1) a).2

theorem red_lt (a : Nat) : red q a < q + 1 := (dm_spec (Nat.succ_pos q) a).2

theorem fe_red (a : Nat) : FE q a (red q a) := ⟨0, (dm (q + 1) a).1, by
  have h := (dm_spec (Nat.succ_pos q) a).1
  show a + 0 * (q + 1) = (dm (q + 1) a).2 + (dm (q + 1) a).1 * (q + 1)
  rw [Nat.zero_mul, Nat.add_zero]
  conv => lhs; rw [h]
  nring⟩

theorem zero_of_dvd {a : Nat} : (q + 1) ∣ a → FE q a 0
  | ⟨c, hc⟩ => ⟨0, c, by rw [hc]; show (q + 1) * c + 0 * (q + 1) = 0 + c * (q + 1); nring⟩

theorem dvd_of_zero {a : Nat} : FE q a 0 → (q + 1) ∣ a
  | ⟨k, l, h⟩ => Factor.Pure.dvd_of_dvd_add (x := k * (q + 1)) (y := a)
      ⟨l, by rw [Nat.add_comm, h]; nring⟩ ⟨k, by nring⟩

/-- A multiple of `p` below `p` is `0`. -/
theorem eq_zero_of_dvd_lt {a : Nat} (h : (q + 1) ∣ a) (hl : a < q + 1) : a = 0 :=
  match a, h, hl with
  | 0, _, _ => rfl
  | a + 1, h, hl => absurd (Factor.EuclidLoop.le_of_dvd' (Nat.succ_pos a) h) (Nat.not_le_of_gt hl)

def isZ (a : Nat) : Bool := Nat.beq (red q a) 0

theorem isZ_t (a : Nat) (h : isZ q a = true) : FE q a 0 := by
  have e : red q a = 0 := Nat.eq_of_beq_eq_true h
  have := fe_red q a
  rw [e] at this; exact this

theorem isZ_f (a : Nat) (h : isZ q a = false) : ¬ FE q a 0 := fun hz => by
  have e : red q a ≠ 0 := Nat.ne_of_beq_eq_false h
  exact e (eq_zero_of_dvd_lt q (dvd_of_zero q (fe_trans q (fe_symm q (fe_red q a)) hz)) (red_lt q a))

/-! ## Fermat, cancellation, inverses -/

theorem pw_one (n : Nat) : (fpCR q).eqv ((fpCR q).pw 1 n) 1 := by
  induction n with
  | zero => exact fe_refl q 1
  | succ n ih => exact fe_trans q ((fpCR q).mul_resp ih (fe_refl q 1)) (fe_refl q 1)

/-- **Fermat's little theorem**: `a^p ≡ a`. -/
theorem fermat (hp : Factor.EuclidLoop.IsPrime (q + 1)) : ∀ a : Nat, FE q ((fpCR q).pw a (q + 1)) a
  | 0 => (fpCR q).pw_zero_succ q
  | a + 1 => fe_trans q ((fpCR q).frob hp (char_p q) a 1) (fe_add q (fermat hp a) (pw_one q (q + 1)))

theorem ex_le {a b : Nat} (h : a ≤ b) : ∃ c, b = a + c := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | step _ ih =>
    match ih with
    | ⟨c, hc⟩ => exact ⟨c + 1, by rw [hc]; rfl⟩

theorem cancel_aux (hp : Factor.EuclidLoop.IsPrime (q + 1)) {s d a : Nat} (hd : d < q + 1) (ha : ¬ FE q a 0)
    (h : FE q ((s + d) * a) (s * a)) : d = 0 := by
  obtain ⟨k, l, hkl⟩ := h
  have e1 : s * a + (d * a + k * (q + 1)) = s * a + l * (q + 1) := by
    rw [← hkl]; show (_ : Nat) = _; nring
  have e2 : d * a + k * (q + 1) = l * (q + 1) := Factor.Pure.add_left_cancel' e1
  have hd' : (q + 1) ∣ k * (q + 1) + d * a := ⟨l, by rw [Nat.add_comm, e2]; show (_ : Nat) = _; nring⟩
  have hda : (q + 1) ∣ d * a := Factor.Pure.dvd_of_dvd_add hd' ⟨k, by show (_ : Nat) = _; nring⟩
  match Factor.Pure.euclid_lemma hp d a hda with
  | Or.inl h => exact eq_zero_of_dvd_lt q h hd
  | Or.inr h => exact absurd (zero_of_dvd q h) ha

theorem cancel_red (hp : Factor.EuclidLoop.IsPrime (q + 1)) {x y a : Nat} (ha : ¬ FE q a 0)
    (h : FE q (red q x * a) (red q y * a)) (hle : red q y ≤ red q x) : red q x = red q y := by
  obtain ⟨d, hd⟩ := ex_le hle
  have hlt : d < q + 1 := by
    have := red_lt q x
    rw [hd] at this
    exact Nat.lt_of_le_of_lt (Nat.le_add_left d _) this
  rw [hd] at h
  rw [hd, cancel_aux q hp hlt ha h]
  exact rfl

/-- `x·a ≡ y·a`, `a ≢ 0` ⇒ `x ≡ y`. -/
theorem cancel (hp : Factor.EuclidLoop.IsPrime (q + 1)) {x y a : Nat} (ha : ¬ FE q a 0)
    (h : FE q (x * a) (y * a)) : FE q x y := by
  have hx := fe_red q x
  have hy := fe_red q y
  have h2 : FE q (red q x * a) (red q y * a) :=
    fe_trans q (fe_mul q (fe_symm q hx) (fe_refl q a)) (fe_trans q h (fe_mul q hy (fe_refl q a)))
  refine fe_trans q hx (fe_trans q (fe_of_eq q ?_) (fe_symm q hy))
  match Nat.lt_or_ge (red q x) (red q y) with
  | Or.inl hl => exact (cancel_red q hp ha (fe_symm q h2) (Nat.le_of_lt hl)).symm
  | Or.inr hg => exact cancel_red q hp ha h2 hg

/-- **`F_p` is a discrete field** (`p = j + 2` prime), with inverse `a^{p−2}`. -/
def fpDF (j : Nat) (hp : Factor.EuclidLoop.IsPrime (j + 2)) : DF Nat where
  R := fpCR (j + 1)
  isZ := isZ (j + 1)
  isZ_t := isZ_t (j + 1)
  isZ_f := isZ_f (j + 1)
  inv := fun a => (fpCR (j + 1)).pw a j
  mul_inv := fun a ha => by
    have hf := fermat (j + 1) hp a
    have h1 : FE (j + 1) ((fpCR (j + 1)).pw a (j + 1) * a) (1 * a) :=
      fe_trans (j + 1) hf (fe_of_eq (j + 1) (Nat.one_mul a).symm)
    have h2 := cancel (j + 1) hp ha h1
    exact fe_trans (j + 1) (fe_of_eq (j + 1) (Nat.mul_comm _ _)) h2
  one_ne_zero := fun h => absurd (Factor.EuclidLoop.le_of_dvd' (Nat.succ_pos 0) (dvd_of_zero (j + 1) h))
    (Nat.not_le_of_gt (Nat.succ_lt_succ (Nat.succ_pos j)))

end Fp

end TDLean.PureReal
