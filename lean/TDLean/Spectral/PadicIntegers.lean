/-
  TDLean.Spectral.PadicIntegers

  ORACLE: spectral-theory/PadicIntegers.v

  WHAT IS PROVED. For a modulus `p`, `Zp p` is the type of coherent residue sequences
  `a : ℕ → ℕ` with `a n = a (n+1) % p^n` (`redcoh`). Transcribed and proved: the projection
  cone (`projZ_cone`); the levelwise operations `rzero, rone, radd, rmul` preserve coherence
  (`redcoh_zero/one/add/mul`); the projections are compatible with `+`, `*` mod `p^n`
  (`projZ_add`, `projZ_mul`, both `rfl`); `radd`, `rmul` are commutative; the mediating map
  `Zmediate` (`Zmediate_proj`); and the bundle `padic_integers`.

  MATHLIB IDENTIFICATIONS (the content the Rocq file gestures at but does not state).
  * `cohSub p : Subring (∀ n, ZMod (p ^ n))` — the inverse limit of the tower
    `ZMod (p^n)` under the reduction maps `ZMod.castHom`, as a subring of the product.
  * `equivCoh : Zp p ≃ cohSub p` (for `p ≠ 0`), `a ↦ (n ↦ (a n : ZMod (p^n)))`, sending
    `Zzero, Zone, Zadd, Zmul` to `0, 1, +, *` (`equivCoh_zero/one/add/mul`). Transporting along
    it gives `Zp p` a `CommRing` structure whose `+`/`*` are exactly `Zadd`/`Zmul`
    (`add_eq_Zadd`, `mul_eq_Zmul`) and `ringEquivCoh : Zp p ≃+* cohSub p`.
  * For prime `p`: `cohEquivPadicInt : cohSub p ≃+* ℤ_[p]`, built from mathlib's universal
    property `PadicInt.lift` / `PadicInt.lift_spec` and `PadicInt.ext_of_toZModPow`.
  * Composite: `zpEquivPadicInt : Zp p ≃+* ℤ_[p]` with
    `toZModPow_zpEquivPadicInt : PadicInt.toZModPow n (zpEquivPadicInt X) = (projZ p n X : _)`.

  FINDINGS.
  * The Rocq Section hypothesis `Hp : 2 ≤ p` is used only by `pn_nonzero`; every other
    result, including `padic_integers`, holds (and is proved here) for every `p`. In
    particular `p` is never assumed prime: for composite `p` the object is
    `lim ℤ/p^n ≅ ∏_{q ∣ p} ℤ_q`, not "the p-adic integers". The identification with `ℤ_[p]`
    here assumes `p` prime.
  * "Ring homomorphisms": `projZ_add`/`projZ_mul` hold by `rfl` (the operations are DEFINED
    levelwise). Only commutativity of the ring axioms is proved in Rocq ("the rest lift
    levelwise the same way"); here the full commutative-ring structure is proved.
  * "UNIVERSAL PROPERTY": the Rocq statement is existence only, and is `rfl`. The uniqueness
    half is proved here (`Zmediate_unique`), and the genuine universal property of `ℤ_[p]`
    is mathlib's `PadicInt.lift_spec`/`lift_unique`, transported along `zpEquivPadicInt`.
  * Rocq: "Closed under the global context"; here tier L1 for the ℤ_[p] identification.
-/
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Algebra.Ring.TransferInstance

namespace TDLean.Spectral.PadicIntegers

section Zp

variable (p : ℕ)

/-- ORACLE: spectral-theory/PadicIntegers.v : pn_nonzero. -/
theorem pn_nonzero (Hp : 2 ≤ p) (n : ℕ) : p ^ n ≠ 0 :=
  pow_ne_zero n (by omega)

/-- ORACLE: spectral-theory/PadicIntegers.v : nested_mod. (No hypothesis on `p` needed.) -/
theorem nested_mod (x n : ℕ) : x % p ^ (n + 1) % p ^ n = x % p ^ n :=
  Nat.mod_mod_of_dvd x (pow_dvd_pow p n.le_succ)

/-- ORACLE: spectral-theory/PadicIntegers.v : redcoh. -/
def redcoh (a : ℕ → ℕ) : Prop := ∀ n, a n = a (n + 1) % p ^ n

/-- ORACLE: spectral-theory/PadicIntegers.v : Zp. -/
def Zp : Type := {a : ℕ → ℕ // redcoh p a}

variable {p}

/-- ORACLE: spectral-theory/PadicIntegers.v : digits. -/
def digits (X : Zp p) : ℕ → ℕ := X.1

variable (p) in
/-- ORACLE: spectral-theory/PadicIntegers.v : projZ. -/
def projZ (n : ℕ) (X : Zp p) : ℕ := digits X n

/-- ORACLE: spectral-theory/PadicIntegers.v : projZ_cone. -/
theorem projZ_cone (X : Zp p) (n : ℕ) : projZ p n X = projZ p (n + 1) X % p ^ n := X.2 n

variable (p)

/-- ORACLE: spectral-theory/PadicIntegers.v : rzero. -/
def rzero : ℕ → ℕ := fun _ => 0
/-- ORACLE: spectral-theory/PadicIntegers.v : rone. -/
def rone : ℕ → ℕ := fun n => 1 % p ^ n
/-- ORACLE: spectral-theory/PadicIntegers.v : radd. -/
def radd (a b : ℕ → ℕ) : ℕ → ℕ := fun n => (a n + b n) % p ^ n
/-- ORACLE: spectral-theory/PadicIntegers.v : rmul. -/
def rmul (a b : ℕ → ℕ) : ℕ → ℕ := fun n => (a n * b n) % p ^ n

/-- ORACLE: spectral-theory/PadicIntegers.v : redcoh_zero. -/
theorem redcoh_zero : redcoh p rzero := fun n => by simp [rzero]

/-- ORACLE: spectral-theory/PadicIntegers.v : redcoh_one. -/
theorem redcoh_one : redcoh p (rone p) := fun n => by simp only [rone, nested_mod]

/-- ORACLE: spectral-theory/PadicIntegers.v : redcoh_add. -/
theorem redcoh_add (a b : ℕ → ℕ) (Ha : redcoh p a) (Hb : redcoh p b) :
    redcoh p (radd p a b) := fun n => by
  simp only [radd, nested_mod]
  rw [Ha n, Hb n, ← Nat.add_mod]

/-- ORACLE: spectral-theory/PadicIntegers.v : redcoh_mul. -/
theorem redcoh_mul (a b : ℕ → ℕ) (Ha : redcoh p a) (Hb : redcoh p b) :
    redcoh p (rmul p a b) := fun n => by
  simp only [rmul, nested_mod]
  rw [Ha n, Hb n, ← Nat.mul_mod]

/-- ORACLE: spectral-theory/PadicIntegers.v : Zzero. -/
def Zzero : Zp p := ⟨rzero, redcoh_zero p⟩
/-- ORACLE: spectral-theory/PadicIntegers.v : Zone. -/
def Zone : Zp p := ⟨rone p, redcoh_one p⟩

variable {p}

/-- ORACLE: spectral-theory/PadicIntegers.v : Zadd. -/
def Zadd (X Y : Zp p) : Zp p := ⟨radd p (digits X) (digits Y), redcoh_add p _ _ X.2 Y.2⟩
/-- ORACLE: spectral-theory/PadicIntegers.v : Zmul. -/
def Zmul (X Y : Zp p) : Zp p := ⟨rmul p (digits X) (digits Y), redcoh_mul p _ _ X.2 Y.2⟩

/-- ORACLE: spectral-theory/PadicIntegers.v : projZ_add. True by definition (`rfl`). -/
theorem projZ_add (X Y : Zp p) (n : ℕ) :
    projZ p n (Zadd X Y) = (projZ p n X + projZ p n Y) % p ^ n := rfl

/-- ORACLE: spectral-theory/PadicIntegers.v : projZ_mul. True by definition (`rfl`). -/
theorem projZ_mul (X Y : Zp p) (n : ℕ) :
    projZ p n (Zmul X Y) = (projZ p n X * projZ p n Y) % p ^ n := rfl

/-- ORACLE: spectral-theory/PadicIntegers.v : radd_comm. -/
theorem radd_comm (a b : ℕ → ℕ) (n : ℕ) : radd p a b n = radd p b a n := by
  simp [radd, Nat.add_comm]

/-- ORACLE: spectral-theory/PadicIntegers.v : rmul_comm. -/
theorem rmul_comm (a b : ℕ → ℕ) (n : ℕ) : rmul p a b n = rmul p b a n := by
  simp [rmul, Nat.mul_comm]

/-- ORACLE: spectral-theory/PadicIntegers.v : Zmediate. -/
def Zmediate {A : Type*} (fam : ℕ → A → ℕ) (coh : ∀ z n, fam n z = fam (n + 1) z % p ^ n)
    (z : A) : Zp p :=
  ⟨fun n => fam n z, coh z⟩

/-- ORACLE: spectral-theory/PadicIntegers.v : Zmediate_proj. True by definition (`rfl`). -/
theorem Zmediate_proj {A : Type*} (fam : ℕ → A → ℕ)
    (coh : ∀ z n, fam n z = fam (n + 1) z % p ^ n) (n : ℕ) (z : A) :
    projZ p n (Zmediate fam coh z) = fam n z := rfl

/-- The uniqueness half of the universal property, which the Rocq file does not state. -/
theorem Zmediate_unique {A : Type*} (fam : ℕ → A → ℕ)
    (coh : ∀ z n, fam n z = fam (n + 1) z % p ^ n) (z : A) (Y : Zp p)
    (hY : ∀ n, projZ p n Y = fam n z) : Y = Zmediate fam coh z :=
  Subtype.ext (funext hY)

/-- ORACLE: spectral-theory/PadicIntegers.v : padic_integers. -/
theorem padic_integers :
    (∀ (X : Zp p) n, projZ p n X = projZ p (n + 1) X % p ^ n)
    ∧ redcoh p rzero ∧ redcoh p (rone p)
    ∧ (∀ a b, redcoh p a → redcoh p b → redcoh p (radd p a b))
    ∧ (∀ a b, redcoh p a → redcoh p b → redcoh p (rmul p a b))
    ∧ (∀ (X Y : Zp p) n, projZ p n (Zadd X Y) = (projZ p n X + projZ p n Y) % p ^ n)
    ∧ (∀ (X Y : Zp p) n, projZ p n (Zmul X Y) = (projZ p n X * projZ p n Y) % p ^ n)
    ∧ (∀ (A : Type) (fam : ℕ → A → ℕ) (coh : ∀ z n, fam n z = fam (n + 1) z % p ^ n) n z,
        projZ p n (Zmediate fam coh z) = fam n z) :=
  ⟨projZ_cone, redcoh_zero p, redcoh_one p, redcoh_add p, redcoh_mul p, projZ_add, projZ_mul,
    fun _ fam coh n z => Zmediate_proj fam coh n z⟩

end Zp

/-! ## The inverse limit of `ZMod (p ^ n)` and the identification with `ℤ_[p]` -/

section Limit

variable (p : ℕ)

/-- The inverse limit `lim ZMod (p^n)` along the reduction maps, as a subring of the product. -/
def cohSub : Subring (∀ n : ℕ, ZMod (p ^ n)) where
  carrier := {x | ∀ n, ZMod.castHom (pow_dvd_pow p n.le_succ) (ZMod (p ^ n)) (x (n + 1)) = x n}
  mul_mem' {x y} hx hy n := by simp only [Pi.mul_apply, map_mul, hx n, hy n]
  one_mem' n := by simp only [Pi.one_apply, map_one]
  add_mem' {x y} hx hy n := by simp only [Pi.add_apply, map_add, hx n, hy n]
  zero_mem' n := by simp only [Pi.zero_apply, map_zero]
  neg_mem' {x} hx n := by simp only [Pi.neg_apply, map_neg, hx n]

theorem mem_cohSub {x : ∀ n : ℕ, ZMod (p ^ n)} :
    x ∈ cohSub p ↔ ∀ n, ZMod.castHom (pow_dvd_pow p n.le_succ) (ZMod (p ^ n)) (x (n + 1)) = x n :=
  Iff.rfl

variable [NeZero p]

theorem redcoh_lt {a : ℕ → ℕ} (ha : redcoh p a) (n : ℕ) : a n < p ^ n := by
  rw [ha n]; exact Nat.mod_lt _ (pow_pos (Nat.pos_of_ne_zero (NeZero.ne p)) n)

/-- Coherent residue sequences are exactly the points of the inverse limit `cohSub p`. -/
def equivCoh : Zp p ≃ cohSub p where
  toFun X := ⟨fun n => (X.1 n : ZMod (p ^ n)), fun n => by
    simp only [ZMod.castHom_apply, ZMod.cast_natCast (pow_dvd_pow p n.le_succ)]
    rw [X.2 n, ZMod.natCast_mod]⟩
  invFun x := ⟨fun n => (x.1 n).val, fun n => by
    have h := x.2 n
    simp only [ZMod.castHom_apply] at h
    change (x.1 n).val = (x.1 (n + 1)).val % p ^ n
    rw [← h]
    rw [ZMod.cast_eq_val, ZMod.val_natCast]⟩
  left_inv X := by
    apply Subtype.ext; funext n
    simp only [ZMod.val_natCast]
    exact Nat.mod_eq_of_lt (redcoh_lt p X.2 n)
  right_inv x := by
    apply Subtype.ext; funext n
    simp

variable {p}

theorem equivCoh_apply (X : Zp p) (n : ℕ) : (equivCoh p X).1 n = (projZ p n X : ZMod (p ^ n)) :=
  rfl

theorem equivCoh_zero : equivCoh p (Zzero p) = 0 := by
  apply Subtype.ext; funext n; simp [equivCoh, Zzero, rzero]

theorem equivCoh_one : equivCoh p (Zone p) = 1 := by
  apply Subtype.ext; funext n; simp [equivCoh, Zone, rone, ZMod.natCast_mod]

theorem equivCoh_add (X Y : Zp p) : equivCoh p (Zadd X Y) = equivCoh p X + equivCoh p Y := by
  apply Subtype.ext; funext n
  simp [equivCoh, Zadd, radd, digits, ZMod.natCast_mod]

theorem equivCoh_mul (X Y : Zp p) : equivCoh p (Zmul X Y) = equivCoh p X * equivCoh p Y := by
  apply Subtype.ext; funext n
  simp [equivCoh, Zmul, rmul, digits, ZMod.natCast_mod]

variable (p) in
/-- The commutative-ring structure on `Zp p`, transported from the inverse limit. -/
instance instCommRing : CommRing (Zp p) := (equivCoh p).commRing

theorem add_eq_Zadd (X Y : Zp p) : X + Y = Zadd X Y := by
  apply (equivCoh p).injective
  rw [equivCoh_add]
  exact (equivCoh p).apply_symm_apply _

theorem mul_eq_Zmul (X Y : Zp p) : X * Y = Zmul X Y := by
  apply (equivCoh p).injective
  rw [equivCoh_mul]
  exact (equivCoh p).apply_symm_apply _

theorem zero_eq_Zzero : (0 : Zp p) = Zzero p := by
  apply (equivCoh p).injective
  rw [equivCoh_zero]
  exact (equivCoh p).apply_symm_apply _

theorem one_eq_Zone : (1 : Zp p) = Zone p := by
  apply (equivCoh p).injective
  rw [equivCoh_one]
  exact (equivCoh p).apply_symm_apply _

variable (p) in
/-- `Zp p ≃+* lim ZMod (p^n)`: the Rocq object is the inverse limit, as a ring. -/
def ringEquivCoh : Zp p ≃+* cohSub p := (equivCoh p).ringEquiv

end Limit

section Padic

variable (p : ℕ) [hp : Fact p.Prime]

/-- The `k`-th projection out of the inverse limit. -/
def cohProj (k : ℕ) : cohSub p →+* ZMod (p ^ k) := (Pi.evalRingHom _ k).comp (cohSub p).subtype

omit hp in
theorem cohProj_compat (k1 k2 : ℕ) (hk : k1 ≤ k2) :
    (ZMod.castHom (pow_dvd_pow p hk) (ZMod (p ^ k1))).comp (cohProj p k2) = cohProj p k1 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction d with
  | zero => ext x; simp [cohProj]
  | succ d ih =>
    ext x
    have hx := x.2 (k1 + d)
    have h := RingHom.congr_fun (ih (Nat.le_add_right _ _)) x
    simp only [RingHom.comp_apply] at h hx ⊢
    rw [← h]
    simp only [cohProj, RingHom.comp_apply, Pi.evalRingHom_apply, Subring.coe_subtype]
    rw [← hx]
    simp only [← RingHom.comp_apply]
    congr 1
    exact Subsingleton.elim _ _

/-- The inverse limit of `ZMod (p ^ n)` is mathlib's `ℤ_[p]` (for `p` prime). -/
noncomputable def cohEquivPadicInt : cohSub p ≃+* ℤ_[p] :=
  RingEquiv.ofRingHom (PadicInt.lift (cohProj_compat p))
    ((Pi.ringHom fun n => PadicInt.toZModPow (p := p) n).codRestrict (cohSub p) fun x n => by
      simp only [Pi.ringHom_apply, ZMod.castHom_apply]
      exact PadicInt.cast_toZModPow n (n + 1) n.le_succ x)
    (by
      ext x : 1
      refine PadicInt.ext_of_toZModPow.mp fun n => ?_
      simp only [RingHom.comp_apply, RingHom.id_apply]
      rw [← RingHom.comp_apply, PadicInt.lift_spec]
      rfl)
    (by
      ext x : 1
      apply Subtype.ext; funext n
      simp only [RingHom.comp_apply, RingHom.id_apply, RingHom.codRestrict_apply,
        Pi.ringHom_apply]
      rw [← RingHom.comp_apply, PadicInt.lift_spec]
      rfl)

/-- **The Rocq `Zp p` is mathlib's ring of `p`-adic integers** (for `p` prime). -/
noncomputable def zpEquivPadicInt : Zp p ≃+* ℤ_[p] :=
  (ringEquivCoh p).trans (cohEquivPadicInt p)

/-- Under `zpEquivPadicInt`, the Rocq projection `projZ n` is `PadicInt.toZModPow n`. -/
theorem toZModPow_zpEquivPadicInt (n : ℕ) (X : Zp p) :
    PadicInt.toZModPow n (zpEquivPadicInt p X) = (projZ p n X : ZMod (p ^ n)) := by
  change (PadicInt.toZModPow n).comp (PadicInt.lift (cohProj_compat p)) (ringEquivCoh p X) = _
  rw [PadicInt.lift_spec]
  rfl

end Padic

end TDLean.Spectral.PadicIntegers
