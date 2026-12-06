import TDLean.Millennium.HeckeC3TorsorRoots
import TDLean.Millennium.HeckeC3Unram

set_option linter.style.longLine false

/-!
# PairCong consolidation L0.1: the base ring `R = ℤ₍₂₎[i]`, hand-rolled and choice-free

`docs/paircong_consolidation.md` §4: the torsor algebra is built over the Gaussian fractions with
odd denominator. `OL` is the quotient of `Fr = {(z, d) : ℤ[i] × ℤ | d odd}` by
`(z, d) ~ (w, e) ⟺ e·z = d·w` (no Mathlib `Localization`, no `ℚ`).

* `OL.instCommRing`, `OL.instDecEq` (equality is decided on representatives);
* `OL.gi : ℤ[i] →+* OL`, `OL.iR` with `iR² = −1`;
* `OL.lift`: a ring map to any `S` with `j² = −1` and inverses of odd integers; `OL.toCxQ`, injective
  (`toCxQ_inj`);
* `OL.cR : OL →+* OL` (complex conjugation), `cR_cR`, `cR_iR`, **`conj_sub_two`**: `cR x = x + 2y`;
* `Mem1i x := ∃ y, x = (1 + iR)·y`; **`mem1i_iff`** (numerator `re + im` even), decidable
  (`instDecMem1i`);
* **`odd_isUnit`**: `x ∉ (1+i)R` ⟹ `x` is a unit; `dich`: `x ∈ (1+i)R` or `x − 1 ∈ (1+i)R`;
  `sq_sub_mem`: `x² − x ∈ (1+i)R`;
* `can2`, `can1i` (`2`, `1+i` cancellable), `nondeg` (`1 ∉ (1+i)R`), `two_mem` (`2 ∈ (1+i)R`).
-/

namespace TDLean.Millennium.HeckeC3OddLoc

open TDLean.Millennium.HeckeC3TorsorRoots (gi gI gi_apply gi_inj)

/-! ## 1. Gaussian integers: conjugation, parity -/

/-- complex conjugation on `ℤ[i]` -/
def gconj (z : GaussianInt) : GaussianInt := ⟨z.re, -z.im⟩

theorem gconj_add (z w : GaussianInt) : gconj (z + w) = gconj z + gconj w :=
  Zsqrtd.ext (by simp only [gconj, Zsqrtd.re_add]) (by simp only [gconj, Zsqrtd.im_add]; ring)

theorem gconj_mul (z w : GaussianInt) : gconj (z * w) = gconj z * gconj w :=
  Zsqrtd.ext (by simp only [gconj, Zsqrtd.re_mul]; ring) (by simp only [gconj, Zsqrtd.im_mul]; ring)

theorem gconj_neg (z : GaussianInt) : gconj (-z) = -gconj z :=
  Zsqrtd.ext (by simp only [gconj, Zsqrtd.re_neg]) (by simp only [gconj, Zsqrtd.im_neg])

theorem gconj_int (d : ℤ) : gconj (d : GaussianInt) = d :=
  Zsqrtd.ext (by simp only [gconj, Zsqrtd.re_intCast])
    (by simp only [gconj, Zsqrtd.im_intCast, neg_zero])

theorem gconj_one : gconj 1 = 1 :=
  Zsqrtd.ext (by simp only [gconj, Zsqrtd.re_one]) (by simp only [gconj, Zsqrtd.im_one, neg_zero])

theorem gconj_gconj (z : GaussianInt) : gconj (gconj z) = z :=
  Zsqrtd.ext rfl (by simp only [gconj, neg_neg])

theorem gconj_gI : gconj gI = -gI :=
  Zsqrtd.ext (by simp only [gconj, gI, Zsqrtd.re_neg, neg_zero]) (by simp only [gconj, gI, Zsqrtd.im_neg])

/-- the norm `re² + im²` -/
def gnorm (z : GaussianInt) : ℤ := z.re * z.re + z.im * z.im

theorem mul_gconj (z : GaussianInt) : z * gconj z = (gnorm z : GaussianInt) :=
  Zsqrtd.ext (by simp only [gconj, gnorm, Zsqrtd.re_mul, Zsqrtd.re_intCast]; ring)
    (by simp only [gconj, gnorm, Zsqrtd.im_mul, Zsqrtd.im_intCast]; ring)

/-- the trace parity `re + im` -/
def par (z : GaussianInt) : ℤ := z.re + z.im

theorem par_int_mul (d : ℤ) (z : GaussianInt) : par ((d : GaussianInt) * z) = d * par z := by
  simp only [par, Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast]; ring

theorem par_1i_mul (w : GaussianInt) : par ((1 + gI) * w) = 2 * w.re := by
  simp only [par, gI, Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_add, Zsqrtd.im_add, Zsqrtd.re_one,
    Zsqrtd.im_one]; ring

theorem odd_mul {x y : ℤ} (hx : x % 2 = 1) (hy : y % 2 = 1) : (x * y) % 2 = 1 := by
  rw [Int.mul_emod, hx, hy]; decide

theorem odd_ne_zero {d : ℤ} (h : d % 2 = 1) : d ≠ 0 := fun h0 => by
  rw [h0] at h; exact absurd h (by decide)

/-- odd trace ⟹ odd norm -/
theorem odd_norm {z : GaussianInt} (h : par z % 2 = 1) : gnorm z % 2 = 1 := by
  have e : gnorm z = par z * par z - 2 * (z.re * z.im) := by simp only [gnorm, par]; ring
  have hs := odd_mul h h
  rw [e]
  generalize par z * par z = s at hs
  generalize z.re * z.im = m
  omega

theorem odd_mul_emod {d p : ℤ} (hd : d % 2 = 1) : (d * p) % 2 = p % 2 := by
  rw [Int.mul_emod, hd, one_mul, Int.emod_emod]

/-- cancellation of a nonzero integer in `ℤ[i]` -/
theorem int_cancel {d : ℤ} (hd : d ≠ 0) {X : GaussianInt} (h : (d : GaussianInt) * X = 0) : X = 0 := by
  have h1 := congrArg Zsqrtd.re h
  have h2 := congrArg Zsqrtd.im h
  simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast, Zsqrtd.re_zero,
    Zsqrtd.im_zero, zero_mul, mul_zero, add_zero] at h1 h2
  refine Zsqrtd.ext ?_ ?_
  · rcases Int.mul_eq_zero.mp h1 with h | h
    · exact absurd h hd
    · exact h
  · rcases Int.mul_eq_zero.mp h2 with h | h
    · exact absurd h hd
    · exact h

/-! ## 2. Fractions with odd denominator -/

/-- a fraction `num / den`, `den` odd -/
structure Fr where
  num : GaussianInt
  den : ℤ
  odd : den % 2 = 1

namespace Fr

/-- the fraction relation -/
def rel (a b : Fr) : Prop := (b.den : GaussianInt) * a.num = (a.den : GaussianInt) * b.num

theorem rel_trans {a b c : Fr} (h1 : rel a b) (h2 : rel b c) : rel a c := by
  unfold rel at *
  have h : (b.den : GaussianInt) * ((c.den : GaussianInt) * a.num - (a.den : GaussianInt) * c.num) = 0 := by
    linear_combination (c.den : GaussianInt) * h1 + (a.den : GaussianInt) * h2
  have := int_cancel (odd_ne_zero b.odd) h
  linear_combination this

instance setoid : Setoid Fr :=
  ⟨rel, ⟨fun _ => by unfold rel; ring, fun h => by unfold rel at *; linear_combination -h,
    rel_trans⟩⟩

def add (a b : Fr) : Fr :=
  ⟨(b.den : GaussianInt) * a.num + (a.den : GaussianInt) * b.num, a.den * b.den, odd_mul a.odd b.odd⟩
def mul (a b : Fr) : Fr := ⟨a.num * b.num, a.den * b.den, odd_mul a.odd b.odd⟩
def neg (a : Fr) : Fr := ⟨-a.num, a.den, a.odd⟩
def ofG (z : GaussianInt) : Fr := ⟨z, 1, by decide⟩

theorem add_resp {a a' b b' : Fr} (ha : rel a a') (hb : rel b b') : rel (add a b) (add a' b') := by
  unfold rel add at *
  simp only [Int.cast_mul]
  linear_combination ((b.den : GaussianInt) * b'.den) * ha + ((a.den : GaussianInt) * a'.den) * hb

theorem mul_resp {a a' b b' : Fr} (ha : rel a a') (hb : rel b b') : rel (mul a b) (mul a' b') := by
  unfold rel mul at *
  simp only [Int.cast_mul]
  linear_combination ((b'.den : GaussianInt) * b.num) * ha + ((a.den : GaussianInt) * a'.num) * hb

theorem neg_resp {a a' : Fr} (ha : rel a a') : rel (neg a) (neg a') := by
  unfold rel neg at *
  linear_combination -ha

end Fr

/-- **`R = ℤ₍₂₎[i]`** -/
def OL : Type := Quotient Fr.setoid

namespace OL

open Fr

/-- the class of a fraction -/
def mk (a : Fr) : OL := Quotient.mk Fr.setoid a

theorem sound {a b : Fr} (h : Fr.rel a b) : mk a = mk b := Quotient.sound h

theorem exact {a b : Fr} (h : mk a = mk b) : Fr.rel a b := Quotient.exact h

theorem ind {P : OL → Prop} (h : ∀ a, P (mk a)) : ∀ x, P x := Quotient.ind h

theorem exists_mk (x : OL) : ∃ a, mk a = x := Quotient.exists_rep x

instance : Zero OL := ⟨mk (ofG 0)⟩
instance : One OL := ⟨mk (ofG 1)⟩
instance : Add OL := ⟨Quotient.map₂ Fr.add fun _ _ ha _ _ hb => add_resp ha hb⟩
instance : Mul OL := ⟨Quotient.map₂ Fr.mul fun _ _ ha _ _ hb => mul_resp ha hb⟩
instance : Neg OL := ⟨Quotient.map Fr.neg fun _ _ ha => neg_resp ha⟩
instance : Sub OL := ⟨fun a b => a + -b⟩

theorem mk_add (a b : Fr) : mk a + mk b = mk (Fr.add a b) := rfl
theorem mk_mul (a b : Fr) : mk a * mk b = mk (Fr.mul a b) := rfl
theorem mk_neg (a : Fr) : -mk a = mk (Fr.neg a) := rfl
theorem mk_sub (a b : Fr) : mk a - mk b = mk (Fr.add a (Fr.neg b)) := rfl
theorem zero_def : (0 : OL) = mk (ofG 0) := rfl
theorem one_def : (1 : OL) = mk (ofG 1) := rfl

/-- `ℤ₍₂₎[i]` is a commutative ring. -/
instance instCommRing : CommRing OL where
  add_assoc := by
    refine ind fun a => ind fun b => ind fun c => ?_
    simp only [mk_add]; exact sound (by unfold rel Fr.add; simp only [Int.cast_mul]; ring)
  zero_add := by
    refine ind fun a => ?_
    simp only [zero_def, mk_add]; exact sound (by unfold rel Fr.add ofG; simp only [Int.cast_mul]; ring)
  add_zero := by
    refine ind fun a => ?_
    simp only [zero_def, mk_add]; exact sound (by unfold rel Fr.add ofG; simp only [Int.cast_mul]; ring)
  nsmul := nsmulRec
  add_comm := by
    refine ind fun a => ind fun b => ?_
    simp only [mk_add]; exact sound (by unfold rel Fr.add; simp only [Int.cast_mul]; ring)
  left_distrib := by
    refine ind fun a => ind fun b => ind fun c => ?_
    simp only [mk_add, mk_mul]
    exact sound (by unfold rel Fr.add Fr.mul; simp only [Int.cast_mul]; ring)
  right_distrib := by
    refine ind fun a => ind fun b => ind fun c => ?_
    simp only [mk_add, mk_mul]
    exact sound (by unfold rel Fr.add Fr.mul; simp only [Int.cast_mul]; ring)
  zero_mul := by
    refine ind fun a => ?_
    simp only [zero_def, mk_mul]; exact sound (by unfold rel Fr.mul ofG; simp only [Int.cast_mul]; ring)
  mul_zero := by
    refine ind fun a => ?_
    simp only [zero_def, mk_mul]; exact sound (by unfold rel Fr.mul ofG; simp only [Int.cast_mul]; ring)
  mul_assoc := by
    refine ind fun a => ind fun b => ind fun c => ?_
    simp only [mk_mul]; exact sound (by unfold rel Fr.mul; simp only [Int.cast_mul]; ring)
  one_mul := by
    refine ind fun a => ?_
    simp only [one_def, mk_mul]; exact sound (by unfold rel Fr.mul ofG; simp only [Int.cast_mul]; ring)
  mul_one := by
    refine ind fun a => ?_
    simp only [one_def, mk_mul]; exact sound (by unfold rel Fr.mul ofG; simp only [Int.cast_mul]; ring)
  zsmul := zsmulRec
  neg_add_cancel := by
    refine ind fun a => ?_
    change mk _ + mk _ = mk _
    simp only [mk_add]; exact sound (by unfold rel Fr.add Fr.neg ofG; simp only [Int.cast_mul]; ring)
  mul_comm := by
    refine ind fun a => ind fun b => ?_
    simp only [mk_mul]; exact sound (by unfold rel Fr.mul; simp only [Int.cast_mul]; ring)

/-- decidable equality, on representatives -/
instance instDecEq : DecidableEq OL := fun x y =>
  Quotient.recOnSubsingleton₂ x y fun a b =>
    decidable_of_iff ((b.den : GaussianInt) * a.num = (a.den : GaussianInt) * b.num)
      ⟨fun h => Quotient.sound h, fun h => Quotient.exact h⟩

/-! ## 3. `ℤ[i] → R`, `i`, and maps out of `R` -/

/-- the inclusion `ℤ[i] → ℤ₍₂₎[i]` -/
def gi : GaussianInt →+* OL where
  toFun z := mk (ofG z)
  map_one' := rfl
  map_mul' z w := sound (by unfold rel Fr.mul ofG; simp only [Int.cast_mul]; ring)
  map_zero' := rfl
  map_add' z w := sound (by unfold rel Fr.add ofG; simp only [Int.cast_mul]; ring)

theorem gi_apply (z : GaussianInt) : gi z = mk (ofG z) := rfl

/-- `i ∈ R` -/
def iR : OL := gi gI

theorem gI_sq : gI * gI = -1 :=
  Zsqrtd.ext (by simp only [gI, Zsqrtd.re_mul, Zsqrtd.re_neg, Zsqrtd.re_one]; ring)
    (by simp only [gI, Zsqrtd.im_mul, Zsqrtd.im_neg, Zsqrtd.im_one]; ring)

theorem iR_sq : iR * iR = -1 := by
  rw [iR, ← map_mul, gI_sq, ← map_one gi]
  exact (TDLean.Millennium.HeckeC3Unram.rh_neg gi 1)

theorem gi_den_mul (d : ℤ) (hd : d % 2 = 1) (z : GaussianInt) :
    gi (d : GaussianInt) * mk ⟨z, d, hd⟩ = gi z :=
  sound (by unfold rel Fr.mul ofG; simp only [Int.cast_mul, Int.cast_one]; ring)

section lift

variable {S : Type} [CommRing S] (j : S) (hj : j * j = -1) (inv : ℤ → S)
  (hinv : ∀ d : ℤ, d % 2 = 1 → (d : S) * inv d = 1)

include hinv in
theorem inv_mul {d e : ℤ} (hd : d % 2 = 1) (he : e % 2 = 1) : inv (d * e) = inv d * inv e := by
  have h1 := hinv d hd
  have h2 := hinv e he
  have h3 := hinv (d * e) (odd_mul hd he)
  rw [Int.cast_mul] at h3
  linear_combination (inv d * inv e) * h3 - inv (d * e) * (e : S) * inv e * h1 - inv (d * e) * h2

/-- the value of a fraction -/
def liftF (a : Fr) : S := TDLean.Millennium.HeckeC3TorsorRoots.gi j hj a.num * inv a.den

include hinv in
theorem liftF_resp {a b : Fr} (h : Fr.rel a b) : liftF j hj inv a = liftF j hj inv b := by
  unfold liftF
  have e := congrArg (TDLean.Millennium.HeckeC3TorsorRoots.gi j hj) h
  rw [map_mul, map_mul] at e
  have hc : ∀ d : ℤ, TDLean.Millennium.HeckeC3TorsorRoots.gi j hj (d : GaussianInt) = (d : S) := fun d => by
    rw [TDLean.Millennium.HeckeC3TorsorRoots.gi_apply, Zsqrtd.re_intCast, Zsqrtd.im_intCast, Int.cast_zero,
      zero_mul, add_zero]
  rw [hc, hc] at e
  have ha := hinv a.den a.odd
  have hb := hinv b.den b.odd
  linear_combination (inv a.den * inv b.den) * e
    - TDLean.Millennium.HeckeC3TorsorRoots.gi j hj a.num * inv a.den * hb
    + TDLean.Millennium.HeckeC3TorsorRoots.gi j hj b.num * inv b.den * ha

/-- **the ring map out of `R`** to any ring with `j² = −1` and inverses of odd integers -/
def lift : OL →+* S where
  toFun := Quotient.lift (liftF j hj inv) fun _ _ h => liftF_resp j hj inv hinv h
  map_one' := by
    change TDLean.Millennium.HeckeC3TorsorRoots.gi j hj 1 * inv 1 = 1
    have h := hinv 1 (by decide)
    rw [Int.cast_one, one_mul] at h
    rw [map_one, one_mul, h]
  map_mul' := by
    refine ind fun a => ind fun b => ?_
    change TDLean.Millennium.HeckeC3TorsorRoots.gi j hj (a.num * b.num) * inv (a.den * b.den)
      = (TDLean.Millennium.HeckeC3TorsorRoots.gi j hj a.num * inv a.den)
        * (TDLean.Millennium.HeckeC3TorsorRoots.gi j hj b.num * inv b.den)
    rw [map_mul, inv_mul inv hinv a.odd b.odd]; ring
  map_zero' := by
    change TDLean.Millennium.HeckeC3TorsorRoots.gi j hj 0 * inv 1 = 0
    rw [map_zero, zero_mul]
  map_add' := by
    refine ind fun a => ind fun b => ?_
    change TDLean.Millennium.HeckeC3TorsorRoots.gi j hj ((b.den : GaussianInt) * a.num + (a.den : GaussianInt) * b.num)
        * inv (a.den * b.den)
      = (TDLean.Millennium.HeckeC3TorsorRoots.gi j hj a.num * inv a.den)
        + (TDLean.Millennium.HeckeC3TorsorRoots.gi j hj b.num * inv b.den)
    have hc : ∀ d : ℤ, TDLean.Millennium.HeckeC3TorsorRoots.gi j hj (d : GaussianInt) = (d : S) := fun d => by
      rw [TDLean.Millennium.HeckeC3TorsorRoots.gi_apply, Zsqrtd.re_intCast, Zsqrtd.im_intCast, Int.cast_zero,
        zero_mul, add_zero]
    rw [map_add, map_mul, map_mul, hc, hc, inv_mul inv hinv a.odd b.odd]
    have ha := hinv a.den a.odd
    have hb := hinv b.den b.odd
    linear_combination (TDLean.Millennium.HeckeC3TorsorRoots.gi j hj a.num * inv a.den) * hb
      + (TDLean.Millennium.HeckeC3TorsorRoots.gi j hj b.num * inv b.den) * ha

theorem lift_mk (a : Fr) : lift j hj inv hinv (mk a) = liftF j hj inv a := rfl

theorem lift_gi (z : GaussianInt) :
    lift j hj inv hinv (gi z) = TDLean.Millennium.HeckeC3TorsorRoots.gi j hj z := by
  change TDLean.Millennium.HeckeC3TorsorRoots.gi j hj z * inv 1 = _
  have h := hinv 1 (by decide)
  rw [Int.cast_one, one_mul] at h
  rw [h, mul_one]

theorem lift_iR : lift j hj inv hinv iR = j := by
  rw [iR, lift_gi, TDLean.Millennium.HeckeC3TorsorRoots.gi_I]

end lift

/-- **`R → CxQ`** -/
def toCxQ : OL →+* TDLean.Constructive.CxQ :=
  lift TDLean.Constructive.CxQ.i TDLean.Constructive.CxQ.i_sq TDLean.Constructive.CxQ.invInt
    fun _ hd => TDLean.Constructive.CxQ.intCast_mul_invInt (odd_ne_zero hd)

theorem toCxQ_iR : toCxQ iR = TDLean.Constructive.CxQ.i := lift_iR _ _ _ _

/-- **`R → CxQ` is injective** (trivial kernel). -/
theorem toCxQ_inj : ∀ x : OL, toCxQ x = 0 → x = 0 := by
  refine ind fun a h => ?_
  change TDLean.Millennium.HeckeC3TorsorRoots.gi _ _ a.num * TDLean.Constructive.CxQ.invInt a.den = 0 at h
  have hd := TDLean.Constructive.CxQ.intCast_mul_invInt (odd_ne_zero a.odd)
  have h0 : TDLean.Millennium.HeckeC3TorsorRoots.gi TDLean.Constructive.CxQ.i TDLean.Constructive.CxQ.i_sq a.num = 0 := by
    linear_combination (a.den : TDLean.Constructive.CxQ) * h
      - TDLean.Millennium.HeckeC3TorsorRoots.gi TDLean.Constructive.CxQ.i TDLean.Constructive.CxQ.i_sq a.num * hd
  have hz := TDLean.Millennium.HeckeC3TorsorRoots.gi_inj a.num h0
  exact sound (by unfold rel ofG; rw [hz]; ring)

/-! ## 4. Conjugation -/

def cjF (a : Fr) : Fr := ⟨gconj a.num, a.den, a.odd⟩

theorem cjF_resp {a b : Fr} (h : Fr.rel a b) : Fr.rel (cjF a) (cjF b) := by
  unfold Fr.rel cjF at *
  have e := congrArg gconj h
  rw [gconj_mul, gconj_mul, gconj_int, gconj_int] at e
  exact e

/-- **complex conjugation on `R`** -/
def cR : OL →+* OL where
  toFun := Quotient.map cjF fun _ _ h => cjF_resp h
  map_one' := sound (by unfold rel cjF ofG; rw [gconj_one])
  map_mul' := by
    refine ind fun a => ind fun b => ?_
    exact sound (by unfold rel cjF Fr.mul; rw [gconj_mul])
  map_zero' := sound (by unfold rel cjF ofG; simp only [gconj, Zsqrtd.re_zero, Zsqrtd.im_zero, neg_zero]; rfl)
  map_add' := by
    refine ind fun a => ind fun b => ?_
    exact sound (by unfold rel cjF Fr.add; rw [gconj_add, gconj_mul, gconj_mul, gconj_int, gconj_int])

theorem cR_mk (a : Fr) : cR (mk a) = mk (cjF a) := rfl

theorem cR_cR (x : OL) : cR (cR x) = x := by
  obtain ⟨a, rfl⟩ := exists_mk x
  rw [cR_mk, cR_mk]
  exact sound (by unfold rel cjF; rw [gconj_gconj])

theorem cR_gi (z : GaussianInt) : cR (gi z) = gi (gconj z) := rfl

theorem cR_iR : cR iR = -iR := by
  rw [iR, cR_gi, gconj_gI]
  exact TDLean.Millennium.HeckeC3Unram.rh_neg gi gI

theorem two_def : (2 : OL) = gi 2 := by rw [map_ofNat]

/-- **conjugation is `≡ id (mod 2)`** -/
theorem conj_sub_two (x : OL) : ∃ y, cR x = x + 2 * y := by
  obtain ⟨a, rfl⟩ := exists_mk x
  refine ⟨mk ⟨⟨0, -a.num.im⟩, a.den, a.odd⟩, ?_⟩
  rw [cR_mk, two_def, gi_apply, mk_mul, mk_add]
  refine sound ?_
  unfold rel cjF Fr.add Fr.mul ofG
  simp only [Int.cast_mul, Int.cast_one]
  have e : gconj a.num = a.num + 2 * ⟨0, -a.num.im⟩ :=
    Zsqrtd.ext (by simp only [gconj, Zsqrtd.re_add, Zsqrtd.re_mul, Zsqrtd.re_ofNat, Zsqrtd.im_ofNat]; ring)
      (by simp only [gconj, Zsqrtd.im_add, Zsqrtd.im_mul, Zsqrtd.re_ofNat, Zsqrtd.im_ofNat]; ring)
  rw [e]; ring

/-! ## 5. The ideal `(1+i)R` -/

/-- `x ∈ (1+i)R` -/
def Mem1i (x : OL) : Prop := ∃ y, x = (1 + iR) * y

theorem one_add_iR : (1 + iR : OL) = gi (1 + gI) := by rw [map_add, map_one]; rfl

theorem mem1i_iff (a : Fr) : Mem1i (mk a) ↔ par a.num % 2 = 0 := by
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨b, rfl⟩ := exists_mk y
    have hb := hy
    rw [one_add_iR, gi_apply, mk_mul] at hb
    have h := congrArg par (exact hb)
    unfold Fr.mul ofG at h
    simp only [one_mul] at h
    rw [par_int_mul, par_int_mul, par_1i_mul,
      show a.den * (2 * b.num.re) = 2 * (a.den * b.num.re) by ring] at h
    have h2 := odd_mul_emod (p := par a.num) b.odd
    rw [h] at h2
    rw [← h2]
    generalize a.den * b.num.re = m
    omega
  · intro h
    have hq : a.num.re + a.num.im = 2 * ((a.num.re + a.num.im) / 2) := by unfold par at h; omega
    refine ⟨mk ⟨⟨(a.num.re + a.num.im) / 2, (a.num.re + a.num.im) / 2 - a.num.re⟩, a.den, a.odd⟩, ?_⟩
    rw [one_add_iR, gi_apply, mk_mul]
    refine sound ?_
    unfold rel Fr.mul ofG
    simp only [one_mul]
    congr 1
    refine Zsqrtd.ext ?_ ?_
    · simp only [gI, Zsqrtd.re_mul, Zsqrtd.re_add, Zsqrtd.im_add, Zsqrtd.re_one, Zsqrtd.im_one]
      generalize (a.num.re + a.num.im) / 2 = q at hq ⊢
      omega
    · simp only [gI, Zsqrtd.im_mul, Zsqrtd.re_add, Zsqrtd.im_add, Zsqrtd.re_one, Zsqrtd.im_one]
      generalize (a.num.re + a.num.im) / 2 = q at hq ⊢
      omega

/-- **`(1+i)`-divisibility is decidable** -/
instance instDecMem1i (x : OL) : Decidable (Mem1i x) :=
  Quotient.recOnSubsingleton (motive := fun x => Decidable (Mem1i x)) x fun a =>
    decidable_of_iff _ (mem1i_iff a).symm

/-- **odd ⟹ unit**: an element outside `(1+i)R` is invertible. -/
theorem odd_isUnit (x : OL) (h : ¬ Mem1i x) : ∃ y, x * y = 1 := by
  obtain ⟨a, rfl⟩ := exists_mk x
  have hp : par a.num % 2 = 1 := by
    rcases Int.emod_two_eq_zero_or_one (par a.num) with h0 | h1
    · exact absurd ((mem1i_iff a).2 h0) h
    · exact h1
  refine ⟨mk ⟨(a.den : GaussianInt) * gconj a.num, gnorm a.num, odd_norm hp⟩, ?_⟩
  rw [mk_mul, one_def]
  refine sound ?_
  unfold rel Fr.mul ofG
  simp only [Int.cast_mul, Int.cast_one, one_mul, mul_one]
  rw [← mul_gconj]; ring

theorem not_mem1i_one : ¬ Mem1i 1 := by
  rw [one_def, mem1i_iff]; decide

/-- **`1 ∉ (1+i)R`** -/
theorem nondeg (y : OL) : (1 + iR) * y ≠ 1 := fun h => not_mem1i_one ⟨y, h.symm⟩

/-- every element is `≡ 0` or `≡ 1 (mod 1+i)` -/
theorem dich (x : OL) : Mem1i x ∨ Mem1i (x - 1) := by
  obtain ⟨a, rfl⟩ := exists_mk x
  rcases Int.emod_two_eq_zero_or_one (par a.num) with h0 | h1
  · exact Or.inl ((mem1i_iff a).2 h0)
  · refine Or.inr ?_
    rw [one_def, mk_sub, mem1i_iff]
    unfold Fr.add Fr.neg ofG
    simp only [par, Zsqrtd.re_add, Zsqrtd.im_add, Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_intCast,
      Zsqrtd.im_intCast, Zsqrtd.re_neg, Zsqrtd.im_neg, Zsqrtd.re_one, Zsqrtd.im_one]
    have hd := a.odd
    unfold par at h1
    have e : 1 * a.num.re + -1 * 0 * a.num.im + (a.den * -1 + -1 * 0 * -0)
        + (1 * a.num.im + 0 * a.num.re + (a.den * -0 + 0 * -1)) = a.num.re + a.num.im - a.den := by ring
    rw [e]
    generalize a.num.re + a.num.im = s at h1
    omega

/-- **`x² ≡ x (mod 1+i)`** on `R` -/
theorem sq_sub_mem (x : OL) : ∃ y, x * x - x = (1 + iR) * y := by
  rcases dich x with ⟨y, hy⟩ | ⟨y, hy⟩
  · exact ⟨y * x - y, by rw [hy]; ring⟩
  · exact ⟨x * y, by linear_combination x * hy⟩

theorem two_mem : (2 : OL) = (1 + iR) * (1 - iR) := by linear_combination iR_sq

/-- `2` is cancellable in `R` -/
theorem can2 (x : OL) (h : 2 * x = 0) : x = 0 := by
  obtain ⟨a, rfl⟩ := exists_mk x
  rw [two_def, gi_apply, mk_mul, zero_def] at h
  have h' := exact h
  unfold rel Fr.mul ofG at h'
  simp only [Int.cast_one, one_mul, mul_zero] at h'
  have h2 : ((2 : ℤ) : GaussianInt) * a.num = 0 := by rw [Int.cast_ofNat]; exact h'
  have hz := int_cancel (by decide) h2
  exact sound (by unfold rel ofG; rw [hz]; ring)

/-- `1+i` is cancellable in `R` -/
theorem can1i (x : OL) (h : (1 + iR) * x = 0) : x = 0 :=
  can2 x (by rw [two_mem]; linear_combination (1 - iR) * h)

end OL

end TDLean.Millennium.HeckeC3OddLoc

/-! ## Axiom guards -/
open TDLean.Millennium.HeckeC3OddLoc

/-- info: 'TDLean.Millennium.HeckeC3OddLoc.OL.instCommRing' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OL.instCommRing

/-- info: 'TDLean.Millennium.HeckeC3OddLoc.OL.instDecEq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OL.instDecEq

/-- info: 'TDLean.Millennium.HeckeC3OddLoc.OL.lift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OL.lift

/-- info: 'TDLean.Millennium.HeckeC3OddLoc.OL.toCxQ_inj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OL.toCxQ_inj

/-- info: 'TDLean.Millennium.HeckeC3OddLoc.OL.cR_cR' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OL.cR_cR

/-- info: 'TDLean.Millennium.HeckeC3OddLoc.OL.cR_iR' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OL.cR_iR

/-- info: 'TDLean.Millennium.HeckeC3OddLoc.OL.conj_sub_two' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OL.conj_sub_two

/-- info: 'TDLean.Millennium.HeckeC3OddLoc.OL.mem1i_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OL.mem1i_iff

/-- info: 'TDLean.Millennium.HeckeC3OddLoc.OL.instDecMem1i' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OL.instDecMem1i

/-- info: 'TDLean.Millennium.HeckeC3OddLoc.OL.odd_isUnit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OL.odd_isUnit

/-- info: 'TDLean.Millennium.HeckeC3OddLoc.OL.nondeg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OL.nondeg

/-- info: 'TDLean.Millennium.HeckeC3OddLoc.OL.sq_sub_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OL.sq_sub_mem

/-- info: 'TDLean.Millennium.HeckeC3OddLoc.OL.can1i' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OL.can1i
