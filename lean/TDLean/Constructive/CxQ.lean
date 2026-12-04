import TDLean.Constructive.Complex
import TDLean.Millennium.LocalNakayama

/-!
# `CxQ`: the constructive complex numbers modulo equality, as a commutative ring (piece V1)

Piece **V1** of `docs/v_scoping.md` (§1, §3, table §4). `Cx` (pairs of Bishop reals) carries a
setoid `Cx.Eqv` (both parts equal) and the commutative-ring laws up to it
(`TDLean.Constructive.Complex`). Here:

* **`CxQ := Quotient cxSetoid`** with a mathlib **`CommRing CxQ`** instance. Every law is pushed
  down from the `Cx` laws by `Quotient.inductionOn` and `Quotient.sound`; the casts `ℕ → CxQ`,
  `ℤ → CxQ` are the classes of the constant rationals, so `(n : CxQ)` unfolds definitionally.
* **`cxqGaussInv : GaussInvData CxQ`**: `i ↦ [Cx.I]` (`i² = −1` is `Cx.I_mul_I`), and the inverse
  of an integer `d` is the class of the rational constant `d / d²` (no real division needed:
  an integer's inverse is a rational); `inv_spec : d · (1/d) = 1` for odd (indeed nonzero) `d`.
* **Nontriviality**: `CxQ.one_ne_zero : (1 : CxQ) ≠ 0` (the readings of `1` and `0` differ by
  more than `2/(n+1)` at `n = 3`), and a `Nontrivial CxQ` instance.
* **Reflection of zero** (`ℚ(i)` embeds without collapsing):
  - `CxQ.intCast_inj : (a : CxQ) = b → a = b`;
  - `CxQ.gauss_eq_zero : (a : CxQ) + b * i = 0 → a = 0 ∧ b = 0` (via real/imaginary parts);
  - `CxQ.ev_eq_zero : cxqGaussInv.ev g = 0 → g.re = 0 ∧ g.im = 0` for `g : G2`.
* **Transfer** `CxQ.mk_eq_mk : Cx.Eqv z w → mk z = mk w` (and `mk_add`/`mk_mul`/`mk_neg`, `rfl`),
  so analytic `Cx` identities can be pushed into the ring.

**Role (V4/V5).** `LocalNakayama.local_nakayama` concludes `(1 : A) = 0` for any
`A` with `GaussInvData A`; with `A := CxQ`, `D := cxqGaussInv` this is now a contradiction:
`CxQ.local_nakayama_false` (and `CxQ.local_nakayama_of_action_false`). This is the last step of the
`16 ∣ S_p` argument of `docs/v_scoping.md` §3 once V3/V5 supply the span and the row identities.

Choice-free: the instance and every theorem depend on `[propext, Quot.sound]` or less (guards at
the end). No mathlib `Field`, `CharZero`, `Finset.sum`, `linarith` or non-`only` `simp`.
-/

namespace TDLean.Constructive

open Q
open TDLean.Millennium.LocalNakayama

/-! ## 1. The setoid and the quotient -/

/-- Pointwise equality of complex numbers, as a setoid. -/
instance cxSetoid : Setoid Cx := ⟨Cx.Eqv, ⟨Cx.eqv_refl, Cx.eqv_symm, Cx.eqv_trans⟩⟩

/-- **The constructive complex numbers modulo equality.** -/
def CxQ : Type := Quotient cxSetoid

namespace CxQ

/-- The class of a complex number. -/
def mk (z : Cx) : CxQ := Quotient.mk cxSetoid z

/-- **Transfer**: an equation in `Cx` (up to `≈`) holds in `CxQ`. -/
theorem mk_eq_mk {z w : Cx} (h : Cx.Eqv z w) : mk z = mk w := Quotient.sound h

/-- Equality in `CxQ` reflects to `Cx.Eqv`. -/
theorem eqv_of_mk_eq {z w : Cx} (h : mk z = mk w) : Cx.Eqv z w := Quotient.exact h

/-- The constant complex number with rational real part `q`. -/
def cq (q : Q) : Cx := Cx.ofR (R.ofQ q)

instance : Zero CxQ := ⟨mk (cq 0)⟩
instance : One CxQ := ⟨mk (cq 1)⟩
instance : Add CxQ := ⟨Quotient.map₂ (· + ·) (fun _ _ h₁ _ _ h₂ => Cx.add_respects h₁ h₂)⟩
instance : Neg CxQ := ⟨Quotient.map (fun z => -z) (fun _ _ h => Cx.neg_respects h)⟩
instance : Mul CxQ := ⟨Quotient.map₂ (· * ·) (fun _ _ h₁ _ _ h₂ => Cx.mul_respects h₁ h₂)⟩
instance : NatCast CxQ := ⟨fun n => mk (cq (ofInt n))⟩
instance : IntCast CxQ := ⟨fun n => mk (cq (ofInt n))⟩

theorem mk_add (z w : Cx) : mk z + mk w = mk (z + w) := rfl
theorem mk_mul (z w : Cx) : mk z * mk w = mk (z * w) := rfl
theorem mk_neg (z : Cx) : -mk z = mk (-z) := rfl
theorem zero_def : (0 : CxQ) = mk (cq 0) := rfl
theorem one_def : (1 : CxQ) = mk (cq 1) := rfl
theorem intCast_def (n : ℤ) : (n : CxQ) = mk (cq (ofInt n)) := rfl

/-! ## 2. The missing `Cx` laws -/

theorem cx_add_zero (z : Cx) : Cx.Eqv (z + cq 0) z :=
  ⟨RE.eqv [z.re] (e1 := .add (.var 0) (.const 0)) (e2 := .var 0) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den,
        show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; ring,
    RE.eqv [z.im] (e1 := .add (.var 0) (.const 0)) (e2 := .var 0) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den,
        show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; ring⟩

theorem cx_mul_zero (z : Cx) : Cx.Eqv (z * cq 0) (cq 0) :=
  ⟨RE.eqv [z.re, z.im] (e1 := Cx.reE (.var 0, .var 1) (.const 0, .const 0)) (e2 := .const 0)
      fun v => by
      simp only [Cx.reE, RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        mul_num, mul_den, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; ring,
    RE.eqv [z.re, z.im] (e1 := Cx.imE (.var 0, .var 1) (.const 0, .const 0)) (e2 := .const 0)
      fun v => by
      simp only [Cx.imE, RE.ev]; unfold Q.Eqv; simp only [add_num, add_den,
        mul_num, mul_den, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; ring⟩

/-- `ofQ p + ofQ q ≈ ofQ r` from a rational identity. -/
theorem ofQ_add_eqv {p q r : Q} (h : Q.Eqv (p + q) r) : R.Eqv (R.ofQ p + R.ofQ q) (R.ofQ r) :=
  RE.eqv [] (e1 := .add (.const p) (.const q)) (e2 := .const r) fun _ => h

/-- `−ofQ q ≈ ofQ r` from a rational identity. -/
theorem ofQ_neg_eqv {q r : Q} (h : Q.Eqv (-q) r) : R.Eqv (-R.ofQ q) (R.ofQ r) :=
  RE.eqv [] (e1 := .neg (.const q)) (e2 := .const r) fun _ => h

/-! ## 3. The commutative ring -/

instance instCommRing : CommRing CxQ where
  add_assoc a b c := Quotient.inductionOn₃ a b c fun x y z => Quotient.sound (Cx.add_assoc x y z)
  zero_add a := Quotient.inductionOn a fun x =>
    Quotient.sound (Cx.eqv_trans (Cx.add_comm _ _) (cx_add_zero x))
  add_zero a := Quotient.inductionOn a fun x => Quotient.sound (cx_add_zero x)
  add_comm a b := Quotient.inductionOn₂ a b fun x y => Quotient.sound (Cx.add_comm x y)
  neg_add_cancel a := Quotient.inductionOn a fun x =>
    Quotient.sound (Cx.eqv_trans (Cx.add_comm _ _) (Cx.add_neg x))
  mul_assoc a b c := Quotient.inductionOn₃ a b c fun x y z => Quotient.sound (Cx.mul_assoc x y z)
  one_mul a := Quotient.inductionOn a fun x =>
    Quotient.sound (Cx.eqv_trans (Cx.mul_comm _ _) (Cx.mul_one x))
  mul_one a := Quotient.inductionOn a fun x => Quotient.sound (Cx.mul_one x)
  zero_mul a := Quotient.inductionOn a fun x =>
    Quotient.sound (Cx.eqv_trans (Cx.mul_comm _ _) (cx_mul_zero x))
  mul_zero a := Quotient.inductionOn a fun x => Quotient.sound (cx_mul_zero x)
  left_distrib a b c := Quotient.inductionOn₃ a b c fun x y z => Quotient.sound (Cx.mul_add x y z)
  right_distrib a b c := Quotient.inductionOn₃ a b c fun x y z =>
    Quotient.sound (Cx.eqv_trans (Cx.mul_comm _ _) (Cx.eqv_trans (Cx.mul_add z x y)
      (Cx.add_respects (Cx.mul_comm _ _) (Cx.mul_comm _ _))))
  mul_comm a b := Quotient.inductionOn₂ a b fun x y => Quotient.sound (Cx.mul_comm x y)
  nsmul := nsmulRec
  zsmul := zsmulRec
  natCast_zero := Quotient.sound (Cx.eqv_refl _)
  natCast_succ n := Quotient.sound
    ⟨R.eqv_symm (ofQ_add_eqv (by
      unfold Q.Eqv; simp only [add_num, add_den, ofInt, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl]; push_cast; ring)),
      R.eqv_symm (ofQ_add_eqv (by decide))⟩
  intCast_ofNat n := Quotient.sound (Cx.eqv_refl _)
  intCast_negSucc n := Quotient.sound
    ⟨R.eqv_symm (ofQ_neg_eqv (by
      unfold Q.Eqv; simp only [neg_num, neg_den, ofInt, Int.negSucc_eq]; push_cast; ring)),
      R.eqv_symm (ofQ_neg_eqv (by decide))⟩

/-! ## 4. Nontriviality and reflection of zero -/

/-- Two integer constants equal as reals are equal. -/
theorem int_eq_of_ofQ_eqv {a b : ℤ} (h : R.Eqv (R.ofQ (ofInt a)) (R.ofQ (ofInt b))) : a = b := by
  have h2 := h 2
  unfold Q.Le at h2
  simp only [R.ofQ, Q.abs, ofInt, invSucc, add_num, add_den] at h2
  have hk : (a + -b).natAbs = 0 := by
    have : ((a * 1 + -b * 1).natAbs : ℤ) * 9 ≤ 6 := by
      have e : (((1 : ℕ) * 1 : ℕ) : ℤ) = 1 := rfl
      simpa only [e] using h2
    rw [show a * 1 + -b * 1 = a + -b by ring] at this
    generalize (a + -b).natAbs = k at this ⊢
    omega
  have := Int.natAbs_eq_zero.mp hk
  omega

/-- **`1 ≠ 0` in `CxQ`.** -/
theorem one_ne_zero' : (1 : CxQ) ≠ 0 := fun h => by
  have h1 := int_eq_of_ofQ_eqv (a := 1) (b := 0) (eqv_of_mk_eq h).1
  exact absurd h1 (by decide)

instance : Nontrivial CxQ := ⟨⟨1, 0, one_ne_zero'⟩⟩

/-- **The integers embed**: `(a : CxQ) = b → a = b`. -/
theorem intCast_inj {a b : ℤ} (h : (a : CxQ) = b) : a = b :=
  int_eq_of_ofQ_eqv (eqv_of_mk_eq h).1

/-! ## 5. `GaussInvData CxQ` -/

/-- `1/d` as the rational `d / d²` (any value at `d = 0`). -/
def qinv (d : ℤ) : Q := ⟨d, (d.natAbs * d.natAbs - 1) + 1, Nat.succ_pos _⟩

theorem qinv_den {d : ℤ} (hd : d ≠ 0) : ((qinv d).den : ℤ) = d * d := by
  have h1 : 1 ≤ d.natAbs := by
    rcases Nat.eq_zero_or_pos d.natAbs with h | h
    · exact absurd (Int.natAbs_eq_zero.mp h) hd
    · exact h
  have h2 : 1 ≤ d.natAbs * d.natAbs := Nat.mul_le_mul h1 h1
  change (((d.natAbs * d.natAbs - 1) + 1 : ℕ) : ℤ) = d * d
  rw [Nat.sub_add_cancel h2, Int.natAbs_mul_self]

/-- The imaginary unit of `CxQ`. -/
def i : CxQ := mk Cx.I

theorem i_sq : i * i = -1 := Quotient.sound Cx.I_mul_I

/-- The inverse of an integer. -/
def invInt (d : ℤ) : CxQ := mk (cq (qinv d))

theorem intCast_mul_invInt {d : ℤ} (hd : d ≠ 0) : (d : CxQ) * invInt d = 1 := by
  have hden := qinv_den hd
  refine Quotient.sound ⟨?_, ?_⟩
  · exact RE.eqv [] (e1 := Cx.reE (.const (ofInt d), .const 0) (.const (qinv d), .const 0))
      (e2 := .const 1) fun _ => by
      simp only [Cx.reE, RE.ev]; unfold Q.Eqv
      simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den,
        show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl,
        show (ofInt d).num = d from rfl, show (ofInt d).den = 1 from rfl,
        show (qinv d).num = d from rfl]
      push_cast; rw [hden]; ring
  · exact RE.eqv [] (e1 := Cx.imE (.const (ofInt d), .const 0) (.const (qinv d), .const 0))
      (e2 := .const 0) fun _ => by
      simp only [Cx.imE, RE.ev]; unfold Q.Eqv
      simp only [add_num, add_den, mul_num, mul_den,
        show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (ofInt d).num = d from rfl, show (qinv d).num = d from rfl]
      ring

theorem ne_zero_of_odd {d : ℤ} (h : d % 2 = 1) : d ≠ 0 := fun h0 => by
  rw [h0] at h; exact absurd h (by decide)

end CxQ

/-- **`CxQ` as a `GaussInvData` ring**: `i = [Cx.I]`, `inv d = [d/d²]`. -/
def cxqGaussInv : GaussInvData CxQ where
  i := CxQ.i
  i_sq := CxQ.i_sq
  inv := CxQ.invInt
  inv_spec _ hd := CxQ.intCast_mul_invInt (CxQ.ne_zero_of_odd hd)

namespace CxQ

/-- **Reflection of zero on `ℤ[i]`**: `a + b i = 0` in `CxQ` forces `a = b = 0`. -/
theorem gauss_eq_zero {a b : ℤ} (h : (a : CxQ) + (b : CxQ) * i = 0) : a = 0 ∧ b = 0 := by
  have he := eqv_of_mk_eq h
  have hre : R.Eqv (R.ofQ (ofInt a)) (R.ofQ (ofInt 0)) :=
    R.eqv_trans (R.eqv_symm (RE.eqv [] (e1 := .add (.const (ofInt a))
      (Cx.reE (.const (ofInt b), .const 0) (.const 0, .const 1))) (e2 := .const (ofInt a))
      fun _ => by
        simp only [Cx.reE, RE.ev]; unfold Q.Eqv
        simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den,
          show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
          show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl,
          show (ofInt a).den = 1 from rfl, show (ofInt b).den = 1 from rfl]
        push_cast; ring)) he.1
  have him : R.Eqv (R.ofQ (ofInt b)) (R.ofQ (ofInt 0)) :=
    R.eqv_trans (R.eqv_symm (RE.eqv [] (e1 := .add (.const 0)
      (Cx.imE (.const (ofInt b), .const 0) (.const 0, .const 1))) (e2 := .const (ofInt b))
      fun _ => by
        simp only [Cx.imE, RE.ev]; unfold Q.Eqv
        simp only [add_num, add_den, mul_num, mul_den,
          show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
          show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl,
          show (ofInt b).den = 1 from rfl]
        push_cast; ring)) he.2
  exact ⟨int_eq_of_ofQ_eqv hre, int_eq_of_ofQ_eqv him⟩

/-- **Reflection of zero on `ℤ_(2)[i]`**: the evaluation `G2 → CxQ` vanishes only at `0`. -/
theorem ev_eq_zero {g : G2} (h : cxqGaussInv.ev g = 0) : g.re = 0 ∧ g.im = 0 := by
  have hd := cxqGaussInv.den_mul_ev g
  rw [h, mul_zero] at hd
  exact gauss_eq_zero hd.symm

/-- **V4 is contradictory in `CxQ`**: the hypotheses of `local_nakayama` cannot hold. -/
theorem local_nakayama_false {n : ℕ} (b : ℕ → CxQ) (a : ℕ → ℕ → G2) {τ : G2} (hτ : τ.InT)
    (hspan : ∃ c : ℕ → CxQ, (1 : CxQ) = fsum (fun k => c k * b k) n)
    (hrow : ∀ j, j < n → b j = cxqGaussInv.ev τ * fsum (fun k => cxqGaussInv.ev (a j k) * b k) n) :
    False :=
  one_ne_zero' (local_nakayama cxqGaussInv b a hτ hspan hrow)

/-- The action form (`r · b_j = Σ a_jk b_k`, `τ r = 1`) is contradictory in `CxQ`. -/
theorem local_nakayama_of_action_false {n : ℕ} (b : ℕ → CxQ) (a : ℕ → ℕ → G2) {τ : G2}
    (hτ : τ.InT) {r : CxQ} (hr : cxqGaussInv.ev τ * r = 1)
    (hspan : ∃ c : ℕ → CxQ, (1 : CxQ) = fsum (fun k => c k * b k) n)
    (hact : ∀ j, j < n → r * b j = fsum (fun k => cxqGaussInv.ev (a j k) * b k) n) : False :=
  one_ne_zero' (local_nakayama_of_action cxqGaussInv b a hτ hr hspan hact)

end CxQ

end TDLean.Constructive

/-- info: 'TDLean.Constructive.CxQ.instCommRing' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.CxQ.instCommRing
/-- info: 'TDLean.Constructive.CxQ.mk_eq_mk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.CxQ.mk_eq_mk
/-- info: 'TDLean.Constructive.CxQ.one_ne_zero'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.CxQ.one_ne_zero'
/-- info: 'TDLean.Constructive.CxQ.intCast_inj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.CxQ.intCast_inj
/-- info: 'TDLean.Constructive.cxqGaussInv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.cxqGaussInv
/-- info: 'TDLean.Constructive.CxQ.gauss_eq_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.CxQ.gauss_eq_zero
/-- info: 'TDLean.Constructive.CxQ.ev_eq_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.CxQ.ev_eq_zero
/-- info: 'TDLean.Constructive.CxQ.local_nakayama_false' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.CxQ.local_nakayama_false
/-- info: 'TDLean.Constructive.CxQ.local_nakayama_of_action_false' depends on axioms:
[propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.CxQ.local_nakayama_of_action_false
