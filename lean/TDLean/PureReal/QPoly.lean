/-
  TDLean.PureReal.QPoly -- **F3: polynomial identities with rational coefficients by normal forms, with no
  axioms at all** (fast identities for the Euler–Maclaurin algebra).

  `pring` decides an identity of rationals by clearing every denominator, so an identity in many rational
  variables of moderate degree (the real and imaginary parts of a complex identity) explodes. Here the
  variables stay atoms and only the coefficients are rationals:
  * `QP.QPoly`: lists of (exponent vector, rational coefficient), sorted, like terms merged, zero
    coefficients dropped (a coefficient is zero when its numerator is);
  * the normal form `QP.qnf : RE → QPoly` of an expression without `|·|`, **sound up to `Q.Eqv`**
    (`QP.evalP_qnf`);
  * **`QP.qcheck e₁ e₂`**: the normal form of `e₁ − e₂` is empty, a Boolean the kernel computes; it gives
    `e₁ = e₂` at every rational point (`QP.qcheck_sound`), hence for reals (`RE.eqvQ`) and, part by part,
    for complex numbers (`CE.eqvQ`), and with some variables declared real (`CE.eqvQR`, imaginary parts `0`:
    half the atoms, much smaller normal forms).

  Guards: `TDLean/Audit/PureRealWave30.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CTaylor

namespace TDLean.PureReal

open TDLean.Factor.Pure (Vec mul single)

namespace QP

/-! ### Monomials in `Q` -/

def qpow (a : Q) : Nat → Q
  | 0 => 1
  | k + 1 => qpow a k * a

theorem qpow_add (a : Q) (j : Nat) : ∀ k, Q.Eqv (qpow a (j + k)) (qpow a j * qpow a k)
  | 0 => show Q.Eqv (qpow a j) (qpow a j * 1) by generalize qpow a j = x; pring
  | k + 1 => by
    show Q.Eqv (qpow a (j + k) * a) (qpow a j * (qpow a k * a))
    refine Q.eqv_trans' (Q.mul_respects (qpow_add a j k) (Q.eqv_refl' a)) ?_
    generalize qpow a j = x; generalize qpow a k = y; pring

/-- `∏ σ(i+j)^{m j}`. -/
def qmono (σ : Nat → Q) : Nat → Vec → Q
  | _, [] => 1
  | i, a :: m => qpow (σ i) a * qmono σ (i + 1) m

theorem qmono_mul (σ : Nat → Q) : ∀ i (v w : Vec), Q.Eqv (qmono σ i (mul v w)) (qmono σ i v * qmono σ i w)
  | i, [], w => by show Q.Eqv (qmono σ i w) (1 * qmono σ i w); generalize qmono σ i w = x; pring
  | i, a :: v, [] => by show Q.Eqv (qmono σ i (a :: v)) (qmono σ i (a :: v) * 1); generalize qmono σ i (a :: v) = x; pring
  | i, a :: v, b :: w => by
    show Q.Eqv (qpow (σ i) (a + b) * qmono σ (i + 1) (mul v w))
      (qpow (σ i) a * qmono σ (i + 1) v * (qpow (σ i) b * qmono σ (i + 1) w))
    refine Q.eqv_trans' (Q.mul_respects (qpow_add (σ i) a b) (qmono_mul σ (i + 1) v w)) ?_
    generalize qpow (σ i) a = x; generalize qpow (σ i) b = y; generalize qmono σ (i + 1) v = z
    generalize qmono σ (i + 1) w = u; pring

theorem qmono_single (σ : Nat → Q) : ∀ i j, Q.Eqv (qmono σ j (single i 1)) (σ (j + i))
  | 0, j => by show Q.Eqv (1 * σ j * 1) (σ j); generalize σ j = x; pring
  | i + 1, j => by
    show Q.Eqv (1 * qmono σ (j + 1) (single i 1)) (σ (j + (i + 1)))
    have h := qmono_single σ i (j + 1)
    rw [Nat.succ_add, ← Nat.add_succ] at h
    refine Q.eqv_trans' ?_ h
    generalize qmono σ (j + 1) (single i 1) = x; pring

/-! ### Coefficients -/

/-- A rational is zero when its numerator is. -/
def qz (c : Q) : Bool := PR.isZero (PR.cn c.num)

theorem eqv_zero_of_qz {c : Q} (h : qz c = true) : Q.Eqv c 0 := by
  have z : Z.Eqv c.num 0 := Z.eqv_trans (Z.eqv_symm (PR.cn_eqv _)) (PR.eqv_zero_of_isZero h)
  show Z.Eqv (c.num * Z.ofNat 1) (0 * c.den)
  refine Z.eqv_trans (Z.mul_respects z (Z.eqv_refl _)) ?_
  generalize c.den = d; pring

/-! ### Polynomials with rational coefficients -/

abbrev QPoly := List (Vec × Q)

def evalP (σ : Nat → Q) : QPoly → Q
  | [] => 0
  | t :: P => t.2 * qmono σ 0 t.1 + evalP σ P

def ins (t : Vec × Q) : QPoly → QPoly
  | [] => [t]
  | s :: P =>
    match vbeq t.1 s.1 with
    | true =>
      match qz (t.2 + s.2) with
      | true => P
      | false => (s.1, t.2 + s.2) :: P
    | false =>
      match vlt t.1 s.1 with
      | true => t :: s :: P
      | false => s :: ins t P

theorem evalP_ins (σ : Nat → Q) (t : Vec × Q) :
    ∀ P : QPoly, Q.Eqv (evalP σ (ins t P)) (t.2 * qmono σ 0 t.1 + evalP σ P)
  | [] => Q.eqv_refl' _
  | s :: P => by
    show Q.Eqv (evalP σ (match vbeq t.1 s.1 with
      | true =>
        match qz (t.2 + s.2) with
        | true => P
        | false => (s.1, t.2 + s.2) :: P
      | false =>
        match vlt t.1 s.1 with
        | true => t :: s :: P
        | false => s :: ins t P)) _
    cases h : vbeq t.1 s.1 with
    | true =>
      have e := vbeq_eq h
      show Q.Eqv (evalP σ (match qz (t.2 + s.2) with
        | true => P
        | false => (s.1, t.2 + s.2) :: P)) (t.2 * qmono σ 0 t.1 + (s.2 * qmono σ 0 s.1 + evalP σ P))
      rw [e]
      cases hz : qz (t.2 + s.2) with
      | true =>
        have z := eqv_zero_of_qz hz
        show Q.Eqv (evalP σ P) (t.2 * qmono σ 0 s.1 + (s.2 * qmono σ 0 s.1 + evalP σ P))
        refine Q.eqv_symm' (Q.eqv_trans' (show Q.Eqv (t.2 * qmono σ 0 s.1 + (s.2 * qmono σ 0 s.1 + evalP σ P))
          ((t.2 + s.2) * qmono σ 0 s.1 + evalP σ P) by
            generalize t.2 = a; generalize s.2 = b; generalize qmono σ 0 s.1 = m; generalize evalP σ P = p; pring)
          (Q.eqv_trans' (Q.add_respects (Q.mul_respects z (Q.eqv_refl' _)) (Q.eqv_refl' _)) ?_))
        generalize qmono σ 0 s.1 = m; generalize evalP σ P = p; pring
      | false =>
        show Q.Eqv ((t.2 + s.2) * qmono σ 0 s.1 + evalP σ P) _
        generalize t.2 = a; generalize s.2 = b; generalize qmono σ 0 s.1 = m; generalize evalP σ P = p; pring
    | false =>
      show Q.Eqv (evalP σ (match vlt t.1 s.1 with
        | true => t :: s :: P
        | false => s :: ins t P)) _
      cases vlt t.1 s.1 with
      | true => exact Q.eqv_refl' _
      | false =>
        show Q.Eqv (s.2 * qmono σ 0 s.1 + evalP σ (ins t P))
          (t.2 * qmono σ 0 t.1 + (s.2 * qmono σ 0 s.1 + evalP σ P))
        refine Q.eqv_trans' (Q.add_respects (Q.eqv_refl' _) (evalP_ins σ t P)) ?_
        generalize t.2 * qmono σ 0 t.1 = a; generalize s.2 * qmono σ 0 s.1 = b; generalize evalP σ P = p; pring

/-- Insert, skipping a zero coefficient. -/
def insZ (t : Vec × Q) (P : QPoly) : QPoly :=
  match qz t.2 with
  | true => P
  | false => ins t P

theorem evalP_insZ (σ : Nat → Q) (t : Vec × Q) (P : QPoly) :
    Q.Eqv (evalP σ (insZ t P)) (t.2 * qmono σ 0 t.1 + evalP σ P) := by
  unfold insZ
  cases hz : qz t.2 with
  | true =>
    have z := eqv_zero_of_qz hz
    show Q.Eqv (evalP σ P) _
    refine Q.eqv_trans' ?_ (Q.add_respects (Q.mul_respects (Q.eqv_symm' z) (Q.eqv_refl' _)) (Q.eqv_refl' (evalP σ P)))
    generalize qmono σ 0 t.1 = m; generalize evalP σ P = p; pring
  | false => exact evalP_ins σ _ P

def padd : QPoly → QPoly → QPoly
  | [], P' => P'
  | t :: P, P' => insZ t (padd P P')

theorem evalP_padd (σ : Nat → Q) : ∀ P P' : QPoly, Q.Eqv (evalP σ (padd P P')) (evalP σ P + evalP σ P')
  | [], P' => by show Q.Eqv (evalP σ P') (0 + evalP σ P'); generalize evalP σ P' = p; pring
  | t :: P, P' => by
    show Q.Eqv (evalP σ (insZ t (padd P P'))) (t.2 * qmono σ 0 t.1 + evalP σ P + evalP σ P')
    refine Q.eqv_trans' (evalP_insZ σ t _) (Q.eqv_trans' (Q.add_respects (Q.eqv_refl' _) (evalP_padd σ P P')) ?_)
    generalize t.2 * qmono σ 0 t.1 = a; generalize evalP σ P = p; generalize evalP σ P' = q; pring

def pneg : QPoly → QPoly
  | [] => []
  | t :: P => (t.1, -t.2) :: pneg P

theorem evalP_pneg (σ : Nat → Q) : ∀ P : QPoly, Q.Eqv (evalP σ (pneg P)) (-evalP σ P)
  | [] => by show Q.Eqv 0 (-0); pring
  | t :: P => by
    show Q.Eqv (-t.2 * qmono σ 0 t.1 + evalP σ (pneg P)) (-(t.2 * qmono σ 0 t.1 + evalP σ P))
    refine Q.eqv_trans' (Q.add_respects (Q.eqv_refl' _) (evalP_pneg σ P)) ?_
    generalize t.2 = a; generalize qmono σ 0 t.1 = m; generalize evalP σ P = p; pring

def pmulT (t : Vec × Q) : QPoly → QPoly
  | [] => []
  | s :: P => insZ (mul t.1 s.1, t.2 * s.2) (pmulT t P)

theorem evalP_pmulT (σ : Nat → Q) (t : Vec × Q) :
    ∀ P : QPoly, Q.Eqv (evalP σ (pmulT t P)) (t.2 * qmono σ 0 t.1 * evalP σ P)
  | [] => by show Q.Eqv 0 (t.2 * qmono σ 0 t.1 * 0); generalize t.2 = a; generalize qmono σ 0 t.1 = m; pring
  | s :: P => by
    show Q.Eqv (evalP σ (insZ (mul t.1 s.1, t.2 * s.2) (pmulT t P)))
      (t.2 * qmono σ 0 t.1 * (s.2 * qmono σ 0 s.1 + evalP σ P))
    refine Q.eqv_trans' (evalP_insZ σ _ _) ?_
    show Q.Eqv (t.2 * s.2 * qmono σ 0 (mul t.1 s.1) + evalP σ (pmulT t P)) _
    refine Q.eqv_trans' (Q.add_respects (Q.mul_respects (Q.eqv_refl' _) (qmono_mul σ 0 t.1 s.1))
      (evalP_pmulT σ t P)) ?_
    generalize t.2 = a; generalize s.2 = b; generalize qmono σ 0 t.1 = m; generalize qmono σ 0 s.1 = m'
    generalize evalP σ P = p; pring

def pmul : QPoly → QPoly → QPoly
  | [], _ => []
  | t :: P, P' => padd (pmulT t P') (pmul P P')

theorem evalP_pmul (σ : Nat → Q) : ∀ P P' : QPoly, Q.Eqv (evalP σ (pmul P P')) (evalP σ P * evalP σ P')
  | [], P' => by show Q.Eqv 0 (0 * evalP σ P'); generalize evalP σ P' = p; pring
  | t :: P, P' => by
    show Q.Eqv (evalP σ (padd (pmulT t P') (pmul P P'))) ((t.2 * qmono σ 0 t.1 + evalP σ P) * evalP σ P')
    refine Q.eqv_trans' (evalP_padd σ _ _) (Q.eqv_trans' (Q.add_respects (evalP_pmulT σ t P') (evalP_pmul σ P P')) ?_)
    generalize t.2 * qmono σ 0 t.1 = a; generalize evalP σ P = p; generalize evalP σ P' = q; pring

/-! ### The normal form of an expression -/

/-- No absolute values. -/
def noAbs : RE → Bool
  | .var _ => true
  | .const _ => true
  | .add a b => noAbs a && noAbs b
  | .neg a => noAbs a
  | .mul a b => noAbs a && noAbs b
  | .abs _ => false

/-- **The normal form** (an absolute value gives the empty polynomial; excluded by `noAbs`). -/
def qnf : RE → QPoly
  | .var i => [(single i 1, 1)]
  | .const q => insZ ([], q) []
  | .add a b => padd (qnf a) (qnf b)
  | .neg a => pneg (qnf a)
  | .mul a b => pmul (qnf a) (qnf b)
  | .abs _ => []

/-- **Soundness.** -/
theorem evalP_qnf (σ : Nat → Q) : ∀ e : RE, noAbs e = true → Q.Eqv (evalP σ (qnf e)) (e.ev σ)
  | .var i, _ => by
    show Q.Eqv (1 * qmono σ 0 (single i 1) + 0) (σ i)
    have h := qmono_single σ i 0
    rw [Nat.zero_add] at h
    refine Q.eqv_trans' ?_ h
    generalize qmono σ 0 (single i 1) = m; pring
  | .const q, _ => by
    refine Q.eqv_trans' (evalP_insZ σ _ _) ?_
    show Q.Eqv (q * 1 + 0) q
    generalize q = a; pring
  | .add a b, h => Q.eqv_trans' (evalP_padd σ _ _)
      (Q.add_respects (evalP_qnf σ a (and_true_left h)) (evalP_qnf σ b (and_true_right h)))
  | .neg a, h => Q.eqv_trans' (evalP_pneg σ _) (Q.neg_respects (evalP_qnf σ a h))
  | .mul a b, h => Q.eqv_trans' (evalP_pmul σ _ _)
      (Q.mul_respects (evalP_qnf σ a (and_true_left h)) (evalP_qnf σ b (and_true_right h)))
  | .abs _, h => Bool.noConfusion h

def isNil : QPoly → Bool
  | [] => true
  | _ :: _ => false

/-- **The check**: both sides free of `|·|` and the normal form of the difference empty. -/
def qcheck (e1 e2 : RE) : Bool := noAbs e1 && noAbs e2 && isNil (qnf (.add e1 (.neg e2)))

theorem qcheck_sound {e1 e2 : RE} (h : qcheck e1 e2 = true) (σ : Nat → Q) : Q.Eqv (e1.ev σ) (e2.ev σ) := by
  have h1 := and_true_left h
  have hn : isNil (qnf (.add e1 (.neg e2))) = true := and_true_right h
  have s := evalP_qnf σ (.add e1 (.neg e2)) (show (noAbs e1 && noAbs e2) = true from h1)
  have z : Q.Eqv (evalP σ (qnf (.add e1 (.neg e2)))) 0 := by
    revert hn; cases qnf (.add e1 (.neg e2)) with
    | nil => intro _; exact Q.eqv_refl' _
    | cons _ _ => intro hn; exact Bool.noConfusion hn
  have d : Q.Eqv (e1.ev σ + -e2.ev σ) 0 := Q.eqv_trans' (Q.eqv_symm' s) z
  refine Q.eqv_trans' ?_ (Q.eqv_trans' (Q.add_respects d (Q.eqv_refl' (e2.ev σ))) ?_)
  · generalize e1.ev σ = a; generalize e2.ev σ = b; pring
  · generalize e2.ev σ = b; pring

end QP

/-- **Real identities by normal forms.** -/
theorem RE.eqvQ (l : List R) {e1 e2 : RE} (h : QP.qcheck e1 e2 = true) :
    R.Eqv (e1.toR (RE.env l)) (e2.toR (RE.env l)) :=
  RE.eqv l fun v => QP.qcheck_sound h v

/-- **Complex identities by normal forms**, part by part. -/
theorem CE.eqvQ (l : List C) {e1 e2 : CE} (hre : QP.qcheck (CE.reE e1) (CE.reE e2) = true)
    (him : QP.qcheck (CE.imE e1) (CE.imE e2) = true) : C.Eqv (e1.toC l) (e2.toC l) :=
  CE.eqv l (fun v => QP.qcheck_sound hre v) (fun v => QP.qcheck_sound him v)

/-! ### Real variables among complex ones -/

namespace QP

def memb : List Nat → Nat → Bool
  | [], _ => false
  | z :: zs, k => Nat.beq z k || memb zs k

/-- The parts, with the variables listed in `rs` real (imaginary part `0`). -/
def partsR (rs : List Nat) : CE → RE × RE
  | .var i => match memb rs i with
    | true => (.var (2 * i), .const 0)
    | false => (.var (2 * i), .var (2 * i + 1))
  | .ofQ q => (.const q, .const 0)
  | .I => (.const 0, .const 1)
  | .add a b => (.add (partsR rs a).1 (partsR rs b).1, .add (partsR rs a).2 (partsR rs b).2)
  | .neg a => (.neg (partsR rs a).1, .neg (partsR rs a).2)
  | .mul a b => (.add (.mul (partsR rs a).1 (partsR rs b).1) (.neg (.mul (partsR rs a).2 (partsR rs b).2)),
      .add (.mul (partsR rs a).1 (partsR rs b).2) (.mul (partsR rs a).2 (partsR rs b).1))
  | .conj a => ((partsR rs a).1, .neg (partsR rs a).2)

theorem partsR_toR (l : List C) (rs : List Nat) (hr : ∀ i, memb rs i = true → R.Eqv (CE.get l i).im (R.ofQ 0)) :
    ∀ e : CE, R.Eqv (e.toC l).re ((partsR rs e).1.toR (RE.env (CE.flat l))) ∧
      R.Eqv (e.toC l).im ((partsR rs e).2.toR (RE.env (CE.flat l)))
  | .var i => by
    show R.Eqv (CE.get l i).re _ ∧ R.Eqv (CE.get l i).im _
    unfold partsR
    cases h : memb rs i with
    | true => exact ⟨(CE.env_flat_re l i) ▸ R.eqv_refl _, hr i h⟩
    | false => exact ⟨(CE.env_flat_re l i) ▸ R.eqv_refl _, (CE.env_flat_im l i) ▸ R.eqv_refl _⟩
  | .ofQ _ => ⟨R.eqv_refl _, R.eqv_refl _⟩
  | .I => ⟨R.eqv_refl _, R.eqv_refl _⟩
  | .add a b =>
    have ha := partsR_toR l rs hr a; have hb := partsR_toR l rs hr b
    ⟨R.add_respects ha.1 hb.1, R.add_respects ha.2 hb.2⟩
  | .neg a =>
    have ha := partsR_toR l rs hr a
    ⟨R.neg_respects ha.1, R.neg_respects ha.2⟩
  | .mul a b =>
    have ha := partsR_toR l rs hr a; have hb := partsR_toR l rs hr b
    ⟨R.add_respects (R.mul_respects ha.1 hb.1) (R.neg_respects (R.mul_respects ha.2 hb.2)),
     R.add_respects (R.mul_respects ha.1 hb.2) (R.mul_respects ha.2 hb.1)⟩
  | .conj a =>
    have ha := partsR_toR l rs hr a
    ⟨ha.1, R.neg_respects ha.2⟩

end QP

/-- **Complex identities by normal forms, with some variables real** (listed in `rs`). -/
theorem CE.eqvQR (l : List C) (rs : List Nat) (hr : ∀ i, QP.memb rs i = true → R.Eqv (CE.get l i).im (R.ofQ 0))
    {e1 e2 : CE} (hre : QP.qcheck (QP.partsR rs e1).1 (QP.partsR rs e2).1 = true)
    (him : QP.qcheck (QP.partsR rs e1).2 (QP.partsR rs e2).2 = true) : C.Eqv (e1.toC l) (e2.toC l) :=
  have h1 := QP.partsR_toR l rs hr e1
  have h2 := QP.partsR_toR l rs hr e2
  ⟨R.eqv_trans h1.1 (R.eqv_trans (RE.eqvQ (CE.flat l) hre) (R.eqv_symm h2.1)),
   R.eqv_trans h1.2 (R.eqv_trans (RE.eqvQ (CE.flat l) him) (R.eqv_symm h2.2))⟩

end TDLean.PureReal
