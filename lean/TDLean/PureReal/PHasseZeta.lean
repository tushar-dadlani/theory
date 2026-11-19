/-
  TDLean.PureReal.PHasseZeta -- **H482: the Riemann hypothesis for the numerator `1 − aT + pT²` of the zeta function
  of an elliptic curve is the bound `a² ≤ 4p`, with no axioms at all** (move 12).

  For an elliptic curve `E` over `F_p` with `a = p + 1 − #E(F_p)`, the zeta function is
  `Z(E, T) = (1 − aT + pT²)/((1 − T)(1 − pT))`, and RH for `E` says that every zero of `1 − aT + pT²` has
  `|T|² = 1/p`. Here this is stated in real coordinates `T = x + iy` (`Hasse.Lre`, `Hasse.Lim` are the real and
  imaginary parts of `1 − aT + pT²`, `p = j + 1`, `a = m ≥ 0`; the sign of `a` does not matter since `T ↦ −T`
  exchanges `a` and `−a`):
  * **`Hasse.RHquad m j`**: every zero `T = x + iy` has `p(x² + y²) = 1`;
  * **`Hasse.rh_of_le`**: `m² ≤ 4p ⇒ RHquad m j`. From the two equations, `u = 2px − m` satisfies
    `(4p − m² + u²)·u² = 0`, so `u⁴ ≤ 0`, so `u = 0` (`C.le_zero_of_sq` twice), and `p(x² + y²) − 1 = x·u − Re`;
  * **`Hasse.le_of_rh`**: `RHquad m j ⇒ m² ≤ 4p`. Otherwise `s = √(m² − 4p) > 0` gives the two real zeros
    `T± = (m ± s)/(2p)` with `p·T₊T₋ = 1`; RH at both forces `T₊ = T₋`, i.e. `s = 0`;
  * **`Hasse.rh_iff`**: both directions together.
  With Hasse's theorem `(N − p)² ≤ 4p` (the target of move 12) this is RH for the curve. The Riemann hypothesis for
  ζ is open.

  Guards: `TDLean/Audit/PureRealWave582.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CXiChain

set_option autoImplicit false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace Hasse

/-- The real part of `1 − mT + pT²` at `T = x + iy`, `p = j + 1`. -/
def Lre (m j : Nat) (x y : R) : R := R.ofQ 1 + -(R.ofQ (qn m) * x) + R.ofQ (qn (j + 1)) * (x * x + -(y * y))

/-- The imaginary part of `1 − mT + pT²` at `T = x + iy`. -/
def Lim (m j : Nat) (x y : R) : R := -(R.ofQ (qn m) * y) + R.ofQ (qn 2 * qn (j + 1)) * (x * y)

/-- **RH for `1 − mT + pT²`**: every complex zero `T = x + iy` has `p·|T|² = 1`. -/
def RHquad (m j : Nat) : Prop :=
  ∀ x y : R, R.Eqv (Lre m j x y) (R.ofQ 0) → R.Eqv (Lim m j x y) (R.ofQ 0) →
    R.Eqv (R.ofQ (qn (j + 1)) * (x * x + y * y)) (R.ofQ 1)

/-! ## Expression trees -/

def eX : RE := .var 0
def eY : RE := .var 1
def eK (q : Q) : RE := .const q
def ea (a b : RE) : RE := .add a b
def em (a b : RE) : RE := .mul a b
def en (a : RE) : RE := .neg a

def eLre (m j : Nat) (x y : RE) : RE :=
  ea (ea (eK 1) (en (em (eK (qn m)) x))) (em (eK (qn (j + 1))) (ea (em x x) (en (em y y))))
def eLim (m j : Nat) (x y : RE) : RE := ea (en (em (eK (qn m)) y)) (em (eK (qn 2 * qn (j + 1))) (em x y))
def eU (m j : Nat) : RE := ea (em (eK (qn 2 * qn (j + 1))) eX) (en (eK (qn m)))
def cC (m j : Nat) : Q := qn 4 * qn (j + 1) + -(qn m * qn m)

/-! ## Direction `m² ≤ 4p ⇒ RH` -/

theorem idQ1 (m j : Nat) (x y : Q) :
    Q.Eqv ((cC m j + (qn 2 * qn (j + 1) * x + -qn m) * (qn 2 * qn (j + 1) * x + -qn m)) *
        ((qn 2 * qn (j + 1) * x + -qn m) * (qn 2 * qn (j + 1) * x + -qn m)))
      (qn 4 * qn (j + 1) * ((qn 2 * qn (j + 1) * x + -qn m) * (qn 2 * qn (j + 1) * x + -qn m)) *
          (1 + -(qn m * x) + qn (j + 1) * (x * x + -(y * y))) +
        qn 4 * qn (j + 1) * qn (j + 1) * ((-(qn m * y) + qn 2 * qn (j + 1) * (x * y)) *
          (-(qn m * y) + qn 2 * qn (j + 1) * (x * y)))) := by
  unfold cC; pring

theorem idQ2 (m j : Nat) (x y : Q) :
    Q.Eqv (qn (j + 1) * (x * x + y * y))
      (1 + x * (qn 2 * qn (j + 1) * x + -qn m) + -(1 + -(qn m * x) + qn (j + 1) * (x * x + -(y * y)))) := by
  pring

theorem rh_of_le {m j : Nat} (h : m * m ≤ 4 * (j + 1)) : RHquad m j := by
  intro x y hre him
  have hc : Q.Le 0 (cC m j) := by
    have h1 : Q.Le (qn (m * m)) (qn (4 * (j + 1))) := Q.ofZ_le (Z.ofNat_le h)
    have h2 : Q.Le (qn m * qn m) (qn 4 * qn (j + 1)) :=
      Q.le_trans (Q.le_of_eqv (by pring)) (Q.le_trans h1 (Q.le_of_eqv (by pring)))
    exact Q.sub_nonneg' h2
  -- `u = 2px − m`
  have I1 : R.Eqv
      ((R.ofQ (cC m j) + (eU m j).toR (RE.env [x, y]) * (eU m j).toR (RE.env [x, y])) *
        ((eU m j).toR (RE.env [x, y]) * (eU m j).toR (RE.env [x, y])))
      (R.ofQ (qn 4 * qn (j + 1)) * ((eU m j).toR (RE.env [x, y]) * (eU m j).toR (RE.env [x, y])) * Lre m j x y +
        R.ofQ (qn 4 * qn (j + 1) * qn (j + 1)) * (Lim m j x y * Lim m j x y)) :=
    RE.eqv [x, y]
      (e1 := em (ea (eK (cC m j)) (em (eU m j) (eU m j))) (em (eU m j) (eU m j)))
      (e2 := ea (em (em (eK (qn 4 * qn (j + 1))) (em (eU m j) (eU m j))) (eLre m j eX eY))
        (em (eK (qn 4 * qn (j + 1) * qn (j + 1))) (em (eLim m j eX eY) (eLim m j eX eY))))
      (fun v => idQ1 m j (v 0) (v 1))
  generalize hu : (eU m j).toR (RE.env [x, y]) = u at I1
  have Z1 : R.Eqv ((R.ofQ (cC m j) + u * u) * (u * u)) (R.ofQ 0) := by
    refine R.eqv_trans I1 (R.eqv_trans (R.add_respects (R.mul_respects (R.eqv_refl _) hre)
      (R.mul_respects (R.eqv_refl _) (R.mul_respects him him))) ?_)
    exact RE.eqv [u]
      (e1 := ea (em (em (eK (qn 4 * qn (j + 1))) (em eX eX)) (eK 0)) (em (eK (qn 4 * qn (j + 1) * qn (j + 1)))
        (em (eK 0) (eK 0))))
      (e2 := eK 0) (fun v => by
        show Q.Eqv (qn 4 * qn (j + 1) * (v 0 * v 0) * 0 + qn 4 * qn (j + 1) * qn (j + 1) * (0 * 0)) 0
        pring)
  have u4 : R.Le ((u * u) * (u * u)) (R.ofQ 0) := by
    refine R.le_trans ?_ (R.le_of_eqv Z1)
    have e1 : R.Eqv ((u * u) * (u * u)) ((u * u) * (u * u) + R.ofQ 0) :=
      RE.eqv [u] (e1 := em (em eX eX) (em eX eX)) (e2 := ea (em (em eX eX) (em eX eX)) (eK 0))
        (fun v => by show Q.Eqv (v 0 * v 0 * (v 0 * v 0)) (v 0 * v 0 * (v 0 * v 0) + 0); pring)
    have e2 : R.Eqv ((u * u) * (u * u) + R.ofQ (cC m j) * (u * u)) ((R.ofQ (cC m j) + u * u) * (u * u)) :=
      RE.eqv [u] (e1 := ea (em (em eX eX) (em eX eX)) (em (eK (cC m j)) (em eX eX)))
        (e2 := em (ea (eK (cC m j)) (em eX eX)) (em eX eX))
        (fun v => by
          show Q.Eqv (v 0 * v 0 * (v 0 * v 0) + cC m j * (v 0 * v 0)) ((cC m j + v 0 * v 0) * (v 0 * v 0))
          generalize cC m j = c; pring)
    exact R.le_trans (R.le_of_eqv e1) (R.le_trans (R.add_le_add (R.le_refl _)
      (R.mul_nonneg (R.ofQ_le hc) (R.mul_self_nonneg u))) (R.le_of_eqv e2))
  have h2 : R.Le (u * u) (R.ofQ 0) := C.le_zero_of_sq u4
  have h3 : R.Le u (R.ofQ 0) := C.le_zero_of_sq h2
  have h4 : R.Le (-u) (R.ofQ 0) := by
    refine C.le_zero_of_sq (R.le_trans (R.le_of_eqv ?_) h2)
    exact RE.eqv [u] (e1 := em (en eX) (en eX)) (e2 := em eX eX)
      (fun v => by show Q.Eqv (-v 0 * -v 0) (v 0 * v 0); pring)
  have h5 : R.Le (R.ofQ 0) u := by
    have a1 : R.Eqv (R.ofQ 0) (-u + u) :=
      RE.eqv [u] (e1 := eK 0) (e2 := ea (en eX) eX) (fun v => by show Q.Eqv 0 (-v 0 + v 0); pring)
    have a2 : R.Eqv (R.ofQ 0 + u) u :=
      RE.eqv [u] (e1 := ea (eK 0) eX) (e2 := eX) (fun v => by show Q.Eqv (0 + v 0) (v 0); pring)
    exact R.le_trans (R.le_of_eqv a1) (R.le_trans (R.add_le_add h4 (R.le_refl u)) (R.le_of_eqv a2))
  have hu0 : R.Eqv u (R.ofQ 0) := R.le_antisymm h3 h5
  have I2 : R.Eqv (R.ofQ (qn (j + 1)) * (x * x + y * y))
      (R.ofQ 1 + x * (eU m j).toR (RE.env [x, y]) + -(Lre m j x y)) :=
    RE.eqv [x, y] (e1 := em (eK (qn (j + 1))) (ea (em eX eX) (em eY eY)))
      (e2 := ea (ea (eK 1) (em eX (eU m j))) (en (eLre m j eX eY)))
      (fun v => idQ2 m j (v 0) (v 1))
  rw [hu] at I2
  refine R.eqv_trans I2 (R.eqv_trans (R.add_respects (R.add_respects (R.eqv_refl _)
    (R.mul_respects (R.eqv_refl x) hu0)) (R.neg_respects hre)) ?_)
  exact RE.eqv [x] (e1 := ea (ea (eK 1) (em eX (eK 0))) (en (eK 0))) (e2 := eK 1)
    (fun v => by show Q.Eqv (1 + v 0 * 0 + -0) 1; pring)

/-! ## Direction `RH ⇒ m² ≤ 4p` -/

theorem ex_of_le {a b : Nat} (h : a ≤ b) : ∃ c, b = a + c := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | step _ ih =>
    match ih with
    | ⟨c, hc⟩ => exact ⟨c + 1, by rw [hc]; rfl⟩

theorem lt_of_not_le' {a b : Nat} (h : ¬ a ≤ b) : b < a :=
  match Nat.lt_or_ge b a with
  | Or.inl hl => hl
  | Or.inr hg => absurd hg h

/-- `T(w) = (m + w)/(2p)`. -/
def tw (m j : Nat) (w : R) : R := (R.ofQ (qn m) + w) * R.ofQ (invSucc (2 * j + 1))

def eT (m j : Nat) (w : RE) : RE := em (ea (eK (qn m)) w) (eK (invSucc (2 * j + 1)))

theorem qmm {m j k : Nat} (hk : m * m = 4 * (j + 1) + (k + 1)) :
    Q.Eqv (qn (m * m)) (qn (4 * (j + 1) + (k + 1))) := by
  rw [hk]; exact Q.eqv_refl' _

/-- For `w² = m² − 4p`, `T(w)` is a real zero of `1 − mT + pT²`. -/
theorem tw_zero {m j k : Nat} (hk : m * m = 4 * (j + 1) + (k + 1)) (w : R)
    (hw : R.Eqv (w * w) (R.ofQ (qn (k + 1)))) :
    R.Eqv (Lre m j (tw m j w) (R.ofQ 0)) (R.ofQ 0) ∧ R.Eqv (Lim m j (tw m j w) (R.ofQ 0)) (R.ofQ 0) := by
  constructor
  · have I : R.Eqv (Lre m j (tw m j w) (R.ofQ 0))
        (R.ofQ 1 + R.ofQ (invSucc 1 * invSucc (2 * j + 1)) * (w * w + -(R.ofQ (qn (m * m))))) :=
      RE.eqv [w] (e1 := eLre m j (eT m j eX) (eK 0))
        (e2 := ea (eK 1) (em (eK (invSucc 1 * invSucc (2 * j + 1))) (ea (em eX eX) (en (eK (qn (m * m)))))))
        (fun v => by
          show Q.Eqv (1 + -(qn m * ((qn m + v 0) * invSucc (2 * j + 1))) + qn (j + 1) *
              ((qn m + v 0) * invSucc (2 * j + 1) * ((qn m + v 0) * invSucc (2 * j + 1)) + -(0 * 0)))
            (1 + invSucc 1 * invSucc (2 * j + 1) * (v 0 * v 0 + -qn (m * m)))
          pring)
    refine R.eqv_trans I (R.eqv_trans (R.add_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _)
      (R.add_respects hw (R.neg_respects (R.ofQ_eqv (qmm hk)))))) ?_)
    exact RE.eqv [] (e1 := ea (eK 1) (em (eK (invSucc 1 * invSucc (2 * j + 1)))
        (ea (eK (qn (k + 1))) (en (eK (qn (4 * (j + 1) + (k + 1))))))))
      (e2 := eK 0) (fun _ => by
        show Q.Eqv (1 + invSucc 1 * invSucc (2 * j + 1) * (qn (k + 1) + -qn (4 * (j + 1) + (k + 1)))) 0
        pring)
  · exact RE.eqv [w] (e1 := eLim m j (eT m j eX) (eK 0)) (e2 := eK 0) (fun v => by
      show Q.Eqv (-(qn m * 0) + qn 2 * qn (j + 1) * ((qn m + v 0) * invSucc (2 * j + 1) * 0)) 0
      pring)

/-- No RH when `m² > 4p`. -/
theorem no_rh_of_gt {m j : Nat} (hg : 4 * (j + 1) < m * m) (hr : RHquad m j) : False := by
  match ex_of_le hg with
  | ⟨k, hc⟩ =>
  have hk : m * m = 4 * (j + 1) + (k + 1) := by rw [hc]; nring
  let hD : R.PosBound (R.ofQ (qn (k + 1))) := R.posBound_of_ge 0 (R.ofQ_le (one_le_mq_succ k))
  let s := R.sqrtP (R.ofQ (qn (k + 1))) hD
  have hs : R.Eqv (s * s) (R.ofQ (qn (k + 1))) := R.sqrtP_sq _ hD
  have hs' : R.Eqv (-s * -s) (R.ofQ (qn (k + 1))) := R.eqv_trans (RE.eqv [s] (e1 := em (en eX) (en eX))
    (e2 := em eX eX) (fun v => by show Q.Eqv (-v 0 * -v 0) (v 0 * v 0); pring)) hs
  have zp := tw_zero hk s hs
  have zm := tw_zero hk (-s) hs'
  have rp := hr _ _ zp.1 zp.2
  have rm := hr _ _ zm.1 zm.2
  -- Vieta: `p·T₊T₋ = 1`
  have V : R.Eqv (R.ofQ (qn (j + 1)) * (tw m j s * tw m j (-s))) (R.ofQ 1) := by
    have I : R.Eqv (R.ofQ (qn (j + 1)) * (tw m j s * tw m j (-s)))
        (R.ofQ (qn (j + 1) * invSucc (2 * j + 1) * invSucc (2 * j + 1)) * (R.ofQ (qn (m * m)) + -(s * s))) :=
      RE.eqv [s] (e1 := em (eK (qn (j + 1))) (em (eT m j eX) (eT m j (en eX))))
        (e2 := em (eK (qn (j + 1) * invSucc (2 * j + 1) * invSucc (2 * j + 1))) (ea (eK (qn (m * m)))
          (en (em eX eX))))
        (fun v => by
          show Q.Eqv (qn (j + 1) * ((qn m + v 0) * invSucc (2 * j + 1) * ((qn m + -v 0) * invSucc (2 * j + 1))))
            (qn (j + 1) * invSucc (2 * j + 1) * invSucc (2 * j + 1) * (qn (m * m) + -(v 0 * v 0)))
          pring)
    refine R.eqv_trans I (R.eqv_trans (R.mul_respects (R.eqv_refl _)
      (R.add_respects (R.ofQ_eqv (qmm hk)) (R.neg_respects hs))) ?_)
    exact RE.eqv [] (e1 := em (eK (qn (j + 1) * invSucc (2 * j + 1) * invSucc (2 * j + 1)))
        (ea (eK (qn (4 * (j + 1) + (k + 1)))) (en (eK (qn (k + 1))))))
      (e2 := eK 1) (fun _ => by
        show Q.Eqv (qn (j + 1) * invSucc (2 * j + 1) * invSucc (2 * j + 1) *
          (qn (4 * (j + 1) + (k + 1)) + -qn (k + 1))) 1
        pring)
  -- `T₊ = T₋`
  have E : R.Eqv (tw m j s) (tw m j (-s)) := by
    generalize tw m j s = A at rp V
    generalize tw m j (-s) = B at rm V
    have e1 : R.Eqv A (A * (R.ofQ (qn (j + 1)) * (B * B + R.ofQ 0 * R.ofQ 0))) :=
      R.eqv_trans (RE.eqv [A] (e1 := eX) (e2 := em eX (eK 1)) (fun v => by show Q.Eqv (v 0) (v 0 * 1); pring))
        (R.mul_respects (R.eqv_refl A) (R.eqv_symm rm))
    have e2 : R.Eqv (A * (R.ofQ (qn (j + 1)) * (B * B + R.ofQ 0 * R.ofQ 0)))
        (B * (R.ofQ (qn (j + 1)) * (A * B))) :=
      RE.eqv [A, B] (e1 := em eX (em (eK (qn (j + 1))) (ea (em eY eY) (em (eK 0) (eK 0)))))
        (e2 := em eY (em (eK (qn (j + 1))) (em eX eY)))
        (fun v => by
          show Q.Eqv (v 0 * (qn (j + 1) * (v 1 * v 1 + 0 * 0))) (v 1 * (qn (j + 1) * (v 0 * v 1)))
          pring)
    refine R.eqv_trans e1 (R.eqv_trans e2 (R.eqv_trans (R.mul_respects (R.eqv_refl B) V) ?_))
    exact RE.eqv [B] (e1 := em eX (eK 1)) (e2 := eX) (fun v => by show Q.Eqv (v 0 * 1) (v 0); pring)
  -- hence `s = 0`
  have S0 : R.Eqv s (R.ofQ 0) := by
    have I : R.Eqv s (R.ofQ (qn (j + 1)) * (tw m j s + -(tw m j (-s)))) :=
      RE.eqv [s] (e1 := eX) (e2 := em (eK (qn (j + 1))) (ea (eT m j eX) (en (eT m j (en eX)))))
        (fun v => by
          show Q.Eqv (v 0) (qn (j + 1) * ((qn m + v 0) * invSucc (2 * j + 1) +
            -((qn m + -v 0) * invSucc (2 * j + 1))))
          pring)
    refine R.eqv_trans I (R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.add_respects E (R.eqv_refl _))) ?_)
    generalize tw m j (-s) = B
    exact RE.eqv [B] (e1 := em (eK (qn (j + 1))) (ea eX (en eX))) (e2 := eK 0)
      (fun v => by show Q.Eqv (qn (j + 1) * (v 0 + -v 0)) 0; pring)
  -- contradiction with `s > 0`
  have hsp := R.sqrtP_pos (R.ofQ (qn (k + 1))) hD
  have one : R.Eqv (s * R.inv s hsp) (R.ofQ 1) := R.mul_inv s hsp
  have zero : R.Eqv (s * R.inv s hsp) (R.ofQ 0) := by
    refine R.eqv_trans (R.mul_respects S0 (R.eqv_refl _)) ?_
    generalize R.inv s hsp = I
    exact RE.eqv [I] (e1 := em (eK 0) eX) (e2 := eK 0) (fun v => by show Q.Eqv (0 * v 0) 0; pring)
  have bad := R.eqv_trans (R.eqv_symm zero) one
  exact absurd (bad 3) (by decide)

/-- **RH for `1 − mT + pT²` ⇒ `m² ≤ 4p`.** -/
theorem le_of_rh {m j : Nat} (hr : RHquad m j) : m * m ≤ 4 * (j + 1) :=
  match Nat.decLe (m * m) (4 * (j + 1)) with
  | isTrue h => h
  | isFalse hn => False.elim (no_rh_of_gt (lt_of_not_le' hn) hr)

/-- **RH for the numerator of the zeta function of an elliptic curve is `a² ≤ 4p`.** -/
theorem rh_iff (m j : Nat) : RHquad m j ↔ m * m ≤ 4 * (j + 1) := ⟨le_of_rh, rh_of_le⟩

end Hasse

end TDLean.PureReal
