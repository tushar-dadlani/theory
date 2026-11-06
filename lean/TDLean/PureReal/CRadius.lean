/-
  TDLean.PureReal.CRadius -- **H12: power series with a finite radius on `ℂ`, with no axioms at all** (the parts of
  `TDLean.Constructive.CxRadius` the RH chain uses).

  * `rad m = m/(m+1)` and `qpw q n = qⁿ` in `Q`; **the decay** `(m+1+n) (m/(m+1))ⁿ ≤ m+1` (`qpw_decay`, by induction:
    `(m+n+2) m ≤ (m+n+1)(m+1)`), so `(m/(m+1))ᴺ ≤ 1/(j+1)` from `N = (m+1)(j+1)` on, an explicit modulus.
  * For terms bounded by `B rⁿ`: the tail telescopes exactly, `n1 (S_{N+d} − S_N) ≤ B (m+1) (rᴺ⁺¹ − rᴺ⁺ᵈ⁺¹)`
    (`C.rad_tail`), so the partial sums are Cauchy with modulus `μ k = (m+1)(B(m+1)(k+1) + 1)`, and **`C.psumT`** is
    their limit (`C.psumT_spec`), the same for every bound (`C.psumT_eqv`).
  * Radius `ρ` by rescaling (the parts of `TDLean.Constructive.CxRescale` the RH chain uses): `C.RhoCoeffs a B ρ`
    (`n1 aₙ ρⁿ ≤ B`) gives `n1 (aₙ zⁿ) ≤ B rⁿ` on `n1 z ≤ ρ r` (`(ρ r)ⁿ = ρⁿ rⁿ`), so **`C.psumRho`**; `(c z)ⁿ = cⁿ zⁿ`.

  Guards: `TDLean/Audit/PureRealWave50.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CExpSeries

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

/-! ### The radius in `Q` -/

/-- `m/(m+1)`. -/
def rad (m : Nat) : Q := qn m * invSucc m

/-- `qⁿ`. -/
def qpw (q : Q) : Nat → Q
  | 0 => 1
  | n + 1 => qpw q n * q

theorem rad_nonneg (m : Nat) : Q.Le 0 (rad m) := Q.mul_nonneg (Q.ofNat_nonneg m) (Q.invSucc_nonneg m)

theorem rad_le_one (m : Nat) : Q.Le (rad m) 1 :=
  Q.le_trans (Q.ofNat_mul_invSucc_le (S := m) (p := m) (m := 0) (Nat.le_of_eq (by nring) |> fun h => Nat.le_succ_of_le h))
    (Q.le_of_eqv (show Q.Eqv (invSucc 0) 1 by decide))

theorem qmul_one (x : Q) : Q.Eqv (x * 1) x := by generalize x = y; pring

theorem qpw_nonneg (m : Nat) : ∀ n, Q.Le 0 (qpw (rad m) n)
  | 0 => (by decide : Q.Le 0 1)
  | n + 1 => Q.mul_nonneg (qpw_nonneg m n) (rad_nonneg m)

theorem rad_step (m n : Nat) : Q.Le (qn (m + 1 + (n + 1)) * rad m) (qn (m + 1 + n)) := by
  have h : (m + 1 + (n + 1)) * m ≤ (m + 1 + n) * (m + 1) :=
    Nat.le_trans (Nat.le_add_right _ (n + 1)) (Nat.le_of_eq (by nring))
  refine Q.le_trans (Q.le_of_eqv (show Q.Eqv (qn (m + 1 + (n + 1)) * rad m) (qn ((m + 1 + (n + 1)) * m) * invSucc m) by
    unfold rad; pring)) (Q.le_trans (Q.mul_le_mul (Q.ofNat_nonneg _) (Q.ofZ_le (Z.ofNat_le h)) (Q.invSucc_nonneg m) (Q.le_refl _))
      (Q.le_of_eqv ?_))
  pring

/-- **The decay**: `(m+1+n) (m/(m+1))ⁿ ≤ m+1`. -/
theorem qpw_decay (m : Nat) : ∀ n, Q.Le (qn (m + 1 + n) * qpw (rad m) n) (qn (m + 1))
  | 0 => Q.le_of_eqv (show Q.Eqv (qn (m + 1 + 0) * 1) (qn (m + 1)) by pring)
  | n + 1 => by
    show Q.Le (qn (m + 1 + (n + 1)) * (qpw (rad m) n * rad m)) (qn (m + 1))
    refine Q.le_trans (Q.le_of_eqv (show Q.Eqv (qn (m + 1 + (n + 1)) * (qpw (rad m) n * rad m))
        ((qn (m + 1 + (n + 1)) * rad m) * qpw (rad m) n) by
      generalize qpw (rad m) n = p; generalize rad m = r; generalize qn (m + 1 + (n + 1)) = c; pring))
      (Q.le_trans (Q.mul_le_mul (Q.mul_nonneg (Q.ofNat_nonneg _) (rad_nonneg m)) (rad_step m n) (qpw_nonneg m n) (Q.le_refl _))
        (qpw_decay m n))

/-- `(m/(m+1))ᴺ ≤ 1/(j+1)` for `(m+1)(j+1) ≤ N`. -/
theorem qpw_small (m j N : Nat) (h : (m + 1) * (j + 1) ≤ N) : Q.Le (qpw (rad m) N) (invSucc j) :=
  le_invSucc_of (qpw_nonneg m N) (Nat.succ_pos m) (qpw_decay m N) (Nat.le_trans h (Nat.le_add_left _ _))

theorem sub_le_self' {p q : Q} (hq : Q.Le 0 q) : Q.Le (p + -q) p := by
  have h1 : Q.Le (-q) 0 := Q.le_of_eqv_of_le (show Q.Eqv (-q + 0) (-q) by generalize q = x; pring)
    (Q.le_trans (Q.add_le_add (Q.le_refl (-q)) hq) (Q.le_of_eqv (show Q.Eqv (-q + q) 0 by generalize q = x; pring)))
  exact Q.le_trans (Q.add_le_add (Q.le_refl p) h1) (Q.le_of_eqv (show Q.Eqv (p + 0) p by generalize p = x; pring))

/-- The modulus: `μ k = (m+1)(B(m+1)(k+1) + 1)`. -/
def radμ (B m k : Nat) : Nat := (m + 1) * (B * (m + 1) * (k + 1) + 1)

theorem rad_err {B m k K : Nat} (hK : radμ B m k ≤ K) : Q.Le (qn (B * (m + 1)) * qpw (rad m) (K + 1)) (invSucc k) :=
  Q.le_trans (Q.mul_le_mul_left' (Q.ofNat_nonneg _) (qpw_small m (B * (m + 1) * (k + 1)) (K + 1) (Nat.le_succ_of_le hK)))
    (Q.ofNat_mul_invSucc_le (Nat.le_succ _))

namespace C

theorem qpw_nonneg' {q : Q} (hq : Q.Le 0 q) : ∀ n, Q.Le 0 (qpw q n)
  | 0 => (by decide : Q.Le 0 1)
  | n + 1 => Q.mul_nonneg (qpw_nonneg' hq n) hq

/-- **`n1 (zⁿ) ≤ qⁿ`** for `n1 z ≤ q`. -/
theorem pow_bound_q {q : Q} (hq : Q.Le 0 q) {z : C} (hz : R.Le (n1 z) (R.ofQ q)) : ∀ n, R.Le (n1 (pow z n)) (R.ofQ (qpw q n))
  | 0 => R.le_of_eqv n1_ofR_one
  | n + 1 => R.le_trans (n1_mul_le_ofQ (pow_bound_q hq hz n)) (R.le_trans (R.mul_le_mul_left (R.ofQ_le (qpw_nonneg' hq n)) hz)
      (R.le_of_eqv (R.ofQ_mulE _ _)))

/-- **The tail telescopes**: `n1 (S_{N+d} − S_N) ≤ B (m+1) (rᴺ⁺¹ − rᴺ⁺ᵈ⁺¹)`. -/
theorem rad_tail {a : Nat → C} {B m : Nat} {z : C} (hT : ∀ n, R.Le (n1 (a n * pow z n)) (R.ofQ (qn B * qpw (rad m) n)))
    (N : Nat) : ∀ d, R.Le (n1 (psumN a z (N + d) + -psumN a z N))
      (R.ofQ (qn (B * (m + 1)) * (qpw (rad m) (N + 1) + -qpw (rad m) (N + d + 1))))
  | 0 => by
    have e : Eqv (subselfL.toC [psumN a z N]) ((CE.ofQ 0).toC [psumN a z N]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
    exact R.le_of_eqv_of_le (n1_zero_eqv e) (R.ofQ_le (Q.le_of_eqv (by
      show Q.Eqv 0 (qn (B * (m + 1)) * (qpw (rad m) (N + 1) + -qpw (rad m) (N + 1)))
      generalize qpw (rad m) (N + 1) = p; generalize qn (B * (m + 1)) = b; pring)))
  | d + 1 => by
    refine R.le_of_eqv_of_le (n1_respects (psum_step_eqv _ _ _)) (R.le_trans (n1_add_le _ _)
      (R.le_trans (R.add_le_add (rad_tail hT N d) (hT _)) (R.le_of_eqv (R.eqv_trans R.ofQ_add (R.ofQ_eqv ?_)))))
    show Q.Eqv (qn (B * (m + 1)) * (qpw (rad m) (N + 1) + -qpw (rad m) (N + d + 1)) + qn B * qpw (rad m) (N + d + 1))
      (qn (B * (m + 1)) * (qpw (rad m) (N + 1) + -(qpw (rad m) (N + d + 1) * rad m)))
    unfold rad; generalize qpw (qn m * invSucc m) (N + 1) = p; generalize qpw (qn m * invSucc m) (N + d + 1) = q; pring

theorem rad_close {a : Nat → C} {B m : Nat} {z : C} (hT : ∀ n, R.Le (n1 (a n * pow z n)) (R.ofQ (qn B * qpw (rad m) n)))
    {N L : Nat} (hNL : N ≤ L) :
    R.Le (n1 (psumN a z L + -psumN a z N)) (R.ofQ (qn (B * (m + 1)) * qpw (rad m) (N + 1))) := by
  obtain ⟨d, rfl⟩ := le_split hNL
  exact R.le_trans (rad_tail hT N d) (R.ofQ_le (Q.mul_le_mul_left' (Q.ofNat_nonneg _) (sub_le_self' (qpw_nonneg m _))))

/-- The partial sums as a Cauchy sequence, for terms bounded by `B rⁿ`, `r = m/(m+1)`. -/
def radSeq (a : Nat → C) (B m : Nat) (z : C) (hT : ∀ n, R.Le (n1 (a n * pow z n)) (R.ofQ (qn B * qpw (rad m) n))) :
    CauchySeq where
  zs := psumN a z
  μ := radμ B m
  cauchy k i j hi hj := by
    cases Nat.decLe j i with
    | isTrue h => exact R.le_trans (rad_close hT h) (R.ofQ_le (rad_err hj))
    | isFalse h =>
      exact R.le_of_eqv_of_le (n1_sub_comm _ _) (R.le_trans (rad_close hT (Nat.le_of_lt (Nat.lt_of_not_le h)))
        (R.ofQ_le (rad_err hi)))

/-- **`Σ aₙ zⁿ`** for terms bounded by `B rⁿ`, `r = m/(m+1)`. -/
def psumT (a : Nat → C) (B m : Nat) (z : C) (hT : ∀ n, R.Le (n1 (a n * pow z n)) (R.ofQ (qn B * qpw (rad m) n))) : C :=
  (radSeq a B m z hT).lim

theorem psumT_spec {a : Nat → C} {B m : Nat} {z : C} (hT : ∀ n, R.Le (n1 (a n * pow z n)) (R.ofQ (qn B * qpw (rad m) n)))
    (k N : Nat) (hN : radμ B m k ≤ N) : R.Le (n1 (psumN a z N + -psumT a B m z hT)) (R.ofQ (invSucc k + invSucc k)) :=
  (radSeq a B m z hT).lim_spec k N hN

/-- **The sum does not depend on the bound used**: any two term bounds give the same value. -/
theorem psumT_eqv {a : Nat → C} {B B' m m' : Nat} {z z' : C}
    (hT : ∀ n, R.Le (n1 (a n * pow z n)) (R.ofQ (qn B * qpw (rad m) n)))
    (hT' : ∀ n, R.Le (n1 (a n * pow z' n)) (R.ofQ (qn B' * qpw (rad m') n))) (h : Eqv z z') :
    Eqv (psumT a B m z hT) (psumT a B' m' z' hT') :=
  CauchySeq.lim_eqv _ _ (psumN_respects a h)

end C

/-! ### Radius `ρ`, by rescaling -/

theorem qpw_mul (x y : Q) : ∀ n, Q.Eqv (qpw (x * y) n) (qpw x n * qpw y n)
  | 0 => show Q.Eqv 1 (1 * 1) by decide
  | n + 1 => Q.eqv_trans' (Q.mul_respects (qpw_mul x y n) (Q.eqv_refl' _)) (by
      show Q.Eqv (qpw x n * qpw y n * (x * y)) (qpw x n * x * (qpw y n * y))
      generalize qpw x n = X; generalize qpw y n = Y; generalize x = a; generalize y = b; pring)

theorem qpw_one : ∀ n, Q.Eqv (qpw 1 n) 1
  | 0 => Q.eqv_refl' _
  | n + 1 => Q.eqv_trans' (qmul_one _) (qpw_one n)

namespace C

/-- Coefficients for radius `ρ`: `n1 aₙ · ρⁿ ≤ B`. -/
def RhoCoeffs (a : Nat → C) (B : Nat) (ρ : Q) : Prop := ∀ n, R.Le (n1 (a n) * R.ofQ (qpw ρ n)) (R.ofQ (qn B))

/-- **The terms**: `n1 (aₙ zⁿ) ≤ B rⁿ` on `n1 z ≤ ρ r`, `r = m/(m+1)`. -/
theorem term_bound_rho {a : Nat → C} {B : Nat} {ρ : Q} (hρ : Q.Le 0 ρ) (hA : RhoCoeffs a B ρ)
    {m : Nat} {z : C} (hz : R.Le (n1 z) (R.ofQ (ρ * rad m))) (n : Nat) :
    R.Le (n1 (a n * pow z n)) (R.ofQ (qn B * qpw (rad m) n)) := by
  have hp := pow_bound_q (Q.mul_nonneg hρ (rad_nonneg m)) hz n
  have ha := n1_nonneg (a n)
  refine R.le_trans (n1_mul_le _ _) (R.le_trans (R.mul_le_mul_left ha hp) ?_)
  have hA' := hA n
  generalize n1 (a n) = x at ha hA' ⊢
  refine R.le_trans (R.le_of_eqv (RE.eqv [x] (e1 := .mul (.var 0) (.const (qpw (ρ * rad m) n)))
    (e2 := .mul (.const (qpw (rad m) n)) (.mul (.var 0) (.const (qpw ρ n)))) fun v => ?_))
    (R.le_trans (R.mul_le_mul_left (R.ofQ_le (qpw_nonneg m n)) hA') (R.le_of_eqv (R.eqv_trans (R.ofQ_mulE _ _)
      (R.ofQ_eqv (show Q.Eqv (qpw (rad m) n * qn B) (qn B * qpw (rad m) n) by
        generalize qpw (rad m) n = w; generalize qn B = b; pring)))))
  show Q.Eqv (v 0 * qpw (ρ * rad m) n) (qpw (rad m) n * (v 0 * qpw ρ n))
  refine Q.eqv_trans' (Q.mul_respects (Q.eqv_refl' _) (qpw_mul ρ (rad m) n)) ?_
  generalize qpw ρ n = P; generalize qpw (rad m) n = W; generalize v 0 = u; pring

/-- **`Σ aₙ zⁿ`** for `n1 aₙ ρⁿ ≤ B`, on `n1 z ≤ ρ m/(m+1)`. -/
def psumRho (a : Nat → C) (B : Nat) (ρ : Q) (hρ : Q.Le 0 ρ) (hA : RhoCoeffs a B ρ) (m : Nat)
    (z : C) (hz : R.Le (n1 z) (R.ofQ (ρ * rad m))) : C :=
  psumT a B m z (term_bound_rho hρ hA hz)

theorem psumRho_spec {a : Nat → C} {B : Nat} {ρ : Q} (hρ : Q.Le 0 ρ) (hA : RhoCoeffs a B ρ)
    {m : Nat} {z : C} (hz : R.Le (n1 z) (R.ofQ (ρ * rad m))) (k N : Nat) (hN : radμ B m k ≤ N) :
    R.Le (n1 (psumN a z N + -psumRho a B ρ hρ hA m z hz)) (R.ofQ (invSucc k + invSucc k)) :=
  psumT_spec _ k N hN

/-- **`Σ aₙ zⁿ` respects equality, and does not depend on `m`.** -/
theorem psumRho_respects {a : Nat → C} {B : Nat} {ρ : Q} (hρ : Q.Le 0 ρ) (hA : RhoCoeffs a B ρ)
    {m m' : Nat} {z z' : C} (hz : R.Le (n1 z) (R.ofQ (ρ * rad m))) (hz' : R.Le (n1 z') (R.ofQ (ρ * rad m'))) (h : Eqv z z') :
    Eqv (psumRho a B ρ hρ hA m z hz) (psumRho a B ρ hρ hA m' z' hz') :=
  psumT_eqv _ _ h

def powStepL : CE := .mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 3))
def powStepR : CE := .mul (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3))

theorem pow_step (X Y c z : C) : Eqv ((X * Y) * (c * z)) ((X * c) * (Y * z)) := by
  have e : Eqv (powStepL.toC [X, Y, c, z]) (powStepR.toC [X, Y, c, z]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

/-- `(c z)ⁿ = cⁿ zⁿ`. -/
theorem pow_mul (c z : C) : ∀ n, Eqv (pow (c * z) n) (pow c n * pow z n)
  | 0 => eqv_symm (mul_one_eqv _)
  | n + 1 => eqv_trans (mul_respects (pow_mul c z n) (eqv_refl _)) (pow_step _ _ _ _)

theorem psumN_terms {a b : Nat → C} {z w : C} (h : ∀ n, Eqv (a n * pow z n) (b n * pow w n)) :
    ∀ N, Eqv (psumN a z N) (psumN b w N)
  | 0 => h 0
  | N + 1 => add_respects (psumN_terms h N) (h _)

end C

end TDLean.PureReal
