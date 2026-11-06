/-
  TDLean.PureReal.EMShift -- **F7: `ζ_E` does not depend on the cut, and it is the Dirichlet series on `Re s ≥ 2`,
  with no axioms at all.**

  * the head `H(N₀) = Σ_{n ≤ N₀} (n+1)^{−s} + corrections at N₀+1` moves by one term:
    `H(N₀) + e_{N₀+1} = H(N₀+1)` (`C.head_step`, a finite telescoping identity, by the normal forms of F3);
  * the tail moves the other way: `Σ_m e_{N₀+1+m} = e_{N₀+1} + Σ_m e_{N₀+2+m}` (`C.tail_step`, from
    `CauchySeq.lim_shift`: limits of shifted sequences);
  * **`C.zetaE_cut`**: `ζ_E` with the cut `N₀` equals `ζ_E` with any later cut;
  * **`C.zetaE_eq_zeta2`**: on `Re s ≥ 2`, `ζ_E` is the Dirichlet series `Σ n^{−s}` of E1: with the cut `N`, the partial
    sum is within `1/(N+1)` of it, the corrections are `O(1/(N+2))` (`C.n1_corr`) and the tail `O(1/(N+1))` (F6); let `N → ∞`.

  Guards: `TDLean/Audit/PureRealWave34.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.EMZeta

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

/-- **Limits of shifted sequences**: `x_{i+1} = c + y_i` for every `i` gives `lim x = c + lim y`. -/
theorem CauchySeq.lim_shift (X Y : CauchySeq) (c : R) (h : ∀ i, R.Eqv (X.xs (i + 1)) (c + Y.xs i)) :
    R.Eqv X.lim (c + Y.lim) := by
  have hz : R.Le (R.abs (X.lim + -(c + Y.lim))) (R.ofQ 0) := R.le_of_le_add_small (c := 2) fun j => by
    have nx := CauchySeq.lim_spec X j (X.μ j + Y.μ j + 1) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _))
    have ny := CauchySeq.lim_spec Y j (X.μ j + Y.μ j) (Nat.le_add_left _ _)
    have dx := R.abs_sub_le_of (R.le_of_near (R.near_symm nx)) (R.le_of_near nx)
    have dy := R.abs_sub_le_of (R.le_of_near ny) (R.le_of_near (R.near_symm ny))
    generalize X.μ j + Y.μ j = i at dx dy
    have hi := h i
    have t : R.Le (R.abs (X.lim + -(c + Y.lim)))
        (R.abs (X.lim + -X.xs (i + 1)) + (R.abs (X.xs (i + 1) + -(c + Y.xs i)) + R.abs (Y.xs i + -Y.lim))) :=
      RE.le [X.lim, X.xs (i + 1), c, Y.xs i, Y.lim]
        (e1 := .abs (.add (.var 0) (.neg (.add (.var 2) (.var 4)))))
        (e2 := .add (.abs (.add (.var 0) (.neg (.var 1)))) (.add (.abs (.add (.var 1) (.neg (.add (.var 2) (.var 3)))))
          (.abs (.add (.var 3) (.neg (.var 4)))))) fun v => by
          show Q.Le (Q.abs (v 0 + -(v 2 + v 4))) (Q.abs (v 0 + -v 1) + (Q.abs (v 1 + -(v 2 + v 3)) + Q.abs (v 3 + -v 4)))
          refine Q.le_trans (Q.le_of_eqv_of_le (Q.abs_respects (show Q.Eqv ((v 0 + -v 1) + ((v 1 + -(v 2 + v 3)) + (v 3 + -v 4)))
            (v 0 + -(v 2 + v 4)) by generalize v 0 = a; generalize v 1 = b; generalize v 2 = d; generalize v 3 = e; generalize v 4 = f; pring))
            (Q.abs_add_le _ _)) (Q.add_le_add (Q.le_refl _) (Q.abs_add_le _ _))
    have mid : R.Le (R.abs (X.xs (i + 1) + -(c + Y.xs i))) (R.ofQ 0) :=
      R.le_of_eqv (R.eqv_trans (R.abs_respects (R.eqv_trans (R.add_respects hi (R.eqv_refl _))
        (RE.eqv [c + Y.xs i] (e1 := .add (.var 0) (.neg (.var 0))) (e2 := .const 0) fun v => by
          show Q.Eqv (v 0 + -v 0) 0; generalize v 0 = a; pring))) R.abs_zero_eqv)
    refine R.le_trans t (R.le_trans (R.add_le_add dx (R.add_le_add mid dy)) (R.le_of_eqv ?_))
    exact RE.eqv [] (e1 := .add (.const (invSucc j)) (.add (.const 0) (.const (invSucc j))))
      (e2 := .add (.const 0) (.mul (.const (qn 2)) (.const (invSucc j)))) fun _ =>
        show Q.Eqv (invSucc j + (0 + invSucc j)) (0 + qn 2 * invSucc j) by pring
  have z := R.eqv_zero_of_abs_le hz
  exact R.eqv_trans (RE.eqv [X.lim, c + Y.lim] (e1 := .var 0) (e2 := .add (.add (.var 0) (.neg (.var 1))) (.var 1)) fun v => by
      show Q.Eqv (v 0) (v 0 + -v 1 + v 1); generalize v 0 = a; generalize v 1 = b; pring)
    (R.eqv_trans (R.add_respects z (R.eqv_refl _)) (RE.eqv [c + Y.lim] (e1 := .add (.const 0) (.var 0)) (e2 := .var 0) fun v => by
      show Q.Eqv (0 + v 0) (v 0); generalize v 0 = a; pring))

namespace C

/-! ### The head -/

/-- vars: `A₀ A₁ B₀ B₁ D₀ D₁ ι s`. -/
def headL : CE :=
  .add (.add (.add (.mul (.var 2) (.var 6)) (.mul (.ofQ (invSucc 1)) (.var 0))) (.mul (.mul (.var 7) (.ofQ (invSucc 11))) (.var 4)))
    (.add (.add (.add (.var 0) (.neg (.mul (.add (.var 2) (.neg (.var 3))) (.var 6))))
      (.neg (.mul (.ofQ (invSucc 1)) (.add (.var 0) (.neg (.var 1))))))
      (.neg (.mul (.mul (.var 7) (.ofQ (invSucc 11))) (.add (.var 4) (.neg (.var 5))))))
def headR : CE :=
  .add (.var 0) (.add (.add (.mul (.var 3) (.var 6)) (.mul (.ofQ (invSucc 1)) (.var 1))) (.mul (.mul (.var 7) (.ofQ (invSucc 11))) (.var 5)))

/-- **The corrections and one term**: `corr(N₀) + e_{N₀+1} = (N₀+2)^{−s} + corr(N₀+1)`. -/
theorem corr_step (s : C) (a : CApart (s + -one)) (N0 : Nat) :
    Eqv (corrE s a N0 + emterm s a (N0 + 1)) (zt s (N0 + 1) + corrE s a (N0 + 1)) := by
  have h : Eqv (headL.toC [zt s (N0 + 1), zt s (N0 + 1 + 1), zt (s + -one) (N0 + 1), zt (s + -one) (N0 + 1 + 1),
      zt (s + one) (N0 + 1), zt (s + one) (N0 + 1 + 1), inv (s + -one) a, s])
    (headR.toC [zt s (N0 + 1), zt s (N0 + 1 + 1), zt (s + -one) (N0 + 1), zt (s + -one) (N0 + 1 + 1),
      zt (s + one) (N0 + 1), zt (s + one) (N0 + 1 + 1), inv (s + -one) a, s]) :=
    CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact h

/-- The head `Σ_{n ≤ N₀} (n+1)^{−s} + corr(N₀)`. -/
def headE (s : C) (a : CApart (s + -one)) (N0 : Nat) : C := zp s (N0 + 1) + corrE s a N0

/-- **`H(N₀) + e_{N₀+1} = H(N₀+1)`.** -/
theorem head_step (s : C) (a : CApart (s + -one)) (N0 : Nat) :
    Eqv (headE s a N0 + emterm s a (N0 + 1)) (headE s a (N0 + 1)) :=
  eqv_trans (add_assoc _ _ _) (eqv_trans (add_respects (eqv_refl _) (corr_step s a N0)) (eqv_symm (add_assoc _ _ _)))

/-! ### The tail -/

theorem idx_succ (N0 : Nat) : ∀ m, N0 + 1 + (m + 1) = N0 + 1 + 1 + m
  | 0 => rfl
  | m + 1 => congrArg Nat.succ (idx_succ N0 m)

theorem esum_shift (s : C) (a : CApart (s + -one)) (N0 : Nat) : ∀ M,
    Eqv (esum (fun m => emterm s a (N0 + 1 + m)) (M + 1)) (emterm s a (N0 + 1) + esum (fun m => emterm s a (N0 + 1 + 1 + m)) M)
  | 0 => by
    show Eqv (zero + emterm s a (N0 + 1 + 0)) (emterm s a (N0 + 1) + zero)
    exact add_comm _ _
  | M + 1 => by
    have e : emterm s a (N0 + 1 + (M + 1)) = emterm s a (N0 + 1 + 1 + M) := congrArg (emterm s a) (idx_succ N0 M)
    show Eqv (esum (fun m => emterm s a (N0 + 1 + m)) (M + 1) + emterm s a (N0 + 1 + (M + 1)))
      (emterm s a (N0 + 1) + (esum (fun m => emterm s a (N0 + 1 + 1 + m)) M + emterm s a (N0 + 1 + 1 + M)))
    rw [e]
    exact eqv_trans (add_respects (esum_shift s a N0 M) (eqv_refl _)) (add_assoc _ _ _)

/-- **The tail moves by one term.** -/
theorem tail_step {s : C} {a : CApart (s + -one)} {N0 K K' : Nat}
    (hu : ∀ m, R.Le (n1 (emterm s a (N0 + 1 + m))) (R.ofQ (qn K * (invSucc m * invSucc m))))
    (hu' : ∀ m, R.Le (n1 (emterm s a (N0 + 1 + 1 + m))) (R.ofQ (qn K' * (invSucc m * invSucc m)))) :
    Eqv (tailC s a N0 K hu) (emterm s a (N0 + 1) + tailC s a (N0 + 1) K' hu') :=
  ⟨CauchySeq.lim_shift _ _ _ fun i => (esum_shift s a N0 i).1, CauchySeq.lim_shift _ _ _ fun i => (esum_shift s a N0 i).2⟩

/-! ### Independence of the cut -/

theorem hN_succ {σS : Q} {N0 : Nat} (hN : Q.Le (σS + 2) (qn (N0 + 2))) : Q.Le (σS + 2) (qn (N0 + 1 + 2)) :=
  Q.le_trans hN (Q.ofZ_le (Z.ofNat_le (Nat.le_succ _)))

/-- **One cut further.** -/
theorem zetaE_step (s : C) {σS : Q} (h0 : Q.Le 0 σS) (hS : R.Le (n1 s) (R.ofQ σS)) (hσ : R.Le (R.ofQ 0) s.re)
    (a : CApart (s + -one)) (N0 : Nat) (hN : Q.Le (σS + 2) (qn (N0 + 2))) :
    Eqv (zetaE s h0 hS hσ a N0 hN) (zetaE s h0 hS hσ a (N0 + 1) (hN_succ hN)) :=
  eqv_trans (add_respects (eqv_refl (headE s a N0)) (tail_step _ _)) (eqv_trans (eqv_symm (add_assoc _ _ _))
    (add_respects (head_step s a N0) (eqv_refl _)))

theorem hN_add {σS : Q} {N0 : Nat} (hN : Q.Le (σS + 2) (qn (N0 + 2))) (d : Nat) : Q.Le (σS + 2) (qn (N0 + d + 2)) :=
  Q.le_trans hN (Q.ofZ_le (Z.ofNat_le (Nat.add_le_add_right (Nat.le_add_right N0 d) 2)))

/-- **`ζ_E` does not depend on the cut.** -/
theorem zetaE_cut (s : C) {σS : Q} (h0 : Q.Le 0 σS) (hS : R.Le (n1 s) (R.ofQ σS)) (hσ : R.Le (R.ofQ 0) s.re)
    (a : CApart (s + -one)) (N0 : Nat) (hN : Q.Le (σS + 2) (qn (N0 + 2))) :
    ∀ d, Eqv (zetaE s h0 hS hσ a N0 hN) (zetaE s h0 hS hσ a (N0 + d) (hN_add hN d))
  | 0 => eqv_refl _
  | d + 1 => eqv_trans (zetaE_cut s h0 hS hσ a N0 hN d) (zetaE_step s h0 hS hσ a (N0 + d) (hN_add hN d))

/-! ### Agreement with the Dirichlet series on `Re s ≥ 2` -/

/-- `X = Z` from `|X − Z| ≤ K/(j+1)` for every `j`. -/
theorem R.eqv_of_approx {X Z : R} (K : Nat) (h : ∀ j, R.Le (R.abs (X + -Z)) (R.ofQ (qn K * invSucc j))) : R.Eqv X Z := by
  have hz : R.Le (R.abs (X + -Z)) (R.ofQ 0) := R.le_of_le_add_small (c := K) fun j =>
    R.le_trans (h j) (R.le_of_eqv (RE.eqv [] (e1 := .const (qn K * invSucc j)) (e2 := .add (.const 0) (.const (qn K * invSucc j)))
      fun _ => show Q.Eqv (qn K * invSucc j) (0 + qn K * invSucc j) by generalize qn K * invSucc j = a; pring))
  have z := R.eqv_zero_of_abs_le hz
  exact R.eqv_trans (RE.eqv [X, Z] (e1 := .var 0) (e2 := .add (.add (.var 0) (.neg (.var 1))) (.var 1)) fun v => by
      show Q.Eqv (v 0) (v 0 + -v 1 + v 1); generalize v 0 = a; generalize v 1 = b; pring)
    (R.eqv_trans (R.add_respects z (R.eqv_refl _)) (RE.eqv [Z] (e1 := .add (.const 0) (.var 0)) (e2 := .var 0) fun v => by
      show Q.Eqv (0 + v 0) (v 0); generalize v 0 = a; pring))

/-- `e^{−x log(n+1)} ≤ 1/(n+1)` for `x ≥ 1`. -/
theorem exp_le_inv {x : R} (hx : R.Le (R.ofQ 1) x) (n : Nat) : R.Le (R.exp (-(x * R.lnatP n))) (R.ofQ (invSucc n)) := by
  have m : R.Le (R.lnatP n * R.ofQ 1) (R.lnatP n * x) := R.mul_le_mul_left (R.lnatP_nonneg n) hx
  have m' : R.Le (R.lnatP n) (x * R.lnatP n) :=
    R.le_of_eqv_of_le (RE.eqv [R.lnatP n] (e1 := .var 0) (e2 := .mul (.var 0) (.const 1)) fun v => by
      show Q.Eqv (v 0) (v 0 * 1); generalize v 0 = a; pring) (R.le_of_le_of_eqv m (R.mul_comm _ _))
  exact R.le_trans (R.exp_le_exp (R.neg_le_neg m')) (R.le_of_eqv (R.exp_neg_lnatP n))

section Agree
variable {s : C} {σS : Q} (h0 : Q.Le 0 σS) (hS : R.Le (n1 s) (R.ofQ σS)) (h2 : R.Le (R.ofQ 2) s.re)
include h0 hS h2

set_option linter.unusedSectionVars false

theorem one_le_re : R.Le (R.ofQ 1) s.re := R.le_trans (R.ofQ_le (by decide)) h2

/-- The size of the corrections on `Re s ≥ 2`: at most `C₁/(N+2)`. -/
theorem n1_corr (a : CApart (s + -one)) (N : Nat) :
    R.Le (n1 (corrE s a N)) (R.ofQ ((invSucc (N + 1) * 2) * ((σS + 1) * qn (a.c + 1)) + invSucc 1 * (invSucc (N + 1) * 2)
      + σS * invSucc 11 * (invSucc (N + 1) * 2))) := by
  have r1 : R.Le (R.ofQ 1) (s + -one).re :=
    R.le_of_le_of_eqv (R.add_le_add h2 (R.le_refl (-R.ofQ 1))) (R.eqv_refl _) |> fun h =>
      R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 1) (e2 := .add (.const 2) (.neg (.const 1))) fun _ =>
        show Q.Eqv 1 (2 + -1) by decide)) h
  have r3 : R.Le (R.ofQ 1) (s + one).re :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 1) (e2 := .add (.const 1) (.const 0)) fun _ =>
      show Q.Eqv 1 (1 + 0) by decide)) (R.add_le_add (one_le_re h0 hS h2) (R.ofQ_le (by decide)))
  have z1 := n1_zt_le (exp_le_inv r1 (N + 1))
  have z2 := n1_zt_le (exp_le_inv (one_le_re h0 hS h2) (N + 1))
  have z3 := n1_zt_le (exp_le_inv r3 (N + 1))
  exact n1_add_le_of (n1_add_le_of (n1_mul_le_of z1 (n1_inv_le_of a (n1_sm1 hS)))
    (n1_mul_le_of (n1_ofQ_le (Q.invSucc_nonneg 1)) z2)) (n1_mul_le_of (n1_mul_le_of hS (n1_ofQ_le (Q.invSucc_nonneg 11))) z3)

end Agree

theorem agree_q {ι σS Kq : Q} (hι : Q.Le 0 ι) (hσ : Q.Le 0 σS) (hK : Q.Le 0 Kq) {N j : Nat} (hNj : j ≤ N) :
    Q.Le (invSucc N + ((invSucc (N + 1) * 2) * ι + invSucc 1 * (invSucc (N + 1) * 2) + σS * invSucc 11 * (invSucc (N + 1) * 2))
      + Kq * invSucc N)
      (qn (Q.ceilQ (1 + (2 * ι + 2 * invSucc 1 + 2 * (σS * invSucc 11)) + Kq)) * invSucc j) := by
  have hc0 : Q.Le 0 (2 * ι + 2 * invSucc 1 + 2 * (σS * invSucc 11)) :=
    Q.add_nonneg (Q.add_nonneg (Q.mul_nonneg (by decide) hι) (by decide)) (Q.mul_nonneg (by decide) (Q.mul_nonneg hσ (by decide)))
  have hh : Q.Le (invSucc (N + 1)) (invSucc N) := Q.invSucc_anti (Nat.le_succ N)
  have e1 : Q.Eqv ((invSucc (N + 1) * 2) * ι + invSucc 1 * (invSucc (N + 1) * 2) + σS * invSucc 11 * (invSucc (N + 1) * 2))
      ((2 * ι + 2 * invSucc 1 + 2 * (σS * invSucc 11)) * invSucc (N + 1)) := by
    generalize invSucc (N + 1) = h; generalize σS * invSucc 11 = b; generalize ι = i; pring
  have c1 : Q.Le ((invSucc (N + 1) * 2) * ι + invSucc 1 * (invSucc (N + 1) * 2) + σS * invSucc 11 * (invSucc (N + 1) * 2))
      ((2 * ι + 2 * invSucc 1 + 2 * (σS * invSucc 11)) * invSucc N) :=
    Q.le_of_eqv_of_le (Q.eqv_symm' e1) (Q.mul_le_mul hc0 (Q.le_refl _) (Q.invSucc_nonneg _) hh)
  generalize hC : 2 * ι + 2 * invSucc 1 + 2 * (σS * invSucc 11) = C at c1 hc0
  have hsum : Q.Le (invSucc N + C * invSucc N + Kq * invSucc N) ((1 + C + Kq) * invSucc j) :=
    Q.le_of_eqv_of_le (show Q.Eqv ((1 + C + Kq) * invSucc N) (invSucc N + C * invSucc N + Kq * invSucc N) by
      generalize invSucc N = h; generalize C = c; generalize Kq = k; pring)
      (Q.mul_le_mul (Q.add_nonneg (Q.add_nonneg (by decide) hc0) hK) (Q.le_refl _) (Q.invSucc_nonneg _) (Q.invSucc_anti hNj))
  refine Q.le_trans (Q.add_le_add (Q.add_le_add (Q.le_refl _) c1) (Q.le_refl _)) (Q.le_trans hsum ?_)
  exact Q.mul_le_mul (Q.add_nonneg (Q.add_nonneg (by decide) hc0) hK) (Q.le_trans (Q.le_abs_self _) (Q.abs_le_ceil _))
    (Q.invSucc_nonneg _) (Q.le_refl _)

/-- `|(A + B) + T − Z| ≤ |A − Z| + |B| + |T|`. -/
theorem R.abs_tri3 (A B T Z : R) : R.Le (R.abs (A + B + T + -Z)) (R.abs (A + -Z) + R.abs B + R.abs T) :=
  RE.le [A, B, T, Z] (e1 := .abs (.add (.add (.add (.var 0) (.var 1)) (.var 2)) (.neg (.var 3))))
    (e2 := .add (.add (.abs (.add (.var 0) (.neg (.var 3)))) (.abs (.var 1))) (.abs (.var 2))) fun v => by
      show Q.Le (Q.abs (v 0 + v 1 + v 2 + -v 3)) (Q.abs (v 0 + -v 3) + Q.abs (v 1) + Q.abs (v 2))
      refine Q.le_trans (Q.le_of_eqv_of_le (Q.abs_respects (show Q.Eqv ((v 0 + -v 3) + v 1 + v 2) (v 0 + v 1 + v 2 + -v 3) by
        generalize v 0 = a; generalize v 1 = b; generalize v 2 = c; generalize v 3 = d; pring)) (Q.abs_add_le _ _)) ?_
      exact Q.add_le_add (Q.abs_add_le _ _) (Q.le_refl _)

theorem R.ofQ_add3 (a b c : Q) : R.Eqv (R.ofQ a + R.ofQ b + R.ofQ c) (R.ofQ (a + b + c)) :=
  RE.eqv [] (e1 := .add (.add (.const a) (.const b)) (.const c)) (e2 := .const (a + b + c)) fun _ => Q.eqv_refl' _

/-- **`ζ_E = ζ` on `Re s ≥ 2`**: the Euler–Maclaurin continuation agrees with the Dirichlet series of E1. -/
theorem zetaE_eq_zeta2 (s : C) {σS : Q} (h0 : Q.Le 0 σS) (hS : R.Le (n1 s) (R.ofQ σS)) (hσ : R.Le (R.ofQ 0) s.re)
    (a : CApart (s + -one)) (N0 : Nat) (hN : Q.Le (σS + 2) (qn (N0 + 2))) (h2 : R.Le (R.ofQ 2) s.re) :
    Eqv (zetaE s h0 hS hσ a N0 hN) (zeta2 s h2) := by
  have hι : Q.Le 0 ((σS + 1) * qn (a.c + 1)) := Q.mul_nonneg (Q.add_nonneg h0 (by decide)) (Q.ofNat_nonneg _)
  have hK := Kd_nonneg h0 hS a.c
  have hb : ∀ j m, R.Le (n1 (emterm s a (N0 + j + 1 + m)))
      (R.ofQ (Kd σS a.c * (invSucc (N0 + j + 1 + m) * invSucc (N0 + j + 1 + m)))) := fun j m =>
    emterm_sq h0 hS hσ a (Q.le_trans (hN_add hN j) (Q.ofZ_le (Z.ofNat_le (Nat.succ_le_succ (Nat.le_add_right (N0 + j + 1) m)))))
  constructor
  · refine R.eqv_of_approx (Q.ceilQ (1 + (2 * ((σS + 1) * qn (a.c + 1)) + 2 * invSucc 1 + 2 * (σS * invSucc 11)) + Kd σS a.c)) fun j => ?_
    have E := (zetaE_cut s h0 hS hσ a N0 hN j).1
    have nr := CauchySeq.lim_spec (R.telSeq (P := fun N => (zp s N).re) (u := fun N => (zt s N).re) (fun _ => R.eqv_refl _)
      (zt_re_abs h2)) (N0 + j) (N0 + j + 1) (Nat.le_refl _)
    have b1 := R.abs_sub_le_of (R.le_of_near nr) (R.le_of_near (R.near_symm nr))
    have b2 := R.le_trans (re_le_n1 _) (n1_corr h0 hS h2 a (N0 + j))
    have b3 := (tailC_bound (emtail_hu h0 hS hσ a (hN_add hN j)) hK (hb j)).1
    refine R.le_of_eqv_of_le (R.abs_respects (R.add_respects E (R.eqv_refl _))) (R.le_trans (R.abs_tri3
      (zp s (N0 + j + 1)).re (corrE s a (N0 + j)).re (tailC s a (N0 + j) _ (emtail_hu h0 hS hσ a (hN_add hN j))).re
      (zeta2 s h2).re) ?_)
    refine R.le_trans (R.add_le_add (R.add_le_add b1 b2) b3) (R.le_trans (R.le_of_eqv (R.ofQ_add3 _ _ _)) (R.ofQ_le ?_))
    exact agree_q hι h0 hK (Nat.le_add_left j N0)
  · refine R.eqv_of_approx (Q.ceilQ (1 + (2 * ((σS + 1) * qn (a.c + 1)) + 2 * invSucc 1 + 2 * (σS * invSucc 11)) + Kd σS a.c)) fun j => ?_
    have E := (zetaE_cut s h0 hS hσ a N0 hN j).2
    have nr := CauchySeq.lim_spec (R.telSeq (P := fun N => (zp s N).im) (u := fun N => (zt s N).im) (fun _ => R.eqv_refl _)
      (zt_im_abs h2)) (N0 + j) (N0 + j + 1) (Nat.le_refl _)
    have b1 := R.abs_sub_le_of (R.le_of_near nr) (R.le_of_near (R.near_symm nr))
    have b2 := R.le_trans (im_le_n1 _) (n1_corr h0 hS h2 a (N0 + j))
    have b3 := (tailC_bound (emtail_hu h0 hS hσ a (hN_add hN j)) hK (hb j)).2
    refine R.le_of_eqv_of_le (R.abs_respects (R.add_respects E (R.eqv_refl _))) (R.le_trans (R.abs_tri3
      (zp s (N0 + j + 1)).im (corrE s a (N0 + j)).im (tailC s a (N0 + j) _ (emtail_hu h0 hS hσ a (hN_add hN j))).im
      (zeta2 s h2).im) ?_)
    refine R.le_trans (R.add_le_add (R.add_le_add b1 b2) b3) (R.le_trans (R.le_of_eqv (R.ofQ_add3 _ _ _)) (R.ofQ_le ?_))
    exact agree_q hι h0 hK (Nat.le_add_left j N0)

end C

end TDLean.PureReal
