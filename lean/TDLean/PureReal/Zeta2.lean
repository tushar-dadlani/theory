/-
  TDLean.PureReal.Zeta2 -- **E1: `ζ(s)` on `Re s ≥ 2` as the Dirichlet series, with no axioms at all.**

  * **Limits of reals, both ways** (`R.near_of_abs`, `R.le_of_near`, `R.near_symm`): a bound
    `|x − y| ≤ 1/(k+1)` gives `R.Near k x y` (the closeness of `CauchySeq`, R5), and `Near` gives the two
    inequalities back;
  * **the terms** `(n+1)^{−s}` (`C.zt`, the character of the factor graph of `n + 1`, C8) have
    `|Re|, |Im| ≤ 1/(n+1)²` on `Re s ≥ 2` (`C.zt_re_abs`, `C.zt_im_abs`): `exp(−log(n+1)) = 1/(n+1)`
    (`R.exp_neg_lnatP`), `exp` monotone (D1), `|cos|, |sin| ≤ 1` (D3);
  * **telescoping** (`R.tail_tel`): `1/(N+2)² ≤ 1/(N+1) − 1/(N+2)`, so the partial sums `C.zp s N` of the
    first `N` terms have `|P(N+1+d) − P(N+1)| ≤ 1/(N+1)`, a modulus `μ k = k + 1` as data (`R.telSeq`);
  * **`C.zeta2 s h`**: the limit of the real and imaginary parts (`CauchySeq.lim`, a diagonal, no choice),
    and **`C.zeta2_box`**: if the first `k + 1` terms sum into a box, `ζ(s)` lies in that box widened by
    `1/(k+1)`; boxes add (`C.inPB_add`), so the partial sum lies in the sum of the term boxes (`C.zp_box`).

  Guards: `TDLean/Audit/PureRealWave26.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.TermCheck
import TDLean.PureReal.Complete

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

/-! ### Limits of reals, both ways -/

/-- **A bound on `|x − y|` gives `Near`.** -/
theorem R.near_of_abs {x y : R} {k : Nat} (h : R.Le (R.abs (x + -y)) (R.ofQ (invSucc k))) : R.Near k x y := fun n =>
  Q.le_of_forall_le_add_frac fun r => by
    have hm : Q.Le (Q.abs (x.seq (2 * r + 1) - y.seq (2 * r + 1))) (invSucc k + (invSucc r + invSucc r)) := h r
    have h1 := x.reg n (2 * r + 1)
    have h3 := y.reg (2 * r + 1) n
    have tri := Q.le_of_eqv_of_le
      (Q.eqv_symm' (Q.abs_respects (Q.sub_split3 (x.seq n) (x.seq (2 * r + 1)) (y.seq (2 * r + 1)) (y.seq n))))
      (Q.le_trans (Q.abs_add_le _ _) (Q.add_le_add (Q.le_refl _) (Q.abs_add_le _ _)))
    refine Q.le_trans (Q.le_trans tri (Q.add_le_add h1 (Q.add_le_add hm h3))) ?_
    refine Q.le_of_eqv_of_le (show Q.Eqv ((invSucc k + (invSucc n + invSucc n)) + Q.frac 3 r)
      ((invSucc n + invSucc (2 * r + 1)) + ((invSucc k + (invSucc r + invSucc r)) + (invSucc (2 * r + 1) + invSucc n)))
      by pring) (Q.add_le_add (Q.le_refl _) (Q.frac_le_frac (Z.ofNat_le (by decide : 3 ≤ 6)) r))

theorem R.near_symm {x y : R} {k : Nat} (h : R.Near k x y) : R.Near k y x := fun n =>
  Q.le_of_eqv_of_le (Q.abs_sub_comm' _ _) (h n)

/-- **`Near` gives the inequality back**: `x ≤ y + 1/(k+1)`. -/
theorem R.le_of_near {x y : R} {k : Nat} (h : R.Near k x y) : R.Le x (y + R.ofQ (invSucc k)) :=
  R.le_of_eventually _ _ (fun j => 4 * j + 3) fun j m hm => by
    have a1 := Q.le_add_of_abs_sub_le (h m)
    have a2 := Q.le_add_of_abs_sub_le (y.reg m (2 * m + 1))
    have hm1 : Q.Le (invSucc m) (invSucc (4 * j + 3)) := Q.invSucc_anti hm
    have hm2 : Q.Le (invSucc (2 * m + 1)) (invSucc (4 * j + 3)) := Q.invSucc_anti (le_two_succ_of hm)
    show Q.Le (x.seq m) ((y.seq (2 * m + 1) + invSucc k) + invSucc j)
    refine Q.le_trans (Q.le_trans a1 (Q.add_le_add a2 (Q.le_refl _))) ?_
    refine Q.le_of_eqv_of_le (show Q.Eqv ((y.seq (2 * m + 1) + invSucc k) +
        ((invSucc m + invSucc (2 * m + 1)) + (invSucc m + invSucc m)))
      ((y.seq (2 * m + 1) + (invSucc m + invSucc (2 * m + 1))) + (invSucc k + (invSucc m + invSucc m))) by
        generalize y.seq (2 * m + 1) = Y; generalize invSucc m = a; generalize invSucc (2 * m + 1) = b; pring)
      (Q.add_le_add (Q.le_refl _) ?_)
    refine Q.le_trans (Q.add_le_add (Q.add_le_add hm1 hm2) (Q.add_le_add hm1 hm1)) (Q.le_of_eqv ?_)
    show Q.Eqv ((invSucc (4 * j + 3) + invSucc (4 * j + 3)) + (invSucc (4 * j + 3) + invSucc (4 * j + 3))) (invSucc j)
    pring

/-- `x ≤ y + c` gives `x − c ≤ y`. -/
theorem R.sub_le_of_le_add {x y : R} {c : Q} (h : R.Le x (y + R.ofQ c)) : R.Le (x + -R.ofQ c) y :=
  R.le_of_le_of_eqv (R.add_le_add h (R.le_refl _))
    (RE.eqv [y] (e1 := .add (.add (.var 0) (.const c)) (.neg (.const c))) (e2 := .var 0) fun v =>
      show Q.Eqv ((v 0 + c) + -c) (v 0) by generalize v 0 = a; pring)

/-! ### The terms -/

/-- **`exp(−log(n+1)) = 1/(n+1)`.** -/
theorem R.exp_neg_lnatP (n : Nat) : R.Eqv (R.exp (-R.lnatP n)) (R.ofQ (invSucc n)) := by
  have e1 := R.exp_mul_exp_neg (R.lnatP n)
  have e2 := R.mul_respects (R.exp_lnatP n) (R.eqv_refl (R.exp (-R.lnatP n)))
  refine R.eqv_trans (RE.eqv [R.exp (-R.lnatP n)] (e1 := .var 0)
    (e2 := .mul (.const (invSucc n)) (.mul (.const (qn (n + 1))) (.var 0))) fun v =>
      show Q.Eqv (v 0) (invSucc n * (qn (n + 1) * v 0)) by generalize v 0 = a; pring) ?_
  refine R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.eqv_trans (R.eqv_symm e2) e1)) ?_
  exact RE.eqv [] (e1 := .mul (.const (invSucc n)) (.const 1)) (e2 := .const (invSucc n)) fun _ =>
    show Q.Eqv (invSucc n * 1) (invSucc n) by pring

/-- **`(n+1)^{−x} ≤ 1/(n+1)²`** for real `x ≥ 2`. -/
theorem R.exp_neg_le_sq {x : R} (h2 : R.Le (R.ofQ 2) x) (n : Nat) :
    R.Le (R.exp (-(x * R.lnatP n))) (R.ofQ (invSucc n * invSucc n)) := by
  have hL0 := R.lnatP_nonneg n
  have m : R.Le (R.lnatP n * R.ofQ 2) (R.lnatP n * x) := R.mul_le_mul_left hL0 h2
  have m' : R.Le (R.lnatP n + R.lnatP n) (x * R.lnatP n) :=
    R.le_of_eqv_of_le (RE.eqv [R.lnatP n] (e1 := .add (.var 0) (.var 0)) (e2 := .mul (.var 0) (.const 2)) fun v =>
      show Q.Eqv (v 0 + v 0) (v 0 * 2) by generalize v 0 = a; pring)
      (R.le_of_le_of_eqv m (R.mul_comm _ _))
  refine R.le_trans (R.exp_le_exp (R.le_of_le_of_eqv (R.neg_le_neg m') (RE.eqv [R.lnatP n]
    (e1 := .neg (.add (.var 0) (.var 0))) (e2 := .add (.neg (.var 0)) (.neg (.var 0))) fun v =>
      show Q.Eqv (-(v 0 + v 0)) (-v 0 + -v 0) by generalize v 0 = a; pring))) ?_
  refine R.le_of_eqv (R.eqv_trans (R.exp_add _ _) (R.eqv_trans (R.mul_respects (R.exp_neg_lnatP n) (R.exp_neg_lnatP n)) ?_))
  exact RE.eqv [] (e1 := .mul (.const (invSucc n)) (.const (invSucc n))) (e2 := .const (invSucc n * invSucc n))
    fun _ => Q.eqv_refl' _

/-- `0 ≤ E ≤ p`, `|c| ≤ 1`: `|E c + −(0 d)| ≤ p`. -/
theorem R.abs_prod_re {E c d : R} {p : Q} (h0 : R.Le (R.ofQ 0) E) (hE : R.Le E (R.ofQ p)) (hc : R.Le (R.abs c) (R.ofQ 1)) :
    R.Le (R.abs (E * c + -(R.ofQ 0 * d))) (R.ofQ p) := by
  have hp : Q.Le 0 p := R.le_of_ofQ_le (R.le_trans h0 hE)
  have hEa : R.Le (R.abs E) (R.ofQ p) :=
    R.abs_le_of_two (R.le_trans (R.ofQ_le (Q.le_of_eqv_of_le (show Q.Eqv (-p + 0) (-p) by pring)
      (Q.le_of_le_of_eqv (Q.add_le_add (Q.le_refl (-p)) hp) (show Q.Eqv (-p + p) 0 by pring)))) h0) hE
  refine R.le_trans (RE.le [E, c, d] (e1 := .abs (.add (.mul (.var 0) (.var 1)) (.neg (.mul (.const 0) (.var 2)))))
    (e2 := .mul (.abs (.var 0)) (.abs (.var 1))) fun v => Q.le_of_eqv (Q.eqv_trans' (Q.abs_respects
      (show Q.Eqv (v 0 * v 1 + -(0 * v 2)) (v 0 * v 1) by generalize v 0 = a; generalize v 1 = b; generalize v 2 = e; pring))
      (Q.abs_mul _ _))) ?_
  refine R.le_trans (R.mul_le_mul_left (R.abs_nonneg E) hc) ?_
  exact R.le_of_eqv_of_le (RE.eqv [R.abs E] (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0) fun v =>
    show Q.Eqv (v 0 * 1) (v 0) by generalize v 0 = a; pring) hEa

/-- `0 ≤ E ≤ p`, `|c| ≤ 1`: `|E c + 0 d| ≤ p`. -/
theorem R.abs_prod_im {E c d : R} {p : Q} (h0 : R.Le (R.ofQ 0) E) (hE : R.Le E (R.ofQ p)) (hc : R.Le (R.abs c) (R.ofQ 1)) :
    R.Le (R.abs (E * c + R.ofQ 0 * d)) (R.ofQ p) :=
  R.le_of_eqv_of_le (R.abs_respects (RE.eqv [E, c, d] (e1 := .add (.mul (.var 0) (.var 1)) (.mul (.const 0) (.var 2)))
    (e2 := .add (.mul (.var 0) (.var 1)) (.neg (.mul (.const 0) (.var 2)))) fun v =>
      show Q.Eqv (v 0 * v 1 + 0 * v 2) (v 0 * v 1 + -(0 * v 2)) by
        generalize v 0 = a; generalize v 1 = b; generalize v 2 = e; pring)) (R.abs_prod_re h0 hE hc)

namespace C

/-- **The term `(n+1)^{−s}`**: the character of the factor graph of `n + 1`. -/
def zt (s : C) (n : Nat) : C := cpow s (n + 1)

/-- **The partial sum of the first `N` terms.** -/
def zp (s : C) : Nat → C
  | 0 => zero
  | N + 1 => zp s N + zt s N

theorem zt_re_abs {s : C} (h2 : R.Le (R.ofQ 2) s.re) (n : Nat) :
    R.Le (R.abs (zt s n).re) (R.ofQ (invSucc n * invSucc n)) :=
  show R.Le (R.abs (R.exp (-(s.re * R.lnatP n)) * R.cos (-(s.im * R.lnatP n)) +
      -(R.ofQ 0 * R.sin (-(s.im * R.lnatP n))))) _ from
    R.abs_prod_re (R.exp_nonneg _) (R.exp_neg_le_sq h2 n) (R.abs_cos_le_one _)

theorem zt_im_abs {s : C} (h2 : R.Le (R.ofQ 2) s.re) (n : Nat) :
    R.Le (R.abs (zt s n).im) (R.ofQ (invSucc n * invSucc n)) :=
  show R.Le (R.abs (R.exp (-(s.re * R.lnatP n)) * R.sin (-(s.im * R.lnatP n)) +
      R.ofQ 0 * R.cos (-(s.im * R.lnatP n)))) _ from
    R.abs_prod_im (R.exp_nonneg _) (R.exp_neg_le_sq h2 n) (R.abs_sin_le_one _)

end C

/-! ### Telescoping -/

/-- `1/(N+2)² ≤ 1/(N+1) − 1/(N+2)`, at the index `k + 1 + d`. -/
theorem Q.tel (k d : Nat) : Q.Le (invSucc (k + 1 + d) * invSucc (k + 1 + d)) (invSucc (k + d) - invSucc (k + 1 + d)) :=
  Q.le_of_le_of_eqv (Q.le_add_of_nonneg_right (Q.mul_nonneg (Q.invSucc_nonneg (k + d))
      (Q.mul_nonneg (Q.invSucc_nonneg (k + 1 + d)) (Q.invSucc_nonneg (k + 1 + d)))))
    (show Q.Eqv (invSucc (k + 1 + d) * invSucc (k + 1 + d) + invSucc (k + d) * (invSucc (k + 1 + d) * invSucc (k + 1 + d)))
      (invSucc (k + d) - invSucc (k + 1 + d)) by pring)

/-- **Telescoping**: steps `|u N| ≤ 1/(N+1)²` give `|P(k+1+d) − P(k+1)| ≤ 1/(k+1) − 1/(k+d+1)`. -/
theorem R.tail_tel {P u : Nat → R} (hP : ∀ N, R.Eqv (P (N + 1)) (P N + u N))
    (hu : ∀ N, R.Le (R.abs (u N)) (R.ofQ (invSucc N * invSucc N))) (k : Nat) :
    ∀ d, R.Le (R.abs (P (k + 1 + d) + -P (k + 1))) (R.ofQ (invSucc k - invSucc (k + d)))
  | 0 => R.le_trans (RE.le [P (k + 1)] (e1 := .abs (.add (.var 0) (.neg (.var 0)))) (e2 := .const 0) fun v =>
      Q.le_of_eqv (Q.eqv_trans' (Q.abs_respects (show Q.Eqv (v 0 + -v 0) 0 by generalize v 0 = a; pring))
        (show Q.Eqv (Q.abs 0) 0 by decide)))
      (R.ofQ_le (Q.le_of_eqv (show Q.Eqv 0 (invSucc k - invSucc (k + 0)) by pring)))
  | d + 1 => by
    have ih := R.tail_tel hP hu k d
    have tri : R.Le (R.abs ((P (k + 1 + d) + u (k + 1 + d)) + -P (k + 1)))
        (R.abs (P (k + 1 + d) + -P (k + 1)) + R.abs (u (k + 1 + d))) :=
      RE.le [P (k + 1 + d), u (k + 1 + d), P (k + 1)] (e1 := .abs (.add (.add (.var 0) (.var 1)) (.neg (.var 2))))
        (e2 := .add (.abs (.add (.var 0) (.neg (.var 2)))) (.abs (.var 1))) fun v => by
          show Q.Le (Q.abs ((v 0 + v 1) + -v 2)) (Q.abs (v 0 + -v 2) + Q.abs (v 1))
          exact Q.le_of_eqv_of_le (Q.abs_respects (show Q.Eqv ((v 0 + -v 2) + v 1) ((v 0 + v 1) + -v 2) by
            generalize v 0 = a; generalize v 1 = b; generalize v 2 = c; pring)) (Q.abs_add_le _ _)
    refine R.le_trans (R.le_of_eqv_of_le (R.abs_respects (R.add_respects (hP (k + 1 + d)) (R.eqv_refl _))) tri) ?_
    refine R.le_trans (R.add_le_add ih (hu (k + 1 + d))) ?_
    refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (invSucc k - invSucc (k + d)))
      (.const (invSucc (k + 1 + d) * invSucc (k + 1 + d))))
      (e2 := .const ((invSucc k - invSucc (k + d)) + invSucc (k + 1 + d) * invSucc (k + 1 + d))) fun _ => Q.eqv_refl' _)) ?_
    refine R.ofQ_le (Q.le_trans (Q.add_le_add (Q.le_refl _) (Q.tel k d)) (Q.le_of_eqv ?_))
    show Q.Eqv ((invSucc k - invSucc (k + d)) + (invSucc (k + d) - invSucc (k + 1 + d))) (invSucc k - invSucc (k + (d + 1)))
    pring

theorem R.tail_tel' {P u : Nat → R} (hP : ∀ N, R.Eqv (P (N + 1)) (P N + u N))
    (hu : ∀ N, R.Le (R.abs (u N)) (R.ofQ (invSucc N * invSucc N))) (k d : Nat) :
    R.Le (R.abs (P (k + 1 + d) + -P (k + 1))) (R.ofQ (invSucc k)) :=
  R.le_trans (R.tail_tel hP hu k d) (R.ofQ_le (Q.le_of_le_of_eqv (Q.le_add_of_nonneg_right (Q.invSucc_nonneg (k + d)))
    (show Q.Eqv ((invSucc k - invSucc (k + d)) + invSucc (k + d)) (invSucc k) by pring)))

theorem le_split {i : Nat} {j : Nat} (h : i ≤ j) : ∃ d, i + d = j := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | step _ ih => obtain ⟨d, hd⟩ := ih; exact ⟨d + 1, congrArg Nat.succ hd⟩

theorem le_split1 {k : Nat} {i : Nat} (h : k + 1 ≤ i) : ∃ a, k + a + 1 = i := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | step _ ih => obtain ⟨a, ha⟩ := ih; exact ⟨a + 1, congrArg Nat.succ ha⟩

/-- **The partial sums are Cauchy**, with the modulus `μ k = k + 1`. -/
theorem R.tel_near {P u : Nat → R} (hP : ∀ N, R.Eqv (P (N + 1)) (P N + u N))
    (hu : ∀ N, R.Le (R.abs (u N)) (R.ofQ (invSucc N * invSucc N))) (k i j : Nat) (hi : k + 1 ≤ i) (hj : k + 1 ≤ j) :
    R.Near k (P i) (P j) := by
  obtain ⟨a, ha⟩ := le_split1 hi
  subst ha
  cases Nat.decLe (k + a + 1) j with
  | isTrue h =>
    obtain ⟨d, hd⟩ := le_split h
    subst hd
    exact R.near_symm (R.near_of_abs (R.le_trans (R.tail_tel' hP hu (k + a) d)
      (R.ofQ_le (Q.invSucc_anti (Nat.le_add_right k a)))))
  | isFalse h =>
    obtain ⟨b, hb⟩ := le_split1 hj
    subst hb
    obtain ⟨d, hd⟩ := le_split (Nat.le_of_lt (Nat.lt_of_not_le h))
    rw [← hd]
    exact R.near_of_abs (R.le_trans (R.tail_tel' hP hu (k + b) d) (R.ofQ_le (Q.invSucc_anti (Nat.le_add_right k b))))

/-- **The Cauchy sequence of the partial sums**, its modulus as data. -/
def R.telSeq {P u : Nat → R} (hP : ∀ N, R.Eqv (P (N + 1)) (P N + u N))
    (hu : ∀ N, R.Le (R.abs (u N)) (R.ofQ (invSucc N * invSucc N))) : CauchySeq where
  xs := P
  μ k := k + 1
  cauchy k i j hi hj := R.tel_near hP hu k i j hi hj

/-- **The limit within `1/(k+1)` of the partial sum `P(k+1)`.** -/
theorem R.telSeq_lo {P u : Nat → R} (hP : ∀ N, R.Eqv (P (N + 1)) (P N + u N))
    (hu : ∀ N, R.Le (R.abs (u N)) (R.ofQ (invSucc N * invSucc N))) (k : Nat) :
    R.Le (P (k + 1) + -R.ofQ (invSucc k)) (R.telSeq hP hu).lim :=
  R.sub_le_of_le_add (R.le_of_near (CauchySeq.lim_spec (R.telSeq hP hu) k (k + 1) (Nat.le_refl _)))

theorem R.telSeq_hi {P u : Nat → R} (hP : ∀ N, R.Eqv (P (N + 1)) (P N + u N))
    (hu : ∀ N, R.Le (R.abs (u N)) (R.ofQ (invSucc N * invSucc N))) (k : Nat) :
    R.Le (R.telSeq hP hu).lim (P (k + 1) + R.ofQ (invSucc k)) :=
  R.le_of_near (R.near_symm (CauchySeq.lim_spec (R.telSeq hP hu) k (k + 1) (Nat.le_refl _)))

/-! ### `ζ` on `Re s ≥ 2` -/

namespace C

/-- **`ζ(s) = Σ_{n ≥ 1} n^{−s}`** on `Re s ≥ 2`: the limits of the real and imaginary parts of the partial sums. -/
def zeta2 (s : C) (h2 : R.Le (R.ofQ 2) s.re) : C :=
  ⟨(R.telSeq (P := fun N => (zp s N).re) (u := fun N => (zt s N).re) (fun _ => R.eqv_refl _) (zt_re_abs h2)).lim,
   (R.telSeq (P := fun N => (zp s N).im) (u := fun N => (zt s N).im) (fun _ => R.eqv_refl _) (zt_im_abs h2)).lim⟩

/-- A box widened by `e` on every side. -/
def widen (b : TC.PBox) (e : Q) : TC.PBox := ((b.1.1 - e, b.1.2 + e), (b.2.1 - e, b.2.2 + e))

theorem lo_widen {a e : Q} {X Y : R} (h : R.Le (R.ofQ a) X) (h' : R.Le (X + -R.ofQ e) Y) : R.Le (R.ofQ (a - e)) Y :=
  R.le_trans (R.le_of_eqv_of_le (RE.eqv [] (e1 := .const (a - e)) (e2 := .add (.const a) (.neg (.const e))) fun _ =>
    show Q.Eqv (a - e) (a + -e) by pring) (R.add_le_add h (R.le_refl _))) h'

theorem hi_widen {a e : Q} {X Y : R} (h : R.Le X (R.ofQ a)) (h' : R.Le Y (X + R.ofQ e)) : R.Le Y (R.ofQ (a + e)) :=
  R.le_trans h' (R.le_of_le_of_eqv (R.add_le_add h (R.le_refl _))
    (RE.eqv [] (e1 := .add (.const a) (.const e)) (e2 := .const (a + e)) fun _ => Q.eqv_refl' _))

/-- **`ζ(s)` lies in the box of the first `k + 1` terms, widened by `1/(k+1)`.** -/
theorem zeta2_box {s : C} (h2 : R.Le (R.ofQ 2) s.re) {k : Nat} {b : TC.PBox} (hb : TC.InPB (zp s (k + 1)) b) :
    TC.InPB (zeta2 s h2) (widen b (invSucc k)) := by
  have r1 := R.telSeq_lo (P := fun N => (zp s N).re) (u := fun N => (zt s N).re) (fun _ => R.eqv_refl _) (zt_re_abs h2) k
  have r2 := R.telSeq_hi (P := fun N => (zp s N).re) (u := fun N => (zt s N).re) (fun _ => R.eqv_refl _) (zt_re_abs h2) k
  have i1 := R.telSeq_lo (P := fun N => (zp s N).im) (u := fun N => (zt s N).im) (fun _ => R.eqv_refl _) (zt_im_abs h2) k
  have i2 := R.telSeq_hi (P := fun N => (zp s N).im) (u := fun N => (zt s N).im) (fun _ => R.eqv_refl _) (zt_im_abs h2) k
  exact ⟨lo_widen hb.1 r1, hi_widen hb.2.1 r2, lo_widen hb.2.2.1 i1, hi_widen hb.2.2.2 i2⟩

/-! ### Box sums -/

/-- The sum of two boxes. -/
def pbAdd (b c : TC.PBox) : TC.PBox := ((b.1.1 + c.1.1, b.1.2 + c.1.2), (b.2.1 + c.2.1, b.2.2 + c.2.2))

def pbZero : TC.PBox := ((0, 0), (0, 0))

theorem ofQ_add_le {a b : Q} {X Y : R} (h1 : R.Le (R.ofQ a) X) (h2 : R.Le (R.ofQ b) Y) : R.Le (R.ofQ (a + b)) (X + Y) :=
  R.le_of_eqv_of_le (RE.eqv [] (e1 := .const (a + b)) (e2 := .add (.const a) (.const b)) fun _ => Q.eqv_refl' _)
    (R.add_le_add h1 h2)

theorem add_ofQ_le {a b : Q} {X Y : R} (h1 : R.Le X (R.ofQ a)) (h2 : R.Le Y (R.ofQ b)) : R.Le (X + Y) (R.ofQ (a + b)) :=
  R.le_of_le_of_eqv (R.add_le_add h1 h2) (RE.eqv [] (e1 := .add (.const a) (.const b)) (e2 := .const (a + b)) fun _ =>
    Q.eqv_refl' _)

/-- **Boxes add.** -/
theorem inPB_add {z w : C} {b c : TC.PBox} (hz : TC.InPB z b) (hw : TC.InPB w c) : TC.InPB (z + w) (pbAdd b c) :=
  ⟨ofQ_add_le hz.1 hw.1, add_ofQ_le hz.2.1 hw.2.1, ofQ_add_le hz.2.2.1 hw.2.2.1, add_ofQ_le hz.2.2.2 hw.2.2.2⟩

theorem inPB_zero : TC.InPB zero pbZero := ⟨R.le_refl _, R.le_refl _, R.le_refl _, R.le_refl _⟩

/-- `Σ_{n < N} f n`, boxwise. -/
def sumB (f : Nat → TC.PBox) : Nat → TC.PBox
  | 0 => pbZero
  | N + 1 => pbAdd (sumB f N) (f N)

/-- **The partial sum lies in the sum of the term boxes.** -/
theorem zp_box {s : C} {f : Nat → TC.PBox} : ∀ N, (∀ n, n < N → TC.InPB (zt s n) (f n)) → TC.InPB (zp s N) (sumB f N)
  | 0, _ => inPB_zero
  | N + 1, h => inPB_add (zp_box N fun n hn => h n (Nat.lt_succ_of_lt hn)) (h N (Nat.lt_succ_self N))

end C

end TDLean.PureReal
