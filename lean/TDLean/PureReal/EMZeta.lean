/-
  TDLean.PureReal.EMZeta -- **F6: `ζ` continued to `Re s ≥ 0` by Euler–Maclaurin, with no axioms at all.**

  * series with terms `|u_N| ≤ K/(N+1)²` (`K` a natural number): telescoping and a modulus `K(k+1) + 1` as data
    (`R.tail_telK`, `R.telSeqK`); a limit is bounded by any bound of its terms (`CauchySeq.lim_abs_le`), and the
    partial sums of `|u_m| ≤ q/(N₀+2+m)²` stay below `q/(N₀+1)` (`R.psum_tel`);
  * **`C.zetaE s … N₀`**: for `Re s ≥ 0`, `n1 s ≤ σ_S`, `s ≠ 1` (an apartness datum) and `N₀ + 2 ≥ σ_S + 2`,
    `ζ_E(s) = Σ_{n ≤ N₀} (n+1)^{−s} + (N₀+2)^{1−s}/(s−1) + ½(N₀+2)^{−s} + (s/12)(N₀+2)^{−s−1} + Σ_m e_{N₀+1+m}(s)`,
    the tail a limit with the modulus of F5 (`C.emterm_sq`);
  * **the tail bound** (`C.tailC_bound`): if `n1 e_{N₀+1+m} ≤ q/(N₀+2+m)²` for every `m`, the tail is at most
    `q/(N₀+1)` in each part.

  Guards: `TDLean/Audit/PureRealWave33.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.EMBound

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

/-! ### Series with terms `K/(N+1)²` -/

theorem Q.telK (K k d : Nat) : Q.Le (qn K * (invSucc k - invSucc (k + d)) + qn K * (invSucc (k + 1 + d) * invSucc (k + 1 + d)))
    (qn K * (invSucc k - invSucc (k + (d + 1)))) := by
  have t := Q.mul_le_mul (Q.ofNat_nonneg K) (Q.le_refl (qn K)) (Q.mul_nonneg (Q.invSucc_nonneg _) (Q.invSucc_nonneg _)) (Q.tel k d)
  refine Q.le_trans (Q.add_le_add (Q.le_refl _) t) (Q.le_of_eqv ?_)
  generalize qn K = c
  show Q.Eqv (c * (invSucc k - invSucc (k + d)) + c * (invSucc (k + d) - invSucc (k + 1 + d))) (c * (invSucc k - invSucc (k + (d + 1))))
  pring

theorem R.tail_telK {P u : Nat → R} {K : Nat} (hP : ∀ N, R.Eqv (P (N + 1)) (P N + u N))
    (hu : ∀ N, R.Le (R.abs (u N)) (R.ofQ (qn K * (invSucc N * invSucc N)))) (k : Nat) :
    ∀ d, R.Le (R.abs (P (k + 1 + d) + -P (k + 1))) (R.ofQ (qn K * (invSucc k - invSucc (k + d))))
  | 0 => R.le_trans (RE.le [P (k + 1)] (e1 := .abs (.add (.var 0) (.neg (.var 0)))) (e2 := .const 0) fun v =>
      Q.le_of_eqv (Q.eqv_trans' (Q.abs_respects (show Q.Eqv (v 0 + -v 0) 0 by generalize v 0 = a; pring))
        (show Q.Eqv (Q.abs 0) 0 by decide)))
      (R.ofQ_le (Q.le_of_eqv (show Q.Eqv 0 (qn K * (invSucc k - invSucc (k + 0))) by generalize qn K = c; pring)))
  | d + 1 => by
    have ih := R.tail_telK hP hu k d
    have tri : R.Le (R.abs ((P (k + 1 + d) + u (k + 1 + d)) + -P (k + 1)))
        (R.abs (P (k + 1 + d) + -P (k + 1)) + R.abs (u (k + 1 + d))) :=
      RE.le [P (k + 1 + d), u (k + 1 + d), P (k + 1)] (e1 := .abs (.add (.add (.var 0) (.var 1)) (.neg (.var 2))))
        (e2 := .add (.abs (.add (.var 0) (.neg (.var 2)))) (.abs (.var 1))) fun v => by
          show Q.Le (Q.abs ((v 0 + v 1) + -v 2)) (Q.abs (v 0 + -v 2) + Q.abs (v 1))
          exact Q.le_of_eqv_of_le (Q.abs_respects (show Q.Eqv ((v 0 + -v 2) + v 1) ((v 0 + v 1) + -v 2) by
            generalize v 0 = a; generalize v 1 = b; generalize v 2 = c; pring)) (Q.abs_add_le _ _)
    refine R.le_trans (R.le_of_eqv_of_le (R.abs_respects (R.add_respects (hP (k + 1 + d)) (R.eqv_refl _))) tri) ?_
    refine R.le_trans (R.add_le_add ih (hu (k + 1 + d))) ?_
    exact R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.const _) (.const _)) (e2 := .const _) fun _ => Q.eqv_refl' _))
      (R.ofQ_le (Q.telK K k d))

theorem R.tail_telK' {P u : Nat → R} {K : Nat} (hP : ∀ N, R.Eqv (P (N + 1)) (P N + u N))
    (hu : ∀ N, R.Le (R.abs (u N)) (R.ofQ (qn K * (invSucc N * invSucc N)))) (k d : Nat) :
    R.Le (R.abs (P (k + 1 + d) + -P (k + 1))) (R.ofQ (qn K * invSucc k)) :=
  R.le_trans (R.tail_telK hP hu k d) (R.ofQ_le (Q.mul_le_mul (Q.ofNat_nonneg K) (Q.le_refl _)
    (Q.sub_nonneg_of_le (Q.invSucc_anti (Nat.le_add_right k d))) (Q.le_of_le_of_eqv (Q.le_add_of_nonneg_right (Q.invSucc_nonneg (k + d)))
    (show Q.Eqv ((invSucc k - invSucc (k + d)) + invSucc (k + d)) (invSucc k) by pring))))

/-- **The partial sums are Cauchy**, with the modulus `K(k+1) + 1`. -/
theorem R.tel_nearK {P u : Nat → R} {K : Nat} (hP : ∀ N, R.Eqv (P (N + 1)) (P N + u N))
    (hu : ∀ N, R.Le (R.abs (u N)) (R.ofQ (qn K * (invSucc N * invSucc N)))) (k i j : Nat)
    (hi : K * (k + 1) + 1 ≤ i) (hj : K * (k + 1) + 1 ≤ j) : R.Near k (P i) (P j) := by
  have hb : ∀ a, Q.Le (qn K * invSucc (K * (k + 1) + a)) (invSucc k) := fun a =>
    Q.ofNat_mul_invSucc_le (Nat.le_trans (Nat.le_add_right _ a) (Nat.le_succ _))
  obtain ⟨a, ha⟩ := le_split1 hi
  subst ha
  cases Nat.decLe (K * (k + 1) + a + 1) j with
  | isTrue h =>
    obtain ⟨d, hd⟩ := le_split h
    subst hd
    exact R.near_symm (R.near_of_abs (R.le_trans (R.tail_telK' hP hu (K * (k + 1) + a) d) (R.ofQ_le (hb a))))
  | isFalse h =>
    obtain ⟨b, hb'⟩ := le_split1 hj
    subst hb'
    obtain ⟨d, hd⟩ := le_split (Nat.le_of_lt (Nat.lt_of_not_le h))
    rw [← hd]
    exact R.near_of_abs (R.le_trans (R.tail_telK' hP hu (K * (k + 1) + b) d) (R.ofQ_le (hb b)))

/-- **The Cauchy sequence of the partial sums**, its modulus as data. -/
def R.telSeqK {P u : Nat → R} {K : Nat} (hP : ∀ N, R.Eqv (P (N + 1)) (P N + u N))
    (hu : ∀ N, R.Le (R.abs (u N)) (R.ofQ (qn K * (invSucc N * invSucc N)))) : CauchySeq where
  xs := P
  μ k := K * (k + 1) + 1
  cauchy k i j hi hj := R.tel_nearK hP hu k i j hi hj

/-- `x ≤ y + c` and `y ≤ x + c` give `|x − y| ≤ c`. -/
theorem R.abs_sub_le_of {x y : R} {c : Q} (h1 : R.Le x (y + R.ofQ c)) (h2 : R.Le y (x + R.ofQ c)) :
    R.Le (R.abs (x + -y)) (R.ofQ c) :=
  R.abs_le_of_two
    (R.le_of_eqv_of_le (RE.eqv [] (e1 := .const (-c)) (e2 := .add (.add (.const 0) (.neg (.const c))) (.const 0)) fun _ =>
      show Q.Eqv (-c) (0 + -c + 0) by generalize c = a; pring)
      (R.le_trans (R.le_of_eqv_of_le (RE.eqv [x, y] (e1 := .add (.add (.const 0) (.neg (.const c))) (.const 0))
        (e2 := .add (.add (.var 1) (.neg (.const c))) (.neg (.var 1))) fun v => by
          show Q.Eqv (0 + -c + 0) (v 1 + -c + -v 1); generalize v 1 = b; generalize c = a; pring)
        (R.add_le_add (R.sub_le_of_le_add h2) (R.le_refl _)))
        (R.le_of_eqv (RE.eqv [x, y] (e1 := .add (.var 0) (.neg (.var 1))) (e2 := .add (.var 0) (.neg (.var 1))) fun _ => Q.eqv_refl' _))))
    (R.le_trans (R.add_le_add h1 (R.le_refl _)) (R.le_of_eqv (RE.eqv [y] (e1 := .add (.add (.var 0) (.const c)) (.neg (.var 0)))
      (e2 := .const c) fun v => show Q.Eqv (v 0 + c + -v 0) c by generalize v 0 = b; generalize c = a; pring)))

/-- **A limit is bounded by any bound of its terms.** -/
theorem CauchySeq.lim_abs_le (S : CauchySeq) {c : Q} (h : ∀ i, R.Le (R.abs (S.xs i)) (R.ofQ c)) :
    R.Le (R.abs S.lim) (R.ofQ c) :=
  R.le_of_le_add_small (c := 1) fun j => by
    have nr := CauchySeq.lim_spec S j (S.μ j) (Nat.le_refl _)
    have d := R.abs_sub_le_of (R.le_of_near (R.near_symm nr)) (R.le_of_near nr)
    have t : R.Le (R.abs S.lim) (R.abs (S.lim + -S.xs (S.μ j)) + R.abs (S.xs (S.μ j))) :=
      RE.le [S.lim, S.xs (S.μ j)] (e1 := .abs (.var 0)) (e2 := .add (.abs (.add (.var 0) (.neg (.var 1)))) (.abs (.var 1)))
        fun v => Q.le_of_eqv_of_le (Q.abs_respects (show Q.Eqv ((v 0 + -v 1) + v 1) (v 0) by
          generalize v 0 = a; generalize v 1 = b; pring)) (Q.abs_add_le _ _)
    refine R.le_trans t (R.le_trans (R.add_le_add d (h _)) (R.le_of_eqv ?_))
    exact RE.eqv [] (e1 := .add (.const (invSucc j)) (.const c)) (e2 := .add (.const c) (.mul (.const (qn 1)) (.const (invSucc j))))
      fun _ => show Q.Eqv (invSucc j + c) (c + qn 1 * invSucc j) by generalize c = a; pring

/-- **Partial sums of `|u_m| ≤ q/(N₀+2+m)²` stay below `q/(N₀+1)`.** -/
theorem R.psum_tel {P u : Nat → R} {q : Q} {N0 : Nat} (hq : Q.Le 0 q) (h0 : R.Eqv (P 0) (R.ofQ 0))
    (hP : ∀ M, R.Eqv (P (M + 1)) (P M + u M))
    (hu : ∀ m, R.Le (R.abs (u m)) (R.ofQ (q * (invSucc (N0 + 1 + m) * invSucc (N0 + 1 + m))))) :
    ∀ M, R.Le (R.abs (P M)) (R.ofQ (q * (invSucc N0 - invSucc (N0 + M))))
  | 0 => R.le_trans (R.le_of_eqv (R.eqv_trans (R.abs_respects h0) R.abs_zero_eqv))
      (R.ofQ_le (Q.le_of_eqv (show Q.Eqv 0 (q * (invSucc N0 - invSucc (N0 + 0))) by generalize q = a; pring)))
  | M + 1 => by
    have ih := R.psum_tel hq h0 hP hu M
    refine R.le_trans (R.le_of_eqv_of_le (R.abs_respects (hP M)) (R.abs_add_le _ _)) ?_
    refine R.le_trans (R.add_le_add ih (hu M)) (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.const _) (.const _))
      (e2 := .const (q * (invSucc N0 - invSucc (N0 + M)) + q * (invSucc (N0 + 1 + M) * invSucc (N0 + 1 + M))))
      fun _ => Q.eqv_refl' _)) (R.ofQ_le ?_))
    refine Q.le_trans (Q.add_le_add (Q.le_refl _) (Q.mul_le_mul hq (Q.le_refl _) (Q.mul_nonneg (Q.invSucc_nonneg _)
      (Q.invSucc_nonneg _)) (Q.tel N0 M))) (Q.le_of_eqv ?_)
    generalize q = a
    show Q.Eqv (a * (invSucc N0 - invSucc (N0 + M)) + a * (invSucc (N0 + M) - invSucc (N0 + 1 + M))) (a * (invSucc N0 - invSucc (N0 + (M + 1))))
    pring

theorem R.psum_tel' {P u : Nat → R} {q : Q} {N0 : Nat} (hq : Q.Le 0 q) (h0 : R.Eqv (P 0) (R.ofQ 0))
    (hP : ∀ M, R.Eqv (P (M + 1)) (P M + u M))
    (hu : ∀ m, R.Le (R.abs (u m)) (R.ofQ (q * (invSucc (N0 + 1 + m) * invSucc (N0 + 1 + m))))) (M : Nat) :
    R.Le (R.abs (P M)) (R.ofQ (q * invSucc N0)) :=
  R.le_trans (R.psum_tel hq h0 hP hu M) (R.ofQ_le (Q.mul_le_mul hq (Q.le_refl _)
    (Q.sub_nonneg_of_le (Q.invSucc_anti (Nat.le_add_right N0 M))) (Q.le_of_le_of_eqv
      (Q.le_add_of_nonneg_right (Q.invSucc_nonneg (N0 + M)))
      (show Q.Eqv ((invSucc N0 - invSucc (N0 + M)) + invSucc (N0 + M)) (invSucc N0) by pring))))

/-! ### `ζ` by Euler–Maclaurin -/

namespace C

/-- `Σ_{m < M} f m`. -/
def esum (f : Nat → C) : Nat → C
  | 0 => zero
  | M + 1 => esum f M + f M

/-- The corrections at `N₀ + 1`: `(N₀+2)^{1−s}/(s−1) + ½(N₀+2)^{−s} + (s/12)(N₀+2)^{−s−1}`. -/
def corrE (s : C) (a : CApart (s + -one)) (N0 : Nat) : C :=
  zt (s + -one) (N0 + 1) * inv (s + -one) a + ofR (R.ofQ (invSucc 1)) * zt s (N0 + 1)
    + (s * ofR (R.ofQ (invSucc 11))) * zt (s + one) (N0 + 1)

/-- **The tail** `Σ_m e_{N₀+1+m}(s)`, given a bound `K/(m+1)²` of its terms. -/
def tailC (s : C) (a : CApart (s + -one)) (N0 K : Nat)
    (hu : ∀ m, R.Le (n1 (emterm s a (N0 + 1 + m))) (R.ofQ (qn K * (invSucc m * invSucc m)))) : C :=
  ⟨(R.telSeqK (P := fun M => (esum (fun m => emterm s a (N0 + 1 + m)) M).re) (u := fun m => (emterm s a (N0 + 1 + m)).re)
      (fun _ => R.eqv_refl _) (fun m => R.le_trans (re_le_n1 _) (hu m))).lim,
   (R.telSeqK (P := fun M => (esum (fun m => emterm s a (N0 + 1 + m)) M).im) (u := fun m => (emterm s a (N0 + 1 + m)).im)
      (fun _ => R.eqv_refl _) (fun m => R.le_trans (im_le_n1 _) (hu m))).lim⟩

theorem Kd_nonneg {s : C} {σS : Q} (h0 : Q.Le 0 σS) (hS : R.Le (n1 s) (R.ofQ σS)) (c : Nat) : Q.Le 0 (Kd σS c) := by
  have hc : Q.Le 0 (σS + 2) := Q.le_trans (by decide) (two_le_S2 h0 hS)
  have hB : Q.Le 0 (cB σS) := Q.le_trans (aB_nn h0 hS) (le_cB_A h0 hS)
  exact Q.mul_nonneg (Q.mul_nonneg (Q.add_nonneg h0 (by decide)) (Q.ofNat_nonneg _)) (Q.mul_nonneg (by decide)
    (Q.mul_nonneg (Q.mul_nonneg hB (by decide)) (Q.mul_nonneg (Q.mul_nonneg (Q.mul_nonneg (Q.mul_nonneg hc hc) hc) hc) hc)))

/-- The terms of the tail are summable: `n1 e_{N₀+1+m} ≤ ⌈K_d⌉/(m+1)²`. -/
theorem emtail_hu {s : C} {σS : Q} (h0 : Q.Le 0 σS) (hS : R.Le (n1 s) (R.ofQ σS)) (hσ : R.Le (R.ofQ 0) s.re)
    (a : CApart (s + -one)) {N0 : Nat} (hN : Q.Le (σS + 2) (qn (N0 + 2))) (m : Nat) :
    R.Le (n1 (emterm s a (N0 + 1 + m))) (R.ofQ (qn (Q.ceilQ (Kd σS a.c)) * (invSucc m * invSucc m))) := by
  have hn : Q.Le (σS + 2) (qn (N0 + 1 + m + 1)) :=
    Q.le_trans hN (Q.ofZ_le (Z.ofNat_le (Nat.succ_le_succ (Nat.le_trans (Nat.le_refl (N0 + 1)) (Nat.le_add_right _ m)))))
  refine R.le_trans (emterm_sq h0 hS hσ a hn) (R.ofQ_le (Q.mul_le_mul (Kd_nonneg h0 hS a.c)
    (Q.le_trans (Q.le_abs_self _) (Q.abs_le_ceil _)) (Q.mul_nonneg (Q.invSucc_nonneg _) (Q.invSucc_nonneg _))
    (Q.mul_le_mul (Q.invSucc_nonneg _) (Q.invSucc_anti (Nat.le_add_left m _)) (Q.invSucc_nonneg _) (Q.invSucc_anti (Nat.le_add_left m _)))))

/-- **`ζ` by Euler–Maclaurin**, for `Re s ≥ 0`, `n1 s ≤ σ_S`, `s ≠ 1`, and a cut `N₀ + 2 ≥ σ_S + 2`:
`Σ_{n ≤ N₀} (n+1)^{−s} + (N₀+2)^{1−s}/(s−1) + ½(N₀+2)^{−s} + (s/12)(N₀+2)^{−s−1} + Σ_m e_{N₀+1+m}(s)`. -/
def zetaE (s : C) {σS : Q} (h0 : Q.Le 0 σS) (hS : R.Le (n1 s) (R.ofQ σS)) (hσ : R.Le (R.ofQ 0) s.re)
    (a : CApart (s + -one)) (N0 : Nat) (hN : Q.Le (σS + 2) (qn (N0 + 2))) : C :=
  zp s (N0 + 1) + corrE s a N0 + tailC s a N0 _ (emtail_hu h0 hS hσ a hN)

/-- **The tail bound**: terms `n1 e_{N₀+1+m} ≤ q/(N₀+2+m)²` give a tail of at most `q/(N₀+1)` in each part. -/
theorem tailC_bound {s : C} {a : CApart (s + -one)} {N0 K : Nat}
    (hu : ∀ m, R.Le (n1 (emterm s a (N0 + 1 + m))) (R.ofQ (qn K * (invSucc m * invSucc m)))) {q : Q} (hq : Q.Le 0 q)
    (hb : ∀ m, R.Le (n1 (emterm s a (N0 + 1 + m))) (R.ofQ (q * (invSucc (N0 + 1 + m) * invSucc (N0 + 1 + m))))) :
    R.Le (R.abs (tailC s a N0 K hu).re) (R.ofQ (q * invSucc N0)) ∧
    R.Le (R.abs (tailC s a N0 K hu).im) (R.ofQ (q * invSucc N0)) :=
  ⟨CauchySeq.lim_abs_le _ fun i => R.psum_tel' (P := fun M => (esum (fun m => emterm s a (N0 + 1 + m)) M).re) (u := fun m => (emterm s a (N0 + 1 + m)).re) hq (R.eqv_refl _)
      (fun _ => R.eqv_refl _) (fun m => R.le_trans (re_le_n1 _) (hb m)) i,
   CauchySeq.lim_abs_le _ fun i => R.psum_tel' (P := fun M => (esum (fun m => emterm s a (N0 + 1 + m)) M).im) (u := fun m => (emterm s a (N0 + 1 + m)).im) hq (R.eqv_refl _)
      (fun _ => R.eqv_refl _) (fun m => R.le_trans (im_le_n1 _) (hb m)) i⟩

end C

end TDLean.PureReal
