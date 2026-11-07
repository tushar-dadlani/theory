/-
  TDLean.PureReal.CXi -- **H96: the strip identity, Riemann's `ξ`, and `ξ(s̄) = conj ξ(s)`, with no axioms at all**
  (the parts of `TDLean.Constructive.CxStripId` missing from H91, and of `CxXi`, `CxZetaConj`, `CxXiConj` the RH
  chain uses).
  * **The strip identity** `π^{−w}Γ(w)ζ_C(2w) = Λ(w)` for `Re w ≥ 1/(j+1)`, `n1 w ≤ S`, `n1 (w − 1/2) ≥ 1/(k+1)`
    (**`C.strip_identity`**, **`C.zeta_strip`**): the zeros of `H` spread from `Re w ≥ 3/4` along the two-leg path
    `C.Pth` (`C.path_good`, `C.path_step`, `C.start_zero`, `C.end_close`) by `C.chain_spread`. The H91 file
    `CStripId` stops before this part (after `C.c0`); it is completed here.
  * **`ξ(2w) = 2w(w − 1/2)Λ₀(w) + 1/2`** (`C.Xi`), symmetric (`C.Xi_symm`), `ξ = s(s−1)/2 · Λ` (`C.Xi_eq`) and
    `ξ = s(s−1)/2 · π^{−s/2}Γ(s/2)ζ_C(s)` on the strip (`C.Xi_strip`).
  * **Conjugation** through sums, products, `exp`, limits `dLim` (`C.cj_lim`, `C.cj_dLim`) and the integrals
    `HInt` (`C.cj_HInt`), so `conj ξ(w) = ξ(w̄)` (`C.cj_Xi`) and `Ξ(t) = ξ(1/2 + it)` is real (`C.Xi_line`).
  Changed from the original: the ramp `C.rr` vanishes only up to `Q.Eqv` (H91's `C.rr_zero`), so `C.rr_end` is an
  equivalence and the path lemmas rewrite with `Q.Eqv` instead of `=`; the sign `C.sgn` is used through
  `C.sgn_one`, `C.sgn_mone`.

  Guards: `TDLean/Audit/PureRealWave136.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CGammaLeft
import TDLean.PureReal.CLogC

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

/-! ## The path (the rest of `CxStripId`) -/

theorem le_of_eq_add {a b c : Nat} (e : b = a + c) : a ≤ b := by
  rw [e]; exact Nat.le_add_right _ _

/-- The sign of `y` (`+1` for `y ≥ 0`). -/
abbrev sgn (y : Q) : Q := if Q.Le 0 y then 1 else -1

theorem sgn_one {y : Q} (h : Q.Le 0 y) : Q.Eqv (sgn y) 1 := by
  unfold sgn; rw [if_pos h]; exact Q.eqv_refl' _

theorem sgn_mone {y : Q} (h : ¬ Q.Le 0 y) : Q.Eqv (sgn y) (-1) := by
  unfold sgn; rw [if_neg h]; exact Q.eqv_refl' _

/-- **`|y + σr| = |y| + r`** for `r ≥ 0`, `σ` the sign of `y`. -/
theorem sgn_abs (y r : Q) (hr : Q.Le 0 r) :
    R.Eqv (R.abs (R.ofQ (y + sgn y * r))) (R.abs (R.ofQ y) + R.ofQ r) := by
  match Q.decLe 0 y with
  | isTrue h =>
    have e1 : R.Eqv (R.ofQ (y + sgn y * r)) (R.ofQ y + R.ofQ r) :=
      R.eqv_trans (R.ofQ_eqv (Q.add_respects (Q.eqv_refl' y) (Q.eqv_trans' (Q.mul_respects (sgn_one h)
        (Q.eqv_refl' r)) (Q.one_mul r)))) (ofQ_add' y r)
    have h1 : R.Le (R.ofQ 0) (R.ofQ (y + sgn y * r)) :=
      R.le_of_le_of_eqv (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0)
        (e2 := .add (.const 0) (.const 0)) fun _ => show Q.Eqv 0 (0 + 0) by decide))
        (R.add_le_add (R.ofQ_le h) (R.ofQ_le hr))) (R.eqv_symm e1)
    exact R.eqv_trans (R.abs_of_nonneg' h1) (R.eqv_trans e1 (R.add_respects
      (R.eqv_symm (R.abs_of_nonneg' (R.ofQ_le h))) (R.eqv_refl _)))
  | isFalse h =>
    have hy : Q.Le y 0 := Q.le_of_lt (Q.lt_of_not_le h)
    have e1 : R.Eqv (R.ofQ (y + sgn y * r)) (R.ofQ y + -R.ofQ r) :=
      R.eqv_trans (R.ofQ_eqv (Q.add_respects (Q.eqv_refl' y) (Q.eqv_trans' (Q.mul_respects (sgn_mone h)
        (Q.eqv_refl' r)) (show Q.Eqv (-1 * r) (-r) by pring)))) (ofQ_sub y r)
    have h1 : R.Le (R.ofQ (y + sgn y * r)) (R.ofQ 0) :=
      R.le_of_eqv_of_le e1 (R.le_trans (R.add_le_add (R.ofQ_le hy) (R.neg_le_neg
        (R.ofQ_le hr))) (R.le_of_eqv (RE.eqv [] (e1 := .add (.const 0) (.neg (.const 0)))
          (e2 := .const 0) fun _ => show Q.Eqv (0 + -0) 0 by decide)))
    exact R.eqv_trans (R.abs_of_nonpos' h1) (R.eqv_trans (R.neg_respects e1) (R.eqv_trans
      (RE.eqv [R.ofQ y, R.ofQ r] (e1 := .neg (.add (.var 0) (.neg (.var 1))))
        (e2 := .add (.neg (.var 0)) (.var 1)) fun v => by
          show Q.Eqv (-(v 0 + -v 1)) (-v 0 + v 1)
          generalize v 0 = a; generalize v 1 = b; pring)
      (R.add_respects (R.eqv_symm (R.abs_of_nonpos' (R.ofQ_le hy))) (R.eqv_refl _))))

theorem sgn_mul_abs (y a : Q) : R.Eqv (R.abs (R.ofQ (sgn y * a))) (R.abs (R.ofQ a)) := by
  match Q.decLe 0 y with
  | isTrue h =>
    exact R.abs_respects (R.ofQ_eqv (Q.eqv_trans' (Q.mul_respects (sgn_one h) (Q.eqv_refl' a)) (Q.one_mul a)))
  | isFalse h =>
    exact R.eqv_trans (R.abs_respects (R.eqv_trans (R.ofQ_eqv (Q.eqv_trans' (Q.mul_respects (sgn_mone h)
      (Q.eqv_refl' a)) (show Q.Eqv (-1 * a) (-a) by pring)))
      (RE.eqv [] (e1 := .const (-a)) (e2 := .neg (.const a)) fun _ => Q.eqv_refl' _))) (R.abs_neg_eqv _)

theorem rr_le1 {d c : Q} (hd : Q.Le 0 d) (hc : Q.Le c 1) (i : Nat) : Q.Le (rr d c i) 1 := by
  unfold rr Q.max
  cases Q.decLe 0 (c + -(qn i * d)) with
  | isTrue _ =>
    exact Q.le_trans (Q.le_trans (Q.add_le_add (Q.le_refl c) (Q.neg_le_neg' (Q.mul_nonneg (Q.ofNat_nonneg i)
      hd))) (Q.le_of_eqv (show Q.Eqv (c + -0) c by pring))) hc
  | isFalse _ => exact show Q.Le 0 1 by decide

theorem rr_end {d c : Q} {I i : Nat} (hd : Q.Le 0 d) (hId : Q.Eqv (qn I * d) 1) (hc : Q.Le c 1)
    (hi : I ≤ i) : Q.Eqv (rr d c i) 0 := by
  have h1 : Q.Le 1 (qn i * d) := Q.le_trans (Q.le_of_eqv (Q.eqv_symm' hId)) (Q.le_trans (Q.le_of_eqv (Q.mul_comm _ _))
    (Q.le_trans (Q.mul_le_mul_left' hd (Q.ofZ_le (Z.ofNat_le hi))) (Q.le_of_eqv (Q.mul_comm _ _))))
  exact rr_zero (Q.le_trans (Q.add_le_add hc (Q.neg_le_neg' h1)) (Q.le_of_eqv (show Q.Eqv (1 + -1) 0 by decide)))

theorem rr_one0 (d : Q) : Q.Eqv (rr d 1 0) 1 := by
  unfold rr Q.max
  cases Q.decLe 0 (1 + -(qn 0 * d)) with
  | isTrue _ => show Q.Eqv (1 + -(qn 0 * d)) 1; pring
  | isFalse h =>
    exact absurd (Q.le_of_le_of_eqv (show Q.Le 0 1 by decide) (show Q.Eqv 1 (1 + -(qn 0 * d)) by pring)) h

/-- **The path**: `(x + r(1 − x, i), y + σ r(1, i − I))`. -/
abbrev Pth (d x y : Q) (I i : Nat) : Q × Q := (x + rr d (1 + -x) i, y + sgn y * rr d 1 (i - I))

theorem one_minus_le {x : Q} (hx : Q.Le 0 x) : Q.Le (1 + -x) 1 :=
  Q.le_trans (Q.add_le_add (Q.le_refl 1) (Q.neg_le_neg' hx)) (Q.le_of_eqv (show Q.Eqv (1 + -0) 1 by decide))

theorem path_good {L S I : Nat} {e d x y : Q} (hd : Q.Le 0 d) (hId : Q.Eqv (qn I * d) 1)
    (hx0 : Q.Le 0 x) (he : Q.Le 0 e) (hL1 : Q.Le (invSucc L + -e) 1)
    (hx1 : R.Le (R.ofQ (invSucc L + -e)) (R.ofQ x))
    (hxy : R.Le (R.abs (R.ofQ x) + R.abs (R.ofQ y)) (R.ofQ (qn S + e)))
    (hh : R.Le (R.ofQ (invSucc L + -e)) (R.abs (R.ofQ x + -R.ofQ (invSucc 1)) + R.abs (R.ofQ y)))
    (i : Nat) : GoodC L S L e (Pth d x y I i).1 (Pth d x y I i).2 := by
  show GoodC L S L e (x + rr d (1 + -x) i) (y + sgn y * rr d 1 (i - I))
  have hr'0 := rr_nonneg d 1 (i - I)
  have hr'1 := rr_le1 hd (Q.le_refl 1) (i - I)
  have ecy := sgn_abs y _ hr'0
  have hr0 := rr_nonneg d (1 + -x) i
  have hr1 := rr_le1 hd (one_minus_le hx0) i
  have hend : I ≤ i → Q.Eqv (rr d (1 + -x) i) 0 := fun hi => rr_end hd hId (one_minus_le hx0) hi
  generalize rr d (1 + -x) i = r at hr0 hr1 hend ⊢
  have ecx : R.Eqv (R.ofQ (x + r)) (R.ofQ x + R.ofQ r) := ofQ_add' _ _
  refine ⟨?_, ?_, ?_⟩
  · exact R.le_trans hx1 (R.le_of_le_of_eqv (R.le_trans (R.le_of_eqv (add_zero_sid _))
      (R.add_le_add (R.le_refl _) (R.ofQ_le hr0))) (R.eqv_symm ecx))
  · have a1 : R.Le (R.abs (R.ofQ (x + r))) (R.abs (R.ofQ x) + R.ofQ 1) :=
      R.le_of_eqv_of_le (R.abs_respects ecx) (R.le_trans (R.abs_add_le _ _)
        (R.add_le_add (R.le_refl _) (R.le_of_eqv_of_le (R.abs_of_nonneg' (R.ofQ_le hr0)) (R.ofQ_le hr1))))
    have a2 : R.Le (R.abs (R.ofQ (y + sgn y * rr d 1 (i - I)))) (R.abs (R.ofQ y) + R.ofQ 1) :=
      R.le_of_eqv_of_le ecy (R.add_le_add (R.le_refl _) (R.ofQ_le hr'1))
    refine R.le_trans (R.add_le_add a1 a2) (R.le_trans (R.le_of_eqv (RE.eqv [R.abs (R.ofQ x), R.abs (R.ofQ y)]
      (e1 := .add (.add (.var 0) (.const 1)) (.add (.var 1) (.const 1)))
      (e2 := .add (.add (.var 0) (.var 1)) (.const 2)) fun v => by
        show Q.Eqv (v 0 + 1 + (v 1 + 1)) (v 0 + v 1 + 2)
        generalize v 0 = a; generalize v 1 = b; pring)) (R.le_trans
        (R.add_le_add hxy (R.le_refl _)) (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (qn S + e)) (.const 2))
          (e2 := .const (qn (S + 2) + e)) fun _ => show Q.Eqv (qn S + e + 2) (qn (S + 2) + e) by pring))))
  · match Nat.decLe I i with
    | isTrue hi =>
      have h0 := hend hi
      have ex : R.Eqv (R.abs (R.ofQ (x + r) + -R.ofQ (invSucc 1))) (R.abs (R.ofQ x + -R.ofQ (invSucc 1))) :=
        R.abs_respects (R.add_respects (R.ofQ_eqv (Q.eqv_trans' (Q.add_respects (Q.eqv_refl' x) h0)
          (show Q.Eqv (x + 0) x by pring))) (R.eqv_refl _))
      have hy : R.Le (R.abs (R.ofQ y)) (R.abs (R.ofQ (y + sgn y * rr d 1 (i - I)))) :=
        R.le_of_le_of_eqv (R.le_trans (R.le_of_eqv (add_zero_sid _)) (R.add_le_add (R.le_refl _)
          (R.ofQ_le hr'0))) (R.eqv_symm ecy)
      exact R.le_trans hh (R.add_le_add (R.le_of_eqv (R.eqv_symm ex)) hy)
    | isFalse hi =>
      have hz : i - I = 0 := TDLean.Factor.Pure.sub_eq_zero_of_le' (Nat.le_of_lt (Nat.lt_of_not_le hi))
      rw [hz] at ecy ⊢
      have h1 : R.Le (R.ofQ 1) (R.abs (R.ofQ y) + R.ofQ (rr d 1 0)) :=
        R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 1) (e2 := .add (.const 0) (.const 1))
          fun _ => show Q.Eqv 1 (0 + 1) by decide))
          (R.add_le_add (R.abs_nonneg _) (R.le_of_eqv (R.ofQ_eqv (Q.eqv_symm' (rr_one0 d)))))
      have hcy := R.le_of_le_of_eqv h1 (R.eqv_symm ecy)
      exact R.le_trans (R.ofQ_le hL1) (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 1)
        (e2 := .add (.const 0) (.const 1)) fun _ => show Q.Eqv 1 (0 + 1) by decide)) (R.add_le_add (R.abs_nonneg _) hcy))

theorem absdiff (a b : Q) : R.Eqv (R.abs (R.ofQ a + -R.ofQ b)) (R.ofQ (Q.abs (a - b))) :=
  RE.eqv [] (e1 := .abs (.add (.const a) (.neg (.const b)))) (e2 := .const (Q.abs (a - b)))
    fun _ => Q.abs_respects (show Q.Eqv (a + -b) (a - b) from Q.eqv_refl' _)

theorem rr_step_R (d c : Q) (hd : Q.Le 0 d) (i : Nat) :
    R.Le (R.abs (R.ofQ (rr d c (i + 1)) + -R.ofQ (rr d c i))) (R.ofQ d) :=
  R.le_of_eqv_of_le (absdiff _ _) (R.le_trans (R.ofQ_le (rr_step d c i)) (R.le_of_eqv
    (R.eqv_trans (R.eqv_symm (R.abs_ofQ_eqv d)) (R.abs_of_nonneg' (R.ofQ_le hd)))))

theorem path_step {d x y : Q} (hd : Q.Le 0 d) (I i : Nat) :
    R.Le (n1 (ctr (Pth d x y I (i + 1)).1 (Pth d x y I (i + 1)).2 + -ctr (Pth d x y I i).1 (Pth d x y I i).2))
      (R.ofQ (d + d)) := by
  change R.Le (R.abs (R.ofQ (x + rr d (1 + -x) (i + 1)) + -R.ofQ (x + rr d (1 + -x) i)) +
    R.abs (R.ofQ (y + sgn y * rr d 1 (i + 1 - I)) + -R.ofQ (y + sgn y * rr d 1 (i - I)))) _
  have hx : R.Le (R.abs (R.ofQ (x + rr d (1 + -x) (i + 1)) + -R.ofQ (x + rr d (1 + -x) i))) (R.ofQ d) :=
    R.le_of_eqv_of_le (R.abs_respects (RE.eqv [] (e1 := .add (.const (x + rr d (1 + -x) (i + 1)))
      (.neg (.const (x + rr d (1 + -x) i)))) (e2 := .add (.const (rr d (1 + -x) (i + 1)))
        (.neg (.const (rr d (1 + -x) i)))) fun _ => by
          show Q.Eqv (x + rr d (1 + -x) (i + 1) + -(x + rr d (1 + -x) i)) (rr d (1 + -x) (i + 1) + -rr d (1 + -x) i)
          generalize rr d (1 + -x) (i + 1) = a; generalize rr d (1 + -x) i = b; pring))
      (rr_step_R d _ hd i)
  have hy : R.Le (R.abs (R.ofQ (y + sgn y * rr d 1 (i + 1 - I)) + -R.ofQ (y + sgn y * rr d 1 (i - I))))
      (R.ofQ d) := by
    match Nat.decLe (i + 1) I with
    | isTrue hi =>
      rw [TDLean.Factor.Pure.sub_eq_zero_of_le' hi, TDLean.Factor.Pure.sub_eq_zero_of_le' (Nat.le_of_succ_le hi)]
      exact R.le_of_eqv_of_le (R.eqv_trans (R.abs_respects (R.self_sub_eqv _)) R.abs_zero_eqv) (R.ofQ_le hd)
    | isFalse hi =>
      have hIi : I ≤ i := Nat.le_of_lt_succ (Nat.lt_of_not_le hi)
      have e0 : i + 1 - I = (i - I) + 1 := by
        have w := TDLean.Factor.Pure.add_sub_of_le' hIi
        generalize i - I = n at w ⊢
        subst w
        exact add_sub_cancel_left' I (n + 1)
      rw [e0]
      generalize i - I = n
      have e : R.Eqv (R.ofQ (y + sgn y * rr d 1 (n + 1)) + -R.ofQ (y + sgn y * rr d 1 n))
          (R.ofQ (sgn y * (rr d 1 (n + 1) + -rr d 1 n))) :=
        RE.eqv [] (e1 := .add (.const (y + sgn y * rr d 1 (n + 1))) (.neg (.const (y + sgn y * rr d 1 n))))
          (e2 := .const (sgn y * (rr d 1 (n + 1) + -rr d 1 n))) fun _ => by
            show Q.Eqv (y + sgn y * rr d 1 (n + 1) + -(y + sgn y * rr d 1 n)) (sgn y * (rr d 1 (n + 1) + -rr d 1 n))
            generalize rr d 1 (n + 1) = a; generalize rr d 1 n = b; generalize sgn y = σ; pring
      exact R.le_of_eqv_of_le (R.eqv_trans (R.abs_respects e) (R.eqv_trans (sgn_mul_abs y _)
        (R.abs_respects (RE.eqv [] (e1 := .const (rr d 1 (n + 1) + -rr d 1 n))
          (e2 := .add (.const (rr d 1 (n + 1))) (.neg (.const (rr d 1 n)))) fun _ => Q.eqv_refl' _))))
        (rr_step_R d 1 hd n)
  exact R.le_trans (R.add_le_add hx hy) (R.le_of_eqv (R.eqv_symm (ofQ_add' _ _)))

/-- The facts about the rational approximation `(x, y)` of `w ∈ FD j S k`. -/
theorem approx_facts {j S k : Nat} {w : C} (hw : FD j S k w) {L : Nat} (hL : j ≤ L) (hL' : k ≤ L)
    {x y δ e : Q} (ex : R.Le (R.abs (w.re + -R.ofQ x)) (R.ofQ δ))
    (ey : R.Le (R.abs (w.im + -R.ofQ y)) (R.ofQ δ)) (hδe : Q.Le (δ + δ) e) (hδ0 : Q.Le 0 δ) :
    R.Le (R.ofQ (invSucc L + -e)) (R.ofQ x) ∧
    R.Le (R.abs (R.ofQ x) + R.abs (R.ofQ y)) (R.ofQ (qn S + e)) ∧
    R.Le (R.ofQ (invSucc L + -e)) (R.abs (R.ofQ x + -R.ofQ (invSucc 1)) + R.abs (R.ofQ y)) := by
  have hδ : Q.Le δ e := Q.le_trans (Q.le_add_of_nonneg_right hδ0) hδe
  refine ⟨?_, ?_, ?_⟩
  · exact R.le_trans (R.le_of_eqv (ofQ_sub _ _)) (R.le_trans (R.add_le_add (R.le_trans (R.ofQ_le
      (Q.invSucc_anti hL)) hw.1) (R.neg_le_neg (R.ofQ_le hδ))) (lo_of_abs ex))
  · have a1 := R.le_trans (abs_up (R.ofQ x) w.re) (R.add_le_add (R.le_refl _)
      (R.le_of_eqv_of_le (R.abs_sub_comm' _ _) ex))
    have a2 := R.le_trans (abs_up (R.ofQ y) w.im) (R.add_le_add (R.le_refl _)
      (R.le_of_eqv_of_le (R.abs_sub_comm' _ _) ey))
    refine R.le_trans (R.add_le_add a1 a2) (R.le_trans (R.le_of_eqv (RE.eqv [R.abs w.re, R.abs w.im]
      (e1 := .add (.add (.var 0) (.const δ)) (.add (.var 1) (.const δ)))
      (e2 := .add (.add (.var 0) (.var 1)) (.const (δ + δ))) fun v => by
        show Q.Eqv (v 0 + δ + (v 1 + δ)) (v 0 + v 1 + (δ + δ))
        generalize v 0 = a; generalize v 1 = b; pring))
      (R.le_trans (R.add_le_add hw.2.1 (R.ofQ_le hδe)) (R.le_of_eqv (R.eqv_symm (ofQ_add' _ _)))))
  · have b1 := abs_down (R.ofQ x + -R.ofQ (invSucc 1)) (w.re + -R.ofQ (invSucc 1))
    have b2 := abs_down (R.ofQ y) (w.im + -R.ofQ 0)
    have d1 : R.Eqv (R.abs (R.ofQ x + -R.ofQ (invSucc 1) + -(w.re + -R.ofQ (invSucc 1))))
        (R.abs (w.re + -R.ofQ x)) := R.eqv_trans (R.abs_respects (RE.eqv [R.ofQ x, w.re, R.ofQ (invSucc 1)]
      (e1 := .add (.add (.var 0) (.neg (.var 2))) (.neg (.add (.var 1) (.neg (.var 2)))))
      (e2 := .neg (.add (.var 1) (.neg (.var 0)))) fun v => by
        show Q.Eqv (v 0 + -v 2 + -(v 1 + -v 2)) (-(v 1 + -v 0))
        generalize v 0 = a; generalize v 1 = b; generalize v 2 = c; pring)) (R.abs_neg_eqv _)
    have d2 : R.Eqv (R.abs (R.ofQ y + -(w.im + -R.ofQ 0))) (R.abs (w.im + -R.ofQ y)) :=
      R.eqv_trans (R.abs_respects (RE.eqv [R.ofQ y, w.im]
      (e1 := .add (.var 0) (.neg (.add (.var 1) (.neg (.const 0)))))
      (e2 := .neg (.add (.var 1) (.neg (.var 0)))) fun v => by
        show Q.Eqv (v 0 + -(v 1 + -0)) (-(v 1 + -v 0))
        generalize v 0 = a; generalize v 1 = b; pring)) (R.abs_neg_eqv _)
    have c1 := R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.le_of_eqv_of_le d1 ex))) b1
    have c2 := R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.le_of_eqv_of_le d2 ey))) b2
    have hk : R.Le (R.ofQ (invSucc L)) (n1 (w + -hf)) := R.le_trans (R.ofQ_le (Q.invSucc_anti hL')) hw.2.2
    change R.Le (R.ofQ (invSucc L)) (R.abs (w.re + -R.ofQ (invSucc 1)) + R.abs (w.im + -R.ofQ 0)) at hk
    refine R.le_trans (R.le_trans (R.le_of_eqv (ofQ_sub _ _)) (R.add_le_add hk (R.neg_le_neg
      (R.ofQ_le hδe)))) (R.le_trans (R.le_of_eqv ?_) (R.add_le_add c1 c2))
    exact RE.eqv [R.abs (w.re + -R.ofQ (invSucc 1)), R.abs (w.im + -R.ofQ 0)]
      (e1 := .add (.add (.var 0) (.var 1)) (.neg (.const (δ + δ))))
      (e2 := .add (.add (.var 0) (.neg (.const δ))) (.add (.var 1) (.neg (.const δ)))) fun v => by
        show Q.Eqv (v 0 + v 1 + -(δ + δ)) (v 0 + -δ + (v 1 + -δ))
        generalize v 0 = a; generalize v 1 = b; pring

theorem start_one (d x : Q) : Q.Le 1 (x + rr d (1 + -x) 0) :=
  Q.le_trans (Q.le_of_eqv (show Q.Eqv 1 (x + (1 + -x + -(qn 0 * d))) by pring))
    (Q.add_le_add (Q.le_refl x) (rr_ge d (1 + -x) 0))

/-- **`H = 0` on the start circle** (`Re ≥ 1 − 2ε ≥ 3/4`). -/
theorem start_zero {J S2 K m : Nat} {d x y : Q} (I : Nat) (t : R)
    (ht : FD J S2 K (cpath (ctr (Pth d x y I 0).1 (Pth d x y I 0).2) (R.ofQ (rho (32 * m + 31))) t)) :
    Eqv (Hd J S2 K _ ht) (ofR (R.ofQ 0)) := by
  refine Hd_zero (j' := 3) ht ?_
  have hc := R.le_trans (abs_re_le _) (norm_cpath_sub (ctr (Pth d x y I 0).1 (Pth d x y I 0).2)
    (rho (32 * m + 31)) (Q.invSucc_nonneg _) t)
  have lo := hi_of_abs hc
  exact R.le_trans (R.ofQ_le (Q.le_trans (c0 m) (Q.add_le_add (start_one d x) (Q.le_refl _))))
    (R.le_trans (R.le_of_eqv (ofQ_sub _ _)) lo)

/-- **The end of the path is within the quarter disk of `w`.** -/
theorem end_close {d x y δ q : Q} {I : Nat} (hd : Q.Le 0 d) (hId : Q.Eqv (qn I * d) 1)
    (hx0 : Q.Le 0 x) {w : C} (ex : R.Le (R.abs (w.re + -R.ofQ x)) (R.ofQ δ))
    (ey : R.Le (R.abs (w.im + -R.ofQ y)) (R.ofQ δ)) (hq : Q.Le (δ + δ) q) :
    R.Le (n1 (w + -ctr (Pth d x y I (I + I)).1 (Pth d x y I (I + I)).2)) (R.ofQ q) := by
  show R.Le (R.abs (w.re + -R.ofQ (x + rr d (1 + -x) (I + I))) +
    R.abs (w.im + -R.ofQ (y + sgn y * rr d 1 (I + I - I)))) _
  have hII : I ≤ I + I - I := Nat.le_of_eq (add_sub_cancel_left' I I).symm
  have e1 : R.Eqv (R.ofQ (x + rr d (1 + -x) (I + I))) (R.ofQ x) := R.ofQ_eqv (Q.eqv_trans'
    (Q.add_respects (Q.eqv_refl' x) (rr_end hd hId (one_minus_le hx0) (Nat.le_add_right I I)))
    (show Q.Eqv (x + 0) x by pring))
  have e2 : R.Eqv (R.ofQ (y + sgn y * rr d 1 (I + I - I))) (R.ofQ y) := R.ofQ_eqv (Q.eqv_trans'
    (Q.add_respects (Q.eqv_refl' y) (Q.mul_respects (Q.eqv_refl' _) (rr_end hd hId (Q.le_refl 1) hII)))
    (show Q.Eqv (y + sgn y * 0) y by generalize sgn y = σ; pring))
  exact R.le_trans (R.add_le_add (R.le_of_eqv_of_le (R.abs_respects (R.add_respects (R.eqv_refl _)
    (R.neg_respects e1))) ex) (R.le_of_eqv_of_le (R.abs_respects (R.add_respects
      (R.eqv_refl _) (R.neg_respects e2))) ey)) (R.le_trans (R.le_of_eqv (R.eqv_symm (ofQ_add' _ _)))
        (R.ofQ_le hq))

/-! ## The identity on the strip -/

theorem cδ (m : Nat) : Q.Le (invSucc (64 * m + 63) + invSucc (64 * m + 63)) (invSucc (16 * m + 15)) :=
  Q.le_trans (Q.le_of_eqv (show Q.Eqv (invSucc (64 * m + 63) + invSucc (64 * m + 63)) (invSucc (32 * m + 31)) by pring))
    (Q.invSucc_anti (le_of_eq_add (c := 16 * m + 16) (by nring)))

theorem cδq (m : Nat) : Q.Le (invSucc (64 * m + 63) + invSucc (64 * m + 63)) (invSucc (4 * m + 3)) :=
  Q.le_trans (cδ m) (Q.invSucc_anti (le_of_eq_add (c := 12 * m + 12) (by nring)))

theorem cId (m : Nat) : Q.Eqv (qn (16 * m + 16) * invSucc (16 * m + 15)) 1 := by pring

/-- **`π^{−w}Γ(w)ζ_C(2w) = Λ(w)`** for every `w` with `Re w ≥ 1/(j+1)`, `n1 w ≤ S`,
`n1 (w − 1/2) ≥ 1/(k+1)`. -/
theorem strip_identity {j S k : Nat} {w : C} (hw : FD j S k w) : Eqv (Hd j S k w hw) (ofR (R.ofQ 0)) := by
  obtain ⟨m, hm⟩ : ∃ m, m = 64 * (j + k) + 63 := ⟨_, rfl⟩
  have hwE : FD (4 * (j + k) + 3) (S + 3) (4 * (j + k) + 3) w :=
    FD_mono (le_of_eq_add (c := 3 * j + 4 * k + 3) (by nring)) (Nat.le_add_right _ _)
      (le_of_eq_add (c := 4 * j + 3 * k + 3) (by nring)) hw
  have ex := R.abs_sub_seq w.re (64 * m + 63)
  have ey := R.abs_sub_seq w.im (64 * m + 63)
  generalize w.re.seq (64 * m + 63) = x at ex
  generalize w.im.seq (64 * m + 63) = y at ey
  have hd : Q.Le 0 (invSucc (16 * m + 15)) := Q.invSucc_nonneg _
  have he := hd
  have hId := cId m
  obtain ⟨hx1, hxy, hh⟩ := approx_facts hw (L := j + k) (Nat.le_add_right _ _) (Nat.le_add_left _ _) ex ey (cδ m)
    (Q.invSucc_nonneg _)
  have hjk : j + k ≤ 16 * m + 15 := by
    rw [hm]; exact le_of_eq_add (c := 1023 * (j + k) + 1023) (by nring)
  have hLe : Q.Le (invSucc (16 * m + 15)) (invSucc (j + k)) := Q.invSucc_anti hjk
  have hx0 : Q.Le 0 x := Q.le_trans (Q.le_of_eqv_of_le (show Q.Eqv (invSucc (16 * m + 15) +
    -invSucc (16 * m + 15)) 0 by pring) (Q.add_le_add hLe (Q.le_refl _))) (R.le_of_ofQ_le hx1)
  have hL1 : Q.Le (invSucc (j + k) + -invSucc (16 * m + 15)) 1 :=
    Q.le_trans (Q.add_le_add (Q.invSucc_le_one _) (Q.neg_le_neg' hd)) (Q.le_of_eqv (show Q.Eqv (1 + -0) 1 by decide))
  have good := path_good (I := 16 * m + 16) hd hId hx0 he hL1 hx1 hxy hh
  have hwb : Q.Le 0 (qn 4 * rho m) := Q.mul_nonneg (Q.ofNat_nonneg _) (Q.invSucc_nonneg _)
  have hbox : ∀ i s, Box (Pth (invSucc (16 * m + 15)) x y (16 * m + 16) i).1
      (Pth (invSucc (16 * m + 15)) x y (16 * m + 16) i).2 (qn 4 * rho m) s →
      FD (4 * (j + k) + 3) (S + 3) (4 * (j + k) + 3) s := fun i s hb =>
    FD_respects (eqv_symm (cz_eqv s)) (box_FD (good i) hb (t := R.ofQ 0) (R.le_refl _)
      (R.ofQ_le (Q.invSucc_nonneg m)) (cJ hm) (cS hm S) (cK hm))
  have hsh : ∀ i s, Box (Pth (invSucc (16 * m + 15)) x y (16 * m + 16) i).1
      (Pth (invSucc (16 * m + 15)) x y (16 * m + 16) i).2 (qn 4 * rho m) s → ∀ M, m ≤ M →
      FD (4 * (j + k) + 3) (S + 3) (4 * (j + k) + 3) (s + ofR (R.ofQ (invSucc M))) := fun i s hb M hM =>
    box_FD (good i) hb (R.ofQ_le (Q.invSucc_nonneg M)) (R.ofQ_le (Q.invSucc_anti hM)) (cJ hm) (cS hm S) (cK hm)
  have ch := chain_spread (E := FD (4 * (j + k) + 3) (S + 3) (4 * (j + k) + 3))
    (fun h ha => FD_respects h ha) (Hd_resp _ _ _) (Hd_holo _ _ _)
    (Pth (invSucc (16 * m + 15)) x y (16 * m + 16)) hwb hbox hsh (m := m) (M := 32 * m + 31)
    (Q.le_refl _) (cM m) (Q.add_nonneg hd hd) (fun i => path_step hd _ i)
    (fun t ht => start_zero (m := m) (16 * m + 16) t ht)
  have r := ch ((16 * m + 16) + (16 * m + 16)) w (end_close hd hId hx0 ex ey (cδq m)) hwE
  exact eqv_trans (Hd_param hw hwE) r

def subz_algL : CE := .var 0
def subz_algR : CE := .add (.add (.var 0) (.neg (.var 1))) (.var 1)

theorem eqv_of_sub_zero {A L : C} (h : Eqv (A + -L) (ofR (R.ofQ 0))) : Eqv A L := by
  have e : Eqv (subz_algL.toC [A, L]) (subz_algR.toC [A, L]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact eqv_trans (e : Eqv A ((A + -L) + L))
    (eqv_trans (add_respects h (eqv_refl L)) (eqv_symm (eqv_trans (cz_eqv L) (add_comm' _ _))))

/-- **The completed zeta function on the strip**: `π^{−w}Γ(w)ζ_C(2w) = Λ(w)`. -/
theorem zeta_strip {j S k : Nat} {w : C} (hw : FD j S k w) :
    Eqv ((cexp (-(w * ofR R.lpi)) * Gam j S w (FD_gd hw).1 (FD_gd hw).2) *
        zetaC j (S + S) (w + w) (FD_cdom hw).1.1 (FD_cdom hw).1.2 ⟨k, (FD_cdom hw).2⟩)
      (LamC w hw.2.1 ⟨j, FD_apart0 hw⟩ ⟨k, hw.2.2⟩) :=
  eqv_of_sub_zero (strip_identity hw)

/-! ## Riemann's `ξ` (`CxXi`) -/

def xi_sym_algL : CE := .mul (.add (.ofQ (invSucc 1)) (.neg (.var 0)))
  (.add (.add (.ofQ (invSucc 1)) (.neg (.var 0))) (.neg (.ofQ (invSucc 1))))
def xi_sym_algR : CE := .mul (.var 0) (.add (.var 0) (.neg (.ofQ (invSucc 1))))

theorem xi_sym_alg (w : C) : Eqv ((hf + -w) * ((hf + -w) + -hf)) (w * (w + -hf)) := by
  have e : Eqv (xi_sym_algL.toC [w]) (xi_sym_algR.toC [w]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def xi_pol_algL : CE := .mul (.mul (.ofQ 2) (.mul (.var 0) (.add (.var 0) (.neg (.ofQ (invSucc 1))))))
  (.mul (.ofQ (invSucc 1)) (.add (.var 1) (.neg (.var 2))))
def xi_pol_algR : CE := .add (.mul (.var 0) (.mul (.var 1) (.add (.var 0) (.neg (.ofQ (invSucc 1))))))
  (.neg (.mul (.add (.var 0) (.neg (.ofQ (invSucc 1)))) (.mul (.var 2) (.var 0))))

theorem xi_pol_alg (w A B : C) :
    Eqv ((ofR (R.ofQ 2) * (w * (w + -hf))) * (hf * (A + -B)))
      (w * (A * (w + -hf)) + -((w + -hf) * (B * w))) := by
  have e : Eqv (xi_pol_algL.toC [w, A, B]) (xi_pol_algR.toC [w, A, B]) :=
    CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def ldist_algL : CE := .mul (.var 0) (.add (.var 1) (.var 2))
def ldist_algR : CE := .add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 2))

theorem ldist_alg (x y z : C) : Eqv (x * (y + z)) (x * y + x * z) := by
  have e : Eqv (ldist_algL.toC [x, y, z]) (ldist_algR.toC [x, y, z]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

/-- `Λ₀(w) = I(w) + I(1/2 − w)`, without bounds. -/
def Lz (w : C) : C := Iw w + Iw (hf + -w)

theorem Lz_respects {a b : C} (h : Eqv a b) : Eqv (Lz a) (Lz b) :=
  add_respects (Iw_respects h) (Iw_respects (add_respects (eqv_refl _) (neg_respects h)))

theorem Lz_symm (w : C) : Eqv (Lz (hf + -w)) (Lz w) :=
  eqv_trans (add_respects (eqv_refl _) (Iw_respects (fe_inv_alg w))) (add_comm' _ _)

/-- **`ξ(2w) = 2w(w − 1/2)Λ₀(w) + 1/2`**. -/
def Xi (w : C) : C := (ofR (R.ofQ 2) * (w * (w + -hf))) * Lz w + hf

theorem Xi_respects {a b : C} (h : Eqv a b) : Eqv (Xi a) (Xi b) :=
  add_respects (mul_respects (mul_respects (eqv_refl _) (mul_respects h (add_respects h (eqv_refl _))))
    (Lz_respects h)) (eqv_refl _)

/-- **`ξ(1 − s) = ξ(s)`.** -/
theorem Xi_symm (w : C) : Eqv (Xi (hf + -w)) (Xi w) :=
  add_respects (mul_respects (mul_respects (eqv_refl _) (xi_sym_alg w)) (Lz_symm w)) (eqv_refl _)

def xi_hw_algL : CE := .add (.var 0) (.neg (.add (.var 0) (.neg (.ofQ (invSucc 1)))))
def xi_hw_algR : CE := .ofQ (invSucc 1)

/-- **`ξ = s(s−1)/2 · Λ`** where `Λ` is defined (`w ≠ 0, 1/2`). -/
theorem Xi_eq {w : C} {S : Nat} (hS : R.Le (n1 w) (R.ofQ (qn S))) (a0 : Apart0 w)
    (a1 : Apart0 (w + -hf)) : Eqv (Xi w) ((ofR (R.ofQ 2) * (w * (w + -hf))) * LamC w hS a0 a1) := by
  unfold Xi LamC Pol
  have eL : Eqv (Lz w) (Lam0 w hS) := eqv_symm (Lam0_eq hS)
  have hp := eqv_trans (xi_pol_alg w (invA (w + -hf) a1) (invA w a0)) (add_respects
    (eqv_trans (mul_respects (eqv_refl _) (eqv_trans (mul_comm' _ _) (mul_invA _ a1))) (mul_one_eqv _))
    (neg_respects (eqv_trans (mul_respects (eqv_refl _) (eqv_trans (mul_comm' _ _) (mul_invA _ a0)))
      (mul_one_eqv _))))
  have hw : Eqv (w + -(w + -hf)) hf := by
    have e : Eqv (xi_hw_algL.toC [w]) (xi_hw_algR.toC [w]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
    exact e
  exact eqv_symm (eqv_trans (ldist_alg _ _ _) (add_respects (mul_respects (eqv_refl _) (eqv_symm eL))
    (eqv_trans hp hw)))

/-- **`ξ(s) = s(s−1)/2 · π^{−s/2}Γ(s/2)ζ_C(s)` on the strip.** -/
theorem Xi_strip {j S k : Nat} {w : C} (hw : FD j S k w) :
    Eqv (Xi w) ((ofR (R.ofQ 2) * (w * (w + -hf))) *
      ((cexp (-(w * ofR R.lpi)) * Gam j S w (FD_gd hw).1 (FD_gd hw).2) *
        zetaC j (S + S) (w + w) (FD_cdom hw).1.1 (FD_cdom hw).1.2 ⟨k, (FD_cdom hw).2⟩)) :=
  eqv_trans (Xi_eq hw.2.1 ⟨j, FD_apart0 hw⟩ ⟨k, hw.2.2⟩)
    (mul_respects (eqv_refl _) (eqv_symm (zeta_strip hw)))

/-! ## Conjugation (`CxZetaConj`) -/

theorem cj_add (z w : C) : Eqv (conj (z + w)) (conj z + conj w) :=
  CE.eqv [z, w] (e1 := .conj (.add (.var 0) (.var 1))) (e2 := .add (.conj (.var 0)) (.conj (.var 1)))
    (fun _ => by cpart) (fun _ => by cpart)

theorem cj_neg (z : C) : Eqv (conj (-z)) (-conj z) := eqv_refl _

theorem cj_ofR (r : R) : Eqv (conj (ofR r)) (ofR r) :=
  ⟨R.eqv_refl _, RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun _ => show Q.Eqv (-0) 0 by decide⟩

theorem cj_sub (z w : C) : Eqv (conj (z + -w)) (conj z + -conj w) := cj_add _ _

theorem cj_norm (z : C) : R.Eqv (n1 (conj z)) (n1 z) := n1_conj z

theorem cj_mulR (z : C) (r : R) : Eqv (conj (z * ofR r)) (conj z * ofR r) :=
  eqv_trans (conj_mul _ _) (mul_respects (eqv_refl _) (cj_ofR _))

theorem cj_Rmul (r : R) (z : C) : Eqv (conj (ofR r * z)) (ofR r * conj z) :=
  eqv_trans (conj_mul _ _) (mul_respects (cj_ofR _) (eqv_refl _))

theorem cj_dsum (f : Nat → C) : ∀ N, Eqv (conj (dsum f N)) (dsum (fun n => conj (f n)) N)
  | 0 => eqv_refl _
  | N + 1 => eqv_trans (cj_add _ _) (add_respects (cj_dsum f N) (eqv_refl _))

def cj_lim_algL : CE := .add (.conj (.var 0)) (.neg (.var 1))
def cj_lim_algR : CE := .add (.conj (.neg (.add (.var 2) (.neg (.var 0))))) (.add (.conj (.var 2)) (.neg (.var 1)))

/-- **A limit of conjugates is the conjugate of the limit.** -/
theorem cj_lim {X Y : C} {S T : Nat → C} (μ1 μ2 : Nat → Nat)
    (hX : ∀ k N, μ1 k ≤ N → R.Le (n1 (S N + -X)) (R.ofQ (invSucc k + invSucc k)))
    (hY : ∀ k N, μ2 k ≤ N → R.Le (n1 (T N + -Y)) (R.ofQ (invSucc k + invSucc k)))
    (hST : ∀ N, Eqv (T N) (conj (S N))) : Eqv (conj X) Y := by
  refine eqv_of_n1_sub (R.le_of_le_add_small (c := 4) fun k => ?_)
  have h1 := hX k (μ1 k + μ2 k) (Nat.le_add_right _ _)
  have h2 := R.le_of_eqv_of_le (n1_respects (add_respects (eqv_symm (hST _)) (eqv_refl _)))
    (hY k (μ1 k + μ2 k) (Nat.le_add_left _ _))
  generalize S (μ1 k + μ2 k) = A at h1 h2
  have e : Eqv (conj X + -Y) (conj (-(A + -X)) + (conj A + -Y)) := by
    have e' : Eqv (cj_lim_algL.toC [X, Y, A]) (cj_lim_algR.toC [X, Y, A]) :=
      CE.eqvQ _ (by decide +kernel) (by decide +kernel)
    exact e'
  refine R.le_trans (R.le_of_eqv (n1_respects e)) (R.le_trans (n1_add_le _ _) (R.le_trans (R.add_le_add
    (R.le_of_eqv_of_le (R.eqv_trans (n1_conj _) (n1_neg _)) h1) h2) (R.le_of_eqv ?_)))
  exact RE.eqv [] (e1 := .add (.const (invSucc k + invSucc k)) (.const (invSucc k + invSucc k)))
    (e2 := .add (.const 0) (.const (qn 4 * invSucc k))) fun _ => show Q.Eqv (invSucc k + invSucc k +
      (invSucc k + invSucc k)) (0 + qn 4 * invSucc k) by pring

theorem cj_dLim {f g : Nat → C} (hfg : ∀ n, Eqv (conj (f n)) (g n)) {K j K' j' : Nat} (hf : DBound f K j)
    (hg : DBound g K' j') : Eqv (conj (dLim f hf)) (dLim g hg) :=
  cj_lim (dμ K j) (dμ K' j') (dLim_spec hf) (dLim_spec hg)
    (fun N => eqv_trans (eqv_symm (dsum_respects hfg N)) (eqv_symm (cj_dsum f N)))

/-! ## `ξ(s̄) = conj ξ(s)` (`CxXiConj`) -/

theorem cj_mul (z w : C) : Eqv (conj (z * w)) (conj z * conj w) := conj_mul z w

/-- `conj ∫ₙ^{n+1} f = ∫ₙ^{n+1} g` when `g = conj ∘ f`. -/
theorem cj_hpiece {f g : R → C} {ω ω' : Nat → Nat → Nat} (hU : LocUC f ω) (hU' : LocUC g ω')
    (hfg : ∀ u, Eqv (conj (f u)) (g u)) (n : Nat) : Eqv (conj (hpiece f hU n)) (hpiece g hU' n) :=
  eqv_symm (intI_of_spec (pc_uc hU' (argR_abs n)) q_abs0 q_abs1
    (R.IsIntegralOn_congr (fun _ => (hfg _).1)
      (R.integral_spec (reUCI (pc_uc hU (argR_abs n))) q_abs0 q_abs1))
    (R.IsIntegralOn_congr (fun _ => (hfg _).2)
      (R.IsIntegralOn_neg (R.integral_spec (imUCI (pc_uc hU (argR_abs n))) q_abs0 q_abs1))))

/-- **`conj ∫₀^∞ f = ∫₀^∞ conj f`.** -/
theorem cj_HInt {f g : R → C} {ω ω' : Nat → Nat → Nat} {K K' : Nat} (hU : LocUC f ω) (hD : RDecay f K)
    (hU' : LocUC g ω') (hD' : RDecay g K') (hfg : ∀ u, Eqv (conj (f u)) (g u)) :
    Eqv (conj (HInt f hU hD)) (HInt g hU' hD') :=
  cj_dLim (cj_hpiece hU hU' hfg) _ _

theorem cj_thT (v : C) (m : Nat) (u : R) : Eqv (conj (thT v m u)) (thT (conj v) m u) :=
  eqv_trans (eqv_symm (exp_conj _)) (cexp_respects (eqv_trans (cj_add _ _)
    (add_respects (cj_mulR _ _) (eqv_trans (cj_neg _) (neg_respects (cj_ofR _))))))

theorem cj_Gv (v : C) {S S' : Nat} (hS : R.Le (n1 v) (R.ofQ (qn S)))
    (hS' : R.Le (n1 (conj v)) (R.ofQ (qn S'))) (u : R) : Eqv (conj (Gv v hS u)) (Gv (conj v) hS' u) :=
  cj_dLim (fun m => cj_thT v m (R.rpos u)) _ _

theorem cj_Iw (v : C) : Eqv (conj (Iw v)) (Iw (conj v)) :=
  cj_HInt _ _ _ _ fun u => cj_Gv v _ _ u

theorem cj_hfw (w : C) : Eqv (conj (hf + -w)) (hf + -conj w) :=
  eqv_trans (cj_sub _ _) (add_respects (cj_ofR _) (eqv_refl _))

theorem cj_Lz (w : C) : Eqv (conj (Lz w)) (Lz (conj w)) :=
  eqv_trans (cj_add _ _) (add_respects (cj_Iw w) (eqv_trans (cj_Iw _) (Iw_respects (cj_hfw w))))

/-- **`ξ(s̄) = conj ξ(s)`.** -/
theorem cj_Xi (w : C) : Eqv (conj (Xi w)) (Xi (conj w)) :=
  eqv_trans (cj_add _ _) (add_respects (eqv_trans (cj_mul _ _) (mul_respects
    (eqv_trans (cj_Rmul _ _) (mul_respects (eqv_refl _) (eqv_trans (cj_mul _ _)
      (mul_respects (eqv_refl _) (eqv_trans (cj_sub _ _) (add_respects (eqv_refl _) (neg_respects
        (cj_ofR _)))))))) (cj_Lz w))) (cj_ofR _))

theorem eqv_zero_of_neg {x : R} (h : R.Eqv x (-x)) : R.Eqv x (R.ofQ 0) :=
  R.eqv_trans (RE.eqv [x] (e1 := .var 0) (e2 := .mul (.const (invSucc 1)) (.add (.var 0) (.var 0)))
    fun v => by
      show Q.Eqv (v 0) (invSucc 1 * (v 0 + v 0))
      generalize v 0 = a; pring) (R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.add_respects (R.eqv_refl _) h))
      (RE.eqv [x] (e1 := .mul (.const (invSucc 1)) (.add (.var 0) (.neg (.var 0)))) (e2 := .const 0)
        fun v => by
          show Q.Eqv (invSucc 1 * (v 0 + -v 0)) 0
          generalize v 0 = a; pring))

/-- **`ξ` is real where `s̄ = 1 − s`**, i.e. on the critical line. -/
theorem Xi_im_zero {w : C} (hw : Eqv (conj w) (hf + -w)) : R.Eqv (Xi w).im (R.ofQ 0) :=
  eqv_zero_of_neg (R.eqv_symm (eqv_trans (cj_Xi w) (eqv_trans (Xi_respects hw) (Xi_symm w))).2)

/-- The critical-line point `w = 1/4 + it/2`, i.e. `s = 2w = 1/2 + it`. -/
abbrev wLine (t : R) : C := ⟨R.ofQ (invSucc 3), R.ofQ (invSucc 1) * t⟩

theorem wLine_conj (t : R) : Eqv (conj (wLine t)) (hf + -wLine t) :=
  ⟨RE.eqv [] (e1 := .const (invSucc 3)) (e2 := .add (.const (invSucc 1)) (.neg (.const (invSucc 3))))
      fun _ => show Q.Eqv (invSucc 3) (invSucc 1 + -invSucc 3) by pring,
   RE.eqv [t] (e1 := .neg (.mul (.const (invSucc 1)) (.var 0)))
      (e2 := .add (.const 0) (.neg (.mul (.const (invSucc 1)) (.var 0)))) fun v => by
        show Q.Eqv (-(invSucc 1 * v 0)) (0 + -(invSucc 1 * v 0))
        generalize v 0 = a; pring⟩

/-- **Riemann's `Ξ(t) = ξ(1/2 + it)`**, as a real number. -/
def RXi (t : R) : R := (Xi (wLine t)).re

/-- **`ξ(1/2 + it) = Ξ(t)` is real.** -/
theorem Xi_line (t : R) : Eqv (Xi (wLine t)) (ofR (RXi t)) :=
  ⟨R.eqv_refl _, Xi_im_zero (wLine_conj t)⟩

end C

end TDLean.PureReal
