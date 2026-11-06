/-
  TDLean.PureReal.IntegralUC -- **H2: the integral of a uniformly continuous function, as a real, with no axioms
  at all** (the port of `TDLean.Constructive.Integral`).

  For `f` uniformly continuous on `[−M, M]` with modulus `ω` (`R.UCOn`, the modulus as data) and rational
  `a, b ∈ [−M, M]`:
  * **refinement**: splitting each of the `N + 1` steps into `q + 1` (the fine grid has `N(q+1) + q + 1` steps, no
    subtraction) changes the Riemann sum by at most `|b − a|/(k+1)` once the mesh is `≤ 1/(ω k + 1)`
    (`R.RS_refine`); two fine grids are compared through their common refinement (`R.RS_close`);
  * the Riemann sums at the stage grids are a Cauchy sequence with a modulus, and **`R.integral`** is its limit
    (`CauchySeq.lim`), which **is an integral** (`R.integral_spec`) and equals `F(b) − F(a)` whenever `F' = f`
    (`R.integral_eq_of_deriv`).

  Guards: `TDLean/Audit/PureRealWave40.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.Integral

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

/-! ### Regrouping finite sums -/

theorem R.sumR_congr {g g' : Nat → R} : ∀ {n : Nat}, (∀ i, i ≤ n → R.Eqv (g i) (g' i)) →
    R.Eqv (R.sumR g n) (R.sumR g' n)
  | 0, h => h 0 (Nat.le_refl 0)
  | _ + 1, h => R.add_respects (R.sumR_congr fun i hi => h i (Nat.le_succ_of_le hi)) (h _ (Nat.le_refl _))

theorem R.sumR_sub (g g' : Nat → R) : ∀ n, R.Eqv (R.sumR g n + -R.sumR g' n) (R.sumR (fun i => g i + -g' i) n)
  | 0 => R.eqv_refl _
  | n + 1 => R.eqv_trans
      (RE.eqv [R.sumR g n, R.sumR g' n, g (n + 1), g' (n + 1)]
        (e1 := .add (.add (.var 0) (.var 2)) (.neg (.add (.var 1) (.var 3))))
        (e2 := .add (.add (.var 0) (.neg (.var 1))) (.add (.var 2) (.neg (.var 3)))) fun v => by
        show Q.Eqv (v 0 + v 2 + -(v 1 + v 3)) (v 0 + -v 1 + (v 2 + -v 3))
        generalize v 0 = a; generalize v 1 = b; generalize v 2 = c; generalize v 3 = d; pring)
      (R.add_respects (R.sumR_sub g g' n) (R.eqv_refl _))

/-- `Σ_{i ≤ m + q + 1} g = Σ_{i ≤ m} g + Σ_{j ≤ q} g(m + 1 + j)`. -/
theorem R.sumR_split (g : Nat → R) (m : Nat) : ∀ q,
    R.Eqv (R.sumR g (m + (q + 1))) (R.sumR g m + R.sumR (fun j => g (m + 1 + j)) q)
  | 0 => R.eqv_refl _
  | q + 1 => by
    show R.Eqv (R.sumR g (m + (q + 1)) + g (m + (q + 1) + 1))
      (R.sumR g m + (R.sumR (fun j => g (m + 1 + j)) q + g (m + 1 + (q + 1))))
    rw [show m + 1 + (q + 1) = m + (q + 1) + 1 from by nring]
    exact R.eqv_trans (R.add_respects (R.sumR_split g m q) (R.eqv_refl _))
      (RE.eqv [R.sumR g m, R.sumR (fun j => g (m + 1 + j)) q, g (m + (q + 1) + 1)]
        (e1 := .add (.add (.var 0) (.var 1)) (.var 2)) (e2 := .add (.var 0) (.add (.var 1) (.var 2))) fun v => by
        show Q.Eqv (v 0 + v 1 + v 2) (v 0 + (v 1 + v 2)); generalize v 0 = a; generalize v 1 = b; generalize v 2 = c; pring)

/-- **Regrouping**: `Σ_{r ≤ N(q+1) + q} g r = Σ_{i ≤ N} Σ_{j ≤ q} g (i(q+1) + j)`. -/
theorem R.sumR_nest (g : Nat → R) (q : Nat) : ∀ N,
    R.Eqv (R.sumR g (N * (q + 1) + q)) (R.sumR (fun i => R.sumR (fun j => g (i * (q + 1) + j)) q) N)
  | 0 => by
    rw [show 0 * (q + 1) + q = q from by nring]
    exact R.sumR_congr fun j _ => by rw [show 0 * (q + 1) + j = j from by nring]; exact R.eqv_refl _
  | N + 1 => by
    rw [show (N + 1) * (q + 1) + q = (N * (q + 1) + q) + (q + 1) from by nring]
    refine R.eqv_trans (R.sumR_split g _ q) (R.add_respects (R.sumR_nest g q N) ?_)
    exact R.sumR_congr fun j _ => by
      rw [show N * (q + 1) + q + 1 + j = (N + 1) * (q + 1) + j from by nring]
      exact R.eqv_refl _

theorem R.sumR_const_mul (X : R) (c : Q) : ∀ q, R.Eqv (R.sumR (fun _ => X * R.ofQ c) q) (X * R.ofQ (qn (q + 1) * c))
  | 0 => R.mul_respects (R.eqv_refl X) (R.ofQ_eqv (show Q.Eqv c (qn (0 + 1) * c) by generalize c = x; pring))
  | q + 1 => R.eqv_trans (R.add_respects (R.sumR_const_mul X c q) (R.eqv_refl _))
      (RE.eqv [X] (e1 := .add (.mul (.var 0) (.const (qn (q + 1) * c))) (.mul (.var 0) (.const c)))
        (e2 := .mul (.var 0) (.const (qn (q + 1 + 1) * c))) fun v => by
          show Q.Eqv (v 0 * (qn (q + 1) * c) + v 0 * c) (v 0 * (qn (q + 1 + 1) * c))
          generalize v 0 = a; generalize c = x; pring)

/-! ### Refined grids -/

theorem step_refine (a b : Q) (N q : Nat) : Q.Eqv (R.step a b N) (qn (q + 1) * R.step a b (N * (q + 1) + q)) := by
  unfold R.step
  generalize b - a = d
  pring

theorem pt_refine (a b : Q) (N q i j : Nat) :
    Q.Eqv (R.pt a b (N * (q + 1) + q) (i * (q + 1) + j)) (R.pt a b N i + qn j * R.step a b (N * (q + 1) + q)) := by
  unfold R.pt
  refine Q.eqv_trans' ?_ (Q.add_respects (Q.add_respects (Q.eqv_refl' a) (Q.mul_respects (Q.eqv_refl' _)
    (Q.eqv_symm' (step_refine a b N q)))) (Q.eqv_refl' _))
  generalize R.step a b (N * (q + 1) + q) = s; generalize a = x
  pring

theorem pt_dist (a b : Q) (N q i : Nat) {j : Nat} (hj : j ≤ q) :
    Q.Le (Q.abs (R.pt a b N i - R.pt a b (N * (q + 1) + q) (i * (q + 1) + j))) (Q.abs (R.step a b N)) := by
  have e : Q.Eqv (R.pt a b N i - R.pt a b (N * (q + 1) + q) (i * (q + 1) + j)) (-(qn j * R.step a b (N * (q + 1) + q))) :=
    Q.eqv_trans' (Q.add_respects (Q.eqv_refl' _) (Q.neg_respects (pt_refine a b N q i j)))
      (by generalize R.pt a b N i = t; generalize qn j * R.step a b (N * (q + 1) + q) = w; pring)
  refine Q.le_of_eqv_of_le (Q.eqv_symm' (Q.eqv_trans' (Q.abs_respects e) (Q.eqv_trans' (Q.abs_neg _)
    (Q.eqv_trans' (Q.abs_mul _ _) (Q.mul_respects (Q.abs_of_nonneg (Q.ofNat_nonneg j)) (Q.eqv_refl' _)))))) ?_
  refine Q.le_trans (Q.mul_le_mul (Q.ofNat_nonneg _) (Q.ofZ_le (Z.ofNat_le (Nat.le_succ_of_le hj)))
    (Q.abs_nonneg _) (Q.le_refl _)) ?_
  refine Q.le_of_eqv (Q.eqv_trans' (Q.mul_respects (Q.eqv_symm' (Q.abs_of_nonneg (Q.ofNat_nonneg _))) (Q.eqv_refl' _))
    (Q.eqv_trans' (Q.eqv_symm' (Q.abs_mul _ _)) (Q.abs_respects (Q.eqv_symm' (step_refine a b N q)))))

/-! ### Uniform continuity, and refinement of Riemann sums -/

/-- **Uniform continuity on `[−M, M]`, with the modulus as data.** -/
def R.UCOn (f : R → R) (M : Nat) (ω : Nat → Nat) : Prop :=
  ∀ k x y, R.Le (R.abs x) (R.ofQ (qn M)) → R.Le (R.abs y) (R.ofQ (qn M)) →
    R.Le (R.abs (x + -y)) (R.ofQ (invSucc (ω k))) → R.Le (R.abs (f x + -f y)) (R.ofQ (invSucc k))

theorem R.abs_ofQ_sub_le {t s c : Q} (h : Q.Le (Q.abs (t - s)) c) : R.Le (R.abs (R.ofQ t + -R.ofQ s)) (R.ofQ c) := fun n =>
  Q.le_trans h (Q.le_add_of_nonneg_right (Q.add_nonneg (Q.invSucc_nonneg n) (Q.invSucc_nonneg n)))

/-- **Refinement**: splitting each step into `q + 1` changes the Riemann sum by at most `|b − a|/(k+1)` once the mesh
is `≤ 1/(ω k + 1)`. -/
theorem R.RS_refine {f : R → R} {M : Nat} {ω : Nat → Nat} (hf : R.UCOn f M ω) {a b : Q}
    (ha : Q.Le (Q.abs a) (qn M)) (hb : Q.Le (Q.abs b) (qn M)) {N q k : Nat}
    (hmesh : Q.Le (Q.abs (R.step a b N)) (invSucc (ω k))) :
    R.Le (R.abs (R.RS f a b N + -R.RS f a b (N * (q + 1) + q))) (R.ofQ (invSucc k * Q.abs (b - a))) := by
  have nest := R.sumR_nest (fun r => f (R.ofQ (R.pt a b (N * (q + 1) + q) r)) * R.ofQ (R.step a b (N * (q + 1) + q))) q N
  show R.Le (R.abs (R.sumR (fun i => f (R.ofQ (R.pt a b N i)) * R.ofQ (R.step a b N)) N +
    -R.sumR (fun r => f (R.ofQ (R.pt a b (N * (q + 1) + q) r)) * R.ofQ (R.step a b (N * (q + 1) + q))) (N * (q + 1) + q))) _
  refine R.le_of_eqv_of_le (R.abs_respects (R.eqv_trans (R.add_respects (R.eqv_refl _) (R.neg_respects nest))
    (R.sumR_sub _ _ N))) ?_
  refine R.le_trans (R.abs_sumR_le _ N) (R.le_trans (R.sumR_le (c := fun _ => R.ofQ (invSucc k * Q.abs (R.step a b N))) ?_)
    (R.le_of_eqv (R.eqv_trans (R.sumR_const _ N) (R.ofQ_eqv (total_eqv N k a b)))))
  intro i hi
  have ec : R.Eqv (f (R.ofQ (R.pt a b N i)) * R.ofQ (R.step a b N))
      (R.sumR (fun _ => f (R.ofQ (R.pt a b N i)) * R.ofQ (R.step a b (N * (q + 1) + q))) q) :=
    R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.ofQ_eqv (step_refine a b N q))) (R.eqv_symm (R.sumR_const_mul _ _ q))
  refine R.le_of_eqv_of_le (R.abs_respects (R.eqv_trans (R.add_respects ec (R.eqv_refl _)) (R.sumR_sub _ _ q))) ?_
  refine R.le_trans (R.abs_sumR_le _ q) (R.le_trans (R.sumR_le (c := fun _ =>
    R.ofQ (invSucc k * Q.abs (R.step a b (N * (q + 1) + q)))) ?_) (R.le_of_eqv (R.eqv_trans (R.sumR_const _ q) (R.ofQ_eqv ?_))))
  · intro j hj
    have hd : R.Le (R.abs (R.ofQ (R.pt a b N i) + -R.ofQ (R.pt a b (N * (q + 1) + q) (i * (q + 1) + j))))
        (R.ofQ (invSucc (ω k))) := R.abs_ofQ_sub_le (Q.le_trans (pt_dist a b N q i hj) hmesh)
    have h1 : R.Le (R.abs (R.ofQ (R.pt a b N i))) (R.ofQ (qn M)) := R.abs_ofQ_le (pt_le ha hb (Nat.le_succ_of_le hi))
    have h2 : R.Le (R.abs (R.ofQ (R.pt a b (N * (q + 1) + q) (i * (q + 1) + j)))) (R.ofQ (qn M)) :=
      R.abs_ofQ_le (pt_le ha hb (Nat.le_succ_of_le (Nat.add_le_add (Nat.mul_le_mul_right _ hi) hj)))
    have hu := hf k _ _ h1 h2 hd
    have e : R.Eqv (f (R.ofQ (R.pt a b N i)) * R.ofQ (R.step a b (N * (q + 1) + q)) +
        -(f (R.ofQ (R.pt a b (N * (q + 1) + q) (i * (q + 1) + j))) * R.ofQ (R.step a b (N * (q + 1) + q))))
        ((f (R.ofQ (R.pt a b N i)) + -f (R.ofQ (R.pt a b (N * (q + 1) + q) (i * (q + 1) + j)))) *
          R.ofQ (R.step a b (N * (q + 1) + q))) :=
      RE.eqv [f (R.ofQ (R.pt a b N i)), f (R.ofQ (R.pt a b (N * (q + 1) + q) (i * (q + 1) + j))),
          R.ofQ (R.step a b (N * (q + 1) + q))]
        (e1 := .add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 2))))
        (e2 := .mul (.add (.var 0) (.neg (.var 1))) (.var 2)) fun v => by
        show Q.Eqv (v 0 * v 2 + -(v 1 * v 2)) ((v 0 + -v 1) * v 2)
        generalize v 0 = x; generalize v 1 = y; generalize v 2 = z; pring
    refine R.le_of_eqv_of_le (R.abs_respects e) (R.le_trans (R.abs_mul_le_of (Q.invSucc_nonneg _) hu) (R.le_of_eqv ?_))
    exact R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.abs_ofQ_eqv _)) (R.ofQ_mulE _ _)
  · have e := Q.abs_respects (step_refine a b N q)
    refine Q.eqv_trans' ?_ (Q.mul_respects (Q.eqv_refl' _) (Q.eqv_symm' e))
    refine Q.eqv_trans' ?_ (Q.mul_respects (Q.eqv_refl' _) (Q.eqv_symm' (Q.eqv_trans' (Q.abs_mul _ _)
      (Q.mul_respects (Q.abs_of_nonneg (Q.ofNat_nonneg _)) (Q.eqv_refl' _)))))
    generalize Q.abs (R.step a b (N * (q + 1) + q)) = w; generalize invSucc k = i
    pring

/-- **Two fine grids are close**: both are compared with their common refinement. -/
theorem R.RS_close {f : R → R} {M : Nat} {ω : Nat → Nat} (hf : R.UCOn f M ω) {a b : Q}
    (ha : Q.Le (Q.abs a) (qn M)) (hb : Q.Le (Q.abs b) (qn M)) {N N' k : Nat}
    (h1 : Q.Le (Q.abs (R.step a b N)) (invSucc (ω k))) (h2 : Q.Le (Q.abs (R.step a b N')) (invSucc (ω k))) :
    R.Le (R.abs (R.RS f a b N + -R.RS f a b N')) (R.ofQ (invSucc k * Q.abs (b - a) + invSucc k * Q.abs (b - a))) := by
  have r1 := R.RS_refine (q := N') hf ha hb h1
  have r2 := R.RS_refine (q := N) hf ha hb h2
  rw [show N' * (N + 1) + N = N * (N' + 1) + N' from by nring] at r2
  generalize R.RS f a b (N * (N' + 1) + N') = S at r1 r2
  have eD : R.Eqv (R.RS f a b N + -R.RS f a b N') ((R.RS f a b N + -S) + -(R.RS f a b N' + -S)) :=
    RE.eqv [R.RS f a b N, R.RS f a b N', S] (e1 := .add (.var 0) (.neg (.var 1)))
      (e2 := .add (.add (.var 0) (.neg (.var 2))) (.neg (.add (.var 1) (.neg (.var 2))))) fun v => by
      show Q.Eqv (v 0 + -v 1) (v 0 + -v 2 + -(v 1 + -v 2)); generalize v 0 = x; generalize v 1 = y; generalize v 2 = z; pring
  exact R.le_of_eqv_of_le (R.abs_respects eD) (R.le_trans (R.abs_add_le _ _)
    (R.le_trans (R.add_le_add r1 (R.le_of_eqv_of_le (R.abs_neg_eqv _) r2)) (R.le_of_eqv R.ofQ_add)))

/-! ### The integral -/

/-- A monotone modulus above `ω`: `ω 0 + ⋯ + ω k`. -/
def wmax (ω : Nat → Nat) : Nat → Nat
  | 0 => ω 0
  | k + 1 => wmax ω k + ω (k + 1)

theorem le_wmax (ω : Nat → Nat) : ∀ k, ω k ≤ wmax ω k
  | 0 => Nat.le_refl _
  | _ + 1 => Nat.le_add_left _ _

theorem wmax_mono (ω : Nat → Nat) {k : Nat} : ∀ {l : Nat}, k ≤ l → wmax ω k ≤ wmax ω l
  | 0, h => by
    have e : k = 0 := Nat.le_antisymm h (Nat.zero_le _)
    subst e; exact Nat.le_refl _
  | l + 1, h => by
    cases Nat.decLe k l with
    | isTrue hk => exact Nat.le_trans (wmax_mono ω hk) (Nat.le_add_right _ _)
    | isFalse hk =>
      have e : k = l + 1 := Nat.le_antisymm h (Nat.lt_of_not_le hk)
      subst e; exact Nat.le_refl _

/-- The grid at stage `i`: `N_i = ⌈|b − a|⌉ (wmax ω (κ i) + 1)`, `κ i = 2⌈|b − a|⌉(i+1)`. -/
def intK (a b : Q) (i : Nat) : Nat := 2 * Q.ceilQ (Q.abs (b - a)) * (i + 1)
def intN (ω : Nat → Nat) (a b : Q) (i : Nat) : Nat := Q.ceilQ (Q.abs (b - a)) * (wmax ω (intK a b i) + 1)

theorem intN_mesh (ω : Nat → Nat) (a b : Q) {i d : Nat} (h : ω d ≤ wmax ω (intK a b i)) :
    Q.Le (Q.abs (R.step a b (intN ω a b i))) (invSucc (ω d)) :=
  Q.le_trans (mesh_le a b (Nat.le_succ _)) (Q.invSucc_anti h)

theorem intK_mono (a b : Q) {k i : Nat} (h : k ≤ i) : intK a b k ≤ intK a b i :=
  Nat.mul_le_mul_left _ (Nat.succ_le_succ h)

theorem two_err_cB (a b : Q) (k : Nat) :
    Q.Le (invSucc (intK a b k) * Q.abs (b - a) + invSucc (intK a b k) * Q.abs (b - a)) (invSucc k) := by
  have hc : Q.Le (Q.abs (b - a)) (qn (Q.ceilQ (Q.abs (b - a)))) :=
    Q.le_trans (Q.le_of_eqv (Q.eqv_symm' (Q.abs_of_nonneg (Q.abs_nonneg _)))) (Q.abs_le_ceil _)
  unfold intK
  generalize Q.ceilQ (Q.abs (b - a)) = c at hc ⊢
  refine Q.le_trans (Q.add_le_add (Q.mul_le_mul_left' (Q.invSucc_nonneg _) hc) (Q.mul_le_mul_left' (Q.invSucc_nonneg _) hc)) ?_
  refine Q.le_trans (Q.le_of_eqv ?_) (Q.ofNat_mul_invSucc_le (S := 2 * c) (p := 2 * c * (k + 1)) (m := k) (Nat.le_succ _))
  pring

/-- The Riemann sums at the stage grids, as a Cauchy sequence with modulus `μ k = k`. -/
def R.intSeq {f : R → R} {M : Nat} {ω : Nat → Nat} (hf : R.UCOn f M ω) {a b : Q}
    (ha : Q.Le (Q.abs a) (qn M)) (hb : Q.Le (Q.abs b) (qn M)) : CauchySeq where
  xs i := R.RS f a b (intN ω a b i)
  μ k := k
  cauchy k i j hi hj := by
    have m1 := intN_mesh ω a b (i := i) (d := intK a b k) (Nat.le_trans (le_wmax ω _) (wmax_mono ω (intK_mono a b hi)))
    have m2 := intN_mesh ω a b (i := j) (d := intK a b k) (Nat.le_trans (le_wmax ω _) (wmax_mono ω (intK_mono a b hj)))
    exact R.near_of_abs (R.le_trans (R.RS_close hf ha hb m1 m2) (R.ofQ_le (two_err_cB a b k)))

/-- **The integral of a uniformly continuous function**, as a real: the limit of the Riemann sums at the stage
grids. -/
def R.integral {f : R → R} {M : Nat} {ω : Nat → Nat} (hf : R.UCOn f M ω) {a b : Q}
    (ha : Q.Le (Q.abs a) (qn M)) (hb : Q.Le (Q.abs b) (qn M)) : R :=
  (R.intSeq hf ha hb).lim

theorem one_le_ceilQ (q : Q) : 1 ≤ Q.ceilQ q := Nat.le_add_left 1 _

/-- **The integral is an integral**: `R.integral` satisfies `R.IsIntegralOn` with the modulus `δ k = ω (2k + 1)`. -/
theorem R.integral_spec {f : R → R} {M : Nat} {ω : Nat → Nat} (hf : R.UCOn f M ω) {a b : Q}
    (ha : Q.Le (Q.abs a) (qn M)) (hb : Q.Le (Q.abs b) (qn M)) :
    R.IsIntegralOn f a b (R.integral hf ha hb) (fun k => ω (2 * k + 1)) := by
  intro k N hmesh
  refine R.le_of_le_add_small (c := 1) fun i => ?_
  have hκ : 2 * k + 1 ≤ intK a b (i + 2 * k + 1) := by
    unfold intK
    exact Nat.le_trans (Nat.le_trans (Nat.le_add_left (2 * k + 1) i) (Nat.le_succ _))
      (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) (one_le_ceilQ _)))
  have m1 := intN_mesh ω a b (i := i + 2 * k + 1) (d := 2 * k + 1) (Nat.le_trans (le_wmax ω _) (wmax_mono ω hκ))
  have cl := R.RS_close hf ha hb m1 hmesh
  have nr := (R.intSeq hf ha hb).lim_spec i (i + 2 * k + 1) (Nat.le_trans (Nat.le_add_right i (2 * k)) (Nat.le_succ _))
  have ls := R.abs_sub_le_of (R.le_of_near nr) (R.le_of_near (R.near_symm nr))
  change R.Le (R.abs (R.RS f a b (intN ω a b (i + 2 * k + 1)) + -R.integral hf ha hb)) (R.ofQ (invSucc i)) at ls
  generalize R.integral hf ha hb = L at ls ⊢
  generalize R.RS f a b (intN ω a b (i + 2 * k + 1)) = X at ls cl
  have eD : R.Eqv (L + -R.RS f a b N) (-(X + -L) + (X + -R.RS f a b N)) :=
    RE.eqv [L, R.RS f a b N, X] (e1 := .add (.var 0) (.neg (.var 1)))
      (e2 := .add (.neg (.add (.var 2) (.neg (.var 0)))) (.add (.var 2) (.neg (.var 1)))) fun v => by
      show Q.Eqv (v 0 + -v 1) (-(v 2 + -v 0) + (v 2 + -v 1)); generalize v 0 = x; generalize v 1 = y; generalize v 2 = z; pring
  refine R.le_of_eqv_of_le (R.abs_respects eD) (R.le_trans (R.abs_add_le _ _)
    (R.le_trans (R.add_le_add (R.le_of_eqv_of_le (R.abs_neg_eqv _) ls) cl) (R.le_of_eqv ?_)))
  refine R.eqv_trans R.ofQ_add (R.eqv_trans (R.ofQ_eqv ?_) (R.eqv_symm R.ofQ_add))
  generalize Q.abs (b - a) = A
  show Q.Eqv (invSucc i + (invSucc (2 * k + 1) * A + invSucc (2 * k + 1) * A)) (invSucc k * A + qn 1 * invSucc i)
  pring

/-- **The constructed integral is `F(b) − F(a)`** whenever `F' = f`: by the fundamental theorem of calculus and
uniqueness of integrals. -/
theorem R.integral_eq_of_deriv {f F : R → R} {M : Nat} {ω ωF : Nat → Nat} (hf : R.UCOn f M ω)
    (hF : R.HasDerivOnR F f M ωF) (hFe : ∀ {u v : R}, R.Eqv u v → R.Eqv (F u) (F v)) (hM : 1 ≤ M) {a b : Q}
    (ha : Q.Le (Q.abs a) (qn M)) (hb : Q.Le (Q.abs b) (qn M)) :
    R.Eqv (R.integral hf ha hb) (F (R.ofQ b) + -F (R.ofQ a)) :=
  R.integral_unique (R.integral_spec hf ha hb) (R.ftc hF hFe hM ha hb)

end TDLean.PureReal
