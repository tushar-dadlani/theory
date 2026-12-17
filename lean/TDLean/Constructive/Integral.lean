/-
  TDLean.Constructive.Integral -- the integral of a uniformly continuous function, as a real.

  For `f` uniformly continuous on `[−M, M]` with modulus `ω` (`R.UCOn`, the modulus as data) and
  rational `a, b ∈ [−M, M]`:

  * **refinement**: splitting each of the `N + 1` steps into `q + 1` changes the Riemann sum by at
    most `|b − a|/(k+1)` once the mesh is `≤ 1/(ω k + 1)` (the fine sum regrouped as a double
    sum, each coarse term `f(tᵢ) h = Σⱼ f(tᵢ) h'` compared term by term);
  * two fine grids are compared through their common refinement;
  * the Riemann sums at the computed grids `N_i` are a Cauchy sequence with a modulus, and
    **`R.integral`** is its limit (`CauchySeq.lim`), which **is an integral** (`R.IsIntegralOn`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.FTC
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

/-! ## Regrouping finite sums -/

theorem R.sumR_congr {g g' : Nat → R} : ∀ {n : Nat}, (∀ i, i ≤ n → R.Eqv (g i) (g' i)) →
    R.Eqv (R.sumR g n) (R.sumR g' n)
  | 0, h => h 0 (Nat.le_refl 0)
  | _ + 1, h => R.add_respects (R.sumR_congr fun i hi => h i (Nat.le_succ_of_le hi))
      (h _ (Nat.le_refl _))

theorem R.sumR_sub (g g' : Nat → R) : ∀ n,
    R.Eqv (R.sumR g n + -R.sumR g' n) (R.sumR (fun i => g i + -g' i) n)
  | 0 => R.eqv_refl _
  | n + 1 => R.eqv_trans
      (RE.eqv [R.sumR g n, R.sumR g' n, g (n + 1), g' (n + 1)]
        (e1 := .add (.add (.var 0) (.var 2)) (.neg (.add (.var 1) (.var 3))))
        (e2 := .add (.add (.var 0) (.neg (.var 1))) (.add (.var 2) (.neg (.var 3)))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
          Int.natCast_mul]; iring)
      (R.add_respects (R.sumR_sub g g' n) (R.eqv_refl _))

/-- `Σ_{i ≤ m + q + 1} g = Σ_{i ≤ m} g + Σ_{j ≤ q} g(m + 1 + j)`. -/
theorem R.sumR_split (g : Nat → R) (m : Nat) : ∀ q,
    R.Eqv (R.sumR g (m + (q + 1))) (R.sumR g m + R.sumR (fun j => g (m + 1 + j)) q)
  | 0 => R.eqv_refl _
  | q + 1 => by
    change R.Eqv (R.sumR g (m + (q + 1)) + g (m + (q + 1) + 1))
      (R.sumR g m + (R.sumR (fun j => g (m + 1 + j)) q + g (m + 1 + (q + 1))))
    rw [show m + 1 + (q + 1) = m + (q + 1) + 1 by omega]
    exact R.eqv_trans (R.add_respects (R.sumR_split g m q) (R.eqv_refl _))
      (RE.eqv [R.sumR g m, R.sumR (fun j => g (m + 1 + j)) q, g (m + (q + 1) + 1)]
        (e1 := .add (.add (.var 0) (.var 1)) (.var 2))
        (e2 := .add (.var 0) (.add (.var 1) (.var 2))) fun v => by
        simp only [RE.ev]; exact Q.add_assoc _ _ _)

/-- **Regrouping**: `Σ_{r < (N+1)(q+1)} g r = Σ_{i ≤ N} Σ_{j ≤ q} g (i(q+1) + j)`. -/
theorem R.sumR_nest (g : Nat → R) (q : Nat) : ∀ N,
    R.Eqv (R.sumR g ((N + 1) * (q + 1) - 1))
      (R.sumR (fun i => R.sumR (fun j => g (i * (q + 1) + j)) q) N)
  | 0 => by
    rw [show (0 + 1) * (q + 1) - 1 = q by omega]
    exact R.sumR_congr fun j _ => by rw [Nat.zero_mul, Nat.zero_add]; exact R.eqv_refl _
  | N + 1 => by
    rw [show (N + 1 + 1) * (q + 1) - 1 = ((N + 1) * (q + 1) - 1) + (q + 1) by
      have : 1 ≤ (N + 1) * (q + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
      rw [Nat.add_mul (N + 1) 1 (q + 1), Nat.one_mul]; omega]
    refine R.eqv_trans (R.sumR_split g _ q) (R.add_respects (R.sumR_nest g q N) ?_)
    exact R.sumR_congr fun j _ => by
      rw [show (N + 1) * (q + 1) - 1 + 1 + j = (N + 1) * (q + 1) + j by
        have : 1 ≤ (N + 1) * (q + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
        omega]
      exact R.eqv_refl _

theorem R.sumR_const_mul (X : R) (c : Q) : ∀ q,
    R.Eqv (R.sumR (fun _ => X * R.ofQ c) q) (X * R.ofQ (ofInt ((q + 1 : Nat) : Int) * c))
  | 0 => R.mul_respects (R.eqv_refl X) (R.ofQ_eqv (Q.eqv_symm (one_mul' c)))
  | q + 1 => R.eqv_trans (R.add_respects (R.sumR_const_mul X c q) (R.eqv_refl _))
      (R.eqv_trans (RE.eqv [X]
        (e1 := .add (.mul (.var 0) (.const (ofInt ((q + 1 : Nat) : Int) * c)))
          (.mul (.var 0) (.const c)))
        (e2 := .mul (.var 0) (.const (ofInt ((q + 1 : Nat) : Int) * c + c))) fun v => by
          simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den,
            Int.natCast_mul]; iring)
        (R.mul_respects (R.eqv_refl X) (R.ofQ_eqv (succ_mul_eqv (q + 1) c))))

/-! ## Refined grids -/

theorem step_refine (a b : Q) {N q P : Nat} (hP : P + 1 = (N + 1) * (q + 1)) :
    Q.Eqv (R.step a b N) (ofInt ((q + 1 : Nat) : Int) * R.step a b P) := by
  unfold R.step
  generalize b - a = d
  unfold Q.Eqv; simp only [mul_num, mul_den, ofInt, invSucc, Int.natCast_mul]
  rw [hP]; first | iring | (push_cast; iring)

theorem pt_refine (a b : Q) {N q P : Nat} (hP : P + 1 = (N + 1) * (q + 1)) (i j : Nat) :
    Q.Eqv (R.pt a b P (i * (q + 1) + j)) (R.pt a b N i + ofInt (j : Int) * R.step a b P) := by
  unfold R.pt
  refine Q.eqv_trans ?_ (Q.add_respects (Q.add_respects (Q.eqv_refl a) (Q.mul_respects
    (Q.eqv_refl _) (Q.eqv_symm (step_refine a b hP)))) (Q.eqv_refl _))
  generalize R.step a b P = s
  unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, ofInt, Int.natCast_mul]
  first | iring | (push_cast; iring)

theorem pt_dist (a b : Q) {N q P : Nat} (hP : P + 1 = (N + 1) * (q + 1)) (i : Nat) {j : Nat}
    (hj : j ≤ q) :
    Q.Le (Q.abs (R.pt a b N i - R.pt a b P (i * (q + 1) + j))) (Q.abs (R.step a b N)) := by
  have e : Q.Eqv (R.pt a b N i - R.pt a b P (i * (q + 1) + j))
      (-(ofInt (j : Int) * R.step a b P)) :=
    Q.eqv_trans (Q.add_respects (Q.eqv_refl _) (Q.neg_respects (pt_refine a b hP i j)))
      (by generalize R.pt a b N i = t; generalize ofInt (j : Int) * R.step a b P = w
          unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, Int.natCast_mul]; iring)
  refine Q.le_of_eqv_of_le (Q.eqv_symm (Q.eqv_trans (Q.abs_respects e) (Q.eqv_trans (abs_neg _)
    (Q.eqv_trans (abs_mul _ _) (Q.mul_respects (Q.abs_of_nonneg (ofInt_nonneg j))
      (Q.eqv_refl _)))))) ?_
  refine Q.le_trans (Q.mul_le_mul (ofInt_nonneg _)
    (ofInt_le (Int.ofNat_le.2 (Nat.le_succ_of_le hj)))
    (abs_nonneg _) (Q.le_refl _)) ?_
  refine Q.le_of_eqv (Q.eqv_trans (Q.mul_respects (Q.eqv_symm (Q.abs_of_nonneg (ofInt_nonneg _)))
    (Q.eqv_refl _)) (Q.eqv_trans (Q.eqv_symm (abs_mul _ _))
      (Q.abs_respects (Q.eqv_symm (step_refine a b hP)))))

/-! ## Uniform continuity, and refinement of Riemann sums -/

/-- **Uniform continuity on `[−M, M]`, with the modulus as data.** -/
def R.UCOn (f : R → R) (M : Nat) (ω : Nat → Nat) : Prop :=
  ∀ k x y, R.Le (R.abs x) (R.ofQ (mq M)) → R.Le (R.abs y) (R.ofQ (mq M)) →
    R.Le (R.abs (x + -y)) (R.ofQ (invSucc (ω k))) → R.Le (R.abs (f x + -f y)) (R.ofQ (invSucc k))

theorem R.abs_ofQ_le {t c : Q} (h : Q.Le (Q.abs t) c) : R.Le (R.abs (R.ofQ t)) (R.ofQ c) :=
  fun n => Q.le_trans h (Q.le_add_of_nonneg_right (add_nonneg (invSucc_nonneg n)
    (invSucc_nonneg n)))

theorem R.abs_ofQ_sub_le {t s c : Q} (h : Q.Le (Q.abs (t - s)) c) :
    R.Le (R.abs (R.ofQ t + -R.ofQ s)) (R.ofQ c) := fun n =>
  Q.le_trans h (Q.le_add_of_nonneg_right (add_nonneg (invSucc_nonneg n) (invSucc_nonneg n)))

/-- **Refinement**: splitting each step into `q + 1` changes the Riemann sum by at most
  `|b − a|/(k+1)` once the mesh is `≤ 1/(ω k + 1)`. -/
theorem R.RS_refine {f : R → R} {M : Nat} {ω : Nat → Nat} (hf : R.UCOn f M ω)
    {a b : Q} (ha : Q.Le (Q.abs a) (mq M))
    (hb : Q.Le (Q.abs b) (mq M)) {N q k : Nat}
    (hmesh : Q.Le (Q.abs (R.step a b N)) (invSucc (ω k))) :
    R.Le (R.abs (R.RS f a b N + -R.RS f a b ((N + 1) * (q + 1) - 1)))
      (R.ofQ (invSucc k * Q.abs (b - a))) := by
  have hpos : 1 ≤ (N + 1) * (q + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  generalize hPd : (N + 1) * (q + 1) - 1 = P
  have hP : P + 1 = (N + 1) * (q + 1) := by omega
  -- regroup the fine sum, and compare term by term
  have nest := R.sumR_nest (fun r => f (R.ofQ (R.pt a b P r)) * R.ofQ (R.step a b P)) q N
  rw [hPd] at nest
  change R.Le (R.abs (R.sumR (fun i => f (R.ofQ (R.pt a b N i)) * R.ofQ (R.step a b N)) N +
    -R.sumR (fun r => f (R.ofQ (R.pt a b P r)) * R.ofQ (R.step a b P)) P)) _
  refine R.le_of_eqv_of_le (R.abs_respects (R.eqv_trans (R.add_respects (R.eqv_refl _)
    (R.neg_respects nest)) (R.sumR_sub _ _ N))) ?_
  refine R.le_trans (R.abs_sumR_le _ N) (R.le_trans (R.sumR_le (c := fun _ =>
    R.ofQ (invSucc k * Q.abs (R.step a b N))) ?_) (R.le_of_eqv (R.eqv_trans (R.sumR_const _ N)
      (R.ofQ_eqv (total_eqv N k a b)))))
  intro i hi
  -- the coarse term `f(tᵢ) h = Σⱼ f(tᵢ) h'`
  have ec : R.Eqv (f (R.ofQ (R.pt a b N i)) * R.ofQ (R.step a b N))
      (R.sumR (fun _ => f (R.ofQ (R.pt a b N i)) * R.ofQ (R.step a b P)) q) :=
    R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.ofQ_eqv (step_refine a b hP)))
      (R.eqv_symm (R.sumR_const_mul _ _ q))
  refine R.le_of_eqv_of_le (R.abs_respects (R.eqv_trans (R.add_respects ec (R.eqv_refl _))
    (R.sumR_sub _ _ q))) ?_
  refine R.le_trans (R.abs_sumR_le _ q) (R.le_trans (R.sumR_le (c := fun _ =>
    R.ofQ (invSucc k * Q.abs (R.step a b P))) ?_) (R.le_of_eqv (R.eqv_trans (R.sumR_const _ q)
      (R.ofQ_eqv ?_))))
  · intro j hj
    have hd : R.Le (R.abs (R.ofQ (R.pt a b N i) + -R.ofQ (R.pt a b P (i * (q + 1) + j))))
        (R.ofQ (invSucc (ω k))) := R.abs_ofQ_sub_le (Q.le_trans (pt_dist a b hP i hj) hmesh)
    have h1 : R.Le (R.abs (R.ofQ (R.pt a b N i))) (R.ofQ (mq M)) :=
      R.abs_ofQ_le (pt_le ha hb (by omega))
    have h2 : R.Le (R.abs (R.ofQ (R.pt a b P (i * (q + 1) + j)))) (R.ofQ (mq M)) :=
      R.abs_ofQ_le (pt_le ha hb (by
        have : i * (q + 1) + j ≤ N * (q + 1) + q := Nat.add_le_add (Nat.mul_le_mul_right _ hi) hj
        have : (N + 1) * (q + 1) = N * (q + 1) + (q + 1) := by iring
        omega))
    have hu := hf k _ _ h1 h2 hd
    have e : R.Eqv (f (R.ofQ (R.pt a b N i)) * R.ofQ (R.step a b P) +
        -(f (R.ofQ (R.pt a b P (i * (q + 1) + j))) * R.ofQ (R.step a b P)))
        ((f (R.ofQ (R.pt a b N i)) + -f (R.ofQ (R.pt a b P (i * (q + 1) + j)))) *
          R.ofQ (R.step a b P)) :=
      RE.eqv [f (R.ofQ (R.pt a b N i)), f (R.ofQ (R.pt a b P (i * (q + 1) + j))),
          R.ofQ (R.step a b P)]
        (e1 := .add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 2))))
        (e2 := .mul (.add (.var 0) (.neg (.var 1))) (.var 2)) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
          mul_num, mul_den, Int.natCast_mul]; iring
    refine R.le_of_eqv_of_le (R.abs_respects e) (R.le_trans (R.abs_mul_le_of (invSucc_nonneg _) hu)
      (R.le_of_eqv ?_))
    exact RE.eqv [] (e1 := .mul (.const (invSucc k)) (.abs (.const (R.step a b P))))
      (e2 := .const (invSucc k * Q.abs (R.step a b P))) fun _ => Q.eqv_refl _
  · -- `(q+1) · |h'|/(k+1) = |h|/(k+1)`
    have e := Q.abs_respects (step_refine a b hP)
    refine Q.eqv_trans ?_ (Q.mul_respects (Q.eqv_refl _) (Q.eqv_symm e))
    refine Q.eqv_trans ?_ (Q.mul_respects (Q.eqv_refl _) (Q.eqv_symm (Q.eqv_trans (abs_mul _ _)
      (Q.mul_respects (Q.abs_of_nonneg (ofInt_nonneg _)) (Q.eqv_refl _)))))
    generalize Q.abs (R.step a b P) = w
    unfold Q.Eqv; simp only [mul_num, mul_den, Int.natCast_mul]; iring

/-- **Two fine grids are close**: both are compared with their common refinement. -/
theorem R.RS_close {f : R → R} {M : Nat} {ω : Nat → Nat} (hf : R.UCOn f M ω)
    {a b : Q} (ha : Q.Le (Q.abs a) (mq M))
    (hb : Q.Le (Q.abs b) (mq M)) {N N' k : Nat}
    (h1 : Q.Le (Q.abs (R.step a b N)) (invSucc (ω k)))
    (h2 : Q.Le (Q.abs (R.step a b N')) (invSucc (ω k))) :
    R.Le (R.abs (R.RS f a b N + -R.RS f a b N'))
      (R.ofQ (invSucc k * Q.abs (b - a) + invSucc k * Q.abs (b - a))) := by
  have r1 := R.RS_refine (q := N') hf ha hb h1
  have r2 := R.RS_refine (q := N) hf ha hb h2
  rw [Nat.mul_comm (N' + 1) (N + 1)] at r2
  generalize R.RS f a b ((N + 1) * (N' + 1) - 1) = S at r1 r2
  have eD : R.Eqv (R.RS f a b N + -R.RS f a b N') ((R.RS f a b N + -S) + -(R.RS f a b N' + -S)) :=
    RE.eqv [R.RS f a b N, R.RS f a b N', S] (e1 := .add (.var 0) (.neg (.var 1)))
      (e2 := .add (.add (.var 0) (.neg (.var 2))) (.neg (.add (.var 1) (.neg (.var 2)))))
      fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        Int.natCast_mul]; iring
  have eN : R.Eqv (R.abs (-(R.RS f a b N' + -S))) (R.abs (R.RS f a b N' + -S)) :=
    RE.eqv [R.RS f a b N' + -S] (e1 := .abs (.neg (.var 0))) (e2 := .abs (.var 0)) fun _ => by
      simp only [RE.ev]; exact abs_neg _
  exact R.le_of_eqv_of_le (R.abs_respects eD) (R.le_trans (R.abs_add_le _ _)
    (R.le_trans (R.add_le_add r1 (R.le_of_eqv_of_le eN r2)) (R.le_of_eqv R.ofQ_add)))

/-! ## The integral -/

/-- A monotone modulus above `ω`: `ω 0 + ⋯ + ω k`. -/
def wmax (ω : Nat → Nat) : Nat → Nat
  | 0 => ω 0
  | k + 1 => wmax ω k + ω (k + 1)

theorem le_wmax (ω : Nat → Nat) : ∀ k, ω k ≤ wmax ω k
  | 0 => Nat.le_refl _
  | _ + 1 => Nat.le_add_left _ _

theorem wmax_mono (ω : Nat → Nat) {k l : Nat} (h : k ≤ l) : wmax ω k ≤ wmax ω l := by
  induction l with
  | zero => rw [Nat.le_zero.1 h]
  | succ l ih =>
    cases Nat.decLe k l with
    | isTrue hk => exact Nat.le_trans (ih hk) (Nat.le_add_right _ _)
    | isFalse hk => rw [show k = l + 1 by omega]

theorem four_le_six (j : Nat) :
    Q.Le ((invSucc j + invSucc j) + (invSucc j + invSucc j)) (frac 6 j) := by
  unfold Q.Le; simp only [add_num, add_den, invSucc, frac, Int.natCast_mul]
  push_cast
  have h : (0 : Int) ≤ (j : Int) + 1 := by omega
  have e : ((((1 : Int) * ((j : Int) + 1) + 1 * ((j : Int) + 1)) *
      (((j : Int) + 1) * ((j : Int) + 1)) +
      (1 * ((j : Int) + 1) + 1 * ((j : Int) + 1)) * (((j : Int) + 1) * ((j : Int) + 1))) *
      ((j : Int) + 1)) = 4 * ((((j : Int) + 1) * ((j : Int) + 1)) * (((j : Int) + 1) *
        ((j : Int) + 1))) := by iring
  rw [e]
  have : 0 ≤ (((j : Int) + 1) * ((j : Int) + 1)) * (((j : Int) + 1) * ((j : Int) + 1)) :=
    Int.mul_nonneg (Int.mul_nonneg h h) (Int.mul_nonneg h h)
  have e2 : (6 : Int) * (((j : Int) + 1) * ((j : Int) + 1) * (((j : Int) + 1) * ((j : Int) + 1))) =
      6 * ((((j : Int) + 1) * ((j : Int) + 1)) * (((j : Int) + 1) * ((j : Int) + 1))) := rfl
  omega

/-- A real bound on `|x − y|` gives the pointwise bound of `R.Near`. -/
theorem R.near_of_le {x y : R} {c : Q} (h : R.Le (R.abs (x + -y)) (R.ofQ c)) (n : Nat) :
    Q.Le (Q.abs (x.seq n - y.seq n)) (c + (invSucc n + invSucc n)) :=
  le_of_forall_le_add_frac fun j => by
    have hm : Q.Le (Q.abs (x.seq (2 * (n + j) + 1) + -y.seq (2 * (n + j) + 1)))
        (c + (invSucc (n + j) + invSucc (n + j))) := h (n + j)
    have rg : ∀ (z : R) {p q : Nat}, Q.Le (Q.abs (z.seq p - z.seq q)) (invSucc p + invSucc q) :=
      fun z p q => z.reg p q
    have tri := Q.le_of_eqv_of_le (Q.eqv_symm (Q.abs_respects (sub_split3 (x.seq n)
        (x.seq (2 * (n + j) + 1)) (y.seq (2 * (n + j) + 1)) (y.seq n))))
      (Q.le_trans (Q.abs_add_le _ _) (Q.add_le_add (rg x)
        (Q.le_trans (Q.abs_add_le _ _) (Q.add_le_add hm (rg y)))))
    refine Q.le_trans tri (Q.le_trans (Q.le_of_eqv ?_) (Q.add_le_add (Q.le_refl _)
      (Q.le_trans (Q.add_le_add (Q.add_le_add (invSucc_anti (show j ≤ 2 * (n + j) + 1 by omega))
        (invSucc_anti (show j ≤ 2 * (n + j) + 1 by omega)))
        (Q.add_le_add (invSucc_anti (show j ≤ n + j by omega))
          (invSucc_anti (show j ≤ n + j by omega)))) (four_le_six j))))
    unfold Q.Eqv; simp only [add_num, add_den, Int.natCast_mul]; iring

/-- `R.Near` gives a real bound on `|x − y|`. -/
theorem R.le_of_near {x y : R} {k : Nat} (h : R.Near k x y) :
    R.Le (R.abs (x + -y)) (R.ofQ (invSucc k)) := fun n =>
  Q.le_trans (h (2 * n + 1)) (Q.add_le_add (Q.le_refl _)
    (Q.add_le_add (invSucc_anti (by omega)) (invSucc_anti (by omega))))

theorem invSucc_le_six (j : Nat) : Q.Le (invSucc j) (frac 6 j) := by
  unfold Q.Le; change (1 : Int) * ((j + 1 : Nat) : Int) ≤ 6 * ((j + 1 : Nat) : Int)
  have : (0 : Int) ≤ ((j + 1 : Nat) : Int) := Int.natCast_nonneg _
  omega

/-- `X ≤ c + 1/(i+1)` for every `i` gives `X ≤ c`. -/
theorem R.le_of_le_add_all {X : R} {c : Q} (h : ∀ i, R.Le X (R.ofQ (c + invSucc i))) :
    R.Le X (R.ofQ c) := fun n =>
  le_of_forall_le_add_frac fun j => by
    have : Q.Le (X.seq n) ((c + invSucc j) + (invSucc n + invSucc n)) := h j n
    refine Q.le_trans this (Q.le_trans (Q.le_of_eqv ?_)
      (Q.add_le_add (Q.le_refl _) (invSucc_le_six j)))
    change Q.Eqv ((c + invSucc j) + (invSucc n + invSucc n)) ((c + (invSucc n + invSucc n)) +
      invSucc j)
    unfold Q.Eqv; simp only [add_num, add_den, Int.natCast_mul]; iring

/-- The grid at stage `i`: `N_i = ⌈|b − a|⌉ (wmax ω (κ i) + 1)`, `κ i = 2⌈|b − a|⌉(i+1)`. -/
def intK (a b : Q) (i : Nat) : Nat := 2 * ceilQ (Q.abs (b - a)) * (i + 1)
def intN (ω : Nat → Nat) (a b : Q) (i : Nat) : Nat :=
  ceilQ (Q.abs (b - a)) * (wmax ω (intK a b i) + 1)

theorem intN_mesh (ω : Nat → Nat) (a b : Q) {i d : Nat} (h : ω d ≤ wmax ω (intK a b i)) :
    Q.Le (Q.abs (R.step a b (intN ω a b i))) (invSucc (ω d)) :=
  Q.le_trans (mesh_le a b (Nat.le_succ _)) (invSucc_anti h)

theorem intK_mono (a b : Q) {k i : Nat} (h : k ≤ i) : intK a b k ≤ intK a b i :=
  Nat.mul_le_mul_left _ (Nat.succ_le_succ h)

theorem two_err_cB (a b : Q) (k : Nat) :
    Q.Le (invSucc (intK a b k) * Q.abs (b - a) + invSucc (intK a b k) * Q.abs (b - a))
      (invSucc k) := by
  have hc : Q.Le (Q.abs (b - a)) (ofInt ((ceilQ (Q.abs (b - a)) : Nat) : Int)) := Q.le_ceil _
  unfold intK
  generalize ceilQ (Q.abs (b - a)) = c at hc ⊢
  refine Q.le_trans (Q.add_le_add (Q.mul_le_mul_left' (invSucc_nonneg _) hc)
    (Q.mul_le_mul_left' (invSucc_nonneg _) hc)) ?_
  refine Q.le_trans (Q.le_of_eqv ?_) (ofInt_mul_invSucc_le (S := 2 * c) (p := 2 * c * (k + 1))
    (m := k) (Nat.le_succ _))
  unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, ofInt, invSucc, Int.natCast_mul]
  first | iring | (push_cast; iring)

/-- The Riemann sums at the stage grids, as a Cauchy sequence with modulus `μ k = k`. -/
def R.intSeq {f : R → R} {M : Nat} {ω : Nat → Nat} (hf : R.UCOn f M ω)
    {a b : Q} (ha : Q.Le (Q.abs a) (mq M))
    (hb : Q.Le (Q.abs b) (mq M)) : CauchySeq where
  xs i := R.RS f a b (intN ω a b i)
  μ k := k
  cauchy k i j hi hj := fun n => by
    have m1 := intN_mesh ω a b (i := i) (d := intK a b k)
      (Nat.le_trans (le_wmax ω _) (wmax_mono ω (intK_mono a b hi)))
    have m2 := intN_mesh ω a b (i := j) (d := intK a b k)
      (Nat.le_trans (le_wmax ω _) (wmax_mono ω (intK_mono a b hj)))
    exact Q.le_trans (R.near_of_le (R.RS_close hf ha hb m1 m2) n)
      (Q.add_le_add (two_err_cB a b k) (Q.le_refl _))

/-- **The integral of a uniformly continuous function**, as a real: the limit of the Riemann
  sums at the stage grids. -/
def R.integral {f : R → R} {M : Nat} {ω : Nat → Nat} (hf : R.UCOn f M ω)
    {a b : Q} (ha : Q.Le (Q.abs a) (mq M))
    (hb : Q.Le (Q.abs b) (mq M)) : R :=
  (R.intSeq hf ha hb).lim

theorem half_err (k : Nat) (A : Q) :
    Q.Eqv (invSucc (2 * k + 1) * A + invSucc (2 * k + 1) * A) (invSucc k * A) :=
  Q.eqv_trans (Q.eqv_symm (add_mul' _ _ _)) (Q.mul_respects (invSucc_double k) (Q.eqv_refl _))

/-- **The integral is an integral**: `R.integral` satisfies `R.IsIntegralOn` with the modulus
  `δ k = ω (2k + 1)`. -/
theorem R.integral_spec {f : R → R} {M : Nat} {ω : Nat → Nat} (hf : R.UCOn f M ω)
    {a b : Q} (ha : Q.Le (Q.abs a) (mq M))
    (hb : Q.Le (Q.abs b) (mq M)) :
    R.IsIntegralOn f a b (R.integral hf ha hb) (fun k => ω (2 * k + 1)) := by
  intro k N hmesh
  refine R.le_of_le_add_all fun i => ?_
  -- through the stage `i' = i + 2k + 1`
  have hκ : 2 * k + 1 ≤ intK a b (i + 2 * k + 1) := by
    unfold intK
    have : 1 ≤ ceilQ (Q.abs (b - a)) := ceilQ_pos _
    have := Nat.le_mul_of_pos_left (i + 2 * k + 1 + 1) (show 0 < 2 * ceilQ (Q.abs (b - a)) by omega)
    omega
  have m1 := intN_mesh ω a b (i := i + 2 * k + 1) (d := 2 * k + 1)
    (Nat.le_trans (le_wmax ω _) (wmax_mono ω hκ))
  have cl := R.RS_close hf ha hb m1 hmesh
  have ls := R.le_of_near ((R.intSeq hf ha hb).lim_spec i (i + 2 * k + 1)
    (by change i ≤ i + 2 * k + 1; omega))
  change R.Le (R.abs (R.RS f a b (intN ω a b (i + 2 * k + 1)) + -R.integral hf ha hb))
    (R.ofQ (invSucc i)) at ls
  generalize R.integral hf ha hb = L at ls ⊢
  generalize R.RS f a b (intN ω a b (i + 2 * k + 1)) = X at ls cl
  have eD : R.Eqv (L + -R.RS f a b N) (-(X + -L) + (X + -R.RS f a b N)) :=
    RE.eqv [L, R.RS f a b N, X] (e1 := .add (.var 0) (.neg (.var 1)))
      (e2 := .add (.neg (.add (.var 2) (.neg (.var 0)))) (.add (.var 2) (.neg (.var 1))))
      fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        Int.natCast_mul]; iring
  have eN : R.Eqv (R.abs (-(X + -L))) (R.abs (X + -L)) :=
    RE.eqv [X + -L] (e1 := .abs (.neg (.var 0))) (e2 := .abs (.var 0)) fun _ => by
      simp only [RE.ev]; exact abs_neg _
  refine R.le_of_eqv_of_le (R.abs_respects eD) (R.le_trans (R.abs_add_le _ _)
    (R.le_trans (R.add_le_add (R.le_of_eqv_of_le eN ls) cl) (R.le_of_eqv_of_le R.ofQ_add
      (R.ofQ_le (Q.le_of_eqv ?_)))))
  exact Q.eqv_trans (Q.add_respects (Q.eqv_refl _) (half_err k _)) (Q.add_comm _ _)

/-- **The constructed integral is `F(b) − F(a)`** whenever `F' = f`: by the fundamental theorem
  of calculus and uniqueness of integrals. -/
theorem R.integral_eq_of_deriv {f F : R → R} {M : Nat} {ω ωF : Nat → Nat} (hf : R.UCOn f M ω)
    (hF : R.HasDerivOnR F f M ωF)
    (hFe : ∀ x y, R.Eqv x y → R.Eqv (F x) (F y)) (hM : 1 ≤ M) {a b : Q}
    (ha : Q.Le (Q.abs a) (mq M)) (hb : Q.Le (Q.abs b) (mq M)) :
    R.Eqv (R.integral hf ha hb) (F (R.ofQ b) + -F (R.ofQ a)) :=
  R.integral_unique (R.integral_spec hf ha hb) (R.ftc hF hFe hM ha hb)

end TDLean.Constructive
