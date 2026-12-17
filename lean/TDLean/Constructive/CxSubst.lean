/-
  TDLean.Constructive.CxSubst -- **substitutions in integrals**: shifts `u ↦ u + q` and
  reflections `u ↦ c − u` by rationals.

  Both come from the Riemann sums: a shift moves the grid onto the shifted grid, and a reflection
  turns the left sum into the right sum of the reflected grid, which is within `|b − a|/(k+1)` of
  the left sum by uniform continuity.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxGammaHolo
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

/-! ## Shifts -/

theorem step_shift (a b q : Q) (N : Nat) : Q.Eqv (R.step (a + q) (b + q) N) (R.step a b N) := by
  unfold R.step; simp only [Q.sub_def']; unfold Q.Eqv
  simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, Int.natCast_mul]; iring

theorem pt_shift (a b q : Q) (N i : Nat) :
    Q.Eqv (R.pt (a + q) (b + q) N i) (R.pt a b N i + q) := by
  unfold R.pt R.step; simp only [Q.sub_def']; unfold Q.Eqv
  simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, Int.natCast_mul]; iring

/-- **`∫ₐᵇ f(u + q) du = ∫_{a+q}^{b+q} f`.** -/
theorem R.integral_shift {f : R → R} {M M' : Nat} {ω ω' : Nat → Nat} (q : Q)
    (hf : R.UCOn f M ω) (hg : R.UCOn (fun x => f (x + R.ofQ q)) M' ω')
    (hfe : ∀ x y, R.Eqv x y → R.Eqv (f x) (f y)) {a b : Q}
    (ha : Q.Le (Q.abs a) (mq M')) (hb : Q.Le (Q.abs b) (mq M'))
    (ha' : Q.Le (Q.abs (a + q)) (mq M)) (hb' : Q.Le (Q.abs (b + q)) (mq M)) :
    R.Eqv (R.integral hg ha hb) (R.integral hf ha' hb') := by
  refine R.integral_unique (R.integral_spec hg ha hb) (δ2 := fun k => ω (2 * k + 1)) ?_
  intro k N hm
  have hs := step_shift a b q N
  have sp := R.integral_spec hf ha' hb' k N (Q.le_of_eqv_of_le (Q.abs_respects (Q.eqv_symm hs)) hm)
  have hRS : R.Eqv (R.RS f (a + q) (b + q) N) (R.RS (fun x => f (x + R.ofQ q)) a b N) :=
    R.sumR_congr fun i _ => R.mul_respects (hfe _ _ (R.eqv_trans (R.ofQ_eqv (pt_shift a b q N i))
      (R.eqv_symm R.ofQ_add))) (R.ofQ_eqv hs)
  refine R.le_of_eqv_of_le (R.abs_respects (R.add_respects (R.eqv_refl _) (R.neg_respects
    (R.eqv_symm hRS)))) (R.le_trans sp (R.ofQ_le (Q.le_of_eqv (Q.mul_respects (Q.eqv_refl _)
      (Q.abs_respects ?_)))))
  simp only [Q.sub_def']; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
    Int.natCast_mul]; iring

/-! ## Reflections -/

theorem R.sumR_shift1 (g : Nat → R) : ∀ n,
    R.Eqv (R.sumR g (n + 1)) (g 0 + R.sumR (fun i => g (i + 1)) n)
  | 0 => R.eqv_refl _
  | n + 1 => R.eqv_trans (R.add_respects (R.sumR_shift1 g n) (R.eqv_refl _))
      (RE.eqv [g 0, R.sumR (fun i => g (i + 1)) n, g (n + 1 + 1)]
        (e1 := .add (.add (.var 0) (.var 1)) (.var 2))
        (e2 := .add (.var 0) (.add (.var 1) (.var 2))) fun v => by qring)

/-- **Reversing a finite sum.** -/
theorem R.sumR_rev : ∀ (N : Nat) (g : Nat → R), R.Eqv (R.sumR g N) (R.sumR (fun j => g (N - j)) N)
  | 0, _ => R.eqv_refl _
  | N + 1, g => by
    refine R.eqv_trans (R.sumR_shift1 g N) (R.eqv_trans (R.add_respects (R.eqv_refl _)
      (R.sumR_rev N (fun i => g (i + 1)))) ?_)
    change R.Eqv _ (R.sumR (fun j => g (N + 1 - j)) N + g (N + 1 - (N + 1)))
    rw [Nat.sub_self]
    refine R.eqv_trans (RE.eqv [g 0, R.sumR (fun j => g (N - j + 1)) N]
      (e1 := .add (.var 0) (.var 1)) (e2 := .add (.var 1) (.var 0)) fun v => by qring)
      (R.add_respects (R.sumR_congr fun j hj => ?_) (R.eqv_refl _))
    rw [show N + 1 - j = N - j + 1 by omega]
    exact R.eqv_refl _

theorem step_nonneg {a b : Q} (hab : Q.Le a b) (N : Nat) : Q.Le 0 (R.step a b N) :=
  Q.mul_nonneg (Q.sub_nonneg' hab) (invSucc_nonneg N)

/-- **Left and right Riemann sums are close.** -/
theorem R.RS_right_close {f : R → R} {M : Nat} {ω : Nat → Nat} (hf : R.UCOn f M ω) {a b : Q}
    (hab : Q.Le a b) (ha : Q.Le (Q.abs a) (mq M)) (hb : Q.Le (Q.abs b) (mq M)) {k N : Nat}
    (hm : Q.Le (Q.abs (R.step a b N)) (invSucc (ω k))) :
    R.Le (R.abs (R.RS f a b N +
        -R.sumR (fun i => f (R.ofQ (R.pt a b N (i + 1))) * R.ofQ (R.step a b N)) N))
      (R.ofQ (invSucc k * Q.abs (b - a))) := by
  have h0 := step_nonneg hab N
  unfold R.RS
  refine R.le_of_eqv_of_le (R.abs_respects (R.sumR_sub _ _ N)) (R.le_trans (R.abs_sumR_le _ N)
    (R.le_trans (R.sumR_le (c := fun _ => R.ofQ (invSucc k * R.step a b N)) fun i hi => ?_)
      (R.le_of_eqv (R.eqv_trans (R.sumR_const _ N) (R.ofQ_eqv ?_)))))
  · have hx := R.abs_ofQ_le (pt_le (N := N) (i := i) ha hb (by omega))
    have hy := R.abs_ofQ_le (pt_le (N := N) (i := i + 1) ha hb (by omega))
    have hxy : R.Le (R.abs (R.ofQ (R.pt a b N i) + -R.ofQ (R.pt a b N (i + 1))))
        (R.ofQ (invSucc (ω k))) := by
      refine R.le_trans (R.le_of_eqv (R.abs_respects (RE.eqv []
        (e1 := .add (.const (R.pt a b N i)) (.neg (.const (R.pt a b N (i + 1)))))
        (e2 := .const (R.pt a b N i + -R.pt a b N (i + 1))) fun _ => Q.eqv_refl _))) (R.abs_ofQ_le
        (Q.le_trans (Q.le_of_eqv (Q.eqv_trans (Q.abs_respects (a' := -R.step a b N) ?_)
          (abs_neg _))) hm))
      unfold R.pt R.step; simp only [Q.sub_def']; unfold Q.Eqv
      simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, ofInt, Int.natCast_mul]
      first | iring | (push_cast; iring)
    have hd := hf k _ _ hx hy hxy
    refine R.le_of_eqv_of_le (R.abs_respects (RE.eqv [f (R.ofQ (R.pt a b N i)),
      f (R.ofQ (R.pt a b N (i + 1)))] (e1 := .add (.mul (.var 0) (.const (R.step a b N)))
        (.neg (.mul (.var 1) (.const (R.step a b N)))))
      (e2 := .mul (.add (.var 0) (.neg (.var 1))) (.const (R.step a b N))) fun v => by qring))
      (R.le_of_eqv_of_le (R.abs_mul_eqv _ _) (R.le_trans (R.mul_le_mul_nonneg hd
        (R.abs_nonneg _)) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg _))
          (R.le_of_eqv (R.abs_of_nonneg (R.ofQ_le h0)))) (R.le_of_eqv (RE.eqv []
          (e1 := .mul (.const (invSucc k)) (.const (R.step a b N)))
          (e2 := .const (invSucc k * R.step a b N)) fun _ => Q.eqv_refl _)))))
  · refine Q.eqv_trans ?_ (Q.mul_respects (Q.eqv_refl _) (Q.eqv_symm (Q.abs_of_nonneg
      (Q.sub_nonneg' hab))))
    unfold R.step; simp only [Q.sub_def']; unfold Q.Eqv
    simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, ofInt, invSucc,
      Int.natCast_mul]; first | iring | (push_cast; iring)

theorem step_refl (a b c : Q) (N : Nat) : Q.Eqv (R.step (c - b) (c - a) N) (R.step a b N) := by
  unfold R.step; simp only [Q.sub_def']; unfold Q.Eqv
  simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, Int.natCast_mul]; iring

theorem pt_refl (a b c : Q) {N j : Nat} (hj : j ≤ N) :
    Q.Eqv (c + -R.pt a b N (N - j)) (R.pt (c - b) (c - a) N (j + 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, N = j + m := ⟨N - j, by omega⟩
  rw [show j + m - j = m by omega]
  unfold R.pt R.step; simp only [Q.sub_def']; unfold Q.Eqv
  simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, ofInt, invSucc,
    Int.natCast_mul]; first | iring | (push_cast; iring)

/-- **`∫ₐᵇ f(c − u) du = ∫_{c−b}^{c−a} f`.** -/
theorem R.integral_refl {f : R → R} {M M' : Nat} {ω ω' : Nat → Nat} (c : Q)
    (hf : R.UCOn f M ω) (hg : R.UCOn (fun x => f (R.ofQ c + -x)) M' ω')
    (hfe : ∀ x y, R.Eqv x y → R.Eqv (f x) (f y)) {a b : Q} (hab : Q.Le a b)
    (ha : Q.Le (Q.abs a) (mq M')) (hb : Q.Le (Q.abs b) (mq M'))
    (ha' : Q.Le (Q.abs (c - b)) (mq M)) (hb' : Q.Le (Q.abs (c - a)) (mq M)) :
    R.Eqv (R.integral hg ha hb) (R.integral hf ha' hb') := by
  refine R.integral_unique (R.integral_spec hg ha hb)
    (δ2 := fun k => ω (2 * (2 * k + 1) + 1) + ω (2 * k + 1)) ?_
  intro k N hm
  have hab' : Q.Le (c - b) (c - a) := by
    simp only [Q.sub_def']
    exact Q.add_le_add (Q.le_refl c) (Q.neg_le_neg' hab)
  have hs := step_refl a b c N
  have hm' : Q.Le (Q.abs (R.step (c - b) (c - a) N)) (invSucc (ω (2 * (2 * k + 1) + 1) +
      ω (2 * k + 1))) := Q.le_of_eqv_of_le (Q.abs_respects (Q.eqv_symm hs)) hm
  have sp := R.integral_spec hf ha' hb' (2 * k + 1) N (Q.le_trans hm'
    (invSucc_anti (Nat.le_add_right _ _)))
  have cl := R.RS_right_close hf hab' ha' hb' (k := 2 * k + 1) (Q.le_trans hm'
    (invSucc_anti (Nat.le_add_left _ _)))
  have hRS : R.Eqv (R.RS (fun x => f (R.ofQ c + -x)) a b N)
      (R.sumR (fun i => f (R.ofQ (R.pt (c - b) (c - a) N (i + 1))) *
        R.ofQ (R.step (c - b) (c - a) N)) N) :=
    R.eqv_trans (R.sumR_rev N _) (R.sumR_congr fun j hj => R.mul_respects (hfe _ _
      (R.eqv_trans (RE.eqv [] (e1 := .add (.const c) (.neg (.const (R.pt a b N (N - j)))))
        (e2 := .const (c + -R.pt a b N (N - j))) fun _ => Q.eqv_refl _)
        (R.ofQ_eqv (pt_refl a b c hj)))) (R.ofQ_eqv (Q.eqv_symm hs)))
  generalize R.integral hf ha' hb' = J at sp ⊢
  generalize R.RS f (c - b) (c - a) N = L at sp cl
  generalize R.sumR (fun i => f (R.ofQ (R.pt (c - b) (c - a) N (i + 1))) *
    R.ofQ (R.step (c - b) (c - a) N)) N = Rr at cl hRS
  refine R.le_of_eqv_of_le (R.abs_respects (R.eqv_trans (R.add_respects (R.eqv_refl _)
    (R.neg_respects hRS)) (RE.eqv [J, L, Rr] (e1 := .add (.var 0) (.neg (.var 2)))
      (e2 := .add (.add (.var 0) (.neg (.var 1))) (.add (.var 1) (.neg (.var 2))))
      fun v => by qring))) (R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add sp cl)
        (R.le_of_eqv ?_)))
  have hw : Q.Eqv (Q.abs ((c - a) - (c - b))) (Q.abs (b - a)) := Q.abs_respects (by
    simp only [Q.sub_def']; unfold Q.Eqv
    simp only [add_num, add_den, neg_num, neg_den, Int.natCast_mul]; iring)
  exact RE.eqv [] (e1 := .add (.const (invSucc (2 * k + 1) * Q.abs ((c - a) - (c - b))))
      (.const (invSucc (2 * k + 1) * Q.abs ((c - a) - (c - b)))))
    (e2 := .const (invSucc k * Q.abs (b - a))) fun v => by
      simp only [RE.ev]
      exact Q.eqv_trans (half_err k _) (Q.mul_respects (Q.eqv_refl _) hw)

/-! ## Complex integrals -/

namespace Cx

/-- **`∫ₐᵇ g(u + q) du = ∫_{a+q}^{b+q} g`.** -/
theorem intI_shift {g : R → Cx} {M M' : Nat} {ω ω' : Nat → Nat} (q : Q) (hg : UCI g M ω)
    (hg' : UCI (fun x => g (x + R.ofQ q)) M' ω') (hge : ∀ x y, R.Eqv x y → Eqv (g x) (g y))
    {a b : Q} (ha : Q.Le (Q.abs a) (mq M')) (hb : Q.Le (Q.abs b) (mq M'))
    (ha' : Q.Le (Q.abs (a + q)) (mq M)) (hb' : Q.Le (Q.abs (b + q)) (mq M)) :
    Eqv (intI (fun x => g (x + R.ofQ q)) hg' ha hb) (intI g hg ha' hb') :=
  ⟨R.integral_shift q (reUCI hg) (reUCI hg') (fun x y h => (hge x y h).1) ha hb ha' hb',
   R.integral_shift q (imUCI hg) (imUCI hg') (fun x y h => (hge x y h).2) ha hb ha' hb'⟩

/-- **`∫ₐᵇ g(c − u) du = ∫_{c−b}^{c−a} g`.** -/
theorem intI_refl {g : R → Cx} {M M' : Nat} {ω ω' : Nat → Nat} (c : Q) (hg : UCI g M ω)
    (hg' : UCI (fun x => g (R.ofQ c + -x)) M' ω') (hge : ∀ x y, R.Eqv x y → Eqv (g x) (g y))
    {a b : Q} (hab : Q.Le a b) (ha : Q.Le (Q.abs a) (mq M')) (hb : Q.Le (Q.abs b) (mq M'))
    (ha' : Q.Le (Q.abs (c - b)) (mq M)) (hb' : Q.Le (Q.abs (c - a)) (mq M)) :
    Eqv (intI (fun x => g (R.ofQ c + -x)) hg' ha hb) (intI g hg ha' hb') :=
  ⟨R.integral_refl c (reUCI hg) (reUCI hg') (fun x y h => (hge x y h).1) hab ha hb ha' hb',
   R.integral_refl c (imUCI hg) (imUCI hg') (fun x y h => (hge x y h).2) hab ha hb ha' hb'⟩

end Cx

end TDLean.Constructive
