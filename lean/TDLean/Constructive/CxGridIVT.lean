/-
  TDLean.Constructive.CxGridIVT -- **an approximate intermediate value theorem, with the point as
  data**: for `f : ℝ → ℝ` with a modulus of continuity on `[a, b]`, `f(a) ≤ 0 ≤ f(b)`, and every `k`,
  a decidable search along a rational grid (`Cx.dIvt`, on rational approximations of the values)
  returns a grid point `t ∈ [a, b]` with `|f(t)| ≤ 1/(k+1)` (`Cx.uc_ivt`). The search cannot fail:
  a jump from below `−2ε` to above `2ε` would exceed the modulus (`Cx.dIvt_spec`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxStripId
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## The discrete search -/

/-- The first index whose value is `≥ −2e`. -/
def dIvt (e : Q) : (Nat → Q) → Nat → Nat
  | _, 0 => 0
  | q, N + 1 => if Q.Le (-(e + e)) (q 0) then 0 else dIvt e (fun i => q (i + 1)) N + 1

theorem q3e (e : Q) : Q.Eqv (-(e + e) + (e + e + e)) e := by
  unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den]; first | iring | (push_cast; iring)

/-- **The search succeeds**: values starting `≤ e`, ending `≥ −e`, rising by at most `3e` per step,
pass through `[−2e, 2e]`. -/
theorem dIvt_spec (e : Q) (he : Q.Le 0 e) : ∀ N (q : Nat → Q), Q.Le (q 0) e → Q.Le (-e) (q N) →
    (∀ i, i < N → Q.Le (q (i + 1)) (q i + (e + e + e))) →
    dIvt e q N ≤ N ∧ Q.Le (-(e + e)) (q (dIvt e q N)) ∧ Q.Le (q (dIvt e q N)) (e + e)
  | 0, q, h0, hN, _ => ⟨Nat.le_refl _, Q.le_trans (Q.neg_le_neg' (le_add_of_nonneg_right he)) hN,
      Q.le_trans h0 (le_add_of_nonneg_right he)⟩
  | N + 1, q, h0, hN, hs => by
    by_cases h : Q.Le (-(e + e)) (q 0)
    · have e0 : dIvt e q (N + 1) = 0 := by simp only [dIvt, if_pos h]
      rw [e0]; exact ⟨Nat.zero_le _, h, Q.le_trans h0 (le_add_of_nonneg_right he)⟩
    · have e0 : dIvt e q (N + 1) = dIvt e (fun i => q (i + 1)) N + 1 := by simp only [dIvt, if_neg h]
      have hq0 : Q.Le (q 0) (-(e + e)) := Q.le_of_lt (Q.lt_of_not_le h)
      have h1 : Q.Le (q 1) e := Q.le_trans (hs 0 (Nat.succ_pos _))
        (Q.le_trans (Q.add_le_add hq0 (Q.le_refl _)) (Q.le_of_eqv (q3e e)))
      obtain ⟨a, b, c⟩ := dIvt_spec e he N (fun i => q (i + 1)) h1 hN (fun i hi => hs (i + 1) (by omega))
      rw [e0]; exact ⟨by omega, b, c⟩

/-! ## On a grid of real values -/

theorem qle_of_abs {a : R} {q e : Q} (h : R.Le (R.abs (a + -R.ofQ q)) (R.ofQ e)) :
    R.Le (R.ofQ q) (a + R.ofQ e) :=
  R.le_trans (R.le_of_eqv (RE.eqv [R.ofQ q, R.ofQ e] (e1 := .var 0)
    (e2 := .add (.add (.var 0) (.neg (.var 1))) (.var 1)) fun v => by qring))
    (R.add_le_add (hi_of_abs h) (R.le_refl _))

theorem aux_le {a b : R} {e : Q} (h : R.Le (a + -R.ofQ e) b) : R.Le a (b + R.ofQ e) :=
  R.le_trans (R.le_of_eqv (RE.eqv [a, R.ofQ e] (e1 := .var 0)
    (e2 := .add (.add (.var 0) (.neg (.var 1))) (.var 1)) fun v => by qring)) (R.add_le_add h (R.le_refl _))

/-- **Approximate IVT on a grid, any precision `e = 1/(m+1)`.** -/
theorem grid_ivt_e (f : R → R) (g : Nat → Q) (N m : Nat) (ha : R.Le (f (R.ofQ (g 0))) (R.ofQ 0))
    (hb : R.Le (R.ofQ 0) (f (R.ofQ (g N))))
    (hs : ∀ i, i < N → R.Le (R.abs (f (R.ofQ (g (i + 1))) + -f (R.ofQ (g i)))) (R.ofQ (invSucc m))) :
    dIvt (invSucc m) (fun i => (f (R.ofQ (g i))).seq m) N ≤ N ∧
      R.Le (R.abs (f (R.ofQ (g (dIvt (invSucc m) (fun i => (f (R.ofQ (g i))).seq m) N)))))
        (R.ofQ (invSucc m + invSucc m + invSucc m)) := by
  have he : Q.Le 0 (invSucc m) := invSucc_nonneg _
  have A : ∀ i, R.Le (R.abs (f (R.ofQ (g i)) + -R.ofQ ((f (R.ofQ (g i))).seq m)))
      (R.ofQ (invSucc m)) := fun i => R.abs_sub_seq _ _
  have h0 : Q.Le ((f (R.ofQ (g 0))).seq m) (invSucc m) := R.ofQ_le_reflect (R.le_trans (qle_of_abs (A 0))
    (R.le_trans (R.add_le_add ha (R.le_refl _)) (R.le_of_eqv (RE.eqv []
      (e1 := .add (.const 0) (.const (invSucc m))) (e2 := .const (invSucc m)) fun v => by qr2))))
  have hN : Q.Le (-invSucc m) ((f (R.ofQ (g N))).seq m) := R.ofQ_le_reflect (R.le_trans
    (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (-invSucc m))
      (e2 := .add (.const 0) (.neg (.const (invSucc m)))) fun v => by qr2))
      (R.add_le_add hb (R.le_refl _))) (lo_of_abs (A N)))
  have hst : ∀ i, i < N → Q.Le ((f (R.ofQ (g (i + 1)))).seq m)
      ((f (R.ofQ (g i))).seq m + (invSucc m + invSucc m + invSucc m)) := fun i hi => by
    refine R.ofQ_le_reflect (R.le_trans (qle_of_abs (A (i + 1))) ?_)
    have hf : R.Le (f (R.ofQ (g (i + 1)))) (f (R.ofQ (g i)) + R.ofQ (invSucc m)) :=
      R.le_trans (R.le_of_eqv (RE.eqv [f (R.ofQ (g (i + 1))), f (R.ofQ (g i))] (e1 := .var 0)
        (e2 := .add (.var 1) (.add (.var 0) (.neg (.var 1)))) fun v => by qring))
        (R.add_le_add (R.le_refl _) (R.le_trans (R.le_abs_self' _) (hs i hi)))
    have hg := aux_le (lo_of_abs (A i))
    refine R.le_trans (R.add_le_add (R.le_trans hf (R.add_le_add hg (R.le_refl _))) (R.le_refl _))
      (R.le_of_eqv ?_)
    exact RE.eqv [] (e1 := .add (.add (.add (.const ((f (R.ofQ (g i))).seq m)) (.const (invSucc m)))
      (.const (invSucc m))) (.const (invSucc m)))
      (e2 := .const ((f (R.ofQ (g i))).seq m + (invSucc m + invSucc m + invSucc m)))
      fun v => by simp only [RE.ev]; generalize (f (R.ofQ (g i))).seq m = x; generalize invSucc m = u
                  unfold Q.Eqv; simp only [add_num, add_den]; first | iring | (push_cast; iring)
  obtain ⟨hi, lo, up⟩ := dIvt_spec (invSucc m) he N _ h0 hN hst
  refine ⟨hi, ?_⟩
  generalize dIvt (invSucc m) (fun i => (f (R.ofQ (g i))).seq m) N = j at lo up ⊢
  have a1 := aux_le (lo_of_abs (A j))
  have a2 := hi_of_abs (A j)
  generalize (f (R.ofQ (g j))).seq m = q at lo up a1 a2
  generalize f (R.ofQ (g j)) = x at a1 a2
  refine R.abs_le_of_both (R.le_trans a1 (R.le_trans (R.add_le_add (R.ofQ_le up) (R.le_refl _))
    (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (invSucc m + invSucc m)) (.const (invSucc m)))
      (e2 := .const (invSucc m + invSucc m + invSucc m)) fun v => Q.eqv_refl _)))) ?_
  refine R.le_trans (R.neg_le_neg (R.le_trans (R.add_le_add (R.ofQ_le lo) (R.le_refl _)) a2))
    (R.le_of_eqv ?_)
  exact RE.eqv [] (e1 := .neg (.add (.const (-(invSucc m + invSucc m))) (.neg (.const (invSucc m)))))
    (e2 := .const (invSucc m + invSucc m + invSucc m)) fun v => by
      simp only [RE.ev]; generalize invSucc m = u; unfold Q.Eqv; simp only [add_num, add_den, neg_num,
        neg_den]; first | iring | (push_cast; iring)

theorem q3k (k : Nat) : Q.Eqv (invSucc (3 * k + 2) + invSucc (3 * k + 2) + invSucc (3 * k + 2)) (invSucc k) := by
  unfold Q.Eqv invSucc; simp only [add_num, add_den]; first | iring | (push_cast; iring)

/-- The index found on the grid `g` for precision `1/(k+1)`. -/
def gIdx (f : R → R) (g : Nat → Q) (N k : Nat) : Nat :=
  dIvt (invSucc (3 * k + 2)) (fun i => (f (R.ofQ (g i))).seq (3 * k + 2)) N

/-- **Approximate IVT on a grid**: steps of `f` along `g` at most `1/(3k+3)`, `f(g 0) ≤ 0 ≤ f(g N)`
⇒ `|f(g i)| ≤ 1/(k+1)` at `i = gIdx ≤ N`. -/
theorem grid_ivt (f : R → R) (g : Nat → Q) (N k : Nat) (ha : R.Le (f (R.ofQ (g 0))) (R.ofQ 0))
    (hb : R.Le (R.ofQ 0) (f (R.ofQ (g N))))
    (hs : ∀ i, i < N → R.Le (R.abs (f (R.ofQ (g (i + 1))) + -f (R.ofQ (g i)))) (R.ofQ (invSucc (3 * k + 2)))) :
    gIdx f g N k ≤ N ∧ R.Le (R.abs (f (R.ofQ (g (gIdx f g N k))))) (R.ofQ (invSucc k)) := by
  obtain ⟨h1, h2⟩ := grid_ivt_e f g N (3 * k + 2) ha hb hs
  exact ⟨h1, R.le_trans h2 (R.ofQ_le (Q.le_of_eqv (q3k k)))⟩

/-! ## On an interval, with a modulus of continuity -/

/-- The grid `a + i (b − a)/(M+1)`. -/
abbrev gridQ (a b : Q) (M i : Nat) : Q := a + mq i * ((b + -a) * invSucc M)

/-- The grid size for precision `1/(k+1)`. -/
abbrev gM (L : Nat) (ω : Nat → Nat) (k : Nat) : Nat := L * (ω (3 * k + 2) + 1) + ω (3 * k + 2)

/-- **The point found by the search**, a rational in `[a, b]`. -/
def ivtPt (f : R → R) (a b : Q) (L : Nat) (ω : Nat → Nat) (k : Nat) : Q :=
  gridQ a b (gM L ω k) (gIdx f (gridQ a b (gM L ω k)) (gM L ω k + 1) k)

theorem grid_step_eqv (a h : Q) (i : Nat) :
    Q.Eqv (a + mq (i + 1) * h + -(a + mq i * h)) h := by
  unfold Q.Eqv mq ofInt; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den]; first | iring | (push_cast; iring)

theorem grid_end_eqv (a b : Q) (M : Nat) : Q.Eqv (a + mq (M + 1) * ((b + -a) * invSucc M)) b := by
  unfold Q.Eqv mq ofInt invSucc; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den]
  first | iring | (push_cast; iring)

theorem grid_zero_eqv (a b : Q) (M : Nat) : Q.Eqv (a + mq 0 * ((b + -a) * invSucc M)) a := by
  unfold Q.Eqv mq ofInt invSucc; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den]
  first | iring | (push_cast; iring)

theorem gM_eqv (L w : Nat) : Q.Eqv (mq (L + 1) * invSucc (L * (w + 1) + w)) (invSucc w) := by
  unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den]; first | iring | (push_cast; iring)

/-- **Approximate IVT for a uniformly continuous `f` on `[a, b]`**: `f(a) ≤ 0 ≤ f(b)` ⇒ for every
`k` the rational `t = ivtPt … k ∈ [a, b]` has `|f(t)| ≤ 1/(k+1)`. -/
theorem uc_ivt (f : R → R) (hfe : ∀ x y, R.Eqv x y → R.Eqv (f x) (f y)) {a b : Q} (hab : Q.Le a b)
    {L : Nat} (hL : Q.Le (b + -a) (mq (L + 1))) (ω : Nat → Nat)
    (hU : ∀ k (x y : Q), Q.Le a x → Q.Le x b → Q.Le a y → Q.Le y b →
      R.Le (R.abs (R.ofQ x + -R.ofQ y)) (R.ofQ (invSucc (ω k))) →
      R.Le (R.abs (f (R.ofQ x) + -f (R.ofQ y))) (R.ofQ (invSucc k)))
    (ha : R.Le (f (R.ofQ a)) (R.ofQ 0)) (hb : R.Le (R.ofQ 0) (f (R.ofQ b))) (k : Nat) :
    Q.Le a (ivtPt f a b L ω k) ∧ Q.Le (ivtPt f a b L ω k) b ∧
      R.Le (R.abs (f (R.ofQ (ivtPt f a b L ω k)))) (R.ofQ (invSucc k)) := by
  have hba : Q.Le 0 (b + -a) := Q.le_trans (Q.le_of_eqv (show Q.Eqv 0 (a + -a) by
    unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, show (0 : Q).num = 0 from rfl,
      show (0 : Q).den = 1 from rfl]; first | iring | (push_cast; iring)))
    (Q.add_le_add hab (Q.le_refl _))
  unfold ivtPt
  generalize hM : gM L ω k = M
  have hh0 : Q.Le 0 ((b + -a) * invSucc M) := Q.mul_nonneg hba (invSucc_nonneg _)
  have hhw : Q.Le ((b + -a) * invSucc M) (invSucc (ω (3 * k + 2))) := by
    rw [← hM]
    exact Q.le_trans (Q.le_of_eqv_of_le (Q.mul_comm _ _) (Q.le_of_le_of_eqv
      (Q.mul_le_mul_left' (invSucc_nonneg _) hL) (Q.mul_comm _ _))) (Q.le_of_eqv (gM_eqv L _))
  -- the grid stays in `[a, b]`
  have hin : ∀ i, i ≤ M + 1 → Q.Le a (gridQ a b M i) ∧ Q.Le (gridQ a b M i) b := fun i hi => by
    have hmul : Q.Le (mq i * ((b + -a) * invSucc M)) (mq (M + 1) * ((b + -a) * invSucc M)) :=
      Q.le_of_eqv_of_le (Q.mul_comm _ _) (Q.le_of_le_of_eqv (Q.mul_le_mul_left'
        (Q.mul_nonneg hba (invSucc_nonneg _)) (ofInt_le (Int.ofNat_le.2 hi))) (Q.mul_comm _ _))
    refine ⟨Q.le_trans (Q.le_of_eqv (show Q.Eqv a (a + 0) by unfold Q.Eqv; simp only [add_num, add_den,
      show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; first | iring | (push_cast; iring)))
      (Q.add_le_add (Q.le_refl _) (Q.mul_nonneg (ofInt_nonneg _) (Q.mul_nonneg hba (invSucc_nonneg _)))), ?_⟩
    exact Q.le_trans (Q.add_le_add (Q.le_refl a) hmul) (Q.le_of_eqv (grid_end_eqv a b M))
  have ha' : R.Le (f (R.ofQ (gridQ a b M 0))) (R.ofQ 0) :=
    R.le_of_eqv_of_le (hfe _ _ (R.ofQ_eqv (grid_zero_eqv a b M))) ha
  have hb' : R.Le (R.ofQ 0) (f (R.ofQ (gridQ a b M (M + 1)))) :=
    R.le_of_le_of_eqv hb (hfe _ _ (R.ofQ_eqv (Q.eqv_symm (grid_end_eqv a b M))))
  have hs : ∀ i, i < M + 1 → R.Le (R.abs (f (R.ofQ (gridQ a b M (i + 1))) + -f (R.ofQ (gridQ a b M i))))
      (R.ofQ (invSucc (3 * k + 2))) := fun i hi => by
    obtain ⟨p1, p2⟩ := hin (i + 1) hi
    obtain ⟨p3, p4⟩ := hin i (Nat.le_of_lt hi)
    refine hU (3 * k + 2) _ _ p1 p2 p3 p4 ?_
    refine R.le_of_eqv_of_le (R.abs_respects (RE.eqv []
      (e1 := .add (.const (gridQ a b M (i + 1))) (.neg (.const (gridQ a b M i))))
      (e2 := .const ((b + -a) * invSucc M)) fun _ => grid_step_eqv a _ i))
      (R.le_of_eqv_of_le (R.abs_of_nonneg (R.ofQ_le hh0)) (R.ofQ_le hhw))
  obtain ⟨hi, hf⟩ := grid_ivt f (gridQ a b M) (M + 1) k ha' hb' hs
  exact ⟨(hin _ hi).1, (hin _ hi).2, hf⟩

end Cx

end TDLean.Constructive
