/-
  TDLean.Constructive.FTCPos -- the fundamental theorem of calculus on `x ≥ 1/(c+1)`, and
  `∫ₐᵇ 1/x = log b − log a`.

  * `pt_ge`: partition points of `[a, b]` with `a, b ≥ lo` stay `≥ lo` (they are convex
    combinations);
  * **`R.ftc_pos`**: if `F' = f` on `x ≥ 1/(c+1)` (`R.HasDerivOnPos`), then `F(b) − F(a)` is an
    integral of `f` over `[a, b]` for rational `a, b ≥ 1/(c+1)` — the same telescoping as `R.ftc`;
  * `logC` respects equality (the clamp does), so by `log' = 1/x`:
    **`R.integral_inv : ∫ₐᵇ 1/x = log b − log a`**.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.ExpUC
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

/-- The partition points of `[a, b]` stay above a common lower bound of `a` and `b`. -/
theorem pt_ge {a b lo : Q} {N i : Nat} (ha : Q.Le lo a) (hb : Q.Le lo b) (hi : i ≤ N + 1) :
    Q.Le lo (R.pt a b N i) := by
  have hs0 : Q.Le 0 (ofInt (i : Int) * invSucc N) :=
    Q.mul_nonneg (ofInt_nonneg i) (invSucc_nonneg N)
  have hs1 : Q.Le (ofInt (i : Int) * invSucc N + 0) 1 := by
    unfold Q.Le; simp only [add_num, add_den, mul_num, mul_den, ofInt, invSucc,
      show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
      show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]
    have := Int.ofNat_le.2 hi
    simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_one] at this ⊢
    omega
  have h1s := le_sub_of_add_le hs1
  have e : Q.Eqv (R.pt a b N i) ((1 - ofInt (i : Int) * invSucc N) * a +
      ofInt (i : Int) * invSucc N * b) := by
    unfold R.pt R.step Q.Eqv
    simp only [add_num, add_den, sub_def, neg_num, neg_den, mul_num, mul_den, ofInt, invSucc,
      show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, Int.natCast_mul]
    first | iring | (push_cast; iring)
  generalize ofInt (i : Int) * invSucc N = s at hs0 h1s e
  refine Q.le_of_le_of_eqv (Q.le_of_eqv_of_le ?_ (Q.add_le_add (Q.mul_le_mul_left' h1s ha)
    (Q.mul_le_mul_left' hs0 hb))) (Q.eqv_symm e)
  unfold Q.Eqv; simp only [add_num, add_den, sub_def, neg_num, neg_den, mul_num, mul_den,
    show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, Int.natCast_mul]
  iring

/-- **The fundamental theorem of calculus on `x ≥ 1/(c+1)`**: if `F' = f` there (`F` respecting
  equality, `M ≥ 1`), then for rationals `a, b ≥ 1/(c+1)` in `[−M, M]`, `F(b) − F(a)` is an
  integral of `f` over `[a, b]`, with modulus `ω`. -/
theorem R.ftc_pos {F f : R → R} {c M : Nat} {ω : Nat → Nat} (hF : R.HasDerivOnPos F f c M ω)
    (hFe : ∀ x y, R.Eqv x y → R.Eqv (F x) (F y)) (hM : 1 ≤ M) {a b : Q}
    (ha : Q.Le (Q.abs a) (mq M)) (hb : Q.Le (Q.abs b) (mq M))
    (ha0 : Q.Le (invSucc c) a) (hb0 : Q.Le (invSucc c) b) :
    R.IsIntegralOn f a b (F (R.ofQ b) + -F (R.ofQ a)) ω := by
  intro k N hmesh
  have hhM : Q.Le (Q.abs (R.step a b N)) (mq M) :=
    Q.le_trans hmesh (Q.le_trans (invSucc_le_one _) (ofInt_le (Int.ofNat_le.2 hM)))
  have hD : ∀ i, i ≤ N → R.Le (R.abs (F (R.ofQ (R.pt a b N (i + 1))) + -F (R.ofQ (R.pt a b N i)) +
      -(f (R.ofQ (R.pt a b N i)) * R.ofQ (R.step a b N))))
      (R.ofQ (invSucc k * Q.abs (R.step a b N))) := fun i hi => by
    have e1 : R.Eqv (R.ofQ (R.pt a b N i) + R.ofQ (R.step a b N)) (R.ofQ (R.pt a b N (i + 1))) :=
      R.eqv_trans R.ofQ_add (R.ofQ_eqv (pt_succ a b N i))
    have lo1 : R.Le (R.ofQ (invSucc c)) (R.ofQ (R.pt a b N i)) :=
      R.ofQ_le (pt_ge ha0 hb0 (by omega))
    have lo2 : R.Le (R.ofQ (invSucc c)) (R.ofQ (R.pt a b N i) + R.ofQ (R.step a b N)) :=
      R.le_of_le_of_eqv (R.ofQ_le (pt_ge ha0 hb0 (by omega))) (R.eqv_symm e1)
    have d := hF k (R.ofQ (R.pt a b N i)) (R.ofQ (R.step a b N)) lo1 lo2
      (R.ofQ_le (pt_le ha hb (by omega))) (R.ofQ_le hhM) (R.ofQ_le hmesh)
    refine R.le_of_eqv_of_le (R.abs_respects (R.add_respects (R.add_respects
      (hFe _ _ (R.eqv_symm e1)) (R.eqv_refl _)) (R.eqv_refl _))) (R.le_of_le_of_eqv d ?_)
    exact RE.eqv [] (e1 := .mul (.const (invSucc k)) (.abs (.const (R.step a b N))))
      (e2 := .const (invSucc k * Q.abs (R.step a b N))) fun _ => Q.eqv_refl _
  have tele := R.sumR_telescope (fun i => F (R.ofQ (R.pt a b N i)))
    (fun i => f (R.ofQ (R.pt a b N i)) * R.ofQ (R.step a b N)) N
  have eb := hFe _ _ (R.ofQ_eqv (pt_top a b N))
  have ea := hFe _ _ (R.ofQ_eqv (pt_zero a b N))
  have eG : R.Eqv (F (R.ofQ b) + -F (R.ofQ a) + -R.RS f a b N)
      (R.sumR (fun i => F (R.ofQ (R.pt a b N (i + 1))) + -F (R.ofQ (R.pt a b N i)) +
        -(f (R.ofQ (R.pt a b N i)) * R.ofQ (R.step a b N))) N) :=
    R.eqv_trans (R.add_respects (R.add_respects (R.eqv_symm eb) (R.neg_respects (R.eqv_symm ea)))
      (R.eqv_refl _)) (R.eqv_symm tele)
  refine R.le_of_eqv_of_le (R.abs_respects eG) (R.le_trans (R.abs_sumR_le _ N)
    (R.le_trans (R.sumR_le hD) (R.le_of_eqv (R.eqv_trans (R.sumR_const _ N)
      (R.ofQ_eqv (total_eqv N k a b))))))

/-! ## `∫ 1/x = log` -/

theorem R.clampLo_respects {q : Q} {y y' : R} (h : R.Eqv y y') :
    R.Eqv (R.clampLo q y) (R.clampLo q y') := fun n =>
  Q.le_trans (Q.abs_max_sub_le _ _ _) (h n)

/-- `log` (on `x ≥ 1/(c+1)`) respects equality. -/
theorem R.logC_respects (c : Nat) {y y' : R} (h : R.Eqv y y') :
    R.Eqv (R.logC c y) (R.logC c y') :=
  R.log_respects _ _ (R.clampLo_respects h)

/-- **`∫ₐᵇ 1/x = log b − log a`** for rationals `a, b ≥ 1/(c+1)` in `[−M, M]`, with the modulus of
  `log' = 1/x`. -/
theorem R.integral_inv (c M : Nat) (hM : 1 ≤ M) {a b : Q} (ha : Q.Le (Q.abs a) (mq M))
    (hb : Q.Le (Q.abs b) (mq M)) (ha0 : Q.Le (invSucc c) a) (hb0 : Q.Le (invSucc c) b) :
    R.IsIntegralOn (R.invC c) a b (R.logC c (R.ofQ b) + -R.logC c (R.ofQ a))
      (fun k => lG c M * (dC (2 * lA c M) * dC (2 * lA c M) * (lK c M k + 1) + 1)) :=
  R.ftc_pos (R.log_hasDeriv c M) (fun _ _ h => R.logC_respects c h) hM ha hb ha0 hb0

/-! ## The constructed integral of `1/x` -/

/-- **`1/x` (clamped at `1/(c+1)`) is Lipschitz on all of `R`**, with constant `(c+1)²`. -/
theorem R.invC_lip (c : Nat) (y y' : R) :
    R.Le (R.abs (R.invC c y + -R.invC c y'))
      (R.ofQ (mq ((c + 1) * (c + 1))) * R.abs (y + -y')) :=
  R.le_of_eventually _ _ (fun j => 4 * ((c + 1) * (c + 1)) * (j + 1)) fun j m hm => by
    dsimp only at hm
    have hb1 := (R.clampPB c y).bound ((R.clampPB c y).idx (2 * m + 1)) (Nat.le_add_right _ _)
    have hb2 := (R.clampPB c y').bound ((R.clampPB c y').idx (2 * m + 1)) (Nat.le_add_right _ _)
    change Q.Le (Q.abs (Q.inv _ (num_pos_of_ge hb1) + -Q.inv _ (num_pos_of_ge hb2)))
      ((R.ofQ (mq ((c + 1) * (c + 1))) * R.abs (y + -y')).seq m + invSucc j)
    rw [R.mul_seq]
    have hr := le_pidx (R.ofQ (mq ((c + 1) * (c + 1)))) (R.abs (y + -y')) m
    generalize pidx (R.ofQ (mq ((c + 1) * (c + 1)))) (R.abs (y + -y')) m = r at hr ⊢
    change Q.Le _ (mq ((c + 1) * (c + 1)) * Q.abs (y.seq (2 * r + 1) + -y'.seq (2 * r + 1)) +
      invSucc j)
    have l := inv_sub_le hb1 hb2
    change Q.Le _ (ofInt (((c + 1) * (c + 1) : Nat) : Int) *
      Q.abs (Q.max (y.seq ((R.clampPB c y).idx (2 * m + 1))) (invSucc c) -
        Q.max (y'.seq ((R.clampPB c y').idx (2 * m + 1))) (invSucc c))) at l
    have hpm : ∀ z : R, m ≤ (R.clampPB c z).idx (2 * m + 1) := fun z => by
      unfold R.PosBound.idx
      have := Nat.le_mul_of_pos_left (2 * m + 1 + 1)
        (show 0 < (c + 1) * (c + 1) from Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
      change m ≤ 0 + (c + 1) * (c + 1) * (2 * m + 1 + 1)
      omega
    have rg : ∀ (z : R) {p q : Nat}, m ≤ p → m ≤ q →
        Q.Le (Q.abs (z.seq p - z.seq q)) (invSucc m + invSucc m) := fun z p q hp hq =>
      Q.le_trans (z.reg p q) (Q.add_le_add (invSucc_anti hp) (invSucc_anti hq))
    have hd : Q.Le (Q.abs (y.seq ((R.clampPB c y).idx (2 * m + 1)) -
        y'.seq ((R.clampPB c y').idx (2 * m + 1))))
        (Q.abs (y.seq (2 * r + 1) + -y'.seq (2 * r + 1)) +
          ((invSucc m + invSucc m) + (invSucc m + invSucc m))) :=
      Q.le_of_eqv_of_le (Q.eqv_symm (Q.abs_respects (sub_split3 _ (y.seq (2 * r + 1))
        (y'.seq (2 * r + 1)) _))) (Q.le_trans (Q.abs_add_le _ _) (Q.le_trans (Q.add_le_add
          (rg y (hpm y) (by omega)) (Q.le_trans (Q.abs_add_le _ _) (Q.add_le_add
            (Q.le_refl _) (rg y' (by omega) (hpm y'))))) (Q.le_of_eqv (split3_rearr _ _ _))))
    have s := Q.le_trans l (Q.mul_le_mul_left' (ofInt_nonneg _)
      (Q.le_trans (Q.abs_max_sub_le _ _ _) hd))
    refine Q.le_trans s (Q.le_trans (Q.le_of_eqv (Q.mul_add _ _ _)) (Q.add_le_add (Q.le_refl _)
      (Q.le_trans (Q.le_of_eqv ?_) (ofInt_mul_invSucc_le (S := 4 * ((c + 1) * (c + 1)))
        (p := m) (m := j) (by omega)))))
    unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, ofInt, invSucc, Int.natCast_mul]
    first | iring | (push_cast; iring)

/-- `1/x` (clamped) is uniformly continuous on any `[−M, M]`, with modulus `(c+1)²(k+1)`. -/
theorem R.invC_ucOn (c M : Nat) : R.UCOn (R.invC c) M (fun k => (c + 1) * (c + 1) * (k + 1)) := by
  intro k x y _ _ hxy
  refine R.le_trans (R.invC_lip c x y) (R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _) hxy) ?_)
  refine R.le_of_eqv_of_le (RE.eqv [] (e1 := .mul (.const (mq ((c + 1) * (c + 1))))
    (.const (invSucc ((c + 1) * (c + 1) * (k + 1)))))
    (e2 := .const (mq ((c + 1) * (c + 1)) * invSucc ((c + 1) * (c + 1) * (k + 1))))
      fun _ => Q.eqv_refl _) (R.ofQ_le (ofInt_mul_invSucc_le (Nat.le_succ _)))

/-- **The constructed integral of `1/x` is `log b − log a`** for rationals `a, b ≥ 1/(c+1)`. -/
theorem R.integral_inv_eq (c M : Nat) (hM : 1 ≤ M) {a b : Q} (ha : Q.Le (Q.abs a) (mq M))
    (hb : Q.Le (Q.abs b) (mq M)) (ha0 : Q.Le (invSucc c) a) (hb0 : Q.Le (invSucc c) b) :
    R.Eqv (R.integral (R.invC_ucOn c M) ha hb) (R.logC c (R.ofQ b) + -R.logC c (R.ofQ a)) :=
  R.integral_unique (R.integral_spec (R.invC_ucOn c M) ha hb)
    (R.integral_inv c M hM ha hb ha0 hb0)

/-! ## Uniform continuity from differentiability -/

/-- **A differentiable function with bounded derivative is uniformly continuous**: from
  `|F(x+h) − F(x) − G(x) h| ≤ |h|` (the modulus at `k = 0`) and `|G| ≤ B`,
  `|F y − F x| ≤ (B + 1)|y − x|` for `|y − x| ≤ 1/(ω 0 + 1)`. -/
theorem R.HasDerivOnR.ucOn {F G : R → R} {M B : Nat} {ω : Nat → Nat}
    (hF : R.HasDerivOnR F G M ω) (hFe : ∀ x y, R.Eqv x y → R.Eqv (F x) (F y))
    (hG : ∀ x, R.Le (R.abs x) (R.ofQ (mq M)) → R.Le (R.abs (G x)) (R.ofQ (mq B))) (hM : 1 ≤ M) :
    R.UCOn F M (fun k => ω 0 + (B + 1) * (k + 1)) := by
  intro k x y hx hy hxy
  -- `h = y − x`
  have eh : R.Eqv (R.abs (y + -x)) (R.abs (x + -y)) :=
    RE.eqv [x, y] (e1 := .abs (.add (.var 1) (.neg (.var 0))))
      (e2 := .abs (.add (.var 0) (.neg (.var 1)))) fun v => by
      simp only [RE.ev]; exact Q.abs_sub_comm' _ _
  have hs := R.le_of_eqv_of_le eh hxy
  have hs0 := R.le_trans hs (R.ofQ_le (invSucc_anti (Nat.le_add_right (ω 0) _)))
  have hsM := R.le_trans hs (R.ofQ_le (Q.le_trans (invSucc_le_one _)
    (ofInt_le (Int.ofNat_le.2 hM))))
  have D := hF 0 x (y + -x) hx hsM hs0
  have ey : R.Eqv (x + (y + -x)) y :=
    RE.eqv [x, y] (e1 := .add (.var 0) (.add (.var 1) (.neg (.var 0)))) (e2 := .var 1)
      fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        Int.natCast_mul]; iring
  have D' := R.le_of_eqv_of_le (R.abs_respects (R.add_respects (R.add_respects
    (hFe _ _ (R.eqv_symm ey)) (R.eqv_refl _)) (R.eqv_refl _))) D
  -- `F x − F y = −(D + G x · h)`
  have eE : R.Eqv (R.abs (F x + -F y))
      (R.abs ((F y + -F x + -(G x * (y + -x))) + G x * (y + -x))) :=
    RE.eqv [F x, F y, G x * (y + -x)] (e1 := .abs (.add (.var 0) (.neg (.var 1))))
      (e2 := .abs (.add (.add (.add (.var 1) (.neg (.var 0))) (.neg (.var 2))) (.var 2)))
      fun v => by
      simp only [RE.ev]
      refine Q.eqv_trans (Q.abs_sub_comm' _ _) (Q.abs_respects ?_)
      unfold Q.Eqv; simp only [sub_def, add_num, add_den, neg_num, neg_den, Int.natCast_mul]; iring
  refine R.le_of_eqv_of_le eE (R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add D'
    (R.abs_mul_le_of (ofInt_nonneg _) (hG x hx))) ?_))
  -- `(1 + B) |h| ≤ (B + 1)/(ω' k + 1) ≤ 1/(k+1)`
  have e2 : R.Eqv (R.ofQ (invSucc 0) * R.abs (y + -x) + R.ofQ (mq B) * R.abs (y + -x))
      (R.ofQ (mq (B + 1)) * R.abs (y + -x)) :=
    RE.eqv [y + -x] (e1 := .add (.mul (.const (invSucc 0)) (.abs (.var 0)))
      (.mul (.const (mq B)) (.abs (.var 0)))) (e2 := .mul (.const (mq (B + 1))) (.abs (.var 0)))
      fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt,
        invSucc, Int.natCast_mul]; first | iring | (push_cast; iring)
  refine R.le_of_eqv_of_le e2 (R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _) hs) ?_)
  refine R.le_of_eqv_of_le (RE.eqv [] (e1 := .mul (.const (mq (B + 1)))
    (.const (invSucc (ω 0 + (B + 1) * (k + 1)))))
    (e2 := .const (mq (B + 1) * invSucc (ω 0 + (B + 1) * (k + 1)))) fun _ => Q.eqv_refl _)
    (R.ofQ_le (ofInt_mul_invSucc_le (by omega)))

end TDLean.Constructive
