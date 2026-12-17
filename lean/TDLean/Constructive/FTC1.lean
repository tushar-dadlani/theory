/-
  TDLean.Constructive.FTC1 -- the fundamental theorem of calculus, part 1: `(∫ₐˣ f)' = f`.

  For `f` uniformly continuous on `[−M, M]` (respecting equality) and `G(x) = ∫ₐˣ f` at rational
  points:

  * **concatenation**: if `[a, c]` and `[c, b]` are cut into steps of one size `s`, the Riemann
    sum on `[a, b]` is the sum of the two;
  * **additivity** `∫ₐᵇ = ∫ₐᶜ + ∫ᶜᵇ` for `a < c < b`: rational lengths `p₁/q₁`, `p₂/q₂` are
    commensurable, with the common step `1/(q₁ q₂ L)`;
  * the **local estimate** `|∫ᵧᶻ f − f(y)(z − y)| ≤ |z − y|/(k+1)`: the one-step Riemann sum;
  * **`R.ftc1`**: `|G(x+h) − G(x) − f(x) h| ≤ |h|/(k+1)` for `|h| ≤ 1/(ω' k + 1)`, by cases on
    the sign of `h` (decidable for rationals).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.Integral
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

/-! ## Concatenating grids -/

theorem step_of_count {a b s : Q} {N : Nat} (h : Q.Eqv (b - a) (ofInt ((N + 1 : Nat) : Int) * s)) :
    Q.Eqv (R.step a b N) s := by
  unfold R.step
  refine Q.eqv_trans (Q.mul_respects h (Q.eqv_refl _)) ?_
  unfold Q.Eqv; simp only [mul_num, mul_den, ofInt, invSucc, Int.natCast_mul]; first | iring | (push_cast; iring)

theorem pt_of_step {a b s : Q} {N : Nat} (h : Q.Eqv (R.step a b N) s) (i : Nat) :
    Q.Eqv (R.pt a b N i) (a + ofInt (i : Int) * s) :=
  Q.add_respects (Q.eqv_refl a) (Q.mul_respects (Q.eqv_refl _) h)

/-- **Concatenation**: `RS_{[a,b]} = RS_{[a,c]} + RS_{[c,b]}` when both pieces use the step `s`. -/
theorem R.RS_concat {f : R → R} (hfe : ∀ x y, R.Eqv x y → R.Eqv (f x) (f y)) {a c b s : Q}
    {N1 N2 : Nat} (h1 : Q.Eqv (c - a) (ofInt ((N1 + 1 : Nat) : Int) * s))
    (h2 : Q.Eqv (b - c) (ofInt ((N2 + 1 : Nat) : Int) * s)) :
    R.Eqv (R.RS f a b (N1 + (N2 + 1))) (R.RS f a c N1 + R.RS f c b N2) := by
  have s1 := step_of_count h1
  have s2 := step_of_count h2
  have h3 : Q.Eqv (b - a) (ofInt ((N1 + (N2 + 1) + 1 : Nat) : Int) * s) := by
    have e : Q.Eqv (b - a) ((c - a) + (b - c)) := by
      unfold Q.Eqv; simp only [sub_def, add_num, add_den, neg_num, neg_den, Int.natCast_mul]; iring
    refine Q.eqv_trans e (Q.eqv_trans (Q.add_respects h1 h2) ?_)
    unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, ofInt, Int.natCast_mul]
    first | iring | (push_cast; iring)
  have s3 := step_of_count h3
  have hc : Q.Eqv c (a + ofInt ((N1 + 1 : Nat) : Int) * s) := by
    refine Q.eqv_trans ?_ (Q.add_respects (Q.eqv_refl a) h1)
    unfold Q.Eqv; simp only [sub_def, add_num, add_den, neg_num, neg_den, Int.natCast_mul]; iring
  unfold R.RS
  refine R.eqv_trans (R.sumR_split _ N1 N2) (R.add_respects (R.sumR_congr fun i _ => ?_)
    (R.sumR_congr fun j _ => ?_))
  · exact R.mul_respects (hfe _ _ (R.ofQ_eqv (Q.eqv_trans (pt_of_step s3 i)
      (Q.eqv_symm (pt_of_step s1 i))))) (R.ofQ_eqv (Q.eqv_trans s3 (Q.eqv_symm s1)))
  · refine R.mul_respects (hfe _ _ (R.ofQ_eqv (Q.eqv_trans (pt_of_step s3 _)
      (Q.eqv_symm (Q.eqv_trans (pt_of_step s2 j) ?_))))) (R.ofQ_eqv (Q.eqv_trans s3
        (Q.eqv_symm s2)))
    refine Q.eqv_trans (Q.add_respects hc (Q.eqv_refl _)) ?_
    generalize s = t
    unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, ofInt, Int.natCast_mul]
    first | iring | (push_cast; iring)

/-! ## Commensurable lengths -/

theorem pos_num_of_lt {a c : Q} (h : Q.Lt a c) : 0 < (c - a).num := by
  unfold Q.Lt at h
  change 0 < c.num * (a.den : Int) + -a.num * (c.den : Int)
  rw [Int.neg_mul]
  omega

/-- A positive rational as a count of steps `1/(den · X · L)`. -/
theorem count_eqv {d : Q} (hd : 0 < d.num) (X L : Nat) (hX : 1 ≤ X) (hL : 1 ≤ L) :
    Q.Eqv d (ofInt ((d.num.toNat * X * L - 1 + 1 : Nat) : Int) *
      invSucc (d.den * X * L - 1)) := by
  have h1 : 1 ≤ d.num.toNat * X * L :=
    Nat.mul_pos (Nat.mul_pos (by omega) hX) hL
  have h2 : 1 ≤ d.den * X * L := Nat.mul_pos (Nat.mul_pos d.den_pos hX) hL
  have t : ((d.num.toNat : Nat) : Int) = d.num := Int.toNat_of_nonneg (by omega)
  unfold Q.Eqv; simp only [mul_num, mul_den, ofInt, invSucc, Int.natCast_mul]
  rw [Nat.sub_add_cancel h1, Nat.sub_add_cancel h2]
  push_cast; rw [t]; iring

/-! ## Additivity -/

theorem abs_step_eqv {a b s : Q} {N : Nat} (h : Q.Eqv (R.step a b N) s) :
    Q.Eqv (Q.abs (R.step a b N)) (Q.abs s) := Q.abs_respects h

/-- **Additivity**: `∫ₐᵇ f = ∫ₐᶜ f + ∫ᶜᵇ f` for rationals `a < c < b` in `[−M, M]`. -/
theorem R.integral_add {f : R → R} {M : Nat} {ω : Nat → Nat} (hf : R.UCOn f M ω)
    (hfe : ∀ x y, R.Eqv x y → R.Eqv (f x) (f y)) {a c b : Q} (ha : Q.Le (Q.abs a) (mq M))
    (hc : Q.Le (Q.abs c) (mq M)) (hb : Q.Le (Q.abs b) (mq M)) (hac : Q.Lt a c) (hcb : Q.Lt c b) :
    R.Eqv (R.integral hf ha hb) (R.integral hf ha hc + R.integral hf hc hb) :=
  R.eqv_of_small (C := ceilQ (Q.abs (b - a)) + ceilQ (Q.abs (c - a)) + ceilQ (Q.abs (b - c)))
    fun k => by
  have hd1 := pos_num_of_lt hac
  have hd2 := pos_num_of_lt hcb
  -- the common step `s = 1/(q₁ q₂ L)`, `L = ω(2k+1) + 1`
  have h1 := count_eqv hd1 (b - c).den (ω (2 * k + 1) + 1) (b - c).den_pos (Nat.succ_pos _)
  have h2 := count_eqv hd2 (c - a).den (ω (2 * k + 1) + 1) (c - a).den_pos (Nat.succ_pos _)
  rw [Nat.mul_comm (b - c).den (c - a).den] at h2
  generalize hs : invSucc ((c - a).den * (b - c).den * (ω (2 * k + 1) + 1) - 1) = s at h1 h2
  generalize (c - a).num.toNat * (b - c).den * (ω (2 * k + 1) + 1) - 1 = N1 at h1
  generalize (b - c).num.toNat * (c - a).den * (ω (2 * k + 1) + 1) - 1 = N2 at h2
  have cat := R.RS_concat (f := f) hfe h1 h2
  -- the meshes are all `|s| ≤ 1/(ω(2k+1) + 1)`
  have hsm : Q.Le (Q.abs s) (invSucc (ω (2 * k + 1))) := by
    rw [← hs]
    refine Q.le_trans (Q.le_of_eqv (abs_invSucc _)) (invSucc_anti ?_)
    have : 1 ≤ (c - a).den * (b - c).den :=
      Nat.mul_pos (c - a).den_pos (b - c).den_pos
    have := Nat.le_mul_of_pos_left (ω (2 * k + 1) + 1) (show 0 < (c - a).den * (b - c).den by omega)
    omega
  have e3 : Q.Eqv (b - a) (ofInt ((N1 + (N2 + 1) + 1 : Nat) : Int) * s) := by
    have e : Q.Eqv (b - a) ((c - a) + (b - c)) := by
      unfold Q.Eqv; simp only [sub_def, add_num, add_den, neg_num, neg_den, Int.natCast_mul]; iring
    refine Q.eqv_trans e (Q.eqv_trans (Q.add_respects h1 h2) ?_)
    unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, ofInt, Int.natCast_mul]
    first | iring | (push_cast; iring)
  have sab := R.integral_spec hf ha hb k (N1 + (N2 + 1))
    (Q.le_trans (Q.le_of_eqv (abs_step_eqv (step_of_count e3))) hsm)
  have sac := R.integral_spec hf ha hc k N1
    (Q.le_trans (Q.le_of_eqv (abs_step_eqv (step_of_count h1))) hsm)
  have scb := R.integral_spec hf hc hb k N2
    (Q.le_trans (Q.le_of_eqv (abs_step_eqv (step_of_count h2))) hsm)
  -- `I_ab − (I_ac + I_cb) = (I_ab − (S_ac + S_cb)) − (I_ac − S_ac) − (I_cb − S_cb)`
  have sab' := R.le_of_eqv_of_le (R.abs_respects (R.add_respects (R.eqv_refl _)
    (R.neg_respects (R.eqv_symm cat)))) sab
  generalize R.integral hf ha hb = Iab at sab' ⊢
  generalize R.integral hf ha hc = Iac at sac ⊢
  generalize R.integral hf hc hb = Icb at scb ⊢
  generalize R.RS f a c N1 = Sac at sac sab'
  generalize R.RS f c b N2 = Scb at scb sab'
  have eD : R.Eqv (Iab + -(Iac + Icb))
      ((Iab + -(Sac + Scb)) + (-(Iac + -Sac) + -(Icb + -Scb))) :=
    RE.eqv [Iab, Iac, Icb, Sac, Scb] (e1 := .add (.var 0) (.neg (.add (.var 1) (.var 2))))
      (e2 := .add (.add (.var 0) (.neg (.add (.var 3) (.var 4))))
        (.add (.neg (.add (.var 1) (.neg (.var 3)))) (.neg (.add (.var 2) (.neg (.var 4))))))
      fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        Int.natCast_mul]; iring
  have absneg : ∀ X : R, R.Eqv (R.abs (-X)) (R.abs X) := fun X =>
    RE.eqv [X] (e1 := .abs (.neg (.var 0))) (e2 := .abs (.var 0)) fun _ => by
      simp only [RE.ev]; exact abs_neg _
  refine R.le_of_eqv_of_le (R.abs_respects eD) (R.le_trans (R.abs_add_le _ _)
    (R.le_trans (R.add_le_add sab' (R.le_trans (R.abs_add_le _ _) (R.add_le_add
      (R.le_of_eqv_of_le (absneg _) sac) (R.le_of_eqv_of_le (absneg _) scb))))
      (R.le_of_eqv_of_le (R.add_respects (R.eqv_refl _) R.ofQ_add)
        (R.le_of_eqv_of_le R.ofQ_add (R.ofQ_le ?_)))))
  have c1 := Q.le_ceil (Q.abs (b - a))
  have c2 := Q.le_ceil (Q.abs (c - a))
  have c3 := Q.le_ceil (Q.abs (b - c))
  change Q.Le _ (ofInt ((ceilQ (Q.abs (b - a)) : Nat) : Int)) at c1
  change Q.Le _ (ofInt ((ceilQ (Q.abs (c - a)) : Nat) : Int)) at c2
  change Q.Le _ (ofInt ((ceilQ (Q.abs (b - c)) : Nat) : Int)) at c3
  generalize ceilQ (Q.abs (b - a)) = x1 at c1 ⊢
  generalize ceilQ (Q.abs (c - a)) = x2 at c2 ⊢
  generalize ceilQ (Q.abs (b - c)) = x3 at c3 ⊢
  refine Q.le_trans (Q.add_le_add (Q.mul_le_mul_left' (invSucc_nonneg k) c1)
    (Q.add_le_add (Q.mul_le_mul_left' (invSucc_nonneg k) c2)
      (Q.mul_le_mul_left' (invSucc_nonneg k) c3))) (Q.le_of_eqv ?_)
  unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, ofInt, invSucc, Int.natCast_mul]
  first | iring | (push_cast; iring)

/-! ## The local estimate and end-point congruence -/

theorem step_zero (y z : Q) : Q.Eqv (R.step y z 0) (z - y) := by
  unfold R.step; generalize z - y = d
  unfold Q.Eqv; simp only [mul_num, mul_den, invSucc]; first | iring | (push_cast; iring)

/-- **The local estimate**: `|∫ᵧᶻ f − f(y)(z − y)| ≤ |z − y|/(k+1)` for `|z − y| ≤ 1/(ω(2k+1)+1)`:
  the one-step Riemann sum, and the integral's own specification. -/
theorem R.integral_local {f : R → R} {M : Nat} {ω : Nat → Nat} (hf : R.UCOn f M ω)
    (hfe : ∀ x y, R.Eqv x y → R.Eqv (f x) (f y)) {y z : Q} (hy : Q.Le (Q.abs y) (mq M))
    (hz : Q.Le (Q.abs z) (mq M)) {k : Nat} (hs : Q.Le (Q.abs (z - y)) (invSucc (ω (2 * k + 1)))) :
    R.Le (R.abs (R.integral hf hy hz + -(f (R.ofQ y) * R.ofQ (z - y))))
      (R.ofQ (invSucc k * Q.abs (z - y))) := by
  have sp := R.integral_spec hf hy hz k 0
    (Q.le_trans (Q.le_of_eqv (Q.abs_respects (step_zero y z))) hs)
  have eRS : R.Eqv (R.RS f y z 0) (f (R.ofQ y) * R.ofQ (z - y)) :=
    R.mul_respects (hfe _ _ (R.ofQ_eqv (pt_zero y z 0))) (R.ofQ_eqv (step_zero y z))
  exact R.le_of_eqv_of_le (R.abs_respects (R.add_respects (R.eqv_refl _)
    (R.neg_respects (R.eqv_symm eRS)))) sp

theorem R.RS_congr_end {f : R → R} (hfe : ∀ x y, R.Eqv x y → R.Eqv (f x) (f y)) {a b b' : Q}
    (h : Q.Eqv b b') (N : Nat) : R.Eqv (R.RS f a b N) (R.RS f a b' N) := by
  have st : Q.Eqv (R.step a b N) (R.step a b' N) :=
    Q.mul_respects (Q.add_respects h (Q.eqv_refl _)) (Q.eqv_refl _)
  exact R.sumR_congr fun i _ => R.mul_respects (hfe _ _ (R.ofQ_eqv (Q.add_respects
    (Q.eqv_refl a) (Q.mul_respects (Q.eqv_refl _) st)))) (R.ofQ_eqv st)

/-- **The integral respects equality of the end point.** -/
theorem R.integral_congr {f : R → R} {M : Nat} {ω : Nat → Nat} (hf : R.UCOn f M ω)
    (hfe : ∀ x y, R.Eqv x y → R.Eqv (f x) (f y)) {a b b' : Q} (ha : Q.Le (Q.abs a) (mq M))
    (hb : Q.Le (Q.abs b) (mq M)) (hb' : Q.Le (Q.abs b') (mq M)) (h : Q.Eqv b b') :
    R.Eqv (R.integral hf ha hb) (R.integral hf ha hb') := by
  refine R.integral_unique (δ2 := fun k => ω (2 * k + 1)) (R.integral_spec hf ha hb)
    (fun k N hm => ?_)
  have st : Q.Eqv (R.step a b N) (R.step a b' N) :=
    Q.mul_respects (Q.add_respects h (Q.eqv_refl _)) (Q.eqv_refl _)
  have sp := R.integral_spec hf ha hb' k N (Q.le_of_eqv_of_le (Q.abs_respects st) hm)
  refine R.le_of_eqv_of_le (R.abs_respects (R.add_respects (R.eqv_refl _)
    (R.neg_respects (R.RS_congr_end hfe h N)))) (R.le_trans sp (R.le_of_eqv (R.ofQ_eqv ?_)))
  exact Q.mul_respects (Q.eqv_refl _) (Q.abs_respects (Q.add_respects (Q.eqv_symm h)
    (Q.eqv_refl _)))

/-! ## FTC, part 1 -/

theorem Q.lt_add_of_pos {x h : Q} (hh : Q.Lt 0 h) : Q.Lt x (x + h) := by
  unfold Q.Lt at hh ⊢
  change (0 : Int) * (h.den : Int) < h.num * 1 at hh
  simp only [add_num, add_den, Int.natCast_mul]
  have hn : 0 < h.num := by omega
  have hp : 0 < h.num * ((x.den : Int) * x.den) := Int.mul_pos hn
    (Int.mul_pos x.den_pos_int x.den_pos_int)
  have e : (x.num * h.den + h.num * x.den) * (x.den : Int) =
      x.num * ((x.den : Int) * h.den) + h.num * ((x.den : Int) * x.den) := by iring
  rw [e]; omega

theorem Q.add_lt_of_neg {x h : Q} (hh : Q.Lt h 0) : Q.Lt (x + h) x := by
  unfold Q.Lt at hh ⊢
  change h.num * 1 < (0 : Int) * (h.den : Int) at hh
  simp only [add_num, add_den, Int.natCast_mul]
  have hn : 0 < -h.num := by omega
  have hp : 0 < -h.num * ((x.den : Int) * x.den) := Int.mul_pos hn
    (Int.mul_pos x.den_pos_int x.den_pos_int)
  have e : (x.num * h.den + h.num * x.den) * (x.den : Int) =
      x.num * ((x.den : Int) * h.den) - -h.num * ((x.den : Int) * x.den) := by iring
  rw [e]; omega

theorem Q.eqv_zero_of_not_lt {h : Q} (h1 : ¬ Q.Lt 0 h) (h2 : ¬ Q.Lt h 0) : Q.Eqv h 0 := by
  unfold Q.Lt at h1 h2; unfold Q.Eqv
  change ¬ ((0 : Int) * (h.den : Int) < h.num * 1) at h1
  change ¬ (h.num * 1 < (0 : Int) * (h.den : Int)) at h2
  change h.num * 1 = 0 * (h.den : Int)
  omega

/-- The modulus of `∫ₐˣ f`: `ω(2(2k+1)+1) + ω(2k+1)`. -/
def ftcω (ω : Nat → Nat) (k : Nat) : Nat := ω (2 * (2 * k + 1) + 1) + ω (2 * k + 1)

theorem sub_self_add_eqv (x h : Q) : Q.Eqv ((x + h) - x) h := by
  unfold Q.Eqv; simp only [sub_def, add_num, add_den, neg_num, neg_den, Int.natCast_mul]; iring

theorem sub_add_self_eqv (x h : Q) : Q.Eqv (x - (x + h)) (-h) := by
  unfold Q.Eqv; simp only [sub_def, add_num, add_den, neg_num, neg_den, Int.natCast_mul]; iring

/-- **The fundamental theorem of calculus, part 1**: for `G(x) = ∫ₐˣ f` at rational points with
  `a < x`, `a < x + h`, and `|h| ≤ 1/(ω' k + 1)`, `|G(x+h) − G(x) − f(x) h| ≤ |h|/(k+1)`. -/
theorem R.ftc1 {f : R → R} {M : Nat} {ω : Nat → Nat} (hf : R.UCOn f M ω)
    (hfe : ∀ x y, R.Eqv x y → R.Eqv (f x) (f y)) {a x h : Q} (ha : Q.Le (Q.abs a) (mq M))
    (hx : Q.Le (Q.abs x) (mq M)) (hxh : Q.Le (Q.abs (x + h)) (mq M)) (hax : Q.Lt a x)
    (haxh : Q.Lt a (x + h)) {k : Nat} (hs : Q.Le (Q.abs h) (invSucc (ftcω ω k))) :
    R.Le (R.abs (R.integral hf ha hxh + -R.integral hf ha hx + -(f (R.ofQ x) * R.ofQ h)))
      (R.ofQ (invSucc k * Q.abs h)) := by
  have hs1 : Q.Le (Q.abs h) (invSucc (ω (2 * (2 * k + 1) + 1))) :=
    Q.le_trans hs (invSucc_anti (Nat.le_add_right _ _))
  have hs2 : Q.Le (Q.abs h) (invSucc (ω (2 * k + 1))) :=
    Q.le_trans hs (invSucc_anti (Nat.le_add_left _ _))
  have hkk : Q.Le (invSucc (2 * k + 1) * Q.abs h) (invSucc k * Q.abs h) :=
    Q.le_of_eqv_of_le (Q.mul_comm _ _) (Q.le_of_le_of_eqv (Q.mul_le_mul_left' (abs_nonneg _)
      (invSucc_anti (by omega))) (Q.mul_comm _ _))
  cases Q.instDecidableLt 0 h with
  | isTrue hp =>
    have add := R.integral_add hf hfe ha hx hxh hax (Q.lt_add_of_pos hp)
    have loc := R.integral_local hf hfe hx hxh (k := 2 * k + 1)
      (Q.le_trans (Q.le_of_eqv (Q.abs_respects (sub_self_add_eqv x h))) hs1)
    generalize R.integral hf ha hxh = Gxh at add ⊢
    generalize R.integral hf ha hx = Gx at add ⊢
    generalize R.integral hf hx hxh = Ixh at add loc
    have e : R.Eqv (Gxh + -Gx + -(f (R.ofQ x) * R.ofQ h))
        (Ixh + -(f (R.ofQ x) * R.ofQ ((x + h) - x))) := by
      refine R.eqv_trans (R.add_respects (R.add_respects add (R.eqv_refl _)) (R.neg_respects
        (R.mul_respects (R.eqv_refl _) (R.ofQ_eqv (Q.eqv_symm (sub_self_add_eqv x h)))))) ?_
      exact RE.eqv [Gx, Ixh, f (R.ofQ x) * R.ofQ ((x + h) - x)]
        (e1 := .add (.add (.add (.var 0) (.var 1)) (.neg (.var 0))) (.neg (.var 2)))
        (e2 := .add (.var 1) (.neg (.var 2))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
          Int.natCast_mul]; iring
    exact R.le_of_eqv_of_le (R.abs_respects e) (R.le_trans loc (R.ofQ_le (Q.le_trans
      (Q.mul_le_mul_left' (invSucc_nonneg _) (Q.le_of_eqv (Q.abs_respects (sub_self_add_eqv x h))))
      hkk)))
  | isFalse hp =>
    cases Q.instDecidableLt h 0 with
    | isTrue hn =>
      have add := R.integral_add hf hfe ha hxh hx haxh (Q.add_lt_of_neg hn)
      have hD : Q.Eqv (Q.abs (x - (x + h))) (Q.abs h) :=
        Q.eqv_trans (Q.abs_respects (sub_add_self_eqv x h)) (abs_neg _)
      have loc := R.integral_local hf hfe hxh hx (k := 2 * k + 1)
        (Q.le_trans (Q.le_of_eqv hD) hs1)
      have uc := hf (2 * k + 1) (R.ofQ (x + h)) (R.ofQ x) (R.abs_ofQ_le hxh) (R.abs_ofQ_le hx)
        (R.abs_ofQ_sub_le (Q.le_trans (Q.le_of_eqv (Q.abs_respects (sub_self_add_eqv x h))) hs2))
      generalize R.integral hf ha hxh = Gxh at add ⊢
      generalize R.integral hf ha hx = Gx at add ⊢
      generalize R.integral hf hxh hx = Ihx at add loc
      have e : R.Eqv (Gxh + -Gx + -(f (R.ofQ x) * R.ofQ h))
          (-(Ihx + -(f (R.ofQ (x + h)) * R.ofQ (x - (x + h)))) +
            (f (R.ofQ (x + h)) + -f (R.ofQ x)) * R.ofQ h) := by
        refine R.eqv_trans (R.add_respects (R.add_respects (R.eqv_refl _) (R.neg_respects add))
          (R.eqv_refl _)) ?_
        exact RE.eqv [Gxh, Ihx, f (R.ofQ x), f (R.ofQ (x + h))]
          (e1 := .add (.add (.var 0) (.neg (.add (.var 0) (.var 1))))
            (.neg (.mul (.var 2) (.const h))))
          (e2 := .add (.neg (.add (.var 1) (.neg (.mul (.var 3) (.const (x - (x + h)))))))
            (.mul (.add (.var 3) (.neg (.var 2))) (.const h))) fun v => by
          simp only [RE.ev]; unfold Q.Eqv; simp only [sub_def, add_num, add_den, neg_num,
            neg_den, mul_num, mul_den, Int.natCast_mul]; iring
      have absneg : ∀ X : R, R.Eqv (R.abs (-X)) (R.abs X) := fun X =>
        RE.eqv [X] (e1 := .abs (.neg (.var 0))) (e2 := .abs (.var 0)) fun _ => by
          simp only [RE.ev]; exact abs_neg _
      have p2 := R.le_trans (R.abs_mul_le_of (invSucc_nonneg _) uc)
        (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (invSucc (2 * k + 1))) (.abs (.const h)))
          (e2 := .const (invSucc (2 * k + 1) * Q.abs h)) fun _ => Q.eqv_refl _))
      refine R.le_of_eqv_of_le (R.abs_respects e) (R.le_trans (R.abs_add_le _ _)
        (R.le_trans (R.add_le_add (R.le_of_eqv_of_le (absneg _) loc) p2)
          (R.le_of_eqv_of_le R.ofQ_add (R.ofQ_le ?_))))
      exact Q.le_trans (Q.add_le_add (Q.mul_le_mul_left' (invSucc_nonneg _) (Q.le_of_eqv hD))
        (Q.le_refl _)) (Q.le_of_eqv (half_err k _))
    | isFalse hn =>
      have h0 := Q.eqv_zero_of_not_lt hp hn
      have hxx : Q.Eqv (x + h) x := Q.eqv_trans (Q.add_respects (Q.eqv_refl x) h0)
        (by unfold Q.Eqv; simp only [add_num, add_den, show (0 : Q).num = 0 from rfl,
          show (0 : Q).den = 1 from rfl, Int.natCast_mul]; iring)
      have cg := R.integral_congr hf hfe ha hxh hx hxx
      have e : R.Eqv (R.integral hf ha hxh + -R.integral hf ha hx + -(f (R.ofQ x) * R.ofQ h))
          (R.ofQ 0) := by
        refine R.eqv_trans (R.add_respects (R.add_respects cg (R.eqv_refl _)) (R.neg_respects
          (R.mul_respects (R.eqv_refl _) (R.ofQ_eqv h0)))) ?_
        exact RE.eqv [R.integral hf ha hx, f (R.ofQ x)]
          (e1 := .add (.add (.var 0) (.neg (.var 0))) (.neg (.mul (.var 1) (.const 0))))
          (e2 := .const 0) fun v => by
          simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
            mul_num, mul_den, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
            Int.natCast_mul]; iring
      exact R.le_of_eqv_of_le (R.abs_respects e) (R.ofQ_le (Q.le_trans (Q.le_of_eqv (Q.eqv_refl _))
        (Q.mul_nonneg (invSucc_nonneg _) (abs_nonneg _))))

end TDLean.Constructive
