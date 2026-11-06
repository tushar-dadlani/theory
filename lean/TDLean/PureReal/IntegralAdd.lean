/-
  TDLean.PureReal.IntegralAdd -- **H3: additivity of integrals and the fundamental theorem of calculus, part 1,
  with no axioms at all** (the port of `TDLean.Constructive.FTC1`, and the bound of an integral).

  For `f` uniformly continuous on `[−M, M]` and respecting equality:
  * **concatenation** of Riemann sums with one step size (`R.RS_concat`);
  * **additivity** `∫ₐᵇ = ∫ₐᶜ + ∫ᶜᵇ` for rationals `a < c < b` (`R.integral_add`): every positive rational is
    `(P+1)/(D+1)` (`Q.pos_frac`, from the pair representation of integers, with no division), so the two lengths are
    whole multiples of the common step `1/((D₁+1)(D₂+1)L)`;
  * the **local estimate** `|∫ᵧᶻ f − f(y)(z − y)| ≤ |z − y|/(k+1)` (`R.integral_local`), equal end points give equal
    integrals (`R.integral_congr`), and **`R.ftc1`**: `G(x) = ∫ₐˣ f` has `G′ = f` with modulus `ftcω ω`, by cases on
    the sign of the rational step;
  * **`|∫ₚ^q f| ≤ c |q − p|`** for `|f| ≤ c` (`R.integral_abs_le_q`).

  Guards: `TDLean/Audit/PureRealWave41.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.IntegralUC

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

/-! ### Positive rationals as counts -/

theorem Z.pos_split {z : Z} (h : Z.Lt 0 z) : ∃ e : Nat, Z.Eqv z (Z.ofNat (e + 1)) := by
  have h0 : 0 + z.n < z.p + 0 := h
  have h1 : z.n + 1 ≤ z.p := Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.le_of_eq (Nat.zero_add _).symm) h0) (Nat.le_refl _)
  obtain ⟨e, he⟩ := le_split h1
  exact ⟨e, show z.p + 0 = (e + 1) + z.n by rw [← he]; nring⟩

/-- **A positive rational is `(P+1)/(D+1)`.** -/
theorem Q.pos_frac {d : Q} (h : Q.Lt 0 d) : ∃ P D : Nat, Q.Eqv d (qn (P + 1) * invSucc D) := by
  have hn : Z.Lt 0 d.num := Q.num_pos_of_ge (Q.invSucc_le_of_pos h)
  obtain ⟨P, hP⟩ := Z.pos_split hn
  obtain ⟨D, hD⟩ := Z.pos_split d.pos
  refine ⟨P, D, ?_⟩
  show Z.Eqv (d.num * (Z.ofNat 1 * Z.ofNat (D + 1))) (Z.ofNat (P + 1) * Z.ofNat 1 * d.den)
  refine Z.eqv_trans (Z.mul_respects hP (Z.eqv_refl _)) (Z.eqv_trans ?_ (Z.mul_respects (Z.eqv_refl _) (Z.eqv_symm hD)))
  pring

/-! ### Concatenating grids -/

theorem step_of_count {a b s : Q} {N : Nat} (h : Q.Eqv (b - a) (qn (N + 1) * s)) : Q.Eqv (R.step a b N) s := by
  unfold R.step
  refine Q.eqv_trans' (Q.mul_respects h (Q.eqv_refl' _)) ?_
  generalize s = t; pring

theorem pt_of_step {a b s : Q} {N : Nat} (h : Q.Eqv (R.step a b N) s) (i : Nat) :
    Q.Eqv (R.pt a b N i) (a + qn i * s) :=
  Q.add_respects (Q.eqv_refl' a) (Q.mul_respects (Q.eqv_refl' _) h)

/-- **Concatenation**: `RS_{[a,b]} = RS_{[a,c]} + RS_{[c,b]}` when both pieces use the step `s`. -/
theorem R.RS_concat {f : R → R} (hfe : ∀ {u v : R}, R.Eqv u v → R.Eqv (f u) (f v)) {a c b s : Q}
    {N1 N2 : Nat} (h1 : Q.Eqv (c - a) (qn (N1 + 1) * s)) (h2 : Q.Eqv (b - c) (qn (N2 + 1) * s)) :
    R.Eqv (R.RS f a b (N1 + (N2 + 1))) (R.RS f a c N1 + R.RS f c b N2) := by
  have s1 := step_of_count h1
  have s2 := step_of_count h2
  have h3 : Q.Eqv (b - a) (qn (N1 + (N2 + 1) + 1) * s) := by
    have e : Q.Eqv (b - a) ((c - a) + (b - c)) := by generalize a = x; generalize b = y; generalize c = z; pring
    refine Q.eqv_trans' e (Q.eqv_trans' (Q.add_respects h1 h2) ?_)
    generalize s = t; pring
  have s3 := step_of_count h3
  have hc : Q.Eqv c (a + qn (N1 + 1) * s) := by
    refine Q.eqv_trans' ?_ (Q.add_respects (Q.eqv_refl' a) h1)
    generalize a = x; generalize c = z; pring
  unfold R.RS
  refine R.eqv_trans (R.sumR_split _ N1 N2) (R.add_respects (R.sumR_congr fun i _ => ?_) (R.sumR_congr fun j _ => ?_))
  · exact R.mul_respects (hfe (R.ofQ_eqv (Q.eqv_trans' (pt_of_step s3 i) (Q.eqv_symm' (pt_of_step s1 i)))))
      (R.ofQ_eqv (Q.eqv_trans' s3 (Q.eqv_symm' s1)))
  · refine R.mul_respects (hfe (R.ofQ_eqv (Q.eqv_trans' (pt_of_step s3 _)
      (Q.eqv_symm' (Q.eqv_trans' (pt_of_step s2 j) ?_))))) (R.ofQ_eqv (Q.eqv_trans' s3 (Q.eqv_symm' s2)))
    refine Q.eqv_trans' (Q.add_respects hc (Q.eqv_refl' _)) ?_
    generalize s = t; generalize a = x
    pring

/-! ### Additivity -/

/-- **Additivity**: `∫ₐᵇ f = ∫ₐᶜ f + ∫ᶜᵇ f` for rationals `a < c < b` in `[−M, M]`. -/
theorem R.integral_add {f : R → R} {M : Nat} {ω : Nat → Nat} (hf : R.UCOn f M ω)
    (hfe : ∀ {u v : R}, R.Eqv u v → R.Eqv (f u) (f v)) {a c b : Q} (ha : Q.Le (Q.abs a) (qn M))
    (hc : Q.Le (Q.abs c) (qn M)) (hb : Q.Le (Q.abs b) (qn M)) (hac : Q.Lt a c) (hcb : Q.Lt c b) :
    R.Eqv (R.integral hf ha hb) (R.integral hf ha hc + R.integral hf hc hb) :=
  R.eqv_of_small (Q.ceilQ (Q.abs (b - a)) + Q.ceilQ (Q.abs (c - a)) + Q.ceilQ (Q.abs (b - c))) fun k => by
  have p1 : Q.Lt 0 (c - a) := Q.lt_of_le_of_lt (Q.le_of_eqv (show Q.Eqv 0 (a - a) by generalize a = x; pring))
    (Q.lt_of_lt_of_le (Q.add_lt_add_of_lt_of_le hac (Q.le_refl (-a))) (Q.le_refl _))
  have p2 : Q.Lt 0 (b - c) := Q.lt_of_le_of_lt (Q.le_of_eqv (show Q.Eqv 0 (c - c) by generalize c = x; pring))
    (Q.lt_of_lt_of_le (Q.add_lt_add_of_lt_of_le hcb (Q.le_refl (-c))) (Q.le_refl _))
  obtain ⟨P1, D1, hd1⟩ := Q.pos_frac p1
  obtain ⟨P2, D2, hd2⟩ := Q.pos_frac p2
  generalize hL : ω (2 * k + 1) = L
  have h1 : Q.Eqv (c - a) (qn ((P1 + 1) * (D2 + 1) * L + (P1 + 1) * D2 + P1 + 1) *
      invSucc ((D1 + 1) * (D2 + 1) * L + (D1 + 1) * D2 + D1)) := Q.eqv_trans' hd1 (by pring)
  have h2 : Q.Eqv (b - c) (qn ((P2 + 1) * (D1 + 1) * L + (P2 + 1) * D1 + P2 + 1) *
      invSucc ((D1 + 1) * (D2 + 1) * L + (D1 + 1) * D2 + D1)) := Q.eqv_trans' hd2 (by pring)
  have hsm : Q.Le (Q.abs (invSucc ((D1 + 1) * (D2 + 1) * L + (D1 + 1) * D2 + D1))) (invSucc (ω (2 * k + 1))) := by
    rw [hL]
    exact Q.le_trans (Q.le_of_eqv (Q.abs_of_nonneg (Q.invSucc_nonneg _))) (Q.invSucc_anti (Nat.le_trans
      (Nat.le_mul_of_pos_left L (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)))
      (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))))
  generalize invSucc ((D1 + 1) * (D2 + 1) * L + (D1 + 1) * D2 + D1) = s at h1 h2 hsm
  generalize (P1 + 1) * (D2 + 1) * L + (P1 + 1) * D2 + P1 = N1 at h1
  generalize (P2 + 1) * (D1 + 1) * L + (P2 + 1) * D1 + P2 = N2 at h2
  have cat := R.RS_concat (f := f) hfe h1 h2
  have e3 : Q.Eqv (b - a) (qn (N1 + (N2 + 1) + 1) * s) := by
    have e : Q.Eqv (b - a) ((c - a) + (b - c)) := by generalize a = x; generalize b = y; generalize c = z; pring
    refine Q.eqv_trans' e (Q.eqv_trans' (Q.add_respects h1 h2) ?_)
    generalize s = t; pring
  have sab := R.integral_spec hf ha hb k (N1 + (N2 + 1)) (Q.le_trans (Q.le_of_eqv (Q.abs_respects (step_of_count e3))) hsm)
  have sac := R.integral_spec hf ha hc k N1 (Q.le_trans (Q.le_of_eqv (Q.abs_respects (step_of_count h1))) hsm)
  have scb := R.integral_spec hf hc hb k N2 (Q.le_trans (Q.le_of_eqv (Q.abs_respects (step_of_count h2))) hsm)
  have sab' := R.le_of_eqv_of_le (R.abs_respects (R.add_respects (R.eqv_refl _) (R.neg_respects (R.eqv_symm cat)))) sab
  generalize R.integral hf ha hb = Iab at sab' ⊢
  generalize R.integral hf ha hc = Iac at sac ⊢
  generalize R.integral hf hc hb = Icb at scb ⊢
  generalize R.RS f a c N1 = Sac at sac sab'
  generalize R.RS f c b N2 = Scb at scb sab'
  have eD : R.Eqv (Iab + -(Iac + Icb)) ((Iab + -(Sac + Scb)) + (-(Iac + -Sac) + -(Icb + -Scb))) :=
    RE.eqv [Iab, Iac, Icb, Sac, Scb] (e1 := .add (.var 0) (.neg (.add (.var 1) (.var 2))))
      (e2 := .add (.add (.var 0) (.neg (.add (.var 3) (.var 4))))
        (.add (.neg (.add (.var 1) (.neg (.var 3)))) (.neg (.add (.var 2) (.neg (.var 4)))))) fun v => by
      show Q.Eqv (v 0 + -(v 1 + v 2)) (v 0 + -(v 3 + v 4) + (-(v 1 + -v 3) + -(v 2 + -v 4)))
      generalize v 0 = x0; generalize v 1 = x1; generalize v 2 = x2; generalize v 3 = x3; generalize v 4 = x4; pring
  refine R.le_of_eqv_of_le (R.abs_respects eD) (R.le_trans (R.abs_add_le _ _)
    (R.le_trans (R.add_le_add sab' (R.le_trans (R.abs_add_le _ _) (R.add_le_add
      (R.le_of_eqv_of_le (R.abs_neg_eqv _) sac) (R.le_of_eqv_of_le (R.abs_neg_eqv _) scb))))
      (R.le_of_eqv_of_le (R.add_respects (R.eqv_refl _) R.ofQ_add) (R.le_of_eqv_of_le R.ofQ_add (R.ofQ_le ?_)))))
  have cl : ∀ q : Q, Q.Le (Q.abs q) (qn (Q.ceilQ (Q.abs q))) := fun q =>
    Q.le_trans (Q.le_of_eqv (Q.eqv_symm' (Q.abs_of_nonneg (Q.abs_nonneg _)))) (Q.abs_le_ceil _)
  have c1 := cl (b - a)
  have c2 := cl (c - a)
  have c3 := cl (b - c)
  generalize Q.ceilQ (Q.abs (b - a)) = x1 at c1 ⊢
  generalize Q.ceilQ (Q.abs (c - a)) = x2 at c2 ⊢
  generalize Q.ceilQ (Q.abs (b - c)) = x3 at c3 ⊢
  refine Q.le_trans (Q.add_le_add (Q.mul_le_mul_left' (Q.invSucc_nonneg k) c1)
    (Q.add_le_add (Q.mul_le_mul_left' (Q.invSucc_nonneg k) c2) (Q.mul_le_mul_left' (Q.invSucc_nonneg k) c3))) (Q.le_of_eqv ?_)
  generalize invSucc k = i
  pring

/-! ### The local estimate and end-point congruence -/

theorem step_zero (y z : Q) : Q.Eqv (R.step y z 0) (z - y) := by
  unfold R.step; generalize z - y = d; pring

/-- **The local estimate**: `|∫ᵧᶻ f − f(y)(z − y)| ≤ |z − y|/(k+1)` for `|z − y| ≤ 1/(ω(2k+1)+1)`. -/
theorem R.integral_local {f : R → R} {M : Nat} {ω : Nat → Nat} (hf : R.UCOn f M ω)
    (hfe : ∀ {u v : R}, R.Eqv u v → R.Eqv (f u) (f v)) {y z : Q} (hy : Q.Le (Q.abs y) (qn M))
    (hz : Q.Le (Q.abs z) (qn M)) {k : Nat} (hs : Q.Le (Q.abs (z - y)) (invSucc (ω (2 * k + 1)))) :
    R.Le (R.abs (R.integral hf hy hz + -(f (R.ofQ y) * R.ofQ (z - y)))) (R.ofQ (invSucc k * Q.abs (z - y))) := by
  have sp := R.integral_spec hf hy hz k 0 (Q.le_trans (Q.le_of_eqv (Q.abs_respects (step_zero y z))) hs)
  have eRS : R.Eqv (R.RS f y z 0) (f (R.ofQ y) * R.ofQ (z - y)) :=
    R.mul_respects (hfe (R.ofQ_eqv (pt_zero y z 0))) (R.ofQ_eqv (step_zero y z))
  have sp' := R.le_of_eqv_of_le (R.abs_respects (R.add_respects (R.eqv_refl _) (R.neg_respects (R.eqv_symm eRS)))) sp
  refine R.le_trans sp' (R.le_of_eqv (R.ofQ_eqv ?_))
  generalize Q.abs (z - y) = A; generalize invSucc k = i; pring

theorem R.RS_congr_end {f : R → R} (hfe : ∀ {u v : R}, R.Eqv u v → R.Eqv (f u) (f v)) {a b b' : Q}
    (h : Q.Eqv b b') (N : Nat) : R.Eqv (R.RS f a b N) (R.RS f a b' N) := by
  have st : Q.Eqv (R.step a b N) (R.step a b' N) := Q.mul_respects (Q.add_respects h (Q.eqv_refl' _)) (Q.eqv_refl' _)
  exact R.sumR_congr fun i _ => R.mul_respects (hfe (R.ofQ_eqv (Q.add_respects (Q.eqv_refl' a)
    (Q.mul_respects (Q.eqv_refl' _) st)))) (R.ofQ_eqv st)

/-- **The integral respects equality of the end point.** -/
theorem R.integral_congr {f : R → R} {M : Nat} {ω : Nat → Nat} (hf : R.UCOn f M ω)
    (hfe : ∀ {u v : R}, R.Eqv u v → R.Eqv (f u) (f v)) {a b b' : Q} (ha : Q.Le (Q.abs a) (qn M))
    (hb : Q.Le (Q.abs b) (qn M)) (hb' : Q.Le (Q.abs b') (qn M)) (h : Q.Eqv b b') :
    R.Eqv (R.integral hf ha hb) (R.integral hf ha hb') := by
  refine R.integral_unique (δ2 := fun k => ω (2 * k + 1)) (R.integral_spec hf ha hb) (fun k N hm => ?_)
  have st : Q.Eqv (R.step a b N) (R.step a b' N) := Q.mul_respects (Q.add_respects h (Q.eqv_refl' _)) (Q.eqv_refl' _)
  have sp := R.integral_spec hf ha hb' k N (Q.le_of_eqv_of_le (Q.abs_respects st) hm)
  refine R.le_of_eqv_of_le (R.abs_respects (R.add_respects (R.eqv_refl _)
    (R.neg_respects (R.RS_congr_end hfe h N)))) (R.le_trans sp (R.le_of_eqv (R.ofQ_eqv ?_)))
  exact Q.mul_respects (Q.eqv_refl' _) (Q.abs_respects (Q.add_respects (Q.eqv_symm' h) (Q.eqv_refl' _)))

/-! ### The fundamental theorem of calculus, part 1 -/

theorem Q.lt_add_of_pos {x h : Q} (hh : Q.Lt 0 h) : Q.Lt x (x + h) :=
  Q.lt_of_le_of_lt (Q.le_of_eqv (show Q.Eqv x (0 + x) by generalize x = y; pring))
    (Q.lt_of_lt_of_le (Q.add_lt_add_of_lt_of_le hh (Q.le_refl x))
      (Q.le_of_eqv (show Q.Eqv (h + x) (x + h) by generalize x = y; generalize h = g; pring)))

theorem Q.add_lt_of_neg {x h : Q} (hh : Q.Lt h 0) : Q.Lt (x + h) x :=
  Q.lt_of_le_of_lt (Q.le_of_eqv (show Q.Eqv (x + h) (h + x) by generalize x = y; generalize h = g; pring))
    (Q.lt_of_lt_of_le (Q.add_lt_add_of_lt_of_le hh (Q.le_refl x))
      (Q.le_of_eqv (show Q.Eqv (0 + x) x by generalize x = y; pring)))

theorem Q.eqv_zero_of_not_lt {h : Q} (h1 : ¬ Q.Lt 0 h) (h2 : ¬ Q.Lt h 0) : Q.Eqv h 0 :=
  Q.le_antisymm (Q.le_of_not_lt h1) (Q.le_of_not_lt h2)

/-- The modulus of `∫ₐˣ f`: `ω(2(2k+1)+1) + ω(2k+1)`. -/
def ftcω (ω : Nat → Nat) (k : Nat) : Nat := ω (2 * (2 * k + 1) + 1) + ω (2 * k + 1)

theorem sub_self_add_eqv (x h : Q) : Q.Eqv ((x + h) - x) h := by generalize x = y; generalize h = g; pring

theorem sub_add_self_eqv (x h : Q) : Q.Eqv (x - (x + h)) (-h) := by generalize x = y; generalize h = g; pring

theorem half_err (k : Nat) (A : Q) : Q.Eqv (invSucc (2 * k + 1) * A + invSucc (2 * k + 1) * A) (invSucc k * A) := by
  generalize A = B; pring

/-- **The fundamental theorem of calculus, part 1**: for `G(x) = ∫ₐˣ f` at rational points with `a < x`, `a < x + h`
and `|h| ≤ 1/(ftcω ω k + 1)`, `|G(x+h) − G(x) − f(x) h| ≤ |h|/(k+1)`. -/
theorem R.ftc1 {f : R → R} {M : Nat} {ω : Nat → Nat} (hf : R.UCOn f M ω)
    (hfe : ∀ {u v : R}, R.Eqv u v → R.Eqv (f u) (f v)) {a x h : Q} (ha : Q.Le (Q.abs a) (qn M))
    (hx : Q.Le (Q.abs x) (qn M)) (hxh : Q.Le (Q.abs (x + h)) (qn M)) (hax : Q.Lt a x)
    (haxh : Q.Lt a (x + h)) {k : Nat} (hs : Q.Le (Q.abs h) (invSucc (ftcω ω k))) :
    R.Le (R.abs (R.integral hf ha hxh + -R.integral hf ha hx + -(f (R.ofQ x) * R.ofQ h)))
      (R.ofQ (invSucc k * Q.abs h)) := by
  have hs1 : Q.Le (Q.abs h) (invSucc (ω (2 * (2 * k + 1) + 1))) := Q.le_trans hs (Q.invSucc_anti (Nat.le_add_right _ _))
  have hs2 : Q.Le (Q.abs h) (invSucc (ω (2 * k + 1))) := Q.le_trans hs (Q.invSucc_anti (Nat.le_add_left _ _))
  have hkk : Q.Le (invSucc (2 * k + 1) * Q.abs h) (invSucc k * Q.abs h) :=
    Q.le_trans (Q.le_trans (Q.le_add_of_nonneg_right (Q.mul_nonneg (Q.invSucc_nonneg _) (Q.abs_nonneg h)))
      (Q.le_refl _)) (Q.le_of_eqv (half_err k _))
  cases Q.decLt 0 h with
  | isTrue hp =>
    have add := R.integral_add hf hfe ha hx hxh hax (Q.lt_add_of_pos hp)
    have loc := R.integral_local hf hfe hx hxh (k := 2 * k + 1)
      (Q.le_trans (Q.le_of_eqv (Q.abs_respects (sub_self_add_eqv x h))) hs1)
    generalize R.integral hf ha hxh = Gxh at add ⊢
    generalize R.integral hf ha hx = Gx at add ⊢
    generalize R.integral hf hx hxh = Ixh at add loc
    generalize f (R.ofQ x) = fx at loc ⊢
    have e : R.Eqv (Gxh + -Gx + -(fx * R.ofQ h)) (Ixh + -(fx * R.ofQ ((x + h) - x))) := by
      refine R.eqv_trans (R.add_respects (R.add_respects add (R.eqv_refl _)) (R.neg_respects
        (R.mul_respects (R.eqv_refl _) (R.ofQ_eqv (Q.eqv_symm' (sub_self_add_eqv x h)))))) ?_
      exact RE.eqv [Gx, Ixh, fx * R.ofQ ((x + h) - x)]
        (e1 := .add (.add (.add (.var 0) (.var 1)) (.neg (.var 0))) (.neg (.var 2)))
        (e2 := .add (.var 1) (.neg (.var 2))) fun v => by
        show Q.Eqv (v 0 + v 1 + -v 0 + -v 2) (v 1 + -v 2)
        generalize v 0 = x0; generalize v 1 = x1; generalize v 2 = x2; pring
    exact R.le_of_eqv_of_le (R.abs_respects e) (R.le_trans loc (R.ofQ_le (Q.le_trans
      (Q.mul_le_mul_left' (Q.invSucc_nonneg _) (Q.le_of_eqv (Q.abs_respects (sub_self_add_eqv x h)))) hkk)))
  | isFalse hp =>
    cases Q.decLt h 0 with
    | isTrue hn =>
      have add := R.integral_add hf hfe ha hxh hx haxh (Q.add_lt_of_neg hn)
      have hD : Q.Eqv (Q.abs (x - (x + h))) (Q.abs h) := Q.eqv_trans' (Q.abs_respects (sub_add_self_eqv x h)) (Q.abs_neg _)
      have loc := R.integral_local hf hfe hxh hx (k := 2 * k + 1) (Q.le_trans (Q.le_of_eqv hD) hs1)
      have uc := hf (2 * k + 1) (R.ofQ (x + h)) (R.ofQ x) (R.abs_ofQ_le hxh) (R.abs_ofQ_le hx)
        (R.abs_ofQ_sub_le (Q.le_trans (Q.le_of_eqv (Q.abs_respects (sub_self_add_eqv x h))) hs2))
      generalize R.integral hf ha hxh = Gxh at add ⊢
      generalize R.integral hf ha hx = Gx at add ⊢
      generalize R.integral hf hxh hx = Ihx at add loc
      generalize f (R.ofQ x) = fx at uc ⊢
      generalize f (R.ofQ (x + h)) = fy at uc loc
      have e : R.Eqv (Gxh + -Gx + -(fx * R.ofQ h))
          (-(Ihx + -(fy * R.ofQ (x - (x + h)))) + (fy + -fx) * R.ofQ h) := by
        refine R.eqv_trans (R.add_respects (R.add_respects (R.eqv_refl _) (R.neg_respects add)) (R.eqv_refl _)) ?_
        exact RE.eqv [Gxh, Ihx, fx, fy]
          (e1 := .add (.add (.var 0) (.neg (.add (.var 0) (.var 1)))) (.neg (.mul (.var 2) (.const h))))
          (e2 := .add (.neg (.add (.var 1) (.neg (.mul (.var 3) (.const (x - (x + h)))))))
            (.mul (.add (.var 3) (.neg (.var 2))) (.const h))) fun v => by
          show Q.Eqv (v 0 + -(v 0 + v 1) + -(v 2 * h)) (-(v 1 + -(v 3 * (x - (x + h)))) + (v 3 + -v 2) * h)
          generalize v 0 = x0; generalize v 1 = x1; generalize v 2 = x2; generalize v 3 = x3
          generalize x = y; generalize h = g; pring
      have p2 := R.le_trans (R.abs_mul_le_of (Q.invSucc_nonneg _) uc)
        (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (invSucc (2 * k + 1))) (.abs (.const h)))
          (e2 := .const (invSucc (2 * k + 1) * Q.abs h)) fun _ => Q.eqv_refl' _))
      refine R.le_of_eqv_of_le (R.abs_respects e) (R.le_trans (R.abs_add_le _ _)
        (R.le_trans (R.add_le_add (R.le_of_eqv_of_le (R.abs_neg_eqv _) loc) p2)
          (R.le_of_eqv_of_le R.ofQ_add (R.ofQ_le ?_))))
      exact Q.le_trans (Q.add_le_add (Q.mul_le_mul_left' (Q.invSucc_nonneg _) (Q.le_of_eqv hD))
        (Q.le_refl _)) (Q.le_of_eqv (half_err k _))
    | isFalse hn =>
      have h0 := Q.eqv_zero_of_not_lt hp hn
      have hxx : Q.Eqv (x + h) x := Q.eqv_trans' (Q.add_respects (Q.eqv_refl' x) h0) (by generalize x = y; pring)
      have cg := R.integral_congr hf hfe ha hxh hx hxx
      generalize R.integral hf ha hxh = Gxh at cg ⊢
      generalize R.integral hf ha hx = Gx at cg ⊢
      generalize f (R.ofQ x) = fx
      have e : R.Eqv (Gxh + -Gx + -(fx * R.ofQ h)) (R.ofQ 0) := by
        refine R.eqv_trans (R.add_respects (R.add_respects cg (R.eqv_refl _)) (R.neg_respects
          (R.mul_respects (R.eqv_refl _) (R.ofQ_eqv h0)))) ?_
        exact RE.eqv [Gx, fx] (e1 := .add (.add (.var 0) (.neg (.var 0))) (.neg (.mul (.var 1) (.const 0))))
          (e2 := .const 0) fun v => by
          show Q.Eqv (v 0 + -v 0 + -(v 1 * 0)) 0
          generalize v 0 = x0; generalize v 1 = x1; pring
      exact R.le_of_eqv_of_le (R.abs_respects e) (R.ofQ_le (Q.le_trans (Q.le_of_eqv (Q.abs_of_nonneg (Q.le_refl _)))
        (Q.mul_nonneg (Q.invSucc_nonneg _) (Q.abs_nonneg _))))

/-! ### The bound of an integral -/

theorem total_eqvQ (N : Nat) (c p q : Q) :
    Q.Eqv (qn (N + 1) * (c * Q.abs (R.step p q N))) (c * Q.abs (q - p)) := by
  refine Q.eqv_trans' (Q.mul_respects (Q.eqv_refl' _) (Q.mul_respects (Q.eqv_refl' _) (abs_step p q N))) ?_
  generalize Q.abs (q - p) = A; generalize c = d; pring

/-- **`|∫ₚ^q f| ≤ c |q − p|`** for `f` bounded by a rational `c ≥ 0` on `[−M, M]`. -/
theorem R.integral_abs_le_q {f : R → R} {M : Nat} {ω : Nat → Nat} {c : Q} (hc : Q.Le 0 c) (hf : R.UCOn f M ω)
    (hB : ∀ y, R.Le (R.abs y) (R.ofQ (qn M)) → R.Le (R.abs (f y)) (R.ofQ c)) {p q : Q}
    (hp : Q.Le (Q.abs p) (qn M)) (hq : Q.Le (Q.abs q) (qn M)) :
    R.Le (R.abs (R.integral hf hp hq)) (R.ofQ (c * Q.abs (q - p))) :=
  R.le_of_le_add_small (c := 1) fun i => by
    have sp := R.integral_spec hf hp hq (Q.ceilQ (Q.abs (q - p)) * (i + 1))
      (Q.ceilQ (Q.abs (q - p)) * (ω (2 * (Q.ceilQ (Q.abs (q - p)) * (i + 1)) + 1) + 1)) (mesh_le p q (Nat.le_succ _))
    generalize Q.ceilQ (Q.abs (q - p)) * (ω (2 * (Q.ceilQ (Q.abs (q - p)) * (i + 1)) + 1) + 1) = N at sp
    have hRS : R.Le (R.abs (R.RS f p q N)) (R.ofQ (c * Q.abs (q - p))) := by
      refine R.le_trans (R.abs_sumR_le _ N) (R.le_trans (R.sumR_le
        (c := fun _ => R.ofQ (c * Q.abs (R.step p q N))) fun j hj => ?_)
        (R.le_of_eqv (R.eqv_trans (R.sumR_const _ N) (R.ofQ_eqv (total_eqvQ N c p q)))))
      refine R.le_trans (R.abs_mul_le_of hc (hB _ (R.abs_ofQ_le (pt_le hp hq (Nat.le_succ_of_le hj))))) (R.le_of_eqv ?_)
      exact RE.eqv [] (e1 := .mul (.const c) (.abs (.const (R.step p q N))))
        (e2 := .const (c * Q.abs (R.step p q N))) fun _ => Q.eqv_refl' _
    generalize R.integral hf hp hq = I at sp ⊢
    generalize R.RS f p q N = S at sp hRS
    have e : R.Eqv I ((I + -S) + S) :=
      RE.eqv [I, S] (e1 := .var 0) (e2 := .add (.add (.var 0) (.neg (.var 1))) (.var 1)) fun v => by
        show Q.Eqv (v 0) (v 0 + -v 1 + v 1)
        generalize v 0 = x0; generalize v 1 = x1; pring
    refine R.le_of_eqv_of_le (R.abs_respects e) (R.le_trans (R.abs_add_le _ _)
      (R.le_trans (R.add_le_add sp hRS) (R.le_of_eqv_of_le R.ofQ_add
        (R.le_trans (R.ofQ_le ?_) (R.le_of_eqv (R.eqv_symm R.ofQ_add))))))
    have hc' := Q.abs_le_ceil (Q.abs (q - p))
    have ha' : Q.Le (Q.abs (q - p)) (qn (Q.ceilQ (Q.abs (q - p)))) :=
      Q.le_trans (Q.le_of_eqv (Q.eqv_symm' (Q.abs_of_nonneg (Q.abs_nonneg _)))) hc'
    generalize Q.ceilQ (Q.abs (q - p)) = C at ha' ⊢
    have t : Q.Le (invSucc (C * (i + 1)) * Q.abs (q - p)) (qn 1 * invSucc i) :=
      Q.le_trans (Q.mul_le_mul_left' (Q.invSucc_nonneg _) ha') (Q.le_trans (Q.le_of_eqv
        (show Q.Eqv (invSucc (C * (i + 1)) * qn C) (qn C * invSucc (C * (i + 1))) by pring))
        (Q.le_trans (Q.ofNat_mul_invSucc_le (Nat.le_succ _)) (Q.le_of_eqv (by generalize invSucc i = u; pring))))
    exact Q.le_trans (Q.add_le_add t (Q.le_refl _)) (Q.le_of_eqv (by
      generalize invSucc (C * (i + 1)) * Q.abs (q - p) = u; generalize qn 1 * invSucc i = w; generalize c * Q.abs (q - p) = z; pring))

end TDLean.PureReal
