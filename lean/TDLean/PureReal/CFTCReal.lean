/-
  TDLean.PureReal.CFTCReal -- **H56: the integral to a real end point, FTC at real points and the real chain rule, with no
  axioms at all** (the parts of `TDLean.Constructive.FTCReal` and `DerivRules` the RH chain uses).

  For `f` uniformly continuous and bounded by `B` on `[−(K+1), K+1]`, with base point `a = −(K+1)`:
  * `|∫ₚ^q f| ≤ B |q − p|` (`R.integral_abs_le`), so `G(q) = ∫ₐ^q f` is `B`-Lipschitz at rational points (`R.Gq_lip`);
  * **`R.Gr x`**, the limit of `G` at the clamped readings of `x`, with `|Gr x − G(x_r)| ≤ B/(r+1)` (`R.Gr_approx`),
    respecting equality (`R.Gr_respects`) and equal to the integral at rational points (`R.Gr_ofQ`);
  * **`Gr' = f` at real points** (`R.ftcR`);
  * **the chain rule** `(F ∘ K)' = (F' ∘ K) K'` along the reals (`R.HasDerivOnR.comp`).

  Guards: `TDLean/Audit/PureRealWave96.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CWindInt

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

/-! ### Clamping into `[−K, K]` -/

theorem Q.neg_qn_le (K : Nat) : Q.Le (-(qn K)) (qn K) :=
  Q.le_trans (Q.neg_le_neg' (Q.ofNat_nonneg K)) (Q.le_trans (Q.le_of_eqv (show Q.Eqv (-0) 0 by decide)) (Q.ofNat_nonneg K))

/-- The clamp into `[−K, K]`. -/
def Q.clampK (K : Nat) (t : Q) : Q := Q.max (Q.min t (qn K)) (-(qn K))

theorem Q.abs_clampK_sub (K : Nat) (s t : Q) : Q.Le (Q.abs (Q.clampK K s - Q.clampK K t)) (Q.abs (s - t)) :=
  Q.le_trans (Q.abs_max_sub_le _ _ _) (Q.abs_min_sub_le _ _ _)

/-- A real clamped into `[−K, K]`, pointwise. -/
def R.clampK (K : Nat) (x : R) : R :=
  ⟨fun n => Q.clampK K (x.seq n), fun m n => Q.le_trans (Q.abs_clampK_sub K _ _) (x.reg m n)⟩

theorem Q.clampK_bounds (K : Nat) (t : Q) : Q.Le (Q.clampK K t) (qn K) ∧ Q.Le (-(qn K)) (Q.clampK K t) :=
  ⟨Q.max_le (Q.min_le_right _ _) (Q.neg_qn_le K), Q.le_max_right _ _⟩

theorem Q.abs_le_of_bounds {t c : Q} (h1 : Q.Le t c) (h2 : Q.Le (-c) t) : Q.Le (Q.abs t) c :=
  Q.le_of_eqv_of_le (Q.abs_respects (show Q.Eqv (t - 0) t by generalize t = x; pring))
    (Q.abs_sub_le_of (a := t) (b := 0) (c := c) (Q.le_of_le_of_eqv h1 (show Q.Eqv c (0 + c) by generalize c = x; pring))
      (Q.le_of_eqv_of_le (show Q.Eqv (-c + c) 0 by generalize c = x; pring) (Q.add_le_add h2 (Q.le_refl c))))

theorem Q.abs_clampK_le (K : Nat) (t : Q) : Q.Le (Q.abs (Q.clampK K t)) (qn K) :=
  Q.abs_le_of_bounds (Q.clampK_bounds K t).1 (Q.clampK_bounds K t).2

theorem Q.lt_neg_succ (K : Nat) : Q.Lt (-(qn (K + 1))) (-(qn K)) := by
  have h : Q.Lt (-1 + -qn K) (0 + -qn K) := Q.add_lt_add_of_lt_of_le (by decide) (Q.le_refl _)
  exact Q.lt_of_le_of_lt (Q.le_of_eqv (show Q.Eqv (-(qn (K + 1))) (-1 + -qn K) by pring))
    (Q.lt_of_lt_of_le h (Q.le_of_eqv (show Q.Eqv (0 + -qn K) (-qn K) by generalize qn K = x; pring)))

theorem Q.lt_clampK (K : Nat) (t : Q) : Q.Lt (-(qn (K + 1))) (Q.clampK K t) :=
  Q.lt_of_lt_of_le (Q.lt_neg_succ K) (Q.clampK_bounds K t).2

theorem Q.neg_le_of_abs_le {t c : Q} (h : Q.Le (Q.abs t) c) : Q.Le (-c) t := by
  have a := Q.le_trans (Q.le_abs_self (-t)) (Q.le_of_eqv_of_le (Q.eqv_symm' (Q.abs_neg t)) h)
  exact Q.le_of_eqv_of_le (show Q.Eqv (-c + (-t + t)) (-c) by generalize c = x; generalize t = y; pring)
    (Q.le_of_le_of_eqv (Q.add_le_add (Q.le_refl (-c)) (Q.add_le_add a (Q.le_refl t)))
      (show Q.Eqv (-c + (c + t)) t by generalize c = x; generalize t = y; pring))

/-- On `|t| ≤ K` the clamp changes nothing. -/
theorem Q.clampK_eqv {K : Nat} {t : Q} (h : Q.Le (Q.abs t) (qn K)) : Q.Eqv (Q.clampK K t) t := by
  have h1 : Q.Le t (qn K) := Q.le_trans (Q.le_abs_self t) h
  have h2 : Q.Le (-(qn K)) t := Q.neg_le_of_abs_le h
  unfold Q.clampK Q.min
  cases Q.decLe t (qn K) with
  | isTrue _ =>
    show Q.Eqv (Q.max t (-(qn K))) t
    unfold Q.max
    cases Q.decLe (-(qn K)) t with
    | isTrue _ => exact Q.eqv_refl' _
    | isFalse hn => exact absurd h2 hn
  | isFalse hn => exact absurd h1 hn

/-! ### Bounds for the integral -/

theorem total_eqvB (N : Nat) (B : Nat) (a b : Q) :
    Q.Eqv (qn (N + 1) * (qn B * Q.abs (R.step a b N))) (qn B * Q.abs (b - a)) := by
  refine Q.eqv_trans' (Q.mul_respects (Q.eqv_refl' _) (Q.mul_respects (Q.eqv_refl' _) (abs_step a b N))) ?_
  generalize Q.abs (b - a) = A
  pring

/-- **`|∫ₚ^q f| ≤ B |q − p|`** for `f` bounded by `B`. -/
theorem R.integral_abs_le {f : R → R} {M : Nat} {ω : Nat → Nat} {B : Nat} (hf : R.UCOn f M ω)
    (hB : ∀ y, R.Le (R.abs y) (R.ofQ (qn M)) → R.Le (R.abs (f y)) (R.ofQ (qn B))) {p q : Q}
    (hp : Q.Le (Q.abs p) (qn M)) (hq : Q.Le (Q.abs q) (qn M)) :
    R.Le (R.abs (R.integral hf hp hq)) (R.ofQ (qn B * Q.abs (q - p))) := by
  refine R.le_of_le_add_small (c := 1) fun i => ?_
  have sp := R.integral_spec hf hp hq (Q.ceilQ (Q.abs (q - p)) * (i + 1))
    (Q.ceilQ (Q.abs (q - p)) * (ω (2 * (Q.ceilQ (Q.abs (q - p)) * (i + 1)) + 1) + 1)) (mesh_le p q (Nat.le_succ _))
  generalize Q.ceilQ (Q.abs (q - p)) * (ω (2 * (Q.ceilQ (Q.abs (q - p)) * (i + 1)) + 1) + 1) = N at sp
  have hRS : R.Le (R.abs (R.RS f p q N)) (R.ofQ (qn B * Q.abs (q - p))) := by
    refine R.le_trans (R.abs_sumR_le _ N) (R.le_trans (R.sumR_le (c := fun _ => R.ofQ (qn B * Q.abs (R.step p q N))) fun j hj => ?_)
      (R.le_of_eqv (R.eqv_trans (R.sumR_const _ N) (R.ofQ_eqv (total_eqvB N B p q)))))
    refine R.le_trans (R.le_of_eqv (R.abs_mul_eqv _ _)) (R.le_trans (R.mul_le_mul_right_r
      (hB _ (R.abs_ofQ_le (pt_le hp hq (Nat.le_succ_of_le hj)))) (R.abs_nonneg _)) (R.le_of_eqv ?_))
    exact RE.eqv [] (e1 := .mul (.const (qn B)) (.abs (.const (R.step p q N)))) (e2 := .const (qn B * Q.abs (R.step p q N)))
      fun _ => Q.eqv_refl' _
  generalize R.integral hf hp hq = I at sp ⊢
  generalize R.RS f p q N = S at sp hRS
  have e : R.Eqv I ((I + -S) + S) := RE.eqv [I, S] (e1 := .var 0) (e2 := .add (.add (.var 0) (.neg (.var 1))) (.var 1)) fun v => by
    show Q.Eqv (v 0) (v 0 + -v 1 + v 1)
    generalize v 0 = a; generalize v 1 = b; pring
  refine R.le_of_eqv_of_le (R.abs_respects e) (R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add sp hRS)
    (R.le_trans (R.le_of_eqv R.ofQ_add) (R.le_trans (R.ofQ_le ?_) (R.le_of_eqv (R.eqv_symm R.ofQ_add))))))
  have hc : Q.Le (Q.abs (q - p)) (qn (Q.ceilQ (Q.abs (q - p)))) := Q.le_ceil _
  have t : Q.Le (invSucc (Q.ceilQ (Q.abs (q - p)) * (i + 1)) * Q.abs (q - p)) (qn 1 * invSucc i) :=
    Q.le_trans (Q.mul_le_mul_left' (Q.invSucc_nonneg _) hc) (Q.le_trans (Q.le_of_eqv (Q.mul_comm _ _))
      (Q.le_trans (Q.ofNat_mul_invSucc_le (Nat.le_succ _)) (Q.le_of_eqv (show Q.Eqv (invSucc i) (qn 1 * invSucc i) by
        generalize invSucc i = x; pring))))
  exact Q.le_of_le_of_eqv (Q.add_le_add t (Q.le_refl _)) (Q.add_comm _ _)

/-- **`G` is `B`-Lipschitz** at rational points right of `a`. -/
theorem R.Gq_lip {f : R → R} {M : Nat} {ω : Nat → Nat} {B : Nat} (hf : R.UCOn f M ω)
    (hfe : ∀ {u v : R}, R.Eqv u v → R.Eqv (f u) (f v))
    (hB : ∀ y, R.Le (R.abs y) (R.ofQ (qn M)) → R.Le (R.abs (f y)) (R.ofQ (qn B))) {a p q : Q}
    (ha : Q.Le (Q.abs a) (qn M)) (hp : Q.Le (Q.abs p) (qn M)) (hq : Q.Le (Q.abs q) (qn M))
    (hap : Q.Lt a p) (haq : Q.Lt a q) :
    R.Le (R.abs (R.integral hf ha hq + -R.integral hf ha hp)) (R.ofQ (qn B * Q.abs (q - p))) := by
  cases Q.decLt p q with
  | isTrue hpq =>
    have add := R.integral_add hf hfe ha hp hq hap hpq
    have e : R.Eqv (R.integral hf ha hq + -R.integral hf ha hp) (R.integral hf hp hq) :=
      R.eqv_trans (R.add_respects add (R.eqv_refl _)) (RE.eqv [R.integral hf ha hp, R.integral hf hp hq]
        (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 0))) (e2 := .var 1) fun v => by
          show Q.Eqv (v 0 + v 1 + -v 0) (v 1)
          generalize v 0 = a; generalize v 1 = b; pring)
    exact R.le_of_eqv_of_le (R.abs_respects e) (R.integral_abs_le hf hB hp hq)
  | isFalse hpq =>
    cases Q.decLt q p with
    | isTrue hqp =>
      have add := R.integral_add hf hfe ha hq hp haq hqp
      have e : R.Eqv (R.abs (R.integral hf ha hq + -R.integral hf ha hp)) (R.abs (R.integral hf hq hp)) :=
        R.eqv_trans (R.abs_respects (R.eqv_trans (R.add_respects (R.eqv_refl _) (R.neg_respects add))
          (RE.eqv [R.integral hf ha hq, R.integral hf hq hp] (e1 := .add (.var 0) (.neg (.add (.var 0) (.var 1))))
            (e2 := .neg (.var 1)) fun v => by
              show Q.Eqv (v 0 + -(v 0 + v 1)) (-v 1)
              generalize v 0 = a; generalize v 1 = b; pring))) (R.abs_neg_eqv _)
      exact R.le_of_eqv_of_le e (R.le_trans (R.integral_abs_le hf hB hq hp) (R.ofQ_le
        (Q.le_of_eqv (Q.mul_respects (Q.eqv_refl' _) (Q.abs_sub_comm' _ _)))))
    | isFalse hqp =>
      have hpq' : Q.Eqv p q := Q.le_antisymm (Q.le_of_not_lt hqp) (Q.le_of_not_lt hpq)
      have cg := R.integral_congr hf hfe ha hp hq hpq'
      have e : R.Eqv (R.integral hf ha hq + -R.integral hf ha hp) (R.ofQ 0) :=
        R.eqv_trans (R.add_respects (R.eqv_symm cg) (R.eqv_refl _)) (R.add_neg_self' _)
      exact R.le_of_eqv_of_le (R.eqv_trans (R.abs_respects e) R.abs_zero_eqv)
        (R.ofQ_le (Q.mul_nonneg (Q.ofNat_nonneg _) (Q.abs_nonneg _)))

/-! ### The integral with a real end point -/

theorem abs_base_le (K : Nat) : Q.Le (Q.abs (-(qn (K + 1)))) (qn (K + 1)) :=
  Q.le_of_eqv (Q.eqv_trans' (Q.abs_neg _) (Q.abs_of_nonneg (Q.ofNat_nonneg _)))

theorem abs_clamp_le' (K : Nat) (t : Q) : Q.Le (Q.abs (Q.clampK K t)) (qn (K + 1)) :=
  Q.le_trans (Q.abs_clampK_le K t) (Q.ofZ_le (Z.ofNat_le (Nat.le_succ K)))

/-- `G` at the clamped reading `r` of `x`: `∫_{−(K+1)}^{clamp xᵣ} f`. -/
def R.Gq {f : R → R} {K : Nat} {ω : Nat → Nat} (hf : R.UCOn f (K + 1) ω) (x : R) (r : Nat) : R :=
  R.integral hf (abs_base_le K) (abs_clamp_le' K (x.seq r))

/-- The reading index of stage `m`: `ψ m = (2B + 2)(m + 1)`. -/
def gψ (B m : Nat) : Nat := (2 * B + 2) * (m + 1)

theorem R.Gq_close {f : R → R} {K B : Nat} {ω : Nat → Nat} (hf : R.UCOn f (K + 1) ω)
    (hfe : ∀ {u v : R}, R.Eqv u v → R.Eqv (f u) (f v))
    (hB : ∀ y, R.Le (R.abs y) (R.ofQ (qn (K + 1))) → R.Le (R.abs (f y)) (R.ofQ (qn B))) (x : R) (r s : Nat) :
    R.Le (R.abs (R.Gq hf x r + -R.Gq hf x s)) (R.ofQ (qn B * (invSucc r + invSucc s))) :=
  R.le_trans (R.Gq_lip hf hfe hB (abs_base_le K) (abs_clamp_le' K (x.seq s)) (abs_clamp_le' K (x.seq r))
    (Q.lt_clampK K _) (Q.lt_clampK K _))
    (R.ofQ_le (Q.mul_le_mul_left' (Q.ofNat_nonneg _) (Q.le_trans (Q.abs_clampK_sub K _ _) (x.reg r s))))

theorem gψ_mono (B : Nat) {k i : Nat} (hi : k ≤ i) : gψ B k ≤ gψ B i := Nat.mul_le_mul_left _ (Nat.succ_le_succ hi)

theorem gψ_err (B k : Nat) {i j : Nat} (hi : k ≤ i) (hj : k ≤ j) :
    Q.Le (qn B * (invSucc (gψ B i) + invSucc (gψ B j))) (invSucc k) := by
  refine Q.le_trans (Q.mul_le_mul_left' (Q.ofNat_nonneg _) (Q.add_le_add (Q.invSucc_anti (gψ_mono B hi)) (Q.invSucc_anti (gψ_mono B hj)))) ?_
  have hS : (2 * B) * (k + 1) ≤ gψ B k + 1 :=
    Nat.le_trans (Nat.mul_le_mul_right (k + 1) (Nat.le_add_right (2 * B) 2)) (Nat.le_succ _)
  refine Q.le_trans (Q.le_of_eqv ?_) (Q.ofNat_mul_invSucc_le (S := 2 * B) (p := gψ B k) (m := k) hS)
  generalize invSucc (gψ B k) = i; pring

/-- `G` at the readings of `x`, as a Cauchy sequence with modulus `μ k = k`. -/
def R.GrSeq {f : R → R} {K B : Nat} {ω : Nat → Nat} (hf : R.UCOn f (K + 1) ω)
    (hfe : ∀ {u v : R}, R.Eqv u v → R.Eqv (f u) (f v))
    (hB : ∀ y, R.Le (R.abs y) (R.ofQ (qn (K + 1))) → R.Le (R.abs (f y)) (R.ofQ (qn B))) (x : R) : CauchySeq where
  xs m := R.Gq hf x (gψ B m)
  μ k := k
  cauchy k i j hi hj := R.near_of_abs (R.le_trans (R.Gq_close hf hfe hB x (gψ B i) (gψ B j)) (R.ofQ_le (gψ_err B k hi hj)))

/-- **`∫_{−(K+1)}^x f` at a real end point `x`**. -/
def R.Gr {f : R → R} {K B : Nat} {ω : Nat → Nat} (hf : R.UCOn f (K + 1) ω)
    (hfe : ∀ {u v : R}, R.Eqv u v → R.Eqv (f u) (f v))
    (hB : ∀ y, R.Le (R.abs y) (R.ofQ (qn (K + 1))) → R.Le (R.abs (f y)) (R.ofQ (qn B))) (x : R) : R :=
  (R.GrSeq hf hfe hB x).lim

/-- **The approximation**: `|Gr x − G(x_r)| ≤ B/(r+1)`. -/
theorem R.Gr_approx {f : R → R} {K B : Nat} {ω : Nat → Nat} (hf : R.UCOn f (K + 1) ω)
    (hfe : ∀ {u v : R}, R.Eqv u v → R.Eqv (f u) (f v))
    (hB : ∀ y, R.Le (R.abs y) (R.ofQ (qn (K + 1))) → R.Le (R.abs (f y)) (R.ofQ (qn B))) (x : R) (r : Nat) :
    R.Le (R.abs (R.Gr hf hfe hB x + -R.Gq hf x r)) (R.ofQ (qn B * invSucc r)) := by
  refine R.le_of_le_add_small (c := 1) fun j => ?_
  have ls := R.abs_le_of_near ((R.GrSeq hf hfe hB x).lim_spec (2 * j + 1) (2 * j + 1) (Nat.le_refl _))
  have ls' : R.Le (R.abs (R.Gq hf x (gψ B (2 * j + 1)) + -R.Gr hf hfe hB x)) (R.ofQ (invSucc (2 * j + 1))) := ls
  have cl := R.Gq_close hf hfe hB x (gψ B (2 * j + 1)) r
  generalize R.Gr hf hfe hB x = L at ls' ⊢
  generalize R.Gq hf x (gψ B (2 * j + 1)) = X at ls' cl
  have eD : R.Eqv (L + -R.Gq hf x r) (-(X + -L) + (X + -R.Gq hf x r)) :=
    RE.eqv [L, R.Gq hf x r, X] (e1 := .add (.var 0) (.neg (.var 1)))
      (e2 := .add (.neg (.add (.var 2) (.neg (.var 0)))) (.add (.var 2) (.neg (.var 1)))) fun v => by
        show Q.Eqv (v 0 + -v 1) (-(v 2 + -v 0) + (v 2 + -v 1))
        generalize v 0 = a; generalize v 1 = b; generalize v 2 = c; pring
  refine R.le_of_eqv_of_le (R.abs_respects eD) (R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add
    (R.le_of_eqv_of_le (R.abs_neg_eqv _) ls') cl) (R.le_trans (R.le_of_eqv R.ofQ_add) (R.le_trans (R.ofQ_le ?_)
      (R.le_of_eqv (R.eqv_symm R.ofQ_add))))))
  have hψ : B * (2 * j + 1 + 1) ≤ gψ B (2 * j + 1) + 1 :=
    Nat.le_trans (Nat.mul_le_mul_right (2 * j + 1 + 1) (Nat.le_trans (Nat.le_add_left B B)
      (Nat.le_trans (Nat.le_of_eq (Nat.two_mul B).symm) (Nat.le_add_right (2 * B) 2)))) (Nat.le_succ _)
  have t : Q.Le (qn B * invSucc (gψ B (2 * j + 1))) (invSucc (2 * j + 1)) := Q.ofNat_mul_invSucc_le hψ
  have tq : Q.Le (invSucc (2 * j + 1) + invSucc (2 * j + 1)) (qn 1 * invSucc j) :=
    Q.le_of_eqv (Q.eqv_trans' (Q.invSucc_double j) (show Q.Eqv (invSucc j) (qn 1 * invSucc j) by generalize invSucc j = i; pring))
  refine Q.le_trans (Q.le_of_eqv ?_) (Q.add_le_add (Q.le_refl (qn B * invSucc r))
    (Q.le_trans (Q.add_le_add (Q.le_refl _) t) tq))
  generalize qn B = b; generalize invSucc (gψ B (2 * j + 1)) = g; generalize invSucc r = i; generalize invSucc (2 * j + 1) = m
  pring

/-- `|A − B| ≤ 0` gives `A = B`. -/
theorem R.eqv_of_abs_sub_le_zero {A B : R} (h : R.Le (R.abs (A + -B)) (R.ofQ 0)) : R.Eqv A B :=
  R.eqv_trans (RE.eqv [A, B] (e1 := .var 0) (e2 := .add (.add (.var 0) (.neg (.var 1))) (.var 1)) fun v => by
      show Q.Eqv (v 0) (v 0 + -v 1 + v 1)
      generalize v 0 = a; generalize v 1 = b; pring)
    (R.eqv_trans (R.add_respects (R.eqv_zero_of_abs_le h) (R.eqv_refl _)) (RE.eqv [B] (e1 := .add (.const 0) (.var 0)) (e2 := .var 0)
      fun v => by
        show Q.Eqv (0 + v 0) (v 0)
        generalize v 0 = a; pring))

theorem R.Gr_respects {f : R → R} {K B : Nat} {ω : Nat → Nat} (hf : R.UCOn f (K + 1) ω)
    (hfe : ∀ {u v : R}, R.Eqv u v → R.Eqv (f u) (f v))
    (hB : ∀ y, R.Le (R.abs y) (R.ofQ (qn (K + 1))) → R.Le (R.abs (f y)) (R.ofQ (qn B)))
    {x y : R} (h : R.Eqv x y) : R.Eqv (R.Gr hf hfe hB x) (R.Gr hf hfe hB y) := by
  refine R.eqv_of_abs_sub_le_zero (R.le_of_le_add_small (c := 4 * B) fun r => ?_)
  have a1 := R.Gr_approx hf hfe hB x r
  have a2 := R.Gr_approx hf hfe hB y r
  have mid : R.Le (R.abs (R.Gq hf x r + -R.Gq hf y r)) (R.ofQ (qn B * Q.abs (Q.clampK K (x.seq r) - Q.clampK K (y.seq r)))) :=
    R.Gq_lip hf hfe hB (abs_base_le K) (abs_clamp_le' K (y.seq r)) (abs_clamp_le' K (x.seq r)) (Q.lt_clampK K _) (Q.lt_clampK K _)
  have mid' := R.le_trans mid (R.ofQ_le (Q.mul_le_mul_left' (Q.ofNat_nonneg _) (Q.le_trans (Q.abs_clampK_sub K _ _) (h r))))
  generalize R.Gr hf hfe hB x = X at a1 ⊢
  generalize R.Gr hf hfe hB y = Y at a2 ⊢
  generalize R.Gq hf x r = P at a1 mid'
  generalize R.Gq hf y r = P' at a2 mid'
  refine R.le_of_eqv_of_le (R.abs_respects (RE.eqv [X, Y, P, P'] (e1 := .add (.var 0) (.neg (.var 1)))
    (e2 := .add (.add (.var 0) (.neg (.var 2))) (.add (.add (.var 2) (.neg (.var 3))) (.neg (.add (.var 1) (.neg (.var 3)))))) fun v => by
      show Q.Eqv (v 0 + -v 1) (v 0 + -v 2 + (v 2 + -v 3 + -(v 1 + -v 3)))
      generalize v 0 = a; generalize v 1 = b; generalize v 2 = c; generalize v 3 = d; pring)) ?_
  refine R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add a1 (R.le_trans (R.abs_add_le _ _)
    (R.add_le_add mid' (R.le_of_eqv_of_le (R.abs_neg_eqv _) a2)))) (R.le_of_eqv ?_))
  exact RE.eqv [] (e1 := .add (.const (qn B * invSucc r)) (.add (.const (qn B * (invSucc r + invSucc r))) (.const (qn B * invSucc r))))
    (e2 := .add (.const 0) (.const (qn (4 * B) * invSucc r))) fun _ => by
      show Q.Eqv (qn B * invSucc r + (qn B * (invSucc r + invSucc r) + qn B * invSucc r)) (0 + qn (4 * B) * invSucc r)
      generalize invSucc r = i; pring

/-! ### FTC part 1 at real points -/

theorem four_im (m j : Nat) (h : 4 * (2 * j + 1 + 1) ≤ m + 1) :
    Q.Le ((invSucc m + invSucc m) + (invSucc m + invSucc m)) (invSucc (2 * j + 1)) :=
  Q.le_trans (Q.le_of_eqv (by generalize invSucc m = i; pring)) (Q.ofNat_mul_invSucc_le (S := 4) h)

theorem R.abs_sub_reading (z : R) (r : Nat) : R.Le (R.abs (z + -R.ofQ (z.seq r))) (R.ofQ (invSucc r)) := fun m => by
  show Q.Le (Q.abs (z.seq (2 * m + 1) + -z.seq r)) (invSucc r + (invSucc m + invSucc m))
  exact Q.le_trans (z.reg (2 * m + 1) r) (Q.le_of_le_of_eqv (Q.add_le_add
    (Q.le_trans (Q.invSucc_anti (Nat.le_succ_of_le (nle_two_mul m))) (Q.le_add_of_nonneg_right (Q.invSucc_nonneg m))) (Q.le_refl _))
    (by generalize invSucc m = a; generalize invSucc r = b; pring))

theorem Q.abs5 (d t1 t2 u v : Q) :
    Q.Le (Q.abs (((d + t1) + -t2) + -(u + v))) ((((Q.abs d + Q.abs t1) + Q.abs t2) + Q.abs u) + Q.abs v) := by
  refine Q.le_trans (Q.abs_add_le _ _) (Q.le_of_le_of_eqv (Q.add_le_add (Q.le_trans (Q.abs_add_le _ _)
    (Q.add_le_add (Q.abs_add_le _ _) (Q.le_of_eqv (Q.abs_neg _))))
    (Q.le_of_eqv_of_le (Q.eqv_symm' (Q.abs_neg _)) (Q.abs_add_le _ _))) ?_)
  generalize Q.abs d = a; generalize Q.abs t1 = b; generalize Q.abs t2 = c; generalize Q.abs u = e; generalize Q.abs v = g; pring

theorem ftcR_const (k B n r : Nat) (hrn : n ≤ r) (v : Q) :
    Q.Le ((((invSucc (2 * k + 1) * Q.abs v + invSucc (2 * k + 1) * ((invSucc r + invSucc r) + invSucc r)) + qn B * invSucc r) +
        qn B * invSucc r) + invSucc (2 * k + 1) * Q.abs v + qn B * ((invSucc r + invSucc r) + invSucc r))
      (invSucc k * Q.abs v + qn (3 + 5 * B) * invSucc n) := by
  have hδ : Q.Le (invSucc (2 * k + 1) * ((invSucc r + invSucc r) + invSucc r)) ((invSucc r + invSucc r) + invSucc r) :=
    Q.le_of_le_of_eqv (Q.mul_le_mul (Q.invSucc_nonneg _) (Q.invSucc_le_one _)
      (Q.add_nonneg (Q.add_nonneg (Q.invSucc_nonneg _) (Q.invSucc_nonneg _)) (Q.invSucc_nonneg _)) (Q.le_refl _))
      (by generalize invSucc r = i; pring)
  have hk : Q.Eqv ((invSucc (2 * k + 1) + invSucc (2 * k + 1)) * Q.abs v) (invSucc k * Q.abs v) :=
    Q.mul_respects (Q.invSucc_double k) (Q.eqv_refl' _)
  have hr : Q.Le (qn (3 + 5 * B) * invSucc r) (qn (3 + 5 * B) * invSucc n) := Q.mul_le_mul_left' (Q.ofNat_nonneg _) (Q.invSucc_anti hrn)
  refine Q.le_trans (Q.le_of_eqv ?_) (Q.le_trans (Q.add_le_add (Q.le_of_eqv hk) (Q.add_le_add hδ (Q.le_refl (qn (5 * B) * invSucc r))))
    (Q.add_le_add (Q.le_refl _) (Q.le_trans (Q.le_of_eqv ?_) hr)))
  · generalize invSucc (2 * k + 1) = c; generalize Q.abs v = w; generalize invSucc r = i; pring
  · generalize invSucc r = i; pring

theorem nat_aux1 (M K : Nat) (hK : 2 * M + 4 ≤ K) : M + 2 + (M + 2) ≤ K := by
  have e : M + 2 + (M + 2) = 2 * M + 4 := by nring
  rw [e]; exact hK

/-- **FTC part 1 at real points**: `Gr' = f` on `[−M, M]`, `K ≥ 2M + 4`. -/
theorem R.ftcR {f : R → R} {K B M : Nat} {ω : Nat → Nat} (hf : R.UCOn f (K + 1) ω)
    (hfe : ∀ {u v : R}, R.Eqv u v → R.Eqv (f u) (f v))
    (hB : ∀ y, R.Le (R.abs y) (R.ofQ (qn (K + 1))) → R.Le (R.abs (f y)) (R.ofQ (qn B))) (hK : 2 * M + 4 ≤ K) :
    R.HasDerivOnR (R.Gr hf hfe hB) f M (fun k => 2 * ftcω ω (2 * k + 1) + 1) := by
  intro k x h hx hh hsm
  refine R.le_of_le_add_small (c := 3 + 5 * B) fun n => ?_
  have hsm' : R.Le (R.abs h) (R.ofQ (invSucc (2 * ftcω ω (2 * k + 1) + 1))) := hsm
  generalize hW : ftcω ω (2 * k + 1) = W at hsm'
  generalize hr : n + (10 * (W + 1) + ω (2 * k + 1) + 1) = r
  have hrn : n ≤ r := hr ▸ Nat.le_add_right _ _
  have hMK := nat_aux1 M K hK
  have hM2K : M + 2 ≤ K := Nat.le_trans (Nat.le_add_right _ _) hMK
  have hWr : 4 * (2 * W + 1 + 1) ≤ r + 1 := by
    have e : 4 * (2 * W + 1 + 1) = 8 * (W + 1) := by nring
    rw [e]
    exact Nat.le_trans (Nat.mul_le_mul_right (W + 1) (by decide : 8 ≤ 10)) (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ (ω (2 * k + 1) + 1))
      (Nat.le_of_eq (Nat.add_assoc _ _ _).symm)) (Nat.le_trans (hr ▸ Nat.le_add_left _ n) (Nat.le_succ r)))
  have hωr : ω (2 * k + 1) ≤ r := Nat.le_trans (Nat.le_trans (Nat.le_add_left (ω (2 * k + 1)) (10 * (W + 1))) (Nat.le_add_right _ 1))
    (hr ▸ Nat.le_add_left _ n)
  have hr21 : r ≤ 2 * r + 1 := Nat.le_succ_of_le (nle_two_mul r)
  have bxK : Q.Le (Q.abs (x.seq r)) (qn K) := Q.le_trans (read_le hx r) (Q.ofZ_le (Z.ofNat_le hM2K))
  have bxhK : Q.Le (Q.abs ((x + h).seq r)) (qn K) := by
    show Q.Le (Q.abs (x.seq (2 * r + 1) + h.seq (2 * r + 1))) (qn K)
    exact Q.le_trans (Q.abs_add_le _ _) (Q.le_trans (Q.le_of_le_of_eqv (Q.add_le_add (read_le hx _) (read_le hh _))
      (show Q.Eqv (qn (M + 2) + qn (M + 2)) (qn (M + 2 + (M + 2))) by pring)) (Q.ofZ_le (Z.ofNat_le hMK)))
  have ep := Q.clampK_eqv bxK
  have ep' := Q.clampK_eqv bxhK
  have hP := abs_clamp_le' K (x.seq r)
  have hP' := abs_clamp_le' K ((x + h).seq r)
  have eη : Q.Eqv (Q.clampK K (x.seq r) + (Q.clampK K ((x + h).seq r) - Q.clampK K (x.seq r))) (Q.clampK K ((x + h).seq r)) := by
    generalize Q.clampK K (x.seq r) = a; generalize Q.clampK K ((x + h).seq r) = b; pring
  have hPη := Q.le_of_eqv_of_le (Q.abs_respects (Q.eqv_symm' eη)) hP'
  have haxη := Q.lt_of_lt_of_le (Q.lt_clampK K ((x + h).seq r)) (Q.le_of_eqv (Q.eqv_symm' eη))
  have eηr : Q.Eqv (Q.clampK K ((x + h).seq r) - Q.clampK K (x.seq r)) (h.seq (2 * r + 1) + (x.seq (2 * r + 1) - x.seq r)) := by
    refine Q.eqv_trans' (Q.add_respects ep' (Q.neg_respects ep)) ?_
    show Q.Eqv (x.seq (2 * r + 1) + h.seq (2 * r + 1) + -x.seq r) _
    generalize x.seq (2 * r + 1) = a; generalize h.seq (2 * r + 1) = b; generalize x.seq r = c; pring
  have hxd : Q.Le (Q.abs (x.seq (2 * r + 1) - x.seq r)) (invSucc r + invSucc r) :=
    Q.le_trans (x.reg _ _) (Q.add_le_add (Q.invSucc_anti hr21) (Q.le_refl _))
  have hη : Q.Le (Q.abs (Q.clampK K ((x + h).seq r) - Q.clampK K (x.seq r))) (invSucc W) := by
    have hh1 : Q.Le (Q.abs (h.seq (2 * r + 1))) (invSucc (2 * W + 1) + (invSucc (2 * r + 1) + invSucc (2 * r + 1))) := hsm' (2 * r + 1)
    refine Q.le_of_eqv_of_le (Q.abs_respects (Q.eqv_symm' eηr)) (Q.le_trans (Q.abs_add_le _ _) (Q.le_trans (Q.add_le_add hh1 hxd) ?_))
    refine Q.le_trans (Q.le_of_eqv (Q.add_assoc _ _ _)) (Q.le_trans (Q.add_le_add (Q.le_refl _)
      (Q.le_trans (Q.add_le_add (Q.add_le_add (Q.invSucc_anti hr21) (Q.invSucc_anti hr21)) (Q.le_refl _)) (four_im r W hWr)))
      (Q.le_of_eqv (Q.invSucc_double _)))
  have F1 := R.ftc1 hf hfe (abs_base_le K) hP hPη (Q.lt_clampK K _) haxη (hW ▸ hη)
  have cg := R.integral_congr hf hfe (abs_base_le K) hPη hP' eη
  have hD : R.Le (R.abs (R.Gq hf (x + h) r + -R.Gq hf x r + -(f (R.ofQ (Q.clampK K (x.seq r))) *
      R.ofQ (Q.clampK K ((x + h).seq r) - Q.clampK K (x.seq r)))))
      (R.ofQ (invSucc (2 * k + 1) * Q.abs (Q.clampK K ((x + h).seq r) - Q.clampK K (x.seq r)))) :=
    R.le_of_eqv_of_le (R.abs_respects (R.add_respects (R.add_respects (R.eqv_symm cg) (R.eqv_refl _)) (R.eqv_refl _))) F1
  have T1 := R.Gr_approx hf hfe hB (x + h) r
  have T2 := R.Gr_approx hf hfe hB x r
  have hd : R.Le (R.abs (x + -R.ofQ (Q.clampK K (x.seq r)))) (R.ofQ (invSucc (ω (2 * k + 1)))) :=
    R.le_of_eqv_of_le (R.abs_respects (R.add_respects (R.eqv_refl x) (R.neg_respects (R.ofQ_eqv ep))))
      (R.le_trans (R.abs_sub_reading x r) (R.ofQ_le (Q.invSucc_anti hωr)))
  have hxK1 : R.Le (R.abs x) (R.ofQ (qn (K + 1))) :=
    R.le_trans hx (R.ofQ_le (Q.ofZ_le (Z.ofNat_le (Nat.le_trans (Nat.le_add_right M 2) (Nat.le_trans hM2K (Nat.le_succ K))))))
  have uc := hf (2 * k + 1) x (R.ofQ (Q.clampK K (x.seq r))) hxK1 (R.abs_ofQ_le hP) hd
  have hU : R.Le (R.abs ((f x + -f (R.ofQ (Q.clampK K (x.seq r)))) * h)) (R.ofQ (invSucc (2 * k + 1)) * R.abs h) :=
    R.le_trans (R.le_of_eqv (R.abs_mul_eqv _ _)) (R.mul_le_mul_right_r uc (R.abs_nonneg _))
  have hfP := hB (R.ofQ (Q.clampK K (x.seq r))) (R.abs_ofQ_le hP)
  generalize Q.clampK K ((x + h).seq r) - Q.clampK K (x.seq r) = η at hD eηr
  have hδ : R.Le (R.abs (h + -R.ofQ η)) (R.ofQ ((invSucc r + invSucc r) + invSucc r)) := by
    have e1 : R.Eqv (h + -R.ofQ η) ((h + -R.ofQ (h.seq (2 * r + 1))) + -R.ofQ (x.seq (2 * r + 1) - x.seq r)) :=
      R.eqv_trans (R.add_respects (R.eqv_refl h) (R.neg_respects (R.ofQ_eqv eηr)))
        (RE.eqv [h] (e1 := .add (.var 0) (.neg (.const (h.seq (2 * r + 1) + (x.seq (2 * r + 1) - x.seq r)))))
          (e2 := .add (.add (.var 0) (.neg (.const (h.seq (2 * r + 1))))) (.neg (.const (x.seq (2 * r + 1) - x.seq r)))) fun v => by
            show Q.Eqv (v 0 + -(h.seq (2 * r + 1) + (x.seq (2 * r + 1) - x.seq r))) (v 0 + -h.seq (2 * r + 1) + -(x.seq (2 * r + 1) - x.seq r))
            generalize v 0 = a; generalize h.seq (2 * r + 1) = b; generalize x.seq (2 * r + 1) - x.seq r = c; pring)
    have e2 : R.Eqv (R.abs (-R.ofQ (x.seq (2 * r + 1) - x.seq r))) (R.ofQ (Q.abs (x.seq (2 * r + 1) - x.seq r))) :=
      R.eqv_trans (R.abs_neg_eqv _) (RE.eqv [] (e1 := .abs (.const (x.seq (2 * r + 1) - x.seq r)))
        (e2 := .const (Q.abs (x.seq (2 * r + 1) - x.seq r))) fun _ => Q.eqv_refl' _)
    refine R.le_of_eqv_of_le (R.abs_respects e1) (R.le_trans (R.abs_add_le _ _)
      (R.le_trans (R.add_le_add (R.le_trans (R.abs_sub_reading h (2 * r + 1)) (R.ofQ_le (Q.invSucc_anti hr21)))
        (R.le_of_eqv_of_le e2 (R.ofQ_le hxd))) (R.le_of_eqv (R.eqv_trans R.ofQ_add (R.ofQ_eqv
          (show Q.Eqv (invSucc r + (invSucc r + invSucc r)) (invSucc r + invSucc r + invSucc r) by generalize invSucc r = i; pring))))))
  have hV := R.le_trans (R.le_of_eqv (R.abs_mul_eqv _ _)) (R.le_trans (R.mul_le_mul_right_r hfP (R.abs_nonneg _))
    (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg B)) hδ))
  have hηr : R.Le (R.ofQ (invSucc (2 * k + 1) * Q.abs η))
      (R.ofQ (invSucc (2 * k + 1)) * R.abs h + R.ofQ (invSucc (2 * k + 1) * ((invSucc r + invSucc r) + invSucc r))) := by
    have t1 : R.Le (R.abs (R.ofQ η)) (R.abs h + R.abs (R.ofQ η + -h)) :=
      RE.le [h] (e1 := .abs (.const η)) (e2 := .add (.abs (.var 0)) (.abs (.add (.const η) (.neg (.var 0))))) fun v =>
        RE.abs_le_add_sub _ _
    have t2 : R.Eqv (R.abs (R.ofQ η + -h)) (R.abs (h + -R.ofQ η)) := C.R.abs_sub_comm' h (R.ofQ η)
    have t3 := R.le_trans t1 (R.add_le_add (R.le_refl _) (R.le_of_eqv_of_le t2 hδ))
    refine R.le_of_eqv_of_le (RE.eqv [] (e1 := .const (invSucc (2 * k + 1) * Q.abs η))
      (e2 := .mul (.const (invSucc (2 * k + 1))) (.abs (.const η))) fun _ => Q.eqv_refl' _)
      (R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.invSucc_nonneg _)) t3) (R.le_of_eqv ?_))
    exact RE.eqv [h] (e1 := .mul (.const (invSucc (2 * k + 1))) (.add (.abs (.var 0)) (.const ((invSucc r + invSucc r) + invSucc r))))
      (e2 := .add (.mul (.const (invSucc (2 * k + 1))) (.abs (.var 0))) (.const (invSucc (2 * k + 1) * ((invSucc r + invSucc r) + invSucc r))))
      fun v => by
        show Q.Eqv (invSucc (2 * k + 1) * (Q.abs (v 0) + (invSucc r + invSucc r + invSucc r)))
          (invSucc (2 * k + 1) * Q.abs (v 0) + invSucc (2 * k + 1) * (invSucc r + invSucc r + invSucc r))
        generalize Q.abs (v 0) = a; generalize invSucc (2 * k + 1) = c; generalize invSucc r = i; pring
  have eE : R.Eqv (R.Gr hf hfe hB (x + h) + -R.Gr hf hfe hB x + -(f x * h))
      (((((R.Gq hf (x + h) r + -R.Gq hf x r) + -(f (R.ofQ (Q.clampK K (x.seq r))) * R.ofQ η)) +
        (R.Gr hf hfe hB (x + h) + -R.Gq hf (x + h) r)) + -(R.Gr hf hfe hB x + -R.Gq hf x r)) +
        -((f x + -f (R.ofQ (Q.clampK K (x.seq r)))) * h + f (R.ofQ (Q.clampK K (x.seq r))) * (h + -R.ofQ η))) :=
    RE.eqv [R.Gr hf hfe hB (x + h), R.Gr hf hfe hB x, R.Gq hf (x + h) r, R.Gq hf x r, f x, f (R.ofQ (Q.clampK K (x.seq r))), h]
      (e1 := .add (.add (.var 0) (.neg (.var 1))) (.neg (.mul (.var 4) (.var 6))))
      (e2 := .add (.add (.add (.add (.add (.var 2) (.neg (.var 3))) (.neg (.mul (.var 5) (.const η)))) (.add (.var 0) (.neg (.var 2))))
          (.neg (.add (.var 1) (.neg (.var 3)))))
        (.neg (.add (.mul (.add (.var 4) (.neg (.var 5))) (.var 6)) (.mul (.var 5) (.add (.var 6) (.neg (.const η))))))) fun v => by
        show Q.Eqv (v 0 + -v 1 + -(v 4 * v 6)) (v 2 + -v 3 + -(v 5 * η) + (v 0 + -v 2) + -(v 1 + -v 3) + -((v 4 + -v 5) * v 6 + v 5 * (v 6 + -η)))
        generalize v 0 = a0; generalize v 1 = a1; generalize v 2 = a2; generalize v 3 = a3; generalize v 4 = a4; generalize v 5 = a5
        generalize v 6 = a6; generalize η = e; pring
  generalize R.Gq hf (x + h) r + -R.Gq hf x r + -(f (R.ofQ (Q.clampK K (x.seq r))) * R.ofQ η) = D at hD eE
  generalize R.Gr hf hfe hB (x + h) + -R.Gq hf (x + h) r = U1 at T1 eE
  generalize R.Gr hf hfe hB x + -R.Gq hf x r = U2 at T2 eE
  generalize (f x + -f (R.ofQ (Q.clampK K (x.seq r)))) * h = U3 at hU eE
  generalize f (R.ofQ (Q.clampK K (x.seq r))) * (h + -R.ofQ η) = U4 at hV eE
  have tri : R.Le (R.abs ((((D + U1) + -U2) + -(U3 + U4)))) ((((R.abs D + R.abs U1) + R.abs U2) + R.abs U3) + R.abs U4) :=
    RE.le [D, U1, U2, U3, U4] (e1 := .abs (.add (.add (.add (.var 0) (.var 1)) (.neg (.var 2))) (.neg (.add (.var 3) (.var 4)))))
      (e2 := .add (.add (.add (.add (.abs (.var 0)) (.abs (.var 1))) (.abs (.var 2))) (.abs (.var 3))) (.abs (.var 4))) fun v => Q.abs5 _ _ _ _ _
  refine R.le_of_eqv_of_le (R.abs_respects eE) (R.le_trans tri (R.le_trans
    (R.add_le_add (R.add_le_add (R.add_le_add (R.add_le_add (R.le_trans hD hηr) T1) T2) hU) hV) ?_))
  exact RE.le [h]
    (e1 := .add (.add (.add (.add (.add (.mul (.const (invSucc (2 * k + 1))) (.abs (.var 0)))
        (.const (invSucc (2 * k + 1) * ((invSucc r + invSucc r) + invSucc r)))) (.const (qn B * invSucc r))) (.const (qn B * invSucc r)))
        (.mul (.const (invSucc (2 * k + 1))) (.abs (.var 0))))
      (.mul (.const (qn B)) (.const ((invSucc r + invSucc r) + invSucc r))))
    (e2 := .add (.mul (.const (invSucc k)) (.abs (.var 0))) (.const (qn (3 + 5 * B) * invSucc n))) fun v => ftcR_const k B n r hrn _

/-- **Consistency**: at a rational point `q ∈ [−K, K]`, `Gr` is the integral `∫_{−(K+1)}^q f`. -/
theorem R.Gr_ofQ {f : R → R} {K B : Nat} {ω : Nat → Nat} (hf : R.UCOn f (K + 1) ω)
    (hfe : ∀ {u v : R}, R.Eqv u v → R.Eqv (f u) (f v))
    (hB : ∀ y, R.Le (R.abs y) (R.ofQ (qn (K + 1))) → R.Le (R.abs (f y)) (R.ofQ (qn B)))
    {q : Q} (hq : Q.Le (Q.abs q) (qn K)) (hq' : Q.Le (Q.abs q) (qn (K + 1))) :
    R.Eqv (R.Gr hf hfe hB (R.ofQ q)) (R.integral hf (abs_base_le K) hq') := by
  have cg : ∀ r, R.Eqv (R.Gq hf (R.ofQ q) r) (R.integral hf (abs_base_le K) hq') := fun r =>
    R.integral_congr hf hfe (abs_base_le K) _ hq' (Q.clampK_eqv hq)
  refine R.eqv_of_small B fun k => ?_
  exact R.le_of_eqv_of_le (R.abs_respects (R.add_respects (R.eqv_refl _) (R.neg_respects (R.eqv_symm (cg k)))))
    (R.Gr_approx hf hfe hB (R.ofQ q) k)

/-! ### The chain rule along the reals -/

/-- **The chain rule**: `(F ∘ K)' = (G ∘ K) · G_K`, for `K` mapping `[−M, M]` into `[−M_F, M_F]` and `G`, `G_K` bounded by
`B`. -/
theorem R.HasDerivOnR.comp {F G K GK : R → R} {M MF B : Nat} {ωF ωK : Nat → Nat}
    (hF : R.HasDerivOnR F G MF ωF) (hK : R.HasDerivOnR K GK M ωK) (hFe : ∀ {a b : R}, R.Eqv a b → R.Eqv (F a) (F b))
    (hKb : ∀ x, R.Le (R.abs x) (R.ofQ (qn M)) → R.Le (R.abs (K x)) (R.ofQ (qn MF)))
    (hGb : ∀ y, R.Le (R.abs y) (R.ofQ (qn MF)) → R.Le (R.abs (G y)) (R.ofQ (qn B)))
    (hGK : ∀ x, R.Le (R.abs x) (R.ofQ (qn M)) → R.Le (R.abs (GK x)) (R.ofQ (qn B))) (hMF : 1 ≤ MF) :
    R.HasDerivOnR (fun x => F (K x)) (fun x => G (K x) * GK x) M
      (fun k => ωK (B * (2 * k + 1 + 1)) + (B + 1) * (ωF ((B + 1) * (2 * k + 1 + 1)) + 1)) := by
  intro k x h hx hh hsm
  have hB := Q.ofNat_nonneg B
  have DK := hK _ x h hx hh (R.small_mono hsm (Nat.le_add_right _ _))
  have hw := R.small_mono hsm (Nat.le_add_left ((B + 1) * (ωF ((B + 1) * (2 * k + 1 + 1)) + 1)) _)
  have hn := R.abs_nonneg h
  have dK : R.Eqv (K (x + h) + -K x) ((K (x + h) + -K x + -(GK x * h)) + GK x * h) :=
    RE.eqv [K (x + h), K x, GK x, h] (e1 := .add (.var 0) (.neg (.var 1)))
      (e2 := .add (.add (.add (.var 0) (.neg (.var 1))) (.neg (.mul (.var 2) (.var 3)))) (.mul (.var 2) (.var 3))) fun v => by
        show Q.Eqv (v 0 + -v 1) (v 0 + -v 1 + -(v 2 * v 3) + v 2 * v 3)
        generalize v 0 = a; generalize v 1 = b; generalize v 2 = c; generalize v 3 = d; pring
  have hη1 := R.le_of_eqv_of_le (R.abs_respects dK) (R.le_trans (R.abs_add_le _ _)
    (R.add_le_add DK (R.le_trans (R.le_of_eqv (R.abs_mul_eqv _ _)) (R.mul_le_mul_right_r (hGK x hx) hn))))
  have cnn : Q.Le 0 (invSucc (B * (2 * k + 1 + 1)) + qn B) := Q.add_nonneg (Q.invSucc_nonneg _) hB
  have hη2 : R.Le (R.abs (K (x + h) + -K x))
      (R.ofQ ((invSucc (B * (2 * k + 1 + 1)) + qn B) * invSucc ((B + 1) * (ωF ((B + 1) * (2 * k + 1 + 1)) + 1)))) := by
    refine R.le_trans (R.le_of_le_of_eqv hη1 ?_) (R.le_trans (R.mul_le_mul_left (R.ofQ_le cnn) hw) (R.le_of_eqv (R.ofQ_mulE _ _)))
    exact RE.eqv [R.abs h] (e1 := .add (.mul (.const (invSucc (B * (2 * k + 1 + 1)))) (.var 0)) (.mul (.const (qn B)) (.var 0)))
      (e2 := .mul (.const (invSucc (B * (2 * k + 1 + 1)) + qn B)) (.var 0)) fun v => by
        show Q.Eqv (invSucc (B * (2 * k + 1 + 1)) * v 0 + qn B * v 0) ((invSucc (B * (2 * k + 1 + 1)) + qn B) * v 0)
        generalize v 0 = y; generalize qn B = b; generalize invSucc (B * (2 * k + 1 + 1)) = i; pring
  have cη : Q.Le ((invSucc (B * (2 * k + 1 + 1)) + qn B) * invSucc ((B + 1) * (ωF ((B + 1) * (2 * k + 1 + 1)) + 1)))
      (invSucc (ωF ((B + 1) * (2 * k + 1 + 1)))) := by
    refine Q.le_trans (Q.mul_le_mul cnn (Q.add_le_add (Q.invSucc_le_one _) (Q.le_refl _)) (Q.invSucc_nonneg _) (Q.le_refl _)) ?_
    refine Q.le_trans (Q.le_of_eqv ?_) (Q.ofNat_mul_invSucc_le (S := B + 1) (Nat.le_succ _))
    generalize invSucc ((B + 1) * (ωF ((B + 1) * (2 * k + 1 + 1)) + 1)) = i; pring
  have hηs := R.le_trans hη2 (R.ofQ_le cη)
  have hηM := R.le_trans hηs (R.ofQ_le (Q.le_trans (Q.invSucc_le_one _) (Q.ofZ_le (Z.ofNat_le hMF))))
  have hy := hKb x hx
  have DF := hF ((B + 1) * (2 * k + 1 + 1)) (K x) (K (x + h) + -K x) hy hηM hηs
  have eK : R.Eqv (K (x + h)) (K x + (K (x + h) + -K x)) :=
    RE.eqv [K (x + h), K x] (e1 := .var 0) (e2 := .add (.var 1) (.add (.var 0) (.neg (.var 1)))) fun v => by
      show Q.Eqv (v 0) (v 1 + (v 0 + -v 1))
      generalize v 0 = a; generalize v 1 = b; pring
  have e1 := R.add_respects (R.add_respects (hFe eK) (R.eqv_refl (-F (K x)))) (R.eqv_refl (-((G (K x) * GK x) * h)))
  have e2 : R.Eqv (F (K x + (K (x + h) + -K x)) + -F (K x) + -((G (K x) * GK x) * h))
      ((F (K x + (K (x + h) + -K x)) + -F (K x) + -(G (K x) * (K (x + h) + -K x))) + G (K x) * (K (x + h) + -K x + -(GK x * h))) :=
    RE.eqv [F (K x + (K (x + h) + -K x)), F (K x), G (K x), K (x + h), K x, GK x, h]
      (e1 := .add (.add (.var 0) (.neg (.var 1))) (.neg (.mul (.mul (.var 2) (.var 5)) (.var 6))))
      (e2 := .add (.add (.add (.var 0) (.neg (.var 1))) (.neg (.mul (.var 2) (.add (.var 3) (.neg (.var 4))))))
        (.mul (.var 2) (.add (.add (.var 3) (.neg (.var 4))) (.neg (.mul (.var 5) (.var 6)))))) fun v => by
        show Q.Eqv (v 0 + -v 1 + -(v 2 * v 5 * v 6)) (v 0 + -v 1 + -(v 2 * (v 3 + -v 4)) + v 2 * (v 3 + -v 4 + -(v 5 * v 6)))
        generalize v 0 = a0; generalize v 1 = a1; generalize v 2 = a2; generalize v 3 = a3; generalize v 4 = a4
        generalize v 5 = a5; generalize v 6 = a6; pring
  have P1 := R.le_trans DF (R.mul_le_mul_left (R.ofQ_le (Q.invSucc_nonneg _)) hη1)
  have P2 := R.le_trans (R.le_of_eqv (R.abs_mul_eqv _ _)) (R.le_trans (R.mul_le_mul_right_r (hGb _ hy) (R.abs_nonneg _))
    (R.mul_le_mul_left (R.ofQ_le hB) DK))
  refine R.le_of_eqv_of_le (R.abs_respects (R.eqv_trans e1 e2)) (R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add P1 P2) ?_))
  refine R.le_trans (R.le_of_eqv (RE.eqv [R.abs h]
    (e1 := .add (.mul (.const (invSucc ((B + 1) * (2 * k + 1 + 1)))) (.add (.mul (.const (invSucc (B * (2 * k + 1 + 1)))) (.var 0))
      (.mul (.const (qn B)) (.var 0)))) (.mul (.const (qn B)) (.mul (.const (invSucc (B * (2 * k + 1 + 1)))) (.var 0))))
    (e2 := .mul (.const (invSucc ((B + 1) * (2 * k + 1 + 1)) * (invSucc (B * (2 * k + 1 + 1)) + qn B) + qn B * invSucc (B * (2 * k + 1 + 1))))
      (.var 0)) fun v => by
      show Q.Eqv (invSucc ((B + 1) * (2 * k + 1 + 1)) * (invSucc (B * (2 * k + 1 + 1)) * v 0 + qn B * v 0) +
          qn B * (invSucc (B * (2 * k + 1 + 1)) * v 0))
        ((invSucc ((B + 1) * (2 * k + 1 + 1)) * (invSucc (B * (2 * k + 1 + 1)) + qn B) + qn B * invSucc (B * (2 * k + 1 + 1))) * v 0)
      generalize v 0 = y; generalize qn B = b; generalize invSucc (B * (2 * k + 1 + 1)) = i1
      generalize invSucc ((B + 1) * (2 * k + 1 + 1)) = i2; pring)) (R.const_abs_le h (C.comp_K_le B k))

end TDLean.PureReal
