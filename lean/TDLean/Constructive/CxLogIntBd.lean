/-
  TDLean.Constructive.CxLogIntBd -- **W658: `∫ₐᵇ log(|x − q| + ρ) dx ≥ −2`, whatever `a`, `b`, `q` and `ρ ≤ 1`**
  (practical Turing constants, part 7: the log-integral lemma of the Jensen route).

  The integral of `log |x − z|` over a segment is bounded below by an absolute constant, however close the point `z` lies
  to the segment: a logarithmic singularity is integrable. This is what replaces the pointwise lower bound of `|ζ|` on a
  side of Turing's rectangle (`zeta_logint_log`) by a count of zeros near the side. For `z = u + iv`,
  `|x − z| ≥ (|x − u| + |v|)/√2`, so the integrand here is `log(|x − q| + ρ)` with rationals `q` and `0 < ρ ≤ 1`:
  * on `x ≥ p` the antiderivative of `log(x − p)` is `(x − p)(log(x − p) − 1)` (`Cx.lnR_derivIQ`, by the chain rule
    through the clamped logarithm and the product rule against `x − p`), and on `x ≤ p` that of `log(p − x)` is
    `(x − p)(log(p − x) − 1)` (`Cx.lnL_derivIQ`);
  * for `ρ ≤ y ≤ 1`: `y(log y − 1) ≥ −1` (from `y log(1/y) ≤ 1 − y`, `Cx.log_gap`) and `y(log y − 1) ≤ 0`
    (`Cx.ylog_lo`, `Cx.ylog_hi`), so the integral over a piece where the argument stays in `[ρ, 1]` is `≥ −1`
    (`Cx.intR_core`, `Cx.intL_core`); where the argument is `≥ 1` the integrand is `≥ 0`;
  * **`Cx.int_lnR_ge`**, **`Cx.int_lnL_ge`**: `∫ₐᵇ log(x − p) ≥ −1` for `a ≥ p + ρ`, `∫ₐᵇ log(p − x) ≥ −1` for
    `b ≤ p − ρ`, any lengths;
  * **`Cx.int_lnAbs_ge`**: **`∫ₐᵇ log(|x − q| + ρ) dx ≥ −2`** (split at `q`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxIntDeriv
import TDLean.Constructive.CxIntMono
import TDLean.Constructive.CxRgtWeight
import TDLean.Constructive.CxLogBC
import TDLean.Constructive.CxNTLog
import TDLean.Constructive.CxLogHolo
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## The clamped logarithm is Lipschitz on bounded sets -/

theorem R.clampLo_ge (q : Q) (y : R) : R.Le (R.ofQ q) (R.clampLo q y) := fun n => by
  change Q.Le q (Q.max (y.seq n) q + (invSucc n + invSucc n))
  exact Q.le_trans (Q.le_max_right _ _) (Q.le_add_of_nonneg_right (add_nonneg (invSucc_nonneg n) (invSucc_nonneg n)))

theorem R.clampLo_abs {q : Q} (hq : Q.Le q 1) {y : R} {M : Nat} (hy : R.Le (R.abs y) (R.ofQ (mq M))) :
    R.Le (R.abs (R.clampLo q y)) (R.ofQ (mq (M + 2))) := by
  have e1 : R.Eqv (R.clampLo q (R.ofQ 1)) (R.ofQ 1) := R.clamp_eqv (R.ofQ_le hq)
  have h1 := R.clampLo_lip q y (R.ofQ 1)
  have h2 : R.Le (R.abs (y + -R.ofQ 1)) (R.abs y + R.ofQ 1) :=
    R.le_trans (R.abs_add_le _ _) (R.add_le_add (R.le_refl _) (R.le_of_eqv (R.eqv_trans (R.abs_neg_eqv _)
      (R.abs_of_nonneg (R.ofQ_le (by decide))))))
  have e2 : R.Eqv (R.clampLo q y) ((R.clampLo q y + -R.clampLo q (R.ofQ 1)) + R.ofQ 1) :=
    R.eqv_trans (RE.eqv [R.clampLo q y, R.clampLo q (R.ofQ 1)] (e1 := .var 0)
      (e2 := .add (.add (.var 0) (.neg (.var 1))) (.var 1)) fun v => by qringc)
      (R.add_respects (R.eqv_refl _) e1)
  refine R.le_of_eqv_of_le (R.abs_respects e2) (R.le_trans (R.abs_add_le _ _) ?_)
  refine R.le_trans (R.add_le_add (R.le_trans h1 (R.le_trans h2 (R.add_le_add hy (R.le_refl _))))
    (R.le_of_eqv (R.abs_of_nonneg (R.ofQ_le (by decide))))) (R.le_of_eqv ?_)
  exact RE.eqv [] (e1 := .add (.add (.const (mq M)) (.const 1)) (.const 1)) (e2 := .const (mq (M + 2))) fun v => by
    simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mq, ofInt, show (1 : Q).num = 1 from rfl,
      show (1 : Q).den = 1 from rfl]; push_cast; iring

/-- The Lipschitz constant of `logC c` on `|y| ≤ M`. -/
abbrev lipC (c M : Nat) : Nat := 2 * TDLean.Constructive.dC (lgA (M + 2 + 5) c) + 1

theorem R.logC_lip (c M : Nat) {x y : R} (hx : R.Le (R.abs x) (R.ofQ (mq M))) (hy : R.Le (R.abs y) (R.ofQ (mq M))) :
    R.Le (R.abs (R.logC c y + -R.logC c x)) (R.ofQ (mq (lipC c M)) * R.abs (y + -x)) :=
  R.le_trans (R.log_lip (M := M + 2) (R.clampPB c x) (R.clampPB c y) (R.clampLo_ge _ x) (R.clampLo_ge _ y)
    (R.clampLo_abs (invSucc_le_one c) hx) (R.clampLo_abs (invSucc_le_one c) hy))
    (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.clampLo_lip _ y x))

/-- **`log ∘ K` is uniformly continuous** for a `1`-Lipschitz `K` bounded on `[−M, M]`. -/
theorem R.ucOn_logC_comp {K : R → R} (c M N : Nat) (hK : ∀ x y, R.Le (R.abs (K x + -K y)) (R.abs (x + -y)))
    (hKb : ∀ x, R.Le (R.abs x) (R.ofQ (mq M)) → R.Le (R.abs (K x)) (R.ofQ (mq N))) :
    R.UCOn (fun x => R.logC c (K x)) M (fun k => lipC c N * (k + 1)) := fun k x y hx hy hxy => by
  have hL := R.logC_lip c N (hKb y hy) (hKb x hx)
  refine R.le_trans hL (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.le_trans (hK x y) hxy)) ?_)
  refine R.le_trans (R.le_of_eqv (R.eqv_symm (ofQ_mul2 _ _))) (R.ofQ_le ?_)
  exact ofInt_mul_invSucc_le (Nat.le_succ _)

/-! ## The two antiderivatives -/

/-- `log(x − p)`, clamped. -/
abbrev lnR (c : Nat) (p : Q) (x : R) : R := R.logC c (x + -R.ofQ p)
/-- `log(p − x)`, clamped. -/
abbrev lnL (c : Nat) (p : Q) (x : R) : R := R.logC c (R.ofQ p + -x)
/-- `(x − p)(log(x − p) − 1)`. -/
abbrev FlnR (c : Nat) (p : Q) (x : R) : R := (x + -R.ofQ p) * (R.logC c (x + -R.ofQ p) + -R.ofQ 1)
/-- `(x − p)(log(p − x) − 1)`. -/
abbrev FlnL (c : Nat) (p : Q) (x : R) : R := (x + -R.ofQ p) * (R.logC c (R.ofQ p + -x) + -R.ofQ 1)

theorem qsubR (x y : Q) : R.Eqv (R.ofQ x + -R.ofQ y) (R.ofQ (x + -y)) :=
  RE.eqv [] (e1 := .add (.const x) (.neg (.const y))) (e2 := .const (x + -y)) fun _ => Q.eqv_refl _

/-- `(log y − 1)′ = 1/y` on `y ≥ 1/(c+1)`. -/
theorem R.logm1_hasDeriv (c M : Nat) : ∃ ω, R.HasDerivOnPos (fun y => R.logC c y + -R.ofQ 1) (R.invC c) c M ω :=
  ⟨_, fun k x h h1 h2 h3 h4 h5 => R.le_of_eqv_of_le (R.abs_respects (RE.eqv [R.logC c (x + h), R.logC c x, R.invC c x * h]
    (e1 := .add (.add (.add (.var 0) (.neg (.const 1))) (.neg (.add (.var 1) (.neg (.const 1))))) (.neg (.var 2)))
    (e2 := .add (.add (.var 0) (.neg (.var 1))) (.neg (.var 2))) fun v => by qringc))
    (R.log_hasDeriv c M k x h h1 h2 h3 h4 h5)⟩

theorem R.hasDerivIQ_subR (p a b : Q) : R.HasDerivIQ (fun x => x + -R.ofQ p) (fun _ => R.ofQ 1) a b (fun k => k) :=
  fun k t t' _ _ _ _ => R.le_trans (R.le_of_eqv (R.eqv_trans (R.abs_respects (RE.eqv []
    (e1 := .add (.add (.add (.const t') (.neg (.const p))) (.neg (.add (.const t) (.neg (.const p)))))
      (.neg (.mul (.const 1) (.add (.const t') (.neg (.const t))))))
    (e2 := .const 0) fun v => by qringc)) (R.abs_of_nonneg (R.le_refl _))))
    (R.mul_nonneg (R.ofQ_le (invSucc_nonneg k)) (R.abs_nonneg _))

theorem R.hasDerivIQ_subL (p a b : Q) : R.HasDerivIQ (fun x => R.ofQ p + -x) (fun _ => R.ofQ (-1)) a b (fun k => k) :=
  fun k t t' _ _ _ _ => R.le_trans (R.le_of_eqv (R.eqv_trans (R.abs_respects (RE.eqv []
    (e1 := .add (.add (.add (.const p) (.neg (.const t'))) (.neg (.add (.const p) (.neg (.const t)))))
      (.neg (.mul (.const (-1)) (.add (.const t') (.neg (.const t))))))
    (e2 := .const 0) fun v => by qringc)) (R.abs_of_nonneg (R.le_refl _))))
    (R.mul_nonneg (R.ofQ_le (invSucc_nonneg k)) (R.abs_nonneg _))

theorem abs1_le (c : Nat) : R.Le (R.abs (R.ofQ 1)) (R.ofQ (mq (c + 1))) :=
  R.le_trans (R.abs_ofQ_le (by decide : Q.Le (Q.abs 1) (mq 1))) (R.ofQ_le (mq_le_mq_q (by omega)))

theorem absm1_le (c : Nat) : R.Le (R.abs (R.ofQ (-1))) (R.ofQ (mq (c + 1))) :=
  R.le_trans (R.abs_ofQ_le (by decide : Q.Le (Q.abs (-1)) (mq 1))) (R.ofQ_le (mq_le_mq_q (by omega)))

set_option maxHeartbeats 2000000 in
/-- **`((x − p)(log(x − p) − 1))′ = log(x − p)`** at the rational points of `[a, b]`, `a ≥ p + 1/(c+1)`, `b ≤ p + N`. -/
theorem lnR_derivIQ (c N : Nat) (hN : 1 ≤ N) {p a b : Q} (ha : Q.Le (invSucc c) (a + -p)) (hb : Q.Le (b + -p) (mq N)) :
    ∃ ω, R.HasDerivIQ (FlnR c p) (lnR c p) a b ω := by
  have hlo : ∀ t : Q, Q.Le a t → Q.Le t b → R.Le (R.ofQ (invSucc c)) (R.ofQ t + -R.ofQ p) := fun t h1 _ =>
    R.le_of_le_of_eqv (R.ofQ_le (Q.le_trans ha (Q.add_le_add h1 (Q.le_refl _)))) (R.eqv_symm (qsubR t p))
  have hhi : ∀ t : Q, Q.Le a t → Q.Le t b → R.Le (R.abs (R.ofQ t + -R.ofQ p)) (R.ofQ (mq N)) := fun t h1 h2 =>
    R.le_of_eqv_of_le (R.abs_of_nonneg (R.le_trans (R.ofQ_le (invSucc_nonneg c)) (hlo t h1 h2)))
      (R.le_of_eqv_of_le (qsubR t p) (R.ofQ_le (Q.le_trans (Q.add_le_add h2 (Q.le_refl _)) hb)))
  obtain ⟨ωF, hF⟩ := R.logm1_hasDeriv c N
  have hC := R.HasDerivIQ.comp_pos (B := c + 1) hF (R.hasDerivIQ_subR p a b)
    (fun _ _ e => R.add_respects (R.logC_respects c e) (R.eqv_refl _)) hlo hhi (fun y _ => R.invC_bound c y)
    (fun _ _ _ => abs1_le c) hN
  have hu : ∀ t : Q, Q.Le a t → Q.Le t b → R.Le (R.abs (R.invC c (R.ofQ t + -R.ofQ p) * R.ofQ 1)) (R.ofQ (mq (c + 1))) :=
    fun t _ _ => R.le_of_eqv_of_le (R.abs_respects (RE.eqv [R.invC c (R.ofQ t + -R.ofQ p)] (e1 := .mul (.var 0) (.const 1))
      (e2 := .var 0) fun v => by qringc)) (R.invC_bound c _)
  have hP := R.HasDerivIQ.lin_mul (c := p) hC hhi hu
  refine ⟨_, hP.congr_fn fun t h1 h2 => ?_⟩
  have e1 := R.mul_invC (hlo t h1 h2)
  exact R.eqv_trans (RE.eqv [R.logC c (R.ofQ t + -R.ofQ p), (R.ofQ t + -R.ofQ p) * R.invC c (R.ofQ t + -R.ofQ p),
      R.invC c (R.ofQ t + -R.ofQ p), R.ofQ t]
    (e1 := .add (.add (.var 0) (.neg (.const 1))) (.mul (.add (.var 3) (.neg (.const p))) (.mul (.var 2) (.const 1))))
    (e2 := .add (.add (.var 0) (.neg (.const 1))) (.mul (.add (.var 3) (.neg (.const p))) (.var 2)))
    fun v => by qringc) (R.eqv_trans (R.add_respects (R.eqv_refl _) e1) (RE.eqv [R.logC c (R.ofQ t + -R.ofQ p)]
      (e1 := .add (.add (.var 0) (.neg (.const 1))) (.const 1)) (e2 := .var 0) fun v => by qringc))

set_option maxHeartbeats 2000000 in
/-- **`((x − p)(log(p − x) − 1))′ = log(p − x)`** at the rational points of `[a, b]`, `b ≤ p − 1/(c+1)`, `a ≥ p − N`. -/
theorem lnL_derivIQ (c N : Nat) (hN : 1 ≤ N) {p a b : Q} (hb : Q.Le (invSucc c) (p + -b)) (ha : Q.Le (p + -a) (mq N)) :
    ∃ ω, R.HasDerivIQ (FlnL c p) (lnL c p) a b ω := by
  have hlo : ∀ t : Q, Q.Le a t → Q.Le t b → R.Le (R.ofQ (invSucc c)) (R.ofQ p + -R.ofQ t) := fun t _ h2 =>
    R.le_of_le_of_eqv (R.ofQ_le (Q.le_trans hb (Q.add_le_add (Q.le_refl _) (Q.neg_le_neg' h2)))) (R.eqv_symm (qsubR p t))
  have hhiK : ∀ t : Q, Q.Le a t → Q.Le t b → R.Le (R.abs (R.ofQ p + -R.ofQ t)) (R.ofQ (mq N)) := fun t h1 h2 =>
    R.le_of_eqv_of_le (R.abs_of_nonneg (R.le_trans (R.ofQ_le (invSucc_nonneg c)) (hlo t h1 h2)))
      (R.le_of_eqv_of_le (qsubR p t) (R.ofQ_le (Q.le_trans (Q.add_le_add (Q.le_refl _) (Q.neg_le_neg' h1)) ha)))
  have hhi : ∀ t : Q, Q.Le a t → Q.Le t b → R.Le (R.abs (R.ofQ t + -R.ofQ p)) (R.ofQ (mq N)) := fun t h1 h2 =>
    R.le_of_eqv_of_le (R.eqv_trans (R.abs_respects (RE.eqv [] (e1 := .add (.const t) (.neg (.const p)))
      (e2 := .neg (.add (.const p) (.neg (.const t)))) fun v => by qringc)) (R.abs_neg_eqv _)) (hhiK t h1 h2)
  obtain ⟨ωF, hF⟩ := R.logm1_hasDeriv c N
  have hC := R.HasDerivIQ.comp_pos (B := c + 1) hF (R.hasDerivIQ_subL p a b)
    (fun _ _ e => R.add_respects (R.logC_respects c e) (R.eqv_refl _)) hlo hhiK (fun y _ => R.invC_bound c y)
    (fun _ _ _ => absm1_le c) hN
  have hu : ∀ t : Q, Q.Le a t → Q.Le t b → R.Le (R.abs (R.invC c (R.ofQ p + -R.ofQ t) * R.ofQ (-1))) (R.ofQ (mq (c + 1))) :=
    fun t _ _ => R.le_of_eqv_of_le (R.eqv_trans (R.abs_respects (RE.eqv [R.invC c (R.ofQ p + -R.ofQ t)]
      (e1 := .mul (.var 0) (.const (-1))) (e2 := .neg (.var 0)) fun v => by qringc)) (R.abs_neg_eqv _)) (R.invC_bound c _)
  have hP := R.HasDerivIQ.lin_mul (c := p) hC hhi hu
  refine ⟨_, hP.congr_fn fun t h1 h2 => ?_⟩
  have e1 := R.mul_invC (hlo t h1 h2)
  exact R.eqv_trans (RE.eqv [R.logC c (R.ofQ p + -R.ofQ t), (R.ofQ p + -R.ofQ t) * R.invC c (R.ofQ p + -R.ofQ t),
      R.invC c (R.ofQ p + -R.ofQ t), R.ofQ t]
    (e1 := .add (.add (.var 0) (.neg (.const 1))) (.mul (.add (.var 3) (.neg (.const p))) (.mul (.var 2) (.const (-1)))))
    (e2 := .add (.add (.var 0) (.neg (.const 1))) (.mul (.add (.const p) (.neg (.var 3))) (.var 2)))
    fun v => by qringc) (R.eqv_trans (R.add_respects (R.eqv_refl _) e1) (RE.eqv [R.logC c (R.ofQ p + -R.ofQ t)]
      (e1 := .add (.add (.var 0) (.neg (.const 1))) (.const 1)) (e2 := .var 0) fun v => by qringc))

/-! ## `y(log y − 1)` on `[ρ, 1]` -/

/-- **`y(log y − 1) ≥ −1`** for `1/(c+1) ≤ y ≤ 1`: `y log(1/y) ≤ 1 − y`. -/
theorem ylog_lo {c : Nat} {y : R} (hlo : R.Le (R.ofQ (invSucc c)) y) (h1 : R.Le y (R.ofQ 1)) :
    R.Le (R.ofQ (-1)) (y * (R.logC c y + -R.ofQ 1)) := by
  have hp := R.posBound_of_ge c hlo
  have h1p : R.PosBound (R.ofQ 1) := R.posBound_of_ge 0 (R.ofQ_le (by decide))
  have eL : R.Eqv (R.logC c y) (R.log y hp) := R.log_respects _ _ (R.clamp_eqv hlo)
  have hy0 : R.Le (R.ofQ 0) y := R.le_trans (R.ofQ_le (invSucc_nonneg c)) hlo
  have g := (log_gap h1p hp h1 hy0).2
  have e : R.Eqv (y * (R.logC c y + -R.ofQ 1))
      (-(y * (R.log (R.ofQ 1) h1p + -R.log y hp)) + y * R.log (R.ofQ 1) h1p + -y) :=
    R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.add_respects eL (R.eqv_refl _)))
      (RE.eqv [y, R.log y hp, R.log (R.ofQ 1) h1p] (e1 := .mul (.var 0) (.add (.var 1) (.neg (.const 1))))
        (e2 := .add (.add (.neg (.mul (.var 0) (.add (.var 2) (.neg (.var 1))))) (.mul (.var 0) (.var 2))) (.neg (.var 0)))
        fun v => by qringc)
  refine R.le_of_le_of_eqv ?_ (R.eqv_symm e)
  have k2 : R.Eqv (y * R.log (R.ofQ 1) h1p) (R.ofQ 0) :=
    R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.log_one h1p))
      (RE.eqv [y] (e1 := .mul (.var 0) (.const 0)) (e2 := .const 0) fun v => by qringc)
  refine R.le_trans ?_ (R.add_le_add (R.add_le_add (R.neg_le_neg g) (R.le_of_eqv (R.eqv_symm k2))) (R.le_refl _))
  exact R.le_of_eqv (RE.eqv [y] (e1 := .const (-1))
    (e2 := .add (.add (.neg (.add (.const 1) (.neg (.var 0)))) (.const 0)) (.neg (.var 0))) fun v => by qringc)

/-- **`y(log y − 1) ≤ 0`** for `1/(c+1) ≤ y ≤ 1`. -/
theorem ylog_hi {c : Nat} {y : R} (hlo : R.Le (R.ofQ (invSucc c)) y) (h1 : R.Le y (R.ofQ 1)) :
    R.Le (y * (R.logC c y + -R.ofQ 1)) (R.ofQ 0) := by
  have hp := R.posBound_of_ge c hlo
  have h1p : R.PosBound (R.ofQ 1) := R.posBound_of_ge 0 (R.ofQ_le (by decide))
  have eL : R.Eqv (R.logC c y) (R.log y hp) := R.log_respects _ _ (R.clamp_eqv hlo)
  have hy0 : R.Le (R.ofQ 0) y := R.le_trans (R.ofQ_le (invSucc_nonneg c)) hlo
  have hL : R.Le (R.logC c y + -R.ofQ 1) (R.ofQ 0) :=
    R.le_trans (R.add_le_add (R.le_of_eqv_of_le eL (R.le_trans (R.log_mono h1p hp h1) (R.le_of_eqv (R.log_one h1p))))
      (R.le_refl _)) (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.const 0) (.neg (.const 1))) (e2 := .const (-1))
        fun _ => by simp only [RE.ev]; decide)) (R.ofQ_le (by decide)))
  exact R.le_trans (R.mul_le_mul_left' hy0 hL) (R.le_of_eqv (RE.eqv [y] (e1 := .mul (.var 0) (.const 0))
    (e2 := .const 0) fun v => by qringc))

/-! ## The integral over a piece where the argument stays in `[1/(c+1), 1]` -/

theorem lnR_respects (c : Nat) (p : Q) : ∀ x y, R.Eqv x y → R.Eqv (lnR c p x) (lnR c p y) :=
  fun _ _ e => R.logC_respects c (R.add_respects e (R.eqv_refl _))

theorem lnL_respects (c : Nat) (p : Q) : ∀ x y, R.Eqv x y → R.Eqv (lnL c p x) (lnL c p y) :=
  fun _ _ e => R.logC_respects c (R.add_respects (R.eqv_refl _) (R.neg_respects e))

theorem FlnR_respects (c : Nat) (p : Q) : ∀ x y, R.Eqv x y → R.Eqv (FlnR c p x) (FlnR c p y) :=
  fun _ _ e => R.mul_respects (R.add_respects e (R.eqv_refl _))
    (R.add_respects (R.logC_respects c (R.add_respects e (R.eqv_refl _))) (R.eqv_refl _))

theorem FlnL_respects (c : Nat) (p : Q) : ∀ x y, R.Eqv x y → R.Eqv (FlnL c p x) (FlnL c p y) :=
  fun _ _ e => R.mul_respects (R.add_respects e (R.eqv_refl _))
    (R.add_respects (R.logC_respects c (R.add_respects (R.eqv_refl _) (R.neg_respects e))) (R.eqv_refl _))

theorem q1n : (1 : Q).num = 1 := rfl
theorem q1d : (1 : Q).den = 1 := rfl

macro "lqs" : tactic => `(tactic| first | qringc | (simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den,
  neg_num, neg_den, mul_num, mul_den, Int.natCast_mul] <;> (try push_cast) <;> first | done | iring | decide))

theorem qlt_congr {a b a' b' : Q} (h : Q.Lt a b) (ea : Q.Eqv a a') (eb : Q.Eqv b b') : Q.Lt a' b' :=
  Q.lt_of_le_of_lt (Q.le_of_eqv (Q.eqv_symm ea)) (Q.lt_of_lt_of_le h (Q.le_of_eqv eb))

/-- **`∫ₐᵇ log(x − p) ≥ −1`** when `1/(c+1) ≤ a − p` and `b − p ≤ 1`. -/
theorem intR_core {c M : Nat} {p a b : Q} {ω : Nat → Nat} (hU : R.UCOn (lnR c p) M ω) (hab : Q.Le a b)
    (ha : Q.Le (Q.abs a) (mq M)) (hb : Q.Le (Q.abs b) (mq M))
    (hap : Q.Le (invSucc c) (a + -p)) (hbp : Q.Le (b + -p) 1) :
    R.Le (R.ofQ (-1)) (R.integral hU ha hb) := by
  obtain ⟨ωF, hF⟩ := lnR_derivIQ c 1 (Nat.le_refl 1) hap (Q.le_trans hbp (by decide))
  have eI := R.integral_eq_of_derivI hU hab hF (FlnR_respects c p) ha hb
  have hya : R.Le (R.ofQ (invSucc c)) (R.ofQ a + -R.ofQ p) := R.le_of_le_of_eqv (R.ofQ_le hap) (R.eqv_symm (qsubR a p))
  have hyb : R.Le (R.ofQ (invSucc c)) (R.ofQ b + -R.ofQ p) :=
    R.le_of_le_of_eqv (R.ofQ_le (Q.le_trans hap (Q.add_le_add hab (Q.le_refl _)))) (R.eqv_symm (qsubR b p))
  have hya1 : R.Le (R.ofQ a + -R.ofQ p) (R.ofQ 1) :=
    R.le_of_eqv_of_le (qsubR a p) (R.ofQ_le (Q.le_trans (Q.add_le_add hab (Q.le_refl _)) hbp))
  have hyb1 : R.Le (R.ofQ b + -R.ofQ p) (R.ofQ 1) := R.le_of_eqv_of_le (qsubR b p) (R.ofQ_le hbp)
  refine R.le_of_le_of_eqv ?_ (R.eqv_symm eI)
  refine R.le_trans ?_ (R.add_le_add (ylog_lo hyb hyb1) (R.neg_le_neg (ylog_hi hya hya1)))
  exact R.le_of_eqv (RE.eqv [] (e1 := .const (-1)) (e2 := .add (.const (-1)) (.neg (.const 0))) fun _ => by simp only [RE.ev]; decide)

/-- **`∫ₐᵇ log(p − x) ≥ −1`** when `1/(c+1) ≤ p − b` and `p − a ≤ 1`. -/
theorem intL_core {c M : Nat} {p a b : Q} {ω : Nat → Nat} (hU : R.UCOn (lnL c p) M ω) (hab : Q.Le a b)
    (ha : Q.Le (Q.abs a) (mq M)) (hb : Q.Le (Q.abs b) (mq M))
    (hbp : Q.Le (invSucc c) (p + -b)) (hap : Q.Le (p + -a) 1) :
    R.Le (R.ofQ (-1)) (R.integral hU ha hb) := by
  obtain ⟨ωF, hF⟩ := lnL_derivIQ c 1 (Nat.le_refl 1) hbp (Q.le_trans hap (by decide))
  have eI := R.integral_eq_of_derivI hU hab hF (FlnL_respects c p) ha hb
  have hzb : R.Le (R.ofQ (invSucc c)) (R.ofQ p + -R.ofQ b) := R.le_of_le_of_eqv (R.ofQ_le hbp) (R.eqv_symm (qsubR p b))
  have hza : R.Le (R.ofQ (invSucc c)) (R.ofQ p + -R.ofQ a) :=
    R.le_of_le_of_eqv (R.ofQ_le (Q.le_trans hbp (Q.add_le_add (Q.le_refl _) (Q.neg_le_neg' hab)))) (R.eqv_symm (qsubR p a))
  have hzb1 : R.Le (R.ofQ p + -R.ofQ b) (R.ofQ 1) :=
    R.le_of_eqv_of_le (qsubR p b) (R.ofQ_le (Q.le_trans (Q.add_le_add (Q.le_refl _) (Q.neg_le_neg' hab)) hap))
  have hza1 : R.Le (R.ofQ p + -R.ofQ a) (R.ofQ 1) := R.le_of_eqv_of_le (qsubR p a) (R.ofQ_le hap)
  have e : R.Eqv (FlnL c p (R.ofQ b) + -FlnL c p (R.ofQ a))
      ((R.ofQ p + -R.ofQ a) * (R.logC c (R.ofQ p + -R.ofQ a) + -R.ofQ 1) +
        -((R.ofQ p + -R.ofQ b) * (R.logC c (R.ofQ p + -R.ofQ b) + -R.ofQ 1))) :=
    RE.eqv [R.logC c (R.ofQ p + -R.ofQ a), R.logC c (R.ofQ p + -R.ofQ b)]
      (e1 := .add (.mul (.add (.const b) (.neg (.const p))) (.add (.var 1) (.neg (.const 1))))
        (.neg (.mul (.add (.const a) (.neg (.const p))) (.add (.var 0) (.neg (.const 1))))))
      (e2 := .add (.mul (.add (.const p) (.neg (.const a))) (.add (.var 0) (.neg (.const 1))))
        (.neg (.mul (.add (.const p) (.neg (.const b))) (.add (.var 1) (.neg (.const 1)))))) fun v => by qringc
  refine R.le_of_le_of_eqv ?_ (R.eqv_symm (R.eqv_trans eI e))
  refine R.le_trans ?_ (R.add_le_add (ylog_lo hza hza1) (R.neg_le_neg (ylog_hi hzb hzb1)))
  exact R.le_of_eqv (RE.eqv [] (e1 := .const (-1)) (e2 := .add (.const (-1)) (.neg (.const 0))) fun _ => by simp only [RE.ev]; decide)

/-! ## Any length: the part where the argument exceeds `1` is nonnegative -/

theorem logC_nonneg {c : Nat} {y : R} (h : R.Le (R.ofQ 1) y) : R.Le (R.ofQ 0) (R.logC c y) := by
  have hlo : R.Le (R.ofQ (invSucc c)) y := R.le_trans (R.ofQ_le (invSucc_le_one c)) h
  have h1p : R.PosBound (R.ofQ 1) := R.posBound_of_ge 0 (R.ofQ_le (by decide))
  have hp := R.posBound_of_ge c hlo
  exact R.le_trans (R.le_of_eqv (R.eqv_symm (R.log_one h1p))) (R.le_of_le_of_eqv (R.log_mono hp h1p h)
    (R.eqv_symm (R.log_respects _ _ (R.clamp_eqv hlo))))

theorem int_nonneg_of {f : R → R} {M : Nat} {ω : Nat → Nat} (hU : R.UCOn f M ω) {a b : Q} (hab : Q.Le a b)
    (ha : Q.Le (Q.abs a) (mq M)) (hb : Q.Le (Q.abs b) (mq M)) (h : ∀ t : Q, Q.Le a t → Q.Le t b → R.Le (R.ofQ 0) (f (R.ofQ t))) :
    R.Le (R.ofQ 0) (R.integral hU ha hb) :=
  R.le_trans (R.le_of_eqv (R.eqv_symm (R.eqv_trans (R.integral_constR (R.ofQ 0) hab ha hb)
    (RE.eqv [] (e1 := .mul (.const 0) (.add (.const b) (.neg (.const a)))) (e2 := .const 0) fun v => by qringc))))
    (R.integral_mono' (R.ucOn_constR (R.ofQ 0) M) hU ha hb hab h)

theorem q_eqv_sub_add (a p : Q) : Q.Eqv a (a + -p + p) := by
  unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den]; push_cast; iring

/-- `a − p < d ⇒ a < p + d`. -/
theorem q_lt_add {a p d : Q} (h : Q.Lt (a + -p) d) : Q.Lt a (p + d) :=
  Q.lt_of_le_of_lt (Q.le_of_eqv (q_eqv_sub_add a p)) (Q.lt_of_lt_of_le (Q.add_lt_add_of_lt_of_le h (Q.le_refl p))
    (Q.le_of_eqv (by unfold Q.Eqv; simp only [add_num, add_den]; push_cast; iring)))

/-- `d < b − p ⇒ p + d < b`. -/
theorem q_add_lt {b p d : Q} (h : Q.Lt d (b + -p)) : Q.Lt (p + d) b :=
  Q.lt_of_le_of_lt (Q.le_of_eqv (by unfold Q.Eqv; simp only [add_num, add_den]; push_cast; iring))
    (Q.lt_of_lt_of_le (Q.add_lt_add_of_lt_of_le h (Q.le_refl p)) (Q.le_of_eqv (Q.eqv_symm (q_eqv_sub_add b p))))

theorem q_pd_sub (p d : Q) : Q.Eqv (p + d + -p) d := by
  unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den]; push_cast; iring

theorem q_p_sub_pd (p d : Q) : Q.Eqv (p + -(p + -d)) d := by
  unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den]; push_cast; iring

/-- **`∫ₐᵇ log(x − p) ≥ −1`** whenever `a − p ≥ 1/(c+1)`, for any `b ≥ a`. -/
theorem int_lnR_ge {c M : Nat} {p a b : Q} {ω : Nat → Nat} (hU : R.UCOn (lnR c p) M ω) (hab : Q.Le a b)
    (ha : Q.Le (Q.abs a) (mq M)) (hb : Q.Le (Q.abs b) (mq M)) (hap : Q.Le (invSucc c) (a + -p)) :
    R.Le (R.ofQ (-1)) (R.integral hU ha hb) := by
  have pos : ∀ {a' b' : Q} (ha' : Q.Le (Q.abs a') (mq M)) (hb' : Q.Le (Q.abs b') (mq M)), Q.Le a' b' →
      Q.Le 1 (a' + -p) → R.Le (R.ofQ 0) (R.integral hU ha' hb') := fun ha' hb' hab' h1 =>
    int_nonneg_of hU hab' ha' hb' fun t h1t _ => logC_nonneg (R.le_of_le_of_eqv (R.ofQ_le (Q.le_trans h1
      (Q.add_le_add h1t (Q.le_refl _)))) (R.eqv_symm (qsubR t p)))
  by_cases h1 : Q.Le (b + -p) 1
  · exact intR_core hU hab ha hb hap h1
  by_cases h2 : Q.Le 1 (a + -p)
  · exact R.le_trans (R.ofQ_le (by decide)) (pos ha hb hab h2)
  have hm1 : Q.Lt a (p + 1) := q_lt_add (Q.lt_of_not_le h2)
  have hm2 : Q.Lt (p + 1) b := q_add_lt (Q.lt_of_not_le h1)
  have hmM := abs_between (Q.le_of_lt hm1) (Q.le_of_lt hm2) ha hb
  refine R.le_of_le_of_eqv ?_ (R.eqv_symm (R.integral_add hU (lnR_respects c p) ha hmM hb hm1 hm2))
  refine R.le_trans ?_ (R.add_le_add (intR_core hU (Q.le_of_lt hm1) ha hmM hap (Q.le_of_eqv (q_pd_sub p 1)))
    (pos hmM hb (Q.le_of_lt hm2) (Q.le_of_eqv (Q.eqv_symm (q_pd_sub p 1)))))
  exact R.le_of_eqv (RE.eqv [] (e1 := .const (-1)) (e2 := .add (.const (-1)) (.const 0)) fun _ => by simp only [RE.ev]; decide)

/-- **`∫ₐᵇ log(p − x) ≥ −1`** whenever `p − b ≥ 1/(c+1)`, for any `a ≤ b`. -/
theorem int_lnL_ge {c M : Nat} {p a b : Q} {ω : Nat → Nat} (hU : R.UCOn (lnL c p) M ω) (hab : Q.Le a b)
    (ha : Q.Le (Q.abs a) (mq M)) (hb : Q.Le (Q.abs b) (mq M)) (hbp : Q.Le (invSucc c) (p + -b)) :
    R.Le (R.ofQ (-1)) (R.integral hU ha hb) := by
  have pos : ∀ {a' b' : Q} (ha' : Q.Le (Q.abs a') (mq M)) (hb' : Q.Le (Q.abs b') (mq M)), Q.Le a' b' →
      Q.Le 1 (p + -b') → R.Le (R.ofQ 0) (R.integral hU ha' hb') := fun ha' hb' hab' h1 =>
    int_nonneg_of hU hab' ha' hb' fun t _ h2t => logC_nonneg (R.le_of_le_of_eqv (R.ofQ_le (Q.le_trans h1
      (Q.add_le_add (Q.le_refl _) (Q.neg_le_neg' h2t)))) (R.eqv_symm (qsubR p t)))
  by_cases h1 : Q.Le (p + -a) 1
  · exact intL_core hU hab ha hb hbp h1
  by_cases h2 : Q.Le 1 (p + -b)
  · exact R.le_trans (R.ofQ_le (by decide)) (pos ha hb hab h2)
  -- split at `m = p − 1`
  have hm1 : Q.Lt a (p + -1) := qlt_congr (Q.add_lt_add_of_lt_of_le (Q.lt_of_not_le h1) (Q.le_refl (a + -1)))
    (by unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, q1n, q1d]; push_cast; iring)
    (by unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, q1n, q1d]; push_cast; iring)
  have hm2 : Q.Lt (p + -1) b := qlt_congr (Q.add_lt_add_of_lt_of_le (Q.lt_of_not_le h2) (Q.le_refl (b + -1)))
    (by unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, q1n, q1d]; push_cast; iring)
    (by unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, q1n, q1d]; push_cast; iring)
  have hmM := abs_between (Q.le_of_lt hm1) (Q.le_of_lt hm2) ha hb
  refine R.le_of_le_of_eqv ?_ (R.eqv_symm (R.integral_add hU (lnL_respects c p) ha hmM hb hm1 hm2))
  refine R.le_trans ?_ (R.add_le_add (pos ha hmM (Q.le_of_lt hm1) (Q.le_of_eqv (Q.eqv_symm (q_p_sub_pd p 1))))
    (intL_core hU (Q.le_of_lt hm2) hmM hb hbp (Q.le_of_eqv (q_p_sub_pd p 1))))
  exact R.le_of_eqv (RE.eqv [] (e1 := .const (-1)) (e2 := .add (.const 0) (.const (-1))) fun _ => by simp only [RE.ev]; decide)

/-! ## `log(|x − q| + ρ)` -/

/-- `log(|x − q| + ρ)`, clamped. -/
abbrev lnAbs (c : Nat) (q ρ : Q) (x : R) : R := R.logC c (R.abs (x + -R.ofQ q) + R.ofQ ρ)

theorem lnAbs_respects (c : Nat) (q ρ : Q) : ∀ x y, R.Eqv x y → R.Eqv (lnAbs c q ρ x) (lnAbs c q ρ y) :=
  fun _ _ e => R.logC_respects c (R.add_respects (R.abs_respects (R.add_respects e (R.eqv_refl _))) (R.eqv_refl _))

theorem sub_bd {x : R} {p : Q} {M : Nat} (hx : R.Le (R.abs x) (R.ofQ (mq M))) (hp : Q.Le (Q.abs p) (mq (M + 1))) :
    R.Le (R.abs (x + -R.ofQ p)) (R.ofQ (mq (2 * M + 1))) :=
  R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add hx (R.le_of_eqv_of_le (R.abs_neg_eqv _) (R.abs_ofQ_le hp)))
    (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (mq M)) (.const (mq (M + 1)))) (e2 := .const (mq (2 * M + 1))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mq, ofInt]; push_cast; iring)))

theorem sub_bd' {x : R} {p : Q} {M : Nat} (hx : R.Le (R.abs x) (R.ofQ (mq M))) (hp : Q.Le (Q.abs p) (mq (M + 1))) :
    R.Le (R.abs (R.ofQ p + -x)) (R.ofQ (mq (2 * M + 1))) :=
  R.le_of_eqv_of_le (R.eqv_trans (R.abs_respects (RE.eqv [x] (e1 := .add (.const p) (.neg (.var 0)))
    (e2 := .neg (.add (.var 0) (.neg (.const p)))) fun v => by qringc)) (R.abs_neg_eqv _)) (sub_bd hx hp)

theorem lip_subR (p : Q) (x y : R) : R.Le (R.abs ((x + -R.ofQ p) + -(y + -R.ofQ p))) (R.abs (x + -y)) :=
  R.le_of_eqv (R.abs_respects (RE.eqv [x, y] (e1 := .add (.add (.var 0) (.neg (.const p))) (.neg (.add (.var 1) (.neg (.const p)))))
    (e2 := .add (.var 0) (.neg (.var 1))) fun v => by qringc))

theorem lip_subL (p : Q) (x y : R) : R.Le (R.abs ((R.ofQ p + -x) + -(R.ofQ p + -y))) (R.abs (x + -y)) :=
  R.le_of_eqv (R.eqv_trans (R.abs_respects (RE.eqv [x, y] (e1 := .add (.add (.const p) (.neg (.var 0))) (.neg (.add (.const p) (.neg (.var 1)))))
    (e2 := .neg (.add (.var 0) (.neg (.var 1)))) fun v => by qringc)) (R.abs_neg_eqv _))

/-- `|q + s| ≤ M + 1` for `|q| ≤ M`, `|s| ≤ 1`. -/
theorem q_shift_bd {q s : Q} {M : Nat} (hq : Q.Le (Q.abs q) (mq M)) (hs : Q.Le (Q.abs s) 1) :
    Q.Le (Q.abs (q + s)) (mq (M + 1)) :=
  R.ofQ_le_reflect (R.le_trans (R.le_of_eqv (R.eqv_symm (R.abs_ofQ_eqv _))) (R.le_of_eqv_of_le
    (R.abs_respects (R.eqv_symm R.ofQ_add)) (R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add (R.abs_ofQ_le hq)
      (R.abs_ofQ_le hs)) (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (mq M)) (.const 1)) (e2 := .const (mq (M + 1)))
        fun v => by simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mq, ofInt, q1n, q1d]; push_cast; iring))))))

theorem q_abs_le_one {s : Q} (h0 : Q.Le (-1) s) (h1 : Q.Le s 1) : Q.Le (Q.abs s) 1 :=
  R.ofQ_le_reflect (R.le_trans (R.le_of_eqv (R.eqv_symm (R.abs_ofQ_eqv _))) (R.abs_le_of_both (R.ofQ_le h1)
    (R.le_trans (R.neg_le_neg (R.ofQ_le h0)) (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const (-1))) (e2 := .const 1)
      fun _ => by simp only [RE.ev]; decide)))))

/-- **Right of `q`**: `∫ₐᵇ log(|x − q| + ρ) ≥ −1` for `q ≤ a`. -/
theorem int_lnAbs_right {c M : Nat} {q ρ a b : Q} {ω : Nat → Nat} (hU : R.UCOn (lnAbs c q ρ) M ω) (hab : Q.Le a b)
    (ha : Q.Le (Q.abs a) (mq M)) (hb : Q.Le (Q.abs b) (mq M)) (hq : Q.Le (Q.abs q) (mq M))
    (hρ : Q.Le (invSucc c) ρ) (hρ1 : Q.Le ρ 1) (hqa : Q.Le q a) :
    R.Le (R.ofQ (-1)) (R.integral hU ha hb) := by
  have hρ0 : Q.Le 0 ρ := Q.le_trans (invSucc_nonneg c) hρ
  have hp := q_shift_bd (s := -ρ) hq (q_abs_le_one (Q.neg_le_neg' hρ1)
    (Q.le_trans (Q.neg_le_neg' hρ0) (by decide)))
  have hUR := R.ucOn_logC_comp (K := fun x => x + -R.ofQ (q + -ρ)) c M (2 * M + 1) (lip_subR _) (fun x hx => sub_bd hx hp)
  have h0a : R.Le (R.ofQ 0) (R.ofQ a + -R.ofQ q) := R.le_of_le_of_eqv (R.ofQ_le (Q.sub_nonneg' hqa)) (R.eqv_symm (qsubR a q))
  have hap : Q.Le (invSucc c) (a + -(q + -ρ)) :=
    R.ofQ_le_reflect (R.le_trans (R.ofQ_le hρ) (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const ρ)
      (e2 := .add (.const 0) (.const ρ)) fun v => by lqs)) (R.le_trans (R.add_le_add h0a (R.le_refl _))
        (R.le_of_eqv (RE.eqv [] (e1 := .add (.add (.const a) (.neg (.const q))) (.const ρ)) (e2 := .const (a + -(q + -ρ)))
          fun v => by lqs)))))
  have e : ∀ t : Q, Q.Le a t → Q.Le t b → R.Eqv (lnR c (q + -ρ) (R.ofQ t)) (lnAbs c q ρ (R.ofQ t)) := fun t h1 _ => by
    have h0 : R.Le (R.ofQ 0) (R.ofQ t + -R.ofQ q) := R.le_of_le_of_eqv (R.ofQ_le (Q.sub_nonneg' (Q.le_trans hqa h1)))
      (R.eqv_symm (qsubR t q))
    exact R.logC_respects c (R.eqv_trans (RE.eqv [] (e1 := .add (.const t) (.neg (.const (q + -ρ))))
      (e2 := .add (.add (.const t) (.neg (.const q))) (.const ρ)) fun v => by lqs)
      (R.add_respects (R.eqv_symm (R.abs_of_nonneg h0)) (R.eqv_refl _)))
  have eI : R.Eqv (R.integral hU ha hb) (R.integral hUR ha hb) :=
    R.integral_unique (R.integral_spec hU ha hb) (R.IsIntegralOn_congr_on hab e (R.integral_spec hUR ha hb))
  exact R.le_of_le_of_eqv (int_lnR_ge hUR hab ha hb hap) (R.eqv_symm eI)

/-- **Left of `q`**: `∫ₐᵇ log(|x − q| + ρ) ≥ −1` for `b ≤ q`. -/
theorem int_lnAbs_left {c M : Nat} {q ρ a b : Q} {ω : Nat → Nat} (hU : R.UCOn (lnAbs c q ρ) M ω) (hab : Q.Le a b)
    (ha : Q.Le (Q.abs a) (mq M)) (hb : Q.Le (Q.abs b) (mq M)) (hq : Q.Le (Q.abs q) (mq M))
    (hρ : Q.Le (invSucc c) ρ) (hρ1 : Q.Le ρ 1) (hbq : Q.Le b q) :
    R.Le (R.ofQ (-1)) (R.integral hU ha hb) := by
  have hρ0 : Q.Le 0 ρ := Q.le_trans (invSucc_nonneg c) hρ
  have hp := q_shift_bd (s := ρ) hq (q_abs_le_one (Q.le_trans (by decide) hρ0) hρ1)
  have hUL := R.ucOn_logC_comp (K := fun x => R.ofQ (q + ρ) + -x) c M (2 * M + 1) (lip_subL _) (fun x hx => sub_bd' hx hp)
  have h0b : R.Le (R.ofQ 0) (R.ofQ q + -R.ofQ b) := R.le_of_le_of_eqv (R.ofQ_le (Q.sub_nonneg' hbq)) (R.eqv_symm (qsubR q b))
  have hbp : Q.Le (invSucc c) (q + ρ + -b) :=
    R.ofQ_le_reflect (R.le_trans (R.ofQ_le hρ) (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const ρ)
      (e2 := .add (.const 0) (.const ρ)) fun v => by lqs)) (R.le_trans (R.add_le_add h0b (R.le_refl _))
        (R.le_of_eqv (RE.eqv [] (e1 := .add (.add (.const q) (.neg (.const b))) (.const ρ)) (e2 := .const (q + ρ + -b))
          fun v => by lqs)))))
  have e : ∀ t : Q, Q.Le a t → Q.Le t b → R.Eqv (lnL c (q + ρ) (R.ofQ t)) (lnAbs c q ρ (R.ofQ t)) := fun t _ h2 => by
    have h0 : R.Le (R.ofQ 0) (R.ofQ q + -R.ofQ t) := R.le_of_le_of_eqv (R.ofQ_le (Q.sub_nonneg' (Q.le_trans h2 hbq)))
      (R.eqv_symm (qsubR q t))
    have ea : R.Eqv (R.abs (R.ofQ t + -R.ofQ q)) (R.ofQ q + -R.ofQ t) :=
      R.eqv_trans (R.abs_respects (RE.eqv [] (e1 := .add (.const t) (.neg (.const q)))
        (e2 := .neg (.add (.const q) (.neg (.const t)))) fun v => by lqs)) (R.eqv_trans (R.abs_neg_eqv _) (R.abs_of_nonneg h0))
    exact R.logC_respects c (R.eqv_trans (RE.eqv [] (e1 := .add (.const (q + ρ)) (.neg (.const t)))
      (e2 := .add (.add (.const q) (.neg (.const t))) (.const ρ)) fun v => by lqs)
      (R.add_respects (R.eqv_symm ea) (R.eqv_refl _)))
  have eI : R.Eqv (R.integral hU ha hb) (R.integral hUL ha hb) :=
    R.integral_unique (R.integral_spec hU ha hb) (R.IsIntegralOn_congr_on hab e (R.integral_spec hUL ha hb))
  exact R.le_of_le_of_eqv (int_lnL_ge hUL hab ha hb hbp) (R.eqv_symm eI)

/-- **`∫ₐᵇ log(|x − q| + ρ) dx ≥ −2`** for rationals `a ≤ b`, `q` in `[−M, M]` and `1/(c+1) ≤ ρ ≤ 1`: a uniform
  bound, whatever the length of `[a, b]` and the position of `q`. -/
theorem int_lnAbs_ge {c M : Nat} {q ρ a b : Q} {ω : Nat → Nat} (hU : R.UCOn (lnAbs c q ρ) M ω) (hab : Q.Le a b)
    (ha : Q.Le (Q.abs a) (mq M)) (hb : Q.Le (Q.abs b) (mq M)) (hq : Q.Le (Q.abs q) (mq M))
    (hρ : Q.Le (invSucc c) ρ) (hρ1 : Q.Le ρ 1) :
    R.Le (R.ofQ (-2)) (R.integral hU ha hb) := by
  by_cases h1 : Q.Le q a
  · exact R.le_trans (R.ofQ_le (by decide)) (int_lnAbs_right hU hab ha hb hq hρ hρ1 h1)
  by_cases h2 : Q.Le b q
  · exact R.le_trans (R.ofQ_le (by decide)) (int_lnAbs_left hU hab ha hb hq hρ hρ1 h2)
  have hm1 : Q.Lt a q := Q.lt_of_not_le h1
  have hm2 : Q.Lt q b := Q.lt_of_not_le h2
  refine R.le_of_le_of_eqv ?_ (R.eqv_symm (R.integral_add hU (lnAbs_respects c q ρ) ha hq hb hm1 hm2))
  refine R.le_trans ?_ (R.add_le_add (int_lnAbs_left hU (Q.le_of_lt hm1) ha hq hq hρ hρ1 (Q.le_refl q))
    (int_lnAbs_right hU (Q.le_of_lt hm2) hq hb hq hρ hρ1 (Q.le_refl q)))
  exact R.le_of_eqv (RE.eqv [] (e1 := .const (-2)) (e2 := .add (.const (-1)) (.const (-1))) fun _ => by simp only [RE.ev]; decide)

end Cx

end TDLean.Constructive
