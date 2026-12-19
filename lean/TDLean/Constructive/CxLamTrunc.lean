/-
  TDLean.Constructive.CxLamTrunc -- **W1398: truncating the theta integral of `Λ(s, χ)` mod 5** (move 21, explicit
  formula, step E7c-ii-2: the first piece of the certified evaluator).

  UNCONDITIONAL. `Λ(w) = I(w) + I(½ − w)` with `I(v) = ∫₀^∞ Σ_m χ(m+1) 5^v e^{v(u − log 5) − π(m+1)²e^{u − log 5}} du`
  (`Cx.IvC`, `N = 5`). For any coefficients `|c| ≤ 1`:
  * **`Cx.hT_eq4`**: each term is `χ(m+1)·e^{vu⁺ − π(m+1)²e^{u⁺}/5}` (`Cx.thL`): the factor `5^v` absorbs the shift,
    with `e^{−log 5} = 1/5` (`Cx.exp_neg_l4`); so the theta terms have the shape `e^{vx − Ceˣ}` of the `ξ` pipeline,
    with `C = π(m+1)²/5`;
  * `Cx.re_thL`, `Cx.thL_term`, `Cx.thL_term2`: for `Re v ≤ 1/2`, `|term| ≤ 2e^{−A}` times decay factors from an
    exponent bound; **`Cx.tail_exp_mL`**: `y/2 − πn²eʸ/5 ≤ −28 − 2 log(i+1)` for `n = 7 + i`, `y ≥ 0`;
    **`Cx.tail_exp_uL`**: `≤ −27 − 2 log(i+1) − 2 log(m+1)` for `y ≥ 5 + i` (from `π ≥ 78/25`, `e³ ≥ 16`);
  * `Cx.IvL_far`: `|I(v) − ∫₀⁵| ≤ 16·U27`; `Cx.gL_split`: dropping the terms `m ≥ 6` costs `≤ 4·U28` pointwise;
  * **`Cx.IvL_trunc`**: `|I(v) − ∫₀⁵ Σ_{m ≤ 5} χ(m+1) e^{vu − π(m+1)²eᵘ/5} du| ≤ 16·U27 + 40·U28 ≈ 6·10⁻¹¹` for every
    `Re v ≤ 1/2`, uniformly in `Im v`. On the critical line both `v = w` and `v = ½ − w` have `Re v = 1/4`.
  Numerically (floating point, not part of the proof) the truncation error is below `10⁻¹⁴`, and `Λ(¼ + it/2, χ₅)`
  changes sign near `t ≈ 6.65, 9.83, 11.96`, with values of size `10⁻⁵` near `t = 12`, so an evaluator with error
  `≈ 10⁻⁸` suffices for the first zeros. Next: the midpoint-rule certificate for `∫₀⁵ gL` (the `ξ` pipeline of
  W280–W281 and W564–W566, with these six theta terms on `[0, 5]`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxLamLine
import TDLean.Constructive.CxThetaTrunc
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- push_cast-free copy (core `push_cast` loops here). -/
local macro "qrh2N" : tactic =>
  `(tactic| (simp only [RE.ev]; unfold Q.Eqv; (try unfold invSucc); simp only [add_num, add_den, neg_num,
    neg_den, mul_num, mul_den, mq, ofInt, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
    show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl,
    show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl]; first | iring | iring))


/-- `e^{−log 5} = 1/5`. -/
theorem exp_neg_l4 : R.Eqv (R.exp (-R.lnat 4)) (R.ofQ (invSucc 4)) := by
  have h1 : R.Eqv (R.exp (-R.lnat 4) * R.exp (R.lnat 4)) (R.ofQ 1) :=
    R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.eqv_trans (R.exp_respects (RE.eqv [R.lnat 4]
      (e1 := .add (.neg (.var 0)) (.var 0)) (e2 := .const 0) fun v => by qringc)) R.exp_zero)
  have h2 := R.exp_lnat 4
  generalize R.exp (-R.lnat 4) = a at h1 ⊢
  generalize R.exp (R.lnat 4) = b at h1 h2
  refine R.eqv_trans (RE.eqv [a] (e1 := .var 0) (e2 := .mul (.mul (.var 0) (.const (mq (4 + 1)))) (.const (invSucc 4)))
    fun v => by simp only [RE.ev]; generalize v 0 = y; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, invSucc]; push_cast; iring)
    (R.eqv_trans (R.mul_respects (R.mul_respects (R.eqv_refl a) (R.eqv_symm h2)) (R.eqv_refl _))
      (R.eqv_trans (R.mul_respects h1 (R.eqv_refl _)) (RE.eqv [] (e1 := .mul (.const 1) (.const (invSucc 4)))
        (e2 := .const (invSucc 4)) fun v => by qringc)))

/-- **The `χ`-theta term in the variable `u`**: `e^{vy − π(m+1)²eʸ/5}`. -/
abbrev thL (v : Cx) (m : Nat) (y : R) : Cx :=
  exp (v * ofR y + -ofR (R.exp (R.Lm m) * R.exp y * R.ofQ (invSucc 4)))

theorem thL_alg (v L Y E : Cx) : Eqv (v * L + (v * (Y + -L) + -E)) (v * Y + -E) :=
  CE.eqv [v, L, Y, E] (e1 := .add (.mul (.var 0) (.var 1)) (.add (.mul (.var 0) (.add (.var 2) (.neg (.var 1)))) (.neg (.var 3))))
    (e2 := .add (.mul (.var 0) (.var 2)) (.neg (.var 3))) (fun v => by cering) (fun v => by cering)

theorem ofR_subE (y L : R) : Eqv (ofR (y + -L)) (ofR y + -ofR L) :=
  ⟨R.eqv_refl _, RE.eqv [] (e1 := .const 0) (e2 := .add (.const 0) (.neg (.const 0))) fun v => by simp only [RE.ev]; unfold Q.Eqv; rfl⟩

/-- **`hT` for `N = 5` is `χ(m+1)·e^{vu⁺ − π(m+1)²e^{u⁺}/5}`**: the factor `5^v` absorbs the shift `u − log 5`. -/
theorem hT_eq4 (c : Nat → Int) (v : Cx) (m : Nat) (u : R) :
    Eqv (hT c v 4 m u) (ofZ (c (m + 1)) * thL v m (R.rpos u)) := by
  have eE : R.Eqv (R.exp (R.Lm m) * R.exp (R.rpos u + -R.lnat 4)) (R.exp (R.Lm m) * R.exp (R.rpos u) * R.ofQ (invSucc 4)) :=
    R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.eqv_trans (R.exp_add _ _) (R.mul_respects (R.eqv_refl _) exp_neg_l4)))
      (RE.eqv [R.exp (R.Lm m), R.exp (R.rpos u)] (e1 := .mul (.var 0) (.mul (.var 1) (.const (invSucc 4))))
        (e2 := .mul (.mul (.var 0) (.var 1)) (.const (invSucc 4))) fun v => by qringc)
  show Eqv (exp (v * ofR (R.lnat 4)) * (ofZ (c (m + 1)) * exp (v * ofR (R.rpos u + -R.lnat 4) +
    -ofR (R.exp (R.Lm m) * R.exp (R.rpos u + -R.lnat 4))))) _
  refine eqv_trans (CE.eqv [exp (v * ofR (R.lnat 4)), ofZ (c (m + 1)),
    exp (v * ofR (R.rpos u + -R.lnat 4) + -ofR (R.exp (R.Lm m) * R.exp (R.rpos u + -R.lnat 4)))]
    (e1 := .mul (.var 0) (.mul (.var 1) (.var 2))) (e2 := .mul (.var 1) (.mul (.var 0) (.var 2)))
    (fun v => by cering) (fun v => by cering)) (mul_respects (eqv_refl _) ?_)
  refine eqv_trans (eqv_symm (exp_add _ _)) (exp_respects ?_)
  refine eqv_trans (add_respects (eqv_refl _) (add_respects (mul_respects (eqv_refl v) (ofR_subE _ _))
    (neg_respects (ofR_respects eE)))) (thL_alg _ _ _ _)

/-! ## Tail estimates -/

/-- The real exponent bound `y/2 − π(m+1)²eʸ/5`. -/
abbrev exL (m : Nat) (y : R) : R :=
  R.ofQ (invSucc 1) * y + -(R.pi * (R.ofQ (mq (m + 1)) * R.ofQ (mq (m + 1))) * R.exp y * R.ofQ (invSucc 4))

theorem re_thL {v : Cx} (hv : R.Le v.re (R.ofQ (invSucc 1))) {y : R} (hy : R.Le (R.ofQ 0) y) (m : Nat) :
    R.Le (v * ofR y + -ofR (R.exp (R.Lm m) * R.exp y * R.ofQ (invSucc 4))).re (exL m y) := by
  show R.Le (v.re * y + -(v.im * R.ofQ 0) + -(R.exp (R.Lm m) * R.exp y * R.ofQ (invSucc 4))) _
  refine R.le_trans (R.add_le_add (R.add_le_add (R.mul_le_mul_nonneg hv hy) (R.le_refl _))
    (R.le_of_eqv (R.neg_respects (R.mul_respects (R.mul_respects (R.exp_Lm m) (R.eqv_refl _)) (R.eqv_refl _))))) (R.le_of_eqv ?_)
  exact RE.eqv [y, v.im, R.pi * (R.ofQ (mq (m + 1)) * R.ofQ (mq (m + 1))) * R.exp y * R.ofQ (invSucc 4)]
    (e1 := .add (.add (.mul (.const (invSucc 1)) (.var 0)) (.neg (.mul (.var 1) (.const 0)))) (.neg (.var 2)))
    (e2 := .add (.mul (.const (invSucc 1)) (.var 0)) (.neg (.var 2))) fun v => by qringc

/-- **Exponent ⇒ term** for `thL`, one or two decay factors. -/
theorem thL_term2 {v : Cx} (hv : R.Le v.re (R.ofQ (invSucc 1))) {y : R} (hy : R.Le (R.ofQ 0) y) {m i : Nat} {A U : Q}
    (hE : R.Le (exL m y) (-R.ofQ A + (-(R.ofQ 2 * R.lnat i) + -(R.ofQ 2 * R.lnat m))))
    (hU : R.Le (R.exp (-R.ofQ A)) (R.ofQ U)) :
    R.Le (norm (thL v m y)) (((R.ofQ (mq 2) * R.ofQ U) * r2 i) * r2 m) := by
  have h1 := norm_exp_le2 (v * ofR y + -ofR (R.exp (R.Lm m) * R.exp y * R.ofQ (invSucc 4)))
  have h2 : R.Le (R.exp (v * ofR y + -ofR (R.exp (R.Lm m) * R.exp y * R.ofQ (invSucc 4))).re)
      (R.exp (-R.ofQ A) * (r2 i * r2 m)) := by
    refine R.le_trans (R.exp_mono (R.le_trans (re_thL hv hy m) hE)) (R.le_of_eqv ?_)
    refine R.eqv_trans (R.exp_add _ _) (R.mul_respects (R.eqv_refl _) (R.eqv_trans (R.exp_add _ _)
      (R.mul_respects (R.exp_respects ?_) (R.exp_respects ?_))))
    · exact RE.eqv [R.lnat i] (e1 := .neg (.mul (.const 2) (.var 0)))
        (e2 := .neg (.mul (.add (.const 1) (.const (invSucc 0))) (.var 0))) fun v => by qrh2
    · exact RE.eqv [R.lnat m] (e1 := .neg (.mul (.const 2) (.var 0)))
        (e2 := .neg (.mul (.add (.const 1) (.const (invSucc 0))) (.var 0))) fun v => by qrh2
  have hr0 : R.Le (R.ofQ 0) (r2 i * r2 m) := R.mul_nonneg (R.exp_nonneg _) (R.exp_nonneg _)
  refine R.le_trans h1 (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 2))
    (R.le_trans h2 (R.mul_le_mul_nonneg hU hr0))) (R.le_of_eqv ?_))
  exact RE.eqv [r2 i, r2 m] (e1 := .mul (.const (mq 2)) (.mul (.const U) (.mul (.var 0) (.var 1))))
    (e2 := .mul (.mul (.mul (.const (mq 2)) (.const U)) (.var 0)) (.var 1)) fun v => by qrh2

theorem thL_term {v : Cx} (hv : R.Le v.re (R.ofQ (invSucc 1))) {y : R} (hy : R.Le (R.ofQ 0) y) {m i : Nat} {A U : Q}
    (hE : R.Le (exL m y) (-R.ofQ A + -(R.ofQ 2 * R.lnat i)))
    (hU : R.Le (R.exp (-R.ofQ A)) (R.ofQ U)) :
    R.Le (norm (thL v m y)) ((R.ofQ (mq 2) * R.ofQ U) * r2 i) := by
  have h1 := norm_exp_le2 (v * ofR y + -ofR (R.exp (R.Lm m) * R.exp y * R.ofQ (invSucc 4)))
  have h2 : R.Le (R.exp (v * ofR y + -ofR (R.exp (R.Lm m) * R.exp y * R.ofQ (invSucc 4))).re) (R.exp (-R.ofQ A) * r2 i) := by
    refine R.le_trans (R.exp_mono (R.le_trans (re_thL hv hy m) hE)) (R.le_of_eqv ?_)
    refine R.eqv_trans (R.exp_add _ _) (R.mul_respects (R.eqv_refl _) (R.exp_respects ?_))
    exact RE.eqv [R.lnat i] (e1 := .neg (.mul (.const 2) (.var 0)))
      (e2 := .neg (.mul (.add (.const 1) (.const (invSucc 0))) (.var 0))) fun v => by qrh2
  refine R.le_trans h1 (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 2))
    (R.le_trans h2 (R.mul_le_mul_nonneg hU (R.exp_nonneg _)))) (R.le_of_eqv ?_))
  exact RE.eqv [r2 i] (e1 := .mul (.const (mq 2)) (.mul (.const U) (.var 0)))
    (e2 := .mul (.mul (.const (mq 2)) (.const U)) (.var 0)) fun v => by qrh2

theorem q49_le (i : Nat) : Q.Le (mq 49 + mq 14 * mq i) (mq (6 + i + 1) * mq (6 + i + 1)) := by
  unfold Q.Le mq ofInt; simp only [add_num, add_den, mul_num, mul_den]; push_cast; iring_nf
  have h := Int.natCast_nonneg (i ^ 2); push_cast at h; omega

theorem q49_nonneg (i : Nat) : Q.Le 0 (mq 49 + mq 14 * mq i) := by
  unfold Q.Le mq ofInt; simp only [add_num, add_den, mul_num, mul_den, show (0 : Q).num = 0 from rfl,
    show (0 : Q).den = 1 from rfl]; push_cast; omega

theorem z0le {a : R} (h : R.Le (R.ofQ 0) a) : R.Le (-a) (R.ofQ 0) :=
  R.le_trans (R.neg_le_neg h) (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun v => by
    simp only [RE.ev]; unfold Q.Eqv; rfl))

/-- **The theta tail** `n = 7 + i`, `y ≥ 0`: `y/2 − πn²eʸ/5 ≤ −28 − 2 log(i+1)`. -/
theorem tail_exp_mL {y : R} (h0 : R.Le (R.ofQ 0) y) (i : Nat) :
    R.Le (exL (6 + i) y) (-R.ofQ (mq 28) + -(R.ofQ 2 * R.lnat i)) := by
  have hpi := pi_ge_312
  have hq0 : R.Le (R.ofQ 0) (R.ofQ (mq 49 + mq 14 * mq i)) := R.ofQ_le (q49_nonneg i)
  have hm : R.Le (R.ofQ (mq 49 + mq 14 * mq i)) (R.ofQ (mq (6 + i + 1)) * R.ofQ (mq (6 + i + 1))) :=
    R.le_trans (R.ofQ_le (q49_le i)) (R.le_of_eqv (RE.eqv [] (e1 := .const (mq (6 + i + 1) * mq (6 + i + 1)))
      (e2 := .mul (.const (mq (6 + i + 1))) (.const (mq (6 + i + 1)))) fun _ => Q.eqv_refl _))
  have he := R.one_add_le_exp h0
  have h1y : R.Le (R.ofQ 0) (R.ofQ 1 + y) := R.add_nonneg' (R.ofQ_le one_nonneg) h0
  have hpi0 : R.Le (R.ofQ 0) R.pi := R.le_trans (R.ofQ_le (by unfold Q.Le; decide)) hpi
  have hM0 := R.le_trans hq0 hm
  have h5 : R.Le (R.ofQ 0) (R.ofQ (invSucc 4)) := R.ofQ_le (invSucc_nonneg 4)
  have hP : R.Le (((R.ofQ ⟨78, 25, by decide⟩ * R.ofQ (mq 49 + mq 14 * mq i)) * (R.ofQ 1 + y)) * R.ofQ (invSucc 4))
      (R.pi * (R.ofQ (mq (6 + i + 1)) * R.ofQ (mq (6 + i + 1))) * R.exp y * R.ofQ (invSucc 4)) :=
    R.mul_le_mul_nonneg (R.le_trans (R.mul_le_mul_nonneg (R.mul_le_mul_nonneg hpi hq0) h1y) (R.le_trans (R.mul_le_mul_nonneg
      (R.mul_le_mul_left' hpi0 hm) h1y) (R.mul_le_mul_left' (R.mul_nonneg hpi0 hM0) he))) h5
  refine R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg hP)) ?_
  have hli := R.lnat_le_nat i
  have hiy : R.Le (R.ofQ 0) (R.ofQ (mq i) * y) := R.mul_nonneg (R.ofQ_le (ofInt_nonneg i)) h0
  refine R.le_trans (R.le_of_eqv (RE.eqv [y]
    (e1 := .add (.mul (.const (invSucc 1)) (.var 0)) (.neg (.mul (.mul (.mul (.const ⟨78, 25, by decide⟩)
      (.const (mq 49 + mq 14 * mq i))) (.add (.const 1) (.var 0))) (.const (invSucc 4)))))
    (e2 := .add (.add (.neg (.const (mq 28))) (.neg (.mul (.const 2) (.const (mq i)))))
      (.add (.add (.neg (.const ⟨322, 125, by decide⟩)) (.neg (.mul (.const ⟨7519, 250, by decide⟩) (.var 0))))
        (.add (.neg (.mul (.const ⟨842, 125, by decide⟩) (.const (mq i))))
          (.neg (.mul (.const ⟨1092, 125, by decide⟩) (.mul (.const (mq i)) (.var 0))))))) fun v => by
      simp only [RE.ev]; generalize v 0 = z; unfold Q.Eqv mq ofInt invSucc
      simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl]; push_cast; iring)) ?_
  have B : R.Le (-(R.ofQ 2 * R.ofQ (mq i))) (-(R.ofQ 2 * R.lnat i)) :=
    R.neg_le_neg (R.mul_le_mul_left' (R.ofQ_le (by unfold Q.Le; decide)) hli)
  have C1 := z0le (R.ofQ_le (show Q.Le 0 (⟨322, 125, by decide⟩ : Q) by unfold Q.Le; decide))
  have C2 := z0le (R.mul_nonneg (R.ofQ_le (show Q.Le 0 (⟨7519, 250, by decide⟩ : Q) by unfold Q.Le; decide)) h0)
  have C3 := z0le (R.mul_nonneg (R.ofQ_le (show Q.Le 0 (⟨842, 125, by decide⟩ : Q) by unfold Q.Le; decide)) (R.ofQ_le (ofInt_nonneg i)))
  have C4 := z0le (R.mul_nonneg (R.ofQ_le (show Q.Le 0 (⟨1092, 125, by decide⟩ : Q) by unfold Q.Le; decide)) hiy)
  refine R.le_trans (R.add_le_add (R.add_le_add (R.le_refl _) B) (R.add_le_add (R.add_le_add C1 C2) (R.add_le_add C3 C4)))
    (R.le_of_eqv ?_)
  exact RE.eqv [R.ofQ 2 * R.lnat i] (e1 := .add (.add (.neg (.const (mq 28))) (.neg (.var 0)))
    (.add (.add (.const 0) (.const 0)) (.add (.const 0) (.const 0)))) (e2 := .add (.neg (.const (mq 28))) (.neg (.var 0)))
    fun v => by qr2

/-- **The integral tail** `y ≥ 5 + i`: `y/2 − π(m+1)²eʸ/5 ≤ −27 − 2 log(i+1) − 2 log(m+1)`. -/
theorem tail_exp_uL {y : R} {i : Nat} (hy : R.Le (R.ofQ (mq (5 + i))) y) (m : Nat) :
    R.Le (exL m y) (-R.ofQ (mq 27) + (-(R.ofQ 2 * R.lnat i) + -(R.ofQ 2 * R.lnat m))) := by
  have hpi := pi_ge_312
  have hpi0 : R.Le (R.ofQ 0) R.pi := R.le_trans (R.ofQ_le (by unfold Q.Le; decide)) hpi
  have hm : R.Le (R.ofQ (1 + mq 2 * mq m)) (R.ofQ (mq (m + 1)) * R.ofQ (mq (m + 1))) :=
    R.le_trans (R.ofQ_le (q12m_le m)) (R.le_of_eqv (RE.eqv [] (e1 := .const (mq (m + 1) * mq (m + 1)))
      (e2 := .mul (.const (mq (m + 1))) (.const (mq (m + 1)))) fun _ => Q.eqv_refl _))
  have hq0 : R.Le (R.ofQ 0) (R.ofQ (1 + mq 2 * mq m)) := R.ofQ_le (q12m_nonneg m)
  have hM0 := R.le_trans hq0 hm
  have hy5 : R.Le (R.ofQ 0) (y + -R.ofQ (mq 5)) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .add (.const (mq 5)) (.neg (.const (mq 5)))) fun v => by qr2))
      (R.add_le_add (R.le_trans (R.ofQ_le (ofInt_le (Int.ofNat_le.2 (Nat.le_add_right 5 i)))) hy) (R.le_refl _))
  have hx3 : R.Le (R.ofQ 0) (y + -R.ofQ (mq 3)) :=
    R.le_trans hy5 (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.ofQ_le (by unfold Q.Le mq ofInt; decide))))
  have hex : R.Le (R.ofQ (mq 16) * (R.ofQ 1 + (y + -R.ofQ (mq 3)))) (R.exp y) := by
    have e : R.Eqv (R.exp y) (R.exp (R.ofQ (mq 3)) * R.exp (y + -R.ofQ (mq 3))) :=
      R.eqv_trans (R.exp_respects (RE.eqv [y] (e1 := .var 0) (e2 := .add (.const (mq 3)) (.add (.var 0)
        (.neg (.const (mq 3))))) fun v => by qr2)) (R.exp_add _ _)
    have h1x : R.Le (R.ofQ 0) (R.ofQ 1 + (y + -R.ofQ (mq 3))) := R.add_nonneg' (R.ofQ_le one_nonneg) hx3
    exact R.le_trans (R.mul_le_mul_nonneg e3_ge16 h1x) (R.le_trans (R.mul_le_mul_left' (R.exp_nonneg _)
      (R.one_add_le_exp hx3)) (R.le_of_eqv (R.eqv_symm e)))
  have hy0 : R.Le (R.ofQ 0) (R.ofQ (mq 16) * (R.ofQ 1 + (y + -R.ofQ (mq 3)))) :=
    R.mul_nonneg (R.ofQ_le (ofInt_nonneg 16)) (R.add_nonneg' (R.ofQ_le one_nonneg) hx3)
  have h5 : R.Le (R.ofQ 0) (R.ofQ (invSucc 4)) := R.ofQ_le (invSucc_nonneg 4)
  have hP : R.Le (((R.ofQ ⟨78, 25, by decide⟩ * R.ofQ (1 + mq 2 * mq m)) * (R.ofQ (mq 16) * (R.ofQ 1 + (y + -R.ofQ (mq 3)))))
        * R.ofQ (invSucc 4))
      (R.pi * (R.ofQ (mq (m + 1)) * R.ofQ (mq (m + 1))) * R.exp y * R.ofQ (invSucc 4)) :=
    R.mul_le_mul_nonneg (R.le_trans (R.mul_le_mul_nonneg (R.mul_le_mul_nonneg hpi hq0) hy0) (R.le_trans (R.mul_le_mul_nonneg
      (R.mul_le_mul_left' hpi0 hm) hy0) (R.mul_le_mul_left' (R.mul_nonneg hpi0 hM0) hex))) h5
  refine R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg hP)) ?_
  have hli := R.lnat_le_nat i
  have hlm := R.lnat_le_nat m
  have hmw : R.Le (R.ofQ 0) (R.ofQ (mq m) * (y + -R.ofQ (mq 5))) := R.mul_nonneg (R.ofQ_le (ofInt_nonneg m)) hy5
  have hiw : R.Le (R.ofQ (mq i)) (y + -R.ofQ (mq 5)) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (mq i)) (e2 := .add (.const (mq (5 + i))) (.neg (.const (mq 5))))
      fun v => by qr2)) (R.add_le_add hy (R.le_refl _))
  refine R.le_trans (R.le_of_eqv (RE.eqv [y]
    (e1 := .add (.mul (.const (invSucc 1)) (.var 0)) (.neg (.mul (.mul (.mul (.const ⟨78, 25, by decide⟩) (.const (1 + mq 2 * mq m)))
      (.mul (.const (mq 16)) (.add (.const 1) (.add (.var 0) (.neg (.const (mq 3))))))) (.const (invSucc 4)))))
    (e2 := .add (.add (.neg (.const (mq 27))) (.add (.neg (.mul (.const 2) (.add (.var 0) (.neg (.const (mq 5))))))
        (.neg (.mul (.const 2) (.const (mq m))))))
      (.add (.add (.neg (.const ⟨113, 250, by decide⟩))
        (.neg (.mul (.const ⟨1871, 250, by decide⟩) (.add (.var 0) (.neg (.const (mq 5)))))))
        (.add (.neg (.mul (.const ⟨7238, 125, by decide⟩) (.const (mq m))))
          (.neg (.mul (.const ⟨2496, 125, by decide⟩) (.mul (.const (mq m)) (.add (.var 0) (.neg (.const (mq 5)))))))))) fun v => by
      simp only [RE.ev]; generalize v 0 = z; unfold Q.Eqv mq ofInt invSucc
      simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl]; iring)) ?_
  have A : R.Le (-(R.ofQ 2 * (y + -R.ofQ (mq 5)))) (-(R.ofQ 2 * R.lnat i)) :=
    R.neg_le_neg (R.mul_le_mul_left' (R.ofQ_le (by unfold Q.Le; decide)) (R.le_trans hli hiw))
  have B : R.Le (-(R.ofQ 2 * R.ofQ (mq m))) (-(R.ofQ 2 * R.lnat m)) :=
    R.neg_le_neg (R.mul_le_mul_left' (R.ofQ_le (by unfold Q.Le; decide)) hlm)
  have C1 := z0le (R.ofQ_le (show Q.Le 0 (⟨113, 250, by decide⟩ : Q) by unfold Q.Le; decide))
  have C2 := z0le (R.mul_nonneg (R.ofQ_le (show Q.Le 0 (⟨1871, 250, by decide⟩ : Q) by unfold Q.Le; decide)) hy5)
  have C3 := z0le (R.mul_nonneg (R.ofQ_le (show Q.Le 0 (⟨7238, 125, by decide⟩ : Q) by unfold Q.Le; decide)) (R.ofQ_le (ofInt_nonneg m)))
  have C4 := z0le (R.mul_nonneg (R.ofQ_le (show Q.Le 0 (⟨2496, 125, by decide⟩ : Q) by unfold Q.Le; decide)) hmw)
  refine R.le_trans (R.add_le_add (R.add_le_add (R.le_refl _) (R.add_le_add A B))
    (R.add_le_add (R.add_le_add C1 C2) (R.add_le_add C3 C4))) (R.le_of_eqv ?_)
  exact RE.eqv [R.ofQ 2 * R.lnat i, R.ofQ 2 * R.lnat m]
    (e1 := .add (.add (.neg (.const (mq 27))) (.add (.neg (.var 0)) (.neg (.var 1))))
      (.add (.add (.const 0) (.const 0)) (.add (.const 0) (.const 0))))
    (e2 := .add (.neg (.const (mq 27))) (.add (.neg (.var 0)) (.neg (.var 1)))) fun v => by qr2

/-! ## The truncation -/

section Trunc

variable (c : Nat → Int) (hc : ∀ i, -1 ≤ c i ∧ c i ≤ 1)

theorem ofZ_norm_le (z : Int) (hz : -1 ≤ z ∧ z ≤ 1) (X : Cx) : R.Le (norm (ofZ z * X)) (norm X) := by
  refine R.le_of_eqv_of_le (norm_ofR_mul _ _) (R.le_trans (R.mul_le_mul_nonneg (R.le_of_eqv_of_le
    (RE.eqv [] (e1 := .abs (.const (ofInt z))) (e2 := .const (Q.abs (ofInt z))) fun _ => Q.eqv_refl _)
    (R.ofQ_le (show Q.Le (Q.abs (ofInt z)) 1 by
      have : z = -1 ∨ z = 0 ∨ z = 1 := by omega
      rcases this with rfl | rfl | rfl <;> decide))) (norm_nonneg X)) (R.le_of_eqv ?_))
  exact RE.eqv [norm X] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by qringc

include hc in
theorem hT_bd (v : Cx) (m : Nat) (u : R) : R.Le (norm (hT c v 4 m u)) (norm (thL v m (R.rpos u))) :=
  R.le_of_eqv_of_le (norm_respects (hT_eq4 c v m u)) (ofZ_norm_le _ (hc _) _)

/-- The integrand of `I(v)` for `N = 5`. -/
abbrev HLv (v : Cx) (u : R) : Cx := Hv c hc v (norm_le_cxM v) 4 u
abbrev hULv (v : Cx) := Hv_locuc c hc v (norm_le_cxM v) 4

theorem HL_far {v : Cx} (hv : R.Le v.re (R.ofQ (invSucc 1))) (i : Nat) (u : R) (hu : R.Le (R.ofQ (mq (5 + i))) u) :
    R.Le (norm (HLv c hc v u)) (R.ofQ (mq 4 * U27) * r2 i) := by
  have hx : R.Le (R.ofQ (mq (5 + i))) (R.rpos u) := R.le_trans hu (R.le_rpos u)
  have hC : R.Le (R.ofQ 0) ((R.ofQ (mq 2) * R.ofQ U27) * r2 i) :=
    R.mul_nonneg (R.mul_nonneg (R.ofQ_le (ofInt_nonneg 2)) (R.ofQ_le (by unfold Q.Le; decide))) (R.exp_nonneg _)
  have h := dLim_norm_real (rpb_dbound (hT_rpb hc (norm_le_cxM v) 4) u) hC
    (fun m => R.le_trans (hT_bd c hc v m u) (thL_term2 hv (rpos_nonneg u) (tail_exp_uL hx m) exp_m27_le))
  refine R.le_trans h (R.le_of_eqv ?_)
  exact RE.eqv [r2 i] (e1 := .mul (.mul (.mul (.const (mq 2)) (.const U27)) (.var 0)) (.const (mq (0 + 2))))
    (e2 := .mul (.const (mq 4 * U27)) (.var 0)) fun v => by qrh2N

theorem pieceL_far {v : Cx} (hv : R.Le v.re (R.ofQ (invSucc 1))) (i : Nat) :
    R.Le (norm (hpiece (HLv c hc v) (hULv c hc v) (5 + i))) (R.ofQ (mq 8 * U27) * r2 i) := by
  have hC : R.Le (R.ofQ 0) (R.ofQ (mq 4 * U27) * r2 i) :=
    R.mul_nonneg (R.ofQ_le (by unfold Q.Le mq ofInt; decide)) (R.exp_nonneg _)
  refine R.le_trans (intI_bound_R _ q_abs0 q_abs1 hC fun τ _ => HL_far c hc hv i _ (argR_ge (5 + i) τ))
    (R.le_trans (R.le_of_eqv (q10_eqv _)) (R.le_of_eqv ?_))
  exact RE.eqv [r2 i] (e1 := .mul (.const (mq 2)) (.mul (.const (mq 4 * U27)) (.var 0)))
    (e2 := .mul (.const (mq 8 * U27)) (.var 0)) fun v => by qrh2N

/-- **`I(v) ≈ ∫₀⁵`** within `16·U27`. -/
theorem IvL_far {v : Cx} (hv : R.Le v.re (R.ofQ (invSucc 1))) :
    R.Le (norm (IvC c hc 4 v + -intI (HLv c hc v) ((hULv c hc v) 5) (zero_abs_le 5) (mq_abs_le 5))) (R.ofQ (mq 16 * U27)) := by
  have hb := hpiece_bound (hULv c hc v) (Hv_rdecay c hc v (norm_le_cxM v) 4)
  have e := dLim_shiftM hb 5
  have hd := hpiece_dsum (hULv c hc v) 4
  have he5 : Eqv (esum (hpiece (HLv c hc v) (hULv c hc v)) 5) (intI (HLv c hc v) ((hULv c hc v) 5) (zero_abs_le 5) (mq_abs_le 5)) :=
    eqv_trans (eqv_symm (dsum_esum _ 4)) hd
  have hC : R.Le (R.ofQ 0) (R.ofQ (mq 8 * U27)) := R.ofQ_le (by unfold Q.Le mq ofInt; decide)
  have ht := dLim_norm_real (DBound_shift hb 5) hC (pieceL_far c hc hv)
  have e2 : Eqv (IvC c hc 4 v + -intI (HLv c hc v) ((hULv c hc v) 5) (zero_abs_le 5) (mq_abs_le 5))
      (dLim (fun i => hpiece (HLv c hc v) (hULv c hc v) (5 + i)) (DBound_shift hb 5)) := by
    refine eqv_trans (add_respects e (neg_respects (eqv_symm he5))) ?_
    generalize dLim (fun i => hpiece (HLv c hc v) (hULv c hc v) (5 + i)) (DBound_shift hb 5) = T
    generalize esum (hpiece (HLv c hc v) (hULv c hc v)) 5 = A
    exact CE.eqv [A, T] (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 0))) (e2 := .var 1)
      (fun v => by cering) (fun v => by cering)
  refine R.le_of_eqv_of_le (norm_respects e2) (R.le_trans ht (R.le_of_eqv ?_))
  exact RE.eqv [] (e1 := .mul (.const (mq 8 * U27)) (.const (mq (0 + 2)))) (e2 := .const (mq 16 * U27)) fun v => by qrh2N

/-- **The truncated integrand** `g_v(u) = Σ_{m ≤ 5} χ(m+1) e^{vu⁺ − π(m+1)²e^{u⁺}/5}` (in the library's form). -/
abbrev gLv (v : Cx) (u : R) : Cx := dsum (fun m => hT c v 4 m u) 5

theorem gL_uci (v : Cx) : UCI (gLv c v) 5 (ωS (fun m => hTω c v 4 m) 5 5) :=
  (locuc_dsum (fun m => hT_locuc c v 4 m) 5) 5

theorem gL_split {v : Cx} (hv : R.Le v.re (R.ofQ (invSucc 1))) (u : R) :
    R.Le (norm (HLv c hc v u + -gLv c v u)) (R.ofQ (mq 4 * U28)) := by
  have hf := rpb_dbound (hT_rpb hc (norm_le_cxM v) 4) u
  have e := dLim_shiftM hf 6
  have e2 : Eqv (HLv c hc v u + -gLv c v u) (dLim (fun i => hT c v 4 (6 + i) u) (DBound_shift hf 6)) := by
    refine eqv_trans (add_respects e (neg_respects (dsum_esum _ 5))) ?_
    generalize dLim (fun i => hT c v 4 (6 + i) u) (DBound_shift hf 6) = T
    generalize esum (fun m => hT c v 4 m u) (5 + 1) = A
    exact CE.eqv [A, T] (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 0))) (e2 := .var 1)
      (fun v => by cering) (fun v => by cering)
  have hC : R.Le (R.ofQ 0) (R.ofQ (mq 2) * R.ofQ U28) :=
    R.mul_nonneg (R.ofQ_le (ofInt_nonneg 2)) (R.ofQ_le (by unfold Q.Le; decide))
  refine R.le_of_eqv_of_le (norm_respects e2) (R.le_trans (dLim_norm_real _ hC fun i =>
    R.le_trans (hT_bd c hc v (6 + i) u) (thL_term hv (rpos_nonneg u) (tail_exp_mL (rpos_nonneg u) i) exp_m28_le)) (R.le_of_eqv ?_))
  exact RE.eqv [] (e1 := .mul (.mul (.const (mq 2)) (.const U28)) (.const (mq (0 + 2))))
    (e2 := .const (mq 4 * U28)) fun v => by qrh2N

/-- **`I(v) = ∫₀⁵ Σ_{m ≤ 5} χ(m+1) e^{vu − π(m+1)²eᵘ/5} du + O(16·U27 + 40·U28)`** (`≈ 6·10⁻¹¹`) for every
  `Re v ≤ 1/2`, uniformly in `Im v`. -/
theorem IvL_trunc {v : Cx} (hv : R.Le v.re (R.ofQ (invSucc 1))) :
    R.Le (norm (IvC c hc 4 v + -intI (gLv c v) (gL_uci c v) (zero_abs_le 5) (mq_abs_le 5)))
      (R.ofQ (mq 16 * U27 + mq 40 * U28)) := by
  have hd := uci_add (hULv c hc v 5) (uci_neg (gL_uci c v))
  have e1 := intI_add (hULv c hc v 5) (uci_neg (gL_uci c v)) hd (zero_abs_le 5) (mq_abs_le 5)
  have e2 := intI_neg (gL_uci c v) (uci_neg (gL_uci c v)) (zero_abs_le 5) (mq_abs_le 5)
  have hC : R.Le (R.ofQ 0) (R.ofQ (mq 4 * U28)) := R.ofQ_le (by unfold Q.Le mq ofInt; decide)
  have hb := intI_bound_R hd (zero_abs_le 5) (mq_abs_le 5) hC fun y _ => gL_split c hc hv y
  have hdiff : R.Le (norm (intI (HLv c hc v) (hULv c hc v 5) (zero_abs_le 5) (mq_abs_le 5) +
      -intI (gLv c v) (gL_uci c v) (zero_abs_le 5) (mq_abs_le 5))) (R.ofQ (mq 40 * U28)) := by
    refine R.le_of_eqv_of_le (norm_respects (eqv_symm (eqv_trans e1 (add_respects (eqv_refl _) e2))))
      (R.le_trans hb (R.le_of_eqv ?_))
    exact RE.eqv [] (e1 := .add (.mul (.const (mq 4 * U28)) (.const (Q.abs (mq 5 - 0))))
      (.mul (.const (mq 4 * U28)) (.const (Q.abs (mq 5 - 0))))) (e2 := .const (mq 40 * U28)) fun v => by
        simp only [RE.ev]; unfold Q.Eqv Q.abs mq ofInt; decide
  refine R.le_trans (R.le_of_eqv (norm_respects (tri_alg _ _ (intI (HLv c hc v) (hULv c hc v 5) (zero_abs_le 5) (mq_abs_le 5)))))
    (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (IvL_far c hc hv) hdiff) (R.le_of_eqv (R.eqv_symm (ofQ_add' _ _)))))

end Trunc

end Cx

end TDLean.Constructive
