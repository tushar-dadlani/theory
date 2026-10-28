/-
  TDLean.Constructive.CxZetaBox -- **rational boxes for the Dirichlet terms `(n+1)^{−s}`** at a rational `s`,
  checked by the kernel. First half of the `ζ(1/2 + it)` certificate (W571).

  A term datum `Cx.TD` holds a bracket `[ℓ₁, ℓ₂]` for `log(n+1)`, the number `k` of periods to remove from
  `τ log(n+1)`, and a bracket `[p₁, p₂]` for `e^{−σ log(n+1)}`. The Boolean `Cx.tdOK` checks it: `e^{ℓ₁} ≤ n+1 ≤ e^{ℓ₂}`
  through the exponential enclosures of `CxXiEval`, `p₁ e^{σℓ₂} ≤ 1 ≤ p₂ e^{σℓ₁}`, and that the reduced argument
  lies in `[0, 7]`. Under it, `(n+1)^{−s} = e^{−σℓ}(cos τℓ − i sin τℓ)` lies in the box `Cx.tdBox` (`Cx.td_spec`):
  the logarithm bracket by `R.le_of_exp_le` (`Cx.lnat_lo`, `Cx.lnat_hi`), the modulus by cancelling `e^{σℓ}`
  (`Cx.zx_neg_lo`, `Cx.zx_neg_hi`), the trigonometric factors by removing `k` periods (`Cx.cos_sub_per`,
  `Cx.sin_sub_per`), evaluating the Taylor enclosures at the lower end (`Cx.cos_lo_step`, `Cx.sin_lo_step`) and
  moving to the true argument with the Lipschitz bound (`R.cos_lip`, constant `Cbd 9 ≤ 8200`). Boxes add
  (`Cx.inZB_add`, rounded to `2^{−80}`) and multiply by rational complex constants (`Cx.inZB_mulC`). The per-term
  check `Cx.tchk` also compares the box with an explicit one (`Cx.tchk_spec`), so that the kernel evaluates one
  term per call -- a single call over all terms slows down super-linearly -- and the partial sum
  `Σ_{n ≤ N} (n+1)^{−s}` lies in the cheap rational sum `Cx.zbSumB` of those boxes (`Cx.zsum_boxB`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxXiEval
import TDLean.Constructive.CxCosFix
import TDLean.Constructive.CxPolyQ
import TDLean.Constructive.CxEMTay

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

/-- Constant identities: by reflexivity when the two sides evaluate to the same rational, else by `qringc`. -/
macro "zq" : tactic => `(tactic| first | exact Q.eqv_refl _ | qringc)

namespace Cx

/-! ## Rational boxes -/

/-- A dyadic rational `n/2^80`, for the generated certificate data. -/
abbrev dy (n : Int) : Q := ⟨n, 1208925819614629174706176, by decide⟩

/-- A box `[reLo, reHi] × [imLo, imHi]`. -/
abbrev ZBox := (Q × Q) × (Q × Q)

/-- `z` lies in the box `b`. -/
def InZB (z : Cx) (b : ZBox) : Prop :=
  R.Le (R.ofQ b.1.1) z.re ∧ R.Le z.re (R.ofQ b.1.2) ∧ R.Le (R.ofQ b.2.1) z.im ∧ R.Le z.im (R.ofQ b.2.2)

theorem inZB_eqv {z w : Cx} {b : ZBox} (h : Eqv z w) (hz : InZB z b) : InZB w b :=
  ⟨R.le_of_le_of_eqv hz.1 h.1, R.le_of_eqv_of_le (R.eqv_symm h.1) hz.2.1,
    R.le_of_le_of_eqv hz.2.2.1 h.2, R.le_of_eqv_of_le (R.eqv_symm h.2) hz.2.2.2⟩

/-- Sum of boxes, rounded outwards to `2^{−PRC}`. -/
def zbAdd (a b : ZBox) : ZBox :=
  ((rdn PRC (a.1.1 + b.1.1), rup PRC (a.1.2 + b.1.2)), (rdn PRC (a.2.1 + b.2.1), rup PRC (a.2.2 + b.2.2)))

theorem iv_add_lo {x y : R} {a b : Q} (hx : R.Le (R.ofQ a) x) (hy : R.Le (R.ofQ b) y) :
    R.Le (R.ofQ (rdn PRC (a + b))) (x + y) :=
  R.le_trans (R.ofQ_le (rdn_le _ _)) (R.le_of_eqv_of_le (R.eqv_symm R.ofQ_add) (R.add_le_add hx hy))

theorem iv_add_hi {x y : R} {a b : Q} (hx : R.Le x (R.ofQ a)) (hy : R.Le y (R.ofQ b)) :
    R.Le (x + y) (R.ofQ (rup PRC (a + b))) :=
  R.le_trans (R.le_of_le_of_eqv (R.add_le_add hx hy) R.ofQ_add) (R.ofQ_le (rup_ge _ _))

theorem inZB_add {z w : Cx} {a b : ZBox} (hz : InZB z a) (hw : InZB w b) : InZB (z + w) (zbAdd a b) :=
  ⟨iv_add_lo hz.1 hw.1, iv_add_hi hz.2.1 hw.2.1, iv_add_lo hz.2.2.1 hw.2.2.1, iv_add_hi hz.2.2.2 hw.2.2.2⟩

/-- `c · [a, b]` for a rational `c` of either sign. -/
def ivS (c : Q) (i : Q × Q) : Q × Q := if Q.Le 0 c then (c * i.1, c * i.2) else (c * i.2, c * i.1)

theorem ivS_neg_alg (c : Q) (x : R) : R.Eqv (-(R.ofQ (-c) * x)) (R.ofQ c * x) :=
  RE.eqv [x] (e1 := .neg (.mul (.const (-c)) (.var 0))) (e2 := .mul (.const c) (.var 0)) fun v => by zq

theorem ivS_neg_alg' (c : Q) (x : R) : R.Eqv (R.ofQ (-c) * x) (-(R.ofQ c * x)) :=
  RE.eqv [x] (e1 := .mul (.const (-c)) (.var 0)) (e2 := .neg (.mul (.const c) (.var 0))) fun v => by zq

theorem ivS_lo {x : R} {c : Q} {i : Q × Q} (h1 : R.Le (R.ofQ i.1) x) (h2 : R.Le x (R.ofQ i.2)) :
    R.Le (R.ofQ (ivS c i).1) (R.ofQ c * x) := by
  unfold ivS; split
  · rename_i hc
    exact R.le_of_eqv_of_le (ofQ_mul2 _ _) (R.mul_le_mul_left' (R.ofQ_le hc) h1)
  · rename_i hc
    have hc' : Q.Le 0 (-c) := Q.neg_le_neg' (Q.le_of_lt (Q.lt_of_not_le hc))
    have h : R.Le (R.ofQ (-c) * x) (R.ofQ (-c) * R.ofQ i.2) := R.mul_le_mul_left' (R.ofQ_le hc') h2
    exact R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (c * i.2))
      (e2 := .neg (.mul (.const (-c)) (.const i.2))) fun v => by zq))
      (R.le_of_le_of_eqv (R.neg_le_neg h) (ivS_neg_alg c x))

theorem ivS_hi {x : R} {c : Q} {i : Q × Q} (h1 : R.Le (R.ofQ i.1) x) (h2 : R.Le x (R.ofQ i.2)) :
    R.Le (R.ofQ c * x) (R.ofQ (ivS c i).2) := by
  unfold ivS; split
  · rename_i hc
    exact R.le_of_le_of_eqv (R.mul_le_mul_left' (R.ofQ_le hc) h2) (R.eqv_symm (ofQ_mul2 _ _))
  · rename_i hc
    have hc' : Q.Le 0 (-c) := Q.neg_le_neg' (Q.le_of_lt (Q.lt_of_not_le hc))
    have h : R.Le (R.ofQ (-c) * R.ofQ i.1) (R.ofQ (-c) * x) := R.mul_le_mul_left' (R.ofQ_le hc') h1
    exact R.le_trans (R.le_of_eqv_of_le (R.eqv_symm (ivS_neg_alg c x)) (R.neg_le_neg h))
      (R.le_of_eqv (RE.eqv [] (e1 := .neg (.mul (.const (-c)) (.const i.1)))
        (e2 := .const (c * i.1)) fun v => by zq))

/-- `(u + iv) · b`. -/
def zbMulC (c : CQ) (b : ZBox) : ZBox := zbAdd (ivS c.1 b.1, ivS c.1 b.2) (ivS (-c.2) b.2, ivS c.2 b.1)

theorem inZB_mulC {z : Cx} {b : ZBox} (c : CQ) (hz : InZB z b) : InZB (cqc c * z) (zbMulC c b) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact iv_add_lo (ivS_lo hz.1 hz.2.1) (R.le_of_le_of_eqv (ivS_lo hz.2.2.1 hz.2.2.2) (ivS_neg_alg' _ _))
  · exact iv_add_hi (ivS_hi hz.1 hz.2.1) (R.le_of_eqv_of_le (R.eqv_symm (ivS_neg_alg' _ _)) (ivS_hi hz.2.2.1 hz.2.2.2))
  · exact iv_add_lo (ivS_lo hz.2.2.1 hz.2.2.2) (ivS_lo hz.1 hz.2.1)
  · exact iv_add_hi (ivS_hi hz.2.2.1 hz.2.2.2) (ivS_hi hz.1 hz.2.1)

/-- `‖z‖ ≤ e` puts `z` in the box `[−e, e]²`. -/
theorem inZB_of_norm {z : Cx} {e : Q} (h : R.Le (norm z) (R.ofQ e)) : InZB z ((-e, e), (-e, e)) :=
  ⟨R.neg_le_of_abs_le (R.le_trans (abs_re_le z) h), R.le_trans (R.le_abs_self' _) (R.le_trans (abs_re_le z) h),
    R.neg_le_of_abs_le (R.le_trans (abs_im_le z) h), R.le_trans (R.le_abs_self' _) (R.le_trans (abs_im_le z) h)⟩

/-! ## Brackets for `log(n+1)` and `e^{−x}` -/

/-- `e^{ℓ} ≤ n + 1 ⇒ ℓ ≤ log(n+1)`. -/
theorem lnat_lo {l : Q} {n K : Nat} (h1 : expOK l K = true) (h2 : Q.Le (expHi l K) (mq (n + 1))) :
    R.Le (R.ofQ l) (R.lnat n) :=
  R.le_of_exp_le (R.le_of_le_of_eqv (R.le_trans (expEnc_spec h1).2 (R.ofQ_le h2)) (R.eqv_symm (R.exp_lnat n)))

theorem lnat_hi {l : Q} {n K : Nat} (h1 : expOK l K = true) (h2 : Q.Le (mq (n + 1)) (expLo l K)) :
    R.Le (R.lnat n) (R.ofQ l) :=
  R.le_of_exp_le (R.le_of_eqv_of_le (R.exp_lnat n) (R.le_trans (R.ofQ_le h2) (expEnc_spec h1).1))

theorem zx_exp_cancel (x : R) : R.Eqv (R.exp x * R.exp (-x)) (R.ofQ 1) :=
  R.eqv_trans (R.eqv_symm (R.exp_add x (-x))) (R.eqv_trans (R.exp_respects (RE.eqv [x]
    (e1 := .add (.var 0) (.neg (.var 0))) (e2 := .const 0) fun v => by zq)) R.exp_zero)

theorem one_le_exp' {x : R} (hx : R.Le (R.ofQ 0) x) : R.Le (R.ofQ (invSucc 0)) (R.exp x) :=
  R.le_of_eqv_of_le (R.ofQ_eqv (by decide)) (R.one_le_exp hx)

/-- **`p₁ ≤ e^{−x}`** from `e^{x₂} p₁ ≤ 1`, `0 ≤ x ≤ x₂`. -/
theorem zx_neg_lo {x : R} {x2 p1 : Q} {K : Nat} (hx : R.Le (R.ofQ 0) x) (hx2 : R.Le x (R.ofQ x2))
    (hp0 : Q.Le 0 p1) (hK : expOK x2 K = true) (hp : Q.Le (expHi x2 K * p1) 1) : R.Le (R.ofQ p1) (R.exp (-x)) := by
  refine R.le_cancel (one_le_exp' hx) ?_
  refine R.le_trans (R.mul_le_mul_nonneg (R.le_trans (R.exp_mono hx2) (expEnc_spec hK).2) (R.ofQ_le hp0)) ?_
  exact R.le_of_eqv_of_le (R.eqv_symm (ofQ_mul2 _ _)) (R.le_of_le_of_eqv (R.ofQ_le hp) (R.eqv_symm (zx_exp_cancel x)))

/-- **`e^{−x} ≤ p₂`** from `1 ≤ e^{x₁} p₂`, `0 ≤ x₁ ≤ x`. -/
theorem zx_neg_hi {x : R} {x1 p2 : Q} {K : Nat} (hx : R.Le (R.ofQ 0) x) (hx1 : R.Le (R.ofQ x1) x)
    (hp0 : Q.Le 0 p2) (hK : expOK x1 K = true) (hp : Q.Le 1 (expLo x1 K * p2)) : R.Le (R.exp (-x)) (R.ofQ p2) := by
  refine R.le_cancel (one_le_exp' hx) ?_
  refine R.le_trans (R.le_of_eqv_of_le (zx_exp_cancel x) (R.ofQ_le hp)) ?_
  exact R.le_of_eqv_of_le (ofQ_mul2 _ _)
    (R.mul_le_mul_nonneg (R.le_trans (expEnc_spec hK).1 (R.exp_mono hx1)) (R.ofQ_le hp0))

/-! ## Removing periods -/

/-- `k · 2π`. -/
abbrev perK (k : Nat) : R := R.ofQ (mq k) * (R.pi + R.pi)

theorem perK_succ (k : Nat) : R.Eqv (perK (k + 1)) (perK k + (R.pi + R.pi)) :=
  R.eqv_trans (R.mul_respects (R.eqv_symm (mq_add k 1)) (R.eqv_refl _))
    (RE.eqv [R.pi] (e1 := .mul (.add (.const (mq k)) (.const (mq 1))) (.add (.var 0) (.var 0)))
      (e2 := .add (.mul (.const (mq k)) (.add (.var 0) (.var 0))) (.add (.var 0) (.var 0))) fun v => by qrh2)

theorem per_step_alg (x B P : R) : R.Eqv ((x + -(B + P)) + P) (x + -B) :=
  RE.eqv [x, B, P] (e1 := .add (.add (.var 0) (.neg (.add (.var 1) (.var 2)))) (.var 2))
    (e2 := .add (.var 0) (.neg (.var 1))) fun v => by zq

theorem per_zero_alg (x : R) : R.Eqv (x + -perK 0) x :=
  RE.eqv [x, R.pi] (e1 := .add (.var 0) (.neg (.mul (.const (mq 0)) (.add (.var 1) (.var 1))))) (e2 := .var 0)
    fun v => by qrh2

/-- **`cos(x − 2πk) = cos x`.** -/
theorem cos_sub_per (x : R) : ∀ k, R.Eqv (R.cos (x + -perK k)) (R.cos x)
  | 0 => R.cos_respects (per_zero_alg x)
  | k + 1 => R.eqv_trans (R.eqv_symm (R.cos_periodic _)) (R.eqv_trans (R.cos_respects
      (R.eqv_trans (R.add_respects (R.add_respects (R.eqv_refl _) (R.neg_respects (perK_succ k))) (R.eqv_refl _))
        (per_step_alg x (perK k) _))) (cos_sub_per x k))

theorem sin_sub_per (x : R) : ∀ k, R.Eqv (R.sin (x + -perK k)) (R.sin x)
  | 0 => R.sin_respects (per_zero_alg x)
  | k + 1 => R.eqv_trans (R.eqv_symm (R.sin_periodic _)) (R.eqv_trans (R.sin_respects
      (R.eqv_trans (R.add_respects (R.add_respects (R.eqv_refl _) (R.neg_respects (perK_succ k))) (R.eqv_refl _))
        (per_step_alg x (perK k) _))) (sin_sub_per x k))

/-! ## Trigonometric brackets near a rational point -/

/-- Series length for the trigonometric enclosures. -/
abbrev KT : Nat := 48
/-- The reduced argument lies in `[0, MT]`. -/
abbrev MT : Nat := 7
/-- An upper bound for the Lipschitz constant `Cbd (MT + 2)` of `cos`, `sin` on `[−MT, MT]`. -/
abbrev CL : Q := mq 8200

theorem cbd_le : Cbd (MT + 2) ≤ 8200 := by decide +kernel

theorem absq_le_MT {y1 y2 : Q} (h0 : Q.Le 0 y1) (h12 : Q.Le y1 y2) (h7 : Q.Le y2 (mq MT)) :
    Q.Le (Q.abs y1) (mq MT) :=
  Q.le_trans (Q.le_of_eqv (Q.abs_of_nonneg h0)) (Q.le_trans h12 h7)

/-- `|y − y₁| ≤ y₂ − y₁` for `y₁ ≤ y ≤ y₂`. -/
theorem abs_sub_in {y : R} {y1 y2 : Q} (h12 : Q.Le y1 y2) (h1 : R.Le (R.ofQ y1) y) (h2 : R.Le y (R.ofQ y2)) :
    R.Le (R.abs (y + -R.ofQ y1)) (R.ofQ (y2 + -y1)) :=
  R.abs_le_of_both
    (R.le_trans (R.add_le_add h2 (R.le_refl _)) (R.le_of_eqv (RE.eqv [] (e1 := .add (.const y2) (.neg (.const y1)))
      (e2 := .const (y2 + -y1)) fun v => by zq)))
    (R.le_trans (R.le_of_eqv_of_le (RE.eqv [y] (e1 := .neg (.add (.var 0) (.neg (.const y1))))
      (e2 := .add (.const y1) (.neg (.var 0))) fun v => by zq) (R.add_le_add (R.le_refl _) (R.neg_le_neg h1)))
      (R.le_trans (R.add_le_add (R.ofQ_le h12) (R.le_refl _)) (R.le_of_eqv (RE.eqv []
        (e1 := .add (.const y2) (.neg (.const y1))) (e2 := .const (y2 + -y1)) fun v => by zq))))

theorem le_shift_lo {a b : R} {e : Q} (h : R.Le a (b + R.ofQ e)) : R.Le (a + -R.ofQ e) b :=
  R.le_trans (R.add_le_add h (R.le_refl _)) (R.le_of_eqv (RE.eqv [b] (e1 := .add (.add (.var 0) (.const e)) (.neg (.const e)))
    (e2 := .var 0) fun v => by zq))

theorem ofQ_sub3 (a b c : Q) : R.Eqv (R.ofQ (a + -b + -c)) (R.ofQ (a + -b) + -R.ofQ c) :=
  RE.eqv [] (e1 := .const (a + -b + -c)) (e2 := .add (.const (a + -b)) (.neg (.const c))) fun v => by zq

theorem ofQ_add3 (a b c : Q) : R.Eqv (R.ofQ (a + b) + R.ofQ c) (R.ofQ (a + b + c)) :=
  RE.eqv [] (e1 := .add (.const (a + b)) (.const c)) (e2 := .const (a + b + c)) fun v => by zq

/-- The Lipschitz step: `|f y − f y₁| ≤ CL (y₂ − y₁)` from `R.cos_lip`/`R.sin_lip`. -/
theorem lip_step {y : R} {y1 y2 : Q} {F1 F2 : R} (h12 : Q.Le y1 y2) (h1 : R.Le (R.ofQ y1) y) (h2 : R.Le y (R.ofQ y2))
    (hl : R.Le (R.abs (F2 + -F1)) (R.ofQ (ofInt (Cbd (MT + 2) : Int)) * R.abs (y + -R.ofQ y1))) :
    R.Le (R.abs (F2 + -F1)) (R.ofQ (CL * (y2 + -y1))) :=
  R.le_trans hl (R.le_of_le_of_eqv (R.le_trans (R.mul_le_mul_nonneg (R.ofQ_le (mq_le_of cbd_le)) (R.abs_nonneg _))
    (R.mul_le_mul_left' (R.ofQ_le (by decide)) (abs_sub_in h12 h1 h2))) (R.eqv_symm (ofQ_mul2 _ _)))

theorem abs_in_MT {y : R} {y1 y2 : Q} (h0 : Q.Le 0 y1) (h7 : Q.Le y2 (mq MT)) (h1 : R.Le (R.ofQ y1) y)
    (h2 : R.Le y (R.ofQ y2)) : R.Le (R.abs y) (R.ofQ (mq MT)) :=
  R.abs_le_of_both (R.le_trans h2 (R.ofQ_le h7)) (R.le_trans (R.neg_le_neg h1) (R.le_of_eqv_of_le
    (RE.eqv [] (e1 := .neg (.const y1)) (e2 := .const (-y1)) fun v => by zq)
    (R.ofQ_le (Q.le_trans (Q.neg_le_neg' h0) (by decide)))))

/-- **`cos y` from the enclosure at `y₁`**, for `0 ≤ y₁ ≤ y ≤ y₂ ≤ MT`. -/
theorem cos_near {y : R} {y1 y2 : Q} (h0 : Q.Le 0 y1) (h12 : Q.Le y1 y2) (h7 : Q.Le y2 (mq MT))
    (h1 : R.Le (R.ofQ y1) y) (h2 : R.Le y (R.ofQ y2)) :
    R.Le (R.ofQ ((cpStep PRC y1 KT).2.1 + -(tm (mq MT) KT) + -(CL * (y2 + -y1)))) (R.cos y) ∧
    R.Le (R.cos y) (R.ofQ ((cpStep PRC y1 KT).2.2 + tm (mq MT) KT + CL * (y2 + -y1))) := by
  have hM := absq_le_MT h0 h12 h7
  have lip := lip_step h12 h1 h2 (R.cos_lip (M := MT) (by decide) (R.abs_ofQ_le hM) (abs_in_MT h0 h7 h1 h2))
  have lip' := R.le_of_eqv_of_le (R.abs_sub_comm' _ _) lip
  exact ⟨R.le_trans (R.le_of_eqv (ofQ_sub3 _ _ _)) (R.le_trans (R.add_le_add (cos_lo_step h0 hM PRC (by decide)) (R.le_refl _))
      (le_shift_lo (R.le_of_abs_add lip'))),
    R.le_trans (R.le_of_abs_add lip) (R.le_of_le_of_eqv (R.add_le_add (cos_hi_step h0 hM PRC (by decide)) (R.le_refl _))
      (ofQ_add3 _ _ _))⟩

theorem sin_near {y : R} {y1 y2 : Q} (h0 : Q.Le 0 y1) (h12 : Q.Le y1 y2) (h7 : Q.Le y2 (mq MT))
    (h1 : R.Le (R.ofQ y1) y) (h2 : R.Le y (R.ofQ y2)) :
    R.Le (R.ofQ ((spStep PRC y1 KT).2.1 + -(tm (mq MT) KT) + -(CL * (y2 + -y1)))) (R.sin y) ∧
    R.Le (R.sin y) (R.ofQ ((spStep PRC y1 KT).2.2 + tm (mq MT) KT + CL * (y2 + -y1))) := by
  have hM := absq_le_MT h0 h12 h7
  have lip := lip_step h12 h1 h2 (R.sin_lip (M := MT) (by decide) (R.abs_ofQ_le hM) (abs_in_MT h0 h7 h1 h2))
  have lip' := R.le_of_eqv_of_le (R.abs_sub_comm' _ _) lip
  exact ⟨R.le_trans (R.le_of_eqv (ofQ_sub3 _ _ _)) (R.le_trans (R.add_le_add (sin_lo_step h0 hM PRC (by decide)) (R.le_refl _))
      (le_shift_lo (R.le_of_abs_add lip'))),
    R.le_trans (R.le_of_abs_add lip) (R.le_of_le_of_eqv (R.add_le_add (sin_hi_step h0 hM PRC (by decide)) (R.le_refl _))
      (ofQ_add3 _ _ _))⟩

/-! ## The term datum -/

/-- Data for one term `(n+1)^{−s}`: `log(n+1) ∈ [ℓ₁, ℓ₂]`, `k` periods removed, `e^{−σ log(n+1)} ∈ [p₁, p₂]`. -/
structure TD where
  l1 : Q
  l2 : Q
  k : Nat
  p1 : Q
  p2 : Q

def td0 : TD := ⟨0, 0, 0, 0, 0⟩

/-- `2π` brackets. -/
abbrev tpL : Q := piL + piL
abbrev tpU : Q := piU + piU

/-- The reduced argument `τ log(n+1) − 2πk` lies in `[tdY1, tdY2]`. -/
abbrev tdY1 (τ : Q) (d : TD) : Q := τ * d.l1 + -(mq d.k * tpU)
abbrev tdY2 (τ : Q) (d : TD) : Q := τ * d.l2 + -(mq d.k * tpL)

/-- The lower end of the logarithm bracket: `e^{ℓ₁} ≤ n + 1`, or `ℓ₁ ≤ 0` for `n = 0` (`e^0` encloses above `1`). -/
def tdLo (n : Nat) (d : TD) : Bool :=
  (decide (n = 0) && decide (Q.Le d.l1 0)) || (expOK d.l1 (kE d.l1) && decide (Q.Le (expHi d.l1 (kE d.l1)) (mq (n + 1))))

/-- Checks of the logarithm bracket. -/
def tdL (n : Nat) (d : TD) : Bool :=
  tdLo n d && expOK d.l2 (kE d.l2) && decide (Q.Le (mq (n + 1)) (expLo d.l2 (kE d.l2)))

theorem tdLo_spec {n : Nat} {d : TD} (h : tdLo n d = true) : R.Le (R.ofQ d.l1) (R.lnat n) := by
  simp only [tdLo, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨h0, hl⟩ | ⟨h1, h2⟩
  · subst h0; exact R.le_trans (R.ofQ_le hl) (R.lnat_nonneg 0)
  · exact lnat_lo h1 h2

/-- Checks of the modulus bracket. -/
def tdM (σ : Q) (d : TD) : Bool :=
  decide (Q.Le 0 d.p1) && decide (Q.Le 0 d.p2) &&
  expOK (σ * d.l2) (kE (σ * d.l2)) && decide (Q.Le (expHi (σ * d.l2) (kE (σ * d.l2)) * d.p1) 1) &&
  expOK (σ * d.l1) (kE (σ * d.l1)) && decide (Q.Le 1 (expLo (σ * d.l1) (kE (σ * d.l1)) * d.p2))

/-- Checks of the reduced argument. -/
def tdT (τ : Q) (d : TD) : Bool :=
  decide (Q.Le 0 (tdY1 τ d)) && decide (Q.Le (tdY1 τ d) (tdY2 τ d)) && decide (Q.Le (tdY2 τ d) (mq MT))

def tdOK (σ τ : Q) (n : Nat) (d : TD) : Bool := tdL n d && tdM σ d && tdT τ d

/-- Enclosures of `cos`, `sin` of the reduced argument. -/
def tdCos (τ : Q) (d : TD) : Q × Q :=
  ((cpStep PRC (tdY1 τ d) KT).2.1 + -(tm (mq MT) KT) + -(CL * (tdY2 τ d + -tdY1 τ d)),
   (cpStep PRC (tdY1 τ d) KT).2.2 + tm (mq MT) KT + CL * (tdY2 τ d + -tdY1 τ d))
def tdSin (τ : Q) (d : TD) : Q × Q :=
  ((spStep PRC (tdY1 τ d) KT).2.1 + -(tm (mq MT) KT) + -(CL * (tdY2 τ d + -tdY1 τ d)),
   (spStep PRC (tdY1 τ d) KT).2.2 + tm (mq MT) KT + CL * (tdY2 τ d + -tdY1 τ d))

/-- The box of `(n+1)^{−s} = e^{−σℓ}(cos τℓ − i sin τℓ)`. -/
def tdBox (τ : Q) (d : TD) : ZBox :=
  ((rdn PRC (encLo d.p1 d.p2 (tdCos τ d).1), rup PRC (encHi d.p1 d.p2 (tdCos τ d).2)),
   (rdn PRC (-encHi d.p1 d.p2 (tdSin τ d).2), rup PRC (-encLo d.p1 d.p2 (tdSin τ d).1)))

theorem td_l {n : Nat} {d : TD} (h : tdL n d = true) : R.Le (R.ofQ d.l1) (R.lnat n) ∧ R.Le (R.lnat n) (R.ofQ d.l2) := by
  simp only [tdL, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h3⟩, h4⟩ := h
  exact ⟨tdLo_spec h1, lnat_hi h3 h4⟩

/-- **The modulus bracket**: `p₁ ≤ e^{−σ log(n+1)} ≤ p₂`. -/
theorem td_mod {σ : Q} {n : Nat} {d : TD} (hσ : Q.Le 0 σ) (hl : tdL n d = true) (h : tdM σ d = true) :
    R.Le (R.ofQ d.p1) (R.exp (-(R.ofQ σ * R.lnat n))) ∧ R.Le (R.exp (-(R.ofQ σ * R.lnat n))) (R.ofQ d.p2) := by
  simp only [tdM, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hp1, hp2⟩, hK2⟩, hu⟩, hK1⟩, hd⟩ := h
  have hl := td_l hl
  have hσ' : R.Le (R.ofQ 0) (R.ofQ σ) := R.ofQ_le hσ
  have hx0 : R.Le (R.ofQ 0) (R.ofQ σ * R.lnat n) := R.mul_nonneg hσ' (R.lnat_nonneg n)
  have hx2 : R.Le (R.ofQ σ * R.lnat n) (R.ofQ (σ * d.l2)) :=
    R.le_of_le_of_eqv (R.mul_le_mul_left' hσ' hl.2) (R.eqv_symm (ofQ_mul2 _ _))
  have hx1 : R.Le (R.ofQ (σ * d.l1)) (R.ofQ σ * R.lnat n) :=
    R.le_of_eqv_of_le (ofQ_mul2 _ _) (R.mul_le_mul_left' hσ' hl.1)
  exact ⟨zx_neg_lo hx0 hx2 hp1 hK2 hu, zx_neg_hi hx0 hx1 hp2 hK1 hd⟩

theorem zx_sub_lo {x y : R} {a b : Q} (hx : R.Le (R.ofQ a) x) (hy : R.Le y (R.ofQ b)) : R.Le (R.ofQ (a + -b)) (x + -y) :=
  R.le_of_eqv_of_le (RE.eqv [] (e1 := .const (a + -b)) (e2 := .add (.const a) (.neg (.const b))) fun v => by zq)
    (R.add_le_add hx (R.neg_le_neg hy))

theorem zx_sub_hi {x y : R} {a b : Q} (hx : R.Le x (R.ofQ a)) (hy : R.Le (R.ofQ b) y) : R.Le (x + -y) (R.ofQ (a + -b)) :=
  R.le_of_le_of_eqv (R.add_le_add hx (R.neg_le_neg hy))
    (RE.eqv [] (e1 := .add (.const a) (.neg (.const b))) (e2 := .const (a + -b)) fun v => by zq)

theorem perK_le (k : Nat) : R.Le (perK k) (R.ofQ (mq k * tpU)) :=
  R.le_of_le_of_eqv (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
    (R.le_of_le_of_eqv (R.add_le_add pi_le_cert2 pi_le_cert2) R.ofQ_add)) (R.eqv_symm (ofQ_mul2 _ _))

theorem perK_ge (k : Nat) : R.Le (R.ofQ (mq k * tpL)) (perK k) :=
  R.le_of_eqv_of_le (ofQ_mul2 _ _) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
    (R.le_of_eqv_of_le (R.eqv_symm R.ofQ_add) (R.add_le_add pi_ge_cert2 pi_ge_cert2)))

/-- **The trigonometric brackets**: `cos(τ log(n+1))`, `sin(τ log(n+1))` in `tdCos`, `tdSin`. -/
theorem td_trig {τ : Q} {n : Nat} {d : TD} (hτ : Q.Le 0 τ) (hl : tdL n d = true) (h : tdT τ d = true) :
    (R.Le (R.ofQ (tdCos τ d).1) (R.cos (R.ofQ τ * R.lnat n)) ∧ R.Le (R.cos (R.ofQ τ * R.lnat n)) (R.ofQ (tdCos τ d).2)) ∧
    (R.Le (R.ofQ (tdSin τ d).1) (R.sin (R.ofQ τ * R.lnat n)) ∧ R.Le (R.sin (R.ofQ τ * R.lnat n)) (R.ofQ (tdSin τ d).2)) := by
  simp only [tdT, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h0, h12⟩, h7⟩ := h
  have hl := td_l hl
  have hτ' : R.Le (R.ofQ 0) (R.ofQ τ) := R.ofQ_le hτ
  have hy1 : R.Le (R.ofQ (tdY1 τ d)) (R.ofQ τ * R.lnat n + -perK d.k) :=
    zx_sub_lo (R.le_of_eqv_of_le (ofQ_mul2 _ _) (R.mul_le_mul_left' hτ' hl.1)) (perK_le _)
  have hy2 : R.Le (R.ofQ τ * R.lnat n + -perK d.k) (R.ofQ (tdY2 τ d)) :=
    zx_sub_hi (R.le_of_le_of_eqv (R.mul_le_mul_left' hτ' hl.2) (R.eqv_symm (ofQ_mul2 _ _))) (perK_ge _)
  have hc := cos_near h0 h12 h7 hy1 hy2
  have hs := sin_near h0 h12 h7 hy1 hy2
  exact ⟨⟨R.le_of_le_of_eqv hc.1 (cos_sub_per _ _), R.le_of_eqv_of_le (R.eqv_symm (cos_sub_per _ _)) hc.2⟩,
    ⟨R.le_of_le_of_eqv hs.1 (sin_sub_per _ _), R.le_of_eqv_of_le (R.eqv_symm (sin_sub_per _ _)) hs.2⟩⟩

/-- The components of `(n+1)^{−s}` at `s = σ + iτ`. -/
theorem npow_re_eqv {s : Cx} {σ τ : Q} (hre : R.Eqv s.re (R.ofQ σ)) (him : R.Eqv s.im (R.ofQ τ)) (n : Nat) :
    R.Eqv (npow s n).re (R.exp (-(R.ofQ σ * R.lnat n)) * R.cos (R.ofQ τ * R.lnat n)) :=
  R.mul_respects (R.exp_respects (R.eqv_trans (RE.eqv [s.re, s.im, R.lnat n]
      (e1 := .neg (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.const 0)))))
      (e2 := .neg (.mul (.var 0) (.var 2))) fun v => by zq) (R.neg_respects (R.mul_respects hre (R.eqv_refl _)))))
    (R.eqv_trans (R.cos_respects (R.eqv_trans (RE.eqv [s.re, s.im, R.lnat n]
      (e1 := .neg (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.var 2))))
      (e2 := .neg (.mul (.var 1) (.var 2))) fun v => by zq) (R.neg_respects (R.mul_respects him (R.eqv_refl _)))))
      (R.cos_neg _))

theorem npow_im_eqv {s : Cx} {σ τ : Q} (hre : R.Eqv s.re (R.ofQ σ)) (him : R.Eqv s.im (R.ofQ τ)) (n : Nat) :
    R.Eqv (npow s n).im (-(R.exp (-(R.ofQ σ * R.lnat n)) * R.sin (R.ofQ τ * R.lnat n))) :=
  R.eqv_trans (R.mul_respects (R.exp_respects (R.eqv_trans (RE.eqv [s.re, s.im, R.lnat n]
      (e1 := .neg (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.const 0)))))
      (e2 := .neg (.mul (.var 0) (.var 2))) fun v => by zq) (R.neg_respects (R.mul_respects hre (R.eqv_refl _)))))
    (R.eqv_trans (R.sin_respects (R.eqv_trans (RE.eqv [s.re, s.im, R.lnat n]
      (e1 := .neg (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.var 2))))
      (e2 := .neg (.mul (.var 1) (.var 2))) fun v => by zq) (R.neg_respects (R.mul_respects him (R.eqv_refl _)))))
      (R.sin_neg _)))
    (RE.eqv [R.exp (-(R.ofQ σ * R.lnat n)), R.sin (R.ofQ τ * R.lnat n)]
      (e1 := .mul (.var 0) (.neg (.var 1))) (e2 := .neg (.mul (.var 0) (.var 1))) fun v => by zq)

/-- **The term box**: under `tdOK`, `(n+1)^{−s} ∈ tdBox`. -/
theorem td_spec {s : Cx} {σ τ : Q} (hre : R.Eqv s.re (R.ofQ σ)) (him : R.Eqv s.im (R.ofQ τ)) (hσ : Q.Le 0 σ)
    (hτ : Q.Le 0 τ) {n : Nat} {d : TD} (h : tdOK σ τ n d = true) : InZB (npow s n) (tdBox τ d) := by
  simp only [tdOK, Bool.and_eq_true] at h
  obtain ⟨⟨hL, hM⟩, hT⟩ := h
  have hm := td_mod hσ hL hM
  have ht := td_trig hτ hL hT
  have hp1 : Q.Le 0 d.p1 := by
    simp only [tdM, Bool.and_eq_true, decide_eq_true_eq] at hM; exact hM.1.1.1.1.1
  have hre' := npow_re_eqv hre him n
  have him' := npow_im_eqv hre him n
  have hS1 := lo_enc hm.1 hm.2 hp1 ht.2.1
  have hS2 := hi_enc hm.1 hm.2 hp1 ht.2.2
  refine ⟨R.le_of_le_of_eqv (R.le_trans (R.ofQ_le (rdn_le _ _)) (lo_enc hm.1 hm.2 hp1 ht.1.1)) (R.eqv_symm hre'),
    R.le_of_eqv_of_le hre' (R.le_trans (hi_enc hm.1 hm.2 hp1 ht.1.2) (R.ofQ_le (rup_ge _ _))),
    R.le_of_le_of_eqv (R.le_trans (R.ofQ_le (rdn_le _ _)) (R.le_of_eqv_of_le (RE.eqv [] (e1 := .const (-encHi d.p1 d.p2 (tdSin τ d).2))
      (e2 := .neg (.const (encHi d.p1 d.p2 (tdSin τ d).2))) fun v => by zq) (R.neg_le_neg hS2))) (R.eqv_symm him'),
    R.le_of_eqv_of_le him' (R.le_trans (R.le_of_le_of_eqv (R.neg_le_neg hS1) (RE.eqv []
      (e1 := .neg (.const (encLo d.p1 d.p2 (tdSin τ d).1))) (e2 := .const (-encLo d.p1 d.p2 (tdSin τ d).1)) fun v => by zq))
      (R.ofQ_le (rup_ge _ _)))⟩

/-! ## Per-term checks against explicit boxes, and the partial sums -/

/-- `a ⊆ b`. -/
def zbSub (a b : ZBox) : Bool :=
  decide (Q.Le b.1.1 a.1.1) && decide (Q.Le a.1.2 b.1.2) && decide (Q.Le b.2.1 a.2.1) && decide (Q.Le a.2.2 b.2.2)

theorem inZB_sub {z : Cx} {a b : ZBox} (h : zbSub a b = true) (hz : InZB z a) : InZB z b := by
  simp only [zbSub, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  exact ⟨R.le_trans (R.ofQ_le h1) hz.1, R.le_trans hz.2.1 (R.ofQ_le h2), R.le_trans (R.ofQ_le h3) hz.2.2.1,
    R.le_trans hz.2.2.2 (R.ofQ_le h4)⟩

/-- **The per-term check**: the datum is valid and its box lies in the given box `b`. One kernel call per term. -/
def tchk (σ τ : Q) (n : Nat) (d : TD) (b : ZBox) : Bool := tdOK σ τ n d && zbSub (tdBox τ d) b

theorem tchk_spec {s : Cx} {σ τ : Q} (hre : R.Eqv s.re (R.ofQ σ)) (him : R.Eqv s.im (R.ofQ τ)) (hσ : Q.Le 0 σ)
    (hτ : Q.Le 0 τ) {n : Nat} {d : TD} {b : ZBox} (h : tchk σ τ n d b = true) : InZB (npow s n) b := by
  simp only [tchk, Bool.and_eq_true] at h
  exact inZB_sub h.2 (td_spec hre him hσ hτ h.1)

def zb0 : ZBox := ((0, 0), (0, 0))

/-- The sum of the given term boxes, `Σ_{n ≤ N}`. -/
def zbSumB (bs : List ZBox) : Nat → ZBox
  | 0 => bs.getD 0 zb0
  | N + 1 => zbAdd (zbSumB bs N) (bs.getD (N + 1) zb0)

/-- **The partial sum lies in `zbSumB`** once every term lies in its box. -/
theorem zsum_boxB {s : Cx} (bs : List ZBox) : ∀ N, (∀ n, n ≤ N → InZB (npow s n) (bs.getD n zb0)) →
    InZB (zsum s N) (zbSumB bs N)
  | 0, h => h 0 (Nat.le_refl 0)
  | N + 1, h => inZB_add (zsum_boxB bs N fun n hn => h n (Nat.le_succ_of_le hn)) (h (N + 1) (Nat.le_refl _))

end Cx

end TDLean.Constructive
