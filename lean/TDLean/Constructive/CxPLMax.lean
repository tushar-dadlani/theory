/-
Constructive analysis, wave 786: **the maximum modulus principle on a rectangle** (unconditional tool).

For a function `F` holomorphic on a closed rectangle `r` (in the sense of `HoloOn`), a bound `|F|² ≤ Y` on the
four sides holds on the whole rectangle (`Cx.max_mod_rect`). No zero-freeness and no case distinction on the
value of `Y` is used.

Route: Cauchy's estimate (`cauchy_est_holo`, wave 421) for the powers `F^(2n)` at a rational interior point `p`
gives `(|F(p)|²)ⁿ ≤ c · Yⁿ` with `c` independent of `n`; a Bernoulli inequality without division (`plBern`) turns
this into `|F(p)|² ≤ Y` (`plRoot`); rational interior points are dense in the rectangle (`plDense`, a rational
clamp), and `F` is uniformly continuous there (`ucs_of_deriv`).

* `Cx.plRoot` — `xⁿ ≤ c · Yⁿ` for every `n ≥ 1` gives `x ≤ Y` (`Y ≥ 0`, `c` any real).
* `Cx.plMaxInt` — the bound at rational interior points.
* `Cx.plDense` — rational interior points with a uniform margin approximate every point of the rectangle.
* `Cx.max_mod_rect` — **the maximum modulus principle on a rectangle**, Euclidean form.

Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxCauchyEst
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Real numbers: a root-free comparison of powers -/

theorem plGapQ (a : Q) (g : Nat) :
    Q.Eqv ((a + invSucc (4 * g + 3)) + invSucc (2 * g + 1)) ((a + invSucc g) + -invSucc (4 * g + 3)) := by
  unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, invSucc, Int.natCast_mul]
  push_cast; iring

/-- A strict inequality between reals has a rational gap `1/(j+1)`. -/
theorem plGap {x y : R} (h : R.Lt x y) : ∃ j : Nat, R.Le (x + R.ofQ (invSucc j)) y := by
  refine ⟨2 * h.gapIdx + 1, ?_⟩
  have hu : R.Le x (R.ofQ (x.seq (4 * h.gapIdx + 3)) + R.ofQ (invSucc (4 * h.gapIdx + 3))) :=
    R.upper_seq x (4 * h.gapIdx + 3)
  have hl : R.Le (R.ofQ (y.seq (4 * h.gapIdx + 3)) + -R.ofQ (invSucc (4 * h.gapIdx + 3))) y :=
    R.lower_seq y (4 * h.gapIdx + 3)
  have hg : Q.Le (x.seq (4 * h.gapIdx + 3) + invSucc h.gapIdx) (y.seq (4 * h.gapIdx + 3)) :=
    h.gap (by omega) (by omega)
  have e : R.Eqv ((R.ofQ (x.seq (4 * h.gapIdx + 3)) + R.ofQ (invSucc (4 * h.gapIdx + 3))) +
      R.ofQ (invSucc (2 * h.gapIdx + 1)))
      (R.ofQ (x.seq (4 * h.gapIdx + 3) + invSucc h.gapIdx) + -R.ofQ (invSucc (4 * h.gapIdx + 3))) :=
    RE.eqv [] (e1 := .add (.add (.const (x.seq (4 * h.gapIdx + 3))) (.const (invSucc (4 * h.gapIdx + 3))))
        (.const (invSucc (2 * h.gapIdx + 1))))
      (e2 := .add (.const (x.seq (4 * h.gapIdx + 3) + invSucc h.gapIdx))
        (.neg (.const (invSucc (4 * h.gapIdx + 3))))) fun v => by
        simp only [RE.ev]; exact plGapQ _ _
  exact R.le_trans (R.add_le_add hu (R.le_refl _)) (R.le_trans (R.le_of_eqv e)
    (R.le_trans (R.add_le_add (R.ofQ_le hg) (R.le_refl _)) hl))

/-- **Bernoulli, without division**: `aⁿ⁺¹ + (n+1) e aⁿ ≤ (a + e)ⁿ⁺¹` for `a, e ≥ 0`. -/
theorem plBern {a e : R} (ha : R.Le (R.ofQ 0) a) (he : R.Le (R.ofQ 0) e) :
    ∀ N, R.Le (R.pw a (N + 1) + R.ofQ (mq (N + 1)) * (e * R.pw a N)) (R.pw (a + e) (N + 1))
  | 0 => R.le_of_eqv (RE.eqv [a, e]
      (e1 := .add (.mul (.const 1) (.var 0)) (.mul (.const (mq (0 + 1))) (.mul (.var 1) (.const 1))))
      (e2 := .mul (.const 1) (.add (.var 0) (.var 1))) fun v => by qr2)
  | N + 1 => by
    have hae : R.Le (R.ofQ 0) (a + e) := R.add_nonneg' ha he
    have ih : R.Le (R.pw a N * a + R.ofQ (mq (N + 1)) * (e * R.pw a N)) (R.pw (a + e) (N + 1)) :=
      plBern ha he N
    have i1 : R.Le ((R.pw a N * a + R.ofQ (mq (N + 1)) * (e * R.pw a N)) * (a + e))
        (R.pw (a + e) (N + 1) * (a + e)) := R.mul_le_mul_nonneg ih hae
    have hD : R.Le (R.ofQ 0) ((R.ofQ (mq (N + 1)) * (e * R.pw a N)) * e) :=
      R.mul_nonneg (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.mul_nonneg he (R.pw_nonneg ha N))) he
    have hstep : R.Le ((R.pw a N * a) * a + (R.ofQ (mq (N + 1)) + R.ofQ 1) * (e * (R.pw a N * a)))
        ((R.pw a N * a + R.ofQ (mq (N + 1)) * (e * R.pw a N)) * (a + e)) :=
      R.le_of_sub_nonneg (R.le_of_le_of_eqv hD (RE.eqv [R.pw a N, a, e, R.ofQ (mq (N + 1))]
        (e1 := .mul (.mul (.var 3) (.mul (.var 2) (.var 0))) (.var 2))
        (e2 := .add (.mul (.add (.mul (.var 0) (.var 1)) (.mul (.var 3) (.mul (.var 2) (.var 0))))
            (.add (.var 1) (.var 2)))
          (.neg (.add (.mul (.mul (.var 0) (.var 1)) (.var 1))
            (.mul (.add (.var 3) (.const 1)) (.mul (.var 2) (.mul (.var 0) (.var 1)))))))
        fun v => by qr2))
    change R.Le ((R.pw a N * a) * a + R.ofQ (mq (N + 1 + 1)) * (e * (R.pw a N * a)))
      (R.pw (a + e) (N + 1) * (a + e))
    exact R.le_trans (R.le_trans (R.add_le_add (R.le_refl _)
      (R.le_of_eqv (R.mul_respects (mq_succ_eqv' (N + 1)) (R.eqv_refl _)))) hstep) i1

theorem plRootQ (j K B : Nat) (t : Q) :
    Q.Eqv (mq K * (t * mq B) + -(mq (j * (K * B + 1) + K * B + 1) * (invSucc j * t))) (0 + -t) := by
  unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, mq, ofInt, invSucc,
    Int.natCast_mul, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]
  push_cast; iring

/-- **A comparison of powers gives a comparison of bases**: if `xⁿ ≤ c · Yⁿ` for every `n ≥ 1`, with `Y ≥ 0`
and `c` any real, then `x ≤ Y`. -/
theorem plRoot {x Y c : R} (hY : R.Le (R.ofQ 0) Y)
    (h : ∀ N, R.Le (R.pw x (N + 1)) (c * R.pw Y (N + 1))) : R.Le x Y :=
  R.le_of_not_lt fun hlt => by
    obtain ⟨j, hj⟩ := plGap hlt
    have hK : R.Le c (R.ofQ (mq (R.bound c))) := R.le_trans (R.le_abs_self' c) (R.abs_le_bound c)
    have hB : R.Le Y (R.ofQ (mq (R.bound Y))) := R.le_trans (R.le_abs_self' Y) (R.abs_le_bound Y)
    generalize R.bound c = K at hK
    generalize R.bound Y = B at hB
    have hd0 : R.Le (R.ofQ 0) (R.ofQ (invSucc j)) := R.ofQ_le (invSucc_nonneg j)
    have hT : R.Le (R.ofQ 0) (R.pw Y (j * (K * B + 1) + K * B)) := R.pw_nonneg hY _
    have hU : R.Le (R.pw x (j * (K * B + 1) + K * B + 1))
        (R.ofQ (mq K) * (R.pw Y (j * (K * B + 1) + K * B) * R.ofQ (mq B))) :=
      R.le_trans (h (j * (K * B + 1) + K * B))
        (R.le_trans (R.mul_le_mul_nonneg hK (R.pw_nonneg hY (j * (K * B + 1) + K * B + 1)))
          (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg K)) (R.mul_le_mul_left' hT hB)))
    have hbern : R.Le (R.pw Y (j * (K * B + 1) + K * B + 1) +
        R.ofQ (mq (j * (K * B + 1) + K * B + 1)) * (R.ofQ (invSucc j) * R.pw Y (j * (K * B + 1) + K * B)))
        (R.pw (Y + R.ofQ (invSucc j)) (j * (K * B + 1) + K * B + 1)) := plBern hY hd0 _
    have hmono : R.Le (R.pw (Y + R.ofQ (invSucc j)) (j * (K * B + 1) + K * B + 1))
        (R.pw x (j * (K * B + 1) + K * B + 1)) := R.pw_mono (R.add_nonneg' hY hd0) hj _
    have hL : R.Le (R.ofQ (mq (j * (K * B + 1) + K * B + 1)) *
        (R.ofQ (invSucc j) * R.pw Y (j * (K * B + 1) + K * B))) (R.pw x (j * (K * B + 1) + K * B + 1)) :=
      R.le_trans (R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv
        [R.ofQ (mq (j * (K * B + 1) + K * B + 1)) * (R.ofQ (invSucc j) * R.pw Y (j * (K * B + 1) + K * B))]
        (e1 := .var 0) (e2 := .add (.const 0) (.var 0)) fun v => by qr2))
        (R.add_le_add (R.pw_nonneg hY (j * (K * B + 1) + K * B + 1)) (R.le_refl _))) hbern) hmono
    have hT0 : R.Le (R.pw Y (j * (K * B + 1) + K * B)) (R.ofQ 0) :=
      R.le_of_sub_nonneg (R.le_of_le_of_eqv (R.sub_nonneg (R.le_trans hL hU))
        (RE.eqv [R.pw Y (j * (K * B + 1) + K * B)]
          (e1 := .add (.mul (.const (mq K)) (.mul (.var 0) (.const (mq B))))
            (.neg (.mul (.const (mq (j * (K * B + 1) + K * B + 1))) (.mul (.const (invSucc j)) (.var 0)))))
          (e2 := .add (.const 0) (.neg (.var 0))) fun v => by
            simp only [RE.ev]; exact plRootQ j K B _))
    have hx0 : R.Le (R.pw x (j * (K * B + 1) + K * B + 1)) (R.ofQ 0) :=
      R.le_trans hU (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg K))
        (R.mul_le_mul_nonneg hT0 (R.ofQ_le (ofInt_nonneg B))))
        (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq K)) (.mul (.const 0) (.const (mq B))))
          (e2 := .const 0) fun v => by qr2)))
    have hdx : R.Le (R.ofQ (invSucc j)) x :=
      R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc j))
        (e2 := .add (.const 0) (.const (invSucc j))) fun v => by qrp))
        (R.add_le_add hY (R.le_refl _))) hj
    have hpos : R.Le (R.ofQ (Q.qpw (invSucc j) (j * (K * B + 1) + K * B + 1))) (R.ofQ 0) :=
      R.le_trans (R.le_of_eqv (R.eqv_symm (pw_ofQ (invSucc j) (j * (K * B + 1) + K * B + 1))))
        (R.le_trans (R.pw_mono hd0 hdx (j * (K * B + 1) + K * B + 1)) hx0)
    exact Q.not_lt_of_le (R.ofQ_le_reflect hpos)
      (qpw_pos (qpos_of_num (a := invSucc j) (show (0 : Int) < 1 by decide)) (j * (K * B + 1) + K * B + 1))

/-! ## Powers of a holomorphic function -/

/-- `‖u²‖ ≤ 2|u|²` (the norm is the 1-norm). -/
theorem plNormSqr (u : Cx) : R.Le (norm (u * u)) (normSq u + normSq u) := by
  have h1 : R.Le (R.abs (u.re * u.re + -(u.im * u.im))) (u.re * u.re + u.im * u.im) :=
    R.abs_le_of_both
      (R.le_of_sub_nonneg (R.le_of_le_of_eqv
        (R.add_nonneg' (R.mul_self_nonneg u.im) (R.mul_self_nonneg u.im))
        (RE.eqv [u.re, u.im] (e1 := .add (.mul (.var 1) (.var 1)) (.mul (.var 1) (.var 1)))
          (e2 := .add (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))
            (.neg (.add (.mul (.var 0) (.var 0)) (.neg (.mul (.var 1) (.var 1))))))
          fun v => by qring)))
      (R.le_of_sub_nonneg (R.le_of_le_of_eqv
        (R.add_nonneg' (R.mul_self_nonneg u.re) (R.mul_self_nonneg u.re))
        (RE.eqv [u.re, u.im] (e1 := .add (.mul (.var 0) (.var 0)) (.mul (.var 0) (.var 0)))
          (e2 := .add (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))
            (.neg (.neg (.add (.mul (.var 0) (.var 0)) (.neg (.mul (.var 1) (.var 1)))))))
          fun v => by qring)))
  have h2 : R.Le (R.abs (u.re * u.im + u.im * u.re)) (u.re * u.re + u.im * u.im) :=
    R.abs_le_of_both
      (R.le_of_sub_nonneg (R.le_of_le_of_eqv (R.mul_self_nonneg (u.re + -u.im))
        (RE.eqv [u.re, u.im] (e1 := .mul (.add (.var 0) (.neg (.var 1))) (.add (.var 0) (.neg (.var 1))))
          (e2 := .add (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))
            (.neg (.add (.mul (.var 0) (.var 1)) (.mul (.var 1) (.var 0)))))
          fun v => by qring)))
      (R.le_of_sub_nonneg (R.le_of_le_of_eqv (R.mul_self_nonneg (u.re + u.im))
        (RE.eqv [u.re, u.im] (e1 := .mul (.add (.var 0) (.var 1)) (.add (.var 0) (.var 1)))
          (e2 := .add (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))
            (.neg (.neg (.add (.mul (.var 0) (.var 1)) (.mul (.var 1) (.var 0))))))
          fun v => by qring)))
  exact R.add_le_add h1 h2

/-- Powers of a holomorphic function are holomorphic. -/
theorem plHoloPow {D : Cx → Prop} {F : (z : Cx) → D z → Cx} (hF : HoloOn D F) :
    ∀ n, HoloOn D (fun z hz => pow (F z hz) n)
  | 0 => holo_const (ofR (R.ofQ 1)) (norm_le_cxM _)
  | n + 1 => holo_mul (plHoloPow hF n) hF

/-- **The maximum principle at rational interior points**: a bound `|F|² ≤ Y` on the four sides holds at
every rational point with a rational margin to the sides. -/
theorem plMaxInt {F : Cx → Cx} (hFe : ∀ {a b : Cx}, Eqv a b → Eqv (F a) (F b)) {r : Rct} {M : Nat}
    (hM : r.Bd M) (hM1 : 1 ≤ M) (hH : HoloOn r.In (fun z _ => F z)) {px py : Q} {E0 : Nat}
    (hpx : Q.Le (Q.abs px) (mq M)) (hpy : Q.Le (Q.abs py) (mq M))
    (hx1 : Q.Lt r.x1 (px + -invSucc E0)) (hx2 : Q.Lt (px + invSucc E0) r.x2)
    (hy1 : Q.Lt r.y1 (py + -invSucc E0)) (hy2 : Q.Lt (py + invSucc E0) r.y2) {Y : R}
    (hb : ∀ t, R.Le (normSq (F (hp r.y1 r.x1 r.x2 t))) Y ∧ R.Le (normSq (F (hp r.y2 r.x1 r.x2 t))) Y ∧
      R.Le (normSq (F (vp r.x1 r.y1 r.y2 t))) Y ∧ R.Le (normSq (F (vp r.x2 r.y1 r.y2 t))) Y) :
    R.Le (normSq (F (ctr px py))) Y := by
  have hY : R.Le (R.ofQ 0) Y := R.le_trans (normSq_nonneg _) (hb (R.ofQ 0)).1
  refine plRoot (c := (R.ofQ (mq 2) * R.ofQ (mq (2 * (E0 + 1)))) *
    (R.ofQ (Q.abs (r.x2 - r.x1)) + R.ofQ (Q.abs (r.y2 - r.y1)))) hY fun N => ?_
  have hGe : ∀ {a b : Cx}, Eqv a b →
      Eqv (pow (F a) (N + 1) * pow (F a) (N + 1)) (pow (F b) (N + 1) * pow (F b) (N + 1)) :=
    fun h => mul_respects (pow_respects (hFe h) _) (pow_respects (hFe h) _)
  have hGH : HoloOn r.In (fun z _ => pow (F z) (N + 1) * pow (F z) (N + 1)) :=
    holo_mul (plHoloPow hH (N + 1)) (plHoloPow hH (N + 1))
  have hside : ∀ z : Cx, R.Le (normSq (F z)) Y →
      R.Le (norm (pow (F z) (N + 1) * pow (F z) (N + 1))) (R.pw Y (N + 1) + R.pw Y (N + 1)) := fun z hz =>
    have hp1 : R.Le (normSq (pow (F z) (N + 1))) (R.pw Y (N + 1)) :=
      R.le_of_eqv_of_le (normSq_pow (F z) (N + 1)) (R.pw_mono (normSq_nonneg _) hz (N + 1))
    R.le_trans (plNormSqr _) (R.add_le_add hp1 hp1)
  have hC : R.Le (R.ofQ 0) (R.pw Y (N + 1) + R.pw Y (N + 1)) :=
    R.add_nonneg' (R.pw_nonneg hY _) (R.pw_nonneg hY _)
  have hce : R.Le (norm (pow (F (ctr px py)) (N + 1) * pow (F (ctr px py)) (N + 1)))
      (((R.pw Y (N + 1) + R.pw Y (N + 1)) * R.ofQ (mq (2 * (E0 + 1)))) *
        (R.ofQ (Q.abs (r.x2 - r.x1)) + R.ofQ (Q.abs (r.y2 - r.y1)))) :=
    cauchy_est_holo (F := fun z => pow (F z) (N + 1) * pow (F z) (N + 1)) hGe hM hM1 hGH hpx hpy
      hx1 hx2 hy1 hy2 hC
      (fun t => ⟨hside _ (hb t).1, hside _ (hb t).2.1, hside _ (hb t).2.2.1, hside _ (hb t).2.2.2⟩)
  have h1 : R.Le (R.pw (normSq (F (ctr px py))) (N + 1))
      (norm (pow (F (ctr px py)) (N + 1) * pow (F (ctr px py)) (N + 1))) :=
    R.le_of_eqv_of_le (R.eqv_symm (normSq_pow _ _)) (normSq_le_norm_sqr _)
  refine R.le_trans h1 (R.le_trans hce (R.le_of_eqv ?_))
  exact RE.eqv [R.pw Y (N + 1), R.ofQ (mq (2 * (E0 + 1))),
      R.ofQ (Q.abs (r.x2 - r.x1)) + R.ofQ (Q.abs (r.y2 - r.y1))]
    (e1 := .mul (.mul (.add (.var 0) (.var 0)) (.var 1)) (.var 2))
    (e2 := .mul (.mul (.mul (.const (mq 2)) (.var 1)) (.var 2)) (.var 0)) fun v => by qr2

/-! ## Rational interior points are dense in a rectangle -/

/-- A linear inequality between rationals, from a nonnegative real slack. -/
theorem plQle {u w : Q} {D : R} (hD : R.Le (R.ofQ 0) D) (e : R.Eqv D (R.ofQ w + -R.ofQ u)) : Q.Le u w :=
  R.ofQ_le_reflect (R.le_of_sub_nonneg (R.le_of_le_of_eqv hD e))

theorem plMargL {a p e : Q} (he : Q.Lt 0 e) (h : Q.Le (a + (e + e)) p) : Q.Lt a (p + -e) :=
  Q.lt_of_not_le fun hc => Q.not_lt_of_le
    (plQle (u := e) (w := 0) (R.add_nonneg' (R.sub_nonneg (R.ofQ_le hc)) (R.sub_nonneg (R.ofQ_le h)))
      (RE.eqv [] (e1 := .add (.add (.const a) (.neg (.const (p + -e))))
          (.add (.const p) (.neg (.const (a + (e + e))))))
        (e2 := .add (.const 0) (.neg (.const e))) fun v => by qr2)) he

theorem plMargR {b p e : Q} (he : Q.Lt 0 e) (h : Q.Le p (b + -(e + e))) : Q.Lt (p + e) b :=
  Q.lt_of_not_le fun hc => Q.not_lt_of_le
    (plQle (u := e) (w := 0) (R.add_nonneg' (R.sub_nonneg (R.ofQ_le hc)) (R.sub_nonneg (R.ofQ_le h)))
      (RE.eqv [] (e1 := .add (.add (.const (p + e)) (.neg (.const b)))
          (.add (.const (b + -(e + e))) (.neg (.const p))))
        (e2 := .add (.const 0) (.neg (.const e))) fun v => by qr2)) he

theorem plMaxLe {a b c : Q} (h1 : Q.Le a c) (h2 : Q.Le b c) : Q.Le (Q.max a b) c := by
  unfold Q.max; split <;> assumption

theorem plLeMin {a b c : Q} (h1 : Q.Le c a) (h2 : Q.Le c b) : Q.Le c (Q.min a b) := by
  unfold Q.min; split <;> assumption

/-- The rational clamp: a rational `q` within `e` of `[a, b]` is moved into `[a + 2e, b − 2e]` by at most
`3e`. -/
theorem plClamp {a b q e : Q} (he : Q.Le 0 e) (g1 : Q.Le a (q + e)) (g2 : Q.Le q (b + e))
    (hw : Q.Le (a + ((e + e) + (e + e))) b) :
    ∃ p : Q, (Q.Le (a + (e + e)) p ∧ Q.Le p (b + -(e + e))) ∧
      (Q.Le p (q + (e + (e + e))) ∧ Q.Le (q + -(e + (e + e))) p) := by
  have h3e : Q.Le 0 (e + (e + e)) := Q.add_nonneg he (Q.add_nonneg he he)
  have hab : Q.Le (a + (e + e)) (b + -(e + e)) :=
    plQle (R.sub_nonneg (R.ofQ_le hw))
      (RE.eqv [] (e1 := .add (.const b) (.neg (.const (a + ((e + e) + (e + e))))))
        (e2 := .add (.const (b + -(e + e))) (.neg (.const (a + (e + e))))) fun v => by qr2)
  have haq : Q.Le (a + (e + e)) (q + (e + (e + e))) :=
    plQle (R.sub_nonneg (R.ofQ_le g1))
      (RE.eqv [] (e1 := .add (.const (q + e)) (.neg (.const a)))
        (e2 := .add (.const (q + (e + (e + e)))) (.neg (.const (a + (e + e))))) fun v => by qr2)
  have hq3 : Q.Le (q + -(e + (e + e))) q :=
    plQle (R.sub_nonneg (R.ofQ_le h3e))
      (RE.eqv [] (e1 := .add (.const (e + (e + e))) (.neg (.const 0)))
        (e2 := .add (.const q) (.neg (.const (q + -(e + (e + e)))))) fun v => by qr2)
  have hb3 : Q.Le (q + -(e + (e + e))) (b + -(e + e)) :=
    plQle (R.sub_nonneg (R.ofQ_le g2))
      (RE.eqv [] (e1 := .add (.const (b + e)) (.neg (.const q)))
        (e2 := .add (.const (b + -(e + e))) (.neg (.const (q + -(e + (e + e)))))) fun v => by qr2)
  exact ⟨Q.max (Q.min q (b + -(e + e))) (a + (e + e)),
    ⟨Q.le_max_right _ _, plMaxLe (Q.min_le_right _ _) hab⟩,
    plMaxLe (Q.le_trans (Q.min_le_left _ _) (Q.le_add_of_nonneg_right h3e)) haq,
    Q.le_trans (plLeMin hq3 hb3) (Q.le_max_left _ _)⟩

/-- A real `x` in `[a, b]` is within `4/(E+1)` of a rational `p` in `[a, b]` whose distance to both ends is
more than `1/(E+1)`, as soon as the interval is at least `4/(E+1)` long. -/
theorem plApprox {a b : Q} {x : R} (h1 : R.Le (R.ofQ a) x) (h2 : R.Le x (R.ofQ b)) {E : Nat}
    (hw : Q.Le (a + ((invSucc E + invSucc E) + (invSucc E + invSucc E))) b) :
    ∃ p : Q, (Q.Le a p ∧ Q.Le p b) ∧ (Q.Lt a (p + -invSucc E) ∧ Q.Lt (p + invSucc E) b) ∧
      R.Le (R.abs (x + -R.ofQ p)) (R.ofQ ((invSucc E + invSucc E) + (invSucc E + invSucc E))) := by
  have he0 : Q.Le 0 (invSucc E) := invSucc_nonneg E
  have he : Q.Lt 0 (invSucc E) := qpos_of_num (a := invSucc E) (show (0 : Int) < 1 by decide)
  have g1 : Q.Le a (x.seq E + invSucc E) :=
    plQle (R.sub_nonneg (R.le_trans h1 (R.upper_seq x E)))
      (RE.eqv [] (e1 := .add (.add (.const (x.seq E)) (.const (invSucc E))) (.neg (.const a)))
        (e2 := .add (.const (x.seq E + invSucc E)) (.neg (.const a))) fun v => by qr2)
  have g2 : Q.Le (x.seq E) (b + invSucc E) :=
    plQle (R.sub_nonneg (R.le_trans (R.lower_seq x E) h2))
      (RE.eqv [] (e1 := .add (.const b) (.neg (.add (.const (x.seq E)) (.neg (.const (invSucc E))))))
        (e2 := .add (.const (b + invSucc E)) (.neg (.const (x.seq E)))) fun v => by qr2)
  obtain ⟨p, ⟨F1, F2⟩, F3, F4⟩ := plClamp he0 g1 g2 hw
  have hap : Q.Le a p := Q.le_trans (Q.le_add_of_nonneg_right (Q.add_nonneg he0 he0)) F1
  have hbb : Q.Le (b + -(invSucc E + invSucc E)) b :=
    plQle (R.sub_nonneg (R.ofQ_le (Q.add_nonneg he0 he0)))
      (RE.eqv [] (e1 := .add (.const (invSucc E + invSucc E)) (.neg (.const 0)))
        (e2 := .add (.const b) (.neg (.const (b + -(invSucc E + invSucc E))))) fun v => by qr2)
  have hrd : R.Le (R.abs (x + -R.ofQ (x.seq E))) (R.ofQ (invSucc E)) := R.abs_sub_reading x E
  have hu : R.Le (x + -R.ofQ p) (R.ofQ ((invSucc E + invSucc E) + (invSucc E + invSucc E))) :=
    R.le_of_sub_nonneg (R.le_of_le_of_eqv
      (R.add_nonneg' (R.sub_nonneg (R.le_trans (R.le_abs_self' _) hrd)) (R.sub_nonneg (R.ofQ_le F4)))
      (RE.eqv [x] (e1 := .add (.add (.const (invSucc E)) (.neg (.add (.var 0) (.neg (.const (x.seq E))))))
          (.add (.const p) (.neg (.const (x.seq E + -(invSucc E + (invSucc E + invSucc E)))))))
        (e2 := .add (.const ((invSucc E + invSucc E) + (invSucc E + invSucc E)))
          (.neg (.add (.var 0) (.neg (.const p))))) fun v => by qr2))
  have hl : R.Le (-(x + -R.ofQ p)) (R.ofQ ((invSucc E + invSucc E) + (invSucc E + invSucc E))) :=
    R.le_of_sub_nonneg (R.le_of_le_of_eqv
      (R.add_nonneg' (R.sub_nonneg (R.le_trans (R.neg_le_abs _) hrd)) (R.sub_nonneg (R.ofQ_le F3)))
      (RE.eqv [x] (e1 := .add (.add (.const (invSucc E)) (.neg (.neg (.add (.var 0) (.neg (.const (x.seq E)))))))
          (.add (.const (x.seq E + (invSucc E + (invSucc E + invSucc E)))) (.neg (.const p))))
        (e2 := .add (.const ((invSucc E + invSucc E) + (invSucc E + invSucc E)))
          (.neg (.neg (.add (.var 0) (.neg (.const p)))))) fun v => by qr2))
  exact ⟨p, ⟨hap, Q.le_trans F2 hbb⟩, ⟨plMargL he F1, plMargR he F2⟩, R.abs_le_of_both hu hl⟩

theorem plFour (n : Nat) :
    Q.Eqv ((invSucc (2 * (2 * n + 1) + 1) + invSucc (2 * (2 * n + 1) + 1)) +
      (invSucc (2 * (2 * n + 1) + 1) + invSucc (2 * (2 * n + 1) + 1))) (invSucc n) :=
  Q.eqv_trans (Q.add_respects (Q.invSucc_double (2 * n + 1)) (Q.invSucc_double (2 * n + 1)))
    (Q.invSucc_double n)

/-- A strict inequality between rationals has a gap `1/(G+1)`. -/
theorem plGapLt {a b : Q} (h : Q.Lt a b) : ∃ G : Nat, Q.Le (a + invSucc G) b :=
  ⟨6 * a.den * b.den, Q.le_trans (Q.add_le_add (Q.le_refl a)
    (Q.le_trans (Q.le_trans (Q.le_add_of_nonneg_right (invSucc_nonneg _))
      (Q.le_add_of_nonneg_right (invSucc_nonneg _))) (three_le_six _))) (Q.le_of_lt (Q.gap_frac h))⟩

/-- One coordinate of `plDense`. -/
theorem plDense1 {a b : Q} {G m : Nat} (hG : Q.Le (a + invSucc G) b) (hm : G ≤ 2 * m + 1) {x : R}
    (h1 : R.Le (R.ofQ a) x) (h2 : R.Le x (R.ofQ b)) :
    ∃ p : Q, (Q.Le a p ∧ Q.Le p b) ∧
      (Q.Lt a (p + -invSucc (2 * (2 * (2 * m + 1) + 1) + 1)) ∧
        Q.Lt (p + invSucc (2 * (2 * (2 * m + 1) + 1) + 1)) b) ∧
      R.Le (R.abs (x + -R.ofQ p)) (R.ofQ (invSucc (2 * m + 1))) := by
  have hw : Q.Le (a + ((invSucc (2 * (2 * (2 * m + 1) + 1) + 1) + invSucc (2 * (2 * (2 * m + 1) + 1) + 1)) +
      (invSucc (2 * (2 * (2 * m + 1) + 1) + 1) + invSucc (2 * (2 * (2 * m + 1) + 1) + 1)))) b :=
    Q.le_trans (Q.add_le_add (Q.le_refl a)
      (Q.le_trans (Q.le_of_eqv (plFour (2 * m + 1))) (invSucc_anti hm))) hG
  obtain ⟨p, hp1, hp2, hp3⟩ := plApprox h1 h2 hw
  exact ⟨p, hp1, hp2, R.le_trans hp3 (R.ofQ_le (Q.le_of_eqv (plFour (2 * m + 1))))⟩

/-- **Rational interior points are dense, with a uniform margin**: for every `W` there is a margin
`1/(E0+1)` such that every point of the rectangle is within `1/(W+1)` (in the 1-norm) of a rational point of
the rectangle whose distance to the four sides is more than `1/(E0+1)`. -/
theorem plDense (r : Rct) (W : Nat) : ∃ E0 : Nat, ∀ z : Cx, r.In z → ∃ px py : Q, r.In (ctr px py) ∧
    (Q.Lt r.x1 (px + -invSucc E0) ∧ Q.Lt (px + invSucc E0) r.x2) ∧
    (Q.Lt r.y1 (py + -invSucc E0) ∧ Q.Lt (py + invSucc E0) r.y2) ∧
    R.Le (norm (z + -ctr px py)) (R.ofQ (invSucc W)) := by
  obtain ⟨Gx, hGx⟩ := plGapLt r.hx
  obtain ⟨Gy, hGy⟩ := plGapLt r.hy
  refine ⟨2 * (2 * (2 * (W + Gx + Gy) + 1) + 1) + 1, fun z hz => ?_⟩
  obtain ⟨px, hx, hmx, hdx⟩ := plDense1 (m := W + Gx + Gy) hGx (by omega) hz.1.1 hz.1.2
  obtain ⟨py, hy, hmy, hdy⟩ := plDense1 (m := W + Gx + Gy) hGy (by omega) hz.2.1 hz.2.2
  have hn : R.Le (norm (z + -ctr px py))
      (R.ofQ (invSucc (2 * (W + Gx + Gy) + 1)) + R.ofQ (invSucc (2 * (W + Gx + Gy) + 1))) :=
    R.add_le_add hdx hdy
  exact ⟨px, py, ⟨⟨R.ofQ_le hx.1, R.ofQ_le hx.2⟩, ⟨R.ofQ_le hy.1, R.ofQ_le hy.2⟩⟩, hmx, hmy,
    R.le_trans hn (R.le_trans (R.le_of_eqv R.ofQ_add) (R.ofQ_le (Q.le_trans
      (Q.le_of_eqv (Q.invSucc_double (W + Gx + Gy))) (invSucc_anti (by omega)))))⟩

/-- Every rectangle has a natural bound. -/
theorem plBd (r : Rct) : ∃ M : Nat, r.Bd M ∧ 1 ≤ M := by
  have h1 := abs_le_floor_succ r.x1
  have h2 := abs_le_floor_succ r.x2
  have h3 := abs_le_floor_succ r.y1
  have h4 := abs_le_floor_succ r.y2
  generalize r.x1.num.natAbs / r.x1.den + 1 = A1 at h1
  generalize r.x2.num.natAbs / r.x2.den + 1 = A2 at h2
  generalize r.y1.num.natAbs / r.y1.den + 1 = A3 at h3
  generalize r.y2.num.natAbs / r.y2.den + 1 = A4 at h4
  exact ⟨A1 + A2 + A3 + A4 + 1,
    ⟨Q.le_trans h1 (ofInt_le (Int.ofNat_le.2 (by omega))), Q.le_trans h2 (ofInt_le (Int.ofNat_le.2 (by omega))),
      Q.le_trans h3 (ofInt_le (Int.ofNat_le.2 (by omega))), Q.le_trans h4 (ofInt_le (Int.ofNat_le.2 (by omega)))⟩,
    by omega⟩

/-! ## The maximum modulus principle -/

/-- `|a|² − |b|²` is Lipschitz in `a − b` on a ball. -/
theorem plNsqLip {a b : Cx} {B : Nat} (ha : R.Le (norm a) (R.ofQ (mq B))) (hb : R.Le (norm b) (R.ofQ (mq B))) :
    R.Le (R.abs (normSq a + -normSq b)) (R.ofQ (mq (2 * B)) * norm (a + -b)) := by
  have e : R.Eqv (normSq a + -normSq b)
      ((a.re + -b.re) * (a.re + b.re) + (a.im + -b.im) * (a.im + b.im)) :=
    RE.eqv [a.re, a.im, b.re, b.im]
      (e1 := .add (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))
        (.neg (.add (.mul (.var 2) (.var 2)) (.mul (.var 3) (.var 3)))))
      (e2 := .add (.mul (.add (.var 0) (.neg (.var 2))) (.add (.var 0) (.var 2)))
        (.mul (.add (.var 1) (.neg (.var 3))) (.add (.var 1) (.var 3)))) fun v => by qring
  have hs : ∀ {u w : R}, R.Le (R.abs u) (R.ofQ (mq B)) → R.Le (R.abs w) (R.ofQ (mq B)) →
      R.Le (R.abs (u + w)) (R.ofQ (mq (2 * B))) := fun hu hw =>
    R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add hu hw)
      (R.le_of_eqv (R.eqv_trans R.ofQ_add (R.ofQ_eqv (by
        unfold Q.Eqv; simp only [add_num, add_den, mq, ofInt]; push_cast; iring)))))
  have hre : R.Le (R.abs ((a.re + -b.re) * (a.re + b.re))) (R.ofQ (mq (2 * B)) * R.abs (a.re + -b.re)) :=
    R.le_of_eqv_of_le (R.abs_respects (R.mul_comm _ _))
      (R.abs_mul_le_of (ofInt_nonneg (2 * B))
        (hs (R.le_trans (abs_re_le a) ha) (R.le_trans (abs_re_le b) hb)))
  have him : R.Le (R.abs ((a.im + -b.im) * (a.im + b.im))) (R.ofQ (mq (2 * B)) * R.abs (a.im + -b.im)) :=
    R.le_of_eqv_of_le (R.abs_respects (R.mul_comm _ _))
      (R.abs_mul_le_of (ofInt_nonneg (2 * B))
        (hs (R.le_trans (abs_im_le a) ha) (R.le_trans (abs_im_le b) hb)))
  have e2 : R.Eqv (R.ofQ (mq (2 * B)) * R.abs (a.re + -b.re) + R.ofQ (mq (2 * B)) * R.abs (a.im + -b.im))
      (R.ofQ (mq (2 * B)) * norm (a + -b)) :=
    RE.eqv [R.abs (a.re + -b.re), R.abs (a.im + -b.im), R.ofQ (mq (2 * B))]
      (e1 := .add (.mul (.var 2) (.var 0)) (.mul (.var 2) (.var 1)))
      (e2 := .mul (.var 2) (.add (.var 0) (.var 1))) fun v => by qring
  exact R.le_trans (R.le_of_eqv (R.abs_respects e)) (R.le_trans (R.abs_add_le _ _)
    (R.le_trans (R.add_le_add hre him) (R.le_of_eqv e2)))

/-- **The maximum modulus principle on a rectangle** (Euclidean form): for `F` holomorphic on the closed
rectangle `r`, a bound `|F|² ≤ Y` on the four sides holds on all of `r`. -/
theorem max_mod_rect {F : Cx → Cx} (hFe : ∀ {a b : Cx}, Eqv a b → Eqv (F a) (F b)) {r : Rct}
    (hH : HoloOn r.In (fun z _ => F z)) {Y : R}
    (hB : ∀ x : R, R.Le (R.ofQ r.x1) x → R.Le x (R.ofQ r.x2) → R.Le (normSq (F ⟨x, R.ofQ r.y1⟩)) Y)
    (hT : ∀ x : R, R.Le (R.ofQ r.x1) x → R.Le x (R.ofQ r.x2) → R.Le (normSq (F ⟨x, R.ofQ r.y2⟩)) Y)
    (hL : ∀ y : R, R.Le (R.ofQ r.y1) y → R.Le y (R.ofQ r.y2) → R.Le (normSq (F ⟨R.ofQ r.x1, y⟩)) Y)
    (hR : ∀ y : R, R.Le (R.ofQ r.y1) y → R.Le y (R.ofQ r.y2) → R.Le (normSq (F ⟨R.ofQ r.x2, y⟩)) Y) :
    ∀ z, r.In z → R.Le (normSq (F z)) Y := by
  intro z hz
  obtain ⟨M, hM, hM1⟩ := plBd r
  have hH2 := hH
  obtain ⟨G, ωd, BF, BG, hd, hb1, hb2⟩ := hH2
  have hUC : UCS r.In F (fun k => ωd 0 + (BG + 1) * (k + 1)) :=
    ucs_of_deriv (fun h ha => Rct.In_respects h ha) hFe hd hb2
  have hside : ∀ t, R.Le (normSq (F (hp r.y1 r.x1 r.x2 t))) Y ∧ R.Le (normSq (F (hp r.y2 r.x1 r.x2 t))) Y ∧
      R.Le (normSq (F (vp r.x1 r.y1 r.y2 t))) Y ∧ R.Le (normSq (F (vp r.x2 r.y1 r.y2 t))) Y := fun t =>
    ⟨hB _ (R.clampQ_lo _ _ t) (R.clampQ_hi (Q.le_of_lt r.hx) t),
      hT _ (R.clampQ_lo _ _ t) (R.clampQ_hi (Q.le_of_lt r.hx) t),
      hL _ (R.clampQ_lo _ _ t) (R.clampQ_hi (Q.le_of_lt r.hy) t),
      hR _ (R.clampQ_lo _ _ t) (R.clampQ_hi (Q.le_of_lt r.hy) t)⟩
  refine R.le_of_le_add_small (c := 2 * BF) fun k => ?_
  obtain ⟨E0, hE0⟩ := plDense r (ωd 0 + (BG + 1) * (k + 1))
  obtain ⟨px, py, hin, hmx, hmy, hdist⟩ := hE0 z hz
  have hpx : Q.Le (Q.abs px) (mq M) := R.ofQ_le_reflect (a := Q.abs px) (b := mq M) (in_re_abs hM hin)
  have hpy : Q.Le (Q.abs py) (mq M) := R.ofQ_le_reflect (a := Q.abs py) (b := mq M) (in_im_abs hM hin)
  have hint : R.Le (normSq (F (ctr px py))) Y :=
    plMaxInt hFe hM hM1 hH hpx hpy hmx.1 hmx.2 hmy.1 hmy.2 hside
  have hc : R.Le (norm (F z + -F (ctr px py))) (R.ofQ (invSucc k)) := hUC k z (ctr px py) hz hin hdist
  have hl : R.Le (R.abs (normSq (F z) + -normSq (F (ctr px py))))
      (R.ofQ (mq (2 * BF)) * norm (F z + -F (ctr px py))) := plNsqLip (hb1 z hz) (hb1 (ctr px py) hin)
  have h3 : R.Le (normSq (F z) + -normSq (F (ctr px py))) (R.ofQ (mq (2 * BF)) * R.ofQ (invSucc k)) :=
    R.le_trans (R.le_abs_self' _) (R.le_trans hl (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg (2 * BF))) hc))
  exact R.le_of_sub_nonneg (R.le_of_le_of_eqv (R.add_nonneg' (R.sub_nonneg hint) (R.sub_nonneg h3))
    (RE.eqv [Y, normSq (F (ctr px py)), normSq (F z)]
      (e1 := .add (.add (.var 0) (.neg (.var 1)))
        (.add (.mul (.const (mq (2 * BF))) (.const (invSucc k))) (.neg (.add (.var 2) (.neg (.var 1))))))
      (e2 := .add (.add (.var 0) (.const (ofInt ((2 * BF : Nat) : Int) * invSucc k))) (.neg (.var 2)))
      fun v => by qr2))

end Cx

end TDLean.Constructive
