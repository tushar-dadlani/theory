/-
  TDLean.Spectral.SimpsonQuad

  ORACLE: spectral-theory/SimpsonQuad.v

  WHAT IS PROVED. Simpson's rule with an `O(h⁴)` error under a Lipschitz third derivative
  (the fourth derivative need not exist). If `f, f₁, f₂` have derivatives `f₁, f₂, f₃` on the
  interval and `f₃` is `M₄`-Lipschitz there:
  * `mvt_sandwich`: the one monotonicity argument (`|g'| ≤ q'` right of `c`, `|g'| ≤ -q'`
    left of `c`, `g c = q c = 0` give `|g| ≤ q`); `climb1`, `climb2`, `climb3` apply it three
    times to climb from `|f₃ y − f₃ c| ≤ M₄|y − c|` to
  * `taylor3_bound`: `|f x − P3 x| ≤ M₄ (x − c)⁴ / 24`, `P3` the cubic Taylor polynomial;
  * `int_qrt_val`, `int_P3_val`, `simpson_P3_val`: `∫_{c-r}^{c+r} (y − c)⁴ = 2r⁵/5`, and the
    integral of `P3` and its Simpson value are both `2 r f(c) + r³ f₂(c)/3` (exact on cubics);
  * `simpson_single`: `|∫_{c-r}^{c+r} f − (r/3)(f(c−r) + 4f(c) + f(c+r))| ≤ 2 M₄ r⁵ / 45`;
  * `composite_simpson`: with `ssum` (panel-local Simpson sum, `ssum_eq_sum`),
    `|∫_a^{a+nh} f − ssum f a h n| ≤ n · M₄ h⁵ / 720`;
  * `composite_simpson_ab`: `|∫_a^b f − ssum f a ((b−a)/n) n| ≤ M₄ (b − a)⁵ / (720 n⁴)`.
  All 19 Rocq results are ported (with the derivative helpers `dlim_*`, `cont_*`), none
  pending.

  MATHLIB IDENTIFICATIONS. `derivable_pt_lim ↦ HasDerivAt` (`CoqReals.derivable_pt_lim_iff`),
  `continuity_pt ↦ ContinuousAt`, `RiemannInt pr ↦ ∫ x in a..b, f x` for every witness
  (`RiemannInt.RiemannInt_eq`); the `_coq` theorems keep Rocq's witnesses and
  `derivable_pt_lim`. Rocq's `MVT_cor2` is replaced by
  `monotoneOn_of_hasDerivWithinAt_nonneg` (through `MidpointQuad.le_of_hasDerivAt_nonneg`),
  `FTC_antideriv` by `intervalIntegral.integral_eq_sub_of_hasDerivAt`, `RiemannInt_P26` by
  `integral_add_adjacent_intervals`. mathlib has no Simpson rule (it has the trapezoidal rule,
  `trapezoidal_error_le`), so this module supplies one.

  FINDINGS. All true as stated, nothing vacuous. The mathlib-side `simpson_single` and
  `composite_simpson*` need no integrability hypothesis (it follows from differentiability).
  The constant `2/45` is not sharp: the classical Peano-kernel constant is `r⁵/90` (i.e.
  `h⁵/2880` per panel of width `h`), and it is attained by `f y = y⁴/24`, `c = 0`, `M₄ = 1`
  (`simpson_single_example`: the error is exactly `r⁵/90`), so the Rocq bound is within a
  factor 4 of the truth, as its header says. Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CompositeQuad

namespace TDLean.Spectral.SimpsonQuad

open Set MeasureTheory TDLean.Spectral.CoqReals TDLean.Spectral.MidpointQuad

/-! ## A. The one MVT argument -/

/-- ORACLE: spectral-theory/SimpsonQuad.v : mvt_sandwich. -/
theorem mvt_sandwich (g g' q q' : ℝ → ℝ) (A B c : ℝ) (hc : A ≤ c ∧ c ≤ B)
    (hgd : ∀ y, A ≤ y ∧ y ≤ B → HasDerivAt g (g' y) y)
    (hqd : ∀ y, A ≤ y ∧ y ≤ B → HasDerivAt q (q' y) y)
    (hg0 : g c = 0) (hq0 : q c = 0)
    (hup : ∀ y, c ≤ y ∧ y ≤ B → |g' y| ≤ q' y)
    (hlo : ∀ y, A ≤ y ∧ y ≤ c → |g' y| ≤ -q' y)
    (x : ℝ) (hx : A ≤ x ∧ x ≤ B) : |g x| ≤ q x := by
  rw [abs_le]
  rcases le_total c x with hcx | hxc
  · have hin : ∀ y ∈ Icc c x, A ≤ y ∧ y ≤ B := fun y hy =>
      ⟨by linarith [hy.1, hc.1], by linarith [hy.2, hx.2]⟩
    have hin' : ∀ y ∈ Icc c x, c ≤ y ∧ y ≤ B := fun y hy => ⟨hy.1, (hin y hy).2⟩
    have h1 := le_of_hasDerivAt_nonneg (Φ := fun y => q y - g y)
      (Φ' := fun y => q' y - g' y) hcx (fun y hy => (hqd y (hin y hy)).sub (hgd y (hin y hy)))
      (fun y hy => by have := abs_le.1 (hup y (hin' y hy)); linarith)
    have h2 := le_of_hasDerivAt_nonneg (Φ := fun y => q y + g y)
      (Φ' := fun y => q' y + g' y) hcx (fun y hy => (hqd y (hin y hy)).add (hgd y (hin y hy)))
      (fun y hy => by have := abs_le.1 (hup y (hin' y hy)); linarith)
    simp only [hq0, hg0] at h1 h2
    constructor <;> linarith
  · have hin : ∀ y ∈ Icc x c, A ≤ y ∧ y ≤ B := fun y hy =>
      ⟨by linarith [hy.1, hx.1], by linarith [hy.2, hc.2]⟩
    have hin' : ∀ y ∈ Icc x c, A ≤ y ∧ y ≤ c := fun y hy => ⟨(hin y hy).1, hy.2⟩
    have h1 := le_of_hasDerivAt_nonneg (Φ := fun y => -(q y - g y))
      (Φ' := fun y => -(q' y - g' y)) hxc
      (fun y hy => ((hqd y (hin y hy)).sub (hgd y (hin y hy))).neg)
      (fun y hy => by have := abs_le.1 (hlo y (hin' y hy)); linarith)
    have h2 := le_of_hasDerivAt_nonneg (Φ := fun y => -(q y + g y))
      (Φ' := fun y => -(q' y + g' y)) hxc
      (fun y hy => ((hqd y (hin y hy)).add (hgd y (hin y hy))).neg)
      (fun y hy => by have := abs_le.1 (hlo y (hin' y hy)); linarith)
    simp only [hq0, hg0] at h1 h2
    constructor <;> linarith

/-! ## B. The climb -/

/-- ORACLE: spectral-theory/SimpsonQuad.v : dlim_cube6. -/
theorem dlim_cube6 (c x : ℝ) : HasDerivAt (fun y => (y - c) ^ 3 / 6) ((x - c) ^ 2 / 2) x := by
  have := (((hasDerivAt_id x).sub_const c).pow 3).div_const 6
  convert this using 1; simp; ring

/-- ORACLE: spectral-theory/SimpsonQuad.v : dlim_cube6m. -/
theorem dlim_cube6m (c x : ℝ) :
    HasDerivAt (fun y => (c - y) ^ 3 / 6) (-((x - c) ^ 2 / 2)) x := by
  have := (((hasDerivAt_id x).const_sub c).pow 3).div_const 6
  convert this using 1; simp; ring

/-- ORACLE: spectral-theory/SimpsonQuad.v : dlim_quart. -/
theorem dlim_quart (c x : ℝ) : HasDerivAt (fun y => (y - c) ^ 4 / 24) ((x - c) ^ 3 / 6) x := by
  have := (((hasDerivAt_id x).sub_const c).pow 4).div_const 24
  convert this using 1; simp; ring

/-- ORACLE: spectral-theory/SimpsonQuad.v : climb1. -/
theorem climb1 (g g' : ℝ → ℝ) (A B c K : ℝ) (hc : A ≤ c ∧ c ≤ B) (_hK : 0 ≤ K)
    (hgd : ∀ y, A ≤ y ∧ y ≤ B → HasDerivAt g (g' y) y) (hg0 : g c = 0)
    (hb : ∀ y, A ≤ y ∧ y ≤ B → |g' y| ≤ K * |y - c|)
    (x : ℝ) (hx : A ≤ x ∧ x ≤ B) : |g x| ≤ K * (x - c) ^ 2 / 2 := by
  have := mvt_sandwich g g' (fun y => K * ((y - c) ^ 2 / 2)) (fun y => K * (y - c)) A B c hc
    hgd (fun y _ => (dlim_sq c y).const_mul K) hg0 (by simp)
    (fun y hy => by
      show _ ≤ _
      have := hb y ⟨by linarith [hc.1, hy.1], hy.2⟩
      rwa [abs_of_nonneg (show (0:ℝ) ≤ y - c by linarith [hy.1])] at this)
    (fun y hy => by
      show _ ≤ _
      have := hb y ⟨hy.1, by linarith [hc.2, hy.2]⟩
      rw [abs_of_nonpos (show y - c ≤ (0:ℝ) by linarith [hy.2])] at this; linarith) x hx
  simpa [mul_div_assoc] using this

/-- ORACLE: spectral-theory/SimpsonQuad.v : climb3. -/
theorem climb3 (g g' : ℝ → ℝ) (A B c K : ℝ) (hc : A ≤ c ∧ c ≤ B) (_hK : 0 ≤ K)
    (hgd : ∀ y, A ≤ y ∧ y ≤ B → HasDerivAt g (g' y) y) (hg0 : g c = 0)
    (hb : ∀ y, A ≤ y ∧ y ≤ B → |g' y| ≤ K * |y - c| ^ 3 / 6)
    (x : ℝ) (hx : A ≤ x ∧ x ≤ B) : |g x| ≤ K * (x - c) ^ 4 / 24 := by
  have := mvt_sandwich g g' (fun y => K * ((y - c) ^ 4 / 24)) (fun y => K * ((y - c) ^ 3 / 6))
    A B c hc hgd (fun y _ => (dlim_quart c y).const_mul K) hg0 (by simp)
    (fun y hy => by
      show _ ≤ _
      have := hb y ⟨by linarith [hc.1, hy.1], hy.2⟩
      rw [abs_of_nonneg (show (0:ℝ) ≤ y - c by linarith [hy.1])] at this; linarith)
    (fun y hy => by
      show _ ≤ _
      have := hb y ⟨hy.1, by linarith [hc.2, hy.2]⟩
      rw [abs_of_nonpos (show y - c ≤ (0:ℝ) by linarith [hy.2])] at this
      have e : (-(y - c)) ^ 3 = -((y - c) ^ 3) := by ring
      rw [e] at this; linarith) x hx
  simpa [mul_div_assoc] using this

/-- ORACLE: spectral-theory/SimpsonQuad.v : climb2.
    The middle step, applied once per side of `c`. -/
theorem climb2 (g g' : ℝ → ℝ) (A B c K : ℝ) (hc : A ≤ c ∧ c ≤ B) (_hK : 0 ≤ K)
    (hgd : ∀ y, A ≤ y ∧ y ≤ B → HasDerivAt g (g' y) y) (hg0 : g c = 0)
    (hb : ∀ y, A ≤ y ∧ y ≤ B → |g' y| ≤ K * (y - c) ^ 2 / 2)
    (x : ℝ) (hx : A ≤ x ∧ x ≤ B) : |g x| ≤ K * |x - c| ^ 3 / 6 := by
  rcases le_total c x with hcx | hxc
  · rw [abs_of_nonneg (show (0:ℝ) ≤ x - c by linarith)]
    have := mvt_sandwich g g' (fun y => K * ((y - c) ^ 3 / 6))
      (fun y => K * ((y - c) ^ 2 / 2)) c B c ⟨le_rfl, hc.2⟩
      (fun y hy => hgd y ⟨by linarith [hc.1, hy.1], hy.2⟩)
      (fun y _ => (dlim_cube6 c y).const_mul K) hg0 (by simp)
      (fun y hy => by
        have := hb y ⟨by linarith [hc.1, hy.1], hy.2⟩; linarith)
      (fun y hy => by
        have hy' : y = c := le_antisymm hy.2 hy.1
        subst hy'
        have := hb y hc; simpa using this) x ⟨hcx, hx.2⟩
    simpa [mul_div_assoc] using this
  · rw [abs_of_nonpos (show x - c ≤ (0:ℝ) by linarith)]
    have := mvt_sandwich g g' (fun y => K * ((c - y) ^ 3 / 6))
      (fun y => K * (-((y - c) ^ 2 / 2))) A c c ⟨hc.1, le_rfl⟩
      (fun y hy => hgd y ⟨hy.1, by linarith [hc.2, hy.2]⟩)
      (fun y _ => (dlim_cube6m c y).const_mul K) hg0 (by simp)
      (fun y hy => by
        have hy' : y = c := le_antisymm hy.2 hy.1
        subst hy'
        have := hb y hc; simpa using this)
      (fun y hy => by
        have := hb y ⟨hy.1, by linarith [hc.2, hy.2]⟩; linarith) x ⟨hx.1, hxc⟩
    have e : (-(x - c)) ^ 3 = (c - x) ^ 3 := by ring
    rw [e]; simpa [mul_div_assoc] using this

/-! ## C. The cubic Taylor remainder -/

/-- ORACLE: spectral-theory/SimpsonQuad.v : P3. The cubic Taylor polynomial at `c`. -/
noncomputable def P3 (f f1 f2 f3 : ℝ → ℝ) (c : ℝ) : ℝ → ℝ :=
  fun y => f c + f1 c * (y - c) + f2 c * ((y - c) ^ 2 / 2) + f3 c * ((y - c) ^ 3 / 6)

/-- ORACLE: spectral-theory/SimpsonQuad.v : taylor3_bound. -/
theorem taylor3_bound (f f1 f2 f3 : ℝ → ℝ) (A B c M4 : ℝ) (hc : A ≤ c ∧ c ≤ B)
    (hM : 0 ≤ M4)
    (hd1 : ∀ y, A ≤ y ∧ y ≤ B → HasDerivAt f (f1 y) y)
    (hd2 : ∀ y, A ≤ y ∧ y ≤ B → HasDerivAt f1 (f2 y) y)
    (hd3 : ∀ y, A ≤ y ∧ y ≤ B → HasDerivAt f2 (f3 y) y)
    (hLip : ∀ y z, A ≤ y ∧ y ≤ B → A ≤ z ∧ z ≤ B → |f3 y - f3 z| ≤ M4 * |y - z|)
    (x : ℝ) (hx : A ≤ x ∧ x ≤ B) :
    |f x - P3 f f1 f2 f3 c x| ≤ M4 * (x - c) ^ 4 / 24 := by
  set g3 : ℝ → ℝ := fun y => f3 y - f3 c with hg3
  set g2 : ℝ → ℝ := fun y => f2 y - f2 c - f3 c * (y - c) with hg2
  set g1 : ℝ → ℝ := fun y => f1 y - f1 c - f2 c * (y - c) - f3 c * ((y - c) ^ 2 / 2)
    with hg1
  set g0 : ℝ → ℝ := fun y => f y - P3 f f1 f2 f3 c y with hg0
  have hlin : ∀ y, HasDerivAt (fun z : ℝ => z - c) 1 y := fun y => (hasDerivAt_id y).sub_const c
  have d2 : ∀ y, A ≤ y ∧ y ≤ B → HasDerivAt g2 (g3 y) y := fun y hy => by
    have := ((hd3 y hy).sub_const (f2 c)).sub ((hlin y).const_mul (f3 c))
    convert this using 1; simp [hg3]
  have d1 : ∀ y, A ≤ y ∧ y ≤ B → HasDerivAt g1 (g2 y) y := fun y hy => by
    have := (((hd2 y hy).sub_const (f1 c)).sub ((hlin y).const_mul (f2 c))).sub
      ((dlim_sq c y).const_mul (f3 c))
    convert this using 1; simp [hg2]
  have d0 : ∀ y, A ≤ y ∧ y ≤ B → HasDerivAt g0 (g1 y) y := fun y hy => by
    have := (hd1 y hy).sub (((((hasDerivAt_const y (f c)).add ((hlin y).const_mul (f1 c))).add
      ((dlim_sq c y).const_mul (f2 c))).add ((dlim_cube6 c y).const_mul (f3 c))))
    convert this using 1
    simp [hg1]; ring
  have B3 : ∀ y, A ≤ y ∧ y ≤ B → |g3 y| ≤ M4 * |y - c| := fun y hy => hLip y c hy hc
  have B2 := climb1 g2 g3 A B c M4 hc hM d2 (by simp [hg2]) B3
  have B1 := climb2 g1 g2 A B c M4 hc hM d1 (by simp [hg1]) B2
  exact climb3 g0 g1 A B c M4 hc hM d0 (by simp [hg0, P3]) B1 x hx

/-! ## D. The two integrals -/

/-- ORACLE: spectral-theory/SimpsonQuad.v : cub. -/
def cub (c : ℝ) : ℝ → ℝ := fun y => (y - c) ^ 3

/-- ORACLE: spectral-theory/SimpsonQuad.v : qrt. -/
def qrt (c : ℝ) : ℝ → ℝ := fun y => (y - c) ^ 4

/-- ORACLE: spectral-theory/SimpsonQuad.v : dlim_cub3. -/
theorem dlim_cub3 (c x : ℝ) : HasDerivAt (cub c) (3 * (x - c) ^ 2) x := by
  have := ((hasDerivAt_id x).sub_const c).pow 3
  convert this using 1; simp

/-- ORACLE: spectral-theory/SimpsonQuad.v : dlim_quint. -/
theorem dlim_quint (c x : ℝ) : HasDerivAt (fun y => (y - c) ^ 5 / 5) ((x - c) ^ 4) x := by
  have := (((hasDerivAt_id x).sub_const c).pow 5).div_const 5
  convert this using 1; simp

/-- ORACLE: spectral-theory/SimpsonQuad.v : cont_qrt. -/
theorem cont_qrt (c x : ℝ) : ContinuousAt (qrt c) x :=
  ((continuous_id.sub continuous_const).pow 4).continuousAt

/-- ORACLE: spectral-theory/SimpsonQuad.v : int_qrt_val. -/
theorem int_qrt_val (c r : ℝ) (hr : 0 ≤ r) : ∫ y in c - r..c + r, qrt c y = 2 * r ^ 5 / 5 := by
  rw [ContinuousCoV.FTC_antideriv (qrt c) (fun y => (y - c) ^ 5 / 5) (c - r) (c + r)
    (by linarith) (fun x _ _ => cont_qrt c x) (fun x _ => dlim_quint c x)]
  ring

/-- `int_qrt_val` for every Rocq integrability witness. -/
theorem int_qrt_val_coq (c r : ℝ) (pr : RiemannInt.Riemann_integrable (qrt c) (c - r) (c + r))
    (hr : 0 ≤ r) : RiemannInt.RiemannInt pr = 2 * r ^ 5 / 5 := by
  rw [RiemannInt.RiemannInt_eq]; exact int_qrt_val c r hr

/-! ## E. One panel -/

/-- ORACLE: spectral-theory/SimpsonQuad.v : AP3. An antiderivative of `P3`. -/
noncomputable def AP3 (f f1 f2 f3 : ℝ → ℝ) (c : ℝ) : ℝ → ℝ :=
  fun y => f c * (y - c) + f1 c * ((y - c) ^ 2 / 2) + f2 c * ((y - c) ^ 3 / 6)
    + f3 c * ((y - c) ^ 4 / 24)

/-- ORACLE: spectral-theory/SimpsonQuad.v : dlim_AP3. -/
theorem dlim_AP3 (f f1 f2 f3 : ℝ → ℝ) (c x : ℝ) :
    HasDerivAt (AP3 f f1 f2 f3 c) (P3 f f1 f2 f3 c x) x := by
  have := (((((hasDerivAt_id x).sub_const c).const_mul (f c)).add
    ((dlim_sq c x).const_mul (f1 c))).add ((dlim_cube6 c x).const_mul (f2 c))).add
    ((dlim_quart c x).const_mul (f3 c))
  convert this using 1; simp [P3]

theorem continuous_P3 (f f1 f2 f3 : ℝ → ℝ) (c : ℝ) : Continuous (P3 f f1 f2 f3 c) := by
  unfold P3; fun_prop

/-- ORACLE: spectral-theory/SimpsonQuad.v : cont_P3. -/
theorem cont_P3 (f f1 f2 f3 : ℝ → ℝ) (c x : ℝ) : ContinuousAt (P3 f f1 f2 f3 c) x :=
  (continuous_P3 f f1 f2 f3 c).continuousAt

/-- ORACLE: spectral-theory/SimpsonQuad.v : int_P3_val. -/
theorem int_P3_val (f f1 f2 f3 : ℝ → ℝ) (c r : ℝ) (hr : 0 ≤ r) :
    ∫ y in c - r..c + r, P3 f f1 f2 f3 c y = 2 * r * f c + r ^ 3 * f2 c / 3 := by
  rw [ContinuousCoV.FTC_antideriv (P3 f f1 f2 f3 c) (AP3 f f1 f2 f3 c) (c - r) (c + r)
    (by linarith) (fun x _ _ => cont_P3 f f1 f2 f3 c x) (fun x _ => dlim_AP3 f f1 f2 f3 c x)]
  simp only [AP3]; ring

/-- `int_P3_val` for every Rocq integrability witness. -/
theorem int_P3_val_coq (f f1 f2 f3 : ℝ → ℝ) (c r : ℝ)
    (pr : RiemannInt.Riemann_integrable (P3 f f1 f2 f3 c) (c - r) (c + r)) (hr : 0 ≤ r) :
    RiemannInt.RiemannInt pr = 2 * r * f c + r ^ 3 * f2 c / 3 := by
  rw [RiemannInt.RiemannInt_eq]; exact int_P3_val f f1 f2 f3 c r hr

/-- ORACLE: spectral-theory/SimpsonQuad.v : simpson_P3_val. Simpson is exact on cubics. -/
theorem simpson_P3_val (f f1 f2 f3 : ℝ → ℝ) (c r : ℝ) :
    r / 3 * (P3 f f1 f2 f3 c (c - r) + 4 * P3 f f1 f2 f3 c c + P3 f f1 f2 f3 c (c + r))
      = 2 * r * f c + r ^ 3 * f2 c / 3 := by
  simp only [P3]; ring

/-- ORACLE: spectral-theory/SimpsonQuad.v : simpson_single.
    (No integrability hypothesis: differentiability on `[c - r, c + r]` supplies it.) -/
theorem simpson_single (f f1 f2 f3 : ℝ → ℝ) (c M4 r : ℝ) (hr : 0 ≤ r) (hM : 0 ≤ M4)
    (hd1 : ∀ y, c - r ≤ y ∧ y ≤ c + r → HasDerivAt f (f1 y) y)
    (hd2 : ∀ y, c - r ≤ y ∧ y ≤ c + r → HasDerivAt f1 (f2 y) y)
    (hd3 : ∀ y, c - r ≤ y ∧ y ≤ c + r → HasDerivAt f2 (f3 y) y)
    (hLip : ∀ y z, c - r ≤ y ∧ y ≤ c + r → c - r ≤ z ∧ z ≤ c + r →
      |f3 y - f3 z| ≤ M4 * |y - z|) :
    |(∫ y in c - r..c + r, f y) - r / 3 * (f (c - r) + 4 * f c + f (c + r))|
      ≤ 2 * M4 * r ^ 5 / 45 := by
  have hab : c - r ≤ c + r := by linarith
  have hc : c - r ≤ c ∧ c ≤ c + r := ⟨by linarith, by linarith⟩
  set P := P3 f f1 f2 f3 c with hP
  have hT := taylor3_bound f f1 f2 f3 (c - r) (c + r) c M4 hc hM hd1 hd2 hd3 hLip
  have hfi : IntervalIntegrable f volume (c - r) (c + r) := by
    refine ContinuousOn.intervalIntegrable fun y hy => ?_
    rw [uIcc_of_le hab] at hy
    exact (hd1 y hy).continuousAt.continuousWithinAt
  have hPi : IntervalIntegrable P volume (c - r) (c + r) :=
    (continuous_P3 f f1 f2 f3 c).intervalIntegrable _ _
  have hR : (∫ y in c - r..c + r, f y) - (2 * r * f c + r ^ 3 * f2 c / 3)
      = ∫ y in c - r..c + r, (f y - P y) := by
    rw [intervalIntegral.integral_sub hfi hPi, hP, int_P3_val f f1 f2 f3 c r hr]
  have hQ : ∫ y in c - r..c + r, M4 / 24 * qrt c y = M4 * r ^ 5 / 60 := by
    rw [intervalIntegral.integral_const_mul, int_qrt_val c r hr]; ring
  have hint : |∫ y in c - r..c + r, (f y - P y)| ≤ M4 * r ^ 5 / 60 := by
    rw [← hQ]
    have := intervalIntegral.norm_integral_le_of_norm_le hab
      (f := fun y => f y - P y) (g := fun y => M4 / 24 * qrt c y)
      (Filter.Eventually.of_forall fun y hy => by
        rw [Real.norm_eq_abs]
        have := hT y ⟨hy.1.le, hy.2⟩
        simp only [qrt]; linarith)
      ((continuous_const.mul ((continuous_id.sub continuous_const).pow 4)).intervalIntegrable
        (μ := volume) _ _)
    rwa [Real.norm_eq_abs] at this
  have hPc : P c = f c := by simp [hP, P3]
  have hlo : |f (c - r) - P (c - r)| ≤ M4 * r ^ 4 / 24 := by
    have := hT (c - r) ⟨le_rfl, hab⟩
    rwa [show (c - r - c) ^ 4 = r ^ 4 by ring] at this
  have hhi : |f (c + r) - P (c + r)| ≤ M4 * r ^ 4 / 24 := by
    have := hT (c + r) ⟨hab, le_rfl⟩
    rwa [show (c + r - c) ^ 4 = r ^ 4 by ring] at this
  have hS := simpson_P3_val f f1 f2 f3 c r
  rw [← hP, hPc] at hS
  have Esplit : (∫ y in c - r..c + r, f y) - r / 3 * (f (c - r) + 4 * f c + f (c + r))
      = (∫ y in c - r..c + r, (f y - P y))
        - r / 3 * ((f (c - r) - P (c - r)) + (f (c + r) - P (c + r))) := by
    rw [← hR]; linarith
  rw [Esplit]
  have h1 := abs_sub (∫ y in c - r..c + r, (f y - P y))
    (r / 3 * ((f (c - r) - P (c - r)) + (f (c + r) - P (c + r))))
  have h2 : |r / 3 * ((f (c - r) - P (c - r)) + (f (c + r) - P (c + r)))|
      ≤ r / 3 * (2 * (M4 * r ^ 4 / 24)) := by
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ r / 3)]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    have := abs_add_le (f (c - r) - P (c - r)) (f (c + r) - P (c + r))
    linarith
  have e : M4 * r ^ 5 / 60 + r / 3 * (2 * (M4 * r ^ 4 / 24)) = 2 * M4 * r ^ 5 / 45 := by ring
  linarith

/-- `simpson_single` for every Rocq integrability witness, with `derivable_pt_lim`. -/
theorem simpson_single_coq (f f1 f2 f3 : ℝ → ℝ) (c M4 r : ℝ)
    (prf : RiemannInt.Riemann_integrable f (c - r) (c + r)) (hr : 0 ≤ r) (hM : 0 ≤ M4)
    (hd1 : ∀ y, c - r ≤ y ∧ y ≤ c + r → derivable_pt_lim f y (f1 y))
    (hd2 : ∀ y, c - r ≤ y ∧ y ≤ c + r → derivable_pt_lim f1 y (f2 y))
    (hd3 : ∀ y, c - r ≤ y ∧ y ≤ c + r → derivable_pt_lim f2 y (f3 y))
    (hLip : ∀ y z, c - r ≤ y ∧ y ≤ c + r → c - r ≤ z ∧ z ≤ c + r →
      |f3 y - f3 z| ≤ M4 * |y - z|) :
    |RiemannInt.RiemannInt prf - r / 3 * (f (c - r) + 4 * f c + f (c + r))|
      ≤ 2 * M4 * r ^ 5 / 45 := by
  rw [RiemannInt.RiemannInt_eq]
  exact simpson_single f f1 f2 f3 c M4 r hr hM
    (fun y hy => (derivable_pt_lim_iff _ _ _).1 (hd1 y hy))
    (fun y hy => (derivable_pt_lim_iff _ _ _).1 (hd2 y hy))
    (fun y hy => (derivable_pt_lim_iff _ _ _).1 (hd3 y hy)) hLip

/-- The classical constant `r⁵/90` is attained, so `2/45` is off by at most a factor 4:
    for `f y = y⁴/24`, `c = 0` (`f''' = id`, `M₄ = 1`) the Simpson error is exactly `r⁵/90`. -/
theorem simpson_single_example (r : ℝ) (hr : 0 ≤ r) :
    |(∫ y in 0 - r..0 + r, y ^ 4 / 24)
        - r / 3 * ((0 - r) ^ 4 / 24 + 4 * ((0 : ℝ) ^ 4 / 24) + (0 + r) ^ 4 / 24)|
      = r ^ 5 / 90 := by
  have h := int_qrt_val 0 r hr
  simp only [qrt, sub_zero] at h
  rw [show (fun y : ℝ => y ^ 4 / 24) = fun y => (1 / 24 : ℝ) * y ^ 4 by ext; ring,
    intervalIntegral.integral_const_mul, h]
  rw [show (1 / 24 : ℝ) * (2 * r ^ 5 / 5)
      - r / 3 * ((0 - r) ^ 4 / 24 + 4 * ((0 : ℝ) ^ 4 / 24) + (0 + r) ^ 4 / 24)
      = -(r ^ 5 / 90) by ring, abs_neg]
  exact abs_of_nonneg (by positivity)

/-- … whose hypotheses hold with `M₄ = 1`. -/
theorem simpson_single_example_hyps (y : ℝ) :
    HasDerivAt (fun y : ℝ => y ^ 4 / 24) (y ^ 3 / 6) y ∧
      HasDerivAt (fun y : ℝ => y ^ 3 / 6) (y ^ 2 / 2) y ∧
      HasDerivAt (fun y : ℝ => y ^ 2 / 2) y y := by
  refine ⟨by simpa using dlim_quart 0 y, by simpa using dlim_cube6 0 y,
    by simpa using dlim_sq 0 y⟩

/-! ## F. The composite rule -/

/-- ORACLE (definition): spectral-theory/SimpsonQuad.v : ssum. Panel-local Simpson sum
    (Rocq `INR (S k)` written `k + 1`). -/
noncomputable def ssum (f : ℝ → ℝ) (a h : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => ssum f a h k + h / 6 * (f (a + (k : ℝ) * h) + 4 * f (a + ((k : ℝ) + 2⁻¹) * h)
      + f (a + ((k : ℝ) + 1) * h))

/-- `ssum` is a `Finset.range` sum. -/
theorem ssum_eq_sum (f : ℝ → ℝ) (a h : ℝ) (n : ℕ) :
    ssum f a h n = ∑ k ∈ Finset.range n, h / 6 * (f (a + (k : ℝ) * h)
      + 4 * f (a + ((k : ℝ) + 2⁻¹) * h) + f (a + ((k : ℝ) + 1) * h)) := by
  induction n with
  | zero => simp [ssum]
  | succ n ih => rw [ssum, ih, Finset.sum_range_succ]

/-- ORACLE: spectral-theory/SimpsonQuad.v : composite_simpson.
    `|∫_a^{a+nh} f − ssum f a h n| ≤ n · M₄ h⁵ / 720`. -/
theorem composite_simpson (f f1 f2 f3 : ℝ → ℝ) (a h M4 : ℝ) (n : ℕ) (hh : 0 ≤ h)
    (hM : 0 ≤ M4)
    (hd1 : ∀ y, a ≤ y ∧ y ≤ a + n * h → HasDerivAt f (f1 y) y)
    (hd2 : ∀ y, a ≤ y ∧ y ≤ a + n * h → HasDerivAt f1 (f2 y) y)
    (hd3 : ∀ y, a ≤ y ∧ y ≤ a + n * h → HasDerivAt f2 (f3 y) y)
    (hlip : ∀ y z, a ≤ y ∧ y ≤ a + n * h → a ≤ z ∧ z ≤ a + n * h →
      |f3 y - f3 z| ≤ M4 * |y - z|) :
    |(∫ x in a..a + n * h, f x) - ssum f a h n| ≤ n * (M4 * h ^ 5 / 720) := by
  induction n with
  | zero => simp [ssum]
  | succ n ih =>
    have hS : ((n + 1 : ℕ) : ℝ) = n + 1 := by push_cast; ring
    rw [hS] at hd1 hd2 hd3 hlip ⊢
    have hnh : 0 ≤ (n : ℝ) * h := mul_nonneg n.cast_nonneg hh
    have sub : ∀ y, a ≤ y ∧ y ≤ a + n * h → a ≤ y ∧ y ≤ a + (n + 1) * h := fun y hy =>
      ⟨hy.1, by nlinarith [hy.2]⟩
    have IH := ih (fun y hy => hd1 y (sub y hy)) (fun y hy => hd2 y (sub y hy))
      (fun y hy => hd3 y (sub y hy)) (fun y z hy hz => hlip y z (sub y hy) (sub z hz))
    set c := a + ((n : ℝ) + 2⁻¹) * h with hc
    have Eb : c - h / 2 = a + n * h := by rw [hc]; ring
    have Ec : c + h / 2 = a + (n + 1) * h := by rw [hc]; ring
    have pan : ∀ y, c - h / 2 ≤ y ∧ y ≤ c + h / 2 → a ≤ y ∧ y ≤ a + (n + 1) * h :=
      fun y hy => ⟨by rw [Eb] at hy; linarith [hy.1], by rw [Ec] at hy; exact hy.2⟩
    have i1 : IntervalIntegrable f volume a (a + n * h) := by
      refine ContinuousOn.intervalIntegrable fun y hy => ?_
      rw [uIcc_of_le (by linarith)] at hy
      exact (hd1 y (sub y hy)).continuousAt.continuousWithinAt
    have i2 : IntervalIntegrable f volume (a + n * h) (a + (n + 1) * h) := by
      refine ContinuousOn.intervalIntegrable fun y hy => ?_
      rw [uIcc_of_le (by nlinarith)] at hy
      exact (hd1 y ⟨by linarith [hy.1], hy.2⟩).continuousAt.continuousWithinAt
    have hsplit := intervalIntegral.integral_add_adjacent_intervals i1 i2
    have hseg := simpson_single f f1 f2 f3 c M4 (h / 2) (by linarith) hM
      (fun y hy => hd1 y (pan y hy)) (fun y hy => hd2 y (pan y hy))
      (fun y hy => hd3 y (pan y hy)) (fun y z hy hz => hlip y z (pan y hy) (pan z hz))
    rw [Eb, Ec, show h / 2 / 3 = h / 6 by ring,
      show 2 * M4 * (h / 2) ^ 5 / 45 = M4 * h ^ 5 / 720 by ring] at hseg
    rw [← hsplit, ssum]
    have := abs_add_le ((∫ x in a..a + n * h, f x) - ssum f a h n)
      ((∫ x in a + n * h..a + (n + 1) * h, f x)
        - h / 6 * (f (a + n * h) + 4 * f c + f (a + (n + 1) * h)))
    rw [show (∫ x in a..a + n * h, f x) + (∫ x in a + n * h..a + (n + 1) * h, f x)
        - (ssum f a h n + h / 6 * (f (a + n * h) + 4 * f c + f (a + (n + 1) * h)))
        = ((∫ x in a..a + n * h, f x) - ssum f a h n)
        + ((∫ x in a + n * h..a + (n + 1) * h, f x)
          - h / 6 * (f (a + n * h) + 4 * f c + f (a + (n + 1) * h))) by ring]
    nlinarith

/-- `composite_simpson` for every Rocq integrability witness, with `derivable_pt_lim`. -/
theorem composite_simpson_coq (f f1 f2 f3 : ℝ → ℝ) (a h M4 : ℝ) (n : ℕ)
    (pr : RiemannInt.Riemann_integrable f a (a + n * h)) (hh : 0 ≤ h) (hM : 0 ≤ M4)
    (hd1 : ∀ y, a ≤ y ∧ y ≤ a + n * h → derivable_pt_lim f y (f1 y))
    (hd2 : ∀ y, a ≤ y ∧ y ≤ a + n * h → derivable_pt_lim f1 y (f2 y))
    (hd3 : ∀ y, a ≤ y ∧ y ≤ a + n * h → derivable_pt_lim f2 y (f3 y))
    (hlip : ∀ y z, a ≤ y ∧ y ≤ a + n * h → a ≤ z ∧ z ≤ a + n * h →
      |f3 y - f3 z| ≤ M4 * |y - z|) :
    |RiemannInt.RiemannInt pr - ssum f a h n| ≤ n * (M4 * h ^ 5 / 720) := by
  rw [RiemannInt.RiemannInt_eq]
  exact composite_simpson f f1 f2 f3 a h M4 n hh hM
    (fun y hy => (derivable_pt_lim_iff _ _ _).1 (hd1 y hy))
    (fun y hy => (derivable_pt_lim_iff _ _ _).1 (hd2 y hy))
    (fun y hy => (derivable_pt_lim_iff _ _ _).1 (hd3 y hy)) hlip

/-- ORACLE: spectral-theory/SimpsonQuad.v : composite_simpson_ab.
    `n` panels of width `(b − a)/n`: `|∫_a^b f − ssum| ≤ M₄ (b − a)⁵ / (720 n⁴)`. -/
theorem composite_simpson_ab (f f1 f2 f3 : ℝ → ℝ) (a b M4 : ℝ) (n : ℕ) (hn : 0 < n)
    (hab : a ≤ b) (hM : 0 ≤ M4)
    (hd1 : ∀ y, a ≤ y ∧ y ≤ b → HasDerivAt f (f1 y) y)
    (hd2 : ∀ y, a ≤ y ∧ y ≤ b → HasDerivAt f1 (f2 y) y)
    (hd3 : ∀ y, a ≤ y ∧ y ≤ b → HasDerivAt f2 (f3 y) y)
    (hlip : ∀ y z, a ≤ y ∧ y ≤ b → a ≤ z ∧ z ≤ b → |f3 y - f3 z| ≤ M4 * |y - z|) :
    |(∫ x in a..b, f x) - ssum f a ((b - a) / n) n| ≤ M4 * (b - a) ^ 5 / (720 * n ^ 4) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have Etop : a + n * ((b - a) / n) = b := by field_simp; ring
  have key := composite_simpson f f1 f2 f3 a ((b - a) / n) M4 n
    (div_nonneg (by linarith) hn0.le) hM (by rw [Etop]; exact hd1) (by rw [Etop]; exact hd2)
    (by rw [Etop]; exact hd3) (by rw [Etop]; exact hlip)
  rw [Etop] at key
  convert key using 1
  field_simp

/-- `composite_simpson_ab` for every Rocq integrability witness, as in Rocq. -/
theorem composite_simpson_ab_coq (f f1 f2 f3 : ℝ → ℝ) (a b M4 : ℝ) (n : ℕ)
    (pr : RiemannInt.Riemann_integrable f a b) (hn : 0 < n) (hab : a ≤ b) (hM : 0 ≤ M4)
    (hd1 : ∀ y, a ≤ y ∧ y ≤ b → derivable_pt_lim f y (f1 y))
    (hd2 : ∀ y, a ≤ y ∧ y ≤ b → derivable_pt_lim f1 y (f2 y))
    (hd3 : ∀ y, a ≤ y ∧ y ≤ b → derivable_pt_lim f2 y (f3 y))
    (hlip : ∀ y z, a ≤ y ∧ y ≤ b → a ≤ z ∧ z ≤ b → |f3 y - f3 z| ≤ M4 * |y - z|) :
    |RiemannInt.RiemannInt pr - ssum f a ((b - a) / n) n|
      ≤ M4 * (b - a) ^ 5 / (720 * n ^ 4) := by
  rw [RiemannInt.RiemannInt_eq]
  exact composite_simpson_ab f f1 f2 f3 a b M4 n hn hab hM
    (fun y hy => (derivable_pt_lim_iff _ _ _).1 (hd1 y hy))
    (fun y hy => (derivable_pt_lim_iff _ _ _).1 (hd2 y hy))
    (fun y hy => (derivable_pt_lim_iff _ _ _).1 (hd3 y hy)) hlip

end TDLean.Spectral.SimpsonQuad
