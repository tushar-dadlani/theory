/-
  TDLean.Constructive.CxHoloUniform -- **W443: pointwise ⇒ uniform apartness for holomorphic functions, as a library**.

  For any `F` with a derivative on a region `D` (`F`, `F′` bounded, `F` uniformly continuous there):
  * **`Cx.holo_alt`** (no apartness assumed): around a centre whose Taylor disc lies in `D`, **either `F` has an exact
    zero in the window, or `‖F‖ ≥ 1/A` on the inner square**, `A` explicit in the bounds and the centre value;
  * **`Cx.holo_near_zero`**: a value below `1/A` on the square forces an exact zero in the window;
  * **`Cx.holo_local`**: pointwise apartness on `D` gives one rate on the square around any such centre;
  * **`Cx.holo_rect`**: pointwise apartness on `D` gives **uniform apartness on every rational rectangle whose
    neighbourhood of width `4/(m'+1)` lies in `D`**, by finitely many squares (`Cx.fin_max2`, `Cx.grid1`).
  This is the compactness step for holomorphic functions, constructively (no fan theorem).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxHurHolo
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- `qeq` without `push_cast` (core `push_cast` loops here). -/
local macro "qeqN" : tactic =>
  `(tactic| (unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den,
    mq, ofInt, invSucc, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl,
    show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl, show (4 : Q).num = 4 from rfl,
    show (4 : Q).den = 1 from rfl]; iring))


/-! ## Finitely many rates -/

theorem fin_max {P : Nat → Nat → Prop} (hm : ∀ i k k', k ≤ k' → P i k → P i k') :
    ∀ I, (∀ i, i ≤ I → ∃ k, P i k) → ∃ K, ∀ i, i ≤ I → P i K
  | 0, h => by
    obtain ⟨k, hk⟩ := h 0 (Nat.le_refl 0)
    exact ⟨k, fun i hi => by rw [Nat.le_zero.1 hi]; exact hk⟩
  | I + 1, h => by
    obtain ⟨K, hK⟩ := fin_max hm I (fun i hi => h i (Nat.le_succ_of_le hi))
    obtain ⟨k, hk⟩ := h (I + 1) (Nat.le_refl _)
    refine ⟨K + k, fun i hi => ?_⟩
    rcases Nat.lt_or_ge i (I + 1) with hlt | hge
    · exact hm i K (K + k) (Nat.le_add_right _ _) (hK i (Nat.le_of_lt_succ hlt))
    · rw [show i = I + 1 by omega]; exact hm _ k (K + k) (Nat.le_add_left _ _) hk

theorem fin_max2 {P : Nat → Nat → Nat → Prop} (hm : ∀ i l k k', k ≤ k' → P i l k → P i l k') (I L : Nat)
    (h : ∀ i, i ≤ I → ∀ l, l ≤ L → ∃ k, P i l k) : ∃ K, ∀ i, i ≤ I → ∀ l, l ≤ L → P i l K :=
  fin_max (P := fun i k => ∀ l, l ≤ L → P i l k) (fun i k k' hk h l hl => hm i l k k' hk (h l hl)) I
    (fun i hi => fin_max (P := fun l k => P i l k) (fun l k k' hk h => hm i l k k' hk h) L (h i hi))

/-! ## A grid on an interval -/

/-- `ofQ((q − a)(H+1)) · 1/(H+1) = ofQ q − ofQ a`. -/
theorem grid_eqv (q a : Q) (H : Nat) : R.Eqv (R.ofQ ((q + -a) * mq (H + 1)) * R.ofQ (invSucc H)) (R.ofQ q + -R.ofQ a) :=
  RE.eqv [] (e1 := .mul (.const ((q + -a) * mq (H + 1))) (.const (invSucc H))) (e2 := .add (.const q) (.neg (.const a)))
    fun _ => by simp only [RE.ev]; qeq

/-- From `n ≤ (q − a)(H+1)`: `a + n/(H+1) ≤ q`. -/
theorem grid_lo {q a : Q} {H : Nat} {n : Q} (h : Q.Le n ((q + -a) * mq (H + 1))) :
    R.Le (R.ofQ (a + n * invSucc H)) (R.ofQ q) := by
  have h1 := R.mul_le_mul_nonneg (R.ofQ_le h) (R.ofQ_le (invSucc_nonneg H)) |> fun h => R.le_trans h (R.le_of_eqv (grid_eqv q a H))
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (a + n * invSucc H)) (e2 := .add (.const a) (.mul (.const n) (.const (invSucc H))))
    fun _ => Q.eqv_refl _)) (R.le_trans (R.add_le_add (R.le_refl _) h1) (R.le_of_eqv ?_))
  exact RE.eqv [] (e1 := .add (.const a) (.add (.const q) (.neg (.const a)))) (e2 := .const q) fun _ => by simp only [RE.ev]; qeq

/-- From `(q − a)(H+1) ≤ n`: `q ≤ a + n/(H+1)`. -/
theorem grid_hi {q a : Q} {H : Nat} {n : Q} (h : Q.Le ((q + -a) * mq (H + 1)) n) :
    R.Le (R.ofQ q) (R.ofQ (a + n * invSucc H)) := by
  have h1 := R.mul_le_mul_nonneg (R.ofQ_le h) (R.ofQ_le (invSucc_nonneg H)) |> fun h => R.le_trans (R.le_of_eqv (R.eqv_symm (grid_eqv q a H))) h
  refine R.le_trans (R.le_of_eqv ?_) (R.le_trans (R.add_le_add (R.le_refl _) h1) (R.le_of_eqv (RE.eqv []
    (e1 := .add (.const a) (.mul (.const n) (.const (invSucc H)))) (e2 := .const (a + n * invSucc H)) fun _ => Q.eqv_refl _)))
  exact RE.eqv [] (e1 := .const q) (e2 := .add (.const a) (.add (.const q) (.neg (.const a)))) fun _ => by simp only [RE.ev]; qeq

/-- The integer floor of a rational: `⌊r⌋ ≤ r < ⌊r⌋ + 1`. -/
theorem qfloor_spec (r : Q) : Q.Le (ofInt (r.num / (r.den : Int))) r ∧ Q.Lt r (ofInt (r.num / (r.den : Int) + 1)) := by
  have hd : (0 : Int) < r.den := Int.ofNat_lt.mpr r.den_pos
  constructor
  · unfold Q.Le ofInt; simp only; have := Int.ediv_mul_le r.num (by omega : (r.den : Int) ≠ 0); push_cast; omega
  · unfold Q.Lt ofInt; simp only; have := Int.lt_ediv_add_one_mul_self r.num hd; push_cast; omega

theorem grid_tau (H : Nat) : Q.Le (invSucc (2 * H + 1)) (invSucc H) := invSucc_anti (by omega)

theorem lem_lo {x : R} {σ c b : Q} (hq : R.Le (R.ofQ b) x) (h : Q.Le (σ + -c) b) : R.Le (R.ofQ σ + -R.ofQ c) x :=
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.const σ) (.neg (.const c))) (e2 := .const (σ + -c)) fun _ => Q.eqv_refl _))
    (R.le_trans (R.ofQ_le h) hq)

theorem lem_hi {x : R} {σ c b : Q} (hq : R.Le x (R.ofQ b)) (h : Q.Le b (σ + c)) : R.Le x (R.ofQ σ + R.ofQ c) :=
  R.le_trans hq (R.le_trans (R.ofQ_le h) (R.le_of_eqv (RE.eqv [] (e1 := .const (σ + c)) (e2 := .add (.const σ) (.const c))
    fun _ => Q.eqv_refl _)))

/-- **A grid on an interval**: every `x ∈ [a, a + I/(H+1)]` is within `2/(H+1)` of a grid point. -/
theorem grid1 {x : R} {a : Q} {H I : Nat} (h1 : R.Le (R.ofQ a) x) (h2 : R.Le x (R.ofQ (a + mq I * invSucc H))) :
    ∃ i, i ≤ I ∧ R.Le (R.abs (x + -R.ofQ (a + mq i * invSucc H))) (R.ofQ (invSucc H + invSucc H)) := by
  have hq1 := seq_hi' x (2 * H + 1)
  have hq2 := seq_lo' x (2 * H + 1)
  generalize x.seq (2 * H + 1) = q at hq1 hq2
  obtain ⟨hf1, hf2⟩ := qfloor_spec ((q + -a) * mq (H + 1))
  generalize ((q + -a) * mq (H + 1)).num / (((q + -a) * mq (H + 1)).den : Int) = f at hf1 hf2
  have ht := grid_tau H
  have hg0 := invSucc_nonneg H
  have h2g : Q.Le (invSucc (2 * H + 1)) (invSucc H + invSucc H) := Q.le_trans ht (Q.le_add_of_nonneg_right hg0)
  rcases Int.lt_or_le f 0 with hneg | hpos
  · -- below the first point
    have hr : Q.Le ((q + -a) * mq (H + 1)) (mq 0) :=
      Q.le_trans (Q.le_of_lt hf2) (by unfold Q.Le mq ofInt; simp only; push_cast; omega)
    have hqa := R.ofQ_le_reflect (grid_hi hr)
    refine ⟨0, Nat.zero_le _, abs_win (c' := invSucc (2 * H + 1)) (lem_lo h1 ?_) (lem_hi hq1 (Q.add_le_add hqa (Q.le_refl _))) h2g⟩
    exact Q.le_of_eqv_of_le (a := a + -(invSucc H + invSucc H)) (by qeq) (Q.le_trans (qadd_l a (qneg_nonpos (Q.add_nonneg hg0 hg0)))
      (Q.le_of_le_of_eqv (Q.le_refl _) (show Q.Eqv (a + 0) a by qeq)))
  · obtain ⟨n, rfl⟩ : ∃ n : Nat, f = (n : Int) := ⟨f.toNat, by omega⟩
    rcases Nat.lt_or_ge I n with hbig | hle
    · -- beyond the last point: impossible
      exfalso
      have hI : Q.Le (mq (I + 1)) ((q + -a) * mq (H + 1)) := Q.le_trans (ofInt_le (by omega)) hf1
      have hl := R.ofQ_le_reflect (grid_lo hI)
      have hx := R.ofQ_le_reflect (R.le_trans hq2 h2)
      have hc := Q.le_trans (Q.add_le_add hl (Q.le_refl (-invSucc (2 * H + 1)))) hx
      have e : Q.Eqv (a + mq (I + 1) * invSucc H + -invSucc (2 * H + 1)) ((a + mq I * invSucc H) + invSucc (2 * H + 1)) := by qeq
      exact Q.lt_irrefl _ (Q.lt_of_lt_of_le (Q.lt_add_of_pos (invSucc_pos' (2 * H + 1))) (Q.le_of_eqv_of_le e hc))
    · have hl := R.ofQ_le_reflect (grid_lo hf1)
      have hh := R.ofQ_le_reflect (grid_hi (Q.le_of_lt hf2))
      refine ⟨n, hle, abs_win (c' := invSucc H + invSucc (2 * H + 1)) (lem_lo hq2 ?_) (lem_hi hq1 ?_) (Q.add_le_add (Q.le_refl _) ht)⟩
      · exact Q.le_trans (qadd_l _ (qneg_mono h2g)) (Q.add_le_add hl (Q.le_refl _))
      · exact Q.le_trans (Q.add_le_add hh (Q.le_refl _)) (Q.le_of_eqv_of_le (Q.eqv_refl _) (Q.le_of_le_of_eqv (Q.le_refl _)
          (by unfold ofInt; qeq)))

/-! ## The alternative at one centre -/

section Alt
variable {F F' : Cx → Cx} {z0 : Cx} {m' : Nat} {ωF ωu : Nat → Nat} {BF BF' X : Nat}
  (hF : HasDerivOnD (DB z0 m') (fun w _ => F w) (fun w _ => F' w) ωF)
  (hFe : ∀ {a b : Cx}, Eqv a b → Eqv (F a) (F b))
  (hF'e : ∀ {a b : Cx}, Eqv a b → Eqv (F' a) (F' b))
  (hBF : ∀ w, DB z0 m' w → R.Le (norm (F w)) (R.ofQ (mq BF)))
  (hBF' : ∀ w, DB z0 m' w → R.Le (norm (F' w)) (R.ofQ (mq BF')))
  (hFuc : ∀ k z w, DS z0 m' z → DS z0 m' w → R.Le (norm (z + -w)) (R.ofQ (invSucc (ωu k))) →
    R.Le (norm (F z + -F w)) (R.ofQ (invSucc k)))
  (hFB : ∀ w, DS z0 m' w → R.Le (norm (F w)) (R.ofQ (mq X)))

include hF hFe hF'e hBF hBF' hFuc hFB in
/-- **The alternative**: for `F` holomorphic on the Taylor disc with `‖F(z₀)‖ ≥ 1/(z+1)`, **either `F` has an exact zero
  in the window, or `‖F‖ ≥ 1/A` on the whole inner square** (`v = (z − z₀)(16m'+16)`, `|Re v|, |Im v| ≤ 1/5`). -/
theorem holo_alt (hX : 1 ≤ X) {z : Nat} (hg : R.Le (R.ofQ (invSucc z)) (norm (F z0))) :
    (∃ v, hWin.In v ∧ Eqv (hGv F z0 m' v) (ofR (R.ofQ 0))) ∨
    ∀ x : Cx, R.Le (R.abs x.re) (R.ofQ q15) → R.Le (R.abs x.im) (R.ofQ q15) →
      R.Le (R.ofQ (invSucc (hbA (hFn (hS0 z X) 0) z X m' - 1))) (norm (hGv F z0 m' x)) := by
  by_cases hc : ∃ a, a ∈ (hurM hF hFe hF'e hBF hBF' hFuc hFB hX hg (hS0 z X)).Near 0 ∧ hclose (hS0 z X) a = true
  · left
    obtain ⟨a, ha, hca⟩ := hc
    simp only [hclose, Bool.and_eq_true, decide_eq_true_eq] at hca
    have cr := close_lo (B := hbB z X) rfl hca.1
    have ci := close_lo (B := hbB z X) rfl hca.2
    have hs : HurStart (hurM hF hFe hF'e hBF hBF' hFuc hFB hX hg (hS0 z X)) a :=
      ⟨(mem_of_mem_filter ha).1, cr.1, cr.2, ci.1, ci.2⟩
    exact hurwitz_zero _ hs
  · right
    intro x hx1 hx2
    have hfar : ∀ a, a ∈ (hurM hF hFe hF'e hBF hBF' hFuc hFB hX hg (hS0 z X)).Near 0 →
        R.Le (R.ofQ (invSucc (4 * Sc (hS0 z X) 0 + 3))) (norm (x + -a)) := fun a ha => by
      have hn : hclose (hS0 z X) a = false := by
        cases h : hclose (hS0 z X) a
        · rfl
        · exact absurd ⟨a, ha, h⟩ hc
      simp only [hclose, Bool.and_eq_false_iff, decide_eq_false_iff_not] at hn
      rcases hn with hr | hi
      · exact R.le_trans (far_coord hr hx1) (abs_re_le _)
      · exact R.le_trans (far_coord hi hx2) (abs_im_le _)
    have hW := sq15_win hx1 hx2
    have hgd := (hurM hF hFe hF'e hBF hBF' hFuc hFB hX hg (hS0 z X)).hgood 0 x hW hfar
    have hmd := (hurM hF hFe hF'e hBF hBF' hFuc hFB hX hg (hS0 z X)).hmod 0 x hW
    refine R.le_trans ?_ (sub_le_norm hmd)
    refine R.le_trans ?_ (R.add_le_add hgd (R.le_refl _))
    exact R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc (hbA (hFn (hS0 z X) 0) z X m' - 1)))
      (e2 := .add (.const (mq 2 * invSucc (hbA (hFn (hS0 z X) 0) z X m' - 1))) (.neg (.const (invSucc (hbA (hFn (hS0 z X) 0) z X m' - 1)))))
      fun _ => by simp only [RE.ev]; qeq)

include hF hFe hF'e hBF hBF' hFuc hFB in
/-- **A small value forces an exact zero**: if `‖F‖ < 1/A` somewhere on the inner square, `F` vanishes in the window. -/
theorem holo_near_zero (hX : 1 ≤ X) {z : Nat} (hg : R.Le (R.ofQ (invSucc z)) (norm (F z0))) {x : Cx}
    (hx1 : R.Le (R.abs x.re) (R.ofQ q15)) (hx2 : R.Le (R.abs x.im) (R.ofQ q15))
    (hsmall : R.Lt (norm (hGv F z0 m' x)) (R.ofQ (invSucc (hbA (hFn (hS0 z X) 0) z X m' - 1)))) :
    ∃ v, hWin.In v ∧ Eqv (hGv F z0 m' v) (ofR (R.ofQ 0)) := by
  rcases holo_alt hF hFe hF'e hBF hBF' hFuc hFB hX hg with h | h
  · exact h
  · exact (R.not_lt_of_le (h x hx1 hx2) hsmall).elim

end Alt

/-! ## Pointwise ⇒ uniform on a region -/

/-- The half-width `1/(80(m'+1))` of the square around a centre. -/
abbrev glh (m' : Nat) : Q := q15 * invSucc (16 * m' + 15)
abbrev glc (m' : Nat) : Q := mq (16 * m' + 15 + 1)

theorem gresc_part {m' : Nat} {t : R} (h : R.Le (R.abs t) (R.ofQ (glh m'))) {u : R} (hu : R.Eqv u (R.ofQ (glc m') * t)) :
    R.Le (R.abs u) (R.ofQ q15) :=
  R.le_trans (R.le_of_eqv (R.eqv_trans (R.abs_respects hu) (R.eqv_trans (R.abs_mul_eqv _ _)
    (R.mul_respects (R.abs_of_nonneg (R.ofQ_le (ofInt_nonneg _))) (R.eqv_refl _)))))
    (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) h) (R.le_of_eqv (R.eqv_trans (ofQ_mulE _ _)
      (R.ofQ_eqv (by unfold glc glh q15; qeq)))))

theorem gresc_re (m' : Nat) (z0 s : Cx) : R.Eqv (ofR (R.ofQ (glc m')) * (s + -z0)).re (R.ofQ (glc m') * (s.re + -z0.re)) :=
  RE.eqv [R.ofQ (glc m'), s.re, z0.re, s.im, z0.im] (e1 := .add (.mul (.var 0) (.add (.var 1) (.neg (.var 2))))
    (.neg (.mul (.const 0) (.add (.var 3) (.neg (.var 4)))))) (e2 := .mul (.var 0) (.add (.var 1) (.neg (.var 2)))) fun v => by qrc

theorem gresc_im (m' : Nat) (z0 s : Cx) : R.Eqv (ofR (R.ofQ (glc m')) * (s + -z0)).im (R.ofQ (glc m') * (s.im + -z0.im)) :=
  RE.eqv [R.ofQ (glc m'), s.re, z0.re, s.im, z0.im] (e1 := .add (.mul (.var 0) (.add (.var 3) (.neg (.var 4))))
    (.mul (.const 0) (.add (.var 1) (.neg (.var 2))))) (e2 := .mul (.var 0) (.add (.var 3) (.neg (.var 4)))) fun v => by qrc

theorem grescale_back (m' : Nat) (z0 s : Cx) :
    Eqv (z0 + ofR (R.ofQ (invSucc (16 * m' + 15))) * (ofR (R.ofQ (glc m')) * (s + -z0))) s := by
  have e : R.Eqv (R.ofQ (invSucc (16 * m' + 15)) * R.ofQ (glc m')) (R.ofQ 1) :=
    R.eqv_trans (ofQ_mulE _ _) (R.ofQ_eqv (by unfold glc; qeq))
  exact ⟨R.eqv_trans (RE.eqv [R.ofQ (invSucc (16 * m' + 15)), R.ofQ (glc m'), z0.re, z0.im, s.re, s.im]
      (e1 := .add (.var 2) (.add (.mul (.var 0) (.add (.mul (.var 1) (.add (.var 4) (.neg (.var 2))))
        (.neg (.mul (.const 0) (.add (.var 5) (.neg (.var 3))))))) (.neg (.mul (.const 0)
        (.add (.mul (.var 1) (.add (.var 5) (.neg (.var 3)))) (.mul (.const 0) (.add (.var 4) (.neg (.var 2)))))))))
      (e2 := .add (.var 2) (.mul (.mul (.var 0) (.var 1)) (.add (.var 4) (.neg (.var 2))))) (fun v => by qrc))
      (R.eqv_trans (R.add_respects (R.eqv_refl _) (R.mul_respects e (R.eqv_refl _)))
        (RE.eqv [z0.re, s.re] (e1 := .add (.var 0) (.mul (.const 1) (.add (.var 1) (.neg (.var 0))))) (e2 := .var 1)
          fun v => by qrc)),
    R.eqv_trans (RE.eqv [R.ofQ (invSucc (16 * m' + 15)), R.ofQ (glc m'), z0.re, z0.im, s.re, s.im]
      (e1 := .add (.var 3) (.add (.mul (.var 0) (.add (.mul (.var 1) (.add (.var 5) (.neg (.var 3))))
        (.mul (.const 0) (.add (.var 4) (.neg (.var 2)))))) (.mul (.const 0)
        (.add (.mul (.var 1) (.add (.var 4) (.neg (.var 2)))) (.neg (.mul (.const 0) (.add (.var 5) (.neg (.var 3)))))))))
      (e2 := .add (.var 3) (.mul (.mul (.var 0) (.var 1)) (.add (.var 5) (.neg (.var 3))))) (fun v => by qrc))
      (R.eqv_trans (R.add_respects (R.eqv_refl _) (R.mul_respects e (R.eqv_refl _)))
        (RE.eqv [z0.im, s.im] (e1 := .add (.var 0) (.mul (.const 1) (.add (.var 1) (.neg (.var 0))))) (e2 := .var 1)
          fun v => by qrc))⟩

theorem gds_db {z0 : Cx} {m : Nat} {w : Cx} (h : DS z0 m w) : DB z0 m w :=
  R.le_trans h (R.ofQ_le (by unfold Q.Le rho mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; omega))

/-- The square lies in the Taylor disc. -/
theorem gsq_db {m' : Nat} {σ y0 : Q} {s : Cx} (h1 : R.Le (R.abs (s.re + -R.ofQ σ)) (R.ofQ (glh m')))
    (h2 : R.Le (R.abs (s.im + -R.ofQ y0)) (R.ofQ (glh m'))) : DB (ctr σ y0) m' s :=
  R.le_trans (R.add_le_add h1 h2) (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (glh m')) (.const (glh m')))
    (e2 := .const (glh m' + glh m')) fun _ => Q.eqv_refl _)) (R.ofQ_le (by
      unfold glh q15 rho Q.Le mq ofInt invSucc; simp only [add_num, add_den, mul_num, mul_den]
      simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_one, Int.cast_ofNat_Int, Int.one_mul, Int.mul_one]
      have e1 : (5 * (16 * (m' : Int) + 15 + 1) + 5 * (16 * (m' : Int) + 15 + 1)) * ((m' : Int) + 1) =
          160 * (((m' : Int) + 1) * ((m' : Int) + 1)) := by iring
      have e2 : 4 * (5 * (16 * (m' : Int) + 15 + 1) * (5 * (16 * (m' : Int) + 15 + 1))) =
          25600 * (((m' : Int) + 1) * ((m' : Int) + 1)) := by iring
      rw [e1, e2]
      have h0 : (0 : Int) ≤ ((m' : Int) + 1) * ((m' : Int) + 1) := Int.mul_nonneg (by omega) (by omega)
      omega)))

section Region
variable {D : Cx → Prop} {F F' : Cx → Cx} {ωF ωu : Nat → Nat} {BF BF' : Nat}
  (hF : HasDerivOnD D (fun w _ => F w) (fun w _ => F' w) ωF)
  (hFe : ∀ {a b : Cx}, Eqv a b → Eqv (F a) (F b))
  (hF'e : ∀ {a b : Cx}, Eqv a b → Eqv (F' a) (F' b))
  (hBF : ∀ w, D w → R.Le (norm (F w)) (R.ofQ (mq BF)))
  (hBF' : ∀ w, D w → R.Le (norm (F' w)) (R.ofQ (mq BF')))
  (hFuc : ∀ k z w, D z → D w → R.Le (norm (z + -w)) (R.ofQ (invSucc (ωu k))) →
    R.Le (norm (F z + -F w)) (R.ofQ (invSucc k)))

include hF hFe hF'e hBF hBF' hFuc in
/-- **Pointwise ⇒ uniform near a centre**: if `F` is pointwise apart from `0` on `D` and the Taylor disc of index `m'`
  around `σ + iy₀` lies in `D`, one rate serves the square `|Re s − σ|, |Im s − y₀| ≤ 1/(80(m'+1))`. -/
theorem holo_local (hB1 : 1 ≤ BF) (hpt : ∀ w, D w → ∃ k, R.Le (R.ofQ (invSucc k)) (norm (F w)))
    {m' : Nat} {σ y0 : Q} (hD : ∀ w, DB (ctr σ y0) m' w → D w) :
    ∃ k, ∀ s : Cx, R.Le (R.abs (s.re + -R.ofQ σ)) (R.ofQ (glh m')) → R.Le (R.abs (s.im + -R.ofQ y0)) (R.ofQ (glh m')) →
      R.Le (R.ofQ (invSucc k)) (norm (F s)) := by
  have hF0 : HasDerivOnD (DB (ctr σ y0) m') (fun w _ => F w) (fun w _ => F' w) ωF :=
    fun k z h hz hzh hh => hF k z h (hD _ hz) (hD _ hzh) hh
  have hc0 : DB (ctr σ y0) m' (ctr σ y0) :=
    R.le_trans (R.le_of_eqv (norm_zero_eqv (sub_self_zero _))) (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _)))
  obtain ⟨z, hz⟩ := hpt _ (hD _ hc0)
  rcases holo_alt hF0 hFe hF'e (fun w hw => hBF w (hD w hw)) (fun w hw => hBF' w (hD w hw))
    (fun k a b ha hb hab => hFuc k a b (hD a (gds_db ha)) (hD b (gds_db hb)) hab) (fun w hw => hBF w (hD w (gds_db hw)))
    hB1 hz with h0 | hlow
  · exfalso
    obtain ⟨v, hv, h0⟩ := h0
    obtain ⟨k, hk⟩ := hpt _ (hD _ (gds_db (in_DS m' (ctr σ y0) (win_four hv))))
    exact not_le_zero_inv k hk (R.le_of_eqv (R.eqv_trans (norm_respects h0) (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (R.le_refl _)))))
  · refine ⟨hbA (hFn (hS0 z BF) 0) z BF m' - 1, fun s hs1 hs2 => ?_⟩
    have hd := hlow (ofR (R.ofQ (glc m')) * (s + -ctr σ y0)) (gresc_part hs1 (gresc_re m' (ctr σ y0) s)) (gresc_part hs2 (gresc_im m' (ctr σ y0) s))
    exact R.le_trans hd (R.le_of_eqv (norm_respects (hFe (grescale_back m' _ s))))

/-- The grid step `1/(160(m'+1))`: two steps make the half-width of a square. -/
abbrev gst (m' : Nat) : Nat := 160 * m' + 159

theorem two_gst (m' : Nat) : Q.Eqv (invSucc (gst m') + invSucc (gst m')) (glh m') := by unfold glh q15; qeqN

/-- The Taylor disc around a grid centre stays in the `4/(m'+1)`-neighbourhood of the rectangle. -/
theorem db_box {m' : Nat} {σ y0 : Q} {w : Cx} (hw : DB (ctr σ y0) m' w) :
    R.Le (R.ofQ (σ + -(mq 4 * rho m'))) w.re ∧ R.Le w.re (R.ofQ (σ + mq 4 * rho m')) ∧
      R.Le (R.ofQ (y0 + -(mq 4 * rho m'))) w.im ∧ R.Le w.im (R.ofQ (y0 + mq 4 * rho m')) := by
  have hre := R.le_trans (abs_re_le (w + -ctr σ y0)) hw
  have him := R.le_trans (abs_im_le (w + -ctr σ y0)) hw
  have c1 : ∀ (u : Q) (c : Q), R.Eqv (R.ofQ (u + -c)) (R.ofQ u + -R.ofQ c) := fun u c =>
    RE.eqv [] (e1 := .const (u + -c)) (e2 := .add (.const u) (.neg (.const c))) fun _ => Q.eqv_refl _
  have c2 : ∀ (u : Q) (c : Q), R.Eqv (R.ofQ u + R.ofQ c) (R.ofQ (u + c)) := fun u c =>
    RE.eqv [] (e1 := .add (.const u) (.const c)) (e2 := .const (u + c)) fun _ => Q.eqv_refl _
  exact ⟨R.le_trans (R.le_of_eqv (c1 _ _)) (lo_absR hre), R.le_trans (hi_absR hre) (R.le_of_eqv (c2 _ _)),
    R.le_trans (R.le_of_eqv (c1 _ _)) (lo_absR him), R.le_trans (hi_absR him) (R.le_of_eqv (c2 _ _))⟩

include hF hFe hF'e hBF hBF' hFuc in
/-- **Pointwise ⇒ uniform on a rectangle**: if `F` is pointwise apart from `0` on `D`, and `D` contains the
  `4/(m'+1)`-neighbourhood of `[a, a + I/(160m'+160)] × [b, b + L/(160m'+160)]`, then one rate serves that rectangle. -/
theorem holo_rect (hB1 : 1 ≤ BF) (hpt : ∀ w, D w → ∃ k, R.Le (R.ofQ (invSucc k)) (norm (F w)))
    {m' : Nat} {a b : Q} {I L : Nat}
    (hD : ∀ w : Cx, R.Le (R.ofQ (a + -(mq 4 * rho m'))) w.re → R.Le w.re (R.ofQ ((a + mq I * invSucc (gst m')) + mq 4 * rho m')) →
      R.Le (R.ofQ (b + -(mq 4 * rho m'))) w.im → R.Le w.im (R.ofQ ((b + mq L * invSucc (gst m')) + mq 4 * rho m')) → D w) :
    ∃ k, ∀ s : Cx, R.Le (R.ofQ a) s.re → R.Le s.re (R.ofQ (a + mq I * invSucc (gst m'))) →
      R.Le (R.ofQ b) s.im → R.Le s.im (R.ofQ (b + mq L * invSucc (gst m'))) → R.Le (R.ofQ (invSucc k)) (norm (F s)) := by
  have hloc : ∀ i, i ≤ I → ∀ l, l ≤ L → ∃ k, ∀ s : Cx,
      (R.Le (R.abs (s.re + -R.ofQ (a + mq i * invSucc (gst m')))) (R.ofQ (glh m')) ∧
        R.Le (R.abs (s.im + -R.ofQ (b + mq l * invSucc (gst m')))) (R.ofQ (glh m'))) →
      R.Le (R.ofQ (invSucc k)) (norm (F s)) := fun i hi l hl => by
    have hσ := qadd_l a (qms_le (S := gst m') hi)
    have hy := qadd_l b (qms_le (S := gst m') hl)
    have hσ0 : Q.Le a (a + mq i * invSucc (gst m')) := Q.le_add_of_nonneg_right (qms_nonneg _ _)
    have hy0 : Q.Le b (b + mq l * invSucc (gst m')) := Q.le_add_of_nonneg_right (qms_nonneg _ _)
    obtain ⟨k, hk⟩ := holo_local hF hFe hF'e hBF hBF' hFuc hB1 hpt (m' := m')
      (σ := a + mq i * invSucc (gst m')) (y0 := b + mq l * invSucc (gst m')) (fun w hw => by
        obtain ⟨r1, r2, i1, i2⟩ := db_box hw
        exact hD w (R.le_trans (R.ofQ_le (Q.add_le_add hσ0 (Q.le_refl _))) r1) (R.le_trans r2 (R.ofQ_le (Q.add_le_add hσ (Q.le_refl _))))
          (R.le_trans (R.ofQ_le (Q.add_le_add hy0 (Q.le_refl _))) i1) (R.le_trans i2 (R.ofQ_le (Q.add_le_add hy (Q.le_refl _)))))
    exact ⟨k, fun s hs => hk s hs.1 hs.2⟩
  obtain ⟨K, hK⟩ := fin_max2 (P := fun i l k => ∀ s : Cx,
      (R.Le (R.abs (s.re + -R.ofQ (a + mq i * invSucc (gst m')))) (R.ofQ (glh m')) ∧
        R.Le (R.abs (s.im + -R.ofQ (b + mq l * invSucc (gst m')))) (R.ofQ (glh m'))) →
      R.Le (R.ofQ (invSucc k)) (norm (F s)))
    (fun i l k k' hk h s hs => R.le_trans (R.ofQ_le (invSucc_anti hk)) (h s hs)) I L hloc
  refine ⟨K, fun s h1 h2 h3 h4 => ?_⟩
  obtain ⟨i, hi, hir⟩ := grid1 h1 h2
  obtain ⟨l, hl, hil⟩ := grid1 h3 h4
  have hg := R.le_of_eqv (R.ofQ_eqv (two_gst m'))
  exact hK i hi l hl s ⟨R.le_trans hir hg, R.le_trans hil hg⟩

end Region

end Cx

end TDLean.Constructive
