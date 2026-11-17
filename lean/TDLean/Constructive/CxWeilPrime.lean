/-
  TDLean.Constructive.CxWeilPrime -- **the explicit formula, step 2: one prime term on the right edge**
  (Move 7, stage 3; W861).

  On the right edge `Re w = 3/4` (`Re s = 3/2`), the Dirichlet term `n^{−2w}` (`n = d+1`, `Cx.npow`) against the weight:
  * `Cx.wP_point`: `tfW(3/4 + it)·n^{−2w} = e^{−log n/2}·(h e^{iu·})(−2t + i)` with `u = log n` (`Cx.hLine`), from
    `h(−z) = h(z)` and `e^{a+b} = e^a e^b`;
  * `Cx.hl_loc`, `Cx.hl_dec`: line data for `Cx.hLine u` (from the five-term combination of W824);
    `Cx.locuc_sc2`, `Cx.decay_sc2`: data under `t ↦ 2t`;
  * `Cx.lnat_signs`: the signs of `log n + k` (`k = 0, ±1, ±2`) for every `n`, from certified bounds
    `2 ≤ e ≤ 3` and `7 ≤ e² ≤ 8` (`R.exp_ofQ_ge`/`_le`);
  * **`Cx.prime_line`**: `∫_ℝ tfW(3/4 + it)·n^{−2(3/4+it)} dt = e^{−log n/2}·π·g(log n)` (`g = Cx.gSpl`, the cubic
    B-spline), for every `n ≥ 1`. For `n ≥ 8` it vanishes (`g = 0` beyond `2`), so only `n ≤ 7` contribute.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxWeilSym

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Line data for `hLine` -/

/-- Local uniform continuity of `hLine u`. -/
def hl_loc {u : R} {Bu : Nat} (hu : R.Le (R.abs u) (R.ofQ (mq Bu))) : (ω : Nat → Nat → Nat) ×' LocUC (hLine u) ω :=
  have m0 := hm0 hu
  have m1 := abs_shift hu qa1
  have m2 := abs_shift hu qam1
  have m3 := abs_shift hu qa2
  have m4 := abs_shift hu qam2
  have U := locuc_add (locuc_cmul (ofR (R.ofQ (mq 6))) (lineK4_loc 1 m0 hY1).2)
    (locuc_add (locuc_cmul (ofR (R.ofQ (-mq 4))) (lineK4_loc 1 m1 hY1).2)
      (locuc_add (locuc_cmul (ofR (R.ofQ (-mq 4))) (lineK4_loc 1 m2 hY1).2)
        (locuc_add (lineK4_loc 1 m3 hY1).2 (lineK4_loc 1 m4 hY1).2)))
  ⟨_, locuc_congr (fun w => eqv_symm (sp_point u w)) U⟩

/-- Decay of `hLine u`. -/
def hl_dec {u : R} {Bu : Nat} (hu : R.Le (R.abs u) (R.ofQ (mq Bu))) : (K : Nat) ×' TDecay (hLine u) K :=
  have m0 := hm0 hu
  have m1 := abs_shift hu qa1
  have m2 := abs_shift hu qam1
  have m3 := abs_shift hu qa2
  have m4 := abs_shift hu qam2
  have D := tdecay_add' (decay_cmul (ofR (R.ofQ (mq 6))) (lineK4_tdecay m0 hF1 hY1))
    (tdecay_add' (decay_cmul (ofR (R.ofQ (-mq 4))) (lineK4_tdecay m1 hF1 hY1))
      (tdecay_add' (decay_cmul (ofR (R.ofQ (-mq 4))) (lineK4_tdecay m2 hF1 hY1))
        (tdecay_add' (lineK4_tdecay m3 hF1 hY1) (lineK4_tdecay m4 hF1 hY1))))
  ⟨_, decay_congr (fun w => eqv_symm (sp_point u w)) D⟩

/-! ## Scaling by 2 -/

theorem two_abs (x : R) : R.Eqv (R.abs (R.ofQ (qr 2 0) * x)) (R.ofQ (mq 2) * R.abs x) :=
  R.eqv_trans (R.abs_mul_eqv _ _) (R.mul_respects (R.eqv_trans (R.abs_ofQ_eqv _) (R.ofQ_eqv (by decide))) (R.eqv_refl _))

theorem locuc_sc2 {f : R → Cx} {ω : Nat → Nat → Nat} (hU : LocUC f ω) :
    LocUC (fun u => f (R.ofQ (qr 2 0) * u)) (fun A k => 2 * ω (2 * A) k + 1) := by
  intro A k x y hx hy h
  have b : ∀ t : R, R.Le (R.abs t) (R.ofQ (mq A)) → R.Le (R.abs (R.ofQ (qr 2 0) * t)) (R.ofQ (mq (2 * A))) := fun t ht =>
    R.le_trans (R.le_of_eqv (two_abs t)) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 2)) ht)
      (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq 2)) (.const (mq A))) (e2 := .const (mq (2 * A))) fun v => by qrc)))
  refine hU (2 * A) k _ _ (b x hx) (b y hy) ?_
  have e : R.Eqv (R.abs (R.ofQ (qr 2 0) * x + -(R.ofQ (qr 2 0) * y))) (R.ofQ (mq 2) * R.abs (x + -y)) :=
    R.eqv_trans (R.abs_respects (RE.eqv [x, y] (e1 := .add (.mul (.const (qr 2 0)) (.var 0)) (.neg (.mul (.const (qr 2 0))
      (.var 1)))) (e2 := .mul (.const (qr 2 0)) (.add (.var 0) (.neg (.var 1)))) fun v => by qrc)) (two_abs _)
  refine R.le_trans (R.le_of_eqv e) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 2)) h) ?_)
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq 2)) (.const (invSucc (2 * ω (2 * A) k + 1))))
    (e2 := .const (mq 2 * invSucc (2 * ω (2 * A) k + 1))) fun v => by qrc)) (R.ofQ_le ?_)
  generalize ω (2 * A) k = m
  unfold Q.Le mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; omega

theorem decay_sc2 {f : R → Cx} {K : Nat} (hD : TDecay f K) : TDecay (fun u => f (R.ofQ (qr 2 0) * u)) K := by
  intro n u hu
  refine hD n _ (R.le_trans hu (R.le_trans (R.le_of_eqv (RE.eqv [R.abs u] (e1 := .var 0) (e2 := .add (.var 0) (.const 0))
    fun v => by qrc)) (R.le_trans (R.add_le_add (R.le_refl _) (R.abs_nonneg u)) (R.le_of_eqv (R.eqv_trans
      (RE.eqv [R.abs u] (e1 := .add (.var 0) (.var 0)) (e2 := .mul (.const (mq 2)) (.var 0)) fun v => by qrc)
      (R.eqv_symm (two_abs u)))))))

/-! ## The pointwise identity -/

/-- The right-edge point `3/4 + it`. -/
abbrev rE (t : R) : Cx := ⟨R.ofQ (invSucc 3 + invSucc 1), t⟩

theorem tfW_rE (t : R) : Eqv (tfW (rE t)) (tfH ⟨R.ofQ (qr 2 0) * -t, R.ofQ (mq 1)⟩) := by
  have e : Eqv (wC * rE t + wD) (-(⟨R.ofQ (qr 2 0) * -t, R.ofQ (mq 1)⟩ : Cx)) :=
    ⟨RE.eqv [t] (e1 := .add (.add (.mul (.const 0) (.const (invSucc 3 + invSucc 1))) (.neg (.mul (.const (-mq 2)) (.var 0))))
        (.const 0)) (e2 := .neg (.mul (.const (qr 2 0)) (.neg (.var 0)))) fun v => by qrc,
      RE.eqv [t] (e1 := .add (.add (.mul (.const 0) (.var 0)) (.mul (.const (-mq 2)) (.const (invSucc 3 + invSucc 1))))
        (.const (invSucc 1))) (e2 := .neg (.const (mq 1))) fun v => by qrc⟩
  exact eqv_trans (tfHEnt.eF e) (tfH_even _)

theorem npow_rE_alg (t L : R) :
    Eqv (-((rE t + rE t) * ofR L))
      (ofR (-(L * R.ofQ (invSucc 1))) + (cIm L * ⟨R.ofQ (qr 2 0) * -t, R.ofQ (mq 1)⟩ + ofR (R.ofQ 0))) :=
  ⟨RE.eqv [t, L] (e1 := .neg (.add (.mul (.add (.const (invSucc 3 + invSucc 1)) (.const (invSucc 3 + invSucc 1))) (.var 1))
        (.neg (.mul (.add (.var 0) (.var 0)) (.const 0)))))
      (e2 := .add (.neg (.mul (.var 1) (.const (invSucc 1)))) (.add (.add (.mul (.add (.mul (.const 0) (.var 1))
        (.neg (.mul (.const 1) (.const 0)))) (.mul (.const (qr 2 0)) (.neg (.var 0)))) (.neg (.mul (.add (.mul (.const 0)
          (.const 0)) (.mul (.const 1) (.var 1))) (.const (mq 1))))) (.const 0))) fun v => by qrc,
    RE.eqv [t, L] (e1 := .neg (.add (.mul (.add (.const (invSucc 3 + invSucc 1)) (.const (invSucc 3 + invSucc 1))) (.const 0))
        (.mul (.add (.var 0) (.var 0)) (.var 1))))
      (e2 := .add (.const 0) (.add (.add (.mul (.add (.mul (.const 0) (.var 1)) (.neg (.mul (.const 1) (.const 0))))
        (.const (mq 1))) (.mul (.add (.mul (.const 0) (.const 0)) (.mul (.const 1) (.var 1))) (.mul (.const (qr 2 0))
          (.neg (.var 0))))) (.const 0))) fun v => by qrc⟩

theorem npow_rE (t : R) (d : Nat) :
    Eqv (npow (rE t + rE t) d)
      (ofR (R.exp (-(R.lnat d * R.ofQ (invSucc 1)))) * eIm (R.lnat d) ⟨R.ofQ (qr 2 0) * -t, R.ofQ (mq 1)⟩) := by
  show Eqv (exp (-((rE t + rE t) * ofR (R.lnat d)))) _
  refine eqv_trans (exp_respects (npow_rE_alg t (R.lnat d))) (eqv_trans (exp_add _ _) ?_)
  exact mul_respects (exp_ofR _) (eqv_symm (eIm_exp _ _))

/-- **The prime term, pointwise**: `tfW(3/4 + it)·n^{−2w} = e^{−log n/2}·hLine(log n)(−2t)`. -/
theorem wP_point (t : R) (d : Nat) :
    Eqv (tfW (rE t) * npow (rE t + rE t) d)
      (ofR (R.exp (-(R.lnat d * R.ofQ (invSucc 1)))) * hLine (R.lnat d) (R.ofQ (qr 2 0) * -t)) := by
  refine eqv_trans (mul_respects (tfW_rE t) (npow_rE t d)) ?_
  show Eqv _ (_ * (tfH ⟨R.ofQ (qr 2 0) * -t, R.ofQ (mq 1)⟩ * eIm (R.lnat d) ⟨R.ofQ (qr 2 0) * -t, R.ofQ (mq 1)⟩))
  generalize tfH ⟨R.ofQ (qr 2 0) * -t, R.ofQ (mq 1)⟩ = A
  generalize eIm (R.lnat d) ⟨R.ofQ (qr 2 0) * -t, R.ofQ (mq 1)⟩ = B
  generalize ofR (R.exp (-(R.lnat d * R.ofQ (invSucc 1)))) = E
  exact CE.eqv [A, B, E] (e1 := .mul (.var 0) (.mul (.var 2) (.var 1))) (e2 := .mul (.var 2) (.mul (.var 0) (.var 1)))
    (fun v => by cering) (fun v => by cering)

/-! ## The signs of `log n + k` -/

theorem e_ge2 : R.Le (R.ofQ (mq 2)) (R.exp (R.ofQ (mq 1))) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge (mq 1) (K := 12) (by decide))

theorem e_le3 : R.Le (R.exp (R.ofQ (mq 1))) (R.ofQ (mq 3)) :=
  R.le_trans (R.exp_ofQ_le (mq 1) (K := 12) (by decide)) (R.ofQ_le (by decide +kernel))

theorem e2_ge7 : R.Le (R.ofQ (mq 7)) (R.exp (R.ofQ (mq 2))) :=
  R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge (mq 2) (K := 20) (by decide))

theorem e2_le8 : R.Le (R.exp (R.ofQ (mq 2))) (R.ofQ (mq 8)) :=
  R.le_trans (R.exp_ofQ_le (mq 2) (K := 20) (by decide)) (R.ofQ_le (by decide +kernel))

theorem lnat_le_of {d c : Nat} (h : R.Le (R.ofQ (mq (d + 1))) (R.exp (R.ofQ (mq c)))) : R.Le (R.lnat d) (R.ofQ (mq c)) :=
  R.le_of_exp_le (R.le_trans (R.le_of_eqv (R.exp_lnat d)) h)

theorem lnat_ge_of {d c : Nat} (h : R.Le (R.exp (R.ofQ (mq c))) (R.ofQ (mq (d + 1)))) : R.Le (R.ofQ (mq c)) (R.lnat d) :=
  R.le_of_exp_le (R.le_trans h (R.le_of_eqv (R.eqv_symm (R.exp_lnat d))))

theorem sgn_pos {x : R} (h : R.Le (R.ofQ 0) x) : R.Le (R.ofQ 0) x ∨ R.Le x (R.ofQ 0) := Or.inl h
theorem sgn_neg {x : R} (h : R.Le x (R.ofQ 0)) : R.Le (R.ofQ 0) x ∨ R.Le x (R.ofQ 0) := Or.inr h

theorem shift_ge {x : R} {c : Q} (h : R.Le (R.ofQ (-c)) x) : R.Le (R.ofQ 0) (x + R.ofQ c) :=
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .add (.const (-c)) (.const c)) fun v => by qrc))
    (R.add_le_add h (R.le_refl _))

theorem shift_le {x : R} {c : Q} (h : R.Le x (R.ofQ (-c))) : R.Le (x + R.ofQ c) (R.ofQ 0) :=
  R.le_trans (R.add_le_add h (R.le_refl _)) (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (-c)) (.const c)) (e2 := .const 0)
    fun v => by qrc))

/-- **The signs of `log n + k`** for every `n = d + 1`. -/
theorem lnat_signs (d : Nat) :
    (R.Le (R.ofQ 0) (R.lnat d) ∨ R.Le (R.lnat d) (R.ofQ 0)) ∧
    (R.Le (R.ofQ 0) (R.lnat d + R.ofQ 1) ∨ R.Le (R.lnat d + R.ofQ 1) (R.ofQ 0)) ∧
    (R.Le (R.ofQ 0) (R.lnat d + R.ofQ (-1)) ∨ R.Le (R.lnat d + R.ofQ (-1)) (R.ofQ 0)) ∧
    (R.Le (R.ofQ 0) (R.lnat d + R.ofQ (mq 2)) ∨ R.Le (R.lnat d + R.ofQ (mq 2)) (R.ofQ 0)) ∧
    (R.Le (R.ofQ 0) (R.lnat d + R.ofQ (-mq 2)) ∨ R.Le (R.lnat d + R.ofQ (-mq 2)) (R.ofQ 0)) := by
  have h0 := R.lnat_nonneg d
  refine ⟨sgn_pos h0, sgn_pos (shift_ge (R.le_trans (R.ofQ_le (by decide)) h0)),
    ?_, sgn_pos (shift_ge (R.le_trans (R.ofQ_le (by decide)) h0)), ?_⟩
  · cases Nat.lt_or_ge d 2 with
    | inl hd =>
      exact sgn_neg (shift_le (R.le_trans (R.lnat_le (Nat.le_of_lt_succ hd)) (R.le_trans (lnat_le_of (d := 1)
        (R.le_trans (R.ofQ_le (by decide)) e_ge2)) (R.ofQ_le (by decide)))))
    | inr hd =>
      exact sgn_pos (shift_ge (R.le_trans (R.ofQ_le (by decide)) (R.le_trans (lnat_ge_of (d := 2)
        (R.le_trans e_le3 (R.ofQ_le (by decide)))) (R.lnat_le hd))))
  · cases Nat.lt_or_ge d 7 with
    | inl hd =>
      exact sgn_neg (shift_le (R.le_trans (R.lnat_le (Nat.le_of_lt_succ hd)) (R.le_trans (lnat_le_of (d := 6)
        (R.le_trans (R.ofQ_le (by decide)) e2_ge7)) (R.ofQ_le (by decide)))))
    | inr hd =>
      exact sgn_pos (shift_ge (R.le_trans (R.ofQ_le (by decide)) (R.le_trans (lnat_ge_of (d := 7)
        (R.le_trans e2_le8 (R.ofQ_le (by decide)))) (R.lnat_le hd))))

/-! ## The prime term on the line -/

theorem lnat_absB (d : Nat) : R.Le (R.abs (R.lnat d)) (R.ofQ (mq d)) :=
  R.le_of_eqv_of_le (R.abs_of_nonneg (R.lnat_nonneg d)) (R.lnat_le_nat d)

/-- **One prime term**: `∫_ℝ tfW(3/4 + it)·n^{−2(3/4+it)} dt = e^{−log n/2}·π·g(log n)`, `n = d + 1`. -/
theorem prime_line (d : Nat) {ω : Nat → Nat → Nat} {K : Nat}
    (hU : LocUC (fun t => tfW (rE t) * npow (rE t + rE t) d) ω) (hD : TDecay (fun t => tfW (rE t) * npow (rE t + rE t) d) K) :
    Eqv (LInt _ hU hD) (ofR (R.exp (-(R.lnat d * R.ofQ (invSucc 1)))) *
      (ofR (R.ofQ (invSucc 1)) * ofR (R.ofQ (mq 2) * R.pi * gSpl (R.lnat d)))) := by
  have hu := lnat_absB d
  have U := (hl_loc hu).2
  have D := (hl_dec hu).2
  have U2 := locuc_sc2 U
  have D2 := decay_sc2 D
  have U2n := locuc_neg U2
  have D2n := decay_neg D2
  have Uc := locuc_cmul (ofR (R.exp (-(R.lnat d * R.ofQ (invSucc 1))))) U2n
  have Dc := decay_cmul (ofR (R.exp (-(R.lnat d * R.ofQ (invSucc 1))))) D2n
  have c1 := LInt_congr hU hD Uc Dc (fun t => wP_point t d)
  have c2 := LInt_cmul (ofR (R.exp (-(R.lnat d * R.ofQ (invSucc 1))))) U2n D2n Uc Dc
  have c3 := LInt_neg U2 D2 U2n D2n
  have c4 := LInt_scale (p := 2) (q := 0) (by decide) U D U2 D2
  obtain ⟨s0, s1, s2, s3, s4⟩ := lnat_signs d
  have c5 := spline_ft hu s0 s1 s2 s3 s4 U D
  refine eqv_trans c1 (eqv_trans c2 (mul_respects (eqv_refl _) ?_))
  refine eqv_trans c3 ?_
  -- `∫ f(2u) = ½ ∫ f`
  have half : Eqv (ofR (R.ofQ (invSucc 1)) * (ofR (R.ofQ (qr 2 0)) * LInt (fun u => hLine (R.lnat d) (R.ofQ (qr 2 0) * u)) U2 D2))
      (LInt (fun u => hLine (R.lnat d) (R.ofQ (qr 2 0) * u)) U2 D2) := by
    generalize LInt (fun u => hLine (R.lnat d) (R.ofQ (qr 2 0) * u)) U2 D2 = X
    exact ⟨RE.eqv [X.re, X.im] (e1 := .add (.mul (.const (invSucc 1)) (.add (.mul (.const (qr 2 0)) (.var 0))
        (.neg (.mul (.const 0) (.var 1))))) (.neg (.mul (.const 0) (.add (.mul (.const (qr 2 0)) (.var 1))
          (.mul (.const 0) (.var 0)))))) (e2 := .var 0) fun v => by qrc,
      RE.eqv [X.re, X.im] (e1 := .add (.mul (.const (invSucc 1)) (.add (.mul (.const (qr 2 0)) (.var 1))
        (.mul (.const 0) (.var 0)))) (.mul (.const 0) (.add (.mul (.const (qr 2 0)) (.var 0))
          (.neg (.mul (.const 0) (.var 1)))))) (e2 := .var 1) fun v => by qrc⟩
  exact eqv_trans (eqv_symm half) (mul_respects (eqv_refl _) (eqv_trans c4 c5))

end Cx

end TDLean.Constructive
