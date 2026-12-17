/-
  TDLean.Constructive.CxWeilPole -- **W867: the pole term of the Weil explicit formula by residues**
  (move 7, stage 3, item 4).

  **`Cx.wPole_val`**: `wPole = ∫_ℝ tfW(3/4 + it)·(1/w + 1/(w − 1/2)) dt = π·(tfW(0) + tfW(1/2))`, i.e.
  `π·(h(i/2) + h(−i/2))` for the test weight `h = |f̂|²` (`tfW(w) = h(−2iw + i/2)`).

  Proof: on the rectangles `R_N = [−1/4, 3/4] × [−(N+1), N+1]` the Cauchy integral formula (`Cx.rect_cif`) at the
  rational points `0` and `1/2` gives `∮ tfW·(kern₀ + kern_{1/2}) = 2πi (tfW(0) + tfW(1/2))`; the integrand is odd
  about `1/4` (`Cx.kern_refl0`, `Cx.kern_refl1`, `Cx.tfW_refl`), so the contour integral is twice the bottom side plus
  the right edge (`Cx.rint_odd`); on the right edge the kernels are `1/w`, `1/(w − 1/2)`; the bottom side is
  `O(1/N)` (`Cx.tfW_hz`: `|tfW(x + iy)| ≤ CW/(N+1)` for `|y| ≥ N+1`, `−1/4 ≤ x ≤ 3/4`); the limit is
  `Cx.edge_lim`.

  Nothing here is progress on RH.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxWeilTerms
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## The weight on horizontal lines -/

/-- **`|tfW(x + iy)| ≤ CW/(N+1)`** for `−1/4 ≤ x ≤ 3/4`, `|y| ≥ N + 1`. -/
theorem tfW_hz {z : Cx} {N : Nat} (h1 : R.Le (R.ofQ (-invSucc 3)) z.re) (h2 : R.Le z.re (R.ofQ (invSucc 3 + invSucc 1)))
    (hy : R.Le (R.ofQ (mq (N + 1))) (R.abs z.im)) : R.Le (norm (tfW z)) (R.ofQ (mq CW * invSucc N)) := by
  have e : Eqv (wC * z + wD) ⟨R.ofQ (mq 2) * z.im, R.ofQ (invSucc 1) + -(R.ofQ (mq 2) * z.re)⟩ :=
    ⟨RE.eqv [z.re, z.im] (e1 := .add (.add (.mul (.const 0) (.var 0)) (.neg (.mul (.const (-mq 2)) (.var 1)))) (.const 0))
        (e2 := .mul (.const (mq 2)) (.var 1)) fun v => by qrc,
      RE.eqv [z.re, z.im] (e1 := .add (.add (.mul (.const 0) (.var 1)) (.mul (.const (-mq 2)) (.var 0))) (.const (invSucc 1)))
        (e2 := .add (.const (invSucc 1)) (.neg (.mul (.const (mq 2)) (.var 0)))) fun v => by qrc⟩
  have hT : Eqv (tfW z) (tfH ⟨R.ofQ (mq 2) * z.im, R.ofQ (invSucc 1) + -(R.ofQ (mq 2) * z.re)⟩) := tfHEnt.eF e
  refine R.le_trans (R.le_of_eqv (norm_respects hT)) ?_
  generalize hu : (⟨R.ofQ (mq 2) * z.im, R.ofQ (invSucc 1) + -(R.ofQ (mq 2) * z.re)⟩ : Cx) = u
  have hure : R.Eqv u.re (R.ofQ (mq 2) * z.im) := by rw [← hu]; exact R.eqv_refl _
  have huim : R.Eqv u.im (R.ofQ (invSucc 1) + -(R.ofQ (mq 2) * z.re)) := by rw [← hu]; exact R.eqv_refl _
  have hd := tfH_decay u
  -- `|Im u| ≤ 1`
  have hm2 : R.Le (R.ofQ 0) (R.ofQ (mq 2)) := R.ofQ_le (ofInt_nonneg 2)
  have a1 : R.Le u.im (R.ofQ (mq 1)) := by
    refine R.le_trans (R.le_of_eqv huim) (R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg
      (R.mul_le_mul_left' hm2 h1))) (R.le_of_eqv ?_))
    exact RE.eqv [] (e1 := .add (.const (invSucc 1)) (.neg (.mul (.const (mq 2)) (.const (-invSucc 3)))))
      (e2 := .const (mq 1)) fun v => by simp only [RE.ev]; decide
  have a2 : R.Le (-u.im) (R.ofQ (mq 1)) := by
    refine R.le_trans (R.le_of_eqv (R.neg_respects huim)) (R.le_trans (R.le_of_eqv (RE.eqv [z.re]
      (e1 := .neg (.add (.const (invSucc 1)) (.neg (.mul (.const (mq 2)) (.var 0)))))
      (e2 := .add (.mul (.const (mq 2)) (.var 0)) (.neg (.const (invSucc 1)))) fun v => by qrc))
      (R.le_trans (R.add_le_add (R.mul_le_mul_left' hm2 h2) (R.le_refl _)) (R.le_of_eqv ?_)))
    exact RE.eqv [] (e1 := .add (.mul (.const (mq 2)) (.const (invSucc 3 + invSucc 1))) (.neg (.const (invSucc 1))))
      (e2 := .const (mq 1)) fun v => by simp only [RE.ev]; decide
  have him := R.abs_le_of_both a1 a2
  have hE : R.Le (R.ofQ (mq (tfC * tfC)) * R.exp (R.abs u.im + R.abs u.im)) (R.ofQ (mq CW)) := by
    refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.le_trans (R.exp_mono (R.le_trans
      (R.add_le_add him him) (R.le_of_eqv (mq_addR 1 1)))) e2_le8)) (R.le_of_eqv ?_)
    exact RE.eqv [] (e1 := .mul (.const (mq (tfC * tfC))) (.const (mq 8))) (e2 := .const (mq CW)) fun v => by
      simp only [RE.ev]; unfold CW; generalize tfC = c; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den,
        Int.natCast_mul]; push_cast; iring
  -- `N + 1 ≤ 1 + (Re u)²`
  have hab : R.Le (R.ofQ (mq (N + 1))) (R.abs u.re) := by
    refine R.le_trans hy (R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv [R.abs z.im] (e1 := .var 0)
      (e2 := .add (.var 0) (.const 0)) fun v => by qrc)) (R.add_le_add (R.le_refl _) (R.abs_nonneg z.im)))
      (R.le_of_eqv ?_))
    refine R.eqv_trans ?_ (R.eqv_symm (R.eqv_trans (R.abs_respects hure) (R.abs_mul_eqv _ _)))
    refine R.eqv_trans ?_ (R.mul_respects (R.eqv_symm (R.eqv_trans (RE.eqv [] (e1 := .abs (.const (mq 2)))
      (e2 := .const (Q.abs (mq 2))) fun _ => Q.eqv_refl _) (R.ofQ_eqv (show Q.Eqv (Q.abs (mq 2)) (mq 2) by decide))))
      (R.eqv_refl _))
    exact RE.eqv [R.abs z.im] (e1 := .add (.var 0) (.var 0)) (e2 := .mul (.const (mq 2)) (.var 0)) fun v => by qrc
  have hsq := sq_ge (ofInt_nonneg _) hab
  have hY : R.Le (R.ofQ (mq (N + 1))) (R.ofQ 1 + u.re * u.re) :=
    R.le_trans (R.ofQ_le (sq_ge_succ N)) (R.le_trans hsq (R.le_trans (R.le_of_eqv (RE.eqv [u.re * u.re]
      (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by qrc)) (R.le_trans (R.add_le_add (R.le_refl _)
      (R.ofQ_le (by decide : Q.Le 0 1))) (R.le_of_eqv (RE.eqv [u.re * u.re] (e1 := .add (.var 0) (.const 1))
      (e2 := .add (.const 1) (.var 0)) fun v => by qrc)))))
  generalize R.ofQ 1 + u.re * u.re = Y at hd hY
  have hY1 : R.Le (R.ofQ 1) Y := R.le_trans (R.ofQ_le (Q.le_trans (by decide : Q.Le 1 (mq 1)) (mq_le_of (Nat.le_add_left 1 N)))) hY
  have hYY : R.Le (R.ofQ (mq (N + 1))) (Y * Y) := R.le_trans hY (sq_ge_self hY1)
  have hN := norm_nonneg (tfH u)
  have h3 : R.Le (norm (tfH u) * R.ofQ (mq (N + 1))) (R.ofQ (mq CW)) :=
    R.le_trans (R.mul_le_mul_left' hN hYY) (R.le_trans hd hE)
  generalize norm (tfH u) = X at h3 hN
  refine R.le_trans (R.le_of_eqv (RE.eqv [X] (e1 := .var 0)
    (e2 := .mul (.mul (.var 0) (.const (mq (N + 1)))) (.const (invSucc N))) fun v => by qrc))
    (R.le_trans (R.mul_le_mul_nonneg h3 (R.ofQ_le (invSucc_nonneg _))) (R.le_of_eqv ?_))
  exact RE.eqv [] (e1 := .mul (.const (mq CW)) (.const (invSucc N))) (e2 := .const (mq CW * invSucc N)) fun v => by qrc

/-! ## The kernels are odd about `1/4` -/

theorem kern_refl_gen {p p' : Q} (m : Nat) (z : Cx)
    (ha : R.Eqv ((hf + -z).re + -R.ofQ p) (-(z.re + -R.ofQ p')))
    (hb : R.Eqv ((hf + -z).im + -R.ofQ 0) (-(z.im + -R.ofQ 0))) :
    Eqv (kern p 0 m (hf + -z)) (-(kern p' 0 m z)) := by
  have hd : R.Eqv (dsq p 0 (hf + -z)) (dsq p' 0 z) :=
    R.eqv_trans (R.add_respects (R.mul_respects ha ha) (R.mul_respects hb hb))
      (RE.eqv [z.re + -R.ofQ p', z.im + -R.ofQ 0] (e1 := .add (.mul (.neg (.var 0)) (.neg (.var 0)))
        (.mul (.neg (.var 1)) (.neg (.var 1)))) (e2 := .add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))
        fun v => by qrc)
  have hw : R.Eqv (wK p 0 m (hf + -z)) (wK p' 0 m z) :=
    R.mul_respects (R.eqv_refl _) (R.invC0_respects (R.mul_respects (R.eqv_refl _) hd))
  refine ⟨R.eqv_trans (R.mul_respects ha hw) ?_, R.eqv_trans (R.neg_respects (R.mul_respects hb hw)) ?_⟩
  · exact RE.eqv [z.re + -R.ofQ p', wK p' 0 m z] (e1 := .mul (.neg (.var 0)) (.var 1))
      (e2 := .neg (.mul (.var 0) (.var 1))) fun v => by qrc
  · exact RE.eqv [z.im + -R.ofQ 0, wK p' 0 m z] (e1 := .neg (.mul (.neg (.var 0)) (.var 1)))
      (e2 := .neg (.neg (.mul (.var 0) (.var 1)))) fun v => by qrc

theorem refl_imW (z : Cx) : R.Eqv ((hf + -z).im + -R.ofQ 0) (-(z.im + -R.ofQ 0)) :=
  RE.eqv [z.im] (e1 := .add (.add (.const 0) (.neg (.var 0))) (.neg (.const 0)))
    (e2 := .neg (.add (.var 0) (.neg (.const 0)))) fun v => by qrc

theorem kern_refl0 (m : Nat) (z : Cx) : Eqv (kern 0 0 m (hf + -z)) (-(kern hfQ 0 m z)) :=
  kern_refl_gen m z (RE.eqv [z.re] (e1 := .add (.add (.const (invSucc 1)) (.neg (.var 0))) (.neg (.const 0)))
    (e2 := .neg (.add (.var 0) (.neg (.const hfQ)))) fun v => by qrc) (refl_imW z)

theorem kern_refl1 (m : Nat) (z : Cx) : Eqv (kern hfQ 0 m (hf + -z)) (-(kern 0 0 m z)) :=
  kern_refl_gen m z (RE.eqv [z.re] (e1 := .add (.add (.const (invSucc 1)) (.neg (.var 0))) (.neg (.const hfQ)))
    (e2 := .neg (.add (.var 0) (.neg (.const 0)))) fun v => by qrc) (refl_imW z)

/-- The integrand `tfW·(kern₀ + kern_{1/2})`. -/
abbrev GP (z : Cx) : Cx := tfW z * kern 0 0 8 z + tfW z * kern hfQ 0 8 z

theorem GP_resp {a b : Cx} (h : Eqv a b) : Eqv (GP a) (GP b) :=
  add_respects (mul_respects (tfWEnt.eF h) (kern_respects _ _ _ h)) (mul_respects (tfWEnt.eF h) (kern_respects _ _ _ h))

theorem gp_alg (W a b : Cx) : Eqv (W * -b + W * -a) (-(W * a + W * b)) :=
  CE.eqv [W, a, b] (e1 := .add (.mul (.var 0) (.neg (.var 2))) (.mul (.var 0) (.neg (.var 1))))
    (e2 := .neg (.add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 2)))) (fun v => by cering) (fun v => by cering)

theorem GP_odd (z : Cx) : Eqv (GP (hf + -z)) (-GP z) :=
  eqv_trans (add_respects (mul_respects (tfW_refl z) (kern_refl0 8 z)) (mul_respects (tfW_refl z) (kern_refl1 8 z)))
    (gp_alg _ _ _)

/-! ## The rectangles -/

/-- `[−1/4, 3/4] × [−(N+1), N+1]`. -/
def rWP (N : Nat) : Rct := ⟨-invSucc 3, invSucc 3 + invSucc 1, -mq (N + 1), mq (N + 1), by decide, negmq_lt_mq N⟩

theorem rWP_bd (N : Nat) : (rWP N).Bd (N + 1) :=
  ⟨Q.le_trans (by decide : Q.Le (Q.abs (-invSucc 3)) (mq 1)) (mq_le_of (Nat.le_add_left _ _)),
   Q.le_trans (by decide : Q.Le (Q.abs (invSucc 3 + invSucc 1)) (mq 1)) (mq_le_of (Nat.le_add_left _ _)),
   negmq_abs_le (N + 1), mq_abs_le (N + 1)⟩

theorem ys_eqv (N : Nat) : Q.Eqv (0 - mq (N + 1)) (-mq (N + 1)) := by
  unfold Q.Eqv; simp only [Q.sub_def', add_num, add_den, neg_num, neg_den, show (0 : Q).num = 0 from rfl,
    show (0 : Q).den = 1 from rfl]; push_cast; iring

theorem ys_eqv' (N : Nat) : Q.Eqv (0 - -mq (N + 1)) (mq (N + 1)) := by
  unfold Q.Eqv; simp only [Q.sub_def', add_num, add_den, neg_num, neg_den, show (0 : Q).num = 0 from rfl,
    show (0 : Q).den = 1 from rfl]; push_cast; iring

theorem y_lt1 (N : Nat) : Q.Lt (-mq (N + 1)) (0 + -invSucc 7) := by
  unfold Q.Lt mq ofInt invSucc; simp only [add_num, add_den, neg_num, neg_den, show (0 : Q).num = 0 from rfl,
    show (0 : Q).den = 1 from rfl]; push_cast; omega

theorem y_lt2 (N : Nat) : Q.Lt (0 + invSucc 7) (mq (N + 1)) := by
  unfold Q.Lt mq ofInt invSucc; simp only [add_num, add_den, show (0 : Q).num = 0 from rfl,
    show (0 : Q).den = 1 from rfl]; push_cast; omega

theorem y_lt1h (N : Nat) : Q.Lt (-mq (N + 1)) (0 + -invSucc 7) := y_lt1 N

theorem pbox_rWP {N : Nat} {px : Q} {z : Cx} (hz : (rWP N).In z)
    (h1 : R.Le (R.ofQ (invSucc 3 + invSucc 1) + -R.ofQ px) (R.ofQ (mq 1)))
    (h2 : R.Le (R.ofQ px + -R.ofQ (-invSucc 3)) (R.ofQ (mq 1))) : PBox px 0 (N + 2) z := by
  refine ⟨R.le_trans (R.abs_le_of_both (R.le_trans (R.add_le_add hz.1.2 (R.le_refl _)) h1) ?_)
    (mq_cast_le (Nat.le_add_left _ _)), R.abs_le_of_both ?_ ?_⟩
  · refine R.le_trans (R.le_of_eqv (RE.eqv [z.re, R.ofQ px] (e1 := .neg (.add (.var 0) (.neg (.var 1))))
      (e2 := .add (.var 1) (.neg (.var 0))) fun v => by qrc)) (R.le_trans (R.add_le_add (R.le_refl _)
      (R.neg_le_neg hz.1.1)) h2)
  · refine R.le_trans (R.add_le_add hz.2.2 (R.le_refl _)) (R.le_of_eqv ?_ |> fun h => R.le_trans h
      (mq_cast_le (Nat.le_succ _)))
    exact RE.eqv [] (e1 := .add (.const (mq (N + 1))) (.neg (.const 0))) (e2 := .const (mq (N + 1))) fun v => by qrc
  · refine R.le_trans (R.le_of_eqv (RE.eqv [z.im] (e1 := .neg (.add (.var 0) (.neg (.const 0))))
      (e2 := .neg (.var 0)) fun v => by qrc)) (R.le_trans (R.neg_le_neg hz.2.1) (R.le_trans (R.le_of_eqv ?_)
      (mq_cast_le (Nat.le_succ _))))
    exact RE.eqv [] (e1 := .neg (.const (-mq (N + 1)))) (e2 := .const (mq (N + 1))) fun v => by qrc

theorem pbox0 {N : Nat} {z : Cx} (hz : (rWP N).In z) : PBox 0 0 (N + 2) z :=
  pbox_rWP hz
    (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (invSucc 3 + invSucc 1)) (.neg (.const 0)))
      (e2 := .const (invSucc 3 + invSucc 1)) fun v => by simp only [RE.ev]; decide)) (R.ofQ_le (by decide)))
    (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.const 0) (.neg (.const (-invSucc 3))))
      (e2 := .const (invSucc 3)) fun v => by simp only [RE.ev]; decide)) (R.ofQ_le (by decide)))

theorem pbox1 {N : Nat} {z : Cx} (hz : (rWP N).In z) : PBox hfQ 0 (N + 2) z :=
  pbox_rWP hz
    (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (invSucc 3 + invSucc 1)) (.neg (.const hfQ)))
      (e2 := .const (invSucc 3)) fun v => by simp only [RE.ev]; decide)) (R.ofQ_le (by decide)))
    (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.const hfQ) (.neg (.const (-invSucc 3))))
      (e2 := .const (invSucc 3 + invSucc 1)) fun v => by simp only [RE.ev]; decide)) (R.ofQ_le (by decide)))

/-! ## The Cauchy integral formula at `0` and `1/2` -/

def ucs_tk {N : Nat} (px : Q) (hb : ∀ z, (rWP N).In z → PBox px 0 (N + 2) z) :
    {ω : Nat → Nat // UCS (rWP N).In (fun z => tfW z * kern px 0 8 z) ω} :=
  ⟨_, ucs_mul (tfWEnt.holo (rWP_bd N)).uF ((kern_ucs px 0 8 (N + 2)).mono hb) (tfWEnt.holo (rWP_bd N)).bF
    (fun z hz => kern_bd_box (hb z hz))⟩

theorem cif0 (N : Nat) :
    Eqv (rint (fun z => tfW z * kern 0 0 (7 + 1) z) (rWP N) (ucs_tk 0 (fun _ hz => pbox0 hz)).2 (rWP_bd N))
      (c2pi * tfW (ctr 0 0)) :=
  rect_cif (fun e => tfWEnt.eF e) (tfWEnt.holo (rWP_bd N)).uF (tfWEnt.holo (rWP_bd N)).der
    (tfWEnt.holo (rWP_bd N)).bF (fun z hz => (tfWEnt.holo (rWP_bd N)).bF' z hz) (Nat.le_add_left 1 N)
    (C := 1) (by decide) (by decide) (rWP N) (fun _ h => h) (rWP_bd N) (fun _ hz => pbox0 hz)
    (show Q.Lt (-invSucc 3) (0 + -invSucc 7) by decide) (show Q.Lt (0 + invSucc 7) (invSucc 3 + invSucc 1) by decide)
    (y_lt1 N) (y_lt2 N) _

theorem cif1 (N : Nat) :
    Eqv (rint (fun z => tfW z * kern hfQ 0 (7 + 1) z) (rWP N) (ucs_tk hfQ (fun _ hz => pbox1 hz)).2 (rWP_bd N))
      (c2pi * tfW (ctr hfQ 0)) :=
  rect_cif (fun e => tfWEnt.eF e) (tfWEnt.holo (rWP_bd N)).uF (tfWEnt.holo (rWP_bd N)).der
    (tfWEnt.holo (rWP_bd N)).bF (fun z hz => (tfWEnt.holo (rWP_bd N)).bF' z hz) (Nat.le_add_left 1 N)
    (C := 1) (by decide) (by decide) (rWP N) (fun _ h => h) (rWP_bd N) (fun _ hz => pbox1 hz)
    (show Q.Lt (-invSucc 3) (hfQ + -invSucc 7) by decide) (show Q.Lt (hfQ + invSucc 7) (invSucc 3 + invSucc 1) by decide)
    (y_lt1 N) (y_lt2 N) _

def ucs_GP (N : Nat) : {ω : Nat → Nat // UCS (rWP N).In GP ω} :=
  ⟨_, ucs_add (ucs_tk 0 (fun _ hz => pbox0 hz)).2 (ucs_tk hfQ (fun _ hz => pbox1 hz)).2⟩

/-- **`∮_{∂R_N} tfW·(kern₀ + kern_{1/2}) = 2πi (tfW(0) + tfW(1/2))`.** -/
theorem cifP (N : Nat) :
    Eqv (rint GP (rWP N) (ucs_GP N).2 (rWP_bd N)) (c2pi * (tfW (ctr 0 0) + tfW (ctr hfQ 0))) :=
  eqv_trans (rint_add _ _ _ _) (eqv_trans (add_respects (cif0 N) (cif1 N))
    (CE.eqv [c2pi, tfW (ctr 0 0), tfW (ctr hfQ 0)] (e1 := .add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 2)))
      (e2 := .mul (.var 0) (.add (.var 1) (.var 2))) (fun v => by cering) (fun v => by cering)))

/-! ## The right edge -/

theorem dsq_geW (px py : Q) (z : Cx) : R.Le ((z.re + -R.ofQ px) * (z.re + -R.ofQ px)) (dsq px py z) :=
  wp_le_add _ (R.mul_self_nonneg _)

theorem rE_ctr0 (t : R) : Eqv (rE t + -ctr 0 0) (rE t) :=
  ⟨RE.eqv [] (e1 := .add (.const (invSucc 3 + invSucc 1)) (.neg (.const 0))) (e2 := .const (invSucc 3 + invSucc 1))
      fun v => by simp only [RE.ev]; decide,
   RE.eqv [t] (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0) fun v => by qrc⟩

theorem rE_ctr1 (t : R) : Eqv (rE t + -ctr hfQ 0) (rE t + -hf) := eqv_refl _

theorem k0_rE (t : R) : Eqv (kern 0 0 8 (rE t)) (inv (rE t) ⟨3, FD_apart0 (rE_fd t)⟩) := by
  have h : R.Le (R.ofQ (invSucc 0)) (R.ofQ (mq (8 * 8)) * dsq 0 0 (rE t)) := by
    refine R.le_trans ?_ (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (dsq_geW 0 0 (rE t)))
    refine R.le_trans (R.ofQ_le (show Q.Le (invSucc 0) (mq (8 * 8) * ((invSucc 3 + invSucc 1 + -0) *
      (invSucc 3 + invSucc 1 + -0))) by decide)) (R.le_of_eqv ?_)
    exact RE.eqv [] (e1 := .const (mq (8 * 8) * ((invSucc 3 + invSucc 1 + -0) * (invSucc 3 + invSucc 1 + -0))))
      (e2 := .mul (.const (mq (8 * 8))) (.mul (.add (.const (invSucc 3 + invSucc 1)) (.neg (.const 0)))
        (.add (.const (invSucc 3 + invSucc 1)) (.neg (.const 0))))) fun v => by simp only [RE.ev]; decide
  exact eqv_trans (kern_eq_inv h ((⟨3, FD_apart0 (rE_fd t)⟩ : Apart0 (rE t)).congr (eqv_symm (rE_ctr0 t))))
    (inv_resp (rE_ctr0 t) _ _)

theorem k1_rE (t : R) : Eqv (kern hfQ 0 8 (rE t)) (inv (rE t + -hf) ⟨3, (rE_fd t).2.2⟩) := by
  have h : R.Le (R.ofQ (invSucc 0)) (R.ofQ (mq (8 * 8)) * dsq hfQ 0 (rE t)) := by
    refine R.le_trans ?_ (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (dsq_geW hfQ 0 (rE t)))
    refine R.le_trans (R.ofQ_le (show Q.Le (invSucc 0) (mq (8 * 8) * ((invSucc 3 + invSucc 1 + -hfQ) *
      (invSucc 3 + invSucc 1 + -hfQ))) by decide)) (R.le_of_eqv ?_)
    exact RE.eqv [] (e1 := .const (mq (8 * 8) * ((invSucc 3 + invSucc 1 + -hfQ) * (invSucc 3 + invSucc 1 + -hfQ))))
      (e2 := .mul (.const (mq (8 * 8))) (.mul (.add (.const (invSucc 3 + invSucc 1)) (.neg (.const hfQ)))
        (.add (.const (invSucc 3 + invSucc 1)) (.neg (.const hfQ))))) fun v => by simp only [RE.ev]; decide
  exact eqv_trans (kern_eq_inv h ((⟨3, (rE_fd t).2.2⟩ : Apart0 (rE t + -hf)).congr (eqv_symm (rE_ctr1 t))))
    (inv_resp (rE_ctr1 t) _ _)

theorem GP_rE (t : R) : Eqv (GP (rE t)) (tfW (rE t) * polE t) :=
  eqv_trans (add_respects (mul_respects (eqv_refl _) (k0_rE t)) (mul_respects (eqv_refl _) (k1_rE t)))
    (CE.eqv [tfW (rE t), inv (rE t) ⟨3, FD_apart0 (rE_fd t)⟩, inv (rE t + -hf) ⟨3, (rE_fd t).2.2⟩]
      (e1 := .add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 2))) (e2 := .mul (.var 0) (.add (.var 1) (.var 2)))
      (fun v => by cering) (fun v => by cering))

/-- The right edge of `∮_{∂R_N}` is `i·∫_{−(N+1)}^{N+1} tfW·(1/w + 1/(w − 1/2))`. -/
theorem right_W (N : Nat) :
    Eqv (intI (fun t => GP (vp (rWP N).x2 (rWP N).y1 (rWP N).y2 t) * cI)
        (vp_uci (ucs_GP N).2 (Q.le_of_lt (rWP N).hx) (Q.le_refl _) (N + 1)) (rWP_bd N).y1 (rWP_bd N).y2)
      (cI * intI (fun t => tfW (rE t) * polE t) (pol_loc.2 (N + 1)) (negmq_abs_le (N + 1)) (mq_abs_le (N + 1))) := by
  have U := locuc_cmul cI pol_loc.2
  refine eqv_trans (intI_congr_on _ (U (N + 1)) (rWP_bd N).y1 (rWP_bd N).y2 (negmq_abs_le (N + 1)) (mq_abs_le (N + 1))
    (Q.le_of_lt (negmq_lt_mq N)) fun q h0 h1 => ?_) (intI_cmul cI (pol_loc.2 (N + 1)) (U (N + 1)) _ _)
  have ev : Eqv (vp (rWP N).x2 (rWP N).y1 (rWP N).y2 (R.ofQ q)) (rE (R.ofQ q)) := ⟨R.eqv_refl _, clamp_self h0 h1⟩
  exact eqv_trans (mul_respects (eqv_trans (GP_resp ev) (GP_rE _)) (eqv_refl _)) (mul_comm _ _)

/-! ## The bottom side -/

theorem GP_hz_bd {N : Nat} (t : R) :
    R.Le (norm (GP (hp (rWP N).y1 (rWP N).x1 (rWP N).x2 t))) (R.ofQ (mq (32 * CW) * invSucc N)) := by
  have hre1 : R.Le (R.ofQ (-invSucc 3)) (hp (rWP N).y1 (rWP N).x1 (rWP N).x2 t).re := R.clampQ_lo _ _ _
  have hre2 : R.Le (hp (rWP N).y1 (rWP N).x1 (rWP N).x2 t).re (R.ofQ (invSucc 3 + invSucc 1)) :=
    R.clampQ_hi (Q.le_of_lt (rWP N).hx) _
  have him : R.Le (R.ofQ (mq (N + 1))) (R.abs (hp (rWP N).y1 (rWP N).x1 (rWP N).x2 t).im) := by
    show R.Le _ (R.abs (R.ofQ (-mq (N + 1))))
    refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (mq (N + 1))) (e2 := .neg (.const (-mq (N + 1))))
      fun v => by qrc)) (R.le_trans (R.le_abs_self' _) (R.le_of_eqv (R.abs_neg_eqv _)))
  have hW := tfW_hz hre1 hre2 him
  have hfar : ∀ px : Q, Far px 0 7 (hp (rWP N).y1 (rWP N).x1 (rWP N).x2 t) := fun px =>
    Or.inr (R.le_trans (R.le_trans (R.ofQ_le (Q.le_trans (by decide : Q.Le (invSucc 7) (mq 1))
      (mq_le_of (Nat.le_add_left 1 N)))) him) (R.le_of_eqv (R.abs_respects (RE.eqv [(hp (rWP N).y1 (rWP N).x1 (rWP N).x2 t).im]
        (e1 := .var 0) (e2 := .add (.var 0) (.neg (.const 0))) fun v => by qrc))))
  have hk0 := kern_far_bd (hfar 0)
  have hk1 := kern_far_bd (hfar hfQ)
  refine R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (R.le_trans (norm_mul_le _ _)
    (rmul_le2 hW hk0 (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _))) (norm_nonneg _)))
    (R.le_trans (norm_mul_le _ _) (rmul_le2 hW hk1 (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _)))
      (norm_nonneg _)))) (R.le_of_eqv ?_))
  generalize CW = c
  exact RE.eqv [] (e1 := .add (.mul (.const (mq c * invSucc N)) (.const (mq (2 * (7 + 1)))))
      (.mul (.const (mq c * invSucc N)) (.const (mq (2 * (7 + 1))))))
    (e2 := .const (mq (32 * c) * invSucc N)) fun v => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc; simp only [add_num, add_den, mul_num, mul_den]; push_cast; iring

theorem bottom_W (N : Nat) :
    R.Le (norm (intI (fun t => GP (hp (rWP N).y1 (rWP N).x1 (rWP N).x2 t))
        (hp_uci (ucs_GP N).2 (Q.le_refl _) (Q.le_of_lt (rWP N).hy) (N + 1)) (rWP_bd N).x1 (rWP_bd N).x2))
      (R.ofQ (mq (64 * CW) * invSucc N)) := by
  have hc : R.Le (R.ofQ 0) (R.ofQ (mq (32 * CW) * invSucc N)) :=
    R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _))
  refine R.le_trans (intI_bound_R _ _ _ hc fun y _ => GP_hz_bd y) (R.le_of_eqv ?_)
  show R.Eqv (_ * R.ofQ (Q.abs (invSucc 3 + invSucc 1 - -invSucc 3)) + _ * R.ofQ (Q.abs (invSucc 3 + invSucc 1 - -invSucc 3))) _
  refine R.eqv_trans (R.add_respects (R.mul_respects (R.eqv_refl _) (R.ofQ_eqv (show Q.Eqv (Q.abs (invSucc 3 + invSucc 1 -
    -invSucc 3)) 1 by decide))) (R.mul_respects (R.eqv_refl _) (R.ofQ_eqv (show Q.Eqv (Q.abs (invSucc 3 + invSucc 1 -
    -invSucc 3)) 1 by decide)))) ?_
  generalize CW = c
  exact RE.eqv [] (e1 := .add (.mul (.const (mq (32 * c) * invSucc N)) (.const 1)) (.mul (.const (mq (32 * c) * invSucc N))
      (.const 1))) (e2 := .const (mq (64 * c) * invSucc N)) fun v => by
    simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc; simp only [add_num, add_den, mul_num, mul_den,
      show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring

/-! ## The limit -/

theorem el_alg (L I B c : Cx) :
    Eqv ((c * L + c * L) + -((B + c * I) + (B + c * I))) ((L + -I) * c + (L + -I) * c + (-B + -B)) :=
  CE.eqv [L, I, B, c] (e1 := .add (.add (.mul (.var 3) (.var 0)) (.mul (.var 3) (.var 0)))
      (.neg (.add (.add (.var 2) (.mul (.var 3) (.var 1))) (.add (.var 2) (.mul (.var 3) (.var 1))))))
    (e2 := .add (.add (.mul (.add (.var 0) (.neg (.var 1))) (.var 3)) (.mul (.add (.var 0) (.neg (.var 1))) (.var 3)))
      (.add (.neg (.var 2)) (.neg (.var 2)))) (fun v => by cering) (fun v => by cering)

/-- **The right-edge limit**: if for every `N` the value `V` is `2·(B_N + i·I_N)` with `|B_N| ≤ C/(N+1)` and `I_N` the
  integral of `f` over `[−(N+1), N+1]`, then `2i·∫_ℝ f = V`. -/
theorem edge_lim {f : R → Cx} {ω : Nat → Nat → Nat} {K : Nat} (hU : LocUC f ω) (hD : TDecay f K) {V : Cx} {C : Nat}
    (h : ∀ N, ∃ B I : Cx, Eqv V ((B + cI * I) + (B + cI * I)) ∧ R.Le (norm B) (R.ofQ (mq C * invSucc N)) ∧
      Eqv I (intI f (hU (N + 1)) (negmq_abs_le (N + 1)) (mq_abs_le (N + 1)))) :
    Eqv (cI * LInt f hU hD + cI * LInt f hU hD) V := by
  refine eqv_of_norm_sub (R.le_of_le_add_small (c := 8 + 2 * C) fun k => ?_)
  obtain ⟨N, hN⟩ : ∃ N, N = dμ (2 * K) 0 k + k := ⟨_, rfl⟩
  obtain ⟨B, I, hV, hB, hI⟩ := h N
  have t := LInt_trunc hU hD k N (by omega)
  have t' : R.Le (norm (LInt f hU hD + -I)) (R.ofQ (ofInt ((4 : Nat) : Int) * invSucc k)) :=
    R.le_of_eqv_of_le (norm_respects (add_respects (eqv_refl _) (neg_respects hI))) t
  have hB' : R.Le (norm B) (R.ofQ (mq C * invSucc k)) :=
    R.le_trans hB (R.ofQ_le (Q.mul_le_mul_left' (ofInt_nonneg _) (invSucc_anti (by omega))))
  refine R.le_of_eqv_of_le (norm_respects (eqv_trans (add_respects (eqv_refl _) (neg_respects hV)) (el_alg _ _ _ _))) ?_
  refine R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (R.le_trans (norm_add_le _ _)
    (R.add_le_add (R.le_trans (norm_mul_cI _) t') (R.le_trans (norm_mul_cI _) t'))) (R.le_trans (norm_add_le _ _)
    (R.add_le_add (R.le_of_eqv_of_le (norm_neg _) hB') (R.le_of_eqv_of_le (norm_neg _) hB')))) (R.le_of_eqv ?_))
  exact RE.eqv [] (e1 := .add (.add (.const (ofInt ((4 : Nat) : Int) * invSucc k)) (.const (ofInt ((4 : Nat) : Int) * invSucc k)))
      (.add (.const (mq C * invSucc k)) (.const (mq C * invSucc k))))
    (e2 := .add (.const 0) (.const (ofInt ((8 + 2 * C : Nat) : Int) * invSucc k))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc; simp only [add_num, add_den, mul_num, mul_den,
        show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl, Int.natCast_mul, Int.natCast_add]; push_cast; iring

theorem pole_alg {L S : Cx} (h : Eqv (cI * L + cI * L) (c2pi * S)) : Eqv L (ofR R.pi * S) := by
  have e1 : Eqv c2pi (⟨R.ofQ 0, R.ofQ (mq 2) * R.pi⟩ : Cx) :=
    ⟨R.eqv_refl _, R.mul_respects (RE.eqv [] (e1 := .const 2) (e2 := .const (mq 2)) fun v => by
      simp only [RE.ev]; decide) (R.eqv_refl _)⟩
  have h' := eqv_trans h (mul_respects e1 (eqv_refl S))
  refine ⟨R.eqv_trans (RE.eqv [L.re, L.im] (e1 := .var 0) (e2 := .mul (.const (invSucc 1))
      (.add (.add (.mul (.const 0) (.var 1)) (.mul (.const 1) (.var 0))) (.add (.mul (.const 0) (.var 1)) (.mul (.const 1) (.var 0)))))
      fun v => by qrc) (R.eqv_trans (R.mul_respects (R.eqv_refl _) h'.2) ?_),
    R.eqv_trans (RE.eqv [L.re, L.im] (e1 := .var 1) (e2 := .mul (.const (-invSucc 1))
      (.add (.add (.mul (.const 0) (.var 0)) (.neg (.mul (.const 1) (.var 1))))
        (.add (.mul (.const 0) (.var 0)) (.neg (.mul (.const 1) (.var 1))))))
      fun v => by qrc) (R.eqv_trans (R.mul_respects (R.eqv_refl _) h'.1) ?_)⟩
  · exact RE.eqv [S.re, S.im, R.pi] (e1 := .mul (.const (invSucc 1)) (.add (.mul (.const 0) (.var 1))
      (.mul (.mul (.const (mq 2)) (.var 2)) (.var 0)))) (e2 := .add (.mul (.var 2) (.var 0)) (.neg (.mul (.const 0) (.var 1))))
      fun v => by qrc
  · exact RE.eqv [S.re, S.im, R.pi] (e1 := .mul (.const (-invSucc 1)) (.add (.mul (.const 0) (.var 0))
      (.neg (.mul (.mul (.const (mq 2)) (.var 2)) (.var 1))))) (e2 := .add (.mul (.var 2) (.var 1)) (.mul (.const 0) (.var 0)))
      fun v => by qrc

/-- **The pole term by residues**: `∫_ℝ tfW(3/4 + it)·(1/w + 1/(w − 1/2)) dt = π·(tfW(0) + tfW(1/2))`. -/
theorem wPole_val : Eqv wPole (ofR R.pi * (tfW (ctr 0 0) + tfW (ctr hfQ 0))) := by
  refine pole_alg (edge_lim pol_loc.2 pol_dec (C := 64 * CW) fun N => ⟨_, _, ?_, bottom_W N, eqv_refl _⟩)
  exact eqv_trans (eqv_symm (cifP N)) (eqv_trans (rint_odd (fun e => GP_resp e) GP_odd
    (show Q.Eqv (hfQ - (invSucc 3 + invSucc 1)) (-invSucc 3) by decide)
    (show Q.Eqv (hfQ - -invSucc 3) (invSucc 3 + invSucc 1) by decide) (ys_eqv N) (ys_eqv' N) (ucs_GP N).2 (rWP_bd N))
    (add_respects (add_respects (eqv_refl _) (right_W N)) (add_respects (eqv_refl _) (right_W N))))

/-- `tfW(0) = h(i/2)`. -/
theorem tfW_c0 : Eqv (tfW (ctr 0 0)) (tfH ⟨R.ofQ 0, R.ofQ (invSucc 1)⟩) :=
  tfHEnt.eF ⟨RE.eqv [] (e1 := .add (.add (.mul (.const 0) (.const 0)) (.neg (.mul (.const (-mq 2)) (.const 0)))) (.const 0))
      (e2 := .const 0) fun v => by simp only [RE.ev]; decide,
    RE.eqv [] (e1 := .add (.add (.mul (.const 0) (.const 0)) (.mul (.const (-mq 2)) (.const 0))) (.const (invSucc 1)))
      (e2 := .const (invSucc 1)) fun v => by simp only [RE.ev]; decide⟩

/-- `tfW(1/2) = h(−i/2)`. -/
theorem tfW_c1 : Eqv (tfW (ctr hfQ 0)) (tfH ⟨R.ofQ 0, R.ofQ (-invSucc 1)⟩) :=
  tfHEnt.eF ⟨RE.eqv [] (e1 := .add (.add (.mul (.const 0) (.const hfQ)) (.neg (.mul (.const (-mq 2)) (.const 0)))) (.const 0))
      (e2 := .const 0) fun v => by simp only [RE.ev]; decide,
    RE.eqv [] (e1 := .add (.add (.mul (.const 0) (.const 0)) (.mul (.const (-mq 2)) (.const hfQ))) (.const (invSucc 1)))
      (e2 := .const (-invSucc 1)) fun v => by simp only [RE.ev]; decide⟩

/-- **`wPole = π·(h(i/2) + h(−i/2))`.** -/
theorem wPole_h : Eqv wPole (ofR R.pi * (tfH ⟨R.ofQ 0, R.ofQ (invSucc 1)⟩ + tfH ⟨R.ofQ 0, R.ofQ (-invSucc 1)⟩)) :=
  eqv_trans wPole_val (mul_respects (eqv_refl _) (add_respects tfW_c0 tfW_c1))

end Cx

end TDLean.Constructive
