/-
  TDLean.Constructive.CxLaguerre -- **under RH, a Laguerre inequality on the critical line with an explicit
  constant** (a consequence of RH; RH stays open).

  On the critical line `Re w = 1/4` (coordinate `w = s/2`) the function `M(w) = Re (ξ′(w)·conj ξ(w))` vanishes, because
  `ξ` is real and `ξ′` is purely imaginary there (`Cx.Xi_line`, `Cx.Xid_line_re`). Under RH it grows to the right at a
  linear rate: `M(w) ≥ (1/48)·(Re w − 1/4)·|ξ(w)|²` for `1/4 ≤ Re w ≤ 4` (`Cx.monoS_sign` with `X = 5`), and
  `|ξ(x + iy)|²` does not decrease in `x ≥ 1/4` (`Cx.rh_mono`). So the derivative of `M` across the line is at least
  `(1/48)·|ξ|²` (`Cx.R.ms_deriv_ge`).

  * **`Cx.far_mixed_deriv`** (generic, no hypothesis): for `F' = G`, `G' = H` on a ball,
    `d/dx Re (G·conj F)(x + iy) = Re (H·conj F)(x + iy) + |G(x + iy)|²`.
  * **`Cx.xi_mixed_line`** (no hypothesis): `Re (ξ′·conj ξ) = 0` at every point `1/4 + iy`.
  * **`Cx.rh_laguerre`** (under RH): at every point `w = 1/4 + iy`,
    `(1/48)·|ξ(w)|² ≤ Re (ξ″(w)·conj ξ(w)) + |ξ′(w)|²`.

  In the real variable `t` of `Ξ(t) = ξ(1/4 + it/2)` the right side is `4·(Ξ′(t)² − Ξ(t)·Ξ″(t))` (ξ and ξ″ are real and
  ξ′ is purely imaginary on the line), so this is the Laguerre inequality `Ξ′² − ΞΞ″ ≥ Ξ²/192`; this translation is a
  remark and is not formalised here. Without the constant it is the classical Laguerre inequality for the
  Laguerre–Pólya class, to which `Ξ` belongs under RH. Not progress on RH: the hypothesis RH is used.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxMonoRHCons
import TDLean.Constructive.CxEntire
import TDLean.Constructive.CxXidLine
import TDLean.Constructive.CxZeta341
import TDLean.Constructive.CxHurBox

namespace TDLean.Constructive

open Q

namespace Cx

/-! ## The derivative of `Re (G·conj F)` along a horizontal line -/

/-- **`d/dx Re (G·conj F)(x + iy) = Re (H·conj F)(x + iy) + |G(x + iy)|²`**, from `F' = G` and `G' = H` on a ball. -/
theorem far_mixed_deriv {F G H : Cx → Cx} {S A C D : Nat} {ω ωG : Nat → Nat}
    (hD : HasDerivOnD (Ball S) (fun w _ => F w) (fun w _ => G w) ω)
    (hDG : HasDerivOnD (Ball S) (fun w _ => G w) (fun w _ => H w) ωG)
    (hF : ∀ {a b : Cx}, Eqv a b → Eqv (F a) (F b))
    (hG : ∀ {a b : Cx}, Eqv a b → Eqv (G a) (G b))
    (hFb : ∀ {w : Cx}, Ball S w → R.Le (norm (F w)) (R.ofQ (mq A)))
    (hGb : ∀ {w : Cx}, Ball S w → R.Le (norm (G w)) (R.ofQ (mq C)))
    (hHb : ∀ {w : Cx}, Ball S w → R.Le (norm (H w)) (R.ofQ (mq D)))
    (y : R) {M : Nat} (hS : M + M + R.bound y ≤ S) :
    ∃ ω', R.HasDerivOnR (fun t => (G ⟨t, y⟩ * conj (F ⟨t, y⟩)).re)
      (fun t => (H ⟨t, y⟩ * conj (F ⟨t, y⟩)).re + normSq (G ⟨t, y⟩)) M ω' := by
  have huF := far_line_re hD hF y hS
  have hvF := far_line_im hD hF y hS
  have huG := far_line_re hDG hG y hS
  have hvG := far_line_im hDG hG y hS
  have hb1 : ∀ a, R.Le (R.abs a) (R.ofQ (mq (M + M))) → Ball S (⟨a, y⟩ : Cx) :=
    fun a ha => R.le_mq_up (far_line_ball ha) hS
  have hb : ∀ a, R.Le (R.abs a) (R.ofQ (mq M)) → Ball S (⟨a, y⟩ : Cx) :=
    fun a ha => hb1 a (R.le_mq_up ha (Nat.le_add_right _ _))
  have hRe := R.HasDerivOnR.mul (B := A + C + D) huG huF
    (fun a h ha hh => R.le_mq_up (R.le_trans (abs_re_le _) (hGb (hb1 _ (R.abs_add_mq ha hh))))
      (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)))
    (fun a ha => R.le_mq_up (R.le_trans (abs_re_le _) (hFb (hb a ha)))
      (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
    (fun a ha => R.le_mq_up (R.le_trans (abs_re_le _) (hHb (hb a ha))) (Nat.le_add_left _ _))
    (fun a ha => R.le_mq_up (R.le_trans (abs_re_le _) (hGb (hb a ha)))
      (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)))
  have hIm := R.HasDerivOnR.mul (B := A + C + D) hvG hvF
    (fun a h ha hh => R.le_mq_up (R.le_trans (abs_im_le _) (hGb (hb1 _ (R.abs_add_mq ha hh))))
      (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)))
    (fun a ha => R.le_mq_up (R.le_trans (abs_im_le _) (hFb (hb a ha)))
      (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
    (fun a ha => R.le_mq_up (R.le_trans (abs_im_le _) (hHb (hb a ha))) (Nat.le_add_left _ _))
    (fun a ha => R.le_mq_up (R.le_trans (abs_im_le _) (hGb (hb a ha)))
      (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)))
  have hN0 := R.HasDerivOnR.add hRe hIm
  refine ⟨_, R.HasDerivOnR.congrF (R.HasDerivOnR.congr hN0
    (G' := fun t => (H ⟨t, y⟩ * conj (F ⟨t, y⟩)).re + normSq (G ⟨t, y⟩)) fun t => ?_) fun t _ => ?_⟩
  · change R.Eqv _ (((H ⟨t, y⟩).re * (F ⟨t, y⟩).re + -((H ⟨t, y⟩).im * -(F ⟨t, y⟩).im)) +
      ((G ⟨t, y⟩).re * (G ⟨t, y⟩).re + (G ⟨t, y⟩).im * (G ⟨t, y⟩).im))
    generalize (F ⟨t, y⟩).re = a; generalize (F ⟨t, y⟩).im = b
    generalize (G ⟨t, y⟩).re = c; generalize (G ⟨t, y⟩).im = d
    generalize (H ⟨t, y⟩).re = e; generalize (H ⟨t, y⟩).im = f
    exact RE.eqv [a, b, c, d, e, f]
      (e1 := .add (.add (.mul (.var 4) (.var 0)) (.mul (.var 2) (.var 2)))
        (.add (.mul (.var 5) (.var 1)) (.mul (.var 3) (.var 3))))
      (e2 := .add (.add (.mul (.var 4) (.var 0)) (.neg (.mul (.var 5) (.neg (.var 1)))))
        (.add (.mul (.var 2) (.var 2)) (.mul (.var 3) (.var 3)))) fun v => by qringc
  · change R.Eqv ((G ⟨t, y⟩).re * (F ⟨t, y⟩).re + (G ⟨t, y⟩).im * (F ⟨t, y⟩).im)
      ((G ⟨t, y⟩).re * (F ⟨t, y⟩).re + -((G ⟨t, y⟩).im * -(F ⟨t, y⟩).im))
    generalize (F ⟨t, y⟩).re = a; generalize (F ⟨t, y⟩).im = b
    generalize (G ⟨t, y⟩).re = c; generalize (G ⟨t, y⟩).im = d
    exact RE.eqv [a, b, c, d] (e1 := .add (.mul (.var 2) (.var 0)) (.mul (.var 3) (.var 1)))
      (e2 := .add (.mul (.var 2) (.var 0)) (.neg (.mul (.var 3) (.neg (.var 1))))) fun v => by qringc

/-- The instance for `ξ`, `ξ′`, `ξ″` on the horizontal line at height `y`. -/
theorem xi_mixed_deriv (y : R) (M : Nat) :
    ∃ ω', R.HasDerivOnR (fun t => (Xid ⟨t, y⟩ * conj (Xi ⟨t, y⟩)).re)
      (fun t => (Xidd ⟨t, y⟩ * conj (Xi ⟨t, y⟩)).re + normSq (Xid ⟨t, y⟩)) M ω' :=
  far_mixed_deriv (S := M + M + R.bound y) (Xi_hasDeriv _).2 (xidEnt.der _) (fun e => Xi_respects e)
    (fun e => Xid_respects e) (fun hw => Xi_bd hw) (fun hw => Xid_bd hw) (fun hw => xidEnt.bF' _ _ hw) y
    (Nat.le_refl _)

/-! ## On the critical line `Re (ξ′·conj ξ) = 0` -/

theorem mixed_respects {a b : Cx} (h : Eqv a b) :
    R.Eqv (Xid a * conj (Xi a)).re (Xid b * conj (Xi b)).re := by
  have e1 := Xid_respects h
  have e2 := Xi_respects h
  exact R.add_respects (R.mul_respects e1.1 e2.1) (R.neg_respects (R.mul_respects e1.2 (R.neg_respects e2.2)))

theorem xi_mixed_wline (t : R) : R.Eqv (Xid (wLine t) * conj (Xi (wLine t))).re (R.ofQ 0) := by
  have h1 := Xid_line_re t
  have h2 : R.Eqv (Xi (wLine t)).im (R.ofQ 0) := (Xi_line t).2
  change R.Eqv ((Xid (wLine t)).re * (Xi (wLine t)).re + -((Xid (wLine t)).im * -(Xi (wLine t)).im)) _
  refine R.eqv_trans (R.add_respects (R.mul_respects h1 (R.eqv_refl _))
    (R.neg_respects (R.mul_respects (R.eqv_refl _) (R.neg_respects h2)))) ?_
  generalize (Xi (wLine t)).re = a; generalize (Xid (wLine t)).im = b
  exact RE.eqv [a, b] (e1 := .add (.mul (.const 0) (.var 0)) (.neg (.mul (.var 1) (.neg (.const 0)))))
    (e2 := .const 0) fun v => by qringc

/-- **`Re (ξ′(w)·conj ξ(w)) = 0` at `w = 1/4 + iy`** (no hypothesis). -/
theorem xi_mixed_line (y : R) : R.Eqv (Xid ⟨R.ofQ (invSucc 3), y⟩ * conj (Xi ⟨R.ofQ (invSucc 3), y⟩)).re (R.ofQ 0) :=
  R.eqv_trans (mixed_respects (a := ⟨R.ofQ (invSucc 3), y⟩) (b := wLine (R.ofQ 2 * y)) ⟨R.eqv_refl _, RE.eqv [y] (e1 := .var 0)
      (e2 := .mul (.const (invSucc 1)) (.mul (.const 2) (.var 0))) fun v => by simp only [RE.ev]; qeq⟩)
    (xi_mixed_wline (R.ofQ 2 * y))

/-! ## Under RH: the Laguerre inequality on the line -/

/-- `1/4 + iy = (1/4 + γ + iy) − γ`. -/
theorem shift_back (n : Nat) (y : R) :
    Eqv (⟨R.ofQ (invSucc 3), y⟩ : Cx) (⟨R.ofQ (invSucc 3) + R.ofQ (invSucc n), y⟩ + -ofR (R.ofQ (invSucc n))) :=
  ⟨RE.eqv [] (e1 := .const (invSucc 3))
      (e2 := .add (.add (.const (invSucc 3)) (.const (invSucc n))) (.neg (.const (invSucc n))))
      fun v => by simp only [RE.ev]; qeq,
    RE.eqv [y] (e1 := .var 0) (e2 := .add (.var 0) (.neg (.const 0))) fun v => by simp only [RE.ev]; qeq⟩

/-- **Under RH, at `w = 1/4 + iy`: `(1/48)·|ξ(w)|² ≤ Re (ξ″(w)·conj ξ(w)) + |ξ′(w)|²`.** In `t` with
  `Ξ(t) = ξ(1/4 + it/2)` this is `Ξ′² − ΞΞ″ ≥ Ξ²/192`. A consequence of RH. -/
theorem rh_laguerre (hRH : RiemannHypothesis) (y : R) :
    R.Le (R.ofQ (invSucc 47) * normSq (Xi ⟨R.ofQ (invSucc 3), y⟩))
      ((Xidd ⟨R.ofQ (invSucc 3), y⟩ * conj (Xi ⟨R.ofQ (invSucc 3), y⟩)).re + normSq (Xid ⟨R.ofQ (invSucc 3), y⟩)) := by
  obtain ⟨ω', hN⟩ := xi_mixed_deriv y 1
  have ht : R.Le (R.abs (R.ofQ (invSucc 3))) (R.ofQ (mq 1)) :=
    R.le_trans (R.abs_ofQ_le (Q.le_of_eqv (abs_invSucc _))) (R.ofQ_le (by decide))
  refine R.ms_deriv_ge hN (Nat.le_refl 1) ht fun n => ?_
  -- the point `1/4 + γ + iy`, `γ = 1/(n+1)`
  have hmono := rh_mono hRH (invSucc n) (invSucc_pos' n)
    ⟨R.ofQ (invSucc 3) + R.ofQ (invSucc n), y⟩
    (R.le_of_le_of_eqv (R.ofQ_le (Q.add_le_add (Q.le_refl _)
      (by unfold Q.Le invSucc; simp only [mul_num, mul_den]; push_cast; omega))) (R.eqv_symm R.ofQ_add))
  have hK : R.Le (normSq (Xi ⟨R.ofQ (invSucc 3), y⟩))
      (normSq (Xi ⟨R.ofQ (invSucc 3) + R.ofQ (invSucc n), y⟩)) :=
    R.le_of_eqv_of_le (normSq_respects (Xi_respects (shift_back n y))) hmono
  have hsign := monoS_sign (rh_monoS hRH) (X := mq 5) (c := invSucc 47) (Q.le_refl _) (invSucc_nonneg _)
    (by decide) (w := ⟨R.ofQ (invSucc 3) + R.ofQ (invSucc n), y⟩)
    (R.le_of_le_of_eqv (R.ofQ_le (Q.le_add_of_nonneg_right (invSucc_nonneg n))) (R.eqv_symm R.ofQ_add))
    (R.le_of_eqv_of_le R.ofQ_add (R.ofQ_le (Q.le_trans (Q.add_le_add (Q.le_refl _) (invSucc_le_one n))
      (by decide))))
  have hpos : R.Le (R.ofQ 0) (R.ofQ (invSucc 47) * (R.ofQ (invSucc 3) + R.ofQ (invSucc n) + -R.ofQ (invSucc 3))) :=
    R.ofQ_mul_nonneg (invSucc_nonneg _) (R.le_of_le_of_eqv (R.ofQ_le (invSucc_nonneg n))
      (RE.eqv [] (e1 := .const (invSucc n))
        (e2 := .add (.add (.const (invSucc 3)) (.const (invSucc n))) (.neg (.const (invSucc 3))))
        fun v => by simp only [RE.ev]; qeq))
  refine R.le_trans (R.le_of_eqv (R.eqv_trans (R.add_respects (xi_mixed_line y) (R.eqv_refl _))
    (RE.eqv [normSq (Xi ⟨R.ofQ (invSucc 3), y⟩)]
      (e1 := .add (.const 0) (.mul (.const (invSucc n)) (.mul (.const (invSucc 47)) (.var 0))))
      (e2 := .mul (.mul (.const (invSucc 47)) (.add (.add (.const (invSucc 3)) (.const (invSucc n)))
        (.neg (.const (invSucc 3))))) (.var 0)) fun v => by simp only [RE.ev]; qeq)))
    (R.le_trans (R.mul_le_mul_left' hpos hK) hsign)

/-! ## Under RH: zeros of `ξ′` on the line are simple where `ξ ≠ 0` -/

/-- **Under RH, at a zero `w = 1/4 + iy` of `ξ′`: `(1/48)·|ξ(w)|² ≤ Re (ξ″(w)·conj ξ(w))`.** A consequence of RH. -/
theorem rh_laguerre_crit (hRH : RiemannHypothesis) (y : R)
    (h0 : Eqv (Xid ⟨R.ofQ (invSucc 3), y⟩) (ofR (R.ofQ 0))) :
    R.Le (R.ofQ (invSucc 47) * normSq (Xi ⟨R.ofQ (invSucc 3), y⟩))
      (Xidd ⟨R.ofQ (invSucc 3), y⟩ * conj (Xi ⟨R.ofQ (invSucc 3), y⟩)).re :=
  R.le_trans (rh_laguerre hRH y) (R.le_of_eqv (R.eqv_trans (R.add_respects (R.eqv_refl _)
    (R.eqv_trans (normSq_respects h0) (RE.eqv [] (e1 := .add (.mul (.const 0) (.const 0)) (.mul (.const 0) (.const 0)))
      (e2 := .const 0) fun v => by simp only [RE.ev]; decide)))
    (RE.eqv [(Xidd ⟨R.ofQ (invSucc 3), y⟩ * conj (Xi ⟨R.ofQ (invSucc 3), y⟩)).re] (e1 := .add (.var 0) (.const 0))
      (e2 := .var 0) fun v => by simp only [RE.ev]; qeq)))

/-- **Under RH, a zero of `ξ′` on the critical line at which `ξ` is apart from `0` is simple, with a bound**:
  if `ξ′(w) = 0` and `|ξ(w)|² ≥ 1/(k+1)` at `w = 1/4 + iy`, then `Re (ξ″(w)·conj ξ(w)) ≥ 1/(48(k+1))`; in particular
  `ξ″(w)` is apart from `0`. A consequence of RH. -/
theorem rh_xidd_apart (hRH : RiemannHypothesis) (y : R)
    (h0 : Eqv (Xid ⟨R.ofQ (invSucc 3), y⟩) (ofR (R.ofQ 0))) {k : Nat}
    (hk : R.Le (R.ofQ (invSucc k)) (normSq (Xi ⟨R.ofQ (invSucc 3), y⟩))) :
    R.Le (R.ofQ (invSucc 47 * invSucc k)) (Xidd ⟨R.ofQ (invSucc 3), y⟩ * conj (Xi ⟨R.ofQ (invSucc 3), y⟩)).re :=
  R.le_trans (R.le_of_eqv_of_le (RE.eqv [] (e1 := .const (invSucc 47 * invSucc k))
      (e2 := .mul (.const (invSucc 47)) (.const (invSucc k))) fun v => by simp only [RE.ev]; exact Q.eqv_refl _)
    (R.mul_le_mul_ofQ (invSucc_nonneg 47) hk)) (rh_laguerre_crit hRH y h0)

end Cx

end TDLean.Constructive
