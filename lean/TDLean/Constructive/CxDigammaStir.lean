/-
  TDLean.Constructive.CxDigammaStir -- **W344: EF11c, `ψ = Γ′/Γ` is `log w − 1/(2w) + O(1)`** on Stirling's region.

  On `Re w ≥ 1/2`, `Z₀ ≤ ‖w‖ ≤ S` (`Cx.SD`), `F = Γ·e^{−φ}` with `φ(w) = (w − ½) log w − w` is differentiable
  (`Cx.Fs_hasDeriv`), and Stirling's formula with the reference point `w` itself gives
  `F(z) = F(w)·e^{ρ(z) − ρ(w)}` (`Cx.F_ratio`), so `G = F/F(w)` is bounded by `e^{2K}` with `K` independent of `S`.
  Cauchy's estimate on `G` at its centre (`Cx.deriv_err_pt` with the zero polynomial) bounds `G′(w) = F′/F(w)`:
  * **`Cx.psi_stir`**: `‖Γ′/Γ(w) − φ′(w)‖ ≤ C` with `C` a fixed constant, `φ′(w) = log w + (w − ½)/w − 1`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxDigammaRec

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem subc_alg (z h c : Cx) : Eqv (z + h + -c + -(z + -c) + -(ofR (R.ofQ 1) * h)) (ofR (R.ofQ 0)) :=
  ⟨RE.eqv [(z).re, (z).im, (h).re, (h).im, (c).re, (c).im]
      (e1 := (.add (.add (.add (.add (.var 0) (.var 2)) (.neg (.var 4))) (.neg (.add (.var 0) (.neg (.var 4))))) (.neg (.add (.mul (.const 1) (.var 2)) (.neg (.mul (.const 0) (.var 3)))))))
      (e2 := (.const 0))
      fun v => by qr2,
   RE.eqv [(z).re, (z).im, (h).re, (h).im, (c).re, (c).im]
      (e1 := (.add (.add (.add (.add (.var 1) (.var 3)) (.neg (.var 5))) (.neg (.add (.var 1) (.neg (.var 5))))) (.neg (.add (.mul (.const 1) (.var 3)) (.mul (.const 0) (.var 2))))))
      (e2 := (.const 0))
      fun v => by qr2⟩


theorem subc_hasDerivOnD (D : Cx → Prop) (c : Cx) :
    HasDerivOnD D (fun z _ => z + -c) (fun _ _ => ofR (R.ofQ 1)) (fun _ => 0) :=
  fun k z h _ _ _ => R.le_trans (R.le_of_eqv (norm_zero_eqv (subc_alg z h c)))
    (R.ofQ_mul_nonneg (invSucc_nonneg k) (norm_nonneg _))

/-- Stirling's region: `Re w ≥ 1/2`, `Z₀ ≤ ‖w‖ ≤ S`. -/
abbrev SD (j S : Nat) (w : Cx) : Prop := GD (2 * j + 1) S w ∧ R.Le (R.ofQ (mq Z0)) (norm w)

theorem SD_respects {j S : Nat} {a b : Cx} (h : Eqv a b) (ha : SD j S a) : SD j S b :=
  ⟨⟨R.le_trans ha.1.1 (R.le_of_eqv h.1), R.le_of_eqv_of_le (norm_respects (eqv_symm h)) ha.1.2⟩,
    R.le_of_le_of_eqv ha.2 (norm_respects h)⟩

/-- `φ(w) = (w − ½) log w − w`. -/
abbrev phD (j S : Nat) (w : Cx) (hw : SD j S w) : Cx := phS w (lgD (2 * j + 1) S w hw.1)

/-- `φ′(w) = log w + (w − ½)/w − 1`. -/
abbrev phDD (j S : Nat) (w : Cx) (hw : SD j S w) : Cx :=
  ofR (R.ofQ 1) * lgD (2 * j + 1) S w hw.1 + (w + -ofR (R.ofQ qhalf)) * inv w (apart_of_re hw.1.1) + -ofR (R.ofQ 1)

theorem hf_bd : R.Le (norm (ofR (R.ofQ qhalf))) (R.ofQ (mq 1)) :=
  R.le_of_eqv_of_le (norm_ofR _) (R.le_of_eqv_of_le (R.abs_of_nonneg (R.ofQ_le (by unfold qhalf Q.Le; decide)))
    (R.ofQ_le (by unfold qhalf Q.Le mq ofInt; decide)))

/-- **`φ` is differentiable** on Stirling's region. -/
theorem phD_hasDeriv (j S : Nat) (hS : 1 ≤ S) :
    HasDerivOnD (SD j S) (phD j S) (phDD j S)
      (fun k => 0 + lgW (2 * j + 1) S ((S + 1) * (3 * (2 * k + 1) + 2 + 1)) + 2 * (2 * j + 1 + 1) * (1 + 1) * (3 * (2 * k + 1) + 2 + 1) +
        0) := by
  have hL := hasDerivOnD_mono (D := LD (2 * j + 1) S) (D' := SD j S) (fun _ hz => hz.1) (lg_hasDeriv (2 * j + 1) S)
  have hm := mulD (subc_hasDerivOnD (SD j S) (ofR (R.ofQ qhalf))) hL (BF := S + 1) (BF' := 1)
    (BG := lgK (2 * j + 1) S * (S + 1)) (BG' := 2 * (2 * j + 1 + 1))
    (fun z hz => bd_add hz.1.2 hf_bd) (fun _ _ => one_bd1) (fun z hz => lgD_bdN hz.1 hS)
    (fun z hz => inv_bdK _ rfl)
  have h := addD hm (negD (id_hasDerivOnD (SD j S)))
  exact h

/-- The bound of `φ` on Stirling's region. -/
abbrev phB (j S : Nat) : Nat := (S + 1) * (lgK (2 * j + 1) S * (S + 1)) + S
/-- The bound of `φ′`. -/
abbrev phDB (j S : Nat) : Nat := 1 * (lgK (2 * j + 1) S * (S + 1)) + (S + 1) * (2 * (2 * j + 1 + 1)) + 1
/-- The common bound of `e^{−φ}` and `−φ′`. -/
abbrev eB2 (j S : Nat) : Nat := 2 * eB (phB j S) + phDB j S

theorem phD_bd (j S : Nat) (hS : 1 ≤ S) (w : Cx) (hw : SD j S w) : R.Le (norm (phD j S w hw)) (R.ofQ (mq (phB j S))) :=
  bd_add (bd_mul (bd_add hw.1.2 hf_bd) (lgD_bdN hw.1 hS)) (R.le_of_eqv_of_le (norm_neg _) hw.1.2)

theorem phDD_bd (j S : Nat) (hS : 1 ≤ S) (w : Cx) (hw : SD j S w) : R.Le (norm (phDD j S w hw)) (R.ofQ (mq (phDB j S))) :=
  bd_add (bd_add (bd_mul one_bd1 (lgD_bdN hw.1 hS)) (bd_mul (bd_add hw.1.2 hf_bd) (inv_bdK _ rfl)))
    (R.le_of_eqv_of_le (norm_neg _) one_bd1)

/-- `F = Γ e^{−φ}`. -/
abbrev Fs (j S : Nat) (w : Cx) (hw : SD j S w) : Cx := Gam (2 * j + 1) S w hw.1.1 hw.1.2 * exp (-phD j S w hw)
/-- `F′ = Γ′ e^{−φ} + Γ e^{−φ}(−φ′)`. -/
abbrev FsD (j S : Nat) (w : Cx) (hw : SD j S w) : Cx :=
  GamD (2 * j + 1) S w hw.1.1 hw.1.2 * exp (-phD j S w hw) + Gam (2 * j + 1) S w hw.1.1 hw.1.2 * (exp (-phD j S w hw) * -phDD j S w hw)

/-- **`F = Γ e^{−φ}` is differentiable** on Stirling's region. -/
theorem Fs_hasDeriv (j S : Nat) (hS : 1 ≤ S) : ∃ ω, HasDerivOnD (SD j S) (Fs j S) (FsD j S) ω := by
  have hK := negD (phD_hasDeriv j S hS)
  have hE := compD (D := SD j S) (E := fun z => R.Le (norm z) (R.ofQ (mq (phB j S))))
    (fun h ha => R.le_of_eqv_of_le (norm_respects (eqv_symm h)) ha) (exp_hasDerivOnD (phB j S))
    (fun h => exp_respects h) hK (fun z hz => R.le_of_eqv_of_le (norm_neg _) (phD_bd j S hS z hz)) (B := eB2 j S)
    (fun z hz => R.le_trans (norm_exp_ball (R.le_of_eqv_of_le (norm_neg _) (phD_bd j S hS z hz)))
      (mq_cast_le (Nat.le_add_right _ _)))
    (fun z hz => R.le_trans (R.le_of_eqv_of_le (norm_neg _) (phDD_bd j S hS z hz)) (mq_cast_le (Nat.le_add_left _ _)))
  have hG := hasDerivOnD_mono (D := GD (2 * j + 1) S) (D' := SD j S) (fun _ hz => hz.1) (Gam_hasDeriv (2 * j + 1) S)
  have h := mulD hG hE (BF := GamB (2 * j + 1) S) (BF' := GamDB (2 * j + 1) S) (BG := eB2 j S) (BG' := eB2 j S * eB2 j S)
    (fun z hz => Gam_le hz.1.1 hz.1.2) (fun z hz => GamD_le hz.1.1 hz.1.2)
    (fun z hz => R.le_trans (norm_exp_ball (R.le_of_eqv_of_le (norm_neg _) (phD_bd j S hS z hz)))
      (mq_cast_le (Nat.le_add_right _ _)))
    (fun z hz => bd_mul (R.le_trans (norm_exp_ball (R.le_of_eqv_of_le (norm_neg _) (phD_bd j S hS z hz)))
      (mq_cast_le (Nat.le_add_right _ _)))
      (R.le_trans (R.le_of_eqv_of_le (norm_neg _) (phDD_bd j S hS z hz)) (mq_cast_le (Nat.le_add_left _ _))))
  exact ⟨_, h⟩
theorem negadd_alg (x : Cx) : Eqv (-x + x) (ofR (R.ofQ 0)) :=
  ⟨RE.eqv [(x).re, (x).im]
      (e1 := (.add (.neg (.var 0)) (.var 0)))
      (e2 := (.const 0))
      fun v => by qr2,
   RE.eqv [(x).re, (x).im]
      (e1 := (.add (.neg (.var 1)) (.var 1)))
      (e2 := (.const 0))
      fun v => by qr2⟩

theorem na_alg (a b : Cx) : Eqv (-(a + b)) (-a + -b) :=
  ⟨RE.eqv [(a).re, (a).im, (b).re, (b).im]
      (e1 := (.neg (.add (.var 0) (.var 2))))
      (e2 := (.add (.neg (.var 0)) (.neg (.var 2))))
      fun v => by qr2,
   RE.eqv [(a).re, (a).im, (b).re, (b).im]
      (e1 := (.neg (.add (.var 1) (.var 3))))
      (e2 := (.add (.neg (.var 1)) (.neg (.var 3))))
      fun v => by qr2⟩

theorem st1_alg (G A B C : Cx) : Eqv (G * A * (B * C)) (G * (A * B) * C) :=
  ⟨RE.eqv [(G).re, (G).im, (A).re, (A).im, (B).re, (B).im, (C).re, (C).im]
      (e1 := (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7))))) (.neg (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6)))))))
      (e2 := (.add (.mul (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5))))) (.neg (.mul (.var 1) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))))) (.var 6)) (.neg (.mul (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))) (.mul (.var 1) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))))) (.var 7)))))
      fun v => by qr2,
   RE.eqv [(G).re, (G).im, (A).re, (A).im, (B).re, (B).im, (C).re, (C).im]
      (e1 := (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6)))) (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7)))))))
      (e2 := (.add (.mul (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5))))) (.neg (.mul (.var 1) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))))) (.var 7)) (.mul (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))) (.mul (.var 1) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))))) (.var 6))))
      fun v => by qr2⟩


theorem exp_neg_mul (x : Cx) : Eqv (exp (-x) * exp x) (ofR (R.ofQ 1)) :=
  eqv_trans (eqv_symm (exp_add _ _)) (eqv_trans (exp_respects (negadd_alg x)) exp_zero)

theorem exp_neg_add (a b : Cx) : Eqv (exp (-(a + b))) (exp (-a) * exp (-b)) :=
  eqv_trans (exp_respects (na_alg a b)) (exp_add _ _)

theorem phS_respects {z z' L L' : Cx} (hz : Eqv z z') (hL : Eqv L L') : Eqv (phS z L) (phS z' L') :=
  add_respects (mul_respects (add_respects hz (eqv_refl _)) hL) (neg_respects hz)

/-- Stirling's `φ_0` is our `φ`. -/
theorem phk_eqv {j S : Nat} {z : Cx} (hz : SD j S z) (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) z.re) :
    Eqv (phk z hd 0) (phD j S z hz) :=
  phS_respects (wk_zero z) (lg_resp (e := 2 * j + 1) (S := S) ⟨re_shift hd 0, R.le_of_eqv_of_le (norm_respects (wk_zero z)) hz.1.2⟩
    hz.1 (wk_zero z))

/-- **Stirling as a ratio**: `F(z) = F(w)·e^{−ρ(w)}e^{ρ(z)}`. -/
theorem F_ratio {j S : Nat} {z w : Cx} (hz : SD j S z) (hw : SD j S w) :
    Eqv (Fs j S z hz) (Fs j S w hw * (exp (-rhoS (j := j) w hw.1.1 hw.2) * exp (rhoS (j := j) z hz.1.1 hz.2))) := by
  have st := stirling (j := j) (j0 := j) hz.1.1 hw.1.1 hz.1.2 hw.1.2 hz.2 hw.2
  have ez := exp_respects (neg_respects (add_respects (phk_eqv hz hz.1.1) (eqv_refl (rhoS (j := j) z hz.1.1 hz.2))))
  have ew := exp_respects (neg_respects (add_respects (phk_eqv hw hw.1.1) (eqv_refl (rhoS (j := j) w hw.1.1 hw.2))))
  have st' : Eqv (Gam (2 * j + 1) S z hz.1.1 hz.1.2 * (exp (-phD j S z hz) * exp (-rhoS (j := j) z hz.1.1 hz.2)))
      (Gam (2 * j + 1) S w hw.1.1 hw.1.2 * (exp (-phD j S w hw) * exp (-rhoS (j := j) w hw.1.1 hw.2))) :=
    eqv_trans (mul_respects (eqv_refl _) (eqv_symm (eqv_trans ez (exp_neg_add _ _))))
      (eqv_trans st (mul_respects (eqv_refl _) (eqv_trans ew (exp_neg_add _ _))))
  refine eqv_trans (eqv_symm (mul_one_eqv _)) (eqv_trans (mul_respects (eqv_refl _)
    (eqv_symm (exp_neg_mul (rhoS (j := j) z hz.1.1 hz.2)))) (eqv_trans (st1_alg _ _ _ _) ?_))
  exact eqv_trans (mul_respects st' (eqv_refl _)) (eqv_symm (st1_alg _ _ _ _))

theorem norm_ofR_invSucc_le' (N : Nat) : R.Le (norm (ofR (R.ofQ (invSucc N)))) (R.ofQ (invSucc N)) :=
  R.le_of_eqv (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (R.ofQ_le (invSucc_nonneg _))))

theorem ns_le (N : Nat) : Q.Le (mq N * invSucc N) (invSucc 0) := by
  unfold Q.Le mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; omega
theorem hr_alg (P Q Rr a b t : Cx) : Eqv (P * Q * Rr * (a * b * t) + -(ofR (R.ofQ 0) * ofR (R.ofQ 0))) (P * a * (Q * b) * (Rr * t)) :=
  ⟨RE.eqv [(P).re, (P).im, (Q).re, (Q).im, (Rr).re, (Rr).im, (a).re, (a).im, (b).re, (b).im, (t).re, (t).im]
      (e1 := (.add (.add (.mul (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 4)) (.neg (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 5)))) (.add (.mul (.add (.mul (.var 6) (.var 8)) (.neg (.mul (.var 7) (.var 9)))) (.var 10)) (.neg (.mul (.add (.mul (.var 6) (.var 9)) (.mul (.var 7) (.var 8))) (.var 11))))) (.neg (.mul (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 5)) (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 4))) (.add (.mul (.add (.mul (.var 6) (.var 8)) (.neg (.mul (.var 7) (.var 9)))) (.var 11)) (.mul (.add (.mul (.var 6) (.var 9)) (.mul (.var 7) (.var 8))) (.var 10)))))) (.neg (.add (.mul (.const 0) (.const 0)) (.neg (.mul (.const 0) (.const 0)))))))
      (e2 := (.add (.mul (.add (.mul (.add (.mul (.var 0) (.var 6)) (.neg (.mul (.var 1) (.var 7)))) (.add (.mul (.var 2) (.var 8)) (.neg (.mul (.var 3) (.var 9))))) (.neg (.mul (.add (.mul (.var 0) (.var 7)) (.mul (.var 1) (.var 6))) (.add (.mul (.var 2) (.var 9)) (.mul (.var 3) (.var 8)))))) (.add (.mul (.var 4) (.var 10)) (.neg (.mul (.var 5) (.var 11))))) (.neg (.mul (.add (.mul (.add (.mul (.var 0) (.var 6)) (.neg (.mul (.var 1) (.var 7)))) (.add (.mul (.var 2) (.var 9)) (.mul (.var 3) (.var 8)))) (.mul (.add (.mul (.var 0) (.var 7)) (.mul (.var 1) (.var 6))) (.add (.mul (.var 2) (.var 8)) (.neg (.mul (.var 3) (.var 9)))))) (.add (.mul (.var 4) (.var 11)) (.mul (.var 5) (.var 10)))))))
      fun v => by qr2,
   RE.eqv [(P).re, (P).im, (Q).re, (Q).im, (Rr).re, (Rr).im, (a).re, (a).im, (b).re, (b).im, (t).re, (t).im]
      (e1 := (.add (.add (.mul (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 4)) (.neg (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 5)))) (.add (.mul (.add (.mul (.var 6) (.var 8)) (.neg (.mul (.var 7) (.var 9)))) (.var 11)) (.mul (.add (.mul (.var 6) (.var 9)) (.mul (.var 7) (.var 8))) (.var 10)))) (.mul (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 5)) (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 4))) (.add (.mul (.add (.mul (.var 6) (.var 8)) (.neg (.mul (.var 7) (.var 9)))) (.var 10)) (.neg (.mul (.add (.mul (.var 6) (.var 9)) (.mul (.var 7) (.var 8))) (.var 11)))))) (.neg (.add (.mul (.const 0) (.const 0)) (.mul (.const 0) (.const 0))))))
      (e2 := (.add (.mul (.add (.mul (.add (.mul (.var 0) (.var 6)) (.neg (.mul (.var 1) (.var 7)))) (.add (.mul (.var 2) (.var 8)) (.neg (.mul (.var 3) (.var 9))))) (.neg (.mul (.add (.mul (.var 0) (.var 7)) (.mul (.var 1) (.var 6))) (.add (.mul (.var 2) (.var 9)) (.mul (.var 3) (.var 8)))))) (.add (.mul (.var 4) (.var 11)) (.mul (.var 5) (.var 10)))) (.mul (.add (.mul (.add (.mul (.var 0) (.var 6)) (.neg (.mul (.var 1) (.var 7)))) (.add (.mul (.var 2) (.var 9)) (.mul (.var 3) (.var 8)))) (.mul (.add (.mul (.var 0) (.var 7)) (.mul (.var 1) (.var 6))) (.add (.mul (.var 2) (.var 8)) (.neg (.mul (.var 3) (.var 9)))))) (.add (.mul (.var 4) (.var 10)) (.neg (.mul (.var 5) (.var 11)))))))
      fun v => by qr2⟩


theorem fd_alg (d E g p a b t : Cx) : Eqv ((d * E + g * (E * (-p))) * (a * b * t)) ((d * a * (E * b) + -(g * a * (E * b) * p)) * t) :=
  ⟨RE.eqv [(d).re, (d).im, (E).re, (E).im, (g).re, (g).im, (p).re, (p).im, (a).re, (a).im, (b).re, (b).im, (t).re, (t).im]
      (e1 := (.add (.mul (.add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.add (.mul (.var 4) (.add (.mul (.var 2) (.neg (.var 6))) (.neg (.mul (.var 3) (.neg (.var 7)))))) (.neg (.mul (.var 5) (.add (.mul (.var 2) (.neg (.var 7))) (.mul (.var 3) (.neg (.var 6)))))))) (.add (.mul (.add (.mul (.var 8) (.var 10)) (.neg (.mul (.var 9) (.var 11)))) (.var 12)) (.neg (.mul (.add (.mul (.var 8) (.var 11)) (.mul (.var 9) (.var 10))) (.var 13))))) (.neg (.mul (.add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.add (.mul (.var 4) (.add (.mul (.var 2) (.neg (.var 7))) (.mul (.var 3) (.neg (.var 6))))) (.mul (.var 5) (.add (.mul (.var 2) (.neg (.var 6))) (.neg (.mul (.var 3) (.neg (.var 7)))))))) (.add (.mul (.add (.mul (.var 8) (.var 10)) (.neg (.mul (.var 9) (.var 11)))) (.var 13)) (.mul (.add (.mul (.var 8) (.var 11)) (.mul (.var 9) (.var 10))) (.var 12)))))))
      (e2 := (.add (.mul (.add (.add (.mul (.add (.mul (.var 0) (.var 8)) (.neg (.mul (.var 1) (.var 9)))) (.add (.mul (.var 2) (.var 10)) (.neg (.mul (.var 3) (.var 11))))) (.neg (.mul (.add (.mul (.var 0) (.var 9)) (.mul (.var 1) (.var 8))) (.add (.mul (.var 2) (.var 11)) (.mul (.var 3) (.var 10)))))) (.neg (.add (.mul (.add (.mul (.add (.mul (.var 4) (.var 8)) (.neg (.mul (.var 5) (.var 9)))) (.add (.mul (.var 2) (.var 10)) (.neg (.mul (.var 3) (.var 11))))) (.neg (.mul (.add (.mul (.var 4) (.var 9)) (.mul (.var 5) (.var 8))) (.add (.mul (.var 2) (.var 11)) (.mul (.var 3) (.var 10)))))) (.var 6)) (.neg (.mul (.add (.mul (.add (.mul (.var 4) (.var 8)) (.neg (.mul (.var 5) (.var 9)))) (.add (.mul (.var 2) (.var 11)) (.mul (.var 3) (.var 10)))) (.mul (.add (.mul (.var 4) (.var 9)) (.mul (.var 5) (.var 8))) (.add (.mul (.var 2) (.var 10)) (.neg (.mul (.var 3) (.var 11)))))) (.var 7)))))) (.var 12)) (.neg (.mul (.add (.add (.mul (.add (.mul (.var 0) (.var 8)) (.neg (.mul (.var 1) (.var 9)))) (.add (.mul (.var 2) (.var 11)) (.mul (.var 3) (.var 10)))) (.mul (.add (.mul (.var 0) (.var 9)) (.mul (.var 1) (.var 8))) (.add (.mul (.var 2) (.var 10)) (.neg (.mul (.var 3) (.var 11)))))) (.neg (.add (.mul (.add (.mul (.add (.mul (.var 4) (.var 8)) (.neg (.mul (.var 5) (.var 9)))) (.add (.mul (.var 2) (.var 10)) (.neg (.mul (.var 3) (.var 11))))) (.neg (.mul (.add (.mul (.var 4) (.var 9)) (.mul (.var 5) (.var 8))) (.add (.mul (.var 2) (.var 11)) (.mul (.var 3) (.var 10)))))) (.var 7)) (.mul (.add (.mul (.add (.mul (.var 4) (.var 8)) (.neg (.mul (.var 5) (.var 9)))) (.add (.mul (.var 2) (.var 11)) (.mul (.var 3) (.var 10)))) (.mul (.add (.mul (.var 4) (.var 9)) (.mul (.var 5) (.var 8))) (.add (.mul (.var 2) (.var 10)) (.neg (.mul (.var 3) (.var 11)))))) (.var 6))))) (.var 13)))))
      fun v => by qr2,
   RE.eqv [(d).re, (d).im, (E).re, (E).im, (g).re, (g).im, (p).re, (p).im, (a).re, (a).im, (b).re, (b).im, (t).re, (t).im]
      (e1 := (.add (.mul (.add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.add (.mul (.var 4) (.add (.mul (.var 2) (.neg (.var 6))) (.neg (.mul (.var 3) (.neg (.var 7)))))) (.neg (.mul (.var 5) (.add (.mul (.var 2) (.neg (.var 7))) (.mul (.var 3) (.neg (.var 6)))))))) (.add (.mul (.add (.mul (.var 8) (.var 10)) (.neg (.mul (.var 9) (.var 11)))) (.var 13)) (.mul (.add (.mul (.var 8) (.var 11)) (.mul (.var 9) (.var 10))) (.var 12)))) (.mul (.add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.add (.mul (.var 4) (.add (.mul (.var 2) (.neg (.var 7))) (.mul (.var 3) (.neg (.var 6))))) (.mul (.var 5) (.add (.mul (.var 2) (.neg (.var 6))) (.neg (.mul (.var 3) (.neg (.var 7)))))))) (.add (.mul (.add (.mul (.var 8) (.var 10)) (.neg (.mul (.var 9) (.var 11)))) (.var 12)) (.neg (.mul (.add (.mul (.var 8) (.var 11)) (.mul (.var 9) (.var 10))) (.var 13)))))))
      (e2 := (.add (.mul (.add (.add (.mul (.add (.mul (.var 0) (.var 8)) (.neg (.mul (.var 1) (.var 9)))) (.add (.mul (.var 2) (.var 10)) (.neg (.mul (.var 3) (.var 11))))) (.neg (.mul (.add (.mul (.var 0) (.var 9)) (.mul (.var 1) (.var 8))) (.add (.mul (.var 2) (.var 11)) (.mul (.var 3) (.var 10)))))) (.neg (.add (.mul (.add (.mul (.add (.mul (.var 4) (.var 8)) (.neg (.mul (.var 5) (.var 9)))) (.add (.mul (.var 2) (.var 10)) (.neg (.mul (.var 3) (.var 11))))) (.neg (.mul (.add (.mul (.var 4) (.var 9)) (.mul (.var 5) (.var 8))) (.add (.mul (.var 2) (.var 11)) (.mul (.var 3) (.var 10)))))) (.var 6)) (.neg (.mul (.add (.mul (.add (.mul (.var 4) (.var 8)) (.neg (.mul (.var 5) (.var 9)))) (.add (.mul (.var 2) (.var 11)) (.mul (.var 3) (.var 10)))) (.mul (.add (.mul (.var 4) (.var 9)) (.mul (.var 5) (.var 8))) (.add (.mul (.var 2) (.var 10)) (.neg (.mul (.var 3) (.var 11)))))) (.var 7)))))) (.var 13)) (.mul (.add (.add (.mul (.add (.mul (.var 0) (.var 8)) (.neg (.mul (.var 1) (.var 9)))) (.add (.mul (.var 2) (.var 11)) (.mul (.var 3) (.var 10)))) (.mul (.add (.mul (.var 0) (.var 9)) (.mul (.var 1) (.var 8))) (.add (.mul (.var 2) (.var 10)) (.neg (.mul (.var 3) (.var 11)))))) (.neg (.add (.mul (.add (.mul (.add (.mul (.var 4) (.var 8)) (.neg (.mul (.var 5) (.var 9)))) (.add (.mul (.var 2) (.var 10)) (.neg (.mul (.var 3) (.var 11))))) (.neg (.mul (.add (.mul (.var 4) (.var 9)) (.mul (.var 5) (.var 8))) (.add (.mul (.var 2) (.var 11)) (.mul (.var 3) (.var 10)))))) (.var 7)) (.mul (.add (.mul (.add (.mul (.var 4) (.var 8)) (.neg (.mul (.var 5) (.var 9)))) (.add (.mul (.var 2) (.var 11)) (.mul (.var 3) (.var 10)))) (.mul (.add (.mul (.var 4) (.var 9)) (.mul (.var 5) (.var 8))) (.add (.mul (.var 2) (.var 10)) (.neg (.mul (.var 3) (.var 11)))))) (.var 6))))) (.var 12))))
      fun v => by qr2⟩

theorem fd2_alg (X Y W : Cx) : Eqv (X + Y * ofR (R.ofQ 0) + -(ofR (R.ofQ 0) * W)) (X) :=
  ⟨RE.eqv [(X).re, (X).im, (Y).re, (Y).im, (W).re, (W).im]
      (e1 := (.add (.add (.var 0) (.add (.mul (.var 2) (.const 0)) (.neg (.mul (.var 3) (.const 0))))) (.neg (.add (.mul (.const 0) (.var 4)) (.neg (.mul (.const 0) (.var 5)))))))
      (e2 := (.var 0))
      fun v => by qr2,
   RE.eqv [(X).re, (X).im, (Y).re, (Y).im, (W).re, (W).im]
      (e1 := (.add (.add (.var 1) (.add (.mul (.var 2) (.const 0)) (.mul (.var 3) (.const 0)))) (.neg (.add (.mul (.const 0) (.var 5)) (.mul (.const 0) (.var 4))))))
      (e2 := (.var 1))
      fun v => by qr2⟩

theorem oo_alg (X : Cx) : Eqv (ofR (R.ofQ 1) * ofR (R.ofQ 1) * X) (X) :=
  ⟨RE.eqv [(X).re, (X).im]
      (e1 := (.add (.mul (.add (.mul (.const 1) (.const 1)) (.neg (.mul (.const 0) (.const 0)))) (.var 0)) (.neg (.mul (.add (.mul (.const 1) (.const 0)) (.mul (.const 0) (.const 1))) (.var 1)))))
      (e2 := (.var 0))
      fun v => by qr2,
   RE.eqv [(X).re, (X).im]
      (e1 := (.add (.mul (.add (.mul (.const 1) (.const 1)) (.neg (.mul (.const 0) (.const 0)))) (.var 1)) (.mul (.add (.mul (.const 1) (.const 0)) (.mul (.const 0) (.const 1))) (.var 0))))
      (e2 := (.var 1))
      fun v => by qr2⟩

theorem fd3_alg (X p : Cx) : Eqv (X * ofR (R.ofQ 1) + -(ofR (R.ofQ 1) * ofR (R.ofQ 1) * p)) (X + -p) :=
  ⟨RE.eqv [(X).re, (X).im, (p).re, (p).im]
      (e1 := (.add (.add (.mul (.var 0) (.const 1)) (.neg (.mul (.var 1) (.const 0)))) (.neg (.add (.mul (.add (.mul (.const 1) (.const 1)) (.neg (.mul (.const 0) (.const 0)))) (.var 2)) (.neg (.mul (.add (.mul (.const 1) (.const 0)) (.mul (.const 0) (.const 1))) (.var 3)))))))
      (e2 := (.add (.var 0) (.neg (.var 2))))
      fun v => by qr2,
   RE.eqv [(X).re, (X).im, (p).re, (p).im]
      (e1 := (.add (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.const 1))) (.neg (.add (.mul (.add (.mul (.const 1) (.const 1)) (.neg (.mul (.const 0) (.const 0)))) (.var 3)) (.mul (.add (.mul (.const 1) (.const 0)) (.mul (.const 0) (.const 1))) (.var 2))))))
      (e2 := (.add (.var 1) (.neg (.var 3))))
      fun v => by qr2⟩


/-- The bound of `ρ` (Stirling's series at `j = 0`). -/
abbrev KSt (j : Nat) : Nat := rhoK j * 2 + 2
/-- The bound of `e^{ρ(z) − ρ(w)}`. -/
abbrev NSt (j : Nat) : Nat := 2 * eB (KSt j) * (2 * eB (KSt j))

theorem rho_exp_bd {j S : Nat} {z w : Cx} (hz : SD j S z) (hw : SD j S w) :
    R.Le (norm (exp (-rhoS (j := j) w hw.1.1 hw.2) * exp (rhoS (j := j) z hz.1.1 hz.2))) (R.ofQ (mq (NSt j))) :=
  bd_mul (norm_exp_ball (R.le_of_eqv_of_le (norm_neg _) (rhoS_bd _ _))) (norm_exp_ball (rhoS_bd _ _))

theorem Fs_resp {j S : Nat} (a b : Cx) (ha : SD j S a) (hb : SD j S b) (e : Eqv a b) : Eqv (Fs j S a ha) (Fs j S b hb) :=
  mul_respects (Gam_resp e _ _ _ _) (exp_respects (neg_respects (phS_respects e (lg_resp ha.1 hb.1 e))))

theorem FsD_resp {j S : Nat} (a b : Cx) (ha : SD j S a) (hb : SD j S b) (e : Eqv a b) : Eqv (FsD j S a ha) (FsD j S b hb) := by
  have eE := exp_respects (neg_respects (phS_respects e (lg_resp ha.1 hb.1 e)))
  have eP : Eqv (phDD j S a ha) (phDD j S b hb) :=
    add_respects (add_respects (mul_respects (eqv_refl _) (lg_resp ha.1 hb.1 e))
      (mul_respects (add_respects e (eqv_refl _)) (inv_resp e _ _))) (eqv_refl _)
  exact add_respects (mul_respects (GamD_resp e _ _ _ _) eE)
    (mul_respects (Gam_resp e _ _ _ _) (mul_respects eE (neg_respects eP)))

theorem Fs_bd {j S : Nat} (hS : 1 ≤ S) (a : Cx) (ha : SD j S a) :
    R.Le (norm (Fs j S a ha)) (R.ofQ (mq (GamB (2 * j + 1) S * (2 * eB (phB j S))))) :=
  bd_mul (Gam_le _ _) (norm_exp_ball (R.le_of_eqv_of_le (norm_neg _) (phD_bd j S hS a ha)))

theorem FsD_bd {j S : Nat} (hS : 1 ≤ S) (a : Cx) (ha : SD j S a) :
    R.Le (norm (FsD j S a ha)) (R.ofQ (mq (GamDB (2 * j + 1) S * (2 * eB (phB j S)) +
      GamB (2 * j + 1) S * (2 * eB (phB j S) * phDB j S)))) :=
  bd_add (bd_mul (GamD_le _ _) (norm_exp_ball (R.le_of_eqv_of_le (norm_neg _) (phD_bd j S hS a ha))))
    (bd_mul (Gam_le _ _) (bd_mul (norm_exp_ball (R.le_of_eqv_of_le (norm_neg _) (phD_bd j S hS a ha)))
      (R.le_of_eqv_of_le (norm_neg _) (phDD_bd j S hS a ha))))

theorem box_self (m : Nat) (w : Cx) :
    Box (rqa (32 * m + 31) w).1 (rqa (32 * m + 31) w).2 (mq 4 * rho m) w := by
  have hq : Q.Le (invSucc (32 * m + 31)) (mq 4 * rho m) := by
    unfold Q.Le rho mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; omega
  exact ⟨R.le_trans (abs_seq w.re _) (R.ofQ_le hq), R.le_trans (abs_seq w.im _) (R.ofQ_le hq)⟩

section
variable {j S m : Nat} {w : Cx} (hw : SD j S w)
  (hbox : ∀ s, Box (rqa (32 * m + 31) w).1 (rqa (32 * m + 31) w).2 (mq 4 * rho m) s → SD j S s)
  (ag : Apart0 (Gam (2 * j + 1) S w hw.1.1 hw.1.2)) (aE : Apart0 (exp (-phD j S w hw)))

theorem hwb4 (m : Nat) : Q.Le 0 (mq 4 * rho m) := Q.mul_nonneg (ofInt_nonneg 4) (invSucc_nonneg m)

include hbox aE in
/-- **The digamma function on Stirling's region**: `‖Γ′/Γ(w) − φ′(w)‖ ≤ 8(m+1)(N+1)`, a constant. -/
theorem psi_stir (hS : 1 ≤ S) :
    R.Le (norm (GamD (2 * j + 1) S w hw.1.1 hw.1.2 * inv _ ag + -phDD j S w hw))
      (R.ofQ (mq (2 * (1 * 2)) * mq (2 * (m + 1)) * invSucc 0 * mq (NSt j + 1))) := by
  obtain ⟨ω, hd⟩ := Fs_hasDeriv j S hS
  have hT := tot_hasDeriv (E := SD j S) (fun h ha => SD_respects h ha) hd Fs_resp (hwb4 m) hbox (Q.le_refl _)
  have hG := mulD hT (const_hasDerivOnD _ (inv _ ag * inv _ aE * ofR (R.ofQ (invSucc (NSt j)))))
    (BF := GamB (2 * j + 1) S * (2 * eB (phB j S))) (BF' := GamDB (2 * j + 1) S * (2 * eB (phB j S)) + GamB (2 * j + 1) S * (2 * eB (phB j S) * phDB j S))
    (BG := 2 * (ag.k + 1) * (2 * (aE.k + 1)) * 1) (BG' := 0)
    (fun z _ => Fs_bd hS _ _) (fun z _ => FsD_bd hS _ _)
    (fun _ _ => bd_mul (bd_mul (inv_bdK ag rfl) (inv_bdK aE rfl)) (norm_ofR_invSucc_le _))
    (fun _ _ => norm_zero_le0)
  have hc := clampSq_eqv (box_self m w)
  have de := deriv_err_pt (x := w) hG
    (fun e => mul_respects (Fs_resp _ _ _ _ (clampSq_respects _ _ _ e)) (eqv_refl _))
    (fun e => add_respects (mul_respects (FsD_resp _ _ _ _ (clampSq_respects _ _ _ e)) (eqv_refl _))
      (mul_respects (Fs_resp _ _ _ _ (clampSq_respects _ _ _ e)) (eqv_refl _)))
    (fun z _ => bd_mul (Fs_bd hS _ _) (bd_mul (bd_mul (inv_bdK ag rfl) (inv_bdK aE rfl)) (norm_ofR_invSucc_le _)))
    (fun z _ => bd_add (bd_mul (FsD_bd hS _ _) (bd_mul (bd_mul (inv_bdK ag rfl) (inv_bdK aE rfl))
      (norm_ofR_invSucc_le _))) (bd_mul (Fs_bd hS _ _) norm_zero_le0))
    (ctr (rqa (32 * m + 31) w).1 (rqa (32 * m + 31) w).2) (Rc := 4)
    (fun z hz => R.le_trans hz (R.ofQ_le (by unfold Q.Le rho mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; omega)))
    (κ := ofR (R.ofQ 0)) (Cκ := 0) norm_zero_le0 [] (A := 0) (fun v _ => by
      have hr := F_ratio (hbox _ (clampSq_box (hwb4 m) v)) hw
      refine R.le_of_eqv_of_le (norm_respects (eqv_trans (add_respects (mul_respects hr (eqv_refl _)) (eqv_refl _))
        (eqv_trans (hr_alg _ _ _ _ _ _) (mul_respects (mul_respects (mul_inv _ ag) (mul_inv _ aE)) (eqv_refl _)))))
        (R.le_of_eqv_of_le (norm_respects (oo_alg _)) (R.le_trans (norm_mul_le _ _) (R.le_trans
          (rmul_le2 (rho_exp_bd (hbox _ (clampSq_box (hwb4 m) v)) hw) (norm_ofR_invSucc_le' (NSt j)) (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _))
          (R.le_of_eqv_of_le (R.eqv_refl _) (R.ofQ_le (ns_le (NSt j))))))))
  -- unpack `G′(w)`
  have e1 : Eqv (FsD j S (clampSq (rqa (32 * m + 31) w).1 (rqa (32 * m + 31) w).2 (mq 4 * rho m) w)
      (hbox _ (clampSq_box (hwb4 m) w)) * (inv _ ag * inv _ aE * ofR (R.ofQ (invSucc (NSt j)))) +
      Fs j S (clampSq (rqa (32 * m + 31) w).1 (rqa (32 * m + 31) w).2 (mq 4 * rho m) w)
        (hbox _ (clampSq_box (hwb4 m) w)) * ofR (R.ofQ 0) +
      -Hp' (ctr (rqa (32 * m + 31) w).1 (rqa (32 * m + 31) w).2) (ofR (R.ofQ 0)) [] w)
      ((GamD (2 * j + 1) S w hw.1.1 hw.1.2 * inv _ ag + -phDD j S w hw) * ofR (R.ofQ (invSucc (NSt j)))) := by
    refine eqv_trans (fd2_alg _ _ _) (eqv_trans (mul_respects (FsD_resp _ _ _ hw hc) (eqv_refl _))
      (eqv_trans (fd_alg _ _ _ _ _ _ _) (mul_respects ?_ (eqv_refl _))))
    exact eqv_trans (add_respects (mul_respects (eqv_refl _) (mul_inv _ aE))
      (neg_respects (mul_respects (mul_respects (mul_inv _ ag) (mul_inv _ aE)) (eqv_refl _)))) (fd3_alg _ _)
  have t := R.le_of_eqv_of_le (R.eqv_symm (R.eqv_trans (norm_respects e1) (R.eqv_trans (norm_mul_ofR' _ _)
    (R.mul_respects (R.abs_of_nonneg (R.ofQ_le (invSucc_nonneg _))) (R.eqv_refl _))))) de
  have t2 := R.mul_le_mul_ofQ (ofInt_nonneg (NSt j + 1)) t
  refine R.le_trans (R.le_of_eqv ?_) (R.le_trans t2 (R.le_of_eqv ?_))
  · exact RE.eqv [norm (GamD (2 * j + 1) S w hw.1.1 hw.1.2 * inv _ ag + -phDD j S w hw)] (e1 := .var 0)
      (e2 := .mul (.const (mq (NSt j + 1))) (.mul (.const (invSucc (NSt j))) (.var 0))) fun v => by qrpr
  · exact RE.eqv [] (e1 := .mul (.const (mq (NSt j + 1))) (.const (mq (2 * (1 * 2)) * mq (2 * (m + 1)) * invSucc 0)))
      (e2 := .const (mq (2 * (1 * 2)) * mq (2 * (m + 1)) * invSucc 0 * mq (NSt j + 1))) fun v => by qrpr

end

end Cx

end TDLean.Constructive
