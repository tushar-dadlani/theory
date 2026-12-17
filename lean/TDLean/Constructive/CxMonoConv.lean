/-
  TDLean.Constructive.CxMonoConv -- **the monotonicity form implies the Riemann hypothesis**
  (reformulation (one direction); RH stays open).

  `Cx.XiMono` (`TDLean.Constructive.CxMonoDef`): `|ξ(w − γ)| ≤ |ξ(w)|` for every rational `γ > 0` and every `w` with
  `Re w ≥ 1/4 + γ/2`, in the coordinate `w = s/2` of `Cx.Xi`.
  * `Cx.zeta1_zero_apart`: an exact zero of `(s−1)ζ(s) = 1 + (s−1)η(s)` is apart from `s = 1`, with
    `‖s − 1‖ ≥ 1/(etaB + 1)`: there `1 = ‖(s−1)η(s)‖ ≤ ‖s − 1‖·‖η(s)‖`.
  * `Cx.xi_zero_of_zeta1`: a zero of `(s−1)ζ(s)` with `Re s ≥ 1/2` is a zero of `ξ` at `w = s/2`
    (`ξ(w) = w π^{−w}Γ(w)·(2w − 1)ζ(2w)`, from `Cx.Xi_strip` and `Cx.zeta1_eq`).
  * `Cx.mono_zeta1_nozero`: under `XiMono`, `(s−1)ζ(s) = 0` is impossible for `Re s ≥ 1/2 + 1/(m+1)`
    (`Cx.mono_xi_nozero`, `TDLean.Constructive.CxMonoConvIdent`).
  * **`Cx.mono_rh : XiMono → RiemannHypothesis`**, by `Cx.rh_of_nozero` (`TDLean.Constructive.CxMonoConvDich`).

  The other direction, `RiemannHypothesis → XiMono`, is not proved here.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxMonoConvIdent
import TDLean.Constructive.CxMonoConvDich
import TDLean.Constructive.CxXiA1
import TDLean.Constructive.CxMertensG
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## A zero of `(s−1)ζ(s)` is apart from `s = 1` -/

theorem mcv_qC (C : Nat) : Q.Le (invSucc C * mq C) 1 := by
  unfold Q.Le invSucc mq ofInt
  simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring_nf; omega

/-- `1 ≤ C·y` and `y ≥ 0` give `1/(C+1) ≤ y`. -/
theorem mcv_inv {y : R} {C : Nat} (hy0 : R.Le (R.ofQ 0) y) (h1 : R.Le (R.ofQ 1) (R.ofQ (mq C) * y)) :
    R.Le (R.ofQ (invSucc C)) y := by
  have h2 : R.Le (R.ofQ (invSucc C) * R.ofQ 1) (R.ofQ (invSucc C) * (R.ofQ (mq C) * y)) :=
    R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg C)) h1
  have h3 : R.Le (R.ofQ (invSucc C) * (R.ofQ (mq C) * y)) y :=
    R.le_trans (R.le_of_eqv (RE.eqv [y] (e1 := .mul (.const (invSucc C)) (.mul (.const (mq C)) (.var 0)))
      (e2 := .mul (.const (invSucc C * mq C)) (.var 0)) fun v => by qr2))
      (R.le_trans (R.mul_le_mul_nonneg (R.ofQ_le (mcv_qC C)) hy0)
        (R.le_of_eqv (RE.eqv [y] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by qr2)))
  exact R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc C)) (e2 := .mul (.const (invSucc C)) (.const 1))
    fun v => by qr2)) (R.le_trans h2 h3)

theorem mcv_one_alg (A : Cx) : Eqv (ofR (R.ofQ 1)) ((ofR (R.ofQ 1) + A) + -A) :=
  ⟨RE.eqv [A.re] (e1 := .const 1) (e2 := .add (.add (.const 1) (.var 0)) (.neg (.var 0)))
      fun v => by simp only [RE.ev]; qeq,
   RE.eqv [A.im] (e1 := .const 0) (e2 := .add (.add (.const 0) (.var 0)) (.neg (.var 0)))
      fun v => by simp only [RE.ev]; qeq⟩

/-- **An exact zero of `(s−1)ζ(s)` is apart from `s = 1`**: `‖s − 1‖ ≥ 1/(etaB + 1)`. -/
theorem zeta1_zero_apart {j S : Nat} {s : Cx} (hs : ZStrip j s) (hS : R.Le (norm s) (R.ofQ (mq S)))
    (h0 : Eqv (zeta1 j S s hs hS) (ofR (R.ofQ 0))) :
    R.Le (R.ofQ (invSucc (etaB j S))) (norm (s + -ofR (R.ofQ 1))) := by
  have hZ : R.Eqv (norm (ofR (R.ofQ 1) + (s + -ofR (R.ofQ 1)) * eta j S s hs hS)) (R.ofQ 0) := norm_zero_eqv h0
  have e1 : R.Eqv (R.ofQ 1) (norm (ofR (R.ofQ 1))) :=
    R.eqv_symm (R.eqv_trans (norm_ofR _) (R.eqv_trans (R.abs_ofQ_eqv _) (R.ofQ_eqv (by decide))))
  have h1 : R.Le (R.ofQ 1) (norm (ofR (R.ofQ 1) + (s + -ofR (R.ofQ 1)) * eta j S s hs hS) +
      norm (-((s + -ofR (R.ofQ 1)) * eta j S s hs hS))) :=
    R.le_of_eqv_of_le e1 (R.le_trans (R.le_of_eqv (norm_respects (mcv_one_alg _))) (norm_add_le _ _))
  have e2 : R.Eqv (norm (ofR (R.ofQ 1) + (s + -ofR (R.ofQ 1)) * eta j S s hs hS) +
      norm (-((s + -ofR (R.ofQ 1)) * eta j S s hs hS))) (norm ((s + -ofR (R.ofQ 1)) * eta j S s hs hS)) :=
    R.eqv_trans (R.add_respects hZ (norm_neg _))
      (RE.eqv [norm ((s + -ofR (R.ofQ 1)) * eta j S s hs hS)] (e1 := .add (.const 0) (.var 0)) (e2 := .var 0)
        fun v => by simp only [RE.ev]; qeq)
  have h2 : R.Le (R.ofQ 1) (norm ((s + -ofR (R.ofQ 1)) * eta j S s hs hS)) := R.le_trans h1 (R.le_of_eqv e2)
  have h3 : R.Le (norm ((s + -ofR (R.ofQ 1)) * eta j S s hs hS))
      (norm (s + -ofR (R.ofQ 1)) * R.ofQ (mq (etaB j S))) :=
    R.le_trans (norm_mul_le _ _) (R.mul_le_mul_left' (norm_nonneg _) (eta_norm_le hs hS))
  have h4 : R.Le (R.ofQ 1) (R.ofQ (mq (etaB j S)) * norm (s + -ofR (R.ofQ 1))) :=
    R.le_trans h2 (R.le_trans h3 (R.le_of_eqv (R.mul_comm _ _)))
  exact mcv_inv (norm_nonneg _) h4

/-! ## The half point `w = s/2` -/

theorem mcv_re (s : Cx) : R.Eqv (hf * s).re (R.ofQ (invSucc 1) * s.re) :=
  RE.eqv [s.re, s.im] (e1 := .add (.mul (.const (invSucc 1)) (.var 0)) (.neg (.mul (.const 0) (.var 1))))
    (e2 := .mul (.const (invSucc 1)) (.var 0)) fun v => by qrpr

/-- `s/2 + s/2 = s`. -/
theorem mcv_dbl (s : Cx) : Eqv (hf * s + hf * s) s :=
  ⟨RE.eqv [s.re, s.im] (e1 := .add (.add (.mul (.const (invSucc 1)) (.var 0)) (.neg (.mul (.const 0) (.var 1))))
      (.add (.mul (.const (invSucc 1)) (.var 0)) (.neg (.mul (.const 0) (.var 1))))) (e2 := .var 0) fun v => by qrpr,
   RE.eqv [s.re, s.im] (e1 := .add (.add (.mul (.const (invSucc 1)) (.var 1)) (.mul (.const 0) (.var 0)))
      (.add (.mul (.const (invSucc 1)) (.var 1)) (.mul (.const 0) (.var 0)))) (e2 := .var 1) fun v => by qrpr⟩

/-- `s/2 − 1/2 = (s − 1)/2`. -/
theorem mcv_sub (s : Cx) : Eqv (hf * s + -hf) (hf * (s + -ofR (R.ofQ 1))) :=
  ⟨RE.eqv [s.re, s.im] (e1 := .add (.add (.mul (.const (invSucc 1)) (.var 0)) (.neg (.mul (.const 0) (.var 1))))
        (.neg (.const (invSucc 1))))
      (e2 := .add (.mul (.const (invSucc 1)) (.add (.var 0) (.neg (.const 1))))
        (.neg (.mul (.const 0) (.add (.var 1) (.neg (.const 0)))))) fun v => by qrpr,
   RE.eqv [s.re, s.im] (e1 := .add (.add (.mul (.const (invSucc 1)) (.var 1)) (.mul (.const 0) (.var 0)))
        (.neg (.const 0)))
      (e2 := .add (.mul (.const (invSucc 1)) (.add (.var 1) (.neg (.const 0))))
        (.mul (.const 0) (.add (.var 0) (.neg (.const 1))))) fun v => by qrpr⟩

/-- `Re s ≥ 1/2 + 1/(m+1)` gives `Re (s/2) ≥ 1/4 + 1/(2m+2)`. -/
theorem mcv_re_low {s : Cx} {m : Nat} (hre : R.Le (R.ofQ (invSucc 1 + invSucc m)) s.re) :
    R.Le (R.ofQ (invSucc 3 + invSucc (2 * m + 1))) (hf * s).re := by
  have h1 : R.Le (R.ofQ (invSucc 1) * R.ofQ (invSucc 1 + invSucc m)) (R.ofQ (invSucc 1) * s.re) :=
    R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 1)) hre
  have e : R.Eqv (R.ofQ (invSucc 3 + invSucc (2 * m + 1))) (R.ofQ (invSucc 1) * R.ofQ (invSucc 1 + invSucc m)) :=
    RE.eqv [] (e1 := .const (invSucc 3 + invSucc (2 * m + 1)))
      (e2 := .mul (.const (invSucc 1)) (.const (invSucc 1 + invSucc m))) fun v => by simp only [RE.ev]; qeq
  exact R.le_of_eqv_of_le e (R.le_trans h1 (R.le_of_eqv (R.eqv_symm (mcv_re s))))

/-- `‖s − 1‖ ≥ 1/(P+1)` gives `‖s/2 − 1/2‖ ≥ 1/(2P+2)`. -/
theorem mcv_half_apart {s : Cx} {P : Nat} (hk : R.Le (R.ofQ (invSucc P)) (norm (s + -ofR (R.ofQ 1)))) :
    R.Le (R.ofQ (invSucc (2 * P + 1))) (norm (hf * s + -hf)) := by
  have e1 : R.Eqv (norm (hf * s + -hf)) (R.abs (R.ofQ (invSucc 1)) * norm (s + -ofR (R.ofQ 1))) :=
    R.eqv_trans (norm_respects (mcv_sub s)) (norm_ofR_mul _ _)
  have e2 : R.Eqv (R.abs (R.ofQ (invSucc 1))) (R.ofQ (invSucc 1)) :=
    R.abs_of_nonneg (R.ofQ_le (invSucc_nonneg 1))
  have h1 : R.Le (R.ofQ (invSucc 1) * R.ofQ (invSucc P)) (R.ofQ (invSucc 1) * norm (s + -ofR (R.ofQ 1))) :=
    R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 1)) hk
  have e3 : R.Eqv (R.ofQ (invSucc (2 * P + 1))) (R.ofQ (invSucc 1) * R.ofQ (invSucc P)) :=
    RE.eqv [] (e1 := .const (invSucc (2 * P + 1))) (e2 := .mul (.const (invSucc 1)) (.const (invSucc P)))
      fun v => by simp only [RE.ev]; qeq
  have e4 : R.Eqv (R.ofQ (invSucc 1) * norm (s + -ofR (R.ofQ 1))) (norm (hf * s + -hf)) :=
    R.eqv_symm (R.eqv_trans e1 (R.mul_respects e2 (R.eqv_refl _)))
  exact R.le_of_eqv_of_le e3 (R.le_trans h1 (R.le_of_eqv e4))

/-! ## The link between the zeros of `(s−1)ζ(s)` and of `ξ` -/

/-- **A zero of `(s−1)ζ(s)` with `Re s ≥ 1/2` is a zero of `ξ` at `w = s/2`.** -/
theorem xi_zero_of_zeta1 {j S : Nat} {s : Cx} (hs : ZStrip j s) (hS : R.Le (norm s) (R.ofQ (mq S)))
    (hre : R.Le (R.ofQ (invSucc 1)) s.re) (h0 : Eqv (zeta1 j S s hs hS) (ofR (R.ofQ 0))) :
    Eqv (Xi (hf * s)) (ofR (R.ofQ 0)) := by
  have hq : R.Le (R.ofQ (invSucc 3)) (hf * s).re := by
    have h1 : R.Le (R.ofQ (invSucc 1) * R.ofQ (invSucc 1)) (R.ofQ (invSucc 1) * s.re) :=
      R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 1)) hre
    have e : R.Eqv (R.ofQ (invSucc 3)) (R.ofQ (invSucc 1) * R.ofQ (invSucc 1)) :=
      RE.eqv [] (e1 := .const (invSucc 3)) (e2 := .mul (.const (invSucc 1)) (.const (invSucc 1))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv invSucc; decide
    exact R.le_of_eqv_of_le e (R.le_trans h1 (R.le_of_eqv (R.eqv_symm (mcv_re s))))
  have hw : R.Le (norm (hf * s)) (R.ofQ (mq S)) :=
    R.le_trans (norm_le_double (hf * s)) (R.le_trans (R.le_of_eqv (norm_respects (mcv_dbl s))) hS)
  have hkw : R.Le (R.ofQ (invSucc (2 * etaB j S + 1))) (norm (hf * s + -hf)) :=
    mcv_half_apart (zeta1_zero_apart hs hS h0)
  have hfd : FD 3 S (2 * etaB j S + 1) (hf * s) := ⟨hq, hw, hkw⟩
  have hc := FD_cdom hfd
  have hX := Xi_strip hfd
  have e1 := zeta1_eq hc.1.1 hc.1.2 ⟨2 * etaB j S + 1, hc.2⟩
  have hX2 : Eqv (Xi (hf * s)) (((hf * s) * (exp (-((hf * s) * ofR R.lpi)) * Gam 3 S (hf * s) hq hw)) *
      zeta1 3 (S + S) (hf * s + hf * s) hc.1.1 hc.1.2) :=
    eqv_trans hX (eqv_trans (mul_respects (pw_fact _) (eqv_refl _)) (eqv_trans (swap4 _ _ _ _)
      (mul_respects (eqv_refl _) e1)))
  have hz : Eqv (zeta1 3 (S + S) (hf * s + hf * s) hc.1.1 hc.1.2) (ofR (R.ofQ 0)) :=
    eqv_trans (zeta1_resp hc.1.1 hc.1.2 hs hS (mcv_dbl s)) h0
  exact eqv_trans hX2 (eqv_trans (mul_respects (eqv_refl _) hz) (mul_zero_eqv _))

/-! ## The monotonicity form implies the Riemann hypothesis -/

/-- **Under the monotonicity form, `(s−1)ζ(s)` has no exact zero with `Re s ≥ 1/2 + 1/(m+1)`.** -/
theorem mono_zeta1_nozero (hM : XiMono) (j S : Nat) (s : Cx) (hs : ZStrip j s) (hS : R.Le (norm s) (R.ofQ (mq S)))
    (m : Nat) (hre : R.Le (R.ofQ (invSucc 1 + invSucc m)) s.re) :
    Eqv (zeta1 j S s hs hS) (ofR (R.ofQ 0)) → False := by
  intro h0
  have hq : Q.Le (invSucc 1) (invSucc 1 + invSucc m) :=
    Q.le_trans (Q.le_of_eqv (by decide : Q.Eqv (invSucc 1) (invSucc 1 + 0))) (qadd_l _ (invSucc_nonneg m))
  have hre1 : R.Le (R.ofQ (invSucc 1)) s.re := R.le_trans (R.ofQ_le hq) hre
  exact mono_xi_nozero hM (hf * s) (2 * m + 1) (mcv_re_low hre) (xi_zero_of_zeta1 hs hS hre1 h0)

/-- **The monotonicity form implies the Riemann hypothesis** (one direction of the Sondow–Dumitrescu
  reformulation; neither side is proved). -/
theorem mono_rh : XiMono → RiemannHypothesis := fun hM => rh_of_nozero (mono_zeta1_nozero hM)

end Cx

end TDLean.Constructive
