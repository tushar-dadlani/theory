/-
  TDLean.Constructive.CxXiGrowLow -- **(L) `ξ` on the right at every height: `1 ≤ e^{4k + B(X)}·|ξ(w)|²`**
  for `1 ≤ Re w ≤ X`, `|Im w| ≤ k` (a tool; no hypothesis).

  `Xi w = ξ(2w)`. On `Re w ≥ 1` (that is `Re s ≥ 2`) the three factors of `ξ(s) = ½s(s−1)·π^{−s/2}Γ(s/2)·ζ(s)` are
  bounded below at every height:
  * `|w|² ≥ 1` and `|(2w−1)ζ(2w)| ≥ 1/12` (`Cx.right_low`, the Dirichlet-series side);
  * `|π^{−w}Γ(w)|² = C²·e^{2 Re E(w)}` by Stirling's formula in absolute form (`Cx.gam_phase_w`), and
    `Re E(w) ≥ −4X − (2k + X) − 1`, because `(Re w − ½)·Re log w ≥ 0` there. The exponent is linear in the height:
    no `k·log k` term is lost.

  * `Cx.one_le_expK`, `Cx.one_le_expK_mono`: bookkeeping for bounds of the form `1 ≤ e^b·y`.
  * `Cx.nsq_poly`: `|2w(w−½)|² = |w|²·|2w−1|²`.
  * `Cx.stir_c1`: `1 ≤ C²` for the Stirling constant.
  * `Cx.gam_right_nsq`: `e^{−(4k+10X+2)} ≤ |π^{−w}Γ(w)|²` for `1 ≤ Re w ≤ X`, `|Im w| ≤ k`.
  * **(L) `Cx.xi_strip_right_lowE`**: `1 ≤ e^{xiLowA·k + xiLowB X}·|ξ(w)|²` with `xiLowA = 4`, `xiLowB X = 10X + 291`;
    **`Cx.xi_strip_right_low`** is the `∃ A B` form. (The name `Cx.xi_right_low` is taken by `CxXiTaylor`.)

  Label: an unconditional tool. Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxXiGrowUp
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Bookkeeping -/

/-- `1 ≤ x·(e^a·y)`, `x ≤ e^n`, `n + a ≤ b` give `1 ≤ e^b·y` (`y ≥ 0`). -/
theorem one_le_expK {x y : R} {n a b : Nat} (hy : R.Le (R.ofQ 0) y) (hx : R.Le x (R.exp (R.ofQ (mq n))))
    (hab : n + a ≤ b) (h : R.Le (R.ofQ 1) (x * (R.exp (R.ofQ (mq a)) * y))) :
    R.Le (R.ofQ 1) (R.exp (R.ofQ (mq b)) * y) := by
  have hy' : R.Le (R.ofQ 0) (R.exp (R.ofQ (mq a)) * y) := R.mul_nonneg (R.exp_nonneg _) hy
  have h1 : R.Le (x * (R.exp (R.ofQ (mq a)) * y)) (R.exp (R.ofQ (mq n)) * (R.exp (R.ofQ (mq a)) * y)) :=
    R.mul_le_mul_nonneg hx hy'
  have e : R.Eqv (R.exp (R.ofQ (mq n)) * (R.exp (R.ofQ (mq a)) * y)) (R.exp (R.ofQ (mq (n + a))) * y) :=
    R.eqv_trans (R.eqv_symm (R.mul_assoc _ _ _)) (R.mul_respects (R.eqv_trans (R.eqv_symm (R.exp_add _ _))
      (R.exp_respects (mq_add _ _))) (R.eqv_refl _))
  have h2 : R.Le (R.exp (R.ofQ (mq (n + a))) * y) (R.exp (R.ofQ (mq b)) * y) :=
    R.mul_le_mul_nonneg (R.exp_mono (mq_mono hab)) hy
  exact R.le_trans h (R.le_trans h1 (R.le_trans (R.le_of_eqv e) h2))

/-- Enlarging the exponent. -/
theorem one_le_expK_mono {y : R} {a b : Nat} (hy : R.Le (R.ofQ 0) y) (hab : a ≤ b)
    (h : R.Le (R.ofQ 1) (R.exp (R.ofQ (mq a)) * y)) : R.Le (R.ofQ 1) (R.exp (R.ofQ (mq b)) * y) :=
  R.le_trans h (R.mul_le_mul_nonneg (R.exp_mono (mq_mono hab)) hy)

/-! ## The polynomial factor -/

/-- `|2w(w − ½)|² = |w|²·|2w − 1|²`. -/
theorem nsq_poly (w : Cx) : R.Eqv (normSq (ofR (R.ofQ 2) * (w * (w + -hf))))
    (normSq w * normSq ((w + w) + -ofR (R.ofQ 1))) := by
  have e : R.Eqv (R.ofQ 2 * R.ofQ 2 * (normSq w * normSq (w + -hf)))
      (normSq w * normSq ((w + w) + -ofR (R.ofQ 1))) :=
    RE.eqv [w.re, w.im]
      (e1 := .mul (.mul (.const 2) (.const 2)) (.mul (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))
        (.add (.mul (.add (.var 0) (.neg (.const (invSucc 1)))) (.add (.var 0) (.neg (.const (invSucc 1)))))
          (.mul (.add (.var 1) (.neg (.const 0))) (.add (.var 1) (.neg (.const 0)))))))
      (e2 := .mul (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))
        (.add (.mul (.add (.add (.var 0) (.var 0)) (.neg (.const 1))) (.add (.add (.var 0) (.var 0)) (.neg (.const 1))))
          (.mul (.add (.add (.var 1) (.var 1)) (.neg (.const 0))) (.add (.add (.var 1) (.var 1)) (.neg (.const 0))))))
      fun _ => by qrh2
  exact R.eqv_trans (normSq_ofR_mul _ _) (R.eqv_trans (R.mul_respects (R.eqv_refl _) (normSq_mul _ _)) e)

/-! ## The `Γ`-factor on the right -/

/-- `1 ≤ C²`. -/
theorem stir_c1 : R.Le (R.ofQ (invSucc 0)) (cStir * cStir) := by
  have h1 := stir_bracket.1
  generalize cStir = c at h1 ⊢
  have hc1 : R.Le (R.ofQ 0) (R.ofQ ⟨25064, 10000, by decide⟩) := R.ofQ_le (by decide)
  have hcc : R.Le (R.ofQ ⟨25064, 10000, by decide⟩ * R.ofQ ⟨25064, 10000, by decide⟩) (c * c) :=
    rmul_le2 h1 h1 (R.le_trans hc1 h1) hc1
  refine R.le_trans (R.le_trans (R.ofQ_le ?_) (R.le_of_eqv (R.eqv_symm (ofQ_mulE _ _)))) hcc
  decide

/-- The exponent bookkeeping, generic. -/
theorem low_arith {X k : Nat} {a b c : R}
    (p1 : R.Le (-(R.ofQ (mq X) * R.ofQ (mq 4))) a)
    (p2 : R.Le (R.ofQ 0 + -(R.ofQ (mq k) * R.ofQ (mq 2)) + -R.ofQ (mq X)) b)
    (p3 : R.Le (-R.ofQ (mq 1)) c) :
    R.Le (-R.ofQ (mq (4 * k + 10 * X + 2))) ((a + (b + c)) + (a + (b + c))) := by
  have hs := R.add_le_add (R.add_le_add p1 (R.add_le_add p2 p3)) (R.add_le_add p1 (R.add_le_add p2 p3))
  refine R.le_trans (R.le_of_eqv ?_) hs
  exact RE.eqv [] (e1 := .neg (.const (mq (4 * k + 10 * X + 2))))
    (e2 := .add
      (.add (.neg (.mul (.const (mq X)) (.const (mq 4))))
        (.add (.add (.add (.const 0) (.neg (.mul (.const (mq k)) (.const (mq 2))))) (.neg (.const (mq X))))
          (.neg (.const (mq 1)))))
      (.add (.neg (.mul (.const (mq X)) (.const (mq 4))))
        (.add (.add (.add (.const 0) (.neg (.mul (.const (mq k)) (.const (mq 2))))) (.neg (.const (mq X))))
          (.neg (.const (mq 1))))))
    fun _ => by qringc

/-- `π/2 ≤ 2`. -/
theorem piHalf_le2 : R.Le R.piHalf (R.ofQ (mq 2)) :=
  R.le_trans piHalf_le_cert (R.ofQ_le (by unfold Q.Le; decide))

/-- **`|π^{−w}Γ(w)|² ≥ e^{−(4k + 10X + 2)}`** for `1 ≤ Re w ≤ X`, `|Im w| ≤ k`. -/
theorem gam_right_nsq {S X k : Nat} {w : Cx} (hd : R.Le (R.ofQ (invSucc (2 * 1 + 1))) w.re)
    (hS : R.Le (norm w) (R.ofQ (mq S))) (h1 : R.Le (R.ofQ 1) w.re) (hX : R.Le w.re (R.ofQ (mq X)))
    (hk : R.Le (R.abs w.im) (R.ofQ (mq k))) :
    R.Le (R.ofQ (invSucc 0) * R.exp (-R.ofQ (mq (4 * k + 10 * X + 2))))
      (normSq (exp (-(w * ofR R.lpi)) * Gam (2 * 1 + 1) S w hd hS)) := by
  have hr1 : R.Le (R.ofQ 1) (wk w 0).re := R.le_trans h1 (R.le_of_eqv (R.eqv_symm (wk_zero w).1))
  have hr0 : R.Le (R.ofQ 0) (wk w 0).re := R.le_trans (R.ofQ_le (by decide)) hr1
  -- `|w + 0|² ≥ 1`
  have hsq1 : R.Le (R.ofQ 1) ((wk w 0).re * (wk w 0).re + (wk w 0).im * (wk w 0).im) := by
    have hi : R.Le (R.ofQ 1 * R.ofQ 1) ((wk w 0).re * (wk w 0).re) := rmul_le2 hr1 hr1 hr0 (R.ofQ_le (by decide))
    exact R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 1) (e2 := .add (.mul (.const 1) (.const 1)) (.const 0))
      fun _ => by simp only [RE.ev]; unfold Q.Eqv; decide)) (R.add_le_add hi (R.mul_self_nonneg _))
  have hx0 := lzk_re_nonneg hd hsq1
  -- `p1`: `Re(−w log π) ≥ −4X`
  have p1 : R.Le (-(R.ofQ (mq X) * R.ofQ (mq 4))) (-(w * ofR R.lpi)).re := by
    have e : R.Eqv (-(w * ofR R.lpi)).re (-(w.re * R.lpi)) :=
      RE.eqv [w.re, w.im, R.lpi] (e1 := .neg (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.const 0)))))
        (e2 := .neg (.mul (.var 0) (.var 2))) fun _ => by qrh
    have hp : R.Le (w.re * R.lpi) (R.ofQ (mq X) * R.ofQ (mq 4)) :=
      rmul_le2 hX R.lpi_le4 (R.ofQ_le (ofInt_nonneg _)) R.lpi_nonneg
    exact R.le_trans (R.neg_le_neg hp) (R.le_of_eqv (R.eqv_symm e))
  -- `p2`: `Re φ(w) ≥ 0 − 2k − X`
  have hy : R.Le (R.ofQ 0) ((wk w 0).re + -R.ofQ qhalf) := by
    have t : R.Le (R.ofQ 1 + -R.ofQ qhalf) ((wk w 0).re + -R.ofQ qhalf) := R.add_le_add hr1 (R.le_refl _)
    exact R.le_trans (R.le_trans (R.ofQ_le (by decide : Q.Le 0 (1 + -qhalf))) (R.le_of_eqv (R.eqv_symm
      (R.eqv_trans (R.add_respects (R.eqv_refl _) (RE.eqv [] (e1 := .neg (.const qhalf)) (e2 := .const (-qhalf))
        fun _ => Q.eqv_refl _)) R.ofQ_add)))) t
  have pA : R.Le (R.ofQ 0) (((wk w 0).re + -R.ofQ qhalf) * (lzk w hd 0).re) := R.mul_nonneg hy hx0
  have hiw : R.Eqv (R.abs (wk w 0).im) (R.abs w.im) := R.abs_respects (wk_zero w).2
  have pB : R.Le (-(R.ofQ (mq k) * R.ofQ (mq 2))) (-(R.abs (wk w 0).im * R.piHalf)) :=
    R.neg_le_neg (rmul_le2 (R.le_of_eqv_of_le hiw hk) piHalf_le2 (R.ofQ_le (ofInt_nonneg _)) piHalf_nonneg')
  have pC : R.Le (-R.ofQ (mq X)) (-(wk w 0).re) :=
    R.neg_le_neg (R.le_trans (R.le_of_eqv (wk_zero w).1) hX)
  have p2 : R.Le (R.ofQ 0 + -(R.ofQ (mq k) * R.ofQ (mq 2)) + -R.ofQ (mq X)) (phk w hd 0).re :=
    R.le_trans (R.add_le_add (R.add_le_add pA pB) pC) (phk_re_lb hd)
  -- `p3`: `Re ρ(w) ≥ −1`
  have p3 : R.Le (-R.ofQ (mq 1)) (rhoA hd).re := by
    have hRe : R.Le (R.ofQ (mq (0 + 1))) w.re := R.le_trans (R.ofQ_le (by decide)) h1
    have hb : R.Le (R.abs (rhoA hd).re) (R.ofQ (rhoBd 0)) := rhoA_re_bd' hd hRe
    exact R.le_trans (R.neg_le_neg (R.le_trans hb (R.ofQ_le (by decide)))) (R.neg_abs_le_self' _)
  have hE : R.Le (-R.ofQ (mq (4 * k + 10 * X + 2))) ((phEw w hd).re + (phEw w hd).re) := low_arith p1 p2 p3
  have eZ : R.Eqv (normSq (exp (-(w * ofR R.lpi)) * Gam (2 * 1 + 1) S w hd hS))
      (cStir * cStir * R.exp ((phEw w hd).re + (phEw w hd).re)) :=
    R.eqv_trans (normSq_respects (gam_phase_w hd hS)) (R.eqv_trans (normSq_ofR_mul _ _)
      (R.mul_respects (R.eqv_refl _) (normSq_exp _)))
  exact R.le_trans (rmul_le2 stir_c1 (R.exp_mono hE) (R.mul_self_nonneg _) (R.exp_nonneg _))
    (R.le_of_eqv (R.eqv_symm eZ))

/-! ## (L) the lower bound on the right -/

/-- The constants of (L). -/
def xiLowA : Nat := 4

def xiLowB (X : Nat) : Nat := 10 * X + 291

/-- **(L) `1 ≤ e^{4k + 10X + 291}·|ξ(w)|²`** for `1 ≤ Re w ≤ X`, `|Im w| ≤ k`. -/
theorem xi_strip_right_lowE {X k : Nat} {w : Cx} (h1 : R.Le (R.ofQ 1) w.re) (hX : R.Le w.re (R.ofQ (mq X)))
    (hk : R.Le (R.abs w.im) (R.ofQ (mq k))) :
    R.Le (R.ofQ 1) (R.exp (R.ofQ (mq (xiLowA * k + xiLowB X))) * normSq (Xi w)) := by
  have h0 : R.Le (R.ofQ 0) w.re := R.le_trans (R.ofQ_le (by decide)) h1
  have hd : R.Le (R.ofQ (invSucc (2 * 1 + 1))) w.re := R.le_trans (R.ofQ_le (invSucc_le_one _)) h1
  have hw : R.Le (norm w) (R.ofQ (mq (X + k))) :=
    R.le_trans (R.add_le_add (R.le_of_eqv_of_le (R.abs_of_nonneg h0) hX) hk) (R.le_of_eqv (mq_add _ _))
  have h3 : R.Le (R.ofQ (invSucc 1)) (norm (w + -hf)) := by
    have t : R.Le (R.ofQ 1 + -R.ofQ (invSucc 1)) (w.re + -R.ofQ (invSucc 1)) := R.add_le_add h1 (R.le_refl _)
    have hr : R.Le (R.ofQ (invSucc 1)) (w + -hf).re :=
      R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc 1)) (e2 := .add (.const 1) (.neg (.const (invSucc 1))))
        fun _ => by simp only [RE.ev]; unfold Q.Eqv; decide)) t
    exact le_norm_re hr
  have hfd : FD 3 (X + k) 1 w := ⟨hd, hw, h3⟩
  have hc := FD_cdom hfd
  have hXe : Eqv (Xi w) ((ofR (R.ofQ 2) * (w * (w + -hf))) * (exp (-(w * ofR R.lpi)) * Gam 3 (X + k) w hd hfd.2.1) *
      zetaC 3 ((X + k) + (X + k)) (w + w) hc.1.1 hc.1.2 ⟨1, hc.2⟩) :=
    eqv_trans (Xi_strip hfd) (eqv_symm (mul_assoc _ _ _))
  have hXn := R.eqv_trans (normSq_respects hXe) (R.eqv_trans (normSq_mul _ _) (R.mul_respects (normSq_mul _ _) (R.eqv_refl _)))
  have e1 := zeta1_eq hc.1.1 hc.1.2 ⟨1, hc.2⟩
  have eN := R.eqv_trans (normSq_respects (eqv_symm e1)) (normSq_mul _ _)
  have eP := nsq_poly w
  -- the `ζ`-factor: `|(2w−1)ζ(2w)| ≥ 1/12`
  have h2 : R.Le (R.ofQ 2) (w + w).re := by
    have t : R.Le (R.ofQ 1 + R.ofQ 1) (w.re + w.re) := R.add_le_add h1 h1
    exact R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 2) (e2 := .add (.const 1) (.const 1)) fun _ => by
      simp only [RE.ev]; unfold Q.Eqv; decide)) t
  have hY := one_le_nsq (k := 11) (right_low hc.1.1 hc.1.2 h2)
  -- `|w|² ≥ 1`
  have hnw : R.Le (R.ofQ 1) (R.ofQ (mq 1) * normSq w) := by
    have hi : R.Le (R.ofQ 1 * R.ofQ 1) (w.re * w.re) := rmul_le2 h1 h1 h0 (R.ofQ_le (by decide))
    have hn : R.Le (R.ofQ 1) (normSq w) :=
      R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 1) (e2 := .add (.mul (.const 1) (.const 1)) (.const 0))
        fun _ => by simp only [RE.ev]; unfold Q.Eqv; decide)) (R.add_le_add hi (R.mul_self_nonneg _))
    exact R.le_trans hn (R.le_of_eqv (RE.eqv [normSq w] (e1 := .var 0) (e2 := .mul (.const (mq 1)) (.var 0))
      fun _ => by qrp))
  -- the `Γ`-factor
  have hG := one_le_of_exp (gam_right_nsq (S := X + k) hd hfd.2.1 h1 hX hk)
  have hnn : R.Le (R.ofQ 0) (normSq (Xi w)) := normSq_nonneg' _
  generalize zetaC 3 ((X + k) + (X + k)) (w + w) hc.1.1 hc.1.2 ⟨1, hc.2⟩ = Z at hXn eN
  generalize exp (-(w * ofR R.lpi)) * Gam 3 (X + k) w hd hfd.2.1 = G at hXn hG
  generalize normSq ((w + w) + -ofR (R.ofQ 1)) = A at eN eP
  generalize normSq (zeta1 3 ((X + k) + (X + k)) (w + w) hc.1.1 hc.1.2) = Y at eN hY
  generalize normSq Z = Zn at hXn eN
  generalize normSq G = nG at hXn hG
  generalize normSq (ofR (R.ofQ 2) * (w * (w + -hf))) = nP at hXn eP
  generalize normSq w = nw at eP hnw
  generalize normSq (Xi w) = nX at hXn hnn ⊢
  have ha : 289 + (4 * k + 10 * X + 2) ≤ xiLowA * k + xiLowB X := by unfold xiLowA xiLowB; omega
  generalize 4 * k + 10 * X + 2 = a at hG ha
  generalize xiLowA * k + xiLowB X = b at ha ⊢
  have hall := one_le_mul2 (one_le_mul2 hnw hY) hG
  have e3 : R.Eqv (R.ofQ (mq (1 * (2 * (11 + 1) * (11 + 1) + 1) * (0 + 1))) * ((nw * Y) * (R.exp (R.ofQ (mq a)) * nG)))
      (R.ofQ (mq 289) * (R.exp (R.ofQ (mq a)) * nX)) := by
    refine R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.mul_respects (R.eqv_refl _) eN) (R.eqv_refl _))) ?_
    refine R.eqv_trans ?_ (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _)
      (R.eqv_trans (R.mul_respects (R.mul_respects (R.eqv_symm eP) (R.eqv_refl _)) (R.eqv_refl _)) (R.eqv_symm hXn))))
    exact RE.eqv [nw, A, Zn, R.exp (R.ofQ (mq a)), nG]
      (e1 := .mul (.const (mq (1 * (2 * (11 + 1) * (11 + 1) + 1) * (0 + 1))))
        (.mul (.mul (.var 0) (.mul (.var 1) (.var 2))) (.mul (.var 3) (.var 4))))
      (e2 := .mul (.const (mq 289)) (.mul (.var 3) (.mul (.mul (.mul (.var 0) (.var 1)) (.var 4)) (.var 2))))
      fun _ => by simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]; push_cast; iring
  have hfin : R.Le (R.ofQ 1) (R.ofQ (mq 289) * (R.exp (R.ofQ (mq a)) * nX)) := R.le_trans hall (R.le_of_eqv e3)
  exact one_le_expK hnn (mq_le_exp 289) ha hfin

/-- **(L), `∃` form.** For `X : Nat` there are `A B` with `1 ≤ e^{A·k + B}·|ξ(w)|²` whenever `1 ≤ Re w ≤ X`,
`|Im w| ≤ k`. -/
theorem xi_strip_right_low (X : Nat) : ∃ A B : Nat, ∀ (k : Nat) (w : Cx), R.Le (R.ofQ 1) w.re →
    R.Le w.re (R.ofQ (mq X)) → R.Le (R.abs w.im) (R.ofQ (mq k)) →
    R.Le (R.ofQ 1) (R.exp (R.ofQ (mq (A * k + B))) * normSq (Xi w)) :=
  ⟨xiLowA, xiLowB X, fun _ _ h1 hX hk => xi_strip_right_lowE h1 hX hk⟩

end Cx

end TDLean.Constructive
