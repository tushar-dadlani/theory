/-
  TDLean.Constructive.CxWeilEdgeLow -- **W864: a lower bound for `|ξ|` on the right edge of the Weil contour**
  (move 7, stage 3, items 1–2).

  On `w = rE t = 3/4 + it` with `|t| ≤ A`:

      |ξ(w)| ≥ 1/(cXE A + 1),

  from the factorisation `ξ(w) = 2w(w − 1/2)·π^{−w}Γ(w)ζ(2w)`: `|w| ≥ 1/4`, `|w − 1/2| ≥ 1/4`,
  `|π^{−w}| ≥ 1/(mE A + 1)` (`Cx.exp_neg_low`), `|Γ(w)|² ≥ 1/(GLA (A+2) + 1)` (`Cx.gam_low_all`) and
  `|ζ(3/2 + 2it)| ≥ 1/(zK 1 + 1)` (`Cx.zeta_lower`, through the Möbius series).

  * `Cx.xi_lowN`: `Cx.xi_low` (W-CountLog) with a lower bound for `‖ζ(2w)‖` in place of `Re ζ(2w)`;
  * `Cx.rE_fdA`: `rE t ∈ FD 3 (A+2) 3` for `|t| ≤ A`;
  * **`Cx.xiE_low`**: `1/(cXE A + 1) ≤ ‖ξ(rE t)‖` for `|t| ≤ A`, with the explicit constant
    `cXE A = cmW 15 (cmW 3 (cmW 3 (cmW (mE A) (cmW (GLA (A+2)) (zK 1)))))`, `cmW a b = (a+1)(b+1) − 1`.

  Nothing here is progress on RH.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxWeilSplit
import TDLean.Constructive.CxCountLog
import TDLean.Constructive.CxZetaLowMu
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- **`Cx.xi_low` with `‖ζ(2w)‖` in place of `Re ζ(2w)`.** -/
theorem xi_lowN {S e3 k m : Nat} {w : Cx} (hw : FD 3 S k w)
    (hζn : R.Le (R.ofQ (invSucc e3)) (norm (zetaC 3 (S + S) (w + w) (FD_cdom hw).1.1 (FD_cdom hw).1.2
      ⟨k, (FD_cdom hw).2⟩)))
    (hE : R.Le (R.ofQ (invSucc m)) (norm (exp (-(w * ofR R.lpi))))) :
    R.Le (R.ofQ (invSucc 15 * (invSucc 3 * (invSucc k * (invSucc m * (invSucc (GLA S) * invSucc e3))))))
      (norm (Xi w)) := by
  have hx := Xi_strip hw
  have hG : R.Le (R.ofQ (invSucc (GLA S))) (norm (Gam 3 S w (FD_gd hw).1 (FD_gd hw).2)) :=
    norm_ge_of_normSq (gam_low_all hw.1 hw.2.1)
  have hwn : R.Le (R.ofQ (invSucc 3)) (norm w) := R.le_trans hw.1 (re_le_norm w)
  have hk : R.Le (R.ofQ (invSucc k)) (norm (w + -hf)) := hw.2.2
  have h2n : R.Le (R.ofQ 2) (norm (ofR (R.ofQ 2))) :=
    R.le_of_eqv (R.eqv_symm (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (R.ofQ_le (ofInt_nonneg 2)))))
  have nn : ∀ q : Q, Q.Le 0 q → R.Le (R.ofQ 0) (R.ofQ q) := fun q hq => R.ofQ_le hq
  have q3 := invSucc_nonneg 3
  have qk := invSucc_nonneg k
  have qm := invSucc_nonneg m
  have qG := invSucc_nonneg (GLA S)
  have qe := invSucc_nonneg e3
  have q1 := invSucc_nonneg 1
  have L1 := rmul_le2 hwn hk (norm_nonneg _) (nn _ qk)
  have L2 := R.le_trans (R.mul_le_mul_left' (nn _ q1) L1) (norm_mul_ge w (w + -hf))
  have L3 := rmul_le2 h2n L2 (norm_nonneg _) (nn _ (Q.mul_nonneg q1 (Q.mul_nonneg q3 qk)))
  have L4 := R.le_trans (R.mul_le_mul_left' (nn _ q1) L3) (norm_mul_ge _ _)
  have R1 := rmul_le2 hE hG (norm_nonneg _) (nn _ qG)
  have R2 := R.le_trans (R.mul_le_mul_left' (nn _ q1) R1) (norm_mul_ge _ _)
  have R3 := rmul_le2 R2 hζn (norm_nonneg _) (nn _ qe)
  have R4 := R.le_trans (R.mul_le_mul_left' (nn _ q1) R3) (norm_mul_ge _ _)
  have F := rmul_le2 L4 R4 (norm_nonneg _) (nn _ (Q.mul_nonneg q1 (Q.mul_nonneg (Q.mul_nonneg q1
    (Q.mul_nonneg qm qG)) qe)))
  have hfin := R.le_trans (R.mul_le_mul_left' (nn _ q1) F) (R.le_of_le_of_eqv (norm_mul_ge _ _)
    (norm_respects (eqv_symm hx)))
  refine R.le_trans (R.le_of_eqv ?_) hfin
  refine R.eqv_trans ?_ (R.eqv_symm (R.mul_respects (R.eqv_refl _) (R.mul_respects
    (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _) (R.eqv_refl _))))
    (R.eqv_refl _))))
  exact RE.eqv [] (e1 := .const (invSucc 15 * (invSucc 3 * (invSucc k * (invSucc m * (invSucc (GLA S) * invSucc e3))))))
    (e2 := .mul (.const (invSucc 1)) (.mul (.mul (.const (invSucc 1)) (.mul (.const 2) (.mul (.const (invSucc 1))
      (.mul (.const (invSucc 3)) (.const (invSucc k)))))) (.mul (.const (invSucc 1)) (.mul (.mul (.const (invSucc 1))
      (.mul (.const (invSucc m)) (.const (invSucc (GLA S))))) (.const (invSucc e3))))))
    fun v => by generalize GLA S = G; qrpr

/-! ## The right edge on `|t| ≤ A` -/

theorem rE_normA {A : Nat} {t : R} (ht : R.Le (R.abs t) (R.ofQ (mq A))) : R.Le (norm (rE t)) (R.ofQ (mq (A + 1))) := by
  show R.Le (R.abs (R.ofQ (invSucc 3 + invSucc 1)) + R.abs t) _
  refine R.le_trans (R.add_le_add (R.abs_ofQ_le (by decide : Q.Le (Q.abs (invSucc 3 + invSucc 1)) (mq 1))) ht)
    (R.le_of_eqv ?_)
  exact RE.eqv [] (e1 := .add (.const (mq 1)) (.const (mq A))) (e2 := .const (mq (A + 1))) fun v => by
    simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [add_num, add_den]; push_cast; iring

/-- `rE t ∈ FD 3 (A+2) 3` for `|t| ≤ A`. -/
theorem rE_fdA {A : Nat} {t : R} (ht : R.Le (R.abs t) (R.ofQ (mq A))) : FD 3 (A + 2) 3 (rE t) :=
  ⟨(rE_fd t).1, R.le_trans (rE_normA ht) (mq_cast_le (Nat.le_succ _)), (rE_fd t).2.2⟩

/-- `‖ζ(3/2 + 2it)‖ ≥ 1/(zK 1 + 1)`, in the continued form. -/
theorem zE_low {S k : Nat} {t : R} (hw : FD 3 S k (rE t)) :
    R.Le (R.ofQ (invSucc (zK 1))) (norm (zetaC 3 (S + S) (rE t + rE t) (FD_cdom hw).1.1 (FD_cdom hw).1.2
      ⟨k, (FD_cdom hw).2⟩)) :=
  R.le_of_le_of_eqv (zeta_lower (zh_rE t)) (norm_respects (zeta_eqv_zetaC (zh_rE t) _ _ _))

/-- The exponent of the lower bound of `|π^{−w}|`. -/
abbrev mE (A : Nat) : Nat := 2 * eB ((A + 2) * cxM (ofR R.lpi))

theorem eE_low {A : Nat} {t : R} (ht : R.Le (R.abs t) (R.ofQ (mq A))) :
    R.Le (R.ofQ (invSucc (mE A))) (norm (exp (-(rE t * ofR R.lpi)))) :=
  exp_neg_low (bd_mul (rE_fdA ht).2.1 (norm_le_cxM _))

/-- `(a+1)(b+1) − 1`. -/
def cmW (a b : Nat) : Nat := (a + 1) * (b + 1) - 1

theorem wcm_le {a b : Q} {ca cb : Nat} (ha : Q.Le (invSucc ca) a) (hb : Q.Le (invSucc cb) b) :
    Q.Le (invSucc (cmW ca cb)) (a * b) := by
  refine Q.le_trans (Q.le_of_eqv ?_) (Q.mul_le_mul (invSucc_nonneg _) ha (invSucc_nonneg _) hb)
  have h1 : 1 ≤ (ca + 1) * (cb + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  unfold cmW Q.Eqv invSucc; simp only [mul_num, mul_den]
  have e : (ca + 1) * (cb + 1) - 1 + 1 = (ca + 1) * (cb + 1) := by omega
  rw [e]; push_cast; iring

/-- **The constant of the lower bound of `|ξ|` on the right edge**, `|t| ≤ A`. -/
abbrev cXE (A : Nat) : Nat := cmW 15 (cmW 3 (cmW 3 (cmW (mE A) (cmW (GLA (A + 2)) (zK 1)))))

theorem cXE_le (A : Nat) : Q.Le (invSucc (cXE A))
    (invSucc 15 * (invSucc 3 * (invSucc 3 * (invSucc (mE A) * (invSucc (GLA (A + 2)) * invSucc (zK 1)))))) :=
  wcm_le (Q.le_refl _) (wcm_le (Q.le_refl _) (wcm_le (Q.le_refl _) (wcm_le (Q.le_refl _)
    (wcm_le (Q.le_refl _) (Q.le_refl _)))))

/-- **`|ξ(3/4 + it)| ≥ 1/(cXE A + 1)` for `|t| ≤ A`.** -/
theorem xiE_low {A : Nat} {t : R} (ht : R.Le (R.abs t) (R.ofQ (mq A))) :
    R.Le (R.ofQ (invSucc (cXE A))) (norm (Xi (rE t))) :=
  R.le_trans (R.ofQ_le (cXE_le A)) (xi_lowN (rE_fdA ht) (zE_low (rE_fdA ht)) (eE_low ht))

end Cx

end TDLean.Constructive
