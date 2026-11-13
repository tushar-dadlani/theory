/-
  TDLean.Constructive.CxXiFarSign -- **`Re (ξ′ · conj ξ) ≥ (1/10)·|ξ|²` far to the right** (unconditional tool).

  In `w`-coordinates (`Cx.Xi w = ξ(2w)`, derivative `Cx.Xid`), for `Re w ≥ 4` and every height: the logarithmic
  derivative (`Cx.xi_logd`, W776) is `Xid/Xi (w) = 1/w + 1/(w − ½) − log π + ψ(w) + 2ζ′/ζ(2w)`, and
  `Re 1/w ≥ 0`, `Re 1/(w − ½) ≥ 0`, `Re ψ(w) ≥ 1.254` (`Cx.psi_re_far4`), `log π ≤ 1.145` (`Cx.lpi_le_S`),
  `|Re ζ′/ζ(2w)| ≤ 0.0033` (`Cx.zeta_logd_far8`). The sum is at least `0.1024`.

  * `Cx.far_apart_mul`: a product of two numbers apart from `0` is apart from `0`, as data.
  * `Cx.xi_far_apart`: `Xi w` is apart from `0` for `Re w ≥ 4`, as data (from the product `Cx.Xi_strip`).
  * `Cx.xi_far_logd`: `Re (Xid w / Xi w) ≥ 1/10` for `Re w ≥ 4`.
  * **`Cx.xi_far_sign`**: `(1/10)·|Xi w|² ≤ Re (Xid w · conj (Xi w))` for `Re w ≥ 4`, the form with no division.

  Scope: a statement about the half-plane `Re w ≥ 4` (`Re s ≥ 8` for `ξ(s)`), where `ξ` has no zeros for an
  elementary reason. It says nothing about the critical strip. Nothing here is progress on RH.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxXiFarPsi
import TDLean.Constructive.CxXiFarZeta

namespace TDLean.Constructive
open Q
set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Apartness of a product -/

/-- **A product of two numbers apart from `0` is apart from `0`** (as data). -/
def far_apart_mul {x y : Cx} (a : Apart0 x) (b : Apart0 y) : Apart0 (x * y) where
  k := (1 + 1) * ((a.k + 1) * (b.k + 1) + 1)
  bound := by
    have h1 : R.Le (R.ofQ (invSucc a.k) * R.ofQ (invSucc b.k)) (norm x * norm y) :=
      rmul_le2 a.bound b.bound (norm_nonneg x) (R.ofQ_le (invSucc_nonneg _))
    have h2 : R.Le (R.ofQ (invSucc ((a.k + 1) * (b.k + 1)))) (R.ofQ (invSucc a.k) * R.ofQ (invSucc b.k)) :=
      R.le_trans (R.ofQ_le (invSucc_mul_ge a.k b.k)) (R.le_of_eqv (RE.eqv []
        (e1 := .const (invSucc a.k * invSucc b.k)) (e2 := .mul (.const (invSucc a.k)) (.const (invSucc b.k)))
        fun _ => Q.eqv_refl _))
    have h3 : R.Le (R.ofQ (invSucc ((1 + 1) * ((a.k + 1) * (b.k + 1) + 1))))
        (R.ofQ (invSucc 1) * R.ofQ (invSucc ((a.k + 1) * (b.k + 1)))) :=
      R.le_trans (R.ofQ_le (invSucc_mul_ge 1 ((a.k + 1) * (b.k + 1)))) (R.le_of_eqv (RE.eqv []
        (e1 := .const (invSucc 1 * invSucc ((a.k + 1) * (b.k + 1))))
        (e2 := .mul (.const (invSucc 1)) (.const (invSucc ((a.k + 1) * (b.k + 1))))) fun _ => Q.eqv_refl _))
    exact R.le_trans h3 (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 1)) (R.le_trans h2 h1))
      (norm_mul_ge x y))

/-! ## The half-plane `Re w ≥ 4` inside the domains of the product formula -/

/-- `Re (w − ½) ≥ 1`. -/
theorem far4_half_re {w : Cx} (h4 : R.Le (R.ofQ (mq 4)) w.re) : R.Le (R.ofQ (invSucc 0)) (w + -hf).re := by
  show R.Le _ (w.re + -(R.ofQ (invSucc 1)))
  exact R.le_trans (RE.le [] (e1 := .const (invSucc 0)) (e2 := .add (.const (mq 4)) (.neg (.const (invSucc 1))))
    fun _ => by simp only [RE.ev]; decide) (R.add_le_add h4 (R.le_refl _))

/-- `Re w ≥ 4` and `|w| ≤ S` give the domain `FD 0 S 0`. -/
theorem far4_FD {w : Cx} {S : Nat} (h4 : R.Le (R.ofQ (mq 4)) w.re) (hS : R.Le (norm w) (R.ofQ (mq S))) :
    FD 0 S 0 w :=
  ⟨R.le_trans (R.ofQ_le (by decide)) h4, hS,
    R.le_trans (far4_half_re h4) (R.le_trans (R.le_abs_self' _) (abs_re_le _))⟩

/-- A shift to the right stays in the half-plane. -/
theorem far4_shift_re {w : Cx} (h4 : R.Le (R.ofQ (mq 4)) w.re) (M : Nat) :
    R.Le (R.ofQ (mq 4)) (w + ofR (R.ofQ (invSucc M))).re :=
  R.le_of_eqv_of_le (R.eqv_symm (R.add_zero0 _)) (R.add_le_add h4 (R.ofQ_le (invSucc_nonneg M)))

/-- `Re (w + w) ≥ 8`. -/
theorem far4_double {w : Cx} (h4 : R.Le (R.ofQ (mq 4)) w.re) : R.Le (R.ofQ (mq 8)) (w + w).re :=
  R.le_of_eqv_of_le (RE.eqv [] (e1 := .const (mq 8)) (e2 := .add (.const (mq 4)) (.const (mq 4)))
    fun _ => by simp only [RE.ev]; unfold Q.Eqv; decide) (R.add_le_add h4 h4)

/-- **`Xi w` is apart from `0` for `Re w ≥ 4`** (as data): every factor of the product formula is. -/
def xi_far_apart {w : Cx} (h4 : R.Le (R.ofQ (mq 4)) w.re) : Apart0 (Xi w) :=
  have hw : FD 0 (R.bound w.re + R.bound w.im) 0 w := far4_FD h4 (norm_le_bd w)
  have a2 : Apart0 (ofR (R.ofQ 2)) := apart_of_re (d := 0) (R.ofQ_le (by decide))
  (far_apart_mul (far_apart_mul a2 (far_apart_mul ⟨0, FD_apart0 hw⟩ ⟨0, hw.2.2⟩))
    (far_apart_mul (far_apart_mul (apart_exp (norm_le_bd _)) (gaJ (FD_gd hw).1 (FD_gd hw).2))
      (aZ_far8 (FD_cdom hw) (far4_double h4)))).congr (eqv_symm (Xi_strip hw))

/-! ## Real parts -/

/-- `Re (1/p) ≥ 0` when `Re p ≥ 0`. -/
theorem far_inv_re_nonneg {p : Cx} (a : Apart0 p) (h : R.Le (R.ofQ 0) p.re) : R.Le (R.ofQ 0) (inv p a).re := by
  show R.Le (R.ofQ 0) (p.re * R.inv (normSq p) (normSqPB a))
  exact R.mul_nonneg h (R.inv_nonneg _ _)

theorem far_div_conj_alg (d e x y I N : R) (hI : R.Eqv (N * I) (R.ofQ 1)) :
    R.Eqv ((d * (x * I) + -(e * -(y * I))) * N) (d * x + -(e * -y)) :=
  R.eqv_trans (RE.eqv [d, e, x, y, I, N]
      (e1 := .mul (.add (.mul (.var 0) (.mul (.var 2) (.var 4)))
        (.neg (.mul (.var 1) (.neg (.mul (.var 3) (.var 4)))))) (.var 5))
      (e2 := .mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.neg (.var 3))))) (.mul (.var 5) (.var 4)))
      fun v => by qring)
    (R.eqv_trans (R.mul_respects (R.eqv_refl _) hI)
      (RE.eqv [d * x + -(e * -y)] (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0) fun v => by qringc))

/-- **`Re (D/X) · |X|² = Re (D · conj X)`.** -/
theorem far_div_conj (D X : Cx) (a : Apart0 X) : R.Eqv ((D * inv X a).re * normSq X) (D * conj X).re :=
  far_div_conj_alg D.re D.im X.re X.im _ (normSq X) (R.mul_inv (normSq X) (normSqPB a))

/-! ## The logarithmic derivative for `Re w ≥ 4` -/

/-- **`Re (Xid w / Xi w) ≥ 1/10` for `Re w ≥ 4`**, at every height. -/
theorem xi_far_logd {w : Cx} (h4 : R.Le (R.ofQ (mq 4)) w.re) (aX : Apart0 (Xi w)) :
    R.Le (R.ofQ (invSucc 9)) (Xid w * inv (Xi w) aX).re := by
  have hw : FD 0 (R.bound w.re + R.bound w.im + 1) 0 w :=
    far4_FD h4 (R.le_mq_up (norm_le_bd w) (Nat.le_succ _))
  have hsh : ∀ M, 0 ≤ M → FD 0 (R.bound w.re + R.bound w.im + 1) 0 (w + ofR (R.ofQ (invSucc M))) :=
    fun M _ => far4_FD (far4_shift_re h4 M) (norm_shift_le (norm_le_bd w) M)
  have a0 : Apart0 w := ⟨0, FD_apart0 hw⟩
  have a1 : Apart0 (w + -hf) := ⟨0, hw.2.2⟩
  have aE : Apart0 (exp (-(w * ofR R.lpi))) := apart_exp (norm_le_bd _)
  have h8 : R.Le (R.ofQ (mq 8)) (w + w).re := far4_double h4
  have E := xi_logd hw hsh aX a0 a1 aE (gaJ (FD_gd hw).1 (FD_gd hw).2) (aZ_far8 (FD_cdom hw) h8)
  have hP := psi_re_far4 (FD_gd hw).1 (FD_gd hw).2 (gaJ (FD_gd hw).1 (FD_gd hw).2) h4
  have hZ := R.neg_le_of_abs_le (zeta_logd_far8 (FD_cdom hw) h8 (aZ_far8 (FD_cdom hw) h8))
  have hI0 : R.Le (R.ofQ 0) (inv w a0).re := far_inv_re_nonneg a0 (R.le_trans (R.ofQ_le (by decide)) h4)
  have hI1 : R.Le (R.ofQ 0) (inv (w + -hf) a1).re :=
    far_inv_re_nonneg a1 (R.le_trans (R.ofQ_le (by decide)) (far4_half_re h4))
  have hL : R.Le (R.ofQ (-lpiS)) (-(ofR (R.ofQ 1) * ofR R.lpi)).re :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (-lpiS)) (e2 := .neg (.const lpiS)) fun _ => Q.eqv_refl _))
      (R.le_trans (R.neg_le_neg lpi_le_S) (R.le_of_eqv (RE.eqv [R.lpi] (e1 := .neg (.var 0))
        (e2 := .neg (.add (.mul (.const 1) (.var 0)) (.neg (.mul (.const 0) (.const 0))))) fun v => by qringc)))
  generalize zetaCD 0 (R.bound w.re + R.bound w.im + 1 + (R.bound w.re + R.bound w.im + 1)) 0 (w + w)
    (FD_cdom hw) * inv _ (aZ_far8 (FD_cdom hw) h8) = Z at E hZ
  generalize GamD 0 (R.bound w.re + R.bound w.im + 1) w (FD_gd hw).1 (FD_gd hw).2 *
    inv _ (gaJ (FD_gd hw).1 (FD_gd hw).2) = P at E hP
  have hZ2 : R.Le (R.ofQ (-far8Z) * R.ofQ 2) (Z * ofR (R.ofQ 2)).re :=
    R.le_trans (R.mul_le_mul_nonneg hZ (R.ofQ_le (by decide))) (R.le_of_eqv (RE.eqv [Z.re, Z.im, R.ofQ 2]
      (e1 := .mul (.var 0) (.var 2)) (e2 := .add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.const 0))))
      fun v => by qringc))
  refine R.le_trans ?_ (R.le_of_eqv (R.eqv_symm E.1))
  have hsum : R.Le ((R.ofQ 0 + R.ofQ 0) + ((R.ofQ (-lpiS) + R.ofQ ⟨1254, 1000, by decide⟩) + R.ofQ (-far8Z) * R.ofQ 2))
      ((inv w a0).re + (inv (w + -hf) a1).re + (((-(ofR (R.ofQ 1) * ofR R.lpi)).re + P.re)
        + (Z * ofR (R.ofQ 2)).re)) :=
    R.add_le_add (R.add_le_add hI0 hI1) (R.add_le_add (R.add_le_add hL hP) hZ2)
  refine R.le_trans (RE.le [] (e1 := .const (invSucc 9)) (e2 := .add (.add (.const 0) (.const 0))
    (.add (.add (.const (-lpiS)) (.const ⟨1254, 1000, by decide⟩)) (.mul (.const (-far8Z)) (.const 2))))
    fun _ => by simp only [RE.ev]; decide) hsum

/-! ## The sign, with a margin -/

/-- **`(1/10)·|Xi w|² ≤ Re (Xid w · conj (Xi w))` for `Re w ≥ 4`**, at every height: `|ξ|` grows to the right,
  at rate at least `1/10`, in the half-plane `Re w ≥ 4`. -/
theorem xi_far_sign {w : Cx} (h4 : R.Le (R.ofQ (mq 4)) w.re) :
    R.Le (R.ofQ (invSucc 9) * normSq (Xi w)) (Xid w * conj (Xi w)).re :=
  R.le_of_le_of_eqv (R.mul_le_mul_nonneg (xi_far_logd h4 (xi_far_apart h4)) (normSq_nonneg _))
    (far_div_conj _ _ _)

end Cx
end TDLean.Constructive
