/-
  TDLean.Constructive.CxSpeiser12 -- **one direction of Speiser's theorem at height `≥ 12`, from the sign statement
  `Cx.XiSign`**: under the hypotheses `XiSign` and RH, `ζ′(s)` has no zero in `0 < Re s < 1/2`, `|Im s| ≥ 12`
  (consequences of RH through `XiSign`; one direction only; RH stays open).

  Coordinate `w = s/2` of `Cx.Xi`. `Cx.XiSign` (`CxMonoSDef`) is `Re (ξ′(w)·conj ξ(w)) ≥ 0` for `Re w ≥ 1/4`;
  classically it is a consequence of RH. It is a hypothesis here and is not proved in this module.

  For `0 < Re w ≤ 1/4`, `|Im w| ≥ 6`, with `ξ(w)` apart from `0`:
  `Re ξ′/ξ(w) ≤ 0` (`Cx.sp_quot_left`), and by `Cx.xi_logd`
  `ξ′/ξ(w) = 1/w + 1/(w − 1/2) + (−log π + ψ(w) + 2ζ′/ζ(2w))`, where `Re 1/w ≥ 0`, `Re 1/(w − 1/2) ≥ −1/72`,
  `log π ≤ 1.145` and `Re ψ(w) ≥ 1.64 − 1/3` (`Cx.psi_re_strip`, `Cx.psiRe6`).

  * `Cx.sp_fd`: the domain (`w` and its real shifts lie in `FD j S' 0`).
  * **`Cx.sp_zeta_logd_neg`** (`Cx.sp_zeta_logd_negD` on a domain `FD`): under `XiSign`,
    `2 Re ζ′/ζ(2w) ≤ −7/50` for `0 < Re w ≤ 1/4`, `|Im w| ≥ 6`, wherever `ξ(w)` is apart from `0`.
  * **`Cx.sp_zetaD_nozero`** (`Cx.sp_zetaD_nozeroD`): there, `ζ′(2w) = 0` is impossible; `Cx.sp_zetaD_apart`
    (`Cx.sp_zetaD_apartD`): `ζ′(2w)` is apart from `0`, with a bound computed from the bound of `ζ(2w)`.
  * `Cx.sp_xi_apart_left`: under RH, `ξ(w)` is apart from `0` for `Re w ≤ 1/4 − 1/(2d+2)` (the symmetry
    `ξ(1/2 − w) = ξ(w)` and the lower bound `Cx.xi_low_RHE`).
  * **`Cx.speiser12_of_sign`** (`Cx.speiser12_apart_of_sign` for the apartness): under `XiSign` and RH, `ζ′(2w) = 0`
    is impossible for `1/(j+1) ≤ Re w ≤ 1/4 − 1/(2d+2)`, `|Im w| ≥ 6`; that is, `ζ′(s) ≠ 0` for
    `2/(j+1) ≤ Re s ≤ 1/2 − 1/(d+1)`, `|Im s| ≥ 12`.

  Scope: these are statements under hypotheses (`XiSign`, and RH for the lower bound of `|ξ|`). They are one
  direction of Speiser's theorem, at height `≥ 12` only; the converse (no zero of `ζ′` in the left half of the strip
  implies RH) is not proved, and neither hypothesis is proved here. RH is open; nothing here is progress on RH.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxSpeiserLeft
import TDLean.Constructive.CxXiGrowRH

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

/-- `(a + b) + (c + d)` of rationals, as a sum of reals. -/
theorem R.sp_const4 (a b c d : Q) :
    R.Eqv (R.ofQ ((a + b) + (c + d))) ((R.ofQ a + R.ofQ b) + (R.ofQ c + R.ofQ d)) :=
  RE.eqv [] (e1 := .const ((a + b) + (c + d))) (e2 := .add (.add (.const a) (.const b)) (.add (.const c) (.const d)))
    fun _ => Q.eqv_refl _

/-- `c/(m+1) ≤ N` from `c ≤ N·(m+1)`. -/
theorem R.sp_div_low {N : R} {c : Q} {m : Nat} (h : R.Le (R.ofQ c) (N * R.ofQ (mq (m + 1)))) :
    R.Le (R.ofQ (c * invSucc m)) N :=
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (c * invSucc m)) (e2 := .mul (.const (invSucc m)) (.const c))
      fun v => by qrpr))
    (R.le_trans (R.mul_le_mul_ofQ (invSucc_nonneg m) h) (R.le_of_eqv (RE.eqv [N]
      (e1 := .mul (.const (invSucc m)) (.mul (.var 0) (.const (mq (m + 1))))) (e2 := .var 0) fun v => by qrpr)))

namespace Cx

/-! ## The domain -/

/-- For `Re w ≥ 1/(j+1)`, `‖w‖ ≤ S`, `|Im w| ≥ 6`: `w` and its real shifts by `1/(M+1)` lie in `FD j S' 0`
  (`S' ≥ S + 2`). -/
theorem sp_fd {j S S' : Nat} {w : Cx} (h1 : R.Le (R.ofQ (invSucc j)) w.re) (hS : R.Le (norm w) (R.ofQ (mq S)))
    (hS' : S + 2 ≤ S') (hy : R.Le (R.ofQ (mq (5 + 1))) (R.abs w.im)) :
    FD j S' 0 w ∧ ∀ M : Nat, FD j S' 0 (w + ofR (R.ofQ (invSucc M))) := by
  have h3 : R.Le (R.ofQ (invSucc 0)) (R.abs w.im) := R.le_trans (R.ofQ_le (by decide)) hy
  exact ⟨fd_far h1 (R.le_mq_up hS (Nat.le_trans (Nat.le_add_right S 2) hS')) h3
      (R.abs_respects (RE.eqv [w.im] (e1 := .var 0) (e2 := .add (.var 0) (.neg (.const 0))) fun v => by qr2)),
    fun M => fd_far (R.le_trans h1 (le_add_q _ (invSucc_nonneg M)))
      (R.le_mq_up (bd_add hS (norm_ofR_invSucc_le M)) (Nat.le_trans (Nat.le_succ _) hS')) h3
      (R.abs_respects (RE.eqv [w.im] (e1 := .var 0) (e2 := .add (.add (.var 0) (.const 0)) (.neg (.const 0)))
        fun v => by qr2))⟩

/-! ## The logarithmic derivative of `ζ` left of the line -/

/-- The margin `7/50`: `Re (1/w + 1/(w − 1/2) − log π + ψ(w)) ≥ 0 − 1/72 − 1.145 + (1.64 − 1/3) ≥ 7/50`. -/
abbrev spQ : Q := ⟨7, 50, by decide⟩

/-- **`2 Re ζ′/ζ(2w) ≤ −7/50` left of the line, on a domain `FD`**: under `XiSign`, for `w ∈ FD j S 0` (with its
  real shifts), `Re w ≤ 1/4`, `|Im w| ≥ 6`, wherever `ξ(w)` is apart from `0`. -/
theorem sp_zeta_logd_negD (hSg : XiSign) {j S : Nat} {w : Cx} (hw : FD j S 0 w)
    (hsh : ∀ M : Nat, FD j S 0 (w + ofR (R.ofQ (invSucc M)))) (hx : R.Le w.re (R.ofQ (invSucc 3)))
    (hy : R.Le (R.ofQ (mq (5 + 1))) (R.abs w.im)) (aX : Apart0 (Xi w)) :
    R.Le ((zetaCD j (S + S) 0 (w + w) (FD_cdom hw) * inv _ (aZ_of_xi hw aX) * ofR (R.ofQ 2)).re)
      (R.ofQ (-spQ)) := by
  have h0 : R.Le (R.ofQ 0) w.re := R.le_trans (R.ofQ_le (invSucc_nonneg j)) hw.1
  have a0 : Apart0 w := ⟨j, FD_apart0 hw⟩
  have a1 : Apart0 (w + -hf) := ⟨0, hw.2.2⟩
  have E := xi_logd hw (M0 := 0) (fun M _ => hsh M) aX a0 a1 (apart_exp (norm_le_bd _))
    (gaJ (FD_gd hw).1 (FD_gd hw).2) (aZ_of_xi hw aX)
  have hQ : R.Le (Xid w * inv (Xi w) aX).re (R.ofQ 0) := sp_quot_left hSg hx aX
  have hI0 : R.Le (R.ofQ 0) (inv w a0).re := far_inv_re_nonneg a0 h0
  have hI1 : R.Le (R.ofQ (-invSucc 71)) (inv (w + -hf) a1).re := sp_pole_re a1 h0 hy
  have hL : R.Le (R.ofQ (-lpiS)) (-(ofR (R.ofQ 1) * ofR R.lpi)).re :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (-lpiS)) (e2 := .neg (.const lpiS)) fun _ => Q.eqv_refl _))
      (R.le_trans (R.neg_le_neg lpi_le_S) (R.le_of_eqv (RE.eqv [R.lpi] (e1 := .neg (.var 0))
        (e2 := .neg (.add (.mul (.const 1) (.var 0)) (.neg (.mul (.const 0) (.const 0))))) fun v => by qringc)))
  have hP : R.Le (R.ofQ (⟨164, 100, by decide⟩ + -(mq 2 * invSucc 5)))
      (GamD j S w (FD_gd hw).1 (FD_gd hw).2 * inv _ (gaJ (FD_gd hw).1 (FD_gd hw).2)).re :=
    psi_re_strip psiRe6 (FD_gd hw).1 (FD_gd hw).2 (gaJ (FD_gd hw).1 (FD_gd hw).2)
      (R.le_trans hx (R.ofQ_le (by decide))) hy
  generalize zetaCD j (S + S) 0 (w + w) (FD_cdom hw) * inv _ (aZ_of_xi hw aX) = Z at E ⊢
  generalize GamD j S w (FD_gd hw).1 (FD_gd hw).2 * inv _ (gaJ (FD_gd hw).1 (FD_gd hw).2) = P at E hP
  have hE : R.Le ((inv w a0).re + (inv (w + -hf) a1).re +
      ((-(ofR (R.ofQ 1) * ofR R.lpi)).re + P.re + (Z * ofR (R.ofQ 2)).re)) (R.ofQ 0) :=
    R.le_of_eqv_of_le (R.eqv_symm E.1) hQ
  have hsum := R.le_trans
    (R.le_of_eqv (R.sp_const4 0 (-invSucc 71) (-lpiS) (⟨164, 100, by decide⟩ + -(mq 2 * invSucc 5))))
    (R.add_le_add (R.add_le_add hI0 hI1) (R.add_le_add hL hP))
  exact R.le_trans (R.sp_isolate hE hsum) (R.ofQ_le (by decide +kernel))

/-- **`2 Re ζ′/ζ(2w) ≤ −7/50` left of the line** (`s = 2w`: `0 < Re s ≤ 1/2`, `|Im s| ≥ 12`): under `XiSign`, for
  `1/(j+1) ≤ Re w ≤ 1/4`, `|Im w| ≥ 6`, wherever `ξ(w)` is apart from `0`. -/
theorem sp_zeta_logd_neg (hSg : XiSign) {j S S' : Nat} {w : Cx} (h1 : R.Le (R.ofQ (invSucc j)) w.re)
    (hx : R.Le w.re (R.ofQ (invSucc 3))) (hS : R.Le (norm w) (R.ofQ (mq S))) (hS' : S + 2 ≤ S')
    (hy : R.Le (R.ofQ (mq (5 + 1))) (R.abs w.im)) (aX : Apart0 (Xi w)) :
    R.Le ((zetaCD j (S' + S') 0 (w + w) (FD_cdom (sp_fd h1 hS hS' hy).1) *
        inv _ (aZ_of_xi (sp_fd h1 hS hS' hy).1 aX) * ofR (R.ofQ 2)).re) (R.ofQ (-spQ)) :=
  sp_zeta_logd_negD hSg (sp_fd h1 hS hS' hy).1 (sp_fd h1 hS hS' hy).2 hx hy aX

/-! ## `ζ′` has no zero there -/

theorem sp_zero_alg (a b : Cx) : Eqv (ofR (R.ofQ 0) * a * b) (ofR (R.ofQ 0)) :=
  CE.eqv [a, b] (e1 := .mul (.mul (.const 0) (.var 0)) (.var 1)) (e2 := .const 0)
    (fun v => by cering) (fun v => by cering)

/-- **`ζ′(2w) = 0` is impossible left of the line, on a domain `FD`** (under `XiSign`, `ξ(w)` apart from `0`). -/
theorem sp_zetaD_nozeroD (hSg : XiSign) {j S : Nat} {w : Cx} (hw : FD j S 0 w)
    (hsh : ∀ M : Nat, FD j S 0 (w + ofR (R.ofQ (invSucc M)))) (hx : R.Le w.re (R.ofQ (invSucc 3)))
    (hy : R.Le (R.ofQ (mq (5 + 1))) (R.abs w.im)) (aX : Apart0 (Xi w)) :
    Eqv (zetaCD j (S + S) 0 (w + w) (FD_cdom hw)) (ofR (R.ofQ 0)) → False := by
  intro e
  have h := sp_zeta_logd_negD hSg hw hsh hx hy aX
  have e2 : Eqv (zetaCD j (S + S) 0 (w + w) (FD_cdom hw) * inv _ (aZ_of_xi hw aX) * ofR (R.ofQ 2))
      (ofR (R.ofQ 0)) :=
    eqv_trans (mul_respects (mul_respects e (eqv_refl _)) (eqv_refl _)) (sp_zero_alg _ _)
  exact absurd (R.ofQ_le_reflect (R.le_of_eqv_of_le (R.eqv_symm e2.1) h)) (by decide)

/-- **`ζ′(2w) = 0` is impossible left of the line** (`s = 2w`: `0 < Re s ≤ 1/2`, `|Im s| ≥ 12`): under `XiSign`,
  for `1/(j+1) ≤ Re w ≤ 1/4`, `|Im w| ≥ 6`, wherever `ξ(w)` is apart from `0`. -/
theorem sp_zetaD_nozero (hSg : XiSign) {j S S' : Nat} {w : Cx} (h1 : R.Le (R.ofQ (invSucc j)) w.re)
    (hx : R.Le w.re (R.ofQ (invSucc 3))) (hS : R.Le (norm w) (R.ofQ (mq S))) (hS' : S + 2 ≤ S')
    (hy : R.Le (R.ofQ (mq (5 + 1))) (R.abs w.im)) (aX : Apart0 (Xi w)) :
    Eqv (zetaCD j (S' + S') 0 (w + w) (FD_cdom (sp_fd h1 hS hS' hy).1)) (ofR (R.ofQ 0)) → False :=
  sp_zetaD_nozeroD hSg (sp_fd h1 hS hS' hy).1 (sp_fd h1 hS hS' hy).2 hx hy aX

/-! ## `ζ′` is apart from `0` there -/

/-- `1/(29(K+1)+1) ≤ (7/100)/(2K+2)`. -/
theorem sp_apart_num (K : Nat) : Q.Le (invSucc (29 * (K + 1))) (⟨7, 100, by decide⟩ * invSucc (2 * K + 1)) := by
  unfold Q.Le invSucc; simp only [mul_num, mul_den]; push_cast; omega

/-- `‖D‖ ≥ 1/(29(K+1)+1)` from `Re (D·(1/Z)·2) ≤ −7/50`, where `‖Z‖ ≥ 1/(K+1)`. -/
theorem sp_apart_bd {D Z : Cx} (a : Apart0 Z) (h : R.Le (D * inv Z a * ofR (R.ofQ 2)).re (R.ofQ (-spQ))) :
    R.Le (R.ofQ (invSucc (29 * (a.k + 1)))) (norm D) := by
  have h1 : R.Le (R.ofQ ⟨7, 100, by decide⟩) (-(D * inv Z a).re) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const ⟨7, 100, by decide⟩)
        (e2 := .mul (.const (invSucc 1)) (.neg (.const (-spQ)))) fun v => by simp only [RE.ev]; decide))
      (R.le_trans (R.mul_le_mul_ofQ (invSucc_nonneg 1) (R.neg_le_neg h))
        (R.le_of_eqv (RE.eqv [(D * inv Z a).re, (D * inv Z a).im]
          (e1 := .mul (.const (invSucc 1))
            (.neg (.add (.mul (.var 0) (.const 2)) (.neg (.mul (.var 1) (.const 0))))))
          (e2 := .neg (.var 0)) fun v => by qrpr)))
  have h2 : R.Le (-(D * inv Z a).re) (norm (D * inv Z a)) :=
    R.le_trans (R.neg_le_abs _) (abs_re_le (D * inv Z a))
  have h3 : R.Le (norm (D * inv Z a)) (norm D * R.ofQ (mq (2 * a.k + 1 + 1))) :=
    R.le_trans (norm_mul_le D (inv Z a)) (R.mul_le_mul_left' (norm_nonneg D)
      (R.le_trans (inv_bdK a rfl) (mq_cast_le (Nat.le_of_eq (by omega)))))
  exact R.le_trans (R.ofQ_le (sp_apart_num a.k)) (R.sp_div_low (R.le_trans h1 (R.le_trans h2 h3)))

/-- **`ζ′(2w)` is apart from `0` left of the line, on a domain `FD`** (under `XiSign`, `ξ(w)` apart from `0`):
  `‖ζ′(2w)‖ ≥ 1/(29(K+1)+1)`, where `‖ζ(2w)‖ ≥ 1/(K+1)` is the bound of `aZ_of_xi`. -/
def sp_zetaD_apartD (hSg : XiSign) {j S : Nat} {w : Cx} (hw : FD j S 0 w)
    (hsh : ∀ M : Nat, FD j S 0 (w + ofR (R.ofQ (invSucc M)))) (hx : R.Le w.re (R.ofQ (invSucc 3)))
    (hy : R.Le (R.ofQ (mq (5 + 1))) (R.abs w.im)) (aX : Apart0 (Xi w)) :
    Apart0 (zetaCD j (S + S) 0 (w + w) (FD_cdom hw)) :=
  ⟨29 * ((aZ_of_xi hw aX).k + 1), sp_apart_bd (aZ_of_xi hw aX) (sp_zeta_logd_negD hSg hw hsh hx hy aX)⟩

/-- **`ζ′(2w)` is apart from `0` left of the line** (`s = 2w`: `0 < Re s ≤ 1/2`, `|Im s| ≥ 12`): under `XiSign`,
  for `1/(j+1) ≤ Re w ≤ 1/4`, `|Im w| ≥ 6`, wherever `ξ(w)` is apart from `0`. -/
def sp_zetaD_apart (hSg : XiSign) {j S S' : Nat} {w : Cx} (h1 : R.Le (R.ofQ (invSucc j)) w.re)
    (hx : R.Le w.re (R.ofQ (invSucc 3))) (hS : R.Le (norm w) (R.ofQ (mq S))) (hS' : S + 2 ≤ S')
    (hy : R.Le (R.ofQ (mq (5 + 1))) (R.abs w.im)) (aX : Apart0 (Xi w)) :
    Apart0 (zetaCD j (S' + S') 0 (w + w) (FD_cdom (sp_fd h1 hS hS' hy).1)) :=
  sp_zetaD_apartD hSg (sp_fd h1 hS hS' hy).1 (sp_fd h1 hS hS' hy).2 hx hy aX

/-! ## Under RH, `ξ` is apart from `0` left of the line -/

/-- `|z|² ≥ 1/(E+1)` from `1 ≤ e^B·|z|²`, with `E = eB B ≥ e^B`. -/
theorem sp_normSq_low {B : Nat} {N : R} (hN : R.Le (R.ofQ 0) N)
    (h : R.Le (R.ofQ 1) (R.exp (R.ofQ (mq B)) * N)) : R.Le (R.ofQ (invSucc (eB B))) N := by
  have h1 : R.Le (R.ofQ 1) (R.ofQ (mq (eB B + 1)) * N) :=
    R.le_trans h (R.mul_le_mul_nonneg (R.le_trans (exp_le_eB B) (mq_cast_le (Nat.le_succ _))) hN)
  generalize eB B = n at h1 ⊢
  have h2 : R.Le (R.ofQ (invSucc n) * R.ofQ 1) (R.ofQ (invSucc n) * (R.ofQ (mq (n + 1)) * N)) :=
    R.mul_le_mul_ofQ (invSucc_nonneg n) h1
  exact R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc n))
      (e2 := .mul (.const (invSucc n)) (.const 1)) fun v => by qrpr))
    (R.le_trans h2 (R.le_of_eqv (RE.eqv [N]
      (e1 := .mul (.const (invSucc n)) (.mul (.const (mq (n + 1))) (.var 0))) (e2 := .var 0) fun v => by qrpr)))

/-- `1/4 + 1/(2d+2) ≤ Re (1/2 − w)` for `Re w ≤ 1/4 − 1/(2d+2)`. -/
theorem sp_refl_left {d : Nat} {w : Cx} (hre : R.Le w.re (R.ofQ (invSucc 3 + -invSucc (2 * d + 1)))) :
    R.Le (R.ofQ (invSucc 3 + invSucc (2 * d + 1))) (hf + -w).re :=
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc 3 + invSucc (2 * d + 1)))
    (e2 := .add (.const (invSucc 1)) (.neg (.const (invSucc 3 + -invSucc (2 * d + 1))))) fun v => by qrpr))
    (R.add_le_add (R.le_refl _) (R.neg_le_neg hre))

/-- `Re (1/2 − w) ≤ X + 1` for `Re w ≥ −X`. -/
theorem sp_refl_up {X : Nat} {w : Cx} (hX : R.Le (R.ofQ (-mq X)) w.re) :
    R.Le (hf + -w).re (R.ofQ (mq (X + 1))) :=
  R.le_trans (R.add_le_add (R.ofQ_le (show Q.Le (invSucc 1) 1 by decide)) (R.neg_le_neg hX))
    (R.le_of_eqv (RE.eqv [] (e1 := .add (.const 1) (.neg (.const (-mq X)))) (e2 := .const (mq (X + 1)))
      fun v => by qrpr))

/-- `|Im (1/2 − w)| = |Im w|`. -/
theorem sp_refl_im {k : Nat} {w : Cx} (hk : R.Le (R.abs w.im) (R.ofQ (mq k))) :
    R.Le (R.abs (hf + -w).im) (R.ofQ (mq k)) :=
  R.le_of_eqv_of_le (R.eqv_trans (R.abs_respects (RE.eqv [w.im] (e1 := .add (.const 0) (.neg (.var 0)))
    (e2 := .neg (.var 0)) fun v => by qr2)) (R.abs_neg_eqv w.im)) hk

/-- **Under RH, `ξ(w)` is apart from `0` left of the line**: for `−X ≤ Re w ≤ 1/4 − 1/(2d+2)`, `|Im w| ≤ k`, by
  the symmetry `ξ(1/2 − w) = ξ(w)` and the lower bound `Cx.xi_low_RHE`. A consequence of RH. -/
def sp_xi_apart_left (hRH : RiemannHypothesis) (d : Nat) {X k : Nat} {w : Cx}
    (hre : R.Le w.re (R.ofQ (invSucc 3 + -invSucc (2 * d + 1)))) (hX : R.Le (R.ofQ (-mq X)) w.re)
    (hk : R.Le (R.abs w.im) (R.ofQ (mq k))) : Apart0 (Xi w) :=
  (apart_of_normSq (sp_normSq_low (normSq_nonneg' _)
    (xi_low_RHE hRH d (sp_refl_left hre) (sp_refl_up hX) (sp_refl_im hk)))).congr (Xi_symm w)

/-! ## One direction of Speiser's theorem at height `≥ 12` -/

theorem sp_margin_le (d : Nat) : Q.Le (invSucc 3 + -invSucc (2 * d + 1)) (invSucc 3) := by
  unfold Q.Le invSucc; simp only [add_num, add_den, neg_num, neg_den]; push_cast; omega

/-- **One direction of Speiser's theorem at height `≥ 12`, from `XiSign`**: under `XiSign` and RH, `ζ′(2w) = 0` is
  impossible for `1/(j+1) ≤ Re w ≤ 1/4 − 1/(2d+2)`, `|Im w| ≥ 6` (`s = 2w`: `2/(j+1) ≤ Re s ≤ 1/2 − 1/(d+1)`,
  `|Im s| ≥ 12`). A consequence of RH through `XiSign`; no converse is claimed. -/
theorem speiser12_of_sign (hSg : XiSign) (hRH : RiemannHypothesis) (d : Nat) {j S S' : Nat} {w : Cx}
    (h1 : R.Le (R.ofQ (invSucc j)) w.re) (hre : R.Le w.re (R.ofQ (invSucc 3 + -invSucc (2 * d + 1))))
    (hS : R.Le (norm w) (R.ofQ (mq S))) (hS' : S + 2 ≤ S') (hy : R.Le (R.ofQ (mq (5 + 1))) (R.abs w.im)) :
    Eqv (zetaCD j (S' + S') 0 (w + w) (FD_cdom (sp_fd h1 hS hS' hy).1)) (ofR (R.ofQ 0)) → False :=
  sp_zetaD_nozero hSg h1 (R.le_trans hre (R.ofQ_le (sp_margin_le d))) hS hS' hy
    (sp_xi_apart_left hRH d (X := 0) hre
      (R.le_trans (R.ofQ_le (by decide)) (R.le_trans (R.ofQ_le (invSucc_nonneg j)) h1))
      (R.le_trans (abs_im_le w) hS))

/-- **The same with apartness**: under `XiSign` and RH, `ζ′(2w)` is apart from `0` for
  `1/(j+1) ≤ Re w ≤ 1/4 − 1/(2d+2)`, `|Im w| ≥ 6`, with a bound computed from the hypotheses. A consequence of RH
  through `XiSign`; no converse is claimed. -/
def speiser12_apart_of_sign (hSg : XiSign) (hRH : RiemannHypothesis) (d : Nat) {j S S' : Nat} {w : Cx}
    (h1 : R.Le (R.ofQ (invSucc j)) w.re) (hre : R.Le w.re (R.ofQ (invSucc 3 + -invSucc (2 * d + 1))))
    (hS : R.Le (norm w) (R.ofQ (mq S))) (hS' : S + 2 ≤ S') (hy : R.Le (R.ofQ (mq (5 + 1))) (R.abs w.im)) :
    Apart0 (zetaCD j (S' + S') 0 (w + w) (FD_cdom (sp_fd h1 hS hS' hy).1)) :=
  sp_zetaD_apart hSg h1 (R.le_trans hre (R.ofQ_le (sp_margin_le d))) hS hS' hy
    (sp_xi_apart_left hRH d (X := 0) hre
      (R.le_trans (R.ofQ_le (by decide)) (R.le_trans (R.ofQ_le (invSucc_nonneg j)) h1))
      (R.le_trans (abs_im_le w) hS))

end Cx

end TDLean.Constructive
