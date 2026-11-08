/-
  TDLean.PureReal.CZetaRight308 -- **H190: `ζ` on the far right and the right side of the contour, with no axioms at
  all** (the parts of `TDLean.Constructive.CxZetaRight` the height-308 chain uses).

  For `Re s = σ ≥ 2`, `n1 (ζ(s) − 1) ≤ 2·2^{2−σ}` (`C.zeta_near_exp`: `(n+2)^{−σ} ≤ (n+2)^{−2} 2^{−(σ−2)}` and the
  telescoping sum of `1/((n+1)(n+2))`), so `n1 (ζ(s) − 1) ≤ 1/2` for `Re s ≥ σ₀ = 4` (`C.zeta_near_one`); then `ζ`
  lies in the log domain `LD 1 2` (`C.near_one_LD`, `C.zetaC_near`). Folding `log ζ(2w)` into the continuous logarithm
  of `C.log_ratio_K` against the constant path `1`, **the right side of the contour is `∫ ξ'/ξ = ΔL + Δ log ζ`** with
  no derivative of `ζ` (`C.xi_rgt_far`), and `|Im Δ log ζ| ≤ π` (`C.zlogR_im_bd`).

  Guards: `TDLean/Audit/PureRealWave230.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CRightRegion308
import TDLean.PureReal.CZetaLine308
import TDLean.PureReal.CLogRatio308

set_option Elab.async false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

def zt_algL : CE := .add (.add (.var 0) (.var 2)) (.neg (.var 1))
def zt_algR : CE := .add (.add (.var 0) (.neg (.var 1))) (.var 2)

theorem zt_alg (A f0 fN : C) : Eqv ((A + fN) + -f0) ((A + -f0) + fN) := by
  have e : Eqv (zt_algL.toC [A, f0, fN]) (zt_algR.toC [A, f0, fN]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def zn_alg0L : CE := .add (.var 0) (.neg (.var 2))
def zn_alg0R : CE := .add (.add (.var 0) (.neg (.var 1))) (.add (.var 1) (.neg (.var 2)))

theorem zn_alg0 (Z S f0 : C) : Eqv (Z + -f0) ((Z + -S) + (S + -f0)) := by
  have e : Eqv (zn_alg0L.toC [Z, S, f0]) (zn_alg0R.toC [Z, S, f0]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

theorem zn_alg (Z S f0 : C) (h : Eqv f0 (ofR (R.ofQ 1))) : Eqv (Z + -ofR (R.ofQ 1)) ((Z + -S) + (S + -f0)) :=
  eqv_trans (add_respects (eqv_refl _) (neg_respects (eqv_symm h))) (zn_alg0 Z S f0)

theorem rpow_splitR (a b : R) (n : Nat) : R.Eqv (R.rpowNeg (a + b) n) (R.rpowNeg a n * R.rpowNeg b n) :=
  R.eqv_trans (R.exp_respects (RE.eqv [a, b, R.lnat n]
    (e1 := .neg (.mul (.add (.var 0) (.var 1)) (.var 2)))
    (e2 := .add (.neg (.mul (.var 0) (.var 2))) (.neg (.mul (.var 1) (.var 2)))) fun v => by
      show Q.Eqv (-((v 0 + v 1) * v 2)) (-(v 0 * v 2) + -(v 1 * v 2))
      generalize v 0 = x; generalize v 1 = y; generalize v 2 = z; pring)) (R.exp_add _ _)

theorem inv_sq_q (n : Nat) : Q.Eqv (invSucc n * invSucc n) (invSucc (n * n + 2 * n)) := by pring

/-- **`(n+1)^{−2} = 1/((n+1)²)`.** -/
theorem rpow2_eqv (n : Nat) : R.Eqv (R.rpowNeg (R.ofQ (qn 2)) n) (R.ofQ (invSucc (n * n + 2 * n))) :=
  R.eqv_trans (R.exp_respects (RE.eqv [R.lnat n] (e1 := .neg (.mul (.const (qn 2)) (.var 0)))
    (e2 := .add (.neg (.var 0)) (.neg (.var 0))) fun v => by
      show Q.Eqv (-(qn 2 * v 0)) (-(v 0) + -(v 0))
      generalize v 0 = x; pring))
    (R.eqv_trans (R.exp_add _ _) (R.eqv_trans (R.mul_respects (R.exp_neg_lnat n) (R.exp_neg_lnat n))
      (R.eqv_trans (R.ofQ_mulE _ _) (R.ofQ_eqv (inv_sq_q n)))))

theorem rpow2_inv (n : Nat) : R.Le (R.rpowNeg (R.ofQ (qn 2)) n) (R.ofQ (invSucc (n * n + 2 * n))) :=
  R.le_of_eqv (rpow2_eqv n)

/-- The constant `2 · 2^{−(σ−2)}`. -/
abbrev zNc (σ : R) : R := R.ofQ (qn 2) * R.rpowNeg (σ + -R.ofQ (qn 2)) 1

theorem zNc_nonneg (σ : R) : R.Le (R.ofQ 0) (zNc σ) := R.mul_nonneg (R.ofQ_le (Q.ofNat_nonneg _)) (R.exp_nonneg _)

theorem inv_step_q (N : Nat) : Q.Eqv (invSucc (N + 1) * invSucc N) (invSucc (N * N + 3 * N + 1)) := by pring

/-- `(N+2)^{−2} ≤ 1/((N+1)(N+2))`. -/
theorem rpow2_step (N : Nat) : R.Le (R.rpowNeg (R.ofQ (qn 2)) (N + 1)) (R.ofQ (invSucc (N * N + 3 * N + 1))) := by
  have e : R.Eqv (R.rpowNeg (R.ofQ (qn 2)) (N + 1)) (R.ofQ (invSucc (N + 1)) * R.ofQ (invSucc (N + 1))) :=
    R.eqv_trans (R.exp_respects (RE.eqv [R.lnat (N + 1)] (e1 := .neg (.mul (.const (qn 2)) (.var 0)))
      (e2 := .add (.neg (.var 0)) (.neg (.var 0))) fun v => by
        show Q.Eqv (-(qn 2 * v 0)) (-(v 0) + -(v 0))
        generalize v 0 = x; pring))
      (R.eqv_trans (R.exp_add _ _) (R.mul_respects (R.exp_neg_lnat (N + 1)) (R.exp_neg_lnat (N + 1))))
  refine R.le_trans (R.le_of_eqv e) (R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.invSucc_nonneg _))
    (R.ofQ_le (Q.invSucc_anti (Nat.le_succ N)))) (R.le_of_eqv (R.eqv_trans (R.ofQ_mulE _ _) (R.ofQ_eqv (inv_step_q N)))))

/-- One term: `n1 ((N+2)^{−s}) ≤ 2·2^{−(σ−2)}/((N+1)(N+2))`. -/
theorem npow_near1 {s : C} (hσ : R.Le (R.ofQ (qn 2)) s.re) (N : Nat) :
    R.Le (n1 (npowN s (N + 1))) (zNc s.re * R.ofQ (invSucc (N * N + 3 * N + 1))) := by
  have h0 : R.Le (R.ofQ 0) (s.re + -R.ofQ (qn 2)) := R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0)
    (e2 := .add (.const (qn 2)) (.neg (.const (qn 2)))) fun v => by show Q.Eqv 0 (qn 2 + -qn 2); pring))
    (R.add_le_add hσ (R.le_refl _))
  have hsp : R.Eqv (R.rpowNeg s.re (N + 1))
      (R.rpowNeg (R.ofQ (qn 2)) (N + 1) * R.rpowNeg (s.re + -R.ofQ (qn 2)) (N + 1)) :=
    R.eqv_trans (R.exp_respects (R.neg_respects (R.mul_respects (RE.eqv [s.re] (e1 := .var 0)
      (e2 := .add (.const (qn 2)) (.add (.var 0) (.neg (.const (qn 2))))) fun v => by
        show Q.Eqv (v 0) (qn 2 + (v 0 + -qn 2)); generalize v 0 = x; pring) (R.eqv_refl _))))
      (rpow_splitR _ _ _)
  refine R.le_trans (n1_npowN_le s (N + 1)) (R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _))
    (R.le_trans (R.le_of_eqv hsp) (rmul_le2 (rpow2_step N) (R.rpow_mono_n h0 (Nat.le_add_left 1 N))
      (R.ofQ_le (Q.invSucc_nonneg _)) (R.exp_nonneg _)))) (R.le_of_eqv ?_))
  exact RE.eqv [R.rpowNeg (s.re + -R.ofQ (qn 2)) 1]
    (e1 := .mul (.const (qn 2)) (.mul (.const (invSucc (N * N + 3 * N + 1))) (.var 0)))
    (e2 := .mul (.mul (.const (qn 2)) (.var 0)) (.const (invSucc (N * N + 3 * N + 1)))) fun v => by
      show Q.Eqv (qn 2 * (invSucc (N * N + 3 * N + 1) * v 0)) (qn 2 * v 0 * invSucc (N * N + 3 * N + 1))
      generalize v 0 = x; generalize invSucc (N * N + 3 * N + 1) = i; pring

theorem tele_step (N : Nat) : Q.Eqv ((1 + -invSucc N) + invSucc (N * N + 3 * N + 1)) (1 + -invSucc (N + 1)) := by
  pring

/-- **The partial sums: `n1 (Σ_{n=0}^{N} (n+1)^{−s} − 1) ≤ 2·2^{−(σ−2)}(1 − 1/(N+1))`** for `Re s ≥ 2`. -/
theorem zsum_near1 {s : C} (hσ : R.Le (R.ofQ (qn 2)) s.re) (N : Nat) :
    R.Le (n1 (zsum s N + -npowN s 0)) (zNc s.re * R.ofQ (1 + -invSucc N)) := by
  induction N with
  | zero =>
    exact R.le_trans (R.le_of_eqv (n1_zero_eqv (sub_self_zero _))) (R.le_of_eqv
      (RE.eqv [zNc s.re] (e1 := .const 0) (e2 := .mul (.var 0) (.const (1 + -invSucc 0))) fun v => by
        show Q.Eqv 0 (v 0 * (1 + -invSucc 0)); generalize v 0 = x; pring))
  | succ N ih =>
    refine R.le_of_eqv_of_le (n1_respects (zt_alg _ _ _)) (R.le_trans (n1_add_le _ _)
      (R.le_trans (R.add_le_add ih (npow_near1 hσ N)) (R.le_of_eqv ?_)))
    exact RE.eqv [zNc s.re]
      (e1 := .add (.mul (.var 0) (.const (1 + -invSucc N))) (.mul (.var 0) (.const (invSucc (N * N + 3 * N + 1)))))
      (e2 := .mul (.var 0) (.const (1 + -invSucc (N + 1)))) fun v => by
        show Q.Eqv (v 0 * (1 + -invSucc N) + v 0 * invSucc (N * N + 3 * N + 1)) (v 0 * (1 + -invSucc (N + 1)))
        generalize v 0 = x; pring

/-- `X ≤ c + 1/(i+1)` for every `i`, with `c` real, gives `X ≤ c`. -/
theorem le_of_le_add_allR {X c : R} (h : ∀ i, R.Le X (c + R.ofQ (invSucc i))) : R.Le X c :=
  R.le_of_le_add_small (c := 1) fun n => R.le_trans (h n) (R.add_le_add (R.le_refl _)
    (R.ofQ_le (Q.le_of_eqv (by pring : Q.Eqv (invSucc n) (qn 1 * invSucc n)))))

theorem one_sub_le (N : Nat) : Q.Le (1 + -invSucc N) 1 := Q.sub_le_nn (Q.invSucc_nonneg N)

/-- **`n1 (ζ(s) − 1) ≤ 2·2^{2−σ}`** for `Re s = σ ≥ 2`. -/
theorem zeta_near_exp {j : Nat} {s : C} (hs : ZHalf j s) (hσ : R.Le (R.ofQ (qn 2)) s.re) :
    R.Le (n1 (zeta j s hs + -ofR (R.ofQ 1))) (zNc s.re) := by
  refine le_of_le_add_allR fun i => ?_
  have e1 := zeta_spec hs (2 * i + 1) (zμ j (2 * i + 1)) (Nat.le_refl _)
  have e2 := zsum_near1 hσ (zμ j (2 * i + 1))
  refine R.le_of_eqv_of_le (n1_respects (zn_alg (zeta j s hs) (zsum s (zμ j (2 * i + 1))) (npowN s 0) (npowN_zero s)))
    (R.le_trans (n1_add_le _ _) (R.le_trans (R.add_le_add (R.le_of_eqv_of_le (n1_sub_comm _ _) e1) e2) ?_))
  have hq : Q.Eqv (invSucc (2 * i + 1) + invSucc (2 * i + 1)) (invSucc i) := by pring
  have h1 : R.Le (zNc s.re * R.ofQ (1 + -invSucc (zμ j (2 * i + 1)))) (zNc s.re) :=
    R.le_trans (R.mul_le_mul_left (zNc_nonneg _) (R.ofQ_le (one_sub_le _))) (R.le_of_eqv (RE.eqv [zNc s.re]
      (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0) fun v => by
        show Q.Eqv (v 0 * 1) (v 0); generalize v 0 = x; pring))
  exact R.le_trans (R.add_le_add (R.le_of_eqv (R.ofQ_eqv hq)) h1) (R.le_of_eqv (RE.eqv [zNc s.re]
    (e1 := .add (.const (invSucc i)) (.var 0)) (e2 := .add (.var 0) (.const (invSucc i))) fun v => by
      show Q.Eqv (invSucc i + v 0) (v 0 + invSucc i); generalize v 0 = x; generalize invSucc i = c; pring))

/-- `2^{−x} ≤ 1/4` for `x ≥ 2`. -/
theorem rpow1_two_le {x : R} (h : R.Le (R.ofQ (qn 2)) x) : R.Le (R.rpowNeg x 1) (R.ofQ (invSucc 3)) := by
  have hl : R.Le (R.ofQ (qn 2) * R.lnat 1) (x * R.lnat 1) :=
    rmul_le2 h (R.le_refl _) (R.le_trans (R.ofQ_le (Q.ofNat_nonneg _)) h) (R.lnat_nonneg 1)
  exact R.le_trans (show R.Le (R.exp (-(x * R.lnat 1))) (R.exp (-(R.ofQ (qn 2) * R.lnat 1))) from
    R.exp_mono (R.neg_le_neg hl)) (rpow2_inv 1)

/-- **The threshold `σ₀ = 4`**, where `2·2^{2−σ} ≤ 1/2`. -/
abbrev sig0 : Nat := 4

/-- **`n1 (ζ(s) − 1) ≤ 1/2` for `Re s ≥ σ₀ = 4`.** -/
theorem zeta_near_one {s : C} (hs : ZHalf 0 s) (h : R.Le (R.ofQ (qn sig0)) s.re) :
    R.Le (n1 (zeta 0 s hs + -ofR (R.ofQ 1))) (R.ofQ (invSucc 1)) := by
  have h2 : R.Le (R.ofQ (qn 2)) s.re := R.le_trans (R.ofQ_le (by decide)) h
  have hx : R.Le (R.ofQ (qn 2)) (s.re + -R.ofQ (qn 2)) :=
    R.le_trans (R.le_of_eqv (RE.eqvQ [] (e1 := .const (qn 2)) (e2 := .add (.const (qn 4)) (.neg (.const (qn 2))))
      (by decide +kernel))) (R.add_le_add h (R.le_refl _))
  refine R.le_trans (zeta_near_exp hs h2) (R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _))
    (rpow1_two_le hx)) (R.le_of_eqv ?_))
  exact RE.eqvQ [] (e1 := .mul (.const (qn 2)) (.const (invSucc 3))) (e2 := .const (invSucc 1)) (by decide +kernel)

def dz_algL : CE := .var 0
def dz_algR : CE := .add (.ofQ 1) (.add (.var 0) (.neg (.ofQ 1)))

theorem dz_alg (z : C) : Eqv z (ofR (R.ofQ 1) + (z + -ofR (R.ofQ 1))) := by
  have e : Eqv (dz_algL.toC [z]) (dz_algR.toC [z]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

/-- Within `1/2` of `1` lies in the log domain. -/
theorem near_one_LD {z : C} (h : R.Le (n1 (z + -ofR (R.ofQ 1))) (R.ofQ (invSucc 1))) : LD 1 2 z :=
  ⟨R.le_trans (R.le_of_eqv (RE.eqvQ [] (e1 := .const (invSucc 1)) (e2 := .add (.const 1) (.neg (.const (invSucc 1))))
      (by decide +kernel))) (R.le_trans (R.add_le_add (R.le_refl _)
        (R.le_trans (R.neg_le_neg (R.le_trans (abs_re_le _) h)) (neg_abs_le _)))
        (R.le_of_eqv (RE.eqv [z.re] (e1 := .add (.const 1) (.add (.var 0) (.neg (.const 1)))) (e2 := .var 0)
          fun v => by show Q.Eqv (1 + (v 0 + -1)) (v 0); generalize v 0 = x; pring))),
   R.le_of_eqv_of_le (n1_respects (dz_alg z)) (R.le_trans (n1_add_le _ _) (R.le_trans
    (R.add_le_add (R.le_trans (R.le_of_eqv n1_ofR_one) (R.ofQ_le (by decide : Q.Le 1 1))) h)
    (R.le_trans (R.le_of_eqv R.ofQ_add) (R.ofQ_le (by decide)))))⟩

/-- `ζ_C` within `1/2` of `1` for `Re s ≥ σ₀`. -/
theorem zetaC_near {j S k : Nat} {s : C} (hC : CDom j S k s) (hs : ZHalf 0 s) (h : R.Le (R.ofQ (qn sig0)) s.re) :
    R.Le (n1 (zetaC j S s hC.1.1 hC.1.2 ⟨k, hC.2⟩ + -ofR (R.ofQ 1))) (R.ofQ (invSucc 1)) :=
  R.le_of_eqv_of_le (n1_respects (add_respects (eqv_symm (zeta_eqv_zetaC hs hC.1.1 hC.1.2 _)) (eqv_refl _)))
    (zeta_near_one hs h)

/-- The step size for `L` to move by at most `1/4`. -/
abbrev LW3 (j S e' S' : Nat) : Nat := (lgK (2 * j + 1) S + lgK e' S' + 4) * (7 + 1) + SxW j S 7

theorem lxc_q (A B : Nat) (y : Q) :
    Q.Eqv (qn A * y + qn B * (qn 1 * y) + y * qn 4) (qn (A + B + 4) * y) := by
  generalize A = a; generalize B = b; pring

/-- **`L` moves by at most `1/4` over steps of size `1/(W₀+1)`.** -/
theorem Lxi_close3 {j S e' S' : Nat} {u w w' : C} (hU : R.Le (n1 u) (R.ofQ (qn 1))) (h1 : LD (2 * j + 1) S w)
    (h1' : LD (2 * j + 1) S w') (h2 : LD e' S' (u * (w + -hf))) (h2' : LD e' S' (u * (w' + -hf)))
    (hZ : R.Le (R.ofQ (qn Z0)) (n1 w)) (hZ' : R.Le (R.ofQ (qn Z0)) (n1 w'))
    (h : R.Le (n1 (w + -w')) (R.ofQ (invSucc (LW3 j S e' S')))) :
    R.Le (n1 (Lxi u w h1 h2 hZ + -Lxi u w' h1' h2' hZ')) (R.ofQ (invSucc 3)) := by
  have ha := lg_lip h1' h1
  have hb : R.Le (n1 (lgD e' S' _ h2 + -lgD e' S' _ h2')) (R.ofQ (qn (lgK e' S')) * (R.ofQ (qn 1) * n1 (w + -w'))) :=
    R.le_trans (lg_lip h2' h2) (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) (R.le_of_eqv_of_le
      (n1_respects (eqv_trans (usub_alg _ _ _) (mul_respects (eqv_refl _) (sc_shift_alg _ _ _))))
      (R.le_trans (n1_mul_le _ _) (R.mul_le_mul_right_r hU (n1_nonneg _)))))
  have hc : R.Le (n1 (-(w * ofR R.lpi) + -(-(w' * ofR R.lpi)))) (n1 (w + -w') * R.ofQ (qn 4)) :=
    R.le_of_eqv_of_le (R.eqv_trans (n1_respects (negmul_sub_alg _ _ _)) (n1_neg _))
      (R.le_trans (n1_mul_le _ _) (R.mul_le_mul_left (n1_nonneg _) norm_lpi_le))
  have hd := Sx_close h1.1 h1'.1 hZ hZ' h1.2 h1'.2 7 (R.le_trans h (R.ofQ_le (Q.invSucc_anti (Nat.le_add_left _ _))))
  have hlin : R.Le (R.ofQ (qn (lgK (2 * j + 1) S)) * n1 (w + -w') +
      R.ofQ (qn (lgK e' S')) * (R.ofQ (qn 1) * n1 (w + -w')) + n1 (w + -w') * R.ofQ (qn 4)) (R.ofQ (invSucc 7)) := by
    refine R.le_trans (R.le_of_eqv (RE.eqv [n1 (w + -w')]
      (e1 := .add (.add (.mul (.const (qn (lgK (2 * j + 1) S))) (.var 0))
        (.mul (.const (qn (lgK e' S'))) (.mul (.const (qn 1)) (.var 0)))) (.mul (.var 0) (.const (qn 4))))
      (e2 := .mul (.const (qn (lgK (2 * j + 1) S + lgK e' S' + 4))) (.var 0)) fun v => lxc_q _ _ (v 0))) ?_
    exact small_mul (R.le_trans h (R.ofQ_le (Q.invSucc_anti (Nat.le_add_right _ _))))
  refine R.le_of_eqv_of_le (n1_respects (l4_alg _ _ _ _ _ _ _ _)) (R.le_trans (n1_add_le _ _)
    (R.le_trans (R.add_le_add (R.le_trans (n1_add_le _ _) (R.le_trans (R.add_le_add (R.le_trans (n1_add_le _ _)
      (R.add_le_add ha hb)) hc) hlin)) hd) (R.le_of_eqv (R.eqv_trans R.ofQ_add (R.ofQ_eqv (Q.invSucc_double 3))))))

/-! ### The right side of the contour -/

theorem vp_sig {x a b s : Q} (hσ : Q.Le (qn sig0) (x + x)) :
    R.Le (R.ofQ (qn sig0)) (vp x a b (R.ofQ s) + vp x a b (R.ofQ s)).re :=
  R.le_trans (R.ofQ_le hσ) (R.le_of_eqv (R.eqv_symm R.ofQ_add))

theorem vp_ZH {x a b s : Q} (hσ : Q.Le (qn sig0) (x + x)) : ZHalf 0 (vp x a b (R.ofQ s) + vp x a b (R.ofQ s)) :=
  R.le_trans (R.le_trans (R.le_of_eqv R.ofQ_add) (R.ofQ_le (by decide))) (vp_sig hσ)

theorem vp_zLD {r : Rct} {M : Nat} (hM : r.Bd M) {k : Nat} (h14 : Q.Le (invSucc 3) r.x2)
    (hk : Q.Le (invSucc k) (r.x2 + -invSucc 1)) (hσ : Q.Le (qn sig0) (r.x2 + r.x2)) {s : Q} (h1 : Q.Le r.y1 s)
    (h2 : Q.Le s r.y2) :
    LD 1 2 (zetaC (2 * 1 + 1) ((M + M) + (M + M)) (vp r.x2 r.y1 r.y2 (R.ofQ s) + vp r.x2 r.y1 r.y2 (R.ofQ s))
      (FD_cdom (vp_FD hM hM.x2 h14 hk h1 h2)).1.1 (FD_cdom (vp_FD hM hM.x2 h14 hk h1 h2)).1.2
      ⟨k, (FD_cdom (vp_FD hM hM.x2 h14 hk h1 h2)).2⟩) :=
  near_one_LD (zetaC_near (FD_cdom (vp_FD hM hM.x2 h14 hk h1 h2)) (vp_ZH hσ) (vp_sig hσ))

/-- The principal logarithm of `ζ(2w)` on the right side. -/
abbrev zlogR {r : Rct} {M : Nat} (hM : r.Bd M) {k : Nat} (h14 : Q.Le (invSucc 3) r.x2)
    (hk : Q.Le (invSucc k) (r.x2 + -invSucc 1)) (hσ : Q.Le (qn sig0) (r.x2 + r.x2)) (s : Q) (h1 : Q.Le r.y1 s)
    (h2 : Q.Le s r.y2) : C :=
  lgD 1 2 _ (vp_zLD hM h14 hk hσ h1 h2)

theorem inv_one_eqv (a : Apart0 (ofR (R.ofQ 1))) : Eqv (invA (ofR (R.ofQ 1)) a) (ofR (R.ofQ 1)) :=
  inv_unique (mul_invA _ a) one11_alg

def one_d_algL : CE := .add (.add (.ofQ 1) (.neg (.ofQ 1))) (.neg (.mul (.ofQ 0) (.var 0)))
def one_d_algR : CE := .ofQ 0

theorem one_d_alg (X : C) : Eqv (ofR (R.ofQ 1) + -ofR (R.ofQ 1) + -(ofR (R.ofQ 0) * X)) (ofR (R.ofQ 0)) := by
  have e : Eqv (one_d_algL.toC [X]) (one_d_algR.toC [X]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def zmul_algL : CE := .mul (.ofQ 0) (.var 0)
def zmul_algR : CE := .ofQ 0

theorem zmul_alg (X : C) : Eqv (ofR (R.ofQ 0) * X) (ofR (R.ofQ 0)) := by
  have e : Eqv (zmul_algL.toC [X]) (zmul_algR.toC [X]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def csub0_algL : CE := .add (.var 0) (.neg (.var 0))
def csub0_algR : CE := .ofQ 0

theorem csub0_alg (X : C) : Eqv (X + -X) (ofR (R.ofQ 0)) := by
  have e : Eqv (csub0_algL.toC [X]) (csub0_algR.toC [X]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def xz_algL : CE := .mul (.mul (.var 0) (.var 1)) (.var 2)
def xz_algR : CE := .mul (.var 0) (.mul (.var 2) (.var 1))

theorem xz_alg (X I' Z : C) : Eqv ((X * I') * Z) (X * (Z * I')) := by
  have e : Eqv (xz_algL.toC [X, I', Z]) (xz_algR.toC [X, I', Z]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def ke_algL : CE := .mul (.mul (.var 0) (.var 1)) (.var 2)
def ke_algR : CE := .mul (.var 0) (.mul (.var 1) (.var 2))

theorem ke_alg (K E F : C) : Eqv ((K * E) * F) (K * (E * F)) := by
  have e : Eqv (ke_algL.toC [K, E, F]) (ke_algR.toC [K, E, F]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def ab4_algL : CE := .add (.add (.var 0) (.var 1)) (.neg (.add (.var 2) (.var 3)))
def ab4_algR : CE := .add (.add (.var 0) (.neg (.var 2))) (.add (.var 1) (.neg (.var 3)))

theorem ab4_alg (A B C' D : C) : Eqv ((A + B) + -(C' + D)) ((A + -C') + (B + -D)) := by
  have e : Eqv (ab4_algL.toC [A, B, C', D]) (ab4_algR.toC [A, B, C', D]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def twice_algL : CE := .add (.var 1) (.var 1)
def twice_algR : CE := .add (.add (.var 0) (.var 0)) (.add (.add (.var 1) (.var 1)) (.neg (.add (.var 0) (.var 0))))

theorem twice_alg (w w' : C) : Eqv (w' + w') ((w + w) + ((w' + w') + -(w + w))) := by
  have e : Eqv (twice_algL.toC [w, w']) (twice_algR.toC [w, w']) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def twosub_algL : CE := .add (.add (.var 1) (.var 1)) (.neg (.add (.var 0) (.var 0)))
def twosub_algR : CE := .add (.add (.var 1) (.neg (.var 0))) (.add (.var 1) (.neg (.var 0)))

theorem twosub_alg (w w' : C) : Eqv ((w' + w') + -(w + w)) ((w' + -w) + (w' + -w)) := by
  have e : Eqv (twosub_algL.toC [w, w']) (twosub_algR.toC [w, w']) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

/-- The constant path `1`. -/
theorem one_derivI (a b : Q) : HasDerivI (fun _ => ofR (R.ofQ 1)) (fun _ => ofR (R.ofQ 0)) a b (fun k => k) :=
  fun _ _ _ _ _ _ _ => R.le_trans (R.le_of_eqv (n1_zero_eqv (one_d_alg _)))
    (R.mul_nonneg (R.ofQ_le (Q.invSucc_nonneg _)) (R.abs_nonneg _))

theorem one_low (t : R) : R.Le (R.ofQ (invSucc 0)) (n1 ((fun _ => ofR (R.ofQ 1)) t)) :=
  R.le_trans (R.ofQ_le (Q.invSucc_le_one 0)) (R.le_of_eqv (R.eqv_symm n1_ofR_one))

theorem zero_uci (M : Nat) :
    UCI (fun t => (fun _ => ofR (R.ofQ 0)) t * invA ((fun _ => ofR (R.ofQ 1)) t) ⟨0, one_low t⟩) M (fun k => k) :=
  fun _ x _ _ _ _ => R.le_trans (R.le_of_eqv (n1_zero_eqv (csub0_alg (ofR (R.ofQ 0) * invA (ofR (R.ofQ 1)) ⟨0, one_low x⟩))))
    (R.ofQ_le (Q.invSucc_nonneg _))

theorem norm_zero_le0 : R.Le (n1 (ofR (R.ofQ 0))) (R.ofQ (qn 0)) := zero_le_mq0

/-- The step size on the right side. -/
abbrev RW (M k : Nat) : Nat :=
  LW3 1 (M + M) 1 (M + M + 1) + (lgK 1 2 * zLip (2 * 1 + 1) ((M + M) + (M + M)) k * 2) * (3 + 1) + 31

theorem rw_q (A B : Nat) (y : Q) : Q.Eqv (qn A * (qn B * (y + y))) (qn (A * B * 2) * y) := by
  generalize A = a; generalize B = b; pring

/-- **The right side far out: `∫ ξ'/ξ = ΔL + Δ log ζ`**, the principal logarithm of `ζ(2w)` being continuous with
  `n1 (ζ − 1) ≤ 1/2` there -- no derivative of `ζ` needed. -/
theorem xi_rgt_far {r : Rct} {M : Nat} (hM : r.Bd M) (hM1 : 1 ≤ M) {c E' : Nat} (hE : 2 * (2 * c + 1) + 1 ≤ E')
    (hlow : ∀ t, R.Le (R.ofQ (invSucc c)) (n1 (Xi (vp r.x2 r.y1 r.y2 t))))
    {k : Nat} (h14 : Q.Le (invSucc 3) r.x2) (hk : Q.Le (invSucc k) (r.x2 + -invSucc 1))
    (he : Q.Le (invSucc 1) (r.x2 + -invSucc 1)) (hZ : Q.Le (qn Z0) r.x2) (hσ : Q.Le (qn sig0) (r.x2 + r.x2)) :
    Eqv (rRgt ((xiHolo hM).ucs (E' + 1)).2 hM)
      (dLR hM h14 hk he hZ + (zlogR hM h14 hk hσ r.y2 (Q.le_of_lt' r.hy) (Q.le_refl _) +
        -zlogR hM h14 hk hσ r.y1 (Q.le_refl _) (Q.le_of_lt' r.hy))) := by
  have hx1 := Q.le_of_lt' r.hx
  have hMM : 1 ≤ M + M := Nat.le_trans hM1 (Nat.le_add_right M M)
  have hk' : ∀ t, Eqv (wF Xi Xid (E' + 1) (vp r.x2 r.y1 r.y2 t) * I)
      ((Xid (vp r.x2 r.y1 r.y2 t) * I) * invA (Xi (vp r.x2 r.y1 r.y2 t)) ⟨c, hlow t⟩) :=
    fun t => eqv_trans (mul_respects (mul_respects (eqv_refl _) (kern0_inv hE (hlow t))) (eqv_refl _)) (ci_alg _ _)
  have hgu1 := uci_congr (vp_uci ((xiHolo hM).ucs (E' + 1)).2 hx1 (Q.le_refl _) M) hk'
  have FDs := fun (s : Q) (h1 : Q.Le r.y1 s) (h2 : Q.Le s r.y2) => vp_FD hM hM.x2 h14 hk h1 h2
  have P := log_ratio_K (γ1 := fun t => Xi (vp r.x2 r.y1 r.y2 t)) (γ1' := fun t => Xid (vp r.x2 r.y1 r.y2 t) * I)
    (B1 := (xiHolo hM).B) (B1' := (xiHolo hM).B') (B2 := 1) (B2' := 0)
    ((vp_derivI (xiHolo hM).der (xiHolo hM).eF hx1 (Q.le_refl _)).sub (Q.le_refl _) (Q.le_refl _))
    (fun _ _ e => Xi_respects (vp_resp _ _ _ e)) hlow
    (fun t => (xiHolo hM).bF _ (vp_in r hx1 (Q.le_refl _) t))
    (fun t => R.le_trans (n1_mul_I _) ((xiHolo hM).bF' _ (vp_in r hx1 (Q.le_refl _) t))) hgu1
    (fun _ _ e => mul_respects (mul_respects (Xid_respects (vp_resp _ _ _ e)) (eqv_refl I))
      (inv_resp (Xi_respects (vp_resp _ _ _ e)) _ _))
    (one_derivI r.y1 r.y2) (fun _ _ _ => eqv_refl _) one_low (fun _ => one_le_mq1) (fun _ => norm_zero_le0)
    (zero_uci M) (fun _ _ _ => eqv_refl _) r.hy hM.y1 hM.y2 hM1
    (fun s h1 h2 => Lxi (ofR (R.ofQ 1)) (vp r.x2 r.y1 r.y2 (R.ofQ s)) ⟨(FDs s h1 h2).1, (FDs s h1 h2).2.1⟩
      (vp_LD1 hM hM.x2 he h1 h2) (vp_Z hZ) + zlogR hM h14 hk hσ s h1 h2)
    (fun s t h1 h2 h3 h4 hst => add_respects (Lxi_respects (vp_resp _ _ _ (R.ofQ_eqv hst)) _ _ _ _ _ _)
      (lg_resp _ _ (zetaC_resp (FD_cdom (FDs s h1 h2)) (FD_cdom (FDs t h3 h4))
        (add_respects (vp_resp _ _ _ (R.ofQ_eqv hst)) (vp_resp _ _ _ (R.ofQ_eqv hst))))))
    (W0 := RW M k) ?_ (BL := BLx 1 (M + M) 1 (M + M + 1) + lgK 1 2 * (2 + 1))
    (fun s h1 h2 => R.le_trans (n1_add_le _ _) (R.le_trans (R.add_le_add (Lxi_bd hMM (Nat.le_add_left 1 (M + M)) _ _ _)
      (lgD_bdN _ (by decide))) (R.le_of_eqv (mq_addR _ _))))
    ((ofR (R.ofQ 2) * ofR (R.ofQ 1) * (Gam (2 * 0 + 1) Z0 (ofR (R.ofQ (qn Z0))) w0_re w0_norm *
      cexp (-Sx (ofR (R.ofQ (qn Z0))) w0_re w0_Z)))) ?_
  · -- the integral of the constant path vanishes, and the left side is the side integral
    have h0 : Eqv (intI _ (zero_uci M) hM.y1 hM.y2) (ofR (R.ofQ 0)) :=
      eqv_trans (intI_congr _ (uciC (ofR (R.ofQ 0)) M) _ _ hM.y1 hM.y2 fun t => zmul_alg _)
        (eqv_trans (intI_const (ofR (R.ofQ 0)) hM1 hM.y1 hM.y2) (zmul_alg _))
    refine eqv_trans (intI_congr _ hgu1 _ _ hM.y1 hM.y2 hk') (eqv_trans (of_sub_eqv P) ?_)
    exact eqv_trans (add_respects h0 (ab4_alg _ _ _ _)) (zero_add' _)
  · intro s t h1 h2 h3 h4 hst
    have hd : R.Le (n1 (vp r.x2 r.y1 r.y2 (R.ofQ t) + -vp r.x2 r.y1 r.y2 (R.ofQ s))) (R.ofQ (invSucc (RW M k))) :=
      R.le_trans (n1_vp_sub _ _ _ _ _) (R.le_trans (R.le_of_eqv (R.eqv_trans (R.abs_respects
        (R.eqv_symm (ofQ_sub _ _))) (R.abs_ofQ_eqv _))) (R.ofQ_le hst))
    have hA := Lxi_close3 one_le_mq1 ⟨(FDs t h3 h4).1, (FDs t h3 h4).2.1⟩ ⟨(FDs s h1 h2).1, (FDs s h1 h2).2.1⟩
      (vp_LD1 hM hM.x2 he h3 h4) (vp_LD1 hM hM.x2 he h1 h2) (vp_Z hZ) (vp_Z hZ) (R.le_trans hd (R.ofQ_le (Q.invSucc_anti
      (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))))
    have hd31 : R.Le (n1 (vp r.x2 r.y1 r.y2 (R.ofQ t) + -vp r.x2 r.y1 r.y2 (R.ofQ s))) (R.ofQ (invSucc 31)) :=
      R.le_trans hd (R.ofQ_le (Q.invSucc_anti (Nat.le_add_left _ _)))
    have hh : R.Le (n1 ((vp r.x2 r.y1 r.y2 (R.ofQ t) + vp r.x2 r.y1 r.y2 (R.ofQ t)) +
        -(vp r.x2 r.y1 r.y2 (R.ofQ s) + vp r.x2 r.y1 r.y2 (R.ofQ s))))
        (n1 (vp r.x2 r.y1 r.y2 (R.ofQ t) + -vp r.x2 r.y1 r.y2 (R.ofQ s)) +
          n1 (vp r.x2 r.y1 r.y2 (R.ofQ t) + -vp r.x2 r.y1 r.y2 (R.ofQ s))) :=
      R.le_of_eqv_of_le (n1_respects (twosub_alg _ _)) (n1_add_le _ _)
    have hh15 := R.le_trans hh (R.le_trans (R.add_le_add hd31 hd31) (R.le_of_eqv (R.eqv_trans R.ofQ_add
      (R.ofQ_eqv (Q.invSucc_double 15)))))
    have Cs := FD_cdom (FDs s h1 h2)
    have Ct := FD_cdom (FDs t h3 h4)
    have Csh := CDom_respects (twice_alg (vp r.x2 r.y1 r.y2 (R.ofQ s)) (vp r.x2 r.y1 r.y2 (R.ofQ t))) Ct
    have hz := zetaC_lip Cs Csh hh15
    have hzt : Eqv (zetaC (2 * 1 + 1) ((M + M) + (M + M)) _ Ct.1.1 Ct.1.2 ⟨k, Ct.2⟩)
        (zetaC (2 * 1 + 1) ((M + M) + (M + M)) _ Csh.1.1 Csh.1.2 ⟨k, Csh.2⟩) :=
      zetaC_resp Ct Csh (twice_alg _ _)
    have hB : R.Le (n1 (zlogR hM h14 hk hσ t h3 h4 + -zlogR hM h14 hk hσ s h1 h2)) (R.ofQ (invSucc 3)) := by
      refine R.le_trans (lg_lip (vp_zLD hM h14 hk hσ h1 h2) (vp_zLD hM h14 hk hσ h3 h4))
        (R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _))
        (R.le_of_eqv_of_le (n1_respects (add_respects hzt (eqv_refl _))) hz)) ?_)
      refine R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _))
        (R.le_of_eqv_of_le (n1_respects (twosub_alg _ _)) (n1_add_le _ _)))) ?_
      refine R.le_trans (R.le_of_eqv (RE.eqv [n1 (vp r.x2 r.y1 r.y2 (R.ofQ t) + -vp r.x2 r.y1 r.y2 (R.ofQ s))]
        (e1 := .mul (.const (qn (lgK 1 2))) (.mul (.const (qn (zLip (2 * 1 + 1) ((M + M) + (M + M)) k))) (.add (.var 0) (.var 0))))
        (e2 := .mul (.const (qn (lgK 1 2 * zLip (2 * 1 + 1) ((M + M) + (M + M)) k * 2))) (.var 0))
        fun v => rw_q _ _ (v 0))) ?_
      exact small_mul (R.le_trans hd (R.ofQ_le (Q.invSucc_anti (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)))))
    exact R.le_of_eqv_of_le (n1_respects (ab4_alg _ _ _ _)) (R.le_trans (n1_add_le _ _)
      (R.le_trans (R.add_le_add hA hB) (R.le_of_eqv (R.eqv_trans R.ofQ_add (R.ofQ_eqv (Q.invSucc_double 1))))))
  · intro s h1 h2
    have C' := FD_cdom (FDs s h1 h2)
    have hLD := vp_zLD hM h14 hk hσ h1 h2
    have hx := xi_ratio one11_alg (FDs s h1 h2) (vp_LD1 hM hM.x2 he h1 h2) (vp_Z hZ) w0_re w0_norm w0_Z
      (apart_of_re hLD.1)
    have ez := exp_log _ (R.posBound_of_ge 1 hLD.1)
    refine eqv_trans (mul_respects (eqv_refl _) (inv_one_eqv _)) (eqv_trans (mul_one_eqv _) ?_)
    have hXZ : Eqv ((Xi (vp r.x2 r.y1 r.y2 (R.ofQ s)) * invA (zetaC (2 * 1 + 1) ((M + M) + (M + M))
        (vp r.x2 r.y1 r.y2 (R.ofQ s) + vp r.x2 r.y1 r.y2 (R.ofQ s)) C'.1.1 C'.1.2 ⟨k, C'.2⟩) (apart_of_re hLD.1)) *
        zetaC (2 * 1 + 1) ((M + M) + (M + M)) (vp r.x2 r.y1 r.y2 (R.ofQ s) + vp r.x2 r.y1 r.y2 (R.ofQ s)) C'.1.1 C'.1.2
          ⟨k, C'.2⟩) (Xi (vp r.x2 r.y1 r.y2 (R.ofQ s))) :=
      eqv_trans (xz_alg _ _ _) (eqv_trans (mul_respects (eqv_refl _) (mul_invA _ _)) (mul_one_eqv _))
    refine eqv_trans (eqv_symm hXZ) ?_
    exact eqv_trans (mul_respects hx (eqv_symm ez)) (eqv_trans (ke_alg _ _ _) (mul_respects (eqv_refl _)
      (eqv_symm (cexp_add _ _))))

/-- **The `ζ` part of the right side is bounded**: `|Im Δ log ζ| ≤ π`. -/
theorem zlogR_im_bd {r : Rct} {M : Nat} (hM : r.Bd M) {k : Nat} (h14 : Q.Le (invSucc 3) r.x2)
    (hk : Q.Le (invSucc k) (r.x2 + -invSucc 1)) (hσ : Q.Le (qn sig0) (r.x2 + r.x2)) :
    R.Le (R.abs (zlogR hM h14 hk hσ r.y2 (Q.le_of_lt' r.hy) (Q.le_refl _) +
      -zlogR hM h14 hk hσ r.y1 (Q.le_refl _) (Q.le_of_lt' r.hy)).im) (R.piHalf + R.piHalf) :=
  R.le_trans (R.abs_add_le _ _) (R.add_le_add (R.abs_arctan_le_piHalf _)
    (R.le_trans (R.le_of_eqv (R.abs_neg_eqv _)) (R.abs_arctan_le_piHalf _)))

end C

end TDLean.PureReal
