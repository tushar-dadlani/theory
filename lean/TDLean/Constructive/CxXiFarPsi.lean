/-
  TDLean.Constructive.CxXiFarPsi -- **`Re ψ(w) ≥ 1.254` for `Re w ≥ 4`, at every height** (unconditional tool).

  `ψ = Γ′/Γ`. `Cx.psi_re_low` (W778) bounds `Re ψ` from below on a box `x1 ≤ Re w ≤ x2`; its sum
  `Σ_{k<N} (x2+k)/((x1+k)² + y1²)` needs an upper bound of `Re w`. On a half-plane `Re w ≥ x1` the terms of the
  recurrence `ψ(w) = ψ(w + N) − Σ_{k<N} 1/(w + k)` are bounded by `Re 1/(w+k) ≤ 1/(x1+k)` instead, at every height.

  * `Cx.far_inv_le`, `Cx.inv_re_ub1`: `Re (1/p) ≤ 1/u` for `Re p ≥ u ≥ ¼`.
  * `Cx.farB`: the rational `Σ_{lo ≤ k < lo + 2^d} 1/(x1+k)`, rounded up, as a binary tree (the kernel evaluates
    a tree of depth `d`; a linear sum of `2^d` terms is too deep for it). `Cx.sumI_farB`: it bounds the real part
    of the block of the sum.
  * **`Cx.psi_re_far`**: for `Re w ≥ x1 ≥ ¼`: `Re ψ(w) ≥ cLog − 2/(Y+6) − 8(m+1)/(A+1) − q`, where `q` bounds
    `Re Σ_{k<N} 1/(w+k)`, under the rational check `Cx.psiReOK` of `Cx.psi_re_low` (with `y1 = 0`).
  * **`Cx.psi_re_far4`**: `Re ψ(w) ≥ 1254/1000` for `Re w ≥ 4` (`N = 4096`; `ψ(4) = 1.25611…`, and
    `inf_{Re w ≥ 4} Re ψ(w) = ψ(4)`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxDigammaLow

namespace TDLean.Constructive
open Q
set_option linter.unusedSimpArgs false
set_option Elab.async false

namespace Cx

/-! ## One term: `Re 1/p ≤ 1/u` for `Re p ≥ u` -/

/-- `r·I ≤ c` when `u ≤ r`, `r² ≤ n`, `n·I = 1`, `I ≥ 0` and `u·c = 1`. -/
theorem far_inv_le {r n I : R} {u c : Q} (hu : Q.Le 0 u) (hc : Q.Le 0 c) (huc : Q.Eqv (u * c) 1)
    (h1 : R.Le (R.ofQ u) r) (hn : R.Le (r * r) n) (hI : R.Le (R.ofQ 0) I) (hnI : R.Eqv (n * I) (R.ofQ 1)) :
    R.Le (r * I) (R.ofQ c) := by
  have hr0 : R.Le (R.ofQ 0) r := R.le_trans (R.ofQ_le hu) h1
  have s1 : R.Le (R.ofQ u * r * I) (R.ofQ 1) :=
    R.le_trans (R.mul_le_mul_nonneg (R.le_trans (R.mul_le_mul_nonneg h1 hr0) hn) hI) (R.le_of_eqv hnI)
  have e1 : R.Eqv (r * I) (R.ofQ c * (R.ofQ u * r * I)) :=
    R.eqv_trans (RE.eqv [r, I] (e1 := .mul (.var 0) (.var 1)) (e2 := .mul (.const 1) (.mul (.var 0) (.var 1)))
        fun v => by qringc)
      (R.eqv_trans (R.mul_respects (R.ofQ_eqv (Q.eqv_symm huc)) (R.eqv_refl _))
        (RE.eqv [r, I] (e1 := .mul (.const (u * c)) (.mul (.var 0) (.var 1)))
          (e2 := .mul (.const c) (.mul (.mul (.const u) (.var 0)) (.var 1))) fun v => by qring))
  refine R.le_of_eqv_of_le e1 (R.le_trans (R.mul_le_mul_left' (R.ofQ_le hc) s1) (R.le_of_eqv ?_))
  exact RE.eqv [] (e1 := .mul (.const c) (.const 1)) (e2 := .const c) fun v => by qringc

/-- **`Re (1/p) ≤ 1/u1`** for `Re p ≥ u1 ≥ ¼` (no bound on `Re p` from above, none on `Im p`). -/
theorem inv_re_ub1 {p : Cx} (a : Apart0 p) {u1 : Q} (hu : Q.Le (invSucc 3) u1) (h1 : R.Le (R.ofQ u1) p.re) :
    R.Le (inv p a).re (R.ofQ (qinvS u1)) := by
  have hn : R.Le (p.re * p.re) (normSq p) :=
    R.le_trans (R.le_of_eqv (RE.eqv [p.re * p.re] (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by qringc))
      (R.add_le_add (R.le_refl _) (R.mul_self_nonneg _))
  show R.Le (p.re * R.inv (normSq p) (normSqPB a)) _
  exact far_inv_le (Q.le_trans (invSucc_nonneg 3) hu) (dgl_qinv_nonneg u1)
    (dgl_qinv_mul (Q.num_pos_of_ge (c := 3) hu)) h1 hn (R.inv_nonneg _ _) (R.mul_inv _ _)

/-! ## The sum as a binary tree -/

/-- `1/(x1 + k)`, rounded up. -/
def farU (P : Nat) (x1 : Q) (k : Nat) : Q := rup P (qinvS (x1 + mq k))

/-- `Σ_{lo ≤ k < lo + 2^d} 1/(x1 + k)`, rounded up at every node of the binary tree. -/
def farB (P : Nat) (x1 : Q) : Nat → Nat → Q
  | 0, lo => farU P x1 lo
  | d + 1, lo => rup P (farB P x1 d lo + farB P x1 d (lo + 2 ^ d))

/-- One term of the recurrence. -/
theorem farT_re {w : Cx} (hs : ZStrip 3 w) {x1 : Q} (hx : Q.Le (invSucc 3) x1) (h1 : R.Le (R.ofQ x1) w.re)
    (k : Nat) :
    R.Le (inv (w + ofR (R.ofQ (mq k))) (apart_of_re (zs_shift hs (ofInt_nonneg k)))).re
      (R.ofQ (qinvS (x1 + mq k))) :=
  inv_re_ub1 _ (Q.le_trans hx (Q.le_add_of_nonneg_right (ofInt_nonneg k))) (shift_re_lo h1 k)

/-- **`Re Σ_{lo ≤ k < lo + 2^d} 1/(w+k) ≤ farB`** for `Re w ≥ x1 ≥ ¼`. -/
theorem sumI_farB {w : Cx} (hs : ZStrip 3 w) {P : Nat} {x1 : Q} (hx : Q.Le (invSucc 3) x1)
    (h1 : R.Le (R.ofQ x1) w.re) :
    ∀ d lo, R.Le (sumI hs (lo + 2 ^ d)).re ((sumI hs lo).re + R.ofQ (farB P x1 d lo))
  | 0, lo => by
    show R.Le ((sumI hs lo).re + _) _
    exact R.add_le_add (R.le_refl _) (R.le_trans (farT_re hs hx h1 lo) (R.ofQ_le (rup_ge P _)))
  | d + 1, lo => by
    have e : lo + 2 ^ (d + 1) = lo + 2 ^ d + 2 ^ d := by rw [Nat.pow_succ, Nat.mul_two, Nat.add_assoc]
    rw [e]
    have a := sumI_farB hs (P := P) hx h1 d lo
    have b := sumI_farB hs (P := P) hx h1 d (lo + 2 ^ d)
    refine R.le_trans b (R.le_trans (R.add_le_add a (R.le_refl _)) ?_)
    refine R.le_trans (R.le_of_eqv (RE.eqv [(sumI hs lo).re, R.ofQ (farB P x1 d lo), R.ofQ (farB P x1 d (lo + 2 ^ d))]
      (e1 := .add (.add (.var 0) (.var 1)) (.var 2)) (e2 := .add (.var 0) (.add (.var 1) (.var 2)))
      fun v => by qring)) (R.add_le_add (R.le_refl _) ?_)
    exact R.le_trans (R.le_of_eqv R.ofQ_add) (R.ofQ_le (rup_ge P _))

/-! ## The lower bound on a half-plane -/

/-- The lower bound `cLog − 2/(Y+6) − 8(m+1)/(A+1) − q`. -/
def psiFarLow (cLog q : Q) (Y m A : Nat) : Q :=
  cLog + -(mq 2 * invSucc (Y + 5)) + -(mq (2 * (1 * 2)) * mq (2 * (m + 1)) * invSucc A) + -q

/-- **A lower bound of `Re ψ(w)` for `Re w ≥ x1`**, by shifting `w` to `w + N`; `q` bounds the real part of the
  sum `Σ_{k<N} 1/(w+k)`. -/
theorem psi_re_far {N Y m A : Nat} {x1 cLog q : Q} (hOK : psiReOK x1 0 cLog N Y A = true) {j S : Nat} {w : Cx}
    (h1 : ZStrip j w) (h2 : R.Le (norm w) (R.ofQ (mq S))) (a : Apart0 (Gam j S w h1 h2))
    (hx1 : R.Le (R.ofQ x1) w.re) (hsum : ∀ hs : ZStrip 3 w, R.Le (sumI hs N).re (R.ofQ q)) :
    R.Le (R.ofQ (psiFarLow cLog q Y m A)) (GamD j S w h1 h2 * inv _ a).re := by
  simp only [psiReOK, Bool.and_eq_true, decide_eq_true_eq] at hOK
  obtain ⟨⟨⟨c0, _⟩, c7⟩, c8⟩ := hOK
  obtain ⟨hs, hz, X, hRe, ps, ew⟩ := psi_shift_far (m := m) c0 h1 h2 a hx1
  have hY0 : R.Le (R.ofQ 0) (R.ofQ (mq (Y + 6))) := R.ofQ_le (ofInt_nonneg _)
  have hlg : R.Le (R.ofQ cLog) (lgD (2 * 1 + 1) (S + N + 10) _ hz.1).re :=
    lg_re_low' hz.1 (R.le_trans (expEnc_spec c7).2 (R.ofQ_le c8)) (ofInt_nonneg _)
      (rmul_le2 hRe hRe (R.le_trans hY0 hRe) hY0)
  have hB : R.Le (R.ofQ (mq (Y + 5 + 1))) (norm (w + ofR (R.ofQ (mq N)))) :=
    R.le_trans hRe (R.le_trans (R.le_abs_self' _) (abs_re_le _))
  have hph := R.le_trans (R.add_le_add hlg (R.le_refl (-R.ofQ (mq 2 * invSucc (Y + 5))))) (phDD_re_low hz hB)
  have hψ := R.sub_le_of_near (re_sub_near ps) hph
  refine R.le_trans ?_ (R.le_of_eqv (R.eqv_symm ew.1))
  show R.Le _ (X.re + -(sumI hs N).re)
  exact R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (psiFarLow cLog q Y m A))
    (e2 := .add (.add (.add (.const cLog) (.neg (.const (mq 2 * invSucc (Y + 5)))))
      (.neg (.const (mq (2 * (1 * 2)) * mq (2 * (m + 1)) * invSucc A)))) (.neg (.const q)))
    fun _ => Q.eqv_refl _)) (R.add_le_add hψ (R.neg_le_neg (hsum hs)))

/-! ## The instance `Re w ≥ 4` -/

/-- The check for `Re w ≥ 4`: `N = 4096`, `Y = 4094`, `A = 6044`, `e^{8.31873} ≤ 4100`. -/
theorem psiReOK_far4 : psiReOK (mq 4) 0 ⟨831873, 100000, by decide⟩ 4096 4094 6044 = true := by decide +kernel

/-- `8.31873 − 2/4100 − 8/6045 − Σ_{k<4096} 1/(4+k) ≥ 1.254` (the value is `≈ 1.25441`). -/
theorem psiFarLow_far4 :
    Q.Le ⟨1254, 1000, by decide⟩ (psiFarLow ⟨831873, 100000, by decide⟩ (farB 40 (mq 4) 12 0) 4094 0 6044) := by
  decide +kernel

/-- **`Re ψ(w) ≥ 1.254` for `Re w ≥ 4`**, at every height. -/
theorem psi_re_far4 {j S : Nat} {w : Cx} (h1 : ZStrip j w) (h2 : R.Le (norm w) (R.ofQ (mq S)))
    (a : Apart0 (Gam j S w h1 h2)) (h4 : R.Le (R.ofQ (mq 4)) w.re) :
    R.Le (R.ofQ ⟨1254, 1000, by decide⟩) (GamD j S w h1 h2 * inv _ a).re := by
  refine R.le_trans (R.ofQ_le psiFarLow_far4) (psi_re_far (m := 0) psiReOK_far4 h1 h2 a h4 fun hs => ?_)
  have hx : Q.Le (invSucc 3) (mq 4) := by decide
  have b := sumI_farB hs (P := 40) hx h4 12 0
  have e : 0 + 2 ^ 12 = 4096 := by decide
  rw [e] at b
  refine R.le_trans b (R.le_of_eqv ?_)
  show R.Eqv (R.ofQ 0 + R.ofQ (farB 40 (mq 4) 12 0)) _
  exact R.zero_add0 _

end Cx
end TDLean.Constructive
