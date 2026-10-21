/-
  TDLean.Constructive.CxEMMonic -- **the monic normalisation** of the polynomial approximating `(s − 1) ζ_E(s)`.

  For any coefficient list `p` of length `n`, `mon K p = (K+1)p + Xⁿ` is monic of degree `n` and
  `η·mon(u) = p(u) + η uⁿ` with `η = 1/(K+1)` (`Cx.peval_mon`), so `‖G − η·mon(u)‖ ≤ ‖G − p(u)‖ + η Rⁿ`
  on `‖u‖ ≤ R` (`Cx.mon_err`).  Shifted to the variable `z = c + u`, `gmon c N₀ D K` is a monic polynomial in `z`
  with `‖(s − 1)ζ_E(s) − η·gmon(z)‖ ≤ (error of Cx.gpoly_err) + η Rⁿ` (`Cx.gmon_err`): the input for Jensen.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxEMPoly

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- **The monic polynomial** `(K+1) p + Xⁿ`, `n = |p|`. -/
def mon (K : Nat) (p : List Cx) : List Cx := pscale (ofR (R.ofQ (mq (K + 1)))) p ++ [ofR (R.ofQ 1)]

theorem mon_length (K : Nat) (p : List Cx) : (mon K p).length = p.length + 1 := by
  unfold mon; rw [List.length_append, pscale_length]; rfl

theorem mon_lead (K : Nat) (p : List Cx) : Eqv (pcoef (mon K p) p.length) (ofR (R.ofQ 1)) := by
  unfold mon
  have h := pcoef_snoc (pscale (ofR (R.ofQ (mq (K + 1)))) p) (ofR (R.ofQ 1))
  rw [pscale_length] at h
  rw [h]; exact eqv_refl _

/-- `η·mon(x) = p(x) + η xⁿ`. -/
theorem peval_mon (K : Nat) (p : List Cx) (x : Cx) :
    Eqv (ofR (R.ofQ (invSucc K)) * peval (mon K p) x) (peval p x + ofR (R.ofQ (invSucc K)) * pow x p.length) := by
  have e := peval_snoc (pscale (ofR (R.ofQ (mq (K + 1)))) p) (ofR (R.ofQ 1)) x
  rw [pscale_length] at e
  refine eqv_trans (mul_respects (eqv_refl _) (eqv_trans e (add_respects (peval_pscale _ _ x) (eqv_refl _))))
    (eqv_trans (pa4 _ _ _ _) (add_respects ?_ (eqv_refl _)))
  exact eqv_trans (mul_respects (eta_k K) (eqv_refl _)) (one_mul_eqv' _)

theorem mn_alg (G P Y : Cx) : Eqv (G + -(P + Y)) ((G + -P) + -Y) :=
  ⟨RE.eqv [G.re, P.re, Y.re] (e1 := .add (.var 0) (.neg (.add (.var 1) (.var 2))))
      (e2 := .add (.add (.var 0) (.neg (.var 1))) (.neg (.var 2))) fun v => by qringc,
    RE.eqv [G.im, P.im, Y.im] (e1 := .add (.var 0) (.neg (.add (.var 1) (.var 2))))
      (e2 := .add (.add (.var 0) (.neg (.var 1))) (.neg (.var 2))) fun v => by qringc⟩

theorem eta_pow_le {u : Cx} {Rr : Nat} (hu : R.Le (norm u) (R.ofQ (mq Rr))) (K n : Nat) :
    R.Le (norm (ofR (R.ofQ (invSucc K)) * pow u n)) (R.ofQ (invSucc K) * R.pw (R.ofQ (mq Rr)) n) :=
  R.le_trans (norm_mul_le _ _) (rmul_le2 (R.le_of_eqv (R.eqv_trans (norm_ofR _)
    (R.abs_of_nonneg (R.ofQ_le (invSucc_nonneg K))))) (R.le_trans (norm_pow_le_pw _ n)
      (R.pw_mono (norm_nonneg _) hu n)) (R.ofQ_le (invSucc_nonneg K)) (norm_nonneg _))

/-- **Monic error**: `‖G − η·mon(u)‖ ≤ ‖G − p(u)‖ + η Rⁿ`. -/
theorem mon_err {G u : Cx} {p : List Cx} {Rr : Nat} {e : R} (h : R.Le (norm (G + -peval p u)) e)
    (hu : R.Le (norm u) (R.ofQ (mq Rr))) (K : Nat) :
    R.Le (norm (G + -(ofR (R.ofQ (invSucc K)) * peval (mon K p) u)))
      (e + R.ofQ (invSucc K) * R.pw (R.ofQ (mq Rr)) p.length) :=
  R.le_of_eqv_of_le (norm_respects (eqv_trans (add_respects (eqv_refl _) (neg_respects (peval_mon K p u)))
    (mn_alg _ _ _))) (R.le_trans (norm_add_le _ _) (R.add_le_add h
      (R.le_of_eqv_of_le (norm_neg _) (eta_pow_le hu K _))))

/-- **The monic polynomial in `z`** approximating `(z − 1) ζ_E(z)` around `c`. -/
def gmon (c : Cx) (N0 D K : Nat) : List Cx := pshift (mon K (gpoly c N0 D)) (-c)

theorem gmon_length (c : Cx) (N0 D K : Nat) : (gmon c N0 D K).length = (gpoly c N0 D).length + 1 := by
  unfold gmon; rw [pshift_length, mon_length]

theorem gmon_lead (c : Cx) (N0 D K : Nat) :
    Eqv (pcoef (gmon c N0 D K) (gpoly c N0 D).length) (ofR (R.ofQ 1)) :=
  eqv_trans (pshift_lead _ _ _ (mon_length K _)) (mon_lead K _)

/-- **`‖(s−1)ζ_E(s) − η·gmon(z)‖`** at `s = c + (z − c)`, `‖z − c‖ ≤ R`. -/
theorem gmon_err {c z : Cx} {Rr N0 D K j : Nat} (hc0 : R.Le (R.ofQ 0) c.re)
    (hc1 : R.Le (R.ofQ 0) (c + -ofR (R.ofQ 1)).re) (hc2 : R.Le (R.ofQ 0) (c + ofR (R.ofQ 1)).re)
    (hu : R.Le (norm (-c + z)) (R.ofQ (mq Rr))) (a : Apart0 (c + (-c + z) + -ofR (R.ofQ 1)))
    (hD : DBound (fun m => emterm (c + (-c + z)) (N0 + 1 + m)) K j) (Kη : Nat) :
    R.Le (norm ((c + (-c + z) + -ofR (R.ofQ 1)) * zetaE N0 (c + (-c + z)) a hD +
        -(ofR (R.ofQ (invSucc Kη)) * peval (gmon c N0 D Kη) z)))
      (norm (c + (-c + z) + -ofR (R.ofQ 1)) * (R.ofQ (mq (N0 + 1)) * tErr Rr N0 D) + tErr Rr (N0 + 1) D +
        norm (c + (-c + z) + -ofR (R.ofQ 1)) * tErr Rr (N0 + 1) D +
        norm (c + (-c + z) + -ofR (R.ofQ 1)) * (norm (c + (-c + z)) * tErr Rr (N0 + 1) D) +
        norm (c + (-c + z) + -ofR (R.ofQ 1)) * norm (dLim (fun m => emterm (c + (-c + z)) (N0 + 1 + m)) hD) +
        R.ofQ (invSucc Kη) * R.pw (R.ofQ (mq Rr)) (gpoly c N0 D).length) :=
  R.le_of_eqv_of_le (norm_respects (add_respects (eqv_refl _) (neg_respects (mul_respects (eqv_refl _)
    (peval_pshift _ _ _))))) (mon_err (gpoly_err hc0 hc1 hc2 hu a hD) hu Kη)

end Cx

end TDLean.Constructive
