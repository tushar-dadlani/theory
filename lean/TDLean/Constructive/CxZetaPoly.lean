/-
  TDLean.Constructive.CxZetaPoly -- **polynomial growth of `ζ` on `Re s ≥ 1/(j+1)`**, toward
  Backlund's bound.

  From `ζ(s) = Σ_{n ≤ N} (n+1)^{−s} + (N+2)^{1−s}/(s−1) + tail` (`Cx.zetaC_split`) with the tail `≤ 1`
  once `N + 1 ≥ (2 K₁(S)(j+1) + 1)^{j+1}`: each head term is at most `2`, the boundary term at most
  `2(N+2) · 2` for `Re s ≥ 0`, `|Im s| ≥ 1`, so **`|ζ(s)| ≤ 2(N+1) + 4(N+2) + 1`** (`Cx.zeta_poly_bound`) --
  polynomial in `S ≥ ‖s‖`, unlike the generic `etaB`;
  * so the clamped `ζ` of `Cx.CxZetaHolo` (`Cx.zT`, with its derivative and moduli) is polynomially
    bounded on boxes at height `≥ 1` (`Cx.zT_poly_bd`) -- the bound `poly_approx` needs.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxPolyApprox

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- **`|ζ(s)| ≤ 2(N+1) + 4(N+2) + 1`** on `Re s ≥ 1/(j+1)`, `|Im s| ≥ 1`, `‖s‖ ≤ S`. -/
theorem zeta_poly_bound {j S N : Nat} {s : Cx} (hs : ZStrip j s) (hS : R.Le (norm s) (R.ofQ (mq S)))
    (hN : S ≤ N) (hNK : (2 * Kb1 S * (j + 1) + 1) ^ (j + 1) ≤ N + 1) (ht : R.Le (R.ofQ 1) (R.abs s.im)) :
    R.Le (norm (zetaC j S s hs hS (apart1 ht))) (R.ofQ (mq (2 * (N + 1) + 4 * (N + 2) + 1))) := by
  have hσ0 : R.Le (R.ofQ 0) s.re := R.le_trans (R.ofQ_le (invSucc_nonneg j)) hs
  -- the head
  have b1 : R.Le (norm (dsum (npow s) N)) (R.ofQ (mq (N + 1)) * R.ofQ (mq 2)) :=
    dsum_norm_const N fun n _ => R.le_trans (norm_npow_le s n) (R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _)
      (rpow_le_one _ hσ0 n)) (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq 2)) (.const 1)) (e2 := .const (mq 2))
        fun v => by first | qr2 | qrh2 | qringc)))
  -- the boundary term
  have hP : R.Le (norm (npow (s + -ofR (R.ofQ 1)) (N + 1))) (R.ofQ (mq 2) * R.ofQ (mq (N + 1 + 1))) := by
    refine R.le_trans (norm_npow_le _ _) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
      (R.le_trans (R.exp_mono ?_) (R.le_of_eqv (R.exp_lnat (N + 1)))))
    change R.Le (-((s.re + -R.ofQ 1) * R.lnat (N + 1))) (R.lnat (N + 1))
    have hL := R.lnat_nonneg (N + 1)
    refine R.le_trans (R.le_of_eqv (RE.eqv [s.re, R.lnat (N + 1)] (e1 := .neg (.mul (.add (.var 0) (.neg (.const 1))) (.var 1)))
      (e2 := .add (.var 1) (.neg (.mul (.var 0) (.var 1)))) fun v => by qringc)) (R.le_trans (R.add_le_add (R.le_refl _)
        (R.neg_le_neg (R.mul_nonneg hσ0 hL))) (R.le_of_eqv (RE.eqv [R.lnat (N + 1)] (e1 := .add (.var 0) (.neg (.const 0)))
          (e2 := .var 0) fun v => by qringc)))
  have hI := inv_bdK (apart1 ht) rfl
  have b2 : R.Le (norm (npow (s + -ofR (R.ofQ 1)) (N + 1) * inv (s + -ofR (R.ofQ 1)) (apart1 ht)))
      ((R.ofQ (mq 2) * R.ofQ (mq (N + 1 + 1))) * R.ofQ (mq (2 * (0 + 1)))) :=
    R.le_trans (norm_mul_le _ _) (rmul_le2 hP hI (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.ofQ_le (ofInt_nonneg _)))
      (norm_nonneg _))
  -- the tail
  have b3 : R.Le (norm (eta j S s hs hS + -dsum (cterm s) N)) (R.ofQ 1) := by
    have t := eta_tail hs hS hN
    have hr := R.rpow_small j (2 * Kb1 S * (j + 1)) N hNK
    refine R.le_of_eqv_of_le (norm_sub_comm _ _) (R.le_trans t (R.le_trans
      (R.mul_le_mul_ofQ (ofInt_nonneg _) hr) (R.le_trans (R.le_of_eqv (RE.eqv []
        (e1 := .mul (.const (mq (2 * Kb1 S * (j + 1)))) (.const (invSucc (2 * Kb1 S * (j + 1)))))
        (e2 := .const (mq (2 * Kb1 S * (j + 1)) * invSucc (2 * Kb1 S * (j + 1)))) fun _ => Q.eqv_refl _))
          (R.ofQ_le (mq_mul_inv_le _)))))
  refine R.le_trans (R.le_of_eqv_of_le (norm_respects (zetaC_split hs hS (apart1 ht) N)) (R.le_trans
    (norm_add_le _ _) (R.add_le_add (R.le_trans (norm_add_le _ _) (R.add_le_add b1 b2)) b3))) (R.le_of_eqv ?_)
  exact RE.eqv [] (e1 := .add (.add (.mul (.const (mq (N + 1))) (.const (mq 2)))
      (.mul (.mul (.const (mq 2)) (.const (mq (N + 1 + 1)))) (.const (mq (2 * (0 + 1)))))) (.const 1))
    (e2 := .const (mq (2 * (N + 1) + 4 * (N + 2) + 1))) fun v => by qringc

/-- `ζ_C` does not depend on the witness of `s ≠ 1`. -/
theorem zetaC_apart {j S : Nat} {s : Cx} (hs : ZStrip j s) (hS : R.Le (norm s) (R.ofQ (mq S)))
    (a b : Apart s (ofR (R.ofQ 1))) : Eqv (zetaC j S s hs hS a) (zetaC j S s hs hS b) :=
  add_respects (inv_resp (eqv_refl _) _ _) (eqv_refl _)

/-- **The clamped `ζ` is polynomially bounded** on a box at height `≥ 1`. -/
theorem zT_poly_bd {j S k : Nat} {x0 y0 w : Q} (hw : Q.Le 0 w) (hbox : ∀ s, Box x0 y0 w s → CDom j S k s)
    (him : ∀ s, Box x0 y0 w s → R.Le (R.ofQ 1) (R.abs s.im)) {N : Nat} (hN : S ≤ N)
    (hNK : (2 * Kb1 S * (j + 1) + 1) ^ (j + 1) ≤ N + 1) (s : Cx) :
    R.Le (norm (zT hw hbox s)) (R.ofQ (mq (2 * (N + 1) + 4 * (N + 2) + 1))) :=
  R.le_of_eqv_of_le (norm_respects (zetaC_apart _ _ _ (apart1 (him _ (clampSq_box hw s)))))
    (zeta_poly_bound _ _ hN hNK _)

end Cx

end TDLean.Constructive
