/-
  TDLean.PureReal.CDirMisc308 -- **H217: small lemmas on conjugates, finite sums and limits, with no axioms at all**
  (the parts of `TDLean.Constructive.CxDirPoly`, `CxDirMVT` and `CxEMSharp` the height-308 chain uses):
  `conj (x + y) = conj x + conj y`, `conj (z w) = conj z · conj w` (`C.conj_add'`, `C.conj_mul'`),
  `‖Σ f‖ ≤ Σ ‖f‖` (`C.norm_dsum_le`), `‖z w‖ ≤ B C` (`C.norm_mul_le2`), a limit of partial sums bounded by `G` is
  bounded by `G` (`C.dLim_le_part`), and the telescoping `Σ (N₀+2+m)^{−2} + 1/(N₀+2+M) ≤ 1/(N₀+1)`
  (`C.qsq_step`, `C.qsq_tail`).

  Guards: `TDLean/Audit/PureRealWave257.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CEMBd308
import TDLean.PureReal.CStirAll308
import TDLean.PureReal.CGammaHolo

set_option Elab.async false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

theorem conj_add' (x y : C) : Eqv (conj (x + y)) (conj x + conj y) := conj_add x y

theorem conj_mul' (z w : C) : Eqv (conj (z * w)) (conj z * conj w) := conj_mul z w

theorem norm_dsum_le (f : Nat → C) : ∀ N, R.Le (n1 (dsum f N)) (R.sumR (fun k => n1 (f k)) N)
  | 0 => R.le_refl _
  | N + 1 => R.le_trans (n1_add_le _ _) (R.add_le_add (norm_dsum_le f N) (R.le_refl _))

theorem norm_mul_le2 {z w : C} {B Cb : R} (hz : R.Le (n1 z) B) (hw : R.Le (n1 w) Cb) : R.Le (n1 (z * w)) (B * Cb) :=
  R.le_trans (n1_mul_le z w) (rmul_le2 hz hw (R.le_trans (n1_nonneg z) hz) (n1_nonneg w))

theorem dLim_le_part {f : Nat → C} {K j : Nat} (hf : DBound f K j) {G : R} (h : ∀ M, R.Le (n1 (dsum f M)) G) :
    R.Le (n1 (dLim f hf)) G := by
  refine R.le_of_le_add_small (c := 2) fun k => ?_
  have e := dLim_spec hf k (dμ K j k) (Nat.le_refl _)
  refine R.le_of_eqv_of_le (n1_respects (dlsub_alg (dsum f (dμ K j k)) _)) (R.le_trans (n1_add_le _ _)
    (R.le_trans (R.add_le_add (h _) (R.le_of_eqv_of_le (n1_neg _) e)) (R.le_of_eqv (R.add_respects (R.eqv_refl _) (two_k_eqv k)))))

theorem qsq_step (k : Nat) : Q.Le (invSucc (k + 1) * invSucc (k + 1) + invSucc (k + 1)) (invSucc k) := qsq_stepS k

theorem qsq_tail (N0 : Nat) : ∀ M, R.Le (R.sumR (fun m => R.ofQ (invSucc (N0 + 1 + m) * invSucc (N0 + 1 + m))) M +
    R.ofQ (invSucc (N0 + 1 + M))) (R.ofQ (invSucc N0)) := qsq_tailS N0

end C

end TDLean.PureReal
