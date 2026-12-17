/-
  TDLean.Constructive.CxLExpl3 -- **W1366: the twisted von Mangoldt series, `(χΛ) ∗ χ = χ log`** (move 21, explicit
  formula, step E3a).

  UNCONDITIONAL. For coefficient data `a` with `‖a(n)‖ ≤ 1` and complete multiplicativity (`Cx.LchCM`: `a(d)a(e) =
  a(de)` in the shifted indexing), on `Re s ≥ 1 + 1/(j+1)`:
  * `Cx.lamTa`: the terms `a(n)Λ(n)n^{−s}`, `Cx.logTa`: `a(n) log n · n^{−s}`, with the bounds of the untwisted series
    (`Cx.dbound_cmul1`);
  * **`Cx.conv_tw`**: the Dirichlet product of `a(n)Λ(n)n^{−s}` and `a(n)n^{−s}` is `a(n) log n · n^{−s}`, termwise:
    on `(d+1)(e+1) = n+1`, `a(d)a(e) = a(n)`, so the product is `a(n)` times the untwisted product, which is
    `log n · n^{−s}` by `Σ_{d∣n} Λ(d) = log n` (`Cx.conv_eq`);
  * **`Cx.lamChi_series`**: **`(Σ a(n)Λ(n)n^{−s}) · (Σ a(n)n^{−s}) = Σ a(n) log n · n^{−s}`** (`Cx.dmul_lim`).
  For a Dirichlet character `χ` this is `L_Λ(s, χ) · L(s, χ) = −L′(s, χ)` at the level of the series; that the right
  side is the derivative of `L(s, χ)` is the next step.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxLambdaSeries
import TDLean.Constructive.CxLchEuler
import TDLean.Constructive.CxLchChar
import TDLean.Constructive.CxCE
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- Multiplying a `DBound` series termwise by coefficients of norm at most `1` keeps the bound. -/
theorem dbound_cmul1 {c f : Nat → Cx} (hc : ∀ n, R.Le (norm (c n)) (R.ofQ (mq 1))) {K j : Nat}
    (hf : DBound f K j) : DBound (fun n => c n * f n) K j := fun n =>
  R.le_trans (norm_mul_le_of (hc n)) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (hf n))
    (R.le_of_eqv (RE.eqv [R.ofQ (mq K) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j)) n] (e1 := .mul (.const (mq 1))
      (.var 0)) (e2 := .var 0) fun v => by simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt]; push_cast; iring)))

/-- `a(n) Λ(n) n^{−s}`. -/
def lamTa (a : Nat → Cx) (s : Cx) (d : Nat) : Cx := a d * lamT s d

/-- `a(n) log n · n^{−s}`. -/
def logTa (a : Nat → Cx) (s : Cx) (n : Nat) : Cx := a n * (ofR (R.lnat n) * npow s n)

section
variable {a : Nat → Cx} (ha : ∀ n, R.Le (norm (a n)) (R.ofQ (mq 1)))

include ha in
theorem lamTa_bound {j : Nat} {s : Cx} (hs : ZHalf j s) : DBound (lamTa a s) (2 * (8 * j + 8)) (2 * j + 1) :=
  dbound_cmul1 (c := a) (f := lamT s) ha (lamT_bound hs)

include ha in
theorem logTa_bound {j : Nat} {s : Cx} (hs : ZHalf j s) : DBound (logTa a s) (2 * (8 * j + 8)) (2 * j + 1) :=
  fun n => by
    have h := dbound_cmul1 (c := a) (f := wl (sdf 0) s) ha (wl_bound (sdf 0) hs) n
    dsimp only at h
    rw [wl_true (sdf_zero (n + 1))] at h
    exact h

include ha in
theorem lchT_bound2 {j : Nat} {s : Cx} (hs : ZHalf j s) : DBound (lchT a s) (1 * 2) (2 * j + 1) :=
  dbound_mono (lchT_dbound ha hs) (by omega)

end

theorem tw_alg (A B L P : Cx) : Eqv ((A * L) * (B * P)) ((A * B) * (L * P)) :=
  CE.eqv [A, B, L, P] (e1 := .mul (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3)))
    (e2 := .mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 3))) (fun v => by cering) (fun v => by cering)

theorem conv_tw_term {a : Nat → Cx} (hcm : LchCM a) (s : Cx) (n d e : Nat) :
    Eqv (cond (decide ((d + 1) * (e + 1) = n + 1)) (lamTa a s d * lchT a s e) (ofR (R.ofQ 0)))
      (a n * cond (decide ((d + 1) * (e + 1) = n + 1)) (lamT s d * wz (sdf 0) s e) (ofR (R.ofQ 0))) := by
  by_cases h : (d + 1) * (e + 1) = n + 1
  · rw [decide_eq_true h, wz0]
    have he : d + e + d * e = n := by
      have : (d + 1) * (e + 1) = d + e + d * e + 1 := by iring
      omega
    have hA : Eqv (a d * a e) (a n) := by
      have := hcm d e
      rw [he] at this
      exact eqv_symm this
    exact eqv_trans (tw_alg _ _ _ _) (mul_respects hA (eqv_refl _))
  · rw [decide_eq_false h]
    exact eqv_symm (mul_zero_eqv _)

/-- **`(χΛ n^{−s}) ∗ (χ n^{−s}) = χ(n) · ((Λ n^{−s}) ∗ n^{−s})`** termwise. -/
theorem conv_tw_mul {a : Nat → Cx} (hcm : LchCM a) (s : Cx) (n : Nat) :
    Eqv (dconv (lamTa a s) (lchT a s) n) (a n * dconv (lamT s) (wz (sdf 0) s) n) := by
  unfold dconv
  refine eqv_trans ?_ (eqv_symm (mul_esum' _ _ _))
  refine esum_congr (fun d _ => ?_) _ (Nat.le_refl _)
  refine eqv_trans ?_ (eqv_symm (mul_esum' _ _ _))
  exact esum_congr (fun e _ => conv_tw_term hcm s n d e) _ (Nat.le_refl _)

/-- **`(χΛ) ∗ χ = χ log`**: the Dirichlet product of `a(n)Λ(n)n^{−s}` and `a(n)n^{−s}` is `a(n) log n · n^{−s}`. -/
theorem conv_tw {a : Nat → Cx} (hcm : LchCM a) (s : Cx) (n : Nat) :
    Eqv (dconv (lamTa a s) (lchT a s) n) (logTa a s n) := by
  have h := conv_eq s n
  rw [wl_true (sdf_zero (n + 1))] at h
  exact eqv_trans (conv_tw_mul hcm s n) (mul_respects (eqv_refl _) h)

/-- **`(Σ χ(n)Λ(n)n^{−s}) · L(s, χ) = Σ χ(n) log n · n^{−s}`** on `Re s ≥ 1 + 1/(j+1)`, for completely
multiplicative coefficients of norm at most `1`. -/
theorem lamChi_series {a : Nat → Cx} (ha : ∀ n, R.Le (norm (a n)) (R.ofQ (mq 1))) (hcm : LchCM a) {j : Nat}
    {s : Cx} (hs : ZHalf j s) :
    Eqv (dLim (lamTa a s) (lamTa_bound ha hs) * lchD ha hs) (dLim (logTa a s) (logTa_bound ha hs)) := by
  have h1 : Eqv (lchD ha hs) (dLim (lchT a s) (lchT_bound2 ha hs)) :=
    dLim_congr _ _ fun _ => eqv_refl _
  have hc : DBound (dconv (lamTa a s) (lchT a s)) (2 * (8 * j + 8)) (2 * j + 1) := fun n =>
    R.le_of_eqv_of_le (norm_respects (conv_tw hcm s n)) (logTa_bound ha hs n)
  have h2 := dmul_lim (lamTa_bound ha hs) (lchT_bound2 ha hs) hc
  exact eqv_trans (mul_respects (eqv_refl _) h1) (eqv_trans h2 (dLim_congr _ _ (conv_tw hcm s)))

/-- The same for a Dirichlet character given as data (`Cx.LchChar`). -/
theorem lamChi_series_char {q : Nat} {a : Nat → Cx} (hχ : LchChar q a) {j : Nat} {s : Cx} (hs : ZHalf j s) :
    Eqv (dLim (lamTa a s) (lamTa_bound hχ.bdAll hs) * lchD hχ.bdAll hs)
      (dLim (logTa a s) (logTa_bound hχ.bdAll hs)) :=
  lamChi_series hχ.bdAll hχ.cm hs

end Cx

end TDLean.Constructive
