/-
  TDLean.Constructive.CxGenSer -- **W427: difference series with any coefficients of polynomial size**.

  W249–254's Mertens series `V(s) = Σ M(n+1)Δₙ(s)`, `Δₙ(s) = (n+1)^{−s} − (n+2)^{−s}`, with the integer coefficients
  `M(n+1)` replaced by any `c : ℕ → ℂ` with `|c(n)| ≤ C(n+1)^{σ₀}` (`Cx.CBnd`):
  * `Cx.dcSer`: `Σ c(n)Δₙ(s)` on `Re s ≥ σ₀ + 1/(j+1)`, `‖s‖ ≤ S`;
  * **`Cx.dcSer_holo`**: holomorphic on `MDom σ₀ j j S` with one modulus (`Cx.series_hasDeriv`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxMertensId
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

namespace Cx

/-- **Polynomial size** `|c(n)| ≤ C(n+1)^{σ₀}`. -/
abbrev CBnd (c : Nat → Cx) (σ0 : R) (C : Nat) : Prop :=
  ∀ n, R.Le (norm (c n)) (R.ofQ (mq C) * R.rpowNeg (-σ0) n)

section
variable (c : Nat → Cx)

/-- `c(n)Δₙ(s)`. -/
def dcT (s : Cx) (n : Nat) : Cx := c n * delT s n

theorem dcT_bound {σ0 : R} {C S : Nat} (hM : CBnd c σ0 C) {s : Cx} (hS : R.Le (norm s) (R.ofQ (mq S))) (n : Nat) :
    R.Le (norm (dcT c s n)) (R.ofQ (mq (C * dKm S)) * R.rpowNeg (-σ0 + (s.re + R.ofQ 1)) n) := by
  have h := R.le_trans (norm_mul_le _ _) (rmul_le2 (hM n) (delT_bound hS n)
    (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.rpow_nonneg _ _)) (norm_nonneg _))
  refine R.le_trans h (R.le_of_eqv (R.eqv_trans ?_ (R.mul_respects (R.eqv_refl _) (rpow_mul_eqv (-σ0) (s.re + R.ofQ 1) n))))
  exact RE.eqv [R.rpowNeg (-σ0) n, R.rpowNeg (s.re + R.ofQ 1) n]
    (e1 := .mul (.mul (.const (mq C)) (.var 0)) (.mul (.const (mq (dKm S))) (.var 1)))
    (e2 := .mul (.const (mq (C * dKm S))) (.mul (.var 0) (.var 1))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt]; push_cast; iring

theorem dcT_dbound {σ0 : R} {C S j : Nat} (hM : CBnd c σ0 C) {s : Cx} (hS : R.Le (norm s) (R.ofQ (mq S)))
    (hσ : R.Le (σ0 + R.ofQ (invSucc j)) s.re) : DBound (dcT c s) (C * dKm S) j := fun n =>
  R.le_trans (dcT_bound c hM hS n) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.rpow_anti (R.le_trans
    (R.le_of_eqv (RE.eqv [σ0] (e1 := .add (.const 1) (.const (invSucc j)))
      (e2 := .add (.neg (.var 0)) (.add (.add (.var 0) (.const (invSucc j))) (.const 1))) fun v => by qringc))
    (R.add_le_add (R.le_refl _) (R.add_le_add hσ (R.le_refl _)))) n))

/-- **`Σ c(n)Δₙ(s)`.** -/
def dcSer {σ0 : R} {C S j : Nat} (hM : CBnd c σ0 C) {s : Cx} (hS : R.Le (norm s) (R.ofQ (mq S)))
    (hσ : R.Le (σ0 + R.ofQ (invSucc j)) s.re) : Cx :=
  dLim (dcT c s) (dcT_dbound c hM hS hσ)

theorem dcSer_resp {σ0 : R} {C S S' j j' : Nat} (hM : CBnd c σ0 C) {a b : Cx}
    (ha : R.Le (norm a) (R.ofQ (mq S))) (hσa : R.Le (σ0 + R.ofQ (invSucc j)) a.re)
    (hb : R.Le (norm b) (R.ofQ (mq S'))) (hσb : R.Le (σ0 + R.ofQ (invSucc j')) b.re) (h : Eqv a b) :
    Eqv (dcSer c hM ha hσa) (dcSer c hM hb hσb) :=
  dLim_congr _ _ fun n => mul_respects (eqv_refl _)
    (add_respects (npow_respects h n) (neg_respects (npow_respects h (n + 1))))

theorem dcD_dbound {σ0 : R} {C j j' S : Nat} (hM : CBnd c σ0 C) {s : Cx} (hs : MDom σ0 j j' S s) :
    DBound (fun n => c n * delD s n) (C * dDK j S) j' := fun n => by
  have h := R.le_trans (norm_mul_le _ _) (rmul_le2 (hM n) (delD_bound (j := j) hs.2 n)
    (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.rpow_nonneg _ _)) (norm_nonneg _))
  refine R.le_trans h (R.le_trans (R.le_of_eqv ?_) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (mertens_conv hs.1 n)))
  exact RE.eqv [R.rpowNeg (-σ0) n, R.exp (-(s.re * R.lnat n)) * R.exp (R.ofQ (invSucc (2 * j + 1)) * R.lnat n) * R.ofQ (invSucc n)]
    (e1 := .mul (.mul (.const (mq C)) (.var 0)) (.mul (.const (mq (dDK j S))) (.var 1)))
    (e2 := .mul (.const (mq (C * dDK j S))) (.mul (.var 0) (.var 1))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt]; push_cast; iring

theorem dcT_rem {σ0 : R} {C j j' S : Nat} (hM : CBnd c σ0 C) (n : Nat) (s h : Cx) (hs : MDom σ0 j j' S s)
    (hsh : MDom σ0 j j' S (s + h)) (hh : R.Le (norm h) (R.ofQ (invSucc (4 * j + 3)))) :
    R.Le (norm (dcT c (s + h) n + -dcT c s n + -((c n * delD s n) * h)))
      ((norm h * norm h * R.ofQ (mq (C * dRK j S))) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j')) n) := by
  have hr := delT_rem (j := j) hs.2 hsh.2 hh n
  have h1 := R.le_trans (R.le_of_eqv (norm_respects (cfac_alg _ _ _ _ _))) (R.le_trans (norm_mul_le _ _)
    (rmul_le2 (hM n) hr (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.rpow_nonneg _ _)) (norm_nonneg _)))
  refine R.le_trans h1 (R.le_trans (R.le_of_eqv ?_) (R.mul_le_mul_left' (R.mul_nonneg (R.mul_self_nonneg _)
    (R.ofQ_le (ofInt_nonneg _))) (mertens_conv hs.1 n)))
  exact RE.eqv [R.rpowNeg (-σ0) n, norm h, R.exp (-(s.re * R.lnat n)) * R.exp (R.ofQ (invSucc (2 * j + 1)) * R.lnat n) * R.ofQ (invSucc n)]
    (e1 := .mul (.mul (.const (mq C)) (.var 0)) (.mul (.const (mq (dRK j S))) (.mul (.mul (.var 1) (.var 1)) (.var 2))))
    (e2 := .mul (.mul (.mul (.var 1) (.var 1)) (.const (mq (C * dRK j S)))) (.mul (.var 0) (.var 2))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt]; push_cast; iring

theorem dcSer_hasDeriv {σ0 : R} {C : Nat} (hM : CBnd c σ0 C) (j j' S : Nat) :
    HasDerivOnD (MDom σ0 j j' S)
      (fun s hs => sF (fun n s => dcT c s n) (fun s hs => dcT_dbound c hM hs.2 (mdom_re hs)) s hs)
      (fun s hs => sF' (fun n s => c n * delD s n) (fun s hs => dcD_dbound c hM hs) s hs)
      (fun k => C * dRK j S * (j' + 2) * (k + 1) + (4 * j + 3)) :=
  series_hasDeriv (fun n s => dcT c s n) (fun n s => c n * delD s n)
    (fun s hs => dcT_dbound c hM hs.2 (mdom_re hs)) (fun s hs => dcD_dbound c hM hs)
    (fun n s h hs hsh hh => dcT_rem c hM n s h hs hsh hh)

/-- **`Σ c(n)Δₙ` is holomorphic on `MDom`.** -/
theorem dcSer_holo {σ0 : R} {C : Nat} (hM : CBnd c σ0 C) (j S : Nat) :
    HoloOn (MDom σ0 j j S) (fun _ hs => dcSer c hM hs.2 (mdom_re (j := j) hs)) :=
  HoloOn.of (dcSer_hasDeriv c hM j j S) (fun _ _ => dLim_bd _) (fun _ _ => dLim_bd _)

end

end Cx

end TDLean.Constructive
