/-
  TDLean.Constructive.CxLchDef -- **W1330: Dirichlet series with coefficient data, continued by Abel summation**
  (Dirichlet L-function layer, rung L1a).

  UNCONDITIONAL STATEMENTS ABOUT DIRICHLET SERIES BUILT FROM EXPLICIT COEFFICIENT DATA. RH and GRH are open; nothing
  here is about zeros. Coefficients `a : Nat → Cx` are data; `a n` is the coefficient of `(n+1)^{−s}` (`Cx.npow`).
  * `Cx.lchA a N = Σ_{k ≤ N} a k` (partial sums), `Cx.LchPSB a σ₀ C`: `‖A(N)‖ ≤ C (N+1)^{σ₀}` for all `N`;
  * `Cx.lchV a s n = A(n)·Δₙ(s)`, `Δₙ = (n+1)^{−s} − (n+2)^{−s}` (`Cx.delT`), **`Cx.lchV_dbound`**: summable on
    `Re s ≥ σ₀ + 1/(j+1)`, `‖s‖ ≤ S`; **`Cx.lchL`** `= Σ A(n)Δₙ(s)` (the continuation, Abel form);
  * **`Cx.lch_abel`**: `Σ_{n ≤ N} a n (n+1)^{−s} = A(N)(N+1)^{−s} + Σ_{n<N} A(n)Δₙ(s)` (finite, exact);
  * `Cx.lchD` `= Σ a n (n+1)^{−s}` on `Re s ≥ 1 + 1/(j+1)` for `‖a n‖ ≤ B` (the Dirichlet series), and
    **`Cx.lchL_eq`**: on the overlap `lchL = lchD` — the Abel form continues the Dirichlet series;
  * `Cx.lchL_bd`: `‖L(s, a)‖ ≤ C·dKm(S)·(j+2) + 2` (crude: `dKm` grows like `e^S`; sharp bounds are W1332);
  * `Cx.lchL_eqv`: the value respects equality of `s` and ignores the witnesses.
  With `σ₀ = 0` (bounded partial sums, e.g. a periodic sequence of mean zero, W1331) this is `L(s, a)` on `Re s > 0`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxMertensSeries
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

namespace Cx

/-- **Partial sums** `A(N) = Σ_{k ≤ N} a k`. -/
def lchA (a : Nat → Cx) (N : Nat) : Cx := esum a (N + 1)

/-- **A partial-sum bound**: `‖A(N)‖ ≤ C (N+1)^{σ₀}`. -/
abbrev LchPSB (a : Nat → Cx) (σ0 : R) (C : Nat) : Prop :=
  ∀ n, R.Le (norm (lchA a n)) (R.ofQ (mq C) * R.rpowNeg (-σ0) n)

/-- The Abel terms `A(n)Δₙ(s)`. -/
def lchV (a : Nat → Cx) (s : Cx) (n : Nat) : Cx := lchA a n * delT s n

theorem lchV_bound {a : Nat → Cx} {σ0 : R} {C S : Nat} (hA : LchPSB a σ0 C) {s : Cx}
    (hS : R.Le (norm s) (R.ofQ (mq S))) (n : Nat) :
    R.Le (norm (lchV a s n)) (R.ofQ (mq (C * dKm S)) * R.rpowNeg (-σ0 + (s.re + R.ofQ 1)) n) := by
  have h := R.le_trans (norm_mul_le _ _) (rmul_le2 (hA n) (delT_bound hS n)
    (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.rpow_nonneg _ _)) (norm_nonneg _))
  refine R.le_trans h (R.le_of_eqv (R.eqv_trans ?_ (R.mul_respects (R.eqv_refl _)
    (rpow_mul_eqv (-σ0) (s.re + R.ofQ 1) n))))
  exact RE.eqv [R.rpowNeg (-σ0) n, R.rpowNeg (s.re + R.ofQ 1) n]
    (e1 := .mul (.mul (.const (mq C)) (.var 0)) (.mul (.const (mq (dKm S))) (.var 1)))
    (e2 := .mul (.const (mq (C * dKm S))) (.mul (.var 0) (.var 1))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt]; push_cast; iring

/-- **The Abel terms are summable** on `Re s ≥ σ₀ + 1/(j+1)`, `‖s‖ ≤ S`. -/
theorem lchV_dbound {a : Nat → Cx} {σ0 : R} {C S j : Nat} (hA : LchPSB a σ0 C) {s : Cx}
    (hS : R.Le (norm s) (R.ofQ (mq S))) (hσ : R.Le (σ0 + R.ofQ (invSucc j)) s.re) :
    DBound (lchV a s) (C * dKm S) j := fun n =>
  R.le_trans (lchV_bound hA hS n) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.rpow_anti (R.le_trans
    (R.le_of_eqv (RE.eqv [σ0] (e1 := .add (.const 1) (.const (invSucc j)))
      (e2 := .add (.neg (.var 0)) (.add (.add (.var 0) (.const (invSucc j))) (.const 1))) fun v => by qringc))
    (R.add_le_add (R.le_refl _) (R.add_le_add hσ (R.le_refl _)))) n))

/-- **`L(s, a) = Σ A(n)Δₙ(s)`** on `Re s ≥ σ₀ + 1/(j+1)`, `‖s‖ ≤ S` (the Abel-summed continuation). -/
def lchL {a : Nat → Cx} {σ0 : R} {C S j : Nat} (hA : LchPSB a σ0 C) {s : Cx}
    (hS : R.Le (norm s) (R.ofQ (mq S))) (hσ : R.Le (σ0 + R.ofQ (invSucc j)) s.re) : Cx :=
  dLim (lchV a s) (lchV_dbound hA hS hσ)

theorem lchV_respects (a : Nat → Cx) {s s' : Cx} (h : Eqv s s') (n : Nat) : Eqv (lchV a s n) (lchV a s' n) :=
  mul_respects (eqv_refl _) (add_respects (npow_respects h n) (neg_respects (npow_respects h (n + 1))))

/-- **`L(s, a)` respects equality and ignores the witnesses** (also the bound data `C`, `S`, `j`). -/
theorem lchL_eqv {a : Nat → Cx} {σ0 σ0' : R} {C C' S S' j j' : Nat} (hA : LchPSB a σ0 C) (hA' : LchPSB a σ0' C')
    {s s' : Cx} (hS : R.Le (norm s) (R.ofQ (mq S))) (hσ : R.Le (σ0 + R.ofQ (invSucc j)) s.re)
    (hS' : R.Le (norm s') (R.ofQ (mq S'))) (hσ' : R.Le (σ0' + R.ofQ (invSucc j')) s'.re) (h : Eqv s s') :
    Eqv (lchL hA hS hσ) (lchL hA' hS' hσ') :=
  CauchySeq.lim_eqv _ _ (dsum_respects (fun n => lchV_respects a h n))

/-- **The crude bound** `‖L(s, a)‖ ≤ C·dKm(S)·(j+2) + 2`. -/
theorem lchL_bd {a : Nat → Cx} {σ0 : R} {C S j : Nat} (hA : LchPSB a σ0 C) {s : Cx}
    (hS : R.Le (norm s) (R.ofQ (mq S))) (hσ : R.Le (σ0 + R.ofQ (invSucc j)) s.re) :
    R.Le (norm (lchL hA hS hσ)) (R.ofQ (mq (C * dKm S * (j + 2) + 2))) :=
  dLim_bd _

/-! ## Abel summation -/

/-- The Dirichlet-series terms `a n (n+1)^{−s}`. -/
def lchT (a : Nat → Cx) (s : Cx) (n : Nat) : Cx := a n * npow s n

theorem lch_abel0 (x P : Cx) :
    Eqv (ofR (R.ofQ 0) + x * P) ((ofR (R.ofQ 0) + x) * P + ofR (R.ofQ 0)) :=
  eqv_trans (zero_add' _) (eqv_trans (mul_respects (eqv_symm (zero_add' _)) (eqv_refl _)) (add_zero' _))

/-- **Abel summation**: `Σ_{n ≤ N} a n (n+1)^{−s} = A(N)(N+1)^{−s} + Σ_{n<N} A(n)Δₙ(s)`. -/
theorem lch_abel (a : Nat → Cx) (s : Cx) : ∀ N, Eqv (esum (lchT a s) (N + 1))
    (lchA a N * npow s N + esum (lchV a s) N)
  | 0 => lch_abel0 (a 0) (npow s 0)
  | N + 1 => eqv_trans (add_respects (lch_abel a s N) (eqv_refl _)) (I2_alg _ _ _ _ _)

/-! ## The Dirichlet series on `Re s > 1` and the agreement -/

theorem lchT_dbound {a : Nat → Cx} {B : Nat} (ha : ∀ n, R.Le (norm (a n)) (R.ofQ (mq B))) {j : Nat} {s : Cx}
    (hs : ZHalf j s) : DBound (lchT a s) (B * 2) j := fun m =>
  R.le_trans (norm_mul_le_of (ha m)) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
    (npow_dbound hs m)) (R.le_of_eqv (RE.eqv [R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j)) m]
      (e1 := .mul (.const (mq B)) (.mul (.const (mq 2)) (.var 0))) (e2 := .mul (.const (mq (B * 2))) (.var 0))
      fun v => by simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt]; push_cast; iring)))

/-- **The Dirichlet series `Σ a n (n+1)^{−s}`** on `Re s ≥ 1 + 1/(j+1)`, for `‖a n‖ ≤ B`. -/
def lchD {a : Nat → Cx} {B : Nat} (ha : ∀ n, R.Le (norm (a n)) (R.ofQ (mq B))) {j : Nat} {s : Cx}
    (hs : ZHalf j s) : Cx :=
  dLim (lchT a s) (lchT_dbound ha hs)

/-- The boundary term `A(N)(N+1)^{−s}` is at most `2C/(k+1)` once `(k+1)^{j+1} ≤ N+1`. -/
theorem lch_bdry {a : Nat → Cx} {σ0 : R} {C j : Nat} (hA : LchPSB a σ0 C) {s : Cx}
    (hσ : R.Le (σ0 + R.ofQ (invSucc j)) s.re) {k N : Nat} (hN : (k + 1) ^ (j + 1) ≤ N + 1) :
    R.Le (norm (lchA a N * npow s N)) (R.ofQ (mq (2 * C) * invSucc k)) := by
  have h := R.le_trans (norm_mul_le _ _) (rmul_le2 (hA N) (norm_npow_le s N)
    (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.rpow_nonneg _ _)) (norm_nonneg _))
  have hr : R.Le (R.rpowNeg (-σ0 + s.re) N) (R.ofQ (invSucc k)) :=
    R.le_trans (R.rpow_anti (R.le_trans (R.le_of_eqv (RE.eqv [σ0] (e1 := .const (invSucc j))
      (e2 := .add (.neg (.var 0)) (.add (.var 0) (.const (invSucc j)))) fun v => by qringc))
        (R.add_le_add (R.le_refl _) hσ)) N) (R.rpow_small j k N hN)
  refine R.le_trans h (R.le_trans (R.le_of_eqv ?_) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hr)
    (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq (2 * C))) (.const (invSucc k)))
      (e2 := .const (mq (2 * C) * invSucc k)) fun _ => Q.eqv_refl _))))
  refine R.eqv_trans ?_ (R.mul_respects (R.eqv_refl _) (rpow_mul_eqv (-σ0) s.re N))
  exact RE.eqv [R.rpowNeg (-σ0) N, R.rpowNeg s.re N]
    (e1 := .mul (.mul (.const (mq C)) (.var 0)) (.mul (.const (mq 2)) (.var 1)))
    (e2 := .mul (.const (mq (2 * C))) (.mul (.var 0) (.var 1))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt]; push_cast; iring

/-- **The continuation agrees with the Dirichlet series**: on `Re s ≥ 1 + 1/(j'+1)` (and `Re s ≥ σ₀ + 1/(j+1)`),
  `Σ A(n)Δₙ(s) = Σ a n (n+1)^{−s}`. -/
theorem lchL_eq {a : Nat → Cx} {σ0 : R} {B C S j j' : Nat} (hA : LchPSB a σ0 C)
    (ha : ∀ n, R.Le (norm (a n)) (R.ofQ (mq B))) {s : Cx} (hS : R.Le (norm s) (R.ofQ (mq S)))
    (hσ : R.Le (σ0 + R.ofQ (invSucc j)) s.re) (hs : ZHalf j' s) :
    Eqv (lchL hA hS hσ) (lchD ha hs) := by
  refine eqv_of_norm_sub (R.le_of_le_add_small (c := 4 + 2 * C) fun k => ?_)
  obtain ⟨N, h1, h2, h3⟩ : ∃ N, dμ (C * dKm S) j k ≤ N ∧ dμ (B * 2) j' k ≤ N + 1 ∧
      (k + 1) ^ (j + 1) ≤ N + 1 + 1 :=
    ⟨dμ (C * dKm S) j k + dμ (B * 2) j' k + (k + 1) ^ (j + 1), by omega, by omega, by omega⟩
  have hV := dLim_spec (lchV_dbound hA hS hσ) k N h1
  have hU := dLim_spec (lchT_dbound ha hs) k (N + 1) h2
  have hB := lch_bdry hA hσ h3
  have hX : Eqv (dsum (lchV a s) N) (dsum (lchT a s) (N + 1) + -(lchA a (N + 1) * npow s (N + 1))) := by
    refine eqv_trans (dsum_esum _ N) ?_
    refine eqv_trans ?_ (add_respects (eqv_symm (dsum_esum _ (N + 1))) (eqv_refl _))
    refine eqv_trans ?_ (add_respects (eqv_symm (lch_abel a s (N + 1))) (eqv_refl _))
    exact ⟨RE.eqv [(esum (lchV a s) (N + 1)).re, (lchA a (N + 1) * npow s (N + 1)).re]
        (e1 := .var 0) (e2 := .add (.add (.var 1) (.var 0)) (.neg (.var 1))) fun v => by qringc,
      RE.eqv [(esum (lchV a s) (N + 1)).im, (lchA a (N + 1) * npow s (N + 1)).im]
        (e1 := .var 0) (e2 := .add (.add (.var 1) (.var 0)) (.neg (.var 1))) fun v => by qringc⟩
  refine R.le_trans (R.le_of_eqv (norm_respects (v3_alg _ _ _ _ _ hX))) (R.le_trans (norm_add_le _ _) (R.le_trans
    (R.add_le_add (R.le_trans (norm_add_le _ _) (R.add_le_add (R.le_of_eqv_of_le (norm_neg _) hV) hU))
      (R.le_of_eqv_of_le (norm_neg _) hB)) (R.le_of_eqv ?_)))
  exact RE.eqv [] (e1 := .add (.add (.const (invSucc k + invSucc k)) (.const (invSucc k + invSucc k)))
      (.const (mq (2 * C) * invSucc k)))
    (e2 := .add (.const 0) (.const (ofInt ((4 + 2 * C : Nat) : Int) * invSucc k))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt, invSucc,
        show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; iring

end Cx

end TDLean.Constructive
