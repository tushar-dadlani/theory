/-
  TDLean.Constructive.CxLam341 -- **W287: the 3–4–1 inequality for `−ζ′/ζ`**.

  With `L(s) = Σ Λ(n) n^{−s} = −ζ′(s)/ζ(s)` (`Cx.Lam`, `Cx.Lam_zeta`), on `Re s = σ ≥ 1 + 1/(j+1)`:
  **`3 Re L(σ) + 4 Re L(σ + iτ) + Re L(σ + 2iτ) ≥ 0`** (`Cx.lam_341`).

  Each term is `Λ(n) n^{−σ} (3 + 4 cos θ + cos 2θ)` with `θ = −τ log n` (`Cx.lam_re`, `Cx.lam341_term`),
  and `3 + 4 cos θ + cos 2θ = 2(1 + cos θ)² ≥ 0` (`R.three_four_one_term`); the partial sums inherit it
  (`Cx.dsum_341`) and the three series have the same modulus, so the limits do too. This is the
  log-derivative form used for the `c/log t` zero-free region (the form of `Cx.contra341` is for `|ζ|`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxLambdaSeries
import TDLean.Constructive.ThreeFourOne
import TDLean.Constructive.CxZetaLine
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

macro "qr34" : tactic =>
  `(tactic| (simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
    mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
    show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl,
    show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl, show (4 : Q).num = 4 from rfl,
    show (4 : Q).den = 1 from rfl]; try (first | iring | (push_cast; iring)); try simp))

/-- **The real part of a term**: `Re(Λ(n) n^{−σ−iτ}) = Λ(n) · e^{−σ log n} · cos(−τ log n)`. -/
theorem lam_re (σ τ : R) (d : Nat) :
    R.Eqv (lamT ⟨σ, τ⟩ d).re (R.vonM (d + 1) * (R.exp (-(σ * R.lnat d)) * R.cos (-(τ * R.lnat d)))) := by
  have er : R.Eqv (-(⟨σ, τ⟩ * ofR (R.lnat d) : Cx)).re (-(σ * R.lnat d)) :=
    RE.eqv [σ, τ, R.lnat d] (e1 := .neg (.add (.mul (.var 0) (.var 2))
      (.neg (.mul (.var 1) (.const 0))))) (e2 := .neg (.mul (.var 0) (.var 2))) fun v => by qr34
  have ei : R.Eqv (-(⟨σ, τ⟩ * ofR (R.lnat d) : Cx)).im (-(τ * R.lnat d)) :=
    RE.eqv [σ, τ, R.lnat d] (e1 := .neg (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.var 2))))
      (e2 := .neg (.mul (.var 1) (.var 2))) fun v => by qr34
  refine R.eqv_trans (RE.eqv [R.vonM (d + 1), (npow ⟨σ, τ⟩ d).re, (npow ⟨σ, τ⟩ d).im]
    (e1 := .add (.mul (.var 0) (.var 1)) (.neg (.mul (.const 0) (.var 2)))) (e2 := .mul (.var 0) (.var 1))
    fun v => by qr34) (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.exp_respects er) (R.cos_respects ei)))

/-- **One term of 3–4–1.** -/
theorem lam341_term (σ τ : R) (d : Nat) :
    R.Le (R.ofQ 0) (R.ofQ 3 * (lamT ⟨σ, R.ofQ 0⟩ d).re + R.ofQ 4 * (lamT ⟨σ, τ⟩ d).re + (lamT ⟨σ, τ + τ⟩ d).re) := by
  have hc0 : R.Eqv (R.cos (-(R.ofQ 0 * R.lnat d))) (R.ofQ 1) :=
    R.eqv_trans (R.cos_respects (RE.eqv [R.lnat d] (e1 := .neg (.mul (.const 0) (.var 0))) (e2 := .const 0)
      fun v => by qr34)) R.cos_zero
  have h1 : R.Eqv (R.cos (-(τ * R.lnat d))) (R.cosk (-(τ * R.lnat d)) 1) :=
    R.cos_respects (RE.eqv [τ * R.lnat d] (e1 := .neg (.var 0)) (e2 := .mul (.const (mq 1)) (.neg (.var 0)))
      fun v => by qr34)
  have h2 : R.Eqv (R.cos (-((τ + τ) * R.lnat d))) (R.cosk (-(τ * R.lnat d) + -(τ * R.lnat d)) 1) :=
    R.cos_respects (RE.eqv [τ, R.lnat d] (e1 := .neg (.mul (.add (.var 0) (.var 0)) (.var 1)))
      (e2 := .mul (.const (mq 1)) (.add (.neg (.mul (.var 0) (.var 1))) (.neg (.mul (.var 0) (.var 1)))))
      fun v => by qr34)
  have hX := R.three_four_one_term (-(τ * R.lnat d)) 1
  have hP := R.mul_nonneg (R.mul_nonneg (R.vonM_nonneg (d + 1)) (R.exp_nonneg (-(σ * R.lnat d)))) hX
  refine R.le_of_le_of_eqv hP (R.eqv_symm ?_)
  refine R.eqv_trans (R.add_respects (R.add_respects (R.mul_respects (R.eqv_refl _) (R.eqv_trans (lam_re σ _ d)
    (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _) hc0)))) (R.mul_respects (R.eqv_refl _)
      (R.eqv_trans (lam_re σ τ d) (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _) h1)))))
    (R.eqv_trans (lam_re σ (τ + τ) d) (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _) h2)))) ?_
  exact RE.eqv [R.vonM (d + 1), R.exp (-(σ * R.lnat d)), R.cosk (-(τ * R.lnat d)) 1,
      R.cosk (-(τ * R.lnat d) + -(τ * R.lnat d)) 1]
    (e1 := .add (.add (.mul (.const 3) (.mul (.var 0) (.mul (.var 1) (.const 1))))
      (.mul (.const 4) (.mul (.var 0) (.mul (.var 1) (.var 2))))) (.mul (.var 0) (.mul (.var 1) (.var 3))))
    (e2 := .mul (.mul (.var 0) (.var 1)) (.add (.add (.const 3) (.mul (.const 4) (.var 2))) (.var 3)))
    fun v => by qr34

/-- **3–4–1 for partial sums.** -/
theorem dsum_341 {f0 f1 f2 : Nat → Cx}
    (h : ∀ d, R.Le (R.ofQ 0) (R.ofQ 3 * (f0 d).re + R.ofQ 4 * (f1 d).re + (f2 d).re)) :
    ∀ N, R.Le (R.ofQ 0) (R.ofQ 3 * (dsum f0 N).re + R.ofQ 4 * (dsum f1 N).re + (dsum f2 N).re)
  | 0 => h 0
  | N + 1 => R.le_of_le_of_eqv (R.add_nonneg' (dsum_341 h N) (h (N + 1))) (RE.eqv
      [(dsum f0 N).re, (dsum f1 N).re, (dsum f2 N).re, (f0 (N + 1)).re, (f1 (N + 1)).re, (f2 (N + 1)).re]
      (e1 := .add (.add (.add (.mul (.const 3) (.var 0)) (.mul (.const 4) (.var 1))) (.var 2))
        (.add (.add (.mul (.const 3) (.var 3)) (.mul (.const 4) (.var 4))) (.var 5)))
      (e2 := .add (.add (.mul (.const 3) (.add (.var 0) (.var 3))) (.mul (.const 4) (.add (.var 1) (.var 4))))
        (.add (.var 2) (.var 5))) fun v => by qr34)

/-- A real part within `e` of a limit. -/
theorem re_le_of_norm {z w : Cx} {e : Q} (h : R.Le (norm (z + -w)) (R.ofQ e)) : R.Le z.re (w.re + R.ofQ e) :=
  have h1 : R.Le (z + -w).re (R.ofQ e) := R.le_trans (R.le_abs_self' (z + -w).re) (R.le_trans (abs_re_le (z + -w)) h)
  have h2 : R.Le (w.re + (z.re + -w.re)) (w.re + R.ofQ e) := R.add_le_add (R.le_refl w.re) h1
  R.le_trans (R.le_of_eqv (RE.eqv [z.re, w.re] (e1 := .var 0) (e2 := .add (.var 1) (.add (.var 0) (.neg (.var 1))))
    fun v => by qr34)) h2

/-- **3–4–1 for `L = −ζ′/ζ`**: `3 Re L(σ) + 4 Re L(σ + iτ) + Re L(σ + 2iτ) ≥ 0` on `σ ≥ 1 + 1/(j+1)`. -/
theorem lam_341 {j : Nat} {σ : R} (hσ : R.Le (R.ofQ 1 + R.ofQ (invSucc j)) σ) (τ : R) :
    R.Le (R.ofQ 0) (R.ofQ 3 * (Lam j ⟨σ, R.ofQ 0⟩ hσ).re + R.ofQ 4 * (Lam j ⟨σ, τ⟩ hσ).re +
      (Lam j ⟨σ, τ + τ⟩ hσ).re) := by
  refine R.le_of_le_add_small (c := 16) fun k => ?_
  have p := dsum_341 (lam341_term σ τ) (dμ (2 * (8 * j + 8)) (2 * j + 1) k)
  have a0 := re_le_of_norm ((dSeq (lamT ⟨σ, R.ofQ 0⟩) _ _ (lamT_bound (s := ⟨σ, R.ofQ 0⟩) hσ)).lim_spec k _ (Nat.le_refl _))
  have a1 := re_le_of_norm ((dSeq (lamT ⟨σ, τ⟩) _ _ (lamT_bound (s := ⟨σ, τ⟩) hσ)).lim_spec k _ (Nat.le_refl _))
  have a2 := re_le_of_norm ((dSeq (lamT ⟨σ, τ + τ⟩) _ _ (lamT_bound (s := ⟨σ, τ + τ⟩) hσ)).lim_spec k _ (Nat.le_refl _))
  refine R.le_trans p (R.le_trans (R.add_le_add (R.add_le_add (R.mul_le_mul_ofQ (by decide) a0)
    (R.mul_le_mul_ofQ (by decide) a1)) a2) (R.le_of_eqv ?_))
  exact RE.eqv [(Lam j ⟨σ, R.ofQ 0⟩ hσ).re, (Lam j ⟨σ, τ⟩ hσ).re, (Lam j ⟨σ, τ + τ⟩ hσ).re]
    (e1 := .add (.add (.mul (.const 3) (.add (.var 0) (.const (invSucc k + invSucc k))))
      (.mul (.const 4) (.add (.var 1) (.const (invSucc k + invSucc k))))) (.add (.var 2) (.const (invSucc k + invSucc k))))
    (e2 := .add (.add (.add (.mul (.const 3) (.var 0)) (.mul (.const 4) (.var 1))) (.var 2))
      (.const (ofInt ((16 : Nat) : Int) * invSucc k))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, ofInt, invSucc,
          Int.natCast_mul, show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl,
          show (4 : Q).num = 4 from rfl, show (4 : Q).den = 1 from rfl]; first | iring | (push_cast; iring)

end Cx

end TDLean.Constructive
