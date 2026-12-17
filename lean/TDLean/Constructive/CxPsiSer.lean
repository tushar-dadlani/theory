/-
  TDLean.Constructive.CxPsiSer -- **W428: `Σ (ψ(n+1) − (n+1))Δₙ(s) = −ζ′/ζ − ζ`**.

  With `c(n) = ψ(n+1) − (n+1)` (`Cx.cψ`), the partial sums of `b(d) = Λ(d+1) − 1`:
  * `Cx.abel_psi`: Abel summation `Σ_{d≤N} b(d)(d+1)^{−s} = c(N)(N+1)^{−s} + Σ_{n<N} c(n)Δₙ(s)`;
  * **`Cx.psiSer_eq`**: under `|c(n)| ≤ C(n+1)^θ`, on `Re s > 1`: **`Σ c(n)Δₙ(s) = Σ Λ(n)n^{−s} − ζ(s)`**.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxGenSer
import TDLean.Constructive.CxLogDerivG
import TDLean.Constructive.CxPsiDiff
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- `c(n) = ψ(n+1) − (n+1)`. -/
def cψ (n : Nat) : Cx := ofR (psiN n + -R.ofQ (mq (n + 1)))

/-- `b(d) = Λ(d+1) − 1`. -/
def bψ (d : Nat) : Cx := ofR (R.vonM (d + 1) + -R.ofQ 1)

theorem cψ_zero : Eqv (cψ 0) (bψ 0) :=
  ⟨RE.eqv [R.vonM 1] (e1 := .add (.var 0) (.neg (.const (mq (0 + 1))))) (e2 := .add (.var 0) (.neg (.const 1)))
    fun v => by simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [add_num, add_den, neg_num, neg_den,
      show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring, R.eqv_refl _⟩

theorem cψ_succ (N : Nat) : Eqv (cψ (N + 1)) (cψ N + bψ (N + 1)) := by
  constructor
  · show R.Eqv (rs (fun d => R.vonM (d + 1)) N + R.vonM (N + 1 + 1) + -R.ofQ (mq (N + 1 + 1)))
      (rs (fun d => R.vonM (d + 1)) N + -R.ofQ (mq (N + 1)) + (R.vonM (N + 1 + 1) + -R.ofQ 1))
    generalize rs (fun d => R.vonM (d + 1)) N = a
    generalize R.vonM (N + 1 + 1) = b
    exact RE.eqv [a, b] (e1 := .add (.add (.var 0) (.var 1)) (.neg (.const (mq (N + 1 + 1)))))
      (e2 := .add (.add (.var 0) (.neg (.const (mq (N + 1))))) (.add (.var 1) (.neg (.const 1)))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [add_num, add_den, neg_num, neg_den,
          show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring
  · show R.Eqv (R.ofQ 0) (R.ofQ 0 + R.ofQ 0)
    exact RE.eqv [] (e1 := .const 0) (e2 := .add (.const 0) (.const 0)) fun _ => by qr2

/-- **Abel summation for `Λ − 1`.** -/
theorem abel_psi (s : Cx) : ∀ N, Eqv (esum (fun d => bψ d * npow s d) (N + 1)) (cψ N * npow s N + esum (dcT cψ s) N)
  | 0 => by
    show Eqv (ofR (R.ofQ 0) + bψ 0 * npow s 0) (cψ 0 * npow s 0 + ofR (R.ofQ 0))
    exact eqv_trans (zero_add' _) (eqv_trans (mul_respects (eqv_symm cψ_zero) (eqv_refl _)) (add_zero' _))
  | N + 1 => by
    show Eqv (esum (fun d => bψ d * npow s d) (N + 1) + bψ (N + 1) * npow s (N + 1))
      (cψ (N + 1) * npow s (N + 1) + (esum (dcT cψ s) N + dcT cψ s N))
    refine eqv_trans (add_respects (abel_psi s N) (eqv_refl _)) (eqv_trans (I2_alg _ _ _ _ _) ?_)
    exact add_respects (mul_respects (eqv_symm (cψ_succ N)) (eqv_refl _)) (eqv_refl _)

theorem bψ_lam (s : Cx) (d : Nat) : Eqv (bψ d * npow s d) (lamT s d + -npow s d) :=
  ⟨RE.eqv [R.vonM (d + 1), (npow s d).re, (npow s d).im]
    (e1 := .add (.mul (.add (.var 0) (.neg (.const 1))) (.var 1)) (.neg (.mul (.const 0) (.var 2))))
    (e2 := .add (.add (.mul (.var 0) (.var 1)) (.neg (.mul (.const 0) (.var 2)))) (.neg (.var 1))) fun v => by qr2,
   RE.eqv [R.vonM (d + 1), (npow s d).re, (npow s d).im]
    (e1 := .add (.mul (.add (.var 0) (.neg (.const 1))) (.var 2)) (.mul (.const 0) (.var 1)))
    (e2 := .add (.add (.mul (.var 0) (.var 2)) (.mul (.const 0) (.var 1))) (.neg (.var 2))) fun v => by qr2⟩

theorem esum_sub (f g : Nat → Cx) : ∀ N, Eqv (esum (fun d => f d + -g d) N) (esum f N + -esum g N)
  | 0 => ⟨RE.eqv [] (e1 := .const 0) (e2 := .add (.const 0) (.neg (.const 0))) fun _ => by qr2,
      RE.eqv [] (e1 := .const 0) (e2 := .add (.const 0) (.neg (.const 0))) fun _ => by qr2⟩
  | N + 1 => by
    show Eqv (esum (fun d => f d + -g d) N + (f N + -g N)) ((esum f N + f N) + -(esum g N + g N))
    refine eqv_trans (add_respects (esum_sub f g N) (eqv_refl _)) ?_
    exact ⟨RE.eqv [(esum f N).re, (esum g N).re, (f N).re, (g N).re]
        (e1 := .add (.add (.var 0) (.neg (.var 1))) (.add (.var 2) (.neg (.var 3))))
        (e2 := .add (.add (.var 0) (.var 2)) (.neg (.add (.var 1) (.var 3)))) fun v => by qr2,
      RE.eqv [(esum f N).im, (esum g N).im, (f N).im, (g N).im]
        (e1 := .add (.add (.var 0) (.neg (.var 1))) (.add (.var 2) (.neg (.var 3))))
        (e2 := .add (.add (.var 0) (.var 2)) (.neg (.add (.var 1) (.var 3)))) fun v => by qr2⟩

theorem zsum_dsum2 (s : Cx) : ∀ N, Eqv (zsum s N) (dsum (npow s) N)
  | 0 => eqv_refl _
  | N + 1 => add_respects (zsum_dsum2 s N) (eqv_refl _)

/-- The boundary term `c(N)(N+1)^{−s}` is at most `2C/(k+1)` once `(k+1)^{j+1} ≤ N+1`. -/
theorem bdry_smallC {c : Nat → Cx} {σ0 : R} {C j : Nat} (hM : CBnd c σ0 C) {s : Cx}
    (hσ : R.Le (σ0 + R.ofQ (invSucc j)) s.re) {k N : Nat} (hN : (k + 1) ^ (j + 1) ≤ N + 1) :
    R.Le (norm (c N * npow s N)) (R.ofQ (mq (2 * C) * invSucc k)) := by
  have h := R.le_trans (norm_mul_le _ _) (rmul_le2 (hM N) (norm_npow_le s N)
    (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.rpow_nonneg _ _)) (norm_nonneg _))
  have hr : R.Le (R.rpowNeg (-σ0 + s.re) N) (R.ofQ (invSucc k)) :=
    R.le_trans (R.rpow_anti (R.le_trans (R.le_of_eqv (RE.eqv [σ0] (e1 := .const (invSucc j))
      (e2 := .add (.neg (.var 0)) (.add (.var 0) (.const (invSucc j)))) fun v => by qringc)) (R.add_le_add (R.le_refl _) hσ)) N)
      (R.rpow_small j k N hN)
  refine R.le_trans h (R.le_trans (R.le_of_eqv ?_) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hr)
    (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq (2 * C))) (.const (invSucc k))) (e2 := .const (mq (2 * C) * invSucc k))
      fun _ => Q.eqv_refl _))))
  refine R.eqv_trans ?_ (R.mul_respects (R.eqv_refl _) (rpow_mul_eqv (-σ0) s.re N))
  exact RE.eqv [R.rpowNeg (-σ0) N, R.rpowNeg s.re N] (e1 := .mul (.mul (.const (mq C)) (.var 0)) (.mul (.const (mq 2)) (.var 1)))
    (e2 := .mul (.const (mq (2 * C))) (.mul (.var 0) (.var 1))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt]; push_cast; iring

theorem v5_alg (V L Z X Y W B : Cx) (h : Eqv X ((Y + -W) + -B)) :
    Eqv (V + -(L + -Z)) ((-(X + -V)) + (Y + -L) + -(W + -Z) + -B) := by
  have e : Eqv (V + -(L + -Z)) ((-(((Y + -W) + -B) + -V)) + (Y + -L) + -(W + -Z) + -B) :=
    ⟨RE.eqv [V.re, L.re, Z.re, Y.re, W.re, B.re] (e1 := .add (.var 0) (.neg (.add (.var 1) (.neg (.var 2)))))
        (e2 := .add (.add (.add (.neg (.add (.add (.add (.var 3) (.neg (.var 4))) (.neg (.var 5))) (.neg (.var 0))))
          (.add (.var 3) (.neg (.var 1)))) (.neg (.add (.var 4) (.neg (.var 2))))) (.neg (.var 5))) fun v => by qringc,
      RE.eqv [V.im, L.im, Z.im, Y.im, W.im, B.im] (e1 := .add (.var 0) (.neg (.add (.var 1) (.neg (.var 2)))))
        (e2 := .add (.add (.add (.neg (.add (.add (.add (.var 3) (.neg (.var 4))) (.neg (.var 5))) (.neg (.var 0))))
          (.add (.var 3) (.neg (.var 1)))) (.neg (.add (.var 4) (.neg (.var 2))))) (.neg (.var 5))) fun v => by qringc⟩
  exact eqv_trans e (add_respects (add_respects (add_respects (neg_respects (add_respects (eqv_symm h) (eqv_refl _)))
    (eqv_refl _)) (eqv_refl _)) (eqv_refl _))

/-- **`Σ (ψ(n+1) − (n+1))Δₙ(s) = Σ Λ(n)n^{−s} − ζ(s)`** on `Re s ≥ 1 + 1/(j'+1)`. -/
theorem psiSer_eq {σ0 : R} {C S j j' : Nat} (hP : CBnd cψ σ0 C) {s : Cx} (hS : R.Le (norm s) (R.ofQ (mq S)))
    (hσ : R.Le (σ0 + R.ofQ (invSucc j)) s.re) (hs : ZHalf j' s) :
    Eqv (dcSer cψ hP hS hσ) (Lam j' s hs + -zeta j' s hs) := by
  refine eqv_of_norm_sub (R.le_of_le_add_small (c := 6 + 2 * C) fun k => ?_)
  obtain ⟨N, h1, h2, h3, h4⟩ : ∃ N, dμ (C * dKm S) j k ≤ N ∧ dμ (2 * (8 * j' + 8)) (2 * j' + 1) k ≤ N + 1 ∧
      zμ j' k ≤ N + 1 ∧ (k + 1) ^ (j + 1) ≤ N + 1 + 1 :=
    ⟨dμ (C * dKm S) j k + dμ (2 * (8 * j' + 8)) (2 * j' + 1) k + zμ j' k + (k + 1) ^ (j + 1),
      by omega, by omega, by omega, by omega⟩
  have hV := dLim_spec (dcT_dbound cψ hP hS hσ) k N h1
  have hL := dLim_spec (lamT_bound hs) k (N + 1) h2
  have hZ := zeta_spec hs k (N + 1) h3
  have hB := bdry_smallC hP hσ h4
  have hX : Eqv (dsum (dcT cψ s) N) ((dsum (lamT s) (N + 1) + -zsum s (N + 1)) + -(cψ (N + 1) * npow s (N + 1))) := by
    refine eqv_trans (dsum_esum _ N) ?_
    have ab := abel_psi s (N + 1)
    have e1 : Eqv (esum (fun d => bψ d * npow s d) (N + 1 + 1)) (dsum (lamT s) (N + 1) + -zsum s (N + 1)) :=
      eqv_trans (esum_congr (n := N + 1 + 1) (fun d _ => bψ_lam s d) _ (Nat.le_refl _)) (eqv_trans (esum_sub _ _ _) (add_respects
        (eqv_symm (dsum_esum _ _)) (neg_respects (eqv_trans (eqv_symm (dsum_esum _ _)) (eqv_symm (zsum_dsum2 s _))))))
    refine eqv_trans ?_ (add_respects e1 (eqv_refl _))
    refine eqv_trans ?_ (add_respects (eqv_symm ab) (eqv_refl _))
    exact ⟨RE.eqv [(esum (dcT cψ s) (N + 1)).re, (cψ (N + 1) * npow s (N + 1)).re]
        (e1 := .var 0) (e2 := .add (.add (.var 1) (.var 0)) (.neg (.var 1))) fun v => by qringc,
      RE.eqv [(esum (dcT cψ s) (N + 1)).im, (cψ (N + 1) * npow s (N + 1)).im]
        (e1 := .var 0) (e2 := .add (.add (.var 1) (.var 0)) (.neg (.var 1))) fun v => by qringc⟩
  refine R.le_trans (R.le_of_eqv (norm_respects (v5_alg _ _ _ _ _ _ _ hX))) (R.le_trans (norm_add_le _ _) (R.le_trans
    (R.add_le_add (R.le_trans (norm_add_le _ _) (R.add_le_add (R.le_trans (norm_add_le _ _) (R.add_le_add
      (R.le_of_eqv_of_le (norm_neg _) hV) hL)) (R.le_of_eqv_of_le (norm_neg _) hZ)))
      (R.le_of_eqv_of_le (norm_neg _) hB)) (R.le_of_eqv ?_)))
  exact RE.eqv [] (e1 := .add (.add (.add (.const (invSucc k + invSucc k)) (.const (invSucc k + invSucc k)))
      (.const (invSucc k + invSucc k))) (.const (mq (2 * C) * invSucc k)))
    (e2 := .add (.const 0) (.const (ofInt ((6 + 2 * C : Nat) : Int) * invSucc k))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt, invSucc,
        show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; iring

end Cx

end TDLean.Constructive
