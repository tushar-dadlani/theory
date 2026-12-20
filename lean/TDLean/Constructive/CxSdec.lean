/-
  TDLean.Constructive.CxSdec -- **A6e (Selberg): `S(ε) = Σ_ρ J_ε(ρ) Ŷ_ρ²`**.

  For pair weights `U, V` on `[1, N+1]²`, the gcd-weighted quadruple sum
  `Σ_{k,ν,λ,μ} f(gcd(kν, λμ)) U(k,ν) V(λ,μ)` equals `Σ_{ρ ≤ (N+1)²} J_f(ρ)·Y_ρ(U)·Y_ρ(V)` with
  `Y_ρ(U) = Σ_{ρ ∣ kν} U(k,ν)` (`Spair_dec`): expand `f(g) = Σ_{ρ ∣ g} J_f(ρ)` (W487 `Jf_sum`) and use `ρ ∣ gcd ⇔ ρ ∣ kν ∧ ρ ∣ λμ`.
  With `f(m) = m^{1−ε}` and `U = V = α(k)α(ν)k^{−(1−ε)}ν^{−1}P(k)P(ν)` this is Titchmarsh's
  **`S(ε)(1 − X^{−η})⁴ = Σ_ρ J_ε(ρ) Ŷ_ρ²`** (`Seps_dec`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxMobR
import TDLean.Core.SetTac

namespace TDLean.Constructive

open Q TDLean.Factor TDLean.Factor.FactorGraph

set_option linter.unusedSimpArgs false

namespace Cx

/-- `Y_ρ(U) = Σ_{a,b ≤ N, ρ ∣ (a+1)(b+1)} U(a, b)`. -/
def Ypair (ρ : Nat) (U : Nat → Nat → R) (N : Nat) : R :=
  R.sumR (fun a => R.sumR (fun b => if ρ ∣ (a + 1) * (b + 1) then U a b else R.ofQ 0) N) N

/-- The gcd-weighted quadruple sum `Σ f(gcd((a+1)(b+1), (c+1)(d+1))) U(a,b) V(c,d)`. -/
def Spair (f : Nat → R) (U V : Nat → Nat → R) (N : Nat) : R :=
  R.sumR (fun a => R.sumR (fun b => R.sumR (fun c => R.sumR (fun d =>
    f (Nat.gcd ((a + 1) * (b + 1)) ((c + 1) * (d + 1))) * (U a b * V c d)) N) N) N) N

theorem sumR_mulR (g : Nat → R) (c : R) (n : Nat) : R.Eqv (R.sumR (fun i => g i * c) n) (R.sumR g n * c) := by
  refine R.eqv_trans (R.sumR_congr fun i _ => RE.eqv [g i, c] (e1 := .mul (.var 0) (.var 1)) (e2 := .mul (.var 1) (.var 0))
    fun _ => by simp only [RE.ev]; qeqA) (R.eqv_trans (R.sumR_smul c g n) ?_)
  exact RE.eqv [c, R.sumR g n] (e1 := .mul (.var 0) (.var 1)) (e2 := .mul (.var 1) (.var 0)) fun _ => by simp only [RE.ev]; qeqA

theorem rmul_zero_eqv (x : R) : R.Eqv (x * R.ofQ 0) (R.ofQ 0) :=
  RE.eqv [x] (e1 := .mul (.var 0) (.const 0)) (e2 := .const 0) fun _ => by simp only [RE.ev]; qeqA

theorem rzero_mul_eqv (x : R) : R.Eqv (R.ofQ 0 * x) (R.ofQ 0) :=
  RE.eqv [x] (e1 := .mul (.const 0) (.var 0)) (e2 := .const 0) fun _ => by simp only [RE.ev]; qeqA

/-- One term: `f(gcd(x,y))·W = Σ_{r < Q} [(r+1) ∣ x, (r+1) ∣ y] J_f(r+1)·W` for `1 ≤ x, y ≤ Q`. -/
theorem term_J (f : Nat → R) {x y Q : Nat} (hx : 0 < x) (hxQ : x ≤ Q) (W : R) :
    R.Eqv (f (Nat.gcd x y) * W) (R.sumR (fun r => if (r + 1) ∣ x ∧ (r + 1) ∣ y then Jf f (r + 1) * W else R.ofQ 0) (Q - 1)) := by
  iset g := Nat.gcd x y
  have hg : 0 < g := Nat.gcd_pos_of_pos_left y hx
  have hgQ : g ≤ Q := Nat.le_trans (Nat.gcd_le_left y hx) hxQ
  refine R.eqv_trans (R.mul_respects (R.eqv_symm (Jf_sum f hg)) (R.eqv_refl W)) (R.eqv_trans (R.eqv_symm (sumR_mulR _ W _)) ?_)
  have hext := sumR_ext0 (fun r => if (r + 1) ∣ x ∧ (r + 1) ∣ y then Jf f (r + 1) * W else R.ofQ 0) (g - 1) (Q - g) (fun i h1 _ => by
    show R.Eqv (if (i + 1) ∣ x ∧ (i + 1) ∣ y then _ else _) _
    rw [if_neg (fun h => by have := Nat.le_of_dvd hg (Nat.dvd_gcd h.1 h.2); omega)]; exact R.eqv_refl _)
  rw [show g - 1 + (Q - g) = Q - 1 by omega] at hext
  refine R.eqv_trans ?_ (R.eqv_symm hext)
  refine R.sumR_congr fun r _ => ?_
  by_cases h : (r + 1) ∣ g
  · rw [if_pos h, if_pos ⟨Nat.dvd_trans h (Nat.gcd_dvd_left x y), Nat.dvd_trans h (Nat.gcd_dvd_right x y)⟩]; exact R.eqv_refl _
  · rw [if_neg h, if_neg (fun h' => h (Nat.dvd_gcd h'.1 h'.2))]; exact rzero_mul_eqv W

/-- **`Σ f(gcd) U V = Σ_{ρ ≤ (N+1)²} J_f(ρ) Y_ρ(U) Y_ρ(V)`.** -/
theorem Spair_dec (f : Nat → R) (U V : Nat → Nat → R) (N : Nat) :
    R.Eqv (Spair f U V N) (R.sumR (fun r => Jf f (r + 1) * Ypair (r + 1) U N * Ypair (r + 1) V N) ((N + 1) * (N + 1) - 1)) := by
  iset Q := (N + 1) * (N + 1)
  iset H : Nat → Nat → Nat → Nat → Nat → R := fun a b c d r =>
    if (r + 1) ∣ (a + 1) * (b + 1) ∧ (r + 1) ∣ (c + 1) * (d + 1) then Jf f (r + 1) * (U a b * V c d) else R.ofQ 0
  have hxQ : ∀ a b, a ≤ N → b ≤ N → (a + 1) * (b + 1) ≤ Q := fun a b ha hb => Nat.mul_le_mul (by omega) (by omega)
  -- expand each term
  have s1 : R.Eqv (Spair f U V N) (R.sumR (fun a => R.sumR (fun b => R.sumR (fun c => R.sumR (fun d =>
      R.sumR (fun r => H a b c d r) (Q - 1)) N) N) N) N) :=
    R.sumR_congr fun a ha => R.sumR_congr fun b hb => R.sumR_congr fun c _ => R.sumR_congr fun d _ =>
      term_J f (Nat.mul_pos (Nat.succ_pos a) (Nat.succ_pos b)) (hxQ a b ha hb) _
  refine R.eqv_trans s1 ?_
  -- move `r` outside
  have s2 : R.Eqv (R.sumR (fun a => R.sumR (fun b => R.sumR (fun c => R.sumR (fun d =>
      R.sumR (fun r => H a b c d r) (Q - 1)) N) N) N) N)
      (R.sumR (fun r => R.sumR (fun a => R.sumR (fun b => R.sumR (fun c => R.sumR (fun d => H a b c d r) N) N) N) N) (Q - 1)) := by
    refine R.eqv_trans (R.sumR_congr fun a _ => R.sumR_congr fun b _ => R.sumR_congr fun c _ => sumR_swapR _ (Q - 1) N) ?_
    refine R.eqv_trans (R.sumR_congr fun a _ => R.sumR_congr fun b _ => sumR_swapR _ (Q - 1) N) ?_
    refine R.eqv_trans (R.sumR_congr fun a _ => sumR_swapR _ (Q - 1) N) ?_
    exact sumR_swapR _ (Q - 1) N
  refine R.eqv_trans s2 (R.sumR_congr fun r _ => ?_)
  -- factor each `r`-slice
  iset ρ := r + 1
  iset J := Jf f ρ
  have inner : ∀ a b, R.Eqv (R.sumR (fun c => R.sumR (fun d => H a b c d r) N) N)
      ((if ρ ∣ (a + 1) * (b + 1) then J * U a b else R.ofQ 0) * Ypair ρ V N) := by
    intro a b
    have e : ∀ c d, R.Eqv (H a b c d r) ((if ρ ∣ (a + 1) * (b + 1) then J * U a b else R.ofQ 0) *
        (if ρ ∣ (c + 1) * (d + 1) then V c d else R.ofQ 0)) := fun c d => by
      show R.Eqv (if ρ ∣ (a + 1) * (b + 1) ∧ ρ ∣ (c + 1) * (d + 1) then J * (U a b * V c d) else R.ofQ 0) _
      by_cases h1 : ρ ∣ (a + 1) * (b + 1)
      · by_cases h2 : ρ ∣ (c + 1) * (d + 1)
        · rw [if_pos ⟨h1, h2⟩, if_pos h1, if_pos h2]
          exact RE.eqv [J, U a b, V c d] (e1 := .mul (.var 0) (.mul (.var 1) (.var 2)))
            (e2 := .mul (.mul (.var 0) (.var 1)) (.var 2)) fun _ => by simp only [RE.ev]; qeqA
        · rw [if_neg (fun h => h2 h.2), if_neg h2]; exact R.eqv_symm (rmul_zero_eqv _)
      · rw [if_neg (fun h => h1 h.1), if_neg h1]; exact R.eqv_symm (rzero_mul_eqv _)
    refine R.eqv_trans (R.sumR_congr fun c _ => R.eqv_trans (R.sumR_congr fun d _ => e c d) (R.sumR_smul _ _ N)) ?_
    exact R.sumR_smul _ _ N
  refine R.eqv_trans (R.sumR_congr fun a _ => R.eqv_trans (R.sumR_congr fun b _ => inner a b) (sumR_mulR _ _ N)) ?_
  refine R.eqv_trans (sumR_mulR _ _ N) (R.mul_respects ?_ (R.eqv_refl _))
  have e2 : ∀ a b, R.Eqv (if ρ ∣ (a + 1) * (b + 1) then J * U a b else R.ofQ 0) (J * (if ρ ∣ (a + 1) * (b + 1) then U a b else R.ofQ 0)) :=
    fun a b => by
      by_cases h : ρ ∣ (a + 1) * (b + 1)
      · rw [if_pos h, if_pos h]; exact R.eqv_refl _
      · rw [if_neg h, if_neg h]; exact R.eqv_symm (rmul_zero_eqv _)
  refine R.eqv_trans (R.sumR_congr fun a _ => R.eqv_trans (R.sumR_congr fun b _ => e2 a b) (R.sumR_smul _ _ N)) ?_
  exact R.sumR_smul _ _ N

/-! ## Titchmarsh's `S(ε)` -/

/-- `m^w`. -/
abbrev fpow (w : Q) (m : Nat) : R := R.rpowNeg (R.ofQ (-w)) (m - 1)

/-- The pair weight `α(k)α(ν)k^{−w₀}ν^{−1}P(k)P(ν)`. -/
abbrev Upair (w0 η : Q) (N : Nat) (a b : Nat) : R := Aν w0 η N (a + 1) * Aν 1 η N (b + 1)

/-- **Titchmarsh's `S(ε)`** (times `(1 − X^{−η})⁴`): `Σ gcd(kν, λμ)^{1−ε} β_kβ_νβ_λβ_μ k^{−(1−ε)}ν^{−1}λ^{−(1−ε)}μ^{−1}`. -/
def Seps (ε η : Q) (N : Nat) : R := Spair (fpow (w0e ε)) (Upair (w0e ε) η N) (Upair (w0e ε) η N) N

theorem Ypair_Yhat (ρ : Nat) (w0 η : Q) (N : Nat) : Ypair ρ (Upair w0 η N) N = Yhat ρ w0 η N := rfl

/-- **`S(ε) = Σ_{ρ ≤ X²} J_ε(ρ) Ŷ_ρ²`.** -/
theorem Seps_dec (ε η : Q) (N : Nat) :
    R.Eqv (Seps ε η N) (R.sumR (fun r => Jf (fpow (w0e ε)) (r + 1) * Yhat (r + 1) (w0e ε) η N * Yhat (r + 1) (w0e ε) η N)
      ((N + 1) * (N + 1) - 1)) :=
  Spair_dec _ _ _ N

end Cx

end TDLean.Constructive
