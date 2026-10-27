/-
  TDLean.Constructive.CxQuadS -- **D16 (Selberg): the diagonal main terms sum to `S(0)` and `S(ε)`**.

  Summing W515 over all pairs of pairs `(a,b), (a′,b′) ≤ N`, and re-ordering `Σ_aΣ_bΣ_{a′}Σ_{b′} = Σ_aΣ_{b′}Σ_{a′}Σ_b`
  (`Cx.sum4_swap`):
  **`Σ w_{pp′}e^{−ℓ_{pp′}/2} = e^{−ℓ_c/2}·S(0)`** and **`Σ w_{pp′}e^{(ε−1)ℓ_{pp′}/2} = e^{(ε−1)ℓ_c/2}·S(ε)`**
  (`Cx.quad_S0`, `Cx.quad_Sε`), with Titchmarsh's `S(ε)` of phase A (`Seps`, bounded by `Seps_le`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxWmatch

namespace TDLean.Constructive

open Q TDLean.Factor TDLean.Factor.FactorGraph

set_option linter.unusedSimpArgs false

namespace Cx

/-- **`Σ_aΣ_bΣ_{a′}Σ_{b′} F(a,b′,a′,b) = Σ_aΣ_{b′}Σ_{a′}Σ_b F(a,b′,a′,b)`.** -/
theorem sum4_swap (F : Nat → Nat → Nat → Nat → R) (N : Nat) :
    R.Eqv (R.sumR (fun a => R.sumR (fun b => R.sumR (fun a' => R.sumR (fun b' => F a b' a' b) N) N) N) N)
      (R.sumR (fun a => R.sumR (fun b' => R.sumR (fun a' => R.sumR (fun b => F a b' a' b) N) N) N) N) := by
  refine R.sumR_congr fun a _ => ?_
  refine R.eqv_trans (sumR_swapR (fun b a' => R.sumR (fun b' => F a b' a' b) N) N N) ?_
  refine R.eqv_trans (R.sumR_congr fun a' _ => sumR_swapR (fun b b' => F a b' a' b) N N) ?_
  exact sumR_swapR (fun a' b' => R.sumR (fun b => F a b' a' b) N) N N

theorem sumR_smul4 (c : R) (G : Nat → Nat → Nat → Nat → R) (N : Nat) :
    R.Eqv (R.sumR (fun a => R.sumR (fun b => R.sumR (fun c' => R.sumR (fun d => c * G a b c' d) N) N) N) N)
      (c * R.sumR (fun a => R.sumR (fun b => R.sumR (fun c' => R.sumR (fun d => G a b c' d) N) N) N) N) :=
  R.eqv_trans (R.sumR_congr fun a _ => R.eqv_trans (R.sumR_congr fun b _ => R.eqv_trans (R.sumR_congr fun c' _ =>
    R.sumR_smul _ _ N) (R.sumR_smul _ _ N)) (R.sumR_smul _ _ N)) (R.sumR_smul _ _ N)

/-- **`Σ w_{pp′}e^{−ℓ_{pp′}/2} = e^{−ℓ_c/2}·S(0)`.** -/
theorem quad_S0 (η : Q) (N : Nat) (ℓc : R) :
    R.Eqv (R.sumR (fun a => R.sumR (fun b => R.sumR (fun a' => R.sumR (fun b' =>
      wPP (cMol (betaM η N) a b) (cMol (betaM η N) a' b') (θab a b) (θab a' b') *
        R.exp (-(R.ofQ (invSucc 1) * ellPP ℓc a b a' b'))) N) N) N) N)
      (R.exp (-(R.ofQ (invSucc 1) * ℓc)) * Seps 0 η N) := by
  refine R.eqv_trans (R.sumR_congr fun a _ => R.sumR_congr fun b _ => R.sumR_congr fun a' _ => R.sumR_congr fun b' _ =>
    w_match0 η N ℓc a b a' b') ?_
  refine R.eqv_trans (sum4_swap (fun a b' a' b => R.exp (-(R.ofQ (invSucc 1) * ℓc)) *
    (fpow (w0e 0) (Nat.gcd ((a + 1) * (b' + 1)) ((a' + 1) * (b + 1))) * (Upair (w0e 0) η N a b' * Upair (w0e 0) η N a' b))) N)
    (sumR_smul4 _ _ N)

/-- **`Σ w_{pp′}e^{(ε−1)ℓ_{pp′}/2} = e^{(ε−1)ℓ_c/2}·S(ε)`** (`ε = 1/(e+1)`). -/
theorem quad_Sε (η : Q) (N : Nat) (ℓc : R) (e : Nat) :
    R.Eqv (R.sumR (fun a => R.sumR (fun b => R.sumR (fun a' => R.sumR (fun b' =>
      wPP (cMol (betaM η N) a b) (cMol (betaM η N) a' b') (θab a b) (θab a' b') * cl e (ellPP ℓc a b a' b')) N) N) N) N)
      (R.exp (R.ofQ (hqe e + -invSucc 1) * ℓc) * Seps (invSucc e) η N) := by
  refine R.eqv_trans (R.sumR_congr fun a _ => R.sumR_congr fun b _ => R.sumR_congr fun a' _ => R.sumR_congr fun b' _ =>
    w_matchε η N ℓc e a b a' b') ?_
  refine R.eqv_trans (sum4_swap (fun a b' a' b => R.exp (R.ofQ (hqe e + -invSucc 1) * ℓc) *
    (fpow (w0e (invSucc e)) (Nat.gcd ((a + 1) * (b' + 1)) ((a' + 1) * (b + 1))) *
      (Upair (w0e (invSucc e)) η N a b' * Upair (w0e (invSucc e)) η N a' b))) N) (sumR_smul4 _ _ N)

end Cx

end TDLean.Constructive
