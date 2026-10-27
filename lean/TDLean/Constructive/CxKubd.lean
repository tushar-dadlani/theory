/-
  TDLean.Constructive.CxKubd -- **D25 (Selberg): `|K|²` on blocks below the transition, and the ε-weighted `|K|²`**.

  * Unweighted form of W524: **`Re∫_a^b|K|² ≤ 2B²(b − a) + 2Re∫_a^b|K₂|²`** whenever `‖K₁‖ + ‖K₃‖ ≤ B` on `[a, b]`
    (`Cx.K_ubd`).
  * With W522 (`blk_bd`) for the mollified coefficients: on a block `[p₀, r₀]` below the transition,
    **`Re∫_{p₀}^{r₀}|K|² ≤ 2B²(r₀ − p₀) + 2(½(r₀ − p₀)e^{−ℓc/2}|S(0)| + errors)`** (`Cx.K_blk`).
  * With W520 (`theta_bd`): **`Re∫₀^{S₀}e^{−εx/2}|K|² ≤ 2B²S₀ + 2((1/ε)(…)|S(0)| + e^{(ε−1)ℓc/2}|S(ε)||C_ε| + errors)`**
    (`Cx.K_theta`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxKwbd

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem one_mul_sq (z : Cx) : Eqv (ofR (R.ofQ 1) * (z * conj z)) (z * conj z) :=
  ⟨RE.eqv [(z * conj z).re, (z * conj z).im] (e1 := .add (.mul (.const 1) (.var 0)) (.neg (.mul (.const 0) (.var 1))))
    (e2 := .var 0) fun _ => by simp only [RE.ev]; qeqA,
   RE.eqv [(z * conj z).re, (z * conj z).im] (e1 := .add (.mul (.const 1) (.var 1)) (.mul (.const 0) (.var 0)))
    (e2 := .var 1) fun _ => by simp only [RE.ev]; qeqA⟩

/-- **`Re∫|K|² ≤ 2B(b − a) + 2Re∫|v|²`** when `|K + v|² ≤ B` on `[a, b]`. -/
theorem para_ubd {K v : R → Cx} {M : Nat} {ω1 ω2 : Nat → Nat} (hK : UCI K M ω1) (hv : UCI v M ω2) (hM : 1 ≤ M) {a b : Q}
    (ha : Q.Le (Q.abs a) (mq M)) (hb : Q.Le (Q.abs b) (mq M)) (hab : Q.Le a b) {B : R}
    (hB : ∀ y, R.Le (R.ofQ a) y → R.Le y (R.ofQ b) → R.Le ((K y + v y) * conj (K y + v y)).re B) :
    R.Le (intI (fun x => K x * conj (K x)) (uci_sqB hK) ha hb).re
      (R.ofQ (mq 2) * (B * R.ofQ (Q.abs (b - a))) + R.ofQ (mq 2) * (intI (fun x => v x * conj (v x)) (uci_sqB hv) ha hb).re) := by
  have hρ := uciC (ofR (R.ofQ 1)) M
  have P := para_bd (ρ := fun _ => R.ofQ 1) hρ (fun _ => R.ofQ_le (by decide)) hK hv hM ha hb hab (B := B)
    (fun y h1 h2 => R.le_of_eqv_of_le (one_mul_sq _).1 (hB y h1 h2))
  have e1 := intI_congr (uci_sqB hK) (uci_mulB hρ (uci_sqB hK)) ha hb ha hb (fun x => eqv_symm (one_mul_sq (K x)))
  have e2 := intI_congr (uci_mulB hρ (uci_sqB hv)) (uci_sqB hv) ha hb ha hb (fun x => one_mul_sq (v x))
  exact R.le_of_eqv_of_le e1.1 (R.le_trans P (R.add_le_add (R.le_refl _) (R.le_of_eqv (R.mul_respects (R.eqv_refl _) e2.1))))

section Ku
variable (A : Nat) {C0 : Nat} {y0 : Q} (hy0 : Q.Le 0 y0)
  (hcos : ∀ y : R, R.Le (R.ofQ (-y0)) y → R.Le y (R.ofQ y0) → R.Le (R.ofQ (invSucc C0)) (R.cos y))

include hy0 hcos in
/-- **From `|K₂|²` to `|K|²`, unweighted.** -/
theorem K_ubd (yq : Q) (c θ : Nat → Nat → R) (N N1 : Nat) {M : Nat} (hM : 1 ≤ M) {ωK : Nat → Nat}
    (hK : UCI (Kmol A hy0 hcos yq c θ N) M ωK) {a b : Q} (ha : Q.Le (Q.abs a) (mq M)) (hb : Q.Le (Q.abs b) (mq M))
    (hab : Q.Le a b) {Bk : R}
    (hBk : ∀ y, R.Le (R.ofQ a) y → R.Le y (R.ofQ b) →
      R.Le (norm (K1f yq c θ N y) + norm (K3T A hy0 hcos yq c θ N N1 y)) Bk) :
    R.Le (intI (fun x => Kmol A hy0 hcos yq c θ N x * conj (Kmol A hy0 hcos yq c θ N x)) (uci_sqB hK) ha hb).re
      (R.ofQ (mq 2) * (Bk * Bk * R.ofQ (Q.abs (b - a))) +
        R.ofQ (mq 2) * (intI (fun x => K2N yq c θ N N1 x * conj (K2N yq c θ N N1 x))
          (uci_sqB (K2N_uci yq c θ N N1 hM)) ha hb).re) := by
  refine para_ubd hK (K2N_uci yq c θ N N1 hM) hM ha hb hab (fun y h1 h2 => ?_)
  have ez := eqv_trans (add_respects (Kmol_dec A hy0 hcos yq c θ N N1 y) (eqv_refl (K2N yq c θ N N1 y)))
    (dec_back _ _ (K3T A hy0 hcos yq c θ N N1 y))
  refine R.le_of_eqv_of_le (R.eqv_symm (one_mul_sq _).1) (wsq_le (R.ofQ_le (by decide)) (R.le_refl _)
    (R.le_of_eqv_of_le (norm_respects ez) (R.le_trans (norm_add_le _ _)
      (R.le_trans (R.add_le_add (R.le_refl _) (R.le_of_eqv (norm_neg _))) (hBk y h1 h2)))))

include hy0 hcos in
/-- **`|K|²` on a block below the transition**, mollified coefficients. -/
theorem K_blk (yq : Q) {ℓc : R} (hℓc : R.Eqv (R.exp ℓc) (R.ofQ (mq 2) * R.cos (R.ofQ yq)))
    (hcy : R.Le (R.ofQ 0) (R.cos (R.ofQ yq))) (hsy : R.Le (R.ofQ (invSucc 1)) (R.abs (R.sin (R.ofQ yq)))) (η : Q) (N N1 : Nat)
    {S Rb : Nat} (h1S : 1 ≤ S) {p0 r0 : Q} (hp0 : Q.Le (Q.abs p0) (mq S)) (hr0 : Q.Le (Q.abs r0) (mq S)) (h0p : Q.Le 0 p0)
    (hpr : Q.Le p0 r0) (hbox : S + Rb ≤ A)
    (hℓb : ∀ a b a' b', a ≤ N → b ≤ N → a' ≤ N → b' ≤ N → R.Le (R.abs (ellPP ℓc a b a' b')) (R.ofQ (mq Rb)))
    (hbl : ∀ a b a' b', a ≤ N → b ≤ N → a' ≤ N → b' ≤ N → R.Le (R.ofQ r0 + ellPP ℓc a b a' b') (R.ofQ 0))
    (hRp : ∀ a b a' b', a ≤ N → b ≤ N → a' ≤ N → b' ≤ N → 1 ≤ RpP a b a' b' N1) {ωK : Nat → Nat}
    (hK : UCI (Kmol A hy0 hcos yq (cMol (betaM η N)) (fun a b => θab a b) N) S ωK) {Bk : R}
    (hBk : ∀ y, R.Le (R.ofQ p0) y → R.Le y (R.ofQ r0) →
      R.Le (norm (K1f yq (cMol (betaM η N)) (fun a b => θab a b) N y) +
        norm (K3T A hy0 hcos yq (cMol (betaM η N)) (fun a b => θab a b) N N1 y)) Bk) :
    R.Le (intI (fun x => Kmol A hy0 hcos yq (cMol (betaM η N)) (fun a b => θab a b) N x *
        conj (Kmol A hy0 hcos yq (cMol (betaM η N)) (fun a b => θab a b) N x)) (uci_sqB hK) hp0 hr0).re
      (R.ofQ (mq 2) * (Bk * Bk * R.ofQ (Q.abs (r0 - p0))) +
        R.ofQ (mq 2) * (R.ofQ (invSucc 1) * (R.ofQ r0 + -R.ofQ p0) * (R.exp (-(R.ofQ (invSucc 1) * ℓc)) * R.abs (Seps 0 η N)) +
          R.sumR (fun a => R.sumR (fun b => R.sumR (fun a' => R.sumR (fun b' =>
            R.abs (wQ η N a b a' b') * EBP Rb N1 a b a' b' p0 r0) N) N) N) N)) :=
  R.le_trans (K_ubd A hy0 hcos yq _ _ N N1 h1S hK hp0 hr0 hpr hBk) (R.add_le_add (R.le_refl _) (R.mul_le_mul_left' (mq_nn 2)
    (blk_bd A hy0 hcos yq hℓc hcy hsy η N N1 h1S hp0 hr0 h0p hpr hbox hℓb hbl hRp _)))

include hy0 hcos in
/-- **The ε-weighted `|K|²` on `[0, S₀]`**, mollified coefficients. -/
theorem K_theta (e : Nat) (he : 1 ≤ e) (yq : Q) {ℓc : R} (hℓc : R.Eqv (R.exp ℓc) (R.ofQ (mq 2) * R.cos (R.ofQ yq)))
    (hcy : R.Le (R.ofQ 0) (R.cos (R.ofQ yq))) (hsy : R.Le (R.ofQ (invSucc 1)) (R.abs (R.sin (R.ofQ yq)))) (η : Q) (N N1 : Nat)
    {S0 S M Rb : Nat} (hS0 : 2 * Rb ≤ S0) (h1S0 : 1 ≤ S0) (hS0S : S0 < S) (hS : 7 * Rb + 5 ≤ S) (hSM : S + (Rb + 1) ≤ M)
    (hMA : M ≤ A)
    (hℓb : ∀ a b a' b', a ≤ N → b ≤ N → a' ≤ N → b' ≤ N → R.Le (R.abs (ellPP ℓc a b a' b')) (R.ofQ (mq Rb)))
    (hℓ0 : ∀ a b a' b', a ≤ N → b ≤ N → a' ≤ N → b' ≤ N → R.Le (ellPP ℓc a b a' b') (R.ofQ 0))
    (hRp : ∀ a b a' b', a ≤ N → b ≤ N → a' ≤ N → b' ≤ N → 1 ≤ RpP a b a' b' N1)
    {ωR : Nat → Nat} (hR : UCI (Rpl A hy0 hcos e) M ωR) {ωK : Nat → Nat}
    (hK : UCI (Kmol A hy0 hcos yq (cMol (betaM η N)) (fun a b => θab a b) N) S ωK) {Bk : R}
    (hBk : ∀ y, R.Le (R.ofQ (mq 0)) y → R.Le y (R.ofQ (mq S0)) →
      R.Le (norm (K1f yq (cMol (betaM η N)) (fun a b => θab a b) N y) +
        norm (K3T A hy0 hcos yq (cMol (betaM η N)) (fun a b => θab a b) N N1 y)) Bk) :
    R.Le (intI (fun x => ofR (wv e x) * (Kmol A hy0 hcos yq (cMol (betaM η N)) (fun a b => θab a b) N x *
        conj (Kmol A hy0 hcos yq (cMol (betaM η N)) (fun a b => θab a b) N x)))
          (uci_mulB (rexp_uci' (-(hqe e)) (show 1 ≤ S by omega)) (uci_sqB hK))
          (mq_abs_le' (Nat.zero_le S)) (mq_abs_le' (Nat.le_of_lt hS0S))).re
      (R.ofQ (mq 2) * (Bk * Bk * R.ofQ (Q.abs (mq S0 - mq 0))) +
        R.ofQ (mq 2) * (R.ofQ (mq (e + 1)) * (R.exp (-(R.ofQ (invSucc 1) * ℓc)) * R.abs (Seps 0 η N) +
          R.sumR (fun a => R.sumR (fun b => R.sumR (fun a' => R.sumR (fun b' =>
            R.abs (wQ η N a b a' b') * R.exp (R.ofQ (invSucc 1) * ellPP ℓc a b a' b')) N) N) N) N) +
        R.exp (R.ofQ (hqe e + -invSucc 1) * ℓc) * R.abs (Seps (invSucc e) η N) *
          norm (intI (Rpl A hy0 hcos e) hR (negmq_abs_le' (show S ≤ M by omega)) (mq_abs_le' (show S ≤ M by omega))) +
        R.sumR (fun a => R.sumR (fun b => R.sumR (fun a' => R.sumR (fun b' =>
          R.abs (wQ η N a b a' b') * EPP e S0 S Rb N1 a b a' b') N) N) N) N)) :=
  R.le_trans (K_wbd A hy0 hcos e yq _ _ N N1 (show 1 ≤ S by omega) hK (mq_abs_le' (Nat.zero_le S))
    (mq_abs_le' (Nat.le_of_lt hS0S)) (ofInt_le (Int.ofNat_le.mpr (Nat.zero_le S0))) (ofInt_nonneg _) hBk)
    (R.add_le_add (R.le_refl _) (R.mul_le_mul_left' (mq_nn 2)
      (theta_bd A hy0 hcos e he yq hℓc hcy hsy η N N1 hS0 h1S0 hS0S hS hSM hMA hℓb hℓ0 hRp hR _)))

end Ku

end Cx

end TDLean.Constructive
