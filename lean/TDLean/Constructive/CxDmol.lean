/-
  TDLean.Constructive.CxDmol -- **D32 (Selberg): `∫_{−S}^{S}|k|²` for the mollified kernel, all pieces inserted**.

  * `K_theta` with the constant `|C_ε| ≤ 32K_ε` (W506) in place of `∫R_ε` (`Cx.K_theta'`, bound `thR`).
  * **`Re∫_{−S}^{S}|k|² ≤ 2(H²·blkR + Σ_{j≤J}(64e/x_j²)·thR_j)`** (`Cx.D_mol`): `blkR` is W525's block bound on
    `[0, x₀]` (density `½e^{−ℓc/2}|S(0)|`), `thR_j` the ε_j-weighted bound with `ε_j = 1/x_j`
    (`(1/ε_j)e^{−ℓc/2}|S(0)| + e^{(ε_j−1)ℓc/2}|S(ε_j)|·32K_{ε_j} + errors`), for both heights `±y`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxDsplit

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- W525's block bound on `[p₀, r₀]`. -/
abbrev blkR (Bk ℓc : R) (η : Q) (N N1 Rb : Nat) (p0 r0 : Q) : R :=
  R.ofQ (mq 2) * (Bk * Bk * R.ofQ (Q.abs (r0 - p0))) +
    R.ofQ (mq 2) * (R.ofQ (invSucc 1) * (R.ofQ r0 + -R.ofQ p0) * (R.exp (-(R.ofQ (invSucc 1) * ℓc)) * R.abs (Seps 0 η N)) +
      R.sumR (fun a => R.sumR (fun b => R.sumR (fun a' => R.sumR (fun b' =>
        R.abs (wQ η N a b a' b') * EBP Rb N1 a b a' b' p0 r0) N) N) N) N)

/-- W525's ε-weighted bound on `[0, S₀]`, with `|C_ε| ≤ 32K_ε`. -/
abbrev thR (e : Nat) (Bk ℓc : R) (η : Q) (N N1 S0 S Rb : Nat) : R :=
  R.ofQ (mq 2) * (Bk * Bk * R.ofQ (Q.abs (mq S0 - mq 0))) +
    R.ofQ (mq 2) * (R.ofQ (mq (e + 1)) * (R.exp (-(R.ofQ (invSucc 1) * ℓc)) * R.abs (Seps 0 η N) +
        R.sumR (fun a => R.sumR (fun b => R.sumR (fun a' => R.sumR (fun b' =>
          R.abs (wQ η N a b a' b') * R.exp (R.ofQ (invSucc 1) * ellPP ℓc a b a' b')) N) N) N) N) +
      R.exp (R.ofQ (hqe e + -invSucc 1) * ℓc) * R.abs (Seps (invSucc e) η N) * R.ofQ (mq (32 * Kpf e)) +
      R.sumR (fun a => R.sumR (fun b => R.sumR (fun a' => R.sumR (fun b' =>
        R.abs (wQ η N a b a' b') * EPP e S0 S Rb N1 a b a' b') N) N) N) N)

theorem Pmd_pos {N0 : Nat} (h : 1 ≤ N0) (j : Nat) : 1 ≤ Pmd N0 j := by
  have := Nat.mul_le_mul_left (N0 + 1) (Nat.one_le_two_pow (n := j))
  unfold Pmd; omega

section Dm
variable (A : Nat) {C0 : Nat} {y0 : Q} (hy0 : Q.Le 0 y0)
  (hcos : ∀ y : R, R.Le (R.ofQ (-y0)) y → R.Le y (R.ofQ y0) → R.Le (R.ofQ (invSucc C0)) (R.cos y))

include hy0 hcos in
/-- **`K_theta` with `|C_ε| ≤ 32K_ε`.** -/
theorem K_theta' (e : Nat) (he : 1 ≤ e) (yq : Q) {ℓc : R} (hℓc : R.Eqv (R.exp ℓc) (R.ofQ (mq 2) * R.cos (R.ofQ yq)))
    (hcy : R.Le (R.ofQ 0) (R.cos (R.ofQ yq))) (hsy : R.Le (R.ofQ (invSucc 1)) (R.abs (R.sin (R.ofQ yq)))) (η : Q) (N N1 : Nat)
    {S0 L M Rb : Nat} (hS0 : 2 * Rb ≤ S0) (h1S0 : 1 ≤ S0) (hS0S : S0 < 4 * (L + 1)) (hS : 7 * Rb + 5 ≤ 4 * (L + 1))
    (hSM : 4 * (L + 1) + (Rb + 1) ≤ M) (hMA : M ≤ A)
    (hℓb : ∀ a b a' b', a ≤ N → b ≤ N → a' ≤ N → b' ≤ N → R.Le (R.abs (ellPP ℓc a b a' b')) (R.ofQ (mq Rb)))
    (hℓ0 : ∀ a b a' b', a ≤ N → b ≤ N → a' ≤ N → b' ≤ N → R.Le (ellPP ℓc a b a' b') (R.ofQ 0))
    (hRp : ∀ a b a' b', a ≤ N → b ≤ N → a' ≤ N → b' ≤ N → 1 ≤ RpP a b a' b' N1) {ωK : Nat → Nat}
    (hK : UCI (Kmol A hy0 hcos yq (cMol (betaM η N)) (fun a b => θab a b) N) (4 * (L + 1)) ωK) {Bk : R}
    (hBk : ∀ y, R.Le (R.ofQ (mq 0)) y → R.Le y (R.ofQ (mq S0)) →
      R.Le (norm (K1f yq (cMol (betaM η N)) (fun a b => θab a b) N y) +
        norm (K3T A hy0 hcos yq (cMol (betaM η N)) (fun a b => θab a b) N N1 y)) Bk) :
    R.Le (intI (fun x => ofR (wv e x) * (Kmol A hy0 hcos yq (cMol (betaM η N)) (fun a b => θab a b) N x *
        conj (Kmol A hy0 hcos yq (cMol (betaM η N)) (fun a b => θab a b) N x)))
          (uci_mulB (rexp_uci' (-(hqe e)) (show 1 ≤ 4 * (L + 1) by omega)) (uci_sqB hK))
          (mq_abs_le' (Nat.zero_le _)) (mq_abs_le' (Nat.le_of_lt hS0S))).re
      (thR e Bk ℓc η N N1 S0 (4 * (L + 1)) Rb) := by
  obtain ⟨ωR, hR⟩ := Rpl_uci A hy0 hcos e (show 1 ≤ M by omega) hMA
  have h := K_theta A hy0 hcos e he yq hℓc hcy hsy η N N1 hS0 h1S0 hS0S hS hSM hMA hℓb hℓ0 hRp hR hK hBk
  have hc := CR_bd A hy0 hcos e he (L := L) (show 4 * (L + 1) ≤ M by omega) hMA hR
  refine R.le_trans h (R.add_le_add (R.le_refl _) (R.mul_le_mul_left' (mq_nn 2) (R.add_le_add (R.add_le_add (R.le_refl _)
    (R.mul_le_mul_left' (R.mul_nonneg (R.exp_nonneg _) (R.abs_nonneg _)) hc)) (R.le_refl _))))

end Dm

section Dm2
variable (A : Nat) {C0 : Nat} {y0 : Q} (hy0 : Q.Le 0 y0)
  (hcos : ∀ y : R, R.Le (R.ofQ (-y0)) y → R.Le y (R.ofQ y0) → R.Le (R.ofQ (invSucc C0)) (R.cos y))
  (hy : Q.Le y0 2) {ωH : Nat → Nat}
  (hH : HasDerivOnD (sBox A y0) (fun u _ => HT A hy0 hcos u) (fun u _ => HT' A hy0 hcos u) ωH)
  {A' m : Nat} {y1 : Q} (hm : 3 ≤ m) (hA : A' + 1 ≤ A) (hy1 : Q.Le (y1 + mq 4 * rho m) y0)

include hy hH hm hA hy1 in
/-- **`∫_{−S}^{S}|k|²` for the mollified kernel, all pieces inserted.** -/
theorem D_mol (yq : Q) (hyq : Q.Le (Q.abs yq) y1) (hyq' : Q.Le (Q.abs (-yq)) y1) (η : Q) (N N1 : Nat) {Rb Cb : Nat}
    (hθ : ∀ a b, a ≤ N → b ≤ N → R.Le (R.abs (θab a b)) (R.ofQ (mq Rb)))
    (hcB : ∀ a b, R.Le (R.abs (cMol (betaM η N) a b)) (R.ofQ (mq Cb)))
    (N0 J S0 L : Nat) (hN0 : 1 ≤ N0) (hS0 : Pmd N0 (J + 1) + 1 < S0) (hS0K : S0 < 4 * (L + 1))
    (hSKA : 4 * (L + 1) + Rb ≤ A') (hS02 : 2 * Rb ≤ S0) (hS7 : 7 * Rb + 5 ≤ 4 * (L + 1)) {MA : Nat}
    (hSMA : 4 * (L + 1) + (Rb + 1) ≤ MA) (hMA : MA ≤ A)
    {ℓc : R} (hℓc : R.Eqv (R.exp ℓc) (R.ofQ (mq 2) * R.cos (R.ofQ yq)))
    (hcy : R.Le (R.ofQ 0) (R.cos (R.ofQ yq))) (hsy : R.Le (R.ofQ (invSucc 1)) (R.abs (R.sin (R.ofQ yq))))
    (hℓb : ∀ a b a' b', a ≤ N → b ≤ N → a' ≤ N → b' ≤ N → R.Le (R.abs (ellPP ℓc a b a' b')) (R.ofQ (mq Rb)))
    (hℓ0 : ∀ a b a' b', a ≤ N → b ≤ N → a' ≤ N → b' ≤ N → R.Le (ellPP ℓc a b a' b') (R.ofQ 0))
    (hRp : ∀ a b a' b', a ≤ N → b ≤ N → a' ≤ N → b' ≤ N → 1 ≤ RpP a b a' b' N1)
    (hbl : ∀ a b a' b', a ≤ N → b ≤ N → a' ≤ N → b' ≤ N →
      R.Le (R.ofQ (mq (Pmd N0 0 + 1)) + ellPP ℓc a b a' b') (R.ofQ 0)) {Bk : R}
    (hBkp : ∀ y, R.Le (R.ofQ (mq 0)) y → R.Le y (R.ofQ (mq S0)) →
      R.Le (norm (K1f yq (cMol (betaM η N)) (fun a b => θab a b) N y) +
        norm (K3T A hy0 hcos yq (cMol (betaM η N)) (fun a b => θab a b) N N1 y)) Bk)
    (hBkn : ∀ y, R.Le (R.ofQ (mq 0)) y → R.Le y (R.ofQ (mq S0)) →
      R.Le (norm (K1f (-yq) (cMol (betaM η N)) (fun a b => θab a b) N y) +
        norm (K3T A hy0 hcos (-yq) (cMol (betaM η N)) (fun a b => θab a b) N N1 y)) Bk)
    (hq : Q) (hbS : Q.Le (Q.abs hq) (mq (Pmd N0 (J + 1) + 1))) {M : Nat} (hSM : Pmd N0 (J + 1) + 1 ≤ M) {ωk : Nat → Nat}
    (hkk : UCI (fun u => kmol A hy0 hcos yq (cMol (betaM η N)) (fun a b => θab a b) N (Pmd N0 (J + 1) + 1) hq hbS u *
      conj (kmol A hy0 hcos yq (cMol (betaM η N)) (fun a b => θab a b) N (Pmd N0 (J + 1) + 1) hq hbS u)) M ωk) :
    R.Le (intI _ hkk (negmq_abs_le' hSM) (mq_abs_le' hSM)).re
      ((R.ofQ (mq 2 * Q.abs (hq - 0) + mq 2 * Q.abs (hq - 0)) * R.ofQ (mq 2 * Q.abs (hq - 0) + mq 2 * Q.abs (hq - 0)) *
          blkR Bk ℓc η N N1 Rb 0 (mq (Pmd N0 0 + 1)) +
        R.sumR (fun j => R.ofQ (invSucc (Pmd N0 j * Pmd N0 j + 2 * Pmd N0 j)) * (R.ofQ (mq 64 * mq eN1) *
          thR (Pmd N0 j) Bk ℓc η N N1 S0 (4 * (L + 1)) Rb)) J) +
       (R.ofQ (mq 2 * Q.abs (hq - 0) + mq 2 * Q.abs (hq - 0)) * R.ofQ (mq 2 * Q.abs (hq - 0) + mq 2 * Q.abs (hq - 0)) *
          blkR Bk ℓc η N N1 Rb 0 (mq (Pmd N0 0 + 1)) +
        R.sumR (fun j => R.ofQ (invSucc (Pmd N0 j * Pmd N0 j + 2 * Pmd N0 j)) * (R.ofQ (mq 64 * mq eN1) *
          thR (Pmd N0 j) Bk ℓc η N N1 S0 (4 * (L + 1)) Rb)) J)) := by
  have h1K : 1 ≤ 4 * (L + 1) := by omega
  have h1S0 : 1 ≤ S0 := by omega
  have hKp := Kmol_uci A hy0 hcos hy hH hm hA hy1 yq hyq (cMol (betaM η N)) (fun a b => θab a b) N hθ hSKA
  have hKn := Kmol_uci A hy0 hcos hy hH hm hA hy1 (-yq) hyq' (cMol (betaM η N)) (fun a b => θab a b) N hθ hSKA
  -- the height −y
  have ecos : R.Eqv (R.cos (R.ofQ (-yq))) (R.cos (R.ofQ yq)) := R.eqv_trans (R.cos_respects (R.eqv_symm (ofQ_neg_eqv yq))) (R.cos_neg _)
  have hℓc' : R.Eqv (R.exp ℓc) (R.ofQ (mq 2) * R.cos (R.ofQ (-yq))) :=
    R.eqv_trans hℓc (R.mul_respects (R.eqv_refl _) (R.eqv_symm ecos))
  have hcy' : R.Le (R.ofQ 0) (R.cos (R.ofQ (-yq))) := R.le_trans hcy (R.le_of_eqv (R.eqv_symm ecos))
  have hsy' : R.Le (R.ofQ (invSucc 1)) (R.abs (R.sin (R.ofQ (-yq)))) := R.le_trans hsy (R.le_of_eqv (R.eqv_symm
    (R.eqv_trans (R.abs_respects (R.eqv_trans (R.sin_respects (R.eqv_symm (ofQ_neg_eqv yq))) (R.sin_neg _))) (R.abs_neg_eqv _))))
  have hx0 : Pmd N0 0 + 1 ≤ S0 := Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.succ_le_succ (Pmd_mono N0 (Nat.zero_le _))) hS0)
  have D := D_split A hy0 hcos hy hH hm hA hy1 yq hyq hyq' (betaM η N) N hθ hcB N0 J S0 (4 * (L + 1)) hS0
    (Nat.le_of_lt hS0K) hSKA h1K hq hbS hSM hkk (fun j => thR (Pmd N0 j) Bk ℓc η N N1 S0 (4 * (L + 1)) Rb)
    (fun j => thR (Pmd N0 j) Bk ℓc η N N1 S0 (4 * (L + 1)) Rb)
    (fun j _ => by
      have h := K_theta' A hy0 hcos (Pmd N0 j) (Pmd_pos hN0 j) yq hℓc hcy hsy η N N1 hS02 h1S0 hS0K hS7 hSMA hMA hℓb hℓ0 hRp
        hKp hBkp
      exact h)
    (fun j _ => by
      have h := K_theta' A hy0 hcos (Pmd N0 j) (Pmd_pos hN0 j) (-yq) hℓc' hcy' hsy' η N N1 hS02 h1S0 hS0K hS7 hSMA hMA hℓb hℓ0
        hRp hKn hBkn
      exact h)
  have Bp := K_blk A hy0 hcos yq hℓc hcy hsy η N N1 h1K (zero_abs_le _) (mq_abs_le' (Pmd_bd hS0 (Nat.le_of_lt hS0K)
    (Nat.zero_le _))) (Q.le_refl 0) (ofInt_nonneg _) (show 4 * (L + 1) + Rb ≤ A by omega) hℓb hbl hRp hKp
    (fun y h1 h2 => hBkp y h1 (R.le_trans h2 (R.ofQ_le (ofInt_le (Int.ofNat_le.mpr hx0)))))
  have Bn := K_blk A hy0 hcos (-yq) hℓc' hcy' hsy' η N N1 h1K (zero_abs_le _) (mq_abs_le' (Pmd_bd hS0 (Nat.le_of_lt hS0K)
    (Nat.zero_le _))) (Q.le_refl 0) (ofInt_nonneg _) (show 4 * (L + 1) + Rb ≤ A by omega) hℓb hbl hRp hKn
    (fun y h1 h2 => hBkn y h1 (R.le_trans h2 (R.ofQ_le (ofInt_le (Int.ofNat_le.mpr hx0)))))
  have hH0 := R.mul_self_nonneg (R.ofQ (mq 2 * Q.abs (hq - 0) + mq 2 * Q.abs (hq - 0)))
  have c1 := R.mul_le_mul_left' hH0 Bn
  have c2 := R.mul_le_mul_left' hH0 Bp
  have c3 := R.add_le_add (R.add_le_add c1 (R.le_refl (R.sumR (fun j => R.ofQ (invSucc (Pmd N0 j * Pmd N0 j + 2 * Pmd N0 j)) *
    (R.ofQ (mq 64 * mq eN1) * thR (Pmd N0 j) Bk ℓc η N N1 S0 (4 * (L + 1)) Rb)) J)))
    (R.add_le_add c2 (R.le_refl (R.sumR (fun j => R.ofQ (invSucc (Pmd N0 j * Pmd N0 j + 2 * Pmd N0 j)) *
    (R.ofQ (mq 64 * mq eN1) * thR (Pmd N0 j) Bk ℓc η N N1 S0 (4 * (L + 1)) Rb)) J)))
  exact R.le_trans D c3

end Dm2

end Cx

end TDLean.Constructive
