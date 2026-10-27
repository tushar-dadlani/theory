/-
  TDLean.Constructive.CxPPmain -- **D19 (Selberg): one pair of pairs against its main term**.

  The diagonal integrand `D_ℓ(x) = e^{−εx/2}e^{x/2}ψ(e^{x+ℓ})` has an explicit modulus, uniform in the shift `ℓ`
  (`Cx.Dg_uci`).  Combining W514 (`pp_int_bd`) with W505 (`diag_eps`):
  **`|∫₀^{S₀}e^{−εx/2}g_pḡ_{p′} − w_{pp′}((1/ε)e^{−ℓ/2}e^{−e^ℓ} + e^{(ε−1)ℓ/2}C_ε)| ≤ |w_{pp′}|·E`**
  with `E = E_diag + E_off + (4S+8)K_ε` (`Cx.pp_main`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxK2int

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- The modulus of `x ↦ e^{qx}` on `[−S, S]`. -/
abbrev ωRx (q : Q) (S : Nat) : Nat → Nat := ωEU (ofR (R.ofQ q)) (ofR (R.ofQ 0)) S
/-- Its bound. -/
abbrev bRx (q : Q) (S : Nat) : Nat := cxB (eMF (ofR (R.ofQ q)) (ofR (R.ofQ 0)) S)

theorem rexp_uci' (q : Q) {S : Nat} (h1S : 1 ≤ S) : UCI (fun x => ofR (R.exp (R.ofQ q * x))) S (ωRx q S) :=
  uci_congr (eE_uci' _ _ h1S) (eE_rexp q)

/-- The modulus of `D_ℓ`, uniform in `ℓ`. -/
abbrev ωDg (A C0 e S : Nat) : Nat → Nat :=
  fun k => ωRx (-(hqe e)) S (bRx (invSucc 1) S * bPs A C0 * (2 * k + 1 + 1)) +
    (fun k => ωRx (invSucc 1) S (bPs A C0 * (2 * k + 1 + 1)) + ωPL A C0 (bRx (invSucc 1) S * (2 * k + 1 + 1)))
      (bRx (-(hqe e)) S * (2 * k + 1 + 1))

section DgU
variable (A : Nat) {C0 : Nat} {y0 : Q} (hy0 : Q.Le 0 y0)
  (hcos : ∀ y : R, R.Le (R.ofQ (-y0)) y → R.Le y (R.ofQ y0) → R.Le (R.ofQ (invSucc C0)) (R.cos y))

include hy0 hcos in
/-- **`D_ℓ` is uniformly continuous on `[−S, S]`**, with a modulus independent of `|ℓ| ≤ R_b`. -/
theorem Dg_uci (e : Nat) {ℓ : R} {Rb S : Nat} (h1S : 1 ≤ S) (hℓ : R.Le (R.abs ℓ) (R.ofQ (mq Rb))) (hbox : S + Rb ≤ A) :
    UCI (Dg A hy0 hcos e ℓ) S (ωDg A C0 e S) := by
  have u1 := rexp_uci' (-(hqe e)) h1S
  have u2 := rexp_uci' (invSucc 1) h1S
  have u3 := uci_rshift (psL_uci A hy0 hcos (Nat.le_refl A)) ℓ hℓ (show S + Rb ≤ A from hbox)
  have u23 := uci_mul_loc u2 u3 (fun t ht => rexp_bd _ ht) (fun t _ => psiT_bd A hy0 hcos _)
  have hb23 : ∀ t, R.Le (R.abs t) (R.ofQ (mq S)) →
      R.Le (norm (ofR (R.exp (R.ofQ (invSucc 1) * t)) * psL A hy0 hcos (t + ℓ))) (R.ofQ (mq (bRx (invSucc 1) S * bPs A C0))) :=
    fun t ht => R.le_trans (norm_mul_le_of (rexp_bd _ ht)) (R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _) (psiT_bd A hy0 hcos _))
      (R.le_of_eqv (mq_mulR _ _)))
  have h := uci_mul_loc u1 u23 (fun t ht => rexp_bd _ ht) hb23
  exact h

theorem triw_alg (X G Mn : Cx) (w : R) : Eqv (X + -(ofR w * Mn)) ((X + -(ofR w * G)) + ofR w * (G + -Mn)) :=
  ⟨RE.eqv [w, X.re, G.re, G.im, Mn.re, Mn.im]
    (e1 := .add (.var 1) (.neg (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.const 0) (.var 5))))))
    (e2 := .add (.add (.var 1) (.neg (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.const 0) (.var 3))))))
      (.add (.mul (.var 0) (.add (.var 2) (.neg (.var 4)))) (.neg (.mul (.const 0) (.add (.var 3) (.neg (.var 5)))))))
    fun _ => by simp only [RE.ev]; qeqA,
   RE.eqv [w, X.im, G.re, G.im, Mn.re, Mn.im]
    (e1 := .add (.var 1) (.neg (.add (.mul (.var 0) (.var 5)) (.mul (.const 0) (.var 4)))))
    (e2 := .add (.add (.var 1) (.neg (.add (.mul (.var 0) (.var 3)) (.mul (.const 0) (.var 2)))))
      (.add (.mul (.var 0) (.add (.var 3) (.neg (.var 5)))) (.mul (.const 0) (.add (.var 2) (.neg (.var 4))))))
    fun _ => by simp only [RE.ev]; qeqA⟩

include hy0 hcos in
/-- **One pair of pairs against its main term** `w((1/ε)e^{−ℓ/2}e^{−e^ℓ} + e^{(ε−1)ℓ/2}C_ε)`. -/
theorem pp_main (e : Nat) (he : 1 ≤ e) {y ℓc : R} (hℓc : R.Eqv (R.exp ℓc) (R.ofQ (mq 2) * R.cos y))
    (hcy : R.Le (R.ofQ 0) (R.cos y)) (hsy : R.Le (R.ofQ (invSucc 1)) (R.abs (R.sin y))) (c c' : R) (a b a' b' N1 : Nat)
    {S0 S M Rb : Nat} (hS0 : 2 * Rb ≤ S0) (h1S0 : 1 ≤ S0) (hS0S : S0 < S) (hS : 7 * Rb + 5 ≤ S) (hSM : S + (Rb + 1) ≤ M)
    (hMA : M ≤ A) (hℓb : R.Le (R.abs (ellPP ℓc a b a' b')) (R.ofQ (mq Rb))) (hℓ0 : R.Le (ellPP ℓc a b a' b') (R.ofQ 0))
    (hRp : 1 ≤ RpP a b a' b' N1) {ωR : Nat → Nat} (hR : UCI (Rpl A hy0 hcos e) M ωR) :
    R.Le (norm (intI _ (pp_uci e c c' (θab a b) (θab a' b') y N1 (show 1 ≤ S by omega)) (mq_abs_le' (Nat.zero_le S))
        (mq_abs_le' (Nat.le_of_lt hS0S)) +
      -(ofR (wPP c c' (θab a b) (θab a' b')) * (ofR (R.ofQ (mq (e + 1)) * (R.exp (-(R.ofQ (invSucc 1) * ellPP ℓc a b a' b')) *
        tauE (ellPP ℓc a b a' b'))) + ofR (cl e (ellPP ℓc a b a' b')) * intI (Rpl A hy0 hcos e) hR
          (negmq_abs_le' (show S ≤ M by omega)) (mq_abs_le' (show S ≤ M by omega))))))
      (R.abs (wPP c c' (θab a b) (θab a' b')) *
        (((R.exp (R.ofQ (mq (2 * Rb))) * R.ofQ (invSucc (RpP a b a' b' N1 - 1)) * R.ofQ (Q.abs (mq S0 - mq 0)) +
          R.exp (R.ofQ (mq (2 * Rb))) * R.ofQ (invSucc (RpP a b a' b' N1 - 1)) * R.ofQ (Q.abs (mq S0 - mq 0))) +
         R.ofQ (mq ((b + 1) * (b' + 1) * ((b + 1) * (b' + 1)))) * (R.ofQ (mq 8) + R.ofQ (mq 8) * R.ofQ (Q.abs (mq S0 - mq 0))) *
          (R.ofQ (mq 12) * ((R.ofQ 1 + R.lnat N1) * (R.ofQ 1 + R.lnat N1)))) + R.ofQ (mq ((4 * S + 8) * Kpf e)))) := by
  have h1S : 1 ≤ S := by omega
  have hbox : S + Rb ≤ A := by omega
  have hD := Dg_uci A hy0 hcos e h1S hℓb hbox
  have P1 := pp_int_bd A hy0 hcos e hℓc hcy hsy c c' a b a' b' N1 h1S (Nat.le_of_lt hS0S) hℓb hbox hRp hD
    (pp_uci e c c' (θab a b) (θab a' b') y N1 h1S)
  have P2 := diag_eps A hy0 hcos e he hℓb hℓ0 hS0 h1S0 hS0S hS hSM hMA hD hR
  refine R.le_of_eqv_of_le (norm_respects (triw_alg _ (intI (Dg A hy0 hcos e (ellPP ℓc a b a' b')) hD (mq_abs_le' (Nat.zero_le S))
    (mq_abs_le' (Nat.le_of_lt hS0S))) _ _)) (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add P1
      (R.le_of_eqv_of_le (norm_ofR_mul _ _) (R.mul_le_mul_left' (R.abs_nonneg _) P2))) (R.le_of_eqv ?_)))
  generalize R.abs (wPP c c' (θab a b) (θab a' b')) = W
  generalize R.ofQ (mq ((4 * S + 8) * Kpf e)) = K4
  exact RE.eqv [W, (R.exp (R.ofQ (mq (2 * Rb))) * R.ofQ (invSucc (RpP a b a' b' N1 - 1)) * R.ofQ (Q.abs (mq S0 - mq 0)) +
          R.exp (R.ofQ (mq (2 * Rb))) * R.ofQ (invSucc (RpP a b a' b' N1 - 1)) * R.ofQ (Q.abs (mq S0 - mq 0))) +
         R.ofQ (mq ((b + 1) * (b' + 1) * ((b + 1) * (b' + 1)))) * (R.ofQ (mq 8) + R.ofQ (mq 8) * R.ofQ (Q.abs (mq S0 - mq 0))) *
          (R.ofQ (mq 12) * ((R.ofQ 1 + R.lnat N1) * (R.ofQ 1 + R.lnat N1))), K4]
    (e1 := .add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 2))) (e2 := .mul (.var 0) (.add (.var 1) (.var 2))) fun _ => by
      simp only [RE.ev]; qeqA

end DgU

end Cx

end TDLean.Constructive
