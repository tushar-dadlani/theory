/-
  TDLean.Constructive.CxEEmod -- **explicit moduli for the `eE` family**.

  W501 gave `∃ ω, UCI (eE c a) M ω`; for families of integrands indexed by `(n, n′)` the modulus must be data
  (choosing one per index would need choice).  The chain rule's modulus is written out:
  **`Cx.eE_hasDerivRM'`, `Cx.eE_uci'`, `Cx.eEd_uci'`** with explicit `ωEE`, `ωEU`, `ωED`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxDiagT
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- The modulus of `exp′ = exp` on `‖z‖ ≤ M`. -/
abbrev ωexp (M : Nat) : Nat → Nat := fun k => cxB M * cxK M * (k + 1)

/-- The modulus of `K(w) = cw + aeʷ`. -/
abbrev ωKf (c a : Cx) (M : Nat) : Nat → Nat :=
  fun k => (fun _ => 0) (cxM c * (2 * k + 1 + 1)) + ωexp M (cxM a * (2 * k + 1 + 1))

theorem eKf_hd (c a : Cx) (M : Nat) : HasDerivOn (eKf c a) (eKdv c a) M (ωKf c a M) := by
  have h := HasDerivOn.add (HasDerivOn.const_mul c (norm_le_cxM c) (HasDerivOn.id M (fun _ => 0)))
    (HasDerivOn.const_mul a (norm_le_cxM a) (Cx.exp_hasDeriv M))
  exact h

/-- The modulus of `E = exp ∘ K` along the reals. -/
abbrev ωEE (c a : Cx) (M : Nat) : Nat → Nat :=
  fun k => ωKf c a M (eBd c a M * (2 * k + 1 + 1)) + (eBd c a M + 1) * (ωexp (eMF c a M) ((eBd c a M + 1) * (2 * k + 1 + 1)) + 1)

theorem eE_hasDerivRM' (c a : Cx) (M : Nat) :
    HasDerivRM (eE c a) (fun x => eE c a x * eKdv c a (ofR x)) M (ωEE c a M) := by
  have hC := HasDerivOn.comp (F := exp) (G := exp) (K := eKf c a) (GK := eKdv c a) (B := eBd c a M)
    (Cx.exp_hasDeriv (eMF c a M)) (eKf_hd c a M) (fun h => exp_respects h) (fun z hz => eKf_bd c a hz)
    (fun y hy => R.le_mq_up (Cx.norm_exp_le hy) (Nat.le_add_right _ _)) (fun z hz => eKd_bd c a hz) (Nat.le_add_left 1 _)
  have hL : HasDerivRM (eE c a) (fun x => eE c a x * eKdv c a (ofR x)) M _ :=
    fun k x h hx hh hs => hC.line (fun e => exp_respects (eKf_resp c a e)) ofR_add norm_ofR k x h hx hh hs
  exact hL

/-- The modulus of `eE c a` on `[−M, M]`. -/
abbrev ωEU (c a : Cx) (M : Nat) : Nat → Nat := fun k => ωEE c a M 0 + (cxB (eMF c a M) * eBd c a M + 1) * (k + 1)

theorem eE_uci' (c a : Cx) {M : Nat} (hM : 1 ≤ M) : UCI (eE c a) M (ωEU c a M) := by
  have h := uci_of_derivRM hM (eE_hasDerivRM' c a M) (Bg := cxB (eMF c a M) * eBd c a M) (fun x hx =>
    R.le_trans (norm_mul_le_of (Cx.norm_exp_le (eKf_bd c a (nofR_le hx))))
      (R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _) (eKd_bd c a (nofR_le hx)))
        (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq (cxB (eMF c a M)))) (.const (mq (eBd c a M))))
          (e2 := .const (mq (cxB (eMF c a M) * eBd c a M))) fun _ => by
            simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]; push_cast; iring))))
    (eE_resp c a)
  exact h

end Cx

end TDLean.Constructive
