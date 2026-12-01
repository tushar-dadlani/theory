/-
  TDLean.Millennium.BSD41ContCx -- **BSD rank 2, `y² = x³ − 1681x`: the Dirichlet series is that of `W41`, and
  `Λ = LamTwo 40`** (choice-free).

  * `chi41v_chi41r`: the bitmask Legendre symbol `Cx.chi41v` is the table `CF.chi41r` on `0, …, 40`;
  * **`c41_W41`**: `c41 n = χ₄₁(n) aₙ(32a2) = aₙ(W41)` for `n ≥ 1` (`CF.aN_W41`), so **`LB_W41`**:
    `Σ c41(n) n^{−w}` is the tower's `L(W41, w) = CF.Lsharp CF.W41 0 0`, and **`L_W41_cont'`**: the
    continuation of `BSD41ThetaGlue` with `L(W41, w)` itself;
  * **`Lam41_LamTwo`**: `Λ(w) = I(w) + I(2 − w)` of `BSD41Mellin3` is the generic `LamTwo 40` of `BSD17LTwoCx2`
    (the same terms `c(m+1) e^{vu − λₘeᵘ}`, `λₘ = β(m+1)/41`), so the derivatives `LamTwo'`, `LamTwo''` and the
    certificate of `BSD41LTwoCx` apply to it.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSD41ThetaGlue
import TDLean.Millennium.BSD41Coeff
import TDLean.Millennium.BSD41LTwoSign
import TDLean.Millennium.BSD17LTwoCx

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q

/-! ## The coefficients are those of `W41` -/

theorem chi41v_chi41r : ∀ r, r < 41 → chi41v r = CF.chi41r r := by decide +kernel

/-- **`c41 n = aₙ(W41)`** for `n ≥ 1`. -/
theorem c41_W41 {n : Nat} (hn : 0 < n) : c41 n = CF.aN CF.W41 n := by
  rw [CF.aN_W41 hn]
  unfold c41 CF.chi41
  rw [chi41v_chi41r _ (Nat.mod_lt n (by decide))]

/-- **`Σ c41(n) n^{−w}` is the tower's `L(W41, w)`** on `Re w ≥ 3 + 1/(j+1)`. -/
theorem LB_W41 {j : Nat} {w : Cx} (hσ : SigB j w) :
    Eqv (LB c41 c41_bd hσ) (CF.Lsharp CF.W41 0 0 (zsharp_of hσ)) :=
  dLim_congr _ _ fun m => by
    show Eqv (ofZ (c41 (m + 1)) * npow w m) (cxInt (CF.aN CF.W41 (m + 1)) * npow w m)
    rw [c41_W41 (Nat.succ_pos m)]
    exact eqv_refl _

/-- **The entire continuation and functional equation (sign `+1`) of `L(W41, s)`, choice-free**:
  `Λ(w) = I(w) + I(2 − w)` is holomorphic on every disk, `Λ(2 − w) = Λ(w)`, and
  `Λ(w) = (√53792/2π)^w Γ(w) L(W41, w)` on `Re w ≥ 3 + 1/(j+1)`. -/
theorem L_W41_cont' :
    (∀ S : Nat, HoloOn (Ball S) (fun w _ => Lam41 c41 c41_bd w)) ∧
    (∀ w : Cx, Eqv (Lam41 c41 c41_bd (two + -w)) (Lam41 c41 c41_bd w)) ∧
    ∀ {j S : Nat} {w : Cx} (hσ : SigB j w) (hS : R.Le (norm w) (R.ofQ (mq S))),
      Eqv (Lam41 c41 c41_bd w)
        ((exp (-(w * ofR (lB + -R.lnat 40))) * Gam 1 S w (zstripB hσ) hS) *
          CF.Lsharp CF.W41 0 0 (zsharp_of hσ)) :=
  ⟨L_W41_continuation.1, L_W41_continuation.2.1, fun hσ hS =>
    eqv_trans (L_W41_continuation.2.2 hσ hS) (mul_respects (eqv_refl _) (LB_W41 hσ))⟩

/-! ## `Λ = LamTwo 40` -/

section L41

variable (c : Nat → Int) {B : Nat} (hc : CBd c B)

theorem IvC41_IvCA (v : Cx) : Eqv (IvC41 c hc v) (IvCA 40 c hc v) :=
  HInt_congr (Hv41_locuc c hc v (norm_le_cxM v)) (Hv41_rdecay c hc v (norm_le_cxM v))
    (HvA_locuc 40 c hc v (norm_le_cxM v)) (HvA_rdecay 40 c hc v (norm_le_cxM v))
    fun _ => dLim_congr _ _ fun _ => eqv_refl _

/-- **`Λ = LamTwo 40`**: the completed function of `BSD41Mellin3` is the generic sign `+1` function with shift
  `log 41`. -/
theorem Lam41_LamTwo (w : Cx) : Eqv (Lam41 c hc w) (LamTwo 40 c hc w) :=
  add_respects (IvC41_IvCA c hc w) (IvC41_IvCA c hc _)

/-- `Λ` has the derivative `Λ' = LamTwo' 40` on every disk. -/
theorem Lam41_hasDeriv (S : Nat) :
    ∃ ω : Nat → Nat, HasDerivOnD (Ball S) (fun w _ => Lam41 c hc w) (fun w _ => LamTwo' 40 c hc w) ω := by
  obtain ⟨ω, h⟩ := LamTwo_hasDeriv 40 c hc S
  exact ⟨ω, hasDerivOnD_congr h fun z _ => eqv_symm (Lam41_LamTwo c hc z)⟩

end L41

end TDLean.Millennium.BSD.MCx
