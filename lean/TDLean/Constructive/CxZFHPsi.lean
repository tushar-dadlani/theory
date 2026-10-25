/-
  TDLean.Constructive.CxZFHPsi -- **W402: `ψ` from a uniformly zero-free half-plane, explicit**.

  * `Cx.mkZFC`: the contour data from `ZeroFreeHalfPlaneU σ₀` — the region's rate from `Cx.zeta_cover`, with
    `σ_R = σ_L + 4ρ + θ`;
  * `Cx.ldHyp_of`: the log-derivative hypothesis `|G′| ≤ L|G|`, `L = K(log₂(T+8) + 2)`, from `Cx.zeta_ld_log`;
  * `Cx.ZFC.Fx_ucs`: the contour integrand is uniformly continuous on the rectangle;
  * **`Cx.ZFC.psi_bd`**: `4|ψ(N+1) − x|` is at most the explicit sum of `Cx.ZFC.zfh_psi`, `x = N + 3/2`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxZFHSides
import TDLean.Constructive.CxZetaBits
import TDLean.Constructive.CxPNTRate

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

namespace ZFC

variable (P : ZFC)

theorem Fx_ucs (N : Nat) : ∃ ω, UCS P.rP.In (P.Fx N) ω := by
  have hDe : ∀ {a b : Cx}, Eqv a b → P.rP.In a → P.rP.In b := fun h ha => Rct.In_respects h ha
  obtain ⟨G1, ω1, B1, B1', d1, b1, b1'⟩ := P.gq_deriv
  have hq := ucs_of_deriv hDe (fun h => P.gqT_respects h) d1 b1'
  have hbox : ∀ z, P.rP.In z → PBox 1 0 (P.T + 4 + 1) z := fun z hz => in_pboxP P.rP_bd hz q_abs1 q_abs0
  have hk := (kern_ucs 1 0 (P.E1 + 1) (P.T + 4 + 1)).mono hbox
  obtain ⟨G2, ω2, B2, B2', d2, b2, b2'⟩ := P.holo_Hx N
  have hH := ucs_of_deriv hDe (fun h => Hx_respects N h) d2 b2'
  exact ⟨_, ucs_mul (ucs_add hq hk) hH (fun z hz => bd_add (b1 z hz) (kern_bd_box (hbox z hz)))
    (fun z hz => b2 z hz)⟩

/-- **`4|ψ(N+1) − x|` is at most the explicit sum.** -/
theorem psi_bd (N L W t K : Nat) (hL : P.LdHyp L) (hW : t * (2 * N + 4) ≤ W + 1)
    (ht : (P.T + 1) * (P.T + 1) ≤ 2 ^ t) (hK : P.T + 2 ≤ 2 ^ K) :
    R.Le (R.ofQ 4 * R.abs (R.exp (xlog N) + -psiN N))
      (((P.eHz N L * R.ofQ (Q.abs (P.rP.x2 - P.rP.x1)) + P.eHz N L * R.ofQ (Q.abs (P.rP.x2 - P.rP.x1))) +
        (P.eHz N L * R.ofQ (Q.abs (P.rP.x2 - P.rP.x1)) + P.eHz N L * R.ofQ (Q.abs (P.rP.x2 - P.rP.x1))) +
          R.ofQ (mq (16 * K + 24)) * P.aL N L) + pB1 N (cj P.jc) P.T W * R.ofQ (SB P.jc)) := by
  obtain ⟨ω, hF⟩ := P.Fx_ucs N
  exact R.le_trans (c2pi_norm_ge _) (R.le_of_eqv_of_le (norm_respects (eqv_symm (c2pi_sub _ _)))
    (P.zfh_psi N L W t K hL hW ht hK hF))

end ZFC

/-! ## The contour from the half-plane -/

/-- **The contour data from a uniformly zero-free half-plane.** -/
def mkZFC {σ0 : Q} {m0 j m : Nat} (hh : Q.Le (invSucc 1) (sLo σ0 m0 m)) (h3 : Q.Le (sLo σ0 m0 m) 3) (K0 : Nat)
    (hK0 : ∀ (T : Nat) {s : Cx} {j' S' : Nat} (hs' : ZStrip j' s) (hS' : R.Le (norm s) (R.ofQ (mq S'))),
      R.Le (R.ofQ (sLo σ0 m0 m)) s.re → R.Le (R.abs s.im) (R.ofQ (mq T)) →
      R.Le (R.ofQ (invSucc (K0 + kCov j m T))) (norm (zeta1 j' S' s hs' hS')))
    (mP jc T E1 : Nat) (hσc : Q.Lt (σ1 (sLo σ0 m0 m) mP) (cj jc))
    (hw1 : Q.Le (mq 4 * rho mP + invSucc (32 * mP + 31)) 1)
    (hE1a : Q.Lt (σ1 (sLo σ0 m0 m) mP) (1 + -invSucc E1)) (hE1b : Q.Lt (1 + invSucc E1) (cj jc)) : ZFC :=
  ⟨sLo σ0 m0 m, hh, h3, T + 3, K0 + kCov j m (T + 3),
    fun s h => hK0 (T + 3) (zr_edom hh h).1 (zr_edom hh h).2 h.1.1 h.2,
    mP, jc, T, E1, hσc, Nat.le_refl _, hw1, hE1a, hE1b⟩

/-- **The log-derivative hypothesis from `Cx.zeta_ld_log`.** -/
theorem ldHyp_of {σ0 : Q} {m0 j m : Nat} (P : ZFC) (hσR : P.σR = sLo σ0 m0 m) (K : Nat)
    (hK : ∀ (T : Nat) {s : Cx} {j' S' : Nat} (hs' : ZStrip j' s) (hS' : R.Le (norm s) (R.ofQ (mq S'))),
      R.Le (R.ofQ (sLo σ0 m0 m)) s.re → R.Le s.re (R.ofQ 2) → R.Le (R.abs s.im) (R.ofQ (mq T)) →
      R.Le (norm (zeta1D j' S' s hs' hS')) (R.ofQ (mq (K * (Nat.log2 (T + 6) + 1 + 1))) * norm (zeta1 j' S' s hs' hS'))) :
    P.LdHyp (K * (Nat.log2 (P.T + 2 + 6) + 1 + 1)) := fun s h => by
  have hre : R.Le (R.ofQ (sLo σ0 m0 m)) s.re := by
    rw [← hσR]; exact R.le_trans (R.ofQ_le (le_add_of_nonneg_right (Q.add_nonneg (w4_nonneg _)
      (invSucc_nonneg _)))) h.1.1
  have hre2 : R.Le s.re (R.ofQ 2) := R.le_trans h.1.2 (R.ofQ_le (cj_le2 P.jc))
  have hb := hK (P.T + 2) (P.reg.edom s (P.rP_in h)).1 (P.reg.edom s (P.rP_in h)).2 hre hre2 (P.rP_im h)
  exact R.le_of_eqv_of_le (norm_respects (eqv_symm (gd_alg _ _ _))) hb

end Cx

end TDLean.Constructive
