/-
  TDLean.Constructive.CxLogDerivHolo -- **`−ζ_C'/ζ_C` is differentiable** near every rational point
  of the continuation's domain where `ζ_C` is apart from `0` with a uniform rate.

  * `‖Σ aₙ zⁿ‖ ≤ B(m+1) + 2` on `‖z‖ ≤ ρ m/(m+1)` (`Cx.psumRho_norm_le`), so `ζ_C''` is bounded
    (`Cx.Sdd_bd`).
  * Derivatives restrict to subsets (`Cx.hasDerivOnD_mono`).
  * With `Cx.zetaCD_holo`, `Cx.mulD`, `Cx.invD`, `Cx.negD`: **`(−ζ_C'/ζ_C)' = −(ζ_C''/ζ_C −
    ζ_C'²/ζ_C²)`** on `‖s − z₀‖ ≤ 1/(8m+8)` (`Cx.logDeriv_holo`). On `Re s > 1` this function is
    `−ζ'/ζ = L = Φ + R` (`Cx.Lam_zeta`, `Cx.Phi_R_eq_L`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxDerivRulesD
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Bounds on power series -/

theorem psumN_norm_le {a : Nat → Cx} {B m : Nat} {z : Cx}
    (hT : ∀ n, R.Le (norm (a n * pow z n)) (R.ofQ (mq B * qpw (rad m) n))) : ∀ N,
    R.Le (norm (psumN a z N)) (R.ofQ (mq B * qsum (qpw (rad m)) N))
  | 0 => hT 0
  | N + 1 => R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (psumN_norm_le hT N)
      (hT (N + 1))) (R.le_of_eqv (RE.eqv []
        (e1 := .add (.const (mq B * qsum (qpw (rad m)) N)) (.const (mq B * qpw (rad m) (N + 1))))
        (e2 := .const (mq B * qsum (qpw (rad m)) (N + 1))) fun v => by
          simp only [RE.ev]; unfold Q.Eqv; simp only [qsum, add_num, add_den, mul_num, mul_den,
            Int.natCast_mul]; iring)))

/-- **`‖Σ aₙ zⁿ‖ ≤ B(m+1) + 2`** inside the radius. -/
theorem psumRho_norm_le {a : Nat → Cx} {B : Nat} {ρ : Q} (hρ : Q.Le 0 ρ) (hA : RhoCoeffs a B ρ)
    {m : Nat} {z : Cx} (hz : R.Le (norm z) (R.ofQ (ρ * rad m))) :
    R.Le (norm (psumRho a B ρ hρ hA m z hz)) (R.ofQ (mq (B * (m + 1) + 2))) := by
  have e := psumRho_spec hρ hA hz 0 (radμ B m 0) (Nat.le_refl _)
  have p := R.le_trans (psumN_norm_le (term_bound_rho hρ hA hz) (radμ B m 0)) (R.ofQ_le
    (Q.mul_le_mul_left' (ofInt_nonneg _) (geo_sum_le m _)))
  generalize psumN a z (radμ B m 0) = P at e p
  generalize psumRho a B ρ hρ hA m z hz = S at e ⊢
  refine R.le_of_eqv_of_le (norm_respects (sub_back P S)) (R.le_trans (norm_add_le _ _)
    (R.le_trans (R.add_le_add p (R.le_of_eqv_of_le (norm_neg _) e)) (R.le_of_eqv ?_)))
  exact RE.eqv [] (e1 := .add (.const (mq B * mq (m + 1))) (.const (invSucc 0 + invSucc 0)))
    (e2 := .const (mq (B * (m + 1) + 2))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt,
        invSucc, Int.natCast_mul]; first | iring | (push_cast; iring)

/-- Derivatives restrict to subsets. -/
theorem hasDerivOnD_mono {D D' : Cx → Prop} (hsub : ∀ z, D' z → D z)
    {F F' : (z : Cx) → D z → Cx} {ω : Nat → Nat} (hF : HasDerivOnD D F F' ω) :
    HasDerivOnD D' (fun z hz => F z (hsub z hz)) (fun z hz => F' z (hsub z hz)) ω :=
  fun k z h hz hzh hh => hF k z h (hsub z hz) (hsub _ hzh) hh

theorem D8_DB {z0 : Cx} {m : Nat} {z : Cx} (h : D8 z0 m z) : DB z0 m z :=
  DB_of_small (hz48 h)

/-! ## `−ζ_C'/ζ_C` -/

section
variable {j S k : Nat} {x0 y0 w : Q} (hw : Q.Le 0 w)
  (hbox : ∀ s, Box x0 y0 w s → CDom j S k s) {m : Nat} (hDB : Q.Le (mq 4 * rho m) w)

/-- The bound of `ζ_C''` on `‖s − z₀‖ ≤ 1/(8m+8)`. -/
abbrev BSdd (j S k m : Nat) : Nat :=
  2 * ((2 * (k + 1) + etaB j S) * 2) * (m + 1) * (2 * 1 + 2) * (2 * m + 1 + 1) *
    (2 * (2 * 1) + 2) * (2 * (2 * 1) + 1) + 2

include hDB in
theorem Sdd_bd (s : Cx) (hs : D8 (ctr x0 y0) m s) :
    R.Le (norm (Sdd (zT_uc hw hbox hDB) (fun s _ => zT_bd hw hbox s) s hs))
      (R.ofQ (mq (BSdd j S k m))) := by
  unfold Sdd psumRhoD
  exact psumRho_norm_le _ _ _

include hDB in
theorem inv_zT_holo {K : Nat} (ha : ∀ s, D8 (ctr x0 y0) m s →
      R.Le (R.ofQ (invSucc K)) (norm (zT hw hbox s))) :
    ∃ ω, HasDerivOnD (D8 (ctr x0 y0) m) (fun s hs => inv (zT hw hbox s) ⟨K, ha s hs⟩)
      (fun s hs => -(zTD hw hbox s * (inv (zT hw hbox s) ⟨K, ha s hs⟩ *
        inv (zT hw hbox s) ⟨K, ha s hs⟩))) ω := by
  have h1 := hasDerivOnD_mono (D' := D8 (ctr x0 y0) m) (fun z hz => D8_DB hz)
    (zT_hasDeriv hw hbox hDB)
  have h2 := invD (D := D8 (ctr x0 y0) m) (F := fun s _ => zT hw hbox s)
    (F' := fun s _ => zTD hw hbox s) h1 (fun s _ => zTD_bd hw hbox s) ha
  exact ⟨_, h2⟩

theorem invB_bd {K : Nat} (s : Cx) (a : Apart0 (zT hw hbox s)) (ha : a.k = K) :
    R.Le (norm (inv (zT hw hbox s) a)) (R.ofQ (mq (2 * (K + 1)))) := by
  have hi := norm_inv_le (zT hw hbox s) a
  rw [ha] at hi
  exact hi

theorem invD_bd {K : Nat} (s : Cx) (a : Apart0 (zT hw hbox s)) (ha : a.k = K) :
    R.Le (norm (-(zTD hw hbox s * (inv (zT hw hbox s) a * inv (zT hw hbox s) a))))
      (R.ofQ (mq ((2 * (k + 1) * (2 * (k + 1)) + etaDB j S) *
        ((2 * (K + 1)) * (2 * (K + 1)))))) := by
  have hi := norm_inv_le (zT hw hbox s) a
  rw [ha] at hi
  exact R.le_of_eqv_of_le (norm_neg _) (R.le_trans (norm_mul_le_of (zTD_bd hw hbox s))
    (R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _) (R.le_trans (norm_mul_le_of hi)
      (R.mul_le_mul_ofQ (ofInt_nonneg _) hi))) (R.le_of_eqv (RE.eqv []
        (e1 := .mul (.const (mq (2 * (k + 1) * (2 * (k + 1)) + etaDB j S)))
          (.mul (.const (mq (2 * (K + 1)))) (.const (mq (2 * (K + 1))))))
        (e2 := .const (mq ((2 * (k + 1) * (2 * (k + 1)) + etaDB j S) *
          ((2 * (K + 1)) * (2 * (K + 1)))))) fun v => by qr2))))

include hDB in
/-- **`−ζ_C'/ζ_C` is differentiable** near `z₀`, given `ζ_C` apart from `0` there with the rate
  `1/(K+1)`. -/
theorem logDeriv_holo {K : Nat} (ha : ∀ s, D8 (ctr x0 y0) m s →
      R.Le (R.ofQ (invSucc K)) (norm (zT hw hbox s))) :
    ∃ ω, HasDerivOnD (D8 (ctr x0 y0) m)
      (fun s hs => -(zTD hw hbox s * inv (zT hw hbox s) ⟨K, ha s hs⟩))
      (fun s hs => -(Sdd (zT_uc hw hbox hDB) (fun s _ => zT_bd hw hbox s) s hs *
          inv (zT hw hbox s) ⟨K, ha s hs⟩ +
        zTD hw hbox s * -(zTD hw hbox s * (inv (zT hw hbox s) ⟨K, ha s hs⟩ *
          inv (zT hw hbox s) ⟨K, ha s hs⟩)))) ω := by
  obtain ⟨_, hI⟩ := inv_zT_holo hw hbox hDB ha
  have hD := zetaCD_holo hw hbox hDB
  have hM := mulD hD hI (fun s _ => zTD_bd hw hbox s) (fun s hs => Sdd_bd hw hbox hDB s hs)
    (fun s hs => invB_bd hw hbox s ⟨K, ha s hs⟩ rfl)
    (fun s hs => invD_bd hw hbox s ⟨K, ha s hs⟩ rfl)
  have hN := negD hM
  exact ⟨_, hN⟩

end

end Cx

end TDLean.Constructive
