/-
  TDLean.Constructive.CxCIFHolo -- **the Cauchy integral formula implies holomorphy** (a
  constructive Morera/Weierstrass step).

  If `F` is uniformly continuous and bounded on `‖w − z₀‖ ≤ 3ρ` and satisfies
  `∮ F(w)/(w − z) dw = 2πi F(z)` for `‖z − z₀‖ ≤ ρ/4`, then
  * `‖F(z) − Σ_{n<N} aₙ (z − z₀)ⁿ‖ ≤ 2C 2^{−N}` (`Cx.taylor_cif`), so `F(z) = S(z − z₀)`
    (`Cx.F_eq_S_cif`);
  * **`F` has a derivative** on `‖z − z₀‖ ≤ ρ/4`, namely `S'(z − z₀)`, with an explicit modulus
    (`Cx.cif_holo`).
  No derivative of `F` is assumed: this is how limits of holomorphic functions are holomorphic.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxPsiHolo
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

section
variable {F : Cx → Cx} {z0 : Cx} {m : Nat} {ωu : Nat → Nat} {BS : Nat}
  (hFuc : ∀ k z w, DS z0 m z → DS z0 m w → R.Le (norm (z + -w)) (R.ofQ (invSucc (ωu k))) →
    R.Le (norm (F z + -F w)) (R.ofQ (invSucc k)))
  (hFB : ∀ w, DS z0 m w → R.Le (norm (F w)) (R.ofQ (mq BS)))
  (hCIF : ∀ z (hz4 : R.Le (norm (z + -z0)) (R.ofQ (invSucc (4 * m + 3)))) (ω : Nat → Nat)
    (hG : UC01 (fun t => (F (cpath z0 (R.ofQ (rho m)) t) * civ z0 m z (hz_half hz4) t) *
      dpath (R.ofQ (rho m)) t) ω), Eqv (int01 _ hG) (c2pi * F z))

include hCIF in
/-- **Taylor expansion from the Cauchy formula.** -/
theorem taylor_cif {z : Cx} (hz4 : R.Le (norm (z + -z0)) (R.ofQ (invSucc (4 * m + 3))))
    (N : Nat) :
    R.Le (norm (F z + -esum (fun n => pow (z + -z0) n * tcoef hFuc hFB n) N))
      (R.ofQ (cR m BS N + cR m BS N)) := by
  obtain ⟨_, hG⟩ := uc_Gt (hz_half hz4) hFuc hFB
  have e := hCIF z hz4 _ hG
  have b := expand_bound hFuc hFB hz4 N hG
  exact R.le_trans (norm_le_c2pi_mul _) (R.le_of_eqv_of_le (norm_respects (eqv_trans
    (csub_alg' _ _ _) (add_respects (eqv_symm e) (eqv_refl _)))) b)

include hCIF in
/-- **`F(z) = S(z − z₀)`** for `‖z − z₀‖ ≤ ρ/4`, from the Cauchy formula. -/
theorem F_eq_S_cif {z : Cx} (hz4 : R.Le (norm (z + -z0)) (R.ofQ (invSucc (4 * m + 3)))) :
    Eqv (F z) (Ssum hFuc hFB (z + -z0) (hu4 hz4)) := by
  refine eqv_of_norm_sub (R.le_of_le_add_small (c := 3) fun k => ?_)
  obtain ⟨N, hN⟩ : ∃ N, N = radμ (2 * (BS * 2)) 1 k +
      2 * (BS * (2 * (2 * m + 1 + 1)) * (16 * 1)) * (k + 1) := ⟨_, rfl⟩
  have t := taylor_cif hFuc hFB hCIF hz4 (N + 1)
  have t' := R.le_trans t (R.ofQ_le (Q.le_trans (cR_small m BS (N + 1)) (ofInt_mul_invSucc_le
    (S := 2 * (BS * (2 * (2 * m + 1 + 1)) * (16 * 1))) (m := k) (p := N + 1) (by omega))))
  have p := psumRho_spec (invSucc_nonneg m) (tcoef_rho hFuc hFB) (hu4 hz4) k N (by omega)
  have e := esum_psumN (tcoef hFuc hFB) (z + -z0) N
  refine R.le_of_eqv_of_le (norm_respects (sub_split_eqv _ (psumN (tcoef hFuc hFB) (z + -z0) N) _))
    (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (R.le_of_eqv_of_le (norm_respects
      (add_respects (eqv_refl _) (neg_respects (eqv_symm e)))) t') p) (R.le_of_eqv ?_)))
  exact RE.eqv [] (e1 := .add (.const (invSucc k)) (.const (invSucc k + invSucc k)))
    (e2 := .add (.const 0) (.const (ofInt ((3 : Nat) : Int) * invSucc k))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, ofInt,
        invSucc, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; first | iring | (push_cast; iring)

/-- The disk `‖z − z₀‖ ≤ ρ/4`. -/
abbrev D4 (z0 : Cx) (m : Nat) (z : Cx) : Prop := R.Le (norm (z + -z0)) (R.ofQ (invSucc (4 * m + 3)))

include hCIF in
/-- **The Cauchy formula implies holomorphy**: `F` has the derivative `S'(z − z₀)` on
  `‖z − z₀‖ ≤ ρ/4`. -/
theorem cif_holo :
    HasDerivOnD (D4 z0 m) (fun z _ => F z)
      (fun z hz => psumRhoD (invSucc_nonneg m) (Q.le_refl (invSucc m)) (tcoef_rho hFuc hFB) 1
        (z + -z0) (hu4 hz))
      (fun k => dC (2 * (BS * 2)) m 1 * (k + 1)) := by
  intro k z h hz hzh hh
  have huh : R.Le (norm ((z + -z0) + h)) (R.ofQ (rho m * rad 1)) :=
    R.le_of_eqv_of_le (norm_respects (eqv_symm (sh_alg _ _ _))) (hu4 hzh)
  have hS := psumRho_hasDeriv (invSucc_nonneg m) (Q.le_refl (invSucc m)) (tcoef_rho hFuc hFB) 1 k
    (z + -z0) h (hu4 hz) huh hh
  have e1 : Eqv (F (z + h)) (Ssum hFuc hFB ((z + -z0) + h) huh) :=
    eqv_trans (F_eq_S_cif hFuc hFB hCIF hzh) (psumRho_respects _ _ _ _ (sh_alg _ _ _))
  have e0 := F_eq_S_cif hFuc hFB hCIF hz
  exact R.le_of_eqv_of_le (norm_respects (add_respects (add_respects e1 (neg_respects e0))
    (eqv_refl _))) hS

end

end Cx

end TDLean.Constructive
