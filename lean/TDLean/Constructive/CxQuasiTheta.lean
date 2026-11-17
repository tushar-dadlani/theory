/-
  TDLean.Constructive.CxQuasiTheta -- **W832: the zero-free, Θ and monotonicity rungs of the quasi-RH ladder at every
  rational `σ ∈ [½, 1)`** (move 8 of `docs/rh_status.md`; generalises `Cx.gd_xi_far`, `Cx.gd_no_right` and
  `Cx.rh_iff_zcut` (one direction each) from `σ = ½`).

  Coordinate: `Cx.ZCut q` is about zeros `w` of `ξ` in `w = s/2`; the level `σ` in `s` is `q = σ/2` in `w`.
  * **`Cx.ThetaLe σ`** (`Θ ≤ σ`): no rational `q > σ/2` lies in the lower cut `Cx.ZCut`.
  * **`Cx.NoZeroQ σ`**: `(s−1)ζ(s) = 0` is impossible for `Re s ≥ σ + 1/(m+1)` (the negative form).
  * `Cx.gq_xi_far`, `Cx.gq_no_right`: under the pointwise `ZeroFreeHalfPlane σ` (`σ ≥ ½`), `ξ` has no zero with
    `Re w ≥ σ/2 + 1/(M+1)`: near `w = ½` `|ξ| ≥ ¼` (`Cx.xi_near_half`), elsewhere every factor of
    `ξ(w) = w·π^{−w}Γ(w)·(2w−1)ζ(2w)` is bounded below.
  * **`Cx.zfh_thetaLe`**: `ZeroFreeHalfPlane σ → ThetaLe σ` (`½ ≤ σ`).
  * **`Cx.mono_thetaLe`**: `MonoFrom σ → ThetaLe σ` (`0 ≤ σ`).
  * **`Cx.thetaLe_nozero`**: `ThetaLe σ → NoZeroQ σ` (`½ ≤ σ`): an exact zero of `(s−1)ζ` is a zero of `ξ` at `s/2`
    (`Cx.xi_zero_of_zeta1`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxQuasiMono
import TDLean.Constructive.CxRHGood
import TDLean.Constructive.CxThetaCut
import TDLean.Constructive.CxMonoConv

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

namespace Cx

/-- **`Θ ≤ σ`**: no rational `q > σ/2` (coordinate `w = s/2`) is in the lower cut of the real parts of the zeros
  of `ξ`. -/
def ThetaLe (σ : Q) : Prop := ∀ q : Q, Q.Lt (σ * invSucc 1) q → ¬ ZCut q

/-- **No exact zero of `(s−1)ζ(s)` with `Re s > σ`.** -/
def NoZeroQ (σ : Q) : Prop :=
  ∀ (j S : Nat) (s : Cx) (hs : ZStrip j s) (hS : R.Le (norm s) (R.ofQ (mq S))) (m : Nat),
    R.Le (R.ofQ (σ + invSucc m)) s.re → Eqv (zeta1 j S s hs hS) (ofR (R.ofQ 0)) → False

/-- **Away from `w = ½`, under the pointwise zero-free half-plane at `σ`**: `1 ≤ C·|ξ(w)|²`. -/
theorem gq_xi_far {σ : Q} (hz : ZeroFreeHalfPlane (R.ofQ σ)) {S k m : Nat} {w : Cx}
    (hq : R.Le (R.ofQ (invSucc 3)) w.re) (hw : R.Le (norm w) (R.ofQ (mq S)))
    (hk : R.Le (R.ofQ (invSucc k)) (norm (w + -hf)))
    (hm : R.Le (R.ofQ (σ + invSucc m)) (w + w).re) :
    ∃ C : Nat, R.Le (R.ofQ 1) (R.ofQ (mq C) * normSq (Xi w)) := by
  have hfd : FD 3 S k w := ⟨hq, hw, hk⟩
  have hc := FD_cdom hfd
  have hX := Xi_strip hfd
  have e1 := zeta1_eq hc.1.1 hc.1.2 ⟨k, hc.2⟩
  have hX2 : Eqv (Xi w) ((w * (exp (-(w * ofR R.lpi)) * Gam 3 S w hq hw)) *
      zeta1 3 (S + S) (w + w) hc.1.1 hc.1.2) :=
    eqv_trans hX (eqv_trans (mul_respects (pw_fact w) (eqv_refl _)) (eqv_trans (swap4 _ _ _ _)
      (mul_respects (eqv_refl _) e1)))
  have hN : R.Eqv (normSq (Xi w)) ((normSq w * (normSq (exp (-(w * ofR R.lpi))) * normSq (Gam 3 S w hq hw))) *
      normSq (zeta1 3 (S + S) (w + w) hc.1.1 hc.1.2)) :=
    R.eqv_trans (normSq_respects hX2) (R.eqv_trans (normSq_mul _ _)
      (R.mul_respects (R.eqv_trans (normSq_mul _ _) (R.mul_respects (R.eqv_refl _) (normSq_mul _ _))) (R.eqv_refl _)))
  have h0 : R.Le (R.ofQ 0) w.re := R.le_trans (R.ofQ_le (invSucc_nonneg 3)) hq
  have hreS : R.Le w.re (R.ofQ (mq S)) := R.le_trans (R.le_abs_self' _) (R.le_trans (abs_re_le w) hw)
  have b1 := one_le_nsq (k := 3) (R.le_trans hq (R.le_trans (R.le_abs_self' _) (abs_re_le w)))
  have b2 := one_le_of_inv (exp_lpi_low h0 hreS)
  have b3 := one_le_of_inv (gam_low_all hq hw)
  obtain ⟨kz, hz⟩ := hz 3 (S + S) (w + w) hc.1.1 hc.1.2 m (R.le_trans (R.le_of_eqv R.ofQ_add) hm)
  have b4 := one_le_nsq hz
  have b := one_le_mul2 (one_le_mul2 b1 (one_le_mul2 b2 b3)) b4
  exact ⟨_, R.le_trans b (R.le_of_eqv (R.mul_respects (R.eqv_refl _) (R.eqv_symm hN)))⟩

theorem gq_quarter {σ : Q} (hσ : Q.Le (invSucc 1) σ) (M : Nat) : Q.Le (invSucc 3) (σ * invSucc 1 + invSucc M) :=
  Q.le_trans (Q.le_of_eqv (by unfold Q.Eqv invSucc; decide : Q.Eqv (invSucc 3) (invSucc 1 * invSucc 1)))
    (Q.le_trans (Q.mul_le_mul (invSucc_nonneg 1) hσ (invSucc_nonneg 1) (Q.le_refl _))
      (Q.le_add_of_nonneg_right (invSucc_nonneg M)))

theorem gq_double (σ : Q) (M : Nat) : Q.Le (σ + invSucc M) ((σ * invSucc 1 + invSucc M) + (σ * invSucc 1 + invSucc M)) := by
  refine Q.le_trans (Q.add_le_add (Q.le_refl _) (le_add_of_nonneg_right (invSucc_nonneg M))) (Q.le_of_eqv ?_)
  qeq

/-- **No zero of `ξ` with `Re w ≥ σ/2 + 1/(M+1)`, under the pointwise zero-free half-plane at `σ ≥ ½`.** -/
theorem gq_no_right {σ : Q} (hz : ZeroFreeHalfPlane (R.ofQ σ)) (hσ : Q.Le (invSucc 1) σ) {S M : Nat} {w : Cx}
    (h0 : Eqv (Xi w) (ofR (R.ofQ 0))) (hw : R.Le (norm w) (R.ofQ (mq S)))
    (hg : R.Le (R.ofQ (σ * invSucc 1 + invSucc M)) w.re) : False := by
  have hq : R.Le (R.ofQ (invSucc 3)) w.re := R.le_trans (R.ofQ_le (gq_quarter hσ M)) hg
  have hm : R.Le (R.ofQ (σ + invSucc M)) (w + w).re :=
    R.le_trans (R.ofQ_le (gq_double σ M)) (R.le_trans (R.le_of_eqv (R.eqv_symm R.ofQ_add)) (R.add_le_add hg hg))
  match (ltQ_margin nHalf).cotrans (norm (w + -hf)) with
  | .inl hl =>
    obtain ⟨C, hC⟩ := gq_xi_far hz hq hw (R.le_of_lt hl) hm
    exact gd_false_of_zero h0 hC
  | .inr hr =>
    have hn := R.le_of_lt hr
    have h1 : R.Le (norm (w + -hf)) (R.ofQ (mq 1)) := R.le_trans hn (R.ofQ_le (invSucc_le_one nHalf))
    have hw4 : R.Le (norm w) (R.ofQ (mq 4)) :=
      R.le_trans (R.le_of_eqv (norm_respects (gd_w_alg w)))
        (R.le_trans (bd_add h1 norm_hf_le) (R.ofQ_le (by unfold Q.Le mq ofInt; decide)))
    have hx := xi_near_half hw4 hn
    have e : R.Eqv (norm (Xi w)) (R.ofQ 0) :=
      R.eqv_trans (norm_respects h0) (R.eqv_trans (norm_ofR _) R.abs_zero_eqv)
    exact absurd (R.ofQ_le_reflect (R.le_trans hx (R.le_of_eqv e))) (by decide)

/-- **The zero-free rung gives the Θ rung**: `ZeroFreeHalfPlane σ → Θ ≤ σ` for `σ ≥ ½`. -/
theorem zfh_thetaLe {σ : Q} (hz : ZeroFreeHalfPlane (R.ofQ σ)) (hσ : Q.Le (invSucc 1) σ) : ThetaLe σ :=
  fun _ hq ⟨w, h0, k, hk⟩ =>
    gq_no_right hz hσ h0 (le_bound_mq (norm w)) (M := k)
      (R.le_trans (R.ofQ_le (Q.add_le_add (Q.le_of_lt hq) (Q.le_refl _))) hk)

/-- **The monotonicity rung gives the Θ rung**: `MonoFrom σ → Θ ≤ σ` for `σ ≥ 0`. -/
theorem mono_thetaLe {σ : Q} (hM : MonoFrom σ) (hσ : Q.Le 0 σ) : ThetaLe σ :=
  fun _ hq ⟨w, h0, k, hk⟩ =>
    monoFrom_nozero hσ hM w k (R.le_trans (R.ofQ_le (Q.add_le_add (Q.le_of_lt hq) (Q.le_refl _))) hk) h0

/-- `Re s ≥ σ + 1/(m+1)` gives `Re (s/2) ≥ σ/2 + 1/(2m+2)`. -/
theorem mcv_re_lowQ {σ : Q} {s : Cx} {m : Nat} (hre : R.Le (R.ofQ (σ + invSucc m)) s.re) :
    R.Le (R.ofQ (σ * invSucc 1 + invSucc (2 * m + 1))) (hf * s).re := by
  have h1 : R.Le (R.ofQ (invSucc 1) * R.ofQ (σ + invSucc m)) (R.ofQ (invSucc 1) * s.re) :=
    R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 1)) hre
  have e : R.Eqv (R.ofQ (σ * invSucc 1 + invSucc (2 * m + 1))) (R.ofQ (invSucc 1) * R.ofQ (σ + invSucc m)) :=
    RE.eqv [] (e1 := .const (σ * invSucc 1 + invSucc (2 * m + 1)))
      (e2 := .mul (.const (invSucc 1)) (.const (σ + invSucc m))) fun v => by simp only [RE.ev]; qeq
  exact R.le_of_eqv_of_le e (R.le_trans h1 (R.le_of_eqv (R.eqv_symm (mcv_re s))))

/-- **The Θ rung excludes exact zeros**: `Θ ≤ σ → NoZeroQ σ` for `σ ≥ ½`. -/
theorem thetaLe_nozero {σ : Q} (hT : ThetaLe σ) (hσ : Q.Le (invSucc 1) σ) : NoZeroQ σ := by
  intro j S s hs hS m hre h0
  have hre1 : R.Le (R.ofQ (invSucc 1)) s.re :=
    R.le_trans (R.ofQ_le (Q.le_trans hσ (Q.le_add_of_nonneg_right (invSucc_nonneg m)))) hre
  have hz := xi_zero_of_zeta1 hs hS hre1 h0
  have hw := mcv_re_lowQ hre
  exact hT (σ * invSucc 1 + invSucc (2 * (2 * m + 1) + 1)) (zc_lt _ _)
    ⟨hf * s, hz, 2 * (2 * m + 1) + 1, R.le_trans (R.ofQ_le (Q.le_of_eqv (zc_half _ _))) hw⟩

end Cx

end TDLean.Constructive
