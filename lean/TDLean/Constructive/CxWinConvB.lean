/-
  TDLean.Constructive.CxWinConvB -- **W1183: `ξ′/ξ ≪ 1 + |t|` on a vertical strip inside a zero-free half-plane**
  (move 18 / Θ link, converse, step 2; a consequence of a hypothesis; RH stays open).

  Under `ZeroFreeHalfPlaneU θ` (rational `θ`), on a strip `a ≤ Re w ≤ a′` of the `w = s/2` plane with
  `sLo(θ, M, M) ≤ 2a` (the left edge of the cover of W391–W395), `1/4 ≤ a` and `a′ + 1/(k₀+1) ≤ 1/2`:

      ξ′/ξ(w) = 1/w + 2·G′/G(2w) + ψ(w) − log π      (`Cx.wc_xi_logd_G`, W1182; `G(s) = (s − 1)ζ(s)`)

  with `|1/w| ≤ 8`, `|G′/G(2w)| ≤ 2K(log₂(2T+6) + 2)` (**`Cx.zeta_ld_log`**, W395), `|ψ(w)| ≤ C_ψ + T + Z₀ + 5`
  (`Cx.psi_all`, `log n ≤ n`) and `log π ≤ 4`. So:
  * `Cx.wc_fd`: the points `w + q` (`0 ≤ q ≤ 1/(2k₀+2)`) lie in `FD 3 (T+2) (2k₀+1)`;
  * **`Cx.wc_xi_ld`**: one constant `L` with `‖ξ′(w)·(1/ξ(w))‖ ≤ L·(T + 1)` for every `w` with `a ≤ Re w ≤ a′`,
    `|Im w| ≤ T`, and any apartness witness of `ξ(w)` (the bound does not depend on the witness or on the rates).

  Nothing here is progress on RH. Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxWinConvA
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

namespace Cx

theorem wc_log2_le (n : Nat) : Nat.log2 n ≤ n := by
  refine log2_le_of_lt ?_
  have h : n < 2 ^ n := Nat.lt_two_pow_self
  rw [Nat.pow_succ]
  generalize 2 ^ n = p at h ⊢
  omega

theorem wc_sLo_ge (θ : Q) (M : Nat) : Q.Le (θ + invSucc M) (sLo θ M M) :=
  Q.le_trans (le_add_of_nonneg_right (mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _)))
    (le_add_of_nonneg_right (q_th_nn M))

/-- `1/(k+1) = 1/(2k+2) + 1/(2k+2)`. -/
theorem wc_half_inv (k : Nat) : Q.Eqv (invSucc k) (invSucc (2 * k + 1) + invSucc (2 * k + 1)) := by
  unfold Q.Eqv invSucc; simp only [add_num, add_den]; push_cast; iring

/-- The points `w + q`, `0 ≤ q ≤ 1/(2k₀+2)`, of the strip are in `FD 3 (T+2) (2k₀+1)`. -/
theorem wc_fd {a a' q : Q} {k0 T : Nat} (ha4 : Q.Le (invSucc 3) a) (ha' : Q.Le (a' + invSucc k0) (invSucc 1))
    (hq0 : Q.Le 0 q) (hq : Q.Le q (invSucc (2 * k0 + 1))) {w : Cx} (h1 : R.Le (R.ofQ a) w.re)
    (h2 : R.Le w.re (R.ofQ a')) (hT : R.Le (R.abs w.im) (R.ofQ (mq T))) :
    FD 3 (T + 2) (2 * k0 + 1) (w + ofR (R.ofQ q)) := by
  have hre : R.Eqv (w + ofR (R.ofQ q)).re (w.re + R.ofQ q) := R.eqv_refl _
  have hw0 : R.Le (R.ofQ (invSucc 3)) w.re := R.le_trans (R.ofQ_le ha4) h1
  have hwq : R.Le w.re (w.re + R.ofQ q) :=
    R.le_trans (R.le_of_eqv (RE.eqv [w.re] (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by qrc))
      (R.add_le_add (R.le_refl _) (R.ofQ_le hq0))
  -- `a' + q ≤ 1`
  have hk1 : Q.Le (invSucc (2 * k0 + 1)) (invSucc 1) := invSucc_anti (by omega)
  have hak : Q.Le a' (invSucc 1) := Q.le_trans (le_add_of_nonneg_right (invSucc_nonneg k0)) ha'
  have haq : Q.Le (a' + q) (mq 1) :=
    Q.le_trans (Q.add_le_add hak (Q.le_trans hq hk1)) (by unfold Q.Le invSucc mq ofInt; decide)
  refine ⟨R.le_trans hw0 hwq, ?_, ?_⟩
  · show R.Le (R.abs (w.re + R.ofQ q) + R.abs (w.im + R.ofQ 0)) _
    have r0 : R.Le (R.ofQ 0) (w.re + R.ofQ q) := R.le_trans (R.ofQ_le (invSucc_nonneg 3)) (R.le_trans hw0 hwq)
    have r1 : R.Le (w.re + R.ofQ q) (R.ofQ (mq 1)) :=
      R.le_trans (R.add_le_add h2 (R.le_refl _)) (R.le_trans (R.le_of_eqv R.ofQ_add) (R.ofQ_le haq))
    have i1 : R.Le (R.abs (w.im + R.ofQ 0)) (R.ofQ (mq T)) :=
      R.le_of_eqv_of_le (R.abs_respects (RE.eqv [w.im] (e1 := .add (.var 0) (.const 0)) (e2 := .var 0) fun v => by qrc)) hT
    refine R.le_trans (R.add_le_add (xe_abs_of r0 r1) i1) (R.le_of_eqv_of_le (RE.eqv []
      (e1 := .add (.const (mq 1)) (.const (mq T))) (e2 := .const (mq (T + 1))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [add_num, add_den]; push_cast; iring)
      (R.ofQ_le (mq_le_of (by omega))))
  · -- `‖w + q − ½‖ ≥ ½ − a′ − q ≥ 1/(2k₀+2)`
    have hQ : Q.Le (invSucc (2 * k0 + 1)) (invSucc 1 + -(a' + q)) := by
      have e := wc_half_inv k0
      have s4 : Q.Le ((a' + q) + invSucc (2 * k0 + 1)) (invSucc 1) := by
        have t1 : Q.Le (a' + q + invSucc (2 * k0 + 1)) (a' + invSucc k0) := by
          refine Q.le_trans (Q.le_of_eqv (show Q.Eqv (a' + q + invSucc (2 * k0 + 1)) (a' + (q + invSucc (2 * k0 + 1))) by
            unfold Q.Eqv; simp only [add_num, add_den]; push_cast; iring)) (Q.add_le_add (Q.le_refl a') ?_)
          exact Q.le_trans (Q.add_le_add hq (Q.le_refl _)) (Q.le_of_eqv (Q.eqv_symm e))
        exact Q.le_trans t1 ha'
      refine Q.le_trans (Q.le_of_eqv (show Q.Eqv (invSucc (2 * k0 + 1)) (((a' + q) + invSucc (2 * k0 + 1)) + -(a' + q)) by
        generalize invSucc (2 * k0 + 1) = i; generalize a' + q = b; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den]; push_cast; iring))
        (Q.add_le_add s4 (Q.le_refl _))
    have r2 : R.Le (w.re + R.ofQ q) (R.ofQ (a' + q)) :=
      R.le_trans (R.add_le_add h2 (R.le_refl _)) (R.le_of_eqv R.ofQ_add)
    have hneg : R.Le (R.ofQ (invSucc 1 + -(a' + q))) (-((w + ofR (R.ofQ q) + -hf).re)) := by
      have e2 : R.Eqv (-((w + ofR (R.ofQ q) + -hf).re)) (R.ofQ (invSucc 1) + -(w.re + R.ofQ q)) :=
        RE.eqv [w.re] (e1 := .neg (.add (.add (.var 0) (.const q)) (.neg (.const (invSucc 1)))))
          (e2 := .add (.const (invSucc 1)) (.neg (.add (.var 0) (.const q)))) fun v => by qrc
      refine R.le_trans ?_ (R.le_of_eqv (R.eqv_symm e2))
      refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc 1 + -(a' + q)))
        (e2 := .add (.const (invSucc 1)) (.neg (.const (a' + q)))) fun v => by simp only [RE.ev]; exact Q.eqv_refl _))
        (R.add_le_add (R.le_refl _) (R.neg_le_neg r2))
    exact R.le_trans (R.ofQ_le hQ) (R.le_trans hneg (R.le_trans (R.le_trans (R.le_abs_self' _)
      (R.le_of_eqv (R.abs_neg_eqv _))) (abs_re_le _)))

/-- The constant part of `Cx.psi_all` at `j = 3`, `N = Z₀ + 1`. -/
abbrev wcCps : R :=
  R.ofQ (mq (2 * (1 * 2)) * mq (2 * (15 + 1)) * invSucc 0 * mq (NSt 1 + 1)) +
    (R.lnat (2 * 1 + 1) + R.ofQ 2 + (R.ofQ (mq 1) + R.ofQ (mq (2 * (2 * 1 + 1 + 1)))) + R.ofQ (mq 1)) +
    R.ofQ (mq (8 * (Z0 + 1))) + R.ofQ (mq (2 * (3 + 1)))

theorem wc_psi_alg (C X l q r p c8 c2 : R) :
    R.Eqv (C + (X + l + q + r + p) + c8 + c2) ((C + (l + q + r + p) + c8 + c2) + X) :=
  RE.eqv [C, X, l, q, r, p, c8, c2]
    (e1 := .add (.add (.add (.var 0) (.add (.add (.add (.add (.var 1) (.var 2)) (.var 3)) (.var 4)) (.var 5))) (.var 6)) (.var 7))
    (e2 := .add (.add (.add (.add (.var 0) (.add (.add (.add (.var 2) (.var 3)) (.var 4)) (.var 5))) (.var 6)) (.var 7)) (.var 1))
    fun v => by qrc

/-- **`|ψ(w)| ≤ ⌈C_ψ⌉ + S + Z₀ + 3`** on `Re w ≥ 1/4`, `‖w‖ ≤ S`. -/
theorem wc_psi_bd {S : Nat} {w : Cx} (hw : ZStrip 3 w) (hS : R.Le (norm w) (R.ofQ (mq S))) :
    R.Le (norm (GamD 3 S w hw hS * inv _ (gaA hw hS))) (R.ofQ (mq (R.bound wcCps + (S + (Z0 + 1) + 2)))) := by
  have hp := psi_all (j := 3) (S := S) (N := Z0 + 1) (Nat.le_refl _) hw hS (gaA hw hS)
  refine R.le_trans hp (R.le_trans (R.le_of_eqv (wc_psi_alg _ _ _ _ _ _ _ _)) ?_)
  refine R.le_trans (R.add_le_add (R.le_trans (R.le_abs_self' _) (R.abs_le_bound wcCps)) (R.lnat_le_nat _)) ?_
  exact R.le_of_eqv (RE.eqv [] (e1 := .add (.const (mq (R.bound wcCps))) (.const (mq (S + (Z0 + 1) + 2))))
    (e2 := .const (mq (R.bound wcCps + (S + (Z0 + 1) + 2)))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [add_num, add_den]; push_cast; iring)

/-- `‖D·(1/G)‖ ≤ 2B` from `‖D‖ ≤ B‖G‖`. -/
theorem wc_ratio_bd {D G : Cx} (a : Apart0 G) {B : Nat} (h : R.Le (norm D) (R.ofQ (mq B) * norm G)) :
    R.Le (norm (D * inv G a)) (R.ofQ (mq (2 * B))) := by
  have hB : R.Le (R.ofQ 0) (R.ofQ (mq B)) := R.ofQ_le (ofInt_nonneg _)
  refine R.le_trans (norm_mul_le _ _) (R.le_trans (R.mul_le_mul_nonneg h (norm_nonneg _)) ?_)
  refine R.le_trans (R.le_of_eqv (RE.eqv [norm G, norm (inv G a)] (e1 := .mul (.mul (.const (mq B)) (.var 0)) (.var 1))
    (e2 := .mul (.const (mq B)) (.mul (.var 0) (.var 1))) fun v => by qrc)) ?_
  refine R.le_trans (R.mul_le_mul_left' hB (norm_mul_inv_le2 G a)) (R.le_of_eqv ?_)
  exact RE.eqv [] (e1 := .mul (.const (mq B)) (.const 2)) (e2 := .const (mq (2 * B))) fun v => by
    simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, show (2 : Q).num = 2 from rfl,
      show (2 : Q).den = 1 from rfl]; push_cast; iring

theorem wc_L_nat (K C Z T : Nat) :
    8 + (2 * (K * (Nat.log2 (2 * T + 6) + 1 + 1)) + 2 * (K * (Nat.log2 (2 * T + 6) + 1 + 1))) +
      (C + (T + 2 + (Z + 1) + 2) + 4) ≤ (40 * K + C + Z + 18) * (T + 1) := by
  have hl := wc_log2_le (2 * T + 6)
  generalize Nat.log2 (2 * T + 6) = l at hl
  have h1 : K * (l + 1 + 1) ≤ K * (2 * T + 8) := Nat.mul_le_mul_left K (by omega)
  have e : (40 * K + C + Z + 18) * (T + 1) = 40 * (K * T) + 40 * K + C * T + C + Z * T + Z + 18 * T + 18 := by
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.mul_assoc]; omega
  have e2 : K * (2 * T + 8) = 2 * (K * T) + 8 * K := by
    simp only [Nat.mul_add]; rw [Nat.mul_left_comm]; rw [Nat.mul_comm K 8]
  rw [e]; rw [e2] at h1
  have := Nat.zero_le (C * T); have := Nat.zero_le (Z * T)
  omega

/-- **`‖ξ′/ξ(w)‖ ≤ L·(T + 1)`** on the strip `a ≤ Re w ≤ a′`, `|Im w| ≤ T`, under `ZeroFreeHalfPlaneU θ`. -/
theorem wc_xi_ld {θ : Q} (hz : ZeroFreeHalfPlaneU (R.ofQ θ)) {M : Nat}
    (hj : Q.Le (invSucc 2) (θ + invSucc M)) (h0 : Q.Le 0 (θ + invSucc M)) (h1 : Q.Le (θ + invSucc M) 1)
    (hm : Q.Le (mq 4 * rho M) 1) {a a' : Q} {k0 : Nat}
    (ha : Q.Le (sLo θ M M) (a + a)) (ha4 : Q.Le (invSucc 3) a) (ha' : Q.Le (a' + invSucc k0) (invSucc 1)) :
    ∃ L : Nat, ∀ (T : Nat) (w : Cx) (aX : Apart0 (Xi w)), R.Le (R.ofQ a) w.re → R.Le w.re (R.ofQ a') →
      R.Le (R.abs w.im) (R.ofQ (mq T)) → R.Le (norm (Xid w * inv (Xi w) aX)) (R.ofQ (mq (L * (T + 1)))) := by
  obtain ⟨K, hK⟩ := zeta_ld_log hz hj h0 h1 hm
  refine ⟨40 * K + R.bound wcCps + Z0 + 18, fun T w aX hw1 hw2 hT => ?_⟩
  have e0 : Eqv (w + ofR (R.ofQ 0)) w := eqv_symm (add_zero' w)
  have hw : FD 3 (T + 2) (2 * k0 + 1) w := FD_respects e0 (wc_fd ha4 ha' (Q.le_refl 0) (invSucc_nonneg _) hw1 hw2 hT)
  have hsh : ∀ M', 2 * k0 + 1 ≤ M' → FD 3 (T + 2) (2 * k0 + 1) (w + ofR (R.ofQ (invSucc M'))) := fun M' hM' =>
    wc_fd ha4 ha' (invSucc_nonneg _) (invSucc_anti hM') hw1 hw2 hT
  have hc := FD_cdom hw
  -- the rate of `G(2w)`
  have hσ : R.Le (R.ofQ θ + R.ofQ (invSucc M)) (w + w).re := by
    refine R.le_trans (R.le_of_eqv R.ofQ_add) (R.le_trans (R.ofQ_le (Q.le_trans (wc_sLo_ge θ M) ha))
      (R.le_trans (R.le_of_eqv (R.eqv_symm R.ofQ_add)) (R.add_le_add hw1 hw1)))
  obtain ⟨k1, hk1⟩ := hz M (T + 2 + (T + 2))
  have aG : Apart0 (zeta1 3 (T + 2 + (T + 2)) (w + w) hc.1.1 hc.1.2) :=
    ⟨k1, hk1 3 (T + 2 + (T + 2)) (w + w) hc.1.1 hc.1.2 hc.1.2 hσ⟩
  have hX := wc_xi_logd_G hw hsh aX aG
  -- the four bounds
  have b1 : R.Le (norm (inv w ⟨3, FD_apart0 hw⟩)) (R.ofQ (mq (2 * (3 + 1)))) := norm_inv_le w ⟨3, FD_apart0 hw⟩
  have hre : R.Le (R.ofQ (sLo θ M M)) (w + w).re :=
    R.le_trans (R.ofQ_le ha) (R.le_trans (R.le_of_eqv (R.eqv_symm R.ofQ_add)) (R.add_le_add hw1 hw1))
  have hak : Q.Le a' (invSucc 1) := Q.le_trans (le_add_of_nonneg_right (invSucc_nonneg k0)) ha'
  have hre2 : R.Le (w + w).re (R.ofQ 2) :=
    R.le_trans (R.add_le_add hw2 hw2) (R.le_trans (R.le_of_eqv R.ofQ_add) (R.ofQ_le (Q.le_trans
      (Q.add_le_add hak hak) (by unfold Q.Le invSucc; decide))))
  have hT2 : R.Le (R.abs (w + w).im) (R.ofQ (mq (2 * T))) :=
    R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add hT hT) (R.le_of_eqv (RE.eqv []
      (e1 := .add (.const (mq T)) (.const (mq T))) (e2 := .const (mq (2 * T))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [add_num, add_den]; push_cast; iring)))
  have b2 := wc_ratio_bd aG (hK (2 * T) hc.1.1 hc.1.2 hre hre2 hT2)
  have b3 := wc_psi_bd (FD_gd hw).1 (FD_gd hw).2
  have b4 : R.Le (norm (-ofR R.lpi)) (R.ofQ (mq 4)) := R.le_of_eqv_of_le (norm_neg _) norm_lpi_le
  have hb := bd_add (bd_add b1 (bd_add b2 b2)) (bd_add b3 b4)
  refine R.le_trans (R.le_of_eqv (norm_respects hX)) (R.le_trans hb (R.ofQ_le (ofInt_le (Int.ofNat_le.mpr ?_))))
  exact wc_L_nat K (R.bound wcCps) Z0 T

end Cx

end TDLean.Constructive
