/-
  TDLean.Constructive.CxOddR2 -- **W1358: the theta transformation of an odd character at real arguments**
  (Dirichlet L-function layer, odd characters, rung L3h).

  UNCONDITIONAL. For a modulus `N = P + 1`, an odd separable character table `v` (the hypotheses of
  `Cx.theta_odd_rat`), `w(n) = v(n mod N)`, and real `y ∈ [1/(L+1), L+1]` with `z = 1/y`:

    **`Cx.theta_odd_real`**: `y³ Ψ₁(y²/N²) = N τ' Ψ₁(z²)`,

  where `Ψ₁(s) = Σ_{m≥1} w(m) m e^{−πm²s}` and `τ' = −iτ`, `τ = Σ_{t<N} v(t) e(t/N)`. In the classical
  normalisation `θ₁(t) = Σ_{n∈ℤ} χ(n) n e^{−πn²t/N}` this is `θ₁(t) = −i τ(χ) t^{−3/2} θ₁(1/t)/√N`.
  The proof approximates `y` by rationals `r`, uses the rational identity (`Cx.theta_odd_rat`), the continuity of
  `Ψ₁` (`Cx.psiw1_close`) on both sides, `|y³ − r³| ≤ 3B²|y − r|` (`Cx.cube_close`) and `‖Nτ'‖ ≤ 2N²`.
  Nothing about zeros.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxOddR1
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Small estimates -/

/-- `|a³ − b³| ≤ 3B²|a − b|`. -/
theorem cube_close {a b : R} {B : Nat} (ha : R.Le (R.abs a) (R.ofQ (mq B))) (hb : R.Le (R.abs b) (R.ofQ (mq B))) :
    R.Le (R.abs (a * (a * a) + -(b * (b * b)))) (R.ofQ (mq (3 * (B * B))) * R.abs (a + -b)) := by
  have h1 := R.abs_mul_le_sq ha ha
  have h2 := R.abs_mul_le_sq ha hb
  have h3 := R.abs_mul_le_sq hb hb
  have hs : R.Le (R.abs (a * a + (a * b + b * b))) (R.ofQ (mq (3 * (B * B)))) :=
    R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add h1 (R.le_trans (R.abs_add_le _ _)
      (R.add_le_add h2 h3))) (R.le_of_eqv (RE.eqv [] (e1 := .add (.mul (.const (mq B)) (.const (mq B)))
        (.add (.mul (.const (mq B)) (.const (mq B))) (.mul (.const (mq B)) (.const (mq B)))))
        (e2 := .const (mq (3 * (B * B)))) fun v => by qrv)))
  exact R.le_of_eqv_of_le (R.abs_respects (RE.eqv [a, b]
    (e1 := .add (.mul (.var 0) (.mul (.var 0) (.var 0))) (.neg (.mul (.var 1) (.mul (.var 1) (.var 1)))))
    (e2 := .mul (.add (.mul (.var 0) (.var 0)) (.add (.mul (.var 0) (.var 1)) (.mul (.var 1) (.var 1))))
      (.add (.var 0) (.neg (.var 1)))) fun v => by qring))
    (R.abs_mul_le_of (ofInt_nonneg _) hs)

/-- `|a³| ≤ B³`. -/
theorem cube_bd {a : R} {B : Nat} (ha : R.Le (R.abs a) (R.ofQ (mq B))) :
    R.Le (R.abs (a * (a * a))) (R.ofQ (mq (B * B * B))) :=
  R.le_trans (R.abs_mul_le_of (ofInt_nonneg _) ha) (R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _)
    (R.abs_mul_le_sq ha ha)) (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq B)) (.mul (.const (mq B))
      (.const (mq B)))) (e2 := .const (mq (B * B * B))) fun v => by qrv)))

/-- `‖N τ'‖ ≤ 2N²`. -/
theorem tauN_bd (P : Nat) (v : Nat → Int) (hb : ∀ r, r < P + 1 → -1 ≤ v r ∧ v r ≤ 1) :
    R.Le (norm (ofR (R.ofQ (mq (P + 1))) * tauO P v)) (R.ofQ (mq ((P + 1) * (2 * (P + 1))))) := by
  have ht : R.Le (norm (tauO P v)) (R.ofQ (mq (2 * (P + 1)))) := by
    unfold tauO
    exact R.le_of_eqv_of_le (norm_neg _) (R.le_trans (norm_mul_le_of norm_I) (R.le_trans
      (R.mul_le_mul_ofQ (ofInt_nonneg _) (tauG_bd P v hb)) (R.le_of_eqv (RE.eqv []
        (e1 := .mul (.const (mq 1)) (.const (mq (2 * (P + 1))))) (e2 := .const (mq (2 * (P + 1))))
        fun v => by qrv))))
  refine R.le_of_eqv_of_le (norm_ofR_mul _ _) (R.le_trans (R.mul_le_mul_nonneg
    (R.le_of_eqv (R.abs_of_nonneg (R.ofQ_le (ofInt_nonneg _)))) (norm_nonneg _)) ?_)
  exact R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _) ht) (R.le_of_eqv (RE.eqv []
    (e1 := .mul (.const (mq (P + 1))) (.const (mq (2 * (P + 1))))) (e2 := .const (mq ((P + 1) * (2 * (P + 1)))))
    fun v => by qrv))

theorem ofR_cube (r : R) (D : Cx) : Eqv (ofR (r * (r * r)) * D) (ofR r * (ofR r * (ofR r * D))) :=
  eqv_trans (mul_respects (eqv_trans (ofR_mul' _ _) (mul_respects (eqv_refl _) (ofR_mul' _ _))) (eqv_refl _))
    (CE.eqv [ofR r, D] (e1 := .mul (.mul (.var 0) (.mul (.var 0) (.var 0))) (.var 1))
      (e2 := .mul (.var 0) (.mul (.var 0) (.mul (.var 0) (.var 1)))) (fun v => by cering) (fun v => by cering))

/-! ## Constants -/

abbrev odK1 (L P : Nat) : Nat := p1K (chL0 L P)
abbrev odK2 (L : Nat) : Nat := p1K (thL0 L)
abbrev odTB (L P : Nat) : Nat := odK1 L P * (0 + 2) + 2
abbrev odA (P : Nat) : Nat := (P + 1) * (2 * (P + 1))
abbrev odD (L P k : Nat) : Nat :=
  psD1 (odK1 L P) 0 (thBL L * thBL L) (thBL L * thBL L * thBL L * (k + 1)) +
    psD1 (odK2 L) 0 (thBL L * thBL L) (odA P * (k + 1))
abbrev odE (L P k : Nat) : Nat := 3 * eF (thBL L) (odD L P k) (odTB L P) k (2 * L + 2)

theorem odE_cube {B D T k M : Nat} (hB : 0 < B) (hM : 0 < M) :
    3 * (B * B) * (T * (k + 1) + 1) ≤ 3 * eF B D T k M := by
  have h1 : T * (k + 1) + 1 ≤ (T + 1) * (k + 1) := by
    have : (T + 1) * (k + 1) = T * (k + 1) + (k + 1) := by iring
    omega
  have h2 : B * B * ((T + 1) * (k + 1)) ≤ eF B D T k M :=
    Nat.le_of_dvd (eF_pos hB hM) ⟨2 * B * (D + 1) * M, by unfold eF; iring⟩
  rw [Nat.mul_assoc 3]
  exact Nat.mul_le_mul_left 3 (Nat.le_trans (Nat.mul_le_mul_left _ h1) h2)

/-! ## The real identity -/

/-- **The theta transformation of an odd character at a real point**: `y³ Ψ₁(y²/N²) = N τ' Ψ₁(1/y²)` for
`y ∈ [1/(L+1), L+1]`, `z = 1/y`, `τ' = −iτ`. -/
theorem theta_odd_real (P : Nat) (v : Nat → Int) (hb : ∀ r, r < P + 1 → -1 ≤ v r ∧ v r ≤ 1)
    (h0 : v 0 = 0) (hodd : ∀ r, r < P → v (P - r) = -v (r + 1))
    (hfib : ∀ m, m < P + 1 → ∀ t, t < P + 1 → fibZ v (fun r => (m * r) % (P + 1)) (P + 1) t = v m * v t)
    (hnegO : ∀ m, m < P + 1 → v ((P * m) % (P + 1)) = -v m)
    (L : Nat) {y z : R} (hzy : R.Eqv (z * y) (R.ofQ 1)) (hz0 : R.Le (R.ofQ 0) z)
    (hy0 : R.Le (R.ofQ (invSucc L)) y) (hy1 : R.Le y (R.ofQ (mq (L + 1))))
    {K j K' j' : Nat} (h1 : DBound (ptw1 (vN P v) (y * y * R.ofQ (invSucc P * invSucc P))) K j)
    (h2 : DBound (ptw1 (vN P v) (z * z)) K' j') :
    Eqv (ofR (y * (y * y)) * dLim _ h1) ((ofR (R.ofQ (mq (P + 1))) * tauO P v) * dLim _ h2) := by
  have hw := vN_bd' P v hb
  have hBL0 : Q.Le 0 (mq (thBL L)) := ofInt_le (Int.ofNat_le.2 (Nat.zero_le _))
  have hc0 : Q.Le 0 (invSucc (2 * L + 1)) := invSucc_nonneg _
  have hcB : R.Eqv (R.ofQ (invSucc (2 * L + 1)) * R.ofQ (mq (thBL L))) (R.ofQ 1) :=
    RE.eqv [] (e1 := .mul (.const (invSucc (2 * L + 1))) (.const (mq (thBL L)))) (e2 := .const 1)
      fun v => by
        simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc thBL; simp only [mul_num, mul_den,
          show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring
  have hcL : Q.Le (invSucc (2 * L + 1)) (invSucc L) := invSucc_anti (by omega)
  have hLB : Q.Le (mq (L + 1)) (mq (thBL L)) := ofInt_le (Int.ofNat_le.2 (by unfold thBL; omega))
  refine eqv_of_norm_sub (R.le_of_le_add_small (c := 11) fun k => ?_)
  obtain ⟨S, T, hρ0⟩ := rat_near L (odE L P k) (R.le_trans (R.ofQ_le (invSucc_nonneg L)) hy0) hy1
  have hEF : eF (thBL L) (odD L P k) (odTB L P) k (2 * L + 2) ≤ odE L P k := by unfold odE; omega
  have hρ : R.Le (R.abs (y + -R.ofQ (qr (S + 1) T)))
      (R.ofQ (invSucc (eF (thBL L) (odD L P k) (odTB L P) k (2 * L + 2)))) :=
    R.le_trans hρ0 (R.ofQ_le (invSucc_anti hEF))
  have hrr : R.Eqv (R.ofQ (qr (S + 1) T) * R.ofQ (qr (T + 1) S)) (R.ofQ 1) :=
    RE.eqv [] (e1 := .mul (.const (qr (S + 1) T)) (.const (qr (T + 1) S))) (e2 := .const 1)
      fun v => by
        simp only [RE.ev]; unfold qr Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den,
          show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring
  have hη := R.le_trans hρ (R.ofQ_le (invSucc_anti (show 2 * L + 1 ≤
    eF (thBL L) (odD L P k) (odTB L P) k (2 * L + 2) from
    Nat.le_trans (Nat.le_succ _) (eF_d (thBL_pos L) (Nat.succ_pos _)))))
  -- bounds on `y, r, z, r'`
  have by0 : R.Le (R.ofQ (invSucc (2 * L + 1))) y := R.le_trans (R.ofQ_le hcL) hy0
  have by1 : R.Le y (R.ofQ (mq (thBL L))) := R.le_trans hy1 (R.ofQ_le hLB)
  have br0 : R.Le (R.ofQ (invSucc (2 * L + 1))) (R.ofQ (qr (S + 1) T)) :=
    R.le_trans (R.le_of_eqv (R.ofQ_eqv (show Q.Eqv (invSucc (2 * L + 1))
      (invSucc L + -invSucc (2 * L + 1)) by
        unfold Q.Eqv invSucc; simp only [add_num, add_den, neg_num, neg_den]; push_cast; iring)))
      (near_lo hy0 hη)
  have br1 : R.Le (R.ofQ (qr (S + 1) T)) (R.ofQ (mq (thBL L))) :=
    R.le_trans (near_hi hy1 hη) (R.ofQ_le (Q.le_trans (Q.add_le_add (Q.le_refl _)
      (Q.le_trans (invSucc_le_one _) (ofInt_le (Int.ofNat_le.2 (show 1 ≤ L + 1 by omega)))))
      (Q.le_of_eqv (show Q.Eqv (mq (L + 1) + mq (L + 1)) (mq (thBL L)) by
        unfold Q.Eqv mq ofInt thBL; simp only [add_num, add_den]; push_cast; iring))))
  have hyz : R.Eqv (y * z) (R.ofQ 1) := R.eqv_trans (R.mul_comm _ _) hzy
  obtain ⟨bz0, bz1⟩ := inv_bounds hyz hcB (R.ofQ_le hc0) (R.ofQ_le hBL0) hz0 by0 by1
  have hr'0 := qr_nonneg' T S
  obtain ⟨br'0, br'1⟩ := inv_bounds hrr hcB (R.ofQ_le hc0) (R.ofQ_le hBL0) hr'0 br0 br1
  obtain ⟨sy0, sy1, ay⟩ := sqbL L by0 by1
  obtain ⟨sr0, sr1, ar⟩ := sqbL L br0 br1
  obtain ⟨sz0, sz1, az⟩ := sqbL L bz0 bz1
  obtain ⟨sr'0, sr'1, ar'⟩ := sqbL L br'0 br'1
  -- the scaled squares
  have hsq1 : R.Eqv (R.ofQ (qr (S + 1) T * qr (S + 1) T * (invSucc P * invSucc P)))
      (R.ofQ (qr (S + 1) T) * R.ofQ (qr (S + 1) T) * R.ofQ (invSucc P * invSucc P)) :=
    RE.eqv [] (e1 := .const (qr (S + 1) T * qr (S + 1) T * (invSucc P * invSucc P)))
      (e2 := .mul (.mul (.const (qr (S + 1) T)) (.const (qr (S + 1) T))) (.const (invSucc P * invSucc P)))
      fun _ => Q.eqv_refl _
  have hsq2 : R.Eqv (R.ofQ (qr (T + 1) S * qr (T + 1) S)) (R.ofQ (qr (T + 1) S) * R.ofQ (qr (T + 1) S)) :=
    RE.eqv [] (e1 := .const (qr (T + 1) S * qr (T + 1) S))
      (e2 := .mul (.const (qr (T + 1) S)) (.const (qr (T + 1) S))) fun _ => Q.eqv_refl _
  -- dominations and the rational identity
  have hY := ptw1_dbound hw (chL0 L P) (low_scale L P sy0)
  have hR1 := ptw1_dbound hw (chL0 L P) (R.le_of_le_of_eqv (low_scale L P sr0) (R.eqv_symm hsq1))
  have hZ := ptw1_dbound hw (thL0 L) sz0
  have hR2 := ptw1_dbound hw (thL0 L) (R.le_of_le_of_eqv sr'0 (R.eqv_symm hsq2))
  have hrat : Eqv (ofR (R.ofQ (qr (S + 1) T) * (R.ofQ (qr (S + 1) T) * R.ofQ (qr (S + 1) T))) * dLim _ hR1)
      ((ofR (R.ofQ (mq (P + 1))) * tauO P v) * dLim _ hR2) :=
    eqv_trans (ofR_cube _ _) (eqv_trans (theta_odd_rat S T P v hb h0 hodd hfib hnegO hR1 hR2)
      (eqv_symm (mul_assoc _ _ _)))
  have c1 : Eqv (dLim _ h1) (dLim _ hY) := dLim_congr _ _ fun n => eqv_refl _
  have c2 : Eqv (dLim _ h2) (dLim _ hZ) := dLim_congr _ _ fun n => eqv_refl _
  -- closeness of the arguments
  have hsq_y : R.Le (R.abs (y * y + -(R.ofQ (qr (S + 1) T) * R.ofQ (qr (S + 1) T)))) (R.ofQ (invSucc (odD L P k))) :=
    sq_near ay ar hρ (eF_a (thBL_pos L) (Nat.succ_pos _))
  have hsq_z : R.Le (R.abs (R.ofQ (qr (T + 1) S) * R.ofQ (qr (T + 1) S) + -(z * z))) (R.ofQ (invSucc (odD L P k))) :=
    sq_near_inv hzy hrr az ar' hρ (eF_b (thBL_pos L) (Nat.succ_pos _))
  have hD1 : R.Le (R.abs (y * y * R.ofQ (invSucc P * invSucc P) +
      -R.ofQ (qr (S + 1) T * qr (S + 1) T * (invSucc P * invSucc P))))
      (R.ofQ (invSucc (psD1 (odK1 L P) 0 (thBL L * thBL L) (thBL L * thBL L * thBL L * (k + 1))))) := by
    refine R.le_trans (R.le_of_eqv_of_le (R.abs_respects (R.eqv_trans (R.add_respects (R.eqv_refl _)
      (R.neg_respects hsq1)) (RE.eqv [y, R.ofQ (qr (S + 1) T)]
        (e1 := .add (.mul (.mul (.var 0) (.var 0)) (.const (invSucc P * invSucc P)))
          (.neg (.mul (.mul (.var 1) (.var 1)) (.const (invSucc P * invSucc P)))))
        (e2 := .mul (.add (.mul (.var 0) (.var 0)) (.neg (.mul (.var 1) (.var 1))))
          (.const (invSucc P * invSucc P))) fun v => by qring)))
      (abs_scale_le (cq_nonneg P) (cq_le1 P) hsq_y)) (R.ofQ_le (invSucc_anti (Nat.le_add_right _ _)))
  have hD2 : R.Le (R.abs (R.ofQ (qr (T + 1) S * qr (T + 1) S) + -(z * z)))
      (R.ofQ (invSucc (psD1 (odK2 L) 0 (thBL L * thBL L) (odA P * (k + 1))))) :=
    R.le_trans (R.le_of_eqv_of_le (R.abs_respects (R.add_respects hsq2 (R.eqv_refl _))) hsq_z)
      (R.ofQ_le (invSucc_anti (Nat.le_add_left _ _)))
  have hs1 : R.Le (R.abs (y * y * R.ofQ (invSucc P * invSucc P))) (R.ofQ (mq (thBL L * thBL L))) :=
    abs_scale_le (cq_nonneg P) (cq_le1 P) sy1
  have hs2 : R.Le (R.abs (R.ofQ (qr (S + 1) T * qr (S + 1) T * (invSucc P * invSucc P))))
      (R.ofQ (mq (thBL L * thBL L))) :=
    R.le_of_eqv_of_le (R.abs_respects hsq1) (abs_scale_le (cq_nonneg P) (cq_le1 P) sr1)
  have d1 := psiw1_close hw hY hR1 hs1 hs2 hD1
  have d2 := psiw1_close hw hR2 hZ (R.le_of_eqv_of_le (R.abs_respects hsq2) sr'1) sz1 hD2
  -- the cube
  have hcube : R.Le (R.abs (y * (y * y) + -(R.ofQ (qr (S + 1) T) * (R.ofQ (qr (S + 1) T) * R.ofQ (qr (S + 1) T)))))
      (R.ofQ (invSucc (odTB L P * (k + 1)))) :=
    R.le_trans (cube_close ay ar) (R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _) hρ0)
      (R.ofQ_le (qsmall' (odE_cube (thBL_pos L) (Nat.succ_pos _)))))
  have n1 : R.Le (R.abs (y * (y * y) + -(R.ofQ (qr (S + 1) T) * (R.ofQ (qr (S + 1) T) * R.ofQ (qr (S + 1) T)))) *
      norm (dLim _ hY)) (R.ofQ (invSucc k)) :=
    lin_near hcube (norm_nonneg _) (dLim_bd hY) (Nat.le_refl _)
  refine R.le_of_eqv_of_le (norm_respects (add_respects (mul_respects (eqv_refl _) c1)
    (neg_respects (mul_respects (eqv_refl _) c2)))) (R.le_trans (theta_err_chi _ _ _ _ _ _ _ hrat) ?_)
  exact sum11 n1 (prod5 (cube_bd ar) (norm_nonneg _) d1) (prod5 (tauN_bd P v hb) (norm_nonneg _) d2)

end Cx

end TDLean.Constructive
