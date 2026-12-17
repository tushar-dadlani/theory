/-
  TDLean.Constructive.CxTaylorRep -- **the Cauchy integral formula** and **Taylor expansion of
  holomorphic functions**, with explicit rates.

  * `‖2πi X‖ = 2π ‖X‖ ≥ ‖X‖` (`Cx.norm_c2pi_mul`, `Cx.norm_le_c2pi_mul`).
  * For `F ≡ 1` the Taylor coefficients are `[n = 0]`, so **`∮ dw/(w − z) = 2πi`** for
    `‖z − z₀‖ ≤ r/4` (`Cx.circ_inv_2pii`).
  * **`∮ F(w)/(w − z) dw = 2πi F(z)`** (`Cx.cauchy_formula`), from `Cx.cauchy_core`.
  * **`‖F(z) − Σ_{n<N} aₙ (z − z₀)ⁿ‖ ≤ 2 C 2^{−N}`** with `aₙ = (m+1)ⁿ ∫₀¹ F(γ(t)) e(−nt) dt`
    (`Cx.taylor_rep`): a function with a uniform complex derivative on a disk is the sum of its
    Taylor series on the disk of a quarter of the radius.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxTaylor
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem splitc_alg (Fg Fz cv dp : Cx) :
    Eqv (((Fg + -Fz) * cv) * dp) ((Fg * cv) * dp + -(Fz * ((ofR (R.ofQ 1) * cv) * dp))) :=
  ⟨RE.eqv [Fg.re, Fg.im, Fz.re, Fz.im, cv.re, cv.im, dp.re, dp.im]
    (e1 := (.add (.mul (.add (.mul (.add (.var 0) (.neg (.var 2))) (.var 4)) (.neg (.mul (.add
      (.var 1) (.neg (.var 3))) (.var 5)))) (.var 6)) (.neg (.mul (.add (.mul (.add (.var 0) (.neg
      (.var 2))) (.var 5)) (.mul (.add (.var 1) (.neg (.var 3))) (.var 4))) (.var 7)))))
    (e2 := (.add (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var
      6)) (.neg (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 7)))) (.neg
      (.add (.mul (.var 2) (.add (.mul (.add (.mul (.const 1) (.var 4)) (.neg (.mul (.const 0)
      (.var 5)))) (.var 6)) (.neg (.mul (.add (.mul (.const 1) (.var 5)) (.mul (.const 0) (.var
      4))) (.var 7))))) (.neg (.mul (.var 3) (.add (.mul (.add (.mul (.const 1) (.var 4)) (.neg
      (.mul (.const 0) (.var 5)))) (.var 7)) (.mul (.add (.mul (.const 1) (.var 5)) (.mul (.const
      0) (.var 4))) (.var 6)))))))))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; iring,
  RE.eqv [Fg.re, Fg.im, Fz.re, Fz.im, cv.re, cv.im, dp.re, dp.im]
    (e1 := (.add (.mul (.add (.mul (.add (.var 0) (.neg (.var 2))) (.var 4)) (.neg (.mul (.add
      (.var 1) (.neg (.var 3))) (.var 5)))) (.var 7)) (.mul (.add (.mul (.add (.var 0) (.neg (.var
      2))) (.var 5)) (.mul (.add (.var 1) (.neg (.var 3))) (.var 4))) (.var 6))))
    (e2 := (.add (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var
      7)) (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 6))) (.neg (.add
      (.mul (.var 2) (.add (.mul (.add (.mul (.const 1) (.var 4)) (.neg (.mul (.const 0) (.var
      5)))) (.var 7)) (.mul (.add (.mul (.const 1) (.var 5)) (.mul (.const 0) (.var 4))) (.var
      6)))) (.mul (.var 3) (.add (.mul (.add (.mul (.const 1) (.var 4)) (.neg (.mul (.const 0)
      (.var 5)))) (.var 6)) (.neg (.mul (.add (.mul (.const 1) (.var 5)) (.mul (.const 0) (.var
      4))) (.var 7)))))))))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; iring⟩

theorem csub_alg' (c A S : Cx) : Eqv (c * (A + -S)) (c * A + -(c * S)) :=
  ⟨RE.eqv [c.re, c.im, A.re, A.im, S.re, S.im]
    (e1 := (.add (.mul (.var 0) (.add (.var 2) (.neg (.var 4)))) (.neg (.mul (.var 1) (.add (.var
      3) (.neg (.var 5)))))))
    (e2 := (.add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.neg (.add (.mul
      (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))))))
    fun v => by qring,
  RE.eqv [c.re, c.im, A.re, A.im, S.re, S.im]
    (e1 := (.add (.mul (.var 0) (.add (.var 3) (.neg (.var 5)))) (.mul (.var 1) (.add (.var 2)
      (.neg (.var 4))))))
    (e2 := (.add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.neg (.add (.mul (.var
      0) (.var 5)) (.mul (.var 1) (.var 4))))))
    fun v => by qring⟩

/-- `‖X‖ ≤ ‖2πi X‖`. -/
theorem norm_le_c2pi_mul (X : Cx) : R.Le (norm X) (norm (c2pi * X)) := by
  change R.Le (R.abs X.re + R.abs X.im) (R.abs (R.ofQ 0 * X.re + -((R.ofQ 2 * R.pi) * X.im)) +
    R.abs (R.ofQ 0 * X.im + (R.ofQ 2 * R.pi) * X.re))
  have hpi0 : R.Le (R.ofQ 0) R.pi := R.le_trans (R.ofQ_le (by unfold Q.Le; decide)) R.two_le_pi
  have h2 : R.Le (R.ofQ 1) (R.ofQ 2 * R.pi) :=
    R.le_trans (R.ofQ_le (by unfold Q.Le; decide)) (R.le_trans R.two_le_pi (R.le_of_eqv_of_le
      (RE.eqv [R.pi] (e1 := .var 0) (e2 := .mul (.const 1) (.var 0)) fun v => by qr2)
      (R.mul_le_mul_nonneg (R.ofQ_le (by unfold Q.Le; decide)) hpi0)))
  have h20 : R.Le (R.ofQ 0) (R.ofQ 2 * R.pi) := R.le_trans (R.ofQ_le (by unfold Q.Le; decide)) h2
  have e1 : R.Eqv (R.abs (R.ofQ 0 * X.re + -((R.ofQ 2 * R.pi) * X.im)))
      ((R.ofQ 2 * R.pi) * R.abs X.im) :=
    R.eqv_trans (R.abs_respects (RE.eqv [X.re, X.im, R.pi]
      (e1 := .add (.mul (.const 0) (.var 0)) (.neg (.mul (.mul (.const 2) (.var 2)) (.var 1))))
      (e2 := .neg (.mul (.mul (.const 2) (.var 2)) (.var 1))) fun v => by qr2))
      (R.eqv_trans (R.abs_neg_eqv _) (R.eqv_trans (R.abs_mul_eqv _ _)
        (R.mul_respects (R.abs_of_nonneg h20) (R.eqv_refl _))))
  have e2 : R.Eqv (R.abs (R.ofQ 0 * X.im + (R.ofQ 2 * R.pi) * X.re))
      ((R.ofQ 2 * R.pi) * R.abs X.re) :=
    R.eqv_trans (R.abs_respects (RE.eqv [X.re, X.im, R.pi]
      (e1 := .add (.mul (.const 0) (.var 1)) (.mul (.mul (.const 2) (.var 2)) (.var 0)))
      (e2 := .mul (.mul (.const 2) (.var 2)) (.var 0)) fun v => by qr2))
      (R.eqv_trans (R.abs_mul_eqv _ _) (R.mul_respects (R.abs_of_nonneg h20) (R.eqv_refl _)))
  refine R.le_of_le_of_eqv ?_ (R.eqv_symm (R.add_respects e1 e2))
  have hre := R.abs_nonneg X.re
  have him := R.abs_nonneg X.im
  generalize R.ofQ 2 * R.pi = P at h2 h20
  refine R.le_trans (R.le_of_eqv (RE.eqv [R.abs X.re, R.abs X.im] (e1 := .add (.var 0) (.var 1))
    (e2 := .add (.mul (.const 1) (.var 1)) (.mul (.const 1) (.var 0))) fun v => by qr2))
    (R.add_le_add (R.mul_le_mul_nonneg h2 him) (R.mul_le_mul_nonneg h2 hre))

/-! ## `∮ dw/(w − z) = 2πi` -/

theorem one_uc (z0 : Cx) (m : Nat) : ∀ k (z w : Cx), DS z0 m z → DS z0 m w →
    R.Le (norm (z + -w)) (R.ofQ (invSucc ((fun _ => 0) k))) →
    R.Le (norm ((fun _ => ofR (R.ofQ 1)) z + -(fun _ => ofR (R.ofQ 1)) w)) (R.ofQ (invSucc k)) :=
  fun k _ _ _ _ _ => R.le_trans (R.le_of_eqv (norm_zero_eqv (sub_self_zero _)))
    (R.ofQ_le (invSucc_nonneg k))

theorem one_bd (z0 : Cx) (m : Nat) : ∀ w, DS z0 m w →
    R.Le (norm ((fun _ => ofR (R.ofQ 1)) w)) (R.ofQ (mq 1)) :=
  fun _ _ => R.le_trans (R.le_of_eqv norm_ofR_one) (R.ofQ_le (by unfold Q.Le mq ofInt; decide))

theorem tcoef_one_zero (z0 : Cx) (m : Nat) :
    Eqv (tcoef (one_uc z0 m) (one_bd z0 m) 0) (ofR (R.ofQ 1)) := by
  unfold tcoef
  refine eqv_trans (mul_respects (eqv_refl _) (eqv_trans (int01_congr _ (uc_const _) (fun t =>
    eqv_trans (one_mul_eqv _) (eqv_trans (ee_respects (RE.eqv [t]
      (e1 := .mul (.neg (.const (mq 0))) (.var 0)) (e2 := .const 0) fun v => by qr2)) ee_zero)))
    (int01_const _ _))) (mul_one_eqv _)

theorem tcoef_one_succ (z0 : Cx) (m n : Nat) :
    Eqv (tcoef (one_uc z0 m) (one_bd z0 m) (n + 1)) (ofR (R.ofQ 0)) := by
  unfold tcoef
  have hκ := abs_negmq (n + 1)
  have hu := uc_of_lip (lip_eeS hκ)
  exact eqv_trans (mul_respects (eqv_refl _) (eqv_trans (int01_congr _ hu (fun t =>
    one_mul_eqv _)) (int_eeS_zero (n + 1) (by omega) hu))) (mul_zero_eqv _)

theorem esum_one (z0 : Cx) (m : Nat) (u : Cx) : ∀ N,
    Eqv (esum (fun n => pow u n * tcoef (one_uc z0 m) (one_bd z0 m) n) (N + 1)) (ofR (R.ofQ 1))
  | 0 => eqv_trans (zero_add' _) (eqv_trans (one_mul_eqv _) (tcoef_one_zero z0 m))
  | N + 1 => eqv_trans (add_respects (esum_one z0 m u N) (eqv_trans (mul_respects (eqv_refl _)
      (tcoef_one_succ z0 m N)) (mul_zero_eqv _))) (eqv_symm (add_zero' _))

/-- The constant `C` of the remainder for `F ≡ 1`, doubled. -/
abbrev Cone (m : Nat) : Nat := 2 * (1 * (2 * (2 * m + 1 + 1)) * (16 * 1))

theorem cR_small (m BF N : Nat) :
    Q.Le (cR m BF N + cR m BF N)
      (ofInt ((2 * (BF * (2 * (2 * m + 1 + 1)) * (16 * 1)) : Nat) : Int) *
      invSucc N) := by
  have h := qpw_half_le N
  have h0 := qpw_nonneg' (invSucc_nonneg 1) N
  unfold cR
  generalize qpw (invSucc 1) N = q at h h0
  refine Q.le_trans (Q.le_of_eqv (show Q.Eqv _ (ofInt ((2 * (BF * (2 * (2 * m + 1 + 1)) *
    (16 * 1)) : Nat) : Int) * q) by
      unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt, Int.natCast_mul]
      first | iring | (push_cast; iring))) (Q.mul_le_mul_left' (ofInt_nonneg _) h)

/-- **`∮ dw/(w − z) = 2πi`** for `‖z − z₀‖ ≤ r/4`. -/
theorem circ_inv_2pii {m : Nat} {z0 z : Cx}
    (hz4 : R.Le (norm (z + -z0)) (R.ofQ (invSucc (4 * m + 3)))) {ω : Nat → Nat}
    (hg : UC01 (fun t => ((fun _ => ofR (R.ofQ 1)) (cpath z0 (R.ofQ (rho m)) t) *
      civ z0 m z (hz_half hz4) t) * dpath (R.ofQ (rho m)) t) ω) :
    Eqv (int01 _ hg) c2pi := by
  refine eqv_of_norm_sub (R.le_of_le_add_small (c := 1) fun k => ?_)
  have hb := expand_bound (one_uc z0 m) (one_bd z0 m) hz4 (Cone m * (k + 1)) hg
  obtain ⟨N', hN'⟩ : ∃ N', Cone m * (k + 1) = N' + 1 := ⟨Cone m * (k + 1) - 1, by
    have : 1 ≤ Cone m * (k + 1) := Nat.mul_pos (by unfold Cone; omega) (by omega); omega⟩
  have he := esum_one z0 m (z + -z0) N'
  rw [hN'] at hb
  refine R.le_of_eqv_of_le (norm_respects (add_respects (eqv_refl _) (neg_respects (eqv_trans
    (eqv_symm (mul_one_eqv _)) (mul_respects (eqv_refl _) (eqv_symm he)))))) (R.le_trans hb
      (R.le_trans (R.ofQ_le (Q.le_trans (cR_small m 1 _) (ofInt_mul_invSucc_le (S := Cone m)
        (m := k) (p := N' + 1) (by rw [← hN']; omega)))) (R.le_of_eqv (RE.eqv []
          (e1 := .const (invSucc k)) (e2 := .add (.const 0) (.const (ofInt ((1 : Nat) : Int) *
            invSucc k))) fun v => by qr2))))

/-! ## The Cauchy integral formula and the Taylor expansion -/

theorem civ_norm {m : Nat} {z0 z : Cx}
    (hz : R.Le (norm (z + -z0)) (R.ofQ (invSucc (2 * m + 1)))) (t : R) :
    R.Le (norm (civ z0 m z hz t)) (R.ofQ (mq (2 * (2 * m + 1 + 1)))) :=
  norm_inv_le _ _

theorem civ_uc_bd {m : Nat} {z0 z : Cx}
    (hz : R.Le (norm (z + -z0)) (R.ofQ (invSucc (2 * m + 1)))) (t : R) :
    R.Le (norm (ofR (R.ofQ 1) * civ z0 m z hz t)) (R.ofQ (mq (1 * (2 * (2 * m + 1 + 1))))) :=
  R.le_trans (norm_mul_le_of (one_bd z0 m z (z_mem hz))) (R.le_trans (R.mul_le_mul_ofQ
    (ofInt_nonneg _) (norm_inv_le _ _)) (R.le_of_eqv (RE.eqv []
      (e1 := .mul (.const (mq 1)) (.const (mq (2 * (2 * m + 1 + 1)))))
      (e2 := .const (mq (1 * (2 * (2 * m + 1 + 1))))) fun v => by qr2)))

theorem uc_one_civ {m : Nat} {z0 z : Cx}
    (hz : R.Le (norm (z + -z0)) (R.ofQ (invSucc (2 * m + 1)))) :
    ∃ ω, UC01 (fun t => (ofR (R.ofQ 1) * civ z0 m z hz t) * dpath (R.ofQ (rho m)) t) ω :=
  ⟨_, uc_mul (uc_mul (uc_const (ofR (R.ofQ 1))) (uc_inv (lip_W z0 z m) (circ_apart hz))
    (fun _ _ => one_bd z0 m z (z_mem hz))
    (fun t _ => civ_norm hz t))
    (uc_of_lip (lip_dpath m)) (fun t _ => civ_uc_bd hz t)
    (fun t _ => norm_dpath_le (abs_rho_le m) t)⟩

theorem one_civ_bd {m : Nat} {z0 z : Cx}
    (hz : R.Le (norm (z + -z0)) (R.ofQ (invSucc (2 * m + 1)))) (t : R) :
    R.Le (norm ((ofR (R.ofQ 1) * civ z0 m z hz t) * dpath (R.ofQ (rho m)) t))
      (R.ofQ (mq (1 * (2 * (2 * m + 1 + 1)) * (16 * 1)))) :=
  R.le_trans (norm_mul_le_of (civ_uc_bd hz t)) (R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _)
    (norm_dpath_le (abs_rho_le m) t)) (R.le_of_eqv (RE.eqv []
      (e1 := .mul (.const (mq (1 * (2 * (2 * m + 1 + 1))))) (.const (mq (16 * 1))))
      (e2 := .const (mq (1 * (2 * (2 * m + 1 + 1)) * (16 * 1)))) fun v => by qr2)))

theorem uc_A1 {m : Nat} {z0 z : Cx} (hz : R.Le (norm (z + -z0)) (R.ofQ (invSucc (2 * m + 1))))
    {F : Cx → Cx} {ωu : Nat → Nat} {BF : Nat}
    (hFuc : ∀ k z w, DS z0 m z → DS z0 m w → R.Le (norm (z + -w)) (R.ofQ (invSucc (ωu k))) →
      R.Le (norm (F z + -F w)) (R.ofQ (invSucc k)))
    (hFB : ∀ w, DS z0 m w → R.Le (norm (F w)) (R.ofQ (mq BF))) :
    ∃ ω, UC01 (fun t => ((F (cpath z0 (R.ofQ (rho m)) t) + -F z) * civ z0 m z hz t) *
      dpath (R.ofQ (rho m)) t) ω := by
  have hFzB := hFB z (z_mem hz)
  exact ⟨_, uc_mul (uc_mul (uc_add (uc_comp hFuc (lip_cpath z0 m) (circ_mem z0 m))
    (uc_const (-F z))) (uc_inv (lip_W z0 z m) (circ_apart hz))
    (fun t _ => norm_sub_le2 (hFB _ (circ_mem z0 m t)) hFzB)
    (fun t _ => civ_norm hz t))
    (uc_of_lip (lip_dpath m)) (fun t _ => R.le_trans (norm_mul_le_of (norm_sub_le2
      (hFB _ (circ_mem z0 m t)) hFzB)) (R.le_trans (R.mul_le_mul_ofQ
        (ofInt_nonneg _) (civ_norm hz t)) (R.le_of_eqv (RE.eqv []
          (e1 := .mul (.const (mq (2 * BF))) (.const (mq (2 * (2 * m + 1 + 1)))))
          (e2 := .const (mq (2 * BF * (2 * (2 * m + 1 + 1))))) fun v => by qr2))))
    (fun t _ => norm_dpath_le (abs_rho_le m) t)⟩

theorem uc_Gt {m : Nat} {z0 z : Cx} (hz : R.Le (norm (z + -z0)) (R.ofQ (invSucc (2 * m + 1))))
    {F : Cx → Cx} {ωu : Nat → Nat} {BF : Nat}
    (hFuc : ∀ k z w, DS z0 m z → DS z0 m w → R.Le (norm (z + -w)) (R.ofQ (invSucc (ωu k))) →
      R.Le (norm (F z + -F w)) (R.ofQ (invSucc k)))
    (hFB : ∀ w, DS z0 m w → R.Le (norm (F w)) (R.ofQ (mq BF))) :
    ∃ ω, UC01 (fun t => (F (cpath z0 (R.ofQ (rho m)) t) * civ z0 m z hz t) *
      dpath (R.ofQ (rho m)) t) ω :=
  ⟨_, uc_mul (uc_mul (uc_comp hFuc (lip_cpath z0 m) (circ_mem z0 m))
    (uc_inv (lip_W z0 z m) (circ_apart hz)) (fun t _ => hFB _ (circ_mem z0 m t))
    (fun t _ => civ_norm hz t))
    (uc_of_lip (lip_dpath m)) (fun t _ => R.le_trans (norm_mul_le_of (hFB _ (circ_mem z0 m t)))
      (R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _) (civ_norm hz t)) (R.le_of_eqv (RE.eqv []
        (e1 := .mul (.const (mq BF)) (.const (mq (2 * (2 * m + 1 + 1)))))
        (e2 := .const (mq (BF * (2 * (2 * m + 1 + 1))))) fun v => by qr2))))
    (fun t _ => norm_dpath_le (abs_rho_le m) t)⟩

/-- **The Cauchy integral formula**: `∮ F(w)/(w − z) dw = 2πi F(z)` for `‖z − z₀‖ ≤ r/4`. -/
theorem cauchy_formula {m : Nat} {z0 z : Cx}
    (hz4 : R.Le (norm (z + -z0)) (R.ofQ (invSucc (4 * m + 3)))) {F F' : Cx → Cx}
    {ωF : Nat → Nat} {BF BF' : Nat}
    (hF : HasDerivOnD (DB z0 m) (fun w _ => F w) (fun w _ => F' w) ωF)
    (hFe : ∀ {a b : Cx}, Eqv a b → Eqv (F a) (F b))
    (hF'e : ∀ {a b : Cx}, Eqv a b → Eqv (F' a) (F' b))
    (hBF : ∀ w, DB z0 m w → R.Le (norm (F w)) (R.ofQ (mq BF)))
    (hBF' : ∀ w, DB z0 m w → R.Le (norm (F' w)) (R.ofQ (mq BF'))) {ω : Nat → Nat}
    (hG : UC01 (fun t => (F (cpath z0 (R.ofQ (rho m)) t) * civ z0 m z (hz_half hz4) t) *
      dpath (R.ofQ (rho m)) t) ω) :
    Eqv (int01 _ hG) (c2pi * F z) := by
  have hz := hz_half hz4
  have ucF := deriv_ucF (DB_respects z0 m) hF hBF' hFe
  have hFuc : ∀ k z w, DS z0 m z → DS z0 m w → _ → _ := fun k z w hz hw h =>
    ucF k z w (DS_sub z0 m hz) (DS_sub z0 m hw) h
  obtain ⟨_, h1⟩ := uc_one_civ hz
  obtain ⟨_, hA1⟩ := uc_A1 hz hFuc (fun w h => hBF w (DS_sub z0 m h))
  have hFz := uc_mul (uc_const (F z)) h1 (fun _ _ => hBF z (DS_sub z0 m (z_mem hz)))
    (fun t _ => one_civ_bd hz t)
  have hcore := cauchy_core hz hF hFe hF'e hBF hBF' hA1
  have hD := uc_add hG (uc_neg hFz)
  have e1 : Eqv (int01 _ hA1) (int01 _ hD) := int01_congr _ _ (fun t => splitc_alg _ _ _ _)
  have e2 : Eqv (int01 _ hD) (int01 _ hG + -(F z * c2pi)) :=
    eqv_trans (int01_add hG (uc_neg hFz) hD) (add_respects (eqv_refl _) (eqv_trans
      (int01_neg hFz (uc_neg hFz)) (neg_respects (eqv_trans (int01_cmul _ h1 hFz)
        (mul_respects (eqv_refl _) (circ_inv_2pii hz4 h1))))))
  have h0 := eqv_trans (eqv_symm e2) (eqv_trans (eqv_symm e1) hcore)
  exact eqv_trans (eqv_of_norm_sub (R.le_of_eqv (norm_zero_eqv h0))) (mul_comm _ _)

/-- **Taylor expansion with a rate**: `‖F(z) − Σ_{n<N} aₙ (z − z₀)ⁿ‖ ≤ 2 C 2^{−N}` for
  `‖z − z₀‖ ≤ r/4`, `aₙ = (m+1)ⁿ ∫₀¹ F(γ(t)) e(−nt) dt`. -/
theorem taylor_rep {m : Nat} {z0 z : Cx}
    (hz4 : R.Le (norm (z + -z0)) (R.ofQ (invSucc (4 * m + 3)))) {F F' : Cx → Cx}
    {ωF ωu : Nat → Nat} {BF BF' BS : Nat}
    (hF : HasDerivOnD (DB z0 m) (fun w _ => F w) (fun w _ => F' w) ωF)
    (hFe : ∀ {a b : Cx}, Eqv a b → Eqv (F a) (F b))
    (hF'e : ∀ {a b : Cx}, Eqv a b → Eqv (F' a) (F' b))
    (hBF : ∀ w, DB z0 m w → R.Le (norm (F w)) (R.ofQ (mq BF)))
    (hBF' : ∀ w, DB z0 m w → R.Le (norm (F' w)) (R.ofQ (mq BF')))
    (hFuc : ∀ k z w, DS z0 m z → DS z0 m w → R.Le (norm (z + -w)) (R.ofQ (invSucc (ωu k))) →
      R.Le (norm (F z + -F w)) (R.ofQ (invSucc k)))
    (hFB : ∀ w, DS z0 m w → R.Le (norm (F w)) (R.ofQ (mq BS))) (N : Nat) :
    R.Le (norm (F z + -esum (fun n => pow (z + -z0) n * tcoef hFuc hFB n) N))
      (R.ofQ (cR m BS N + cR m BS N)) := by
  obtain ⟨_, hG⟩ := uc_Gt (hz_half hz4) hFuc hFB
  have e := cauchy_formula hz4 hF hFe hF'e hBF hBF' hG
  have b := expand_bound hFuc hFB hz4 N hG
  exact R.le_trans (norm_le_c2pi_mul _) (R.le_of_eqv_of_le (norm_respects (eqv_trans
    (csub_alg' _ _ _) (add_respects (eqv_symm e) (eqv_refl _)))) b)

end Cx

end TDLean.Constructive
