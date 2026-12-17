/-
  TDLean.Constructive.CxZetaLogdNear1 -- **W351: EF11j, `ζ′/ζ = O(polylog T)` near the line `Re s = 1`**.

  At `z` with `Re z ≥ 1 − 1/(2a+4)`, `Re z ≥ 1 − 1/(4X_T + 4)` (`X_T = Cx.zXT T`), `2 ≤ |Im z| ≤ T`:
  * `|ζ| ≤ M = 2E₁(1+a) + 4E₁ + 1` on the box of half-width `4/(m+1)`, `m = 64(a+2)`, around `z`
    (`Cx.zeta_log_bound` with `N = 2^a − 1`, the box inside `Re s ≥ 1 − 1/(a+2)`);
  * `‖ζ′(z)‖ ≤ 8(m+1)(M+1)` (`Cx.zetaD_cauchy`) and `|ζ(z)| ≥ 1/(8X_T + 12)` (`Cx.zeta_low_reg`), so
  * **`Cx.zlogd_near1`**: `‖ζ′/ζ(z)‖ ≤ 8(m+1)(M+1)·2(8X_T + 12)`, polylogarithmic in `T` when `2^a ≈ T^C`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxEFRightLogd
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem zsz_alg (z s : Cx) : Eqv (s) (z + (s + -z)) :=
  ⟨RE.eqv [(s).re, (s).im, (z).re, (z).im]
      (e1 := (.var 0))
      (e2 := (.add (.var 2) (.add (.var 0) (.neg (.var 2)))))
      fun v => by qr2,
   RE.eqv [(s).re, (s).im, (z).re, (z).im]
      (e1 := (.var 1))
      (e2 := (.add (.var 3) (.add (.var 1) (.neg (.var 3)))))
      fun v => by qr2⟩

theorem zzs_alg (z s : Cx) : Eqv (z + -s) (-(s + -z)) :=
  ⟨RE.eqv [(z).re, (z).im, (s).re, (s).im]
      (e1 := (.add (.var 0) (.neg (.var 2))))
      (e2 := (.neg (.add (.var 2) (.neg (.var 0)))))
      fun v => by qr2,
   RE.eqv [(z).re, (z).im, (s).re, (s).im]
      (e1 := (.add (.var 1) (.neg (.var 3))))
      (e2 := (.neg (.add (.var 3) (.neg (.var 1)))))
      fun v => by qr2⟩


/-- The box around `z` lies within `10/(m+1)` of `z`. -/
theorem box_rad {m : Nat} {z s : Cx} (hb : Box (rqa (32 * m + 31) z).1 (rqa (32 * m + 31) z).2 (mq 4 * rho m) s) :
    R.Le (norm (s + -z)) (R.ofQ (mq 10 * invSucc m)) :=
  R.le_trans (box_near hb) (R.le_trans (R.add_le_add (R.le_refl _) (R.ofQ_le (Q.add_le_add
    (invSucc_anti (by omega : m ≤ 32 * m + 31)) (invSucc_anti (by omega : m ≤ 32 * m + 31)))))
    (R.le_of_eqv (RE.eqv [] (e1 := .add (.add (.const (mq 4 * rho m)) (.const (mq 4 * rho m)))
      (.const (invSucc m + invSucc m))) (e2 := .const (mq 10 * invSucc m)) fun v => by unfold rho; qrpr)))

section
variable {z s : Cx} {r : R} (hd : R.Le (norm (s + -z)) r)
include hd

theorem re_near : R.Le (z.re + -r) s.re := by
  have h1 : R.Le (-r) (s + -z).re := by
    have := R.le_trans (R.le_trans (R.le_abs_self' (-(s + -z).re)) (R.le_of_eqv (R.abs_neg_eqv _)))
      (R.le_trans (abs_re_le _) hd)
    exact R.le_trans (R.neg_le_neg this) (R.le_of_eqv (RE.eqv [(s + -z).re] (e1 := .neg (.neg (.var 0)))
      (e2 := .var 0) fun v => by qrpr))
  exact R.le_trans (R.add_le_add (R.le_refl _) h1) (R.le_of_eqv (eqv_symm (zsz_alg z s)).1)

theorem im_near : R.Le (R.abs z.im + -r) (R.abs s.im) := by
  have h1 : R.Le (R.abs z.im) (R.abs s.im + R.abs (z + -s).im) :=
    R.le_trans (R.le_of_eqv (R.abs_respects (zsz_alg s z).2)) (R.abs_add_le _ _)
  have h2 : R.Le (R.abs (z + -s).im) r :=
    R.le_trans (abs_im_le _) (R.le_of_eqv_of_le (R.eqv_trans (norm_respects (zzs_alg z s)) (norm_neg _)) hd)
  refine R.le_trans (R.add_le_add h1 (R.le_refl _)) (R.le_trans (R.add_le_add (R.add_le_add (R.le_refl _) h2)
    (R.le_refl _)) (R.le_of_eqv ?_))
  exact RE.eqv [R.abs s.im, r] (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 1))) (e2 := .var 0) fun v => by qrpr

theorem norm_near : R.Le (norm s) (norm z + r) :=
  R.le_trans (R.le_of_eqv_of_le (norm_respects (zsz_alg z s)) (norm_add_le _ _)) (R.add_le_add (R.le_refl _) hd)

end

theorem q_rad (a : Nat) : Q.Le (mq 10 * invSucc (64 * (a + 2))) (invSucc (4 * a + 7)) := by
  unfold Q.Le mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; omega

theorem q_near1 (a : Nat) : Q.Le (invSucc (2 * a + 3) + invSucc (4 * a + 7)) (invSucc (a + 1)) := by
  refine Q.le_trans (Q.le_of_eqv (show Q.Eqv (invSucc (2 * a + 3) + invSucc (4 * a + 7)) (mq 3 * invSucc (4 * a + 7)) by
    unfold Q.Eqv mq ofInt invSucc; simp only [add_num, add_den, mul_num, mul_den]; push_cast; iring)) ?_
  unfold Q.Le mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; omega

/-- The bound of `ζ` near `Re s = 1` at scale `a`. -/
abbrev MzA (a : Nat) : Nat := 2 * E1 * (1 + a) + 4 * E1 + 1

theorem zlb_le (a : Nat) :
    R.Le (R.ofQ (mq 2) * R.exp (R.ofQ 1) * (R.ofQ 1 + R.lnat (2 ^ a - 1)) + R.ofQ (mq 4) * R.exp (R.ofQ 1) + R.ofQ 1)
      (R.ofQ (mq (MzA a))) := by
  have he := exp_one_le_E1
  have hL := lnat_bits_le a
  have h1 : R.Le (R.ofQ (mq 2) * R.exp (R.ofQ 1)) (R.ofQ (mq 2) * R.ofQ (mq E1)) := R.mul_le_mul_ofQ (ofInt_nonneg 2) he
  have h2 : R.Le (R.ofQ 0) (R.ofQ 1 + R.lnat (2 ^ a - 1)) := R.add_nn (R.ofQ_le (by unfold Q.Le; decide)) (R.lnat_nonneg _)
  refine R.le_trans (R.add_le_add (R.add_le_add (rmul_le2 h1 (R.add_le_add (R.le_refl _) hL)
    (R.mul_nonneg (R.ofQ_le (ofInt_nonneg 2)) (R.ofQ_le (ofInt_nonneg _))) h2)
    (R.mul_le_mul_ofQ (ofInt_nonneg 4) he)) (R.le_refl _)) (R.le_of_eqv ?_)
  exact RE.eqv [] (e1 := .add (.add (.mul (.mul (.const (mq 2)) (.const (mq E1))) (.add (.const 1) (.const (mq a))))
    (.mul (.const (mq 4)) (.const (mq E1)))) (.const 1)) (e2 := .const (mq (MzA a))) fun v => by
      unfold MzA; generalize E1 = E; qrpr

/-- Points of the box around `z`. -/
theorem near1_pts {a S0 : Nat} {z s : Cx} (hz : R.Le (norm z) (R.ofQ (mq S0)))
    (hre : R.Le (R.ofQ 1 + -R.ofQ (invSucc (2 * a + 3))) z.re) (him : R.Le (R.ofQ (mq 2)) (R.abs z.im))
    (hb : Box (rqa (32 * (64 * (a + 2)) + 31) z).1 (rqa (32 * (64 * (a + 2)) + 31) z).2 (mq 4 * rho (64 * (a + 2))) s) :
    R.Le (R.ofQ 1 + -R.ofQ (invSucc (a + 1))) s.re ∧ R.Le (R.ofQ (invSucc 1)) s.re ∧
      R.Le (R.ofQ 1) (R.abs s.im) ∧ R.Le (norm s) (R.ofQ (mq (S0 + 1))) := by
  have hd := R.le_trans (box_rad hb) (R.ofQ_le (q_rad a))
  have h1 : R.Le (R.ofQ 1 + -R.ofQ (invSucc (a + 1))) s.re := by
    refine R.le_trans ?_ (R.le_trans (R.add_le_add hre (R.le_refl _)) (re_near hd))
    refine R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.ofQ_le (q_near1 a)))) (R.le_of_eqv ?_)
    exact RE.eqv [] (e1 := .add (.const 1) (.neg (.const (invSucc (2 * a + 3) + invSucc (4 * a + 7)))))
      (e2 := .add (.add (.const 1) (.neg (.const (invSucc (2 * a + 3))))) (.neg (.const (invSucc (4 * a + 7)))))
      fun v => by qrpr
  refine ⟨h1, R.le_trans (R.le_trans ?_ (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.ofQ_le
    (invSucc_anti (show 1 ≤ a + 1 by omega)))))) h1, ?_, ?_⟩
  · exact R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc 1)) (e2 := .add (.const 1) (.neg (.const (invSucc 1))))
      fun v => by simp only [RE.ev]; unfold Q.Eqv invSucc; decide)
  · refine R.le_trans ?_ (R.le_trans (R.add_le_add him (R.le_refl _)) (im_near hd))
    refine R.le_trans ?_ (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.ofQ_le (invSucc_le_one _))))
    exact R.le_of_eqv (RE.eqv [] (e1 := .const 1) (e2 := .add (.const (mq 2)) (.neg (.const 1)))
      fun v => by simp only [RE.ev]; unfold Q.Eqv mq ofInt; decide)
  · refine R.le_trans (norm_near hd) (R.le_trans (R.add_le_add hz (R.ofQ_le (invSucc_le_one _))) (R.le_of_eqv ?_))
    exact RE.eqv [] (e1 := .add (.const (mq S0)) (.const 1)) (e2 := .const (mq (S0 + 1))) fun v => by qrpr

/-- **`ζ′/ζ` near the line `Re s = 1`**, polylogarithmic. -/
theorem zlogd_near1 {a S0 T : Nat} (hSN : S0 + 1 ≤ 2 ^ a - 1) (hNK : (4 * Kb1 (S0 + 1) + 1) ^ (1 + 1) ≤ 2 ^ a - 1 + 1)
    {z : Cx} (hz : R.Le (norm z) (R.ofQ (mq S0))) (hzT : R.Le (norm z) (R.ofQ (mq (zS T))))
    (hre : R.Le (R.ofQ 1 + -R.ofQ (invSucc (2 * a + 3))) z.re)
    (hlow : R.Le (R.ofQ 1 + -R.ofQ (invSucc (4 * zXT T + 3))) z.re)
    (him : R.Le (R.ofQ (mq 2)) (R.abs z.im)) (himT : R.Le (R.abs z.im) (R.ofQ (mq T)))
    {j S k : Nat} (h : CDom j S k z) (a' : Apart0 (zetaC j S z h.1.1 h.1.2 ⟨k, h.2⟩)) :
    R.Le (norm (zetaCD j S k z h * inv _ a'))
      (R.ofQ (mq (2 * (1 * 2)) * mq (2 * (64 * (a + 2) + 1)) * invSucc 0 * mq (MzA a + 1)) *
        R.ofQ (mq (2 * (8 * zXT T + 11 + 1)))) := by
  have hP : ∀ s, R.Le (R.ofQ 1) (R.abs s.im) → PDom 0 s := fun s ht =>
    R.le_trans (R.ofQ_le (Q.le_refl _)) (R.le_trans ht (R.le_trans (R.le_of_eqv (R.eqv_symm (abs_im_sub1 s)))
      (abs_im_le _)))
  have hbox : ∀ s, Box (rqa (32 * (64 * (a + 2)) + 31) z).1 (rqa (32 * (64 * (a + 2)) + 31) z).2
      (mq 4 * rho (64 * (a + 2))) s → CDom 1 (S0 + 1) 0 s := fun s hb =>
    have p := near1_pts hz hre him hb
    ⟨⟨p.2.1, p.2.2.2⟩, hP s p.2.2.1⟩
  have hZ : ∀ s (hs : CDom 1 (S0 + 1) 0 s), Box (rqa (32 * (64 * (a + 2)) + 31) z).1 (rqa (32 * (64 * (a + 2)) + 31) z).2
      (mq 4 * rho (64 * (a + 2))) s → R.Le (norm (zetaC 1 (S0 + 1) s hs.1.1 hs.1.2 ⟨0, hs.2⟩)) (R.ofQ (mq (MzA a))) := by
    intro s hs hb
    have p := near1_pts hz hre him hb
    have hyL : R.Le (R.ofQ (invSucc (a + 1)) * R.lnat (2 ^ a - 1 + 1)) (R.ofQ 1) :=
      R.le_trans (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg _)) (lnat_bits_le1 a)) (R.le_of_eqv_of_le
        (RE.eqv [] (e1 := .mul (.const (invSucc (a + 1))) (.const (mq (a + 1)))) (e2 := .const (invSucc (a + 1) * mq (a + 1)))
          fun v => by qrpr) (R.ofQ_le (ns_le' _)))
    have zb := zeta_log_bound (S := S0 + 1) (N := 2 ^ a - 1) hs.1.1 hs.1.2 hSN hNK p.2.2.1
      (R.ofQ_le (invSucc_nonneg (a + 1))) p.1 hyL
    exact R.le_trans (R.le_of_eqv (norm_respects (zetaC_eqv2 (eqv_refl s) _ _ _ _ _ _))) (R.le_trans zb (zlb_le a))
  have cD := zetaD_cauchy hbox hZ
  -- the lower bound
  have ht1 : R.Le (R.ofQ 1) (R.abs z.im) :=
    R.le_trans (R.ofQ_le (by unfold Q.Le mq ofInt; decide)) him
  have hs1 : ZStrip 1 z := (near1_pts hz hre him (box_self _ z)).2.1
  have lo := zeta_low_reg T ht1 himT hlow hs1 hzT
  have ia : R.Le (norm (inv _ a')) (R.ofQ (mq (2 * (8 * zXT T + 11 + 1)))) :=
    R.le_of_eqv_of_le (norm_respects (inv_resp (zetaC_eqv2 (eqv_refl z) _ _ _ _ _ _) a'
      ⟨8 * zXT T + 11, lo⟩)) (inv_bdK _ rfl)
  exact R.le_trans (norm_mul_le _ _) (rmul_le2 (R.le_of_eqv_of_le (norm_respects (zetaCD_gen (eqv_refl z) _ _)) cD) ia
    (R.ofQ_le (Q.mul_nonneg (Q.mul_nonneg (Q.mul_nonneg (ofInt_nonneg _) (ofInt_nonneg _)) (invSucc_nonneg _))
      (ofInt_nonneg _))) (norm_nonneg _))

end Cx

end TDLean.Constructive
