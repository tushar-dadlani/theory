/-
  TDLean.Constructive.CxZSidePJ -- **the Poisson–Jensen side bound for a polynomial model with explicit numbers**
  (W733, sharp Turing sides, part 16: the `ζ` instance, step 6).

  `Cx.pj_side` with every parameter fixed: segment `[−3/5, 3/5]`, circle `R₁ = r/K ∈ [49/20, 5/2]` from
  `Cx.rad_pig`, inner threshold `τ = 57/100`, `N D = 8/5`, `ℓ₀ = 23/20`, `L_R = 47/50`, all truncation errors `1/16`
  (`η = 1/14`). For a monic model `p = Π (u − a)` with `|κ p| ≤ X` at the samples, `|κ p(0)|² ≥ h²/130` (`h²/1300` before W736), every root at
  distance `≥ ρ` from the segment, and any `g` dominating `log|p|` on the segment up to `L_c`
  (`e^{2L_c} ≥ (K_η + 1)²(9/8)(h² + 1)`), **`∫_{−3/5}^{3/5} g(x + 11/10) dx ≥ −(c_PJ + (8/5)(7/10) k)`** with
  `X ≤ h 2^k` (`Cx.pj_core`), `c_PJ = (14/5)(49/20) + (8/5)/14 + (6/5)(2/14) + (6/5)(13/200) ≈ 7.22` (`≈ 10.4` with `18/5` before W736) (`Cx.cZS`).
  The `log(K_η + 1)` and `log h` of the centre, the samples and the domination cancel exactly (`W = ℓ + N D`).
  * `R₁ = (s + 2)/K ∈ [49/20, 5/2]`, `1/R₁ = K/(s + 2)`, `1/R₁² ≤ (20/49)²` (`Cx.rR1_ge`, `Cx.rR1_le`, `Cx.rR1_qi`,
    `Cx.rqi_beta`, `Cx.riR_le`); inner roots `|a|² ≤ τ + 1/401`, `|Re a| ≤ 19/25`, outer `|a|² ≥ τ − 1/401`
    (`Cx.inner_ns`, `Cx.inner_re`, `Cx.outer_ns`);
  * `log(K_η + 1)`, `log h` as explicit logarithms (`Cx.zLk`, `Cx.zLh`), the sample bound `|P|² ≤ e^{2Ū}` (`Cx.ub_samp`),
    the centre `e^{2P₀} ≤ |p(0)|²` (`Cx.p0_cen`) and the domination constant `e^{2L_c} ≥ (K_η + 1)²(9/8)(h² + 1)`
    (`Cx.lc_dom`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxZNum
import TDLean.Constructive.CxPJSide
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- push_cast-free copy (core `push_cast` loops here). -/
local macro "qrcN" : tactic =>
  `(tactic| (simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
    mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
    show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl]; try iring))


/-- The constant of the side bound. -/
abbrev cZS : Q := (mq 14 * invSucc 4) * c1q + (mq 8 * invSucc 4) * invSucc 13 + (mq 6 * invSucc 4) * (invSucc 13 + invSucc 13) +
  (mq 6 * invSucc 4) * c2q

/-! ## The radius `R₁ = (s + 2)/K ∈ [49/20, 5/2]` -/

section Rad
variable {s K : Nat} (hK10 : 10 ≤ K) (hKs1 : 49 * K ≤ 20 * (s + 2)) (hKs2 : 2 * (s + 2) ≤ 5 * K)

include hK10 hKs1 in
theorem rR1_ge : Q.Le (mq 49 * invSucc 19) (rR1 s K) := by
  unfold rR1 Q.Le mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast
  rw [Int.natCast_sub (by omega : 1 ≤ K)]; push_cast
  have := Int.ofNat_le.mpr hKs1; push_cast at this; omega

include hK10 hKs2 in
theorem rR1_le : Q.Le (rR1 s K) qL52 := by
  unfold rR1 qL52 Q.Le mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast
  rw [Int.natCast_sub (by omega : 1 ≤ K)]; push_cast
  have := Int.ofNat_le.mpr hKs2; push_cast at this; omega

theorem rR1_nonneg : Q.Le 0 (rR1 s K) := Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _)

/-- `1/R₁ = K/(s + 2)`. -/
abbrev rqi (s K : Nat) : Q := mq K * invSucc (s + 1)

include hK10 in
theorem rR1_qi : Q.Eqv (rR1 s K * rqi s K) 1 := by
  unfold rR1 rqi Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl]; push_cast
  rw [Int.natCast_sub (by omega : 1 ≤ K)]; push_cast; iring

include hKs1 in
theorem rqi_beta : Q.Le (rqi s K * βq) (invSucc 3) := by
  unfold rqi βq Q.Le mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast
  have := Int.ofNat_le.mpr hKs1; push_cast at this; omega

include hKs1 in
theorem riR_le : Q.Le (riR s K) (mq 400 * invSucc 2400) := by
  have h1 : 1 ≤ (s + 2) * (s + 2) := Nat.mul_pos (by omega) (by omega)
  refine frac_leJ (D := (s + 2) * (s + 2)) (M := 2401) h1 (by decide) ?_
  have := Nat.mul_le_mul hKs1 hKs1
  have e1 : 2401 * (K * K) = 49 * K * (49 * K) := by iring
  have e2 : (s + 2) * (s + 2) * 400 = 20 * (s + 2) * (20 * (s + 2)) := by iring
  omega

include hK10 hKs2 in
theorem rR1_sq_le : R.Le (R.ofQ (rR1 s K) * R.ofQ (rR1 s K)) (R.ofQ (mq 25 * invSucc 3)) :=
  R.le_trans (rmul_le2 (R.ofQ_le (rR1_le hK10 hKs2)) (R.ofQ_le (rR1_le hK10 hKs2))
    (R.ofQ_le (by unfold qL52 Q.Le mq ofInt invSucc; decide)) (R.ofQ_le rR1_nonneg))
    (R.le_trans (R.le_of_eqv (ofQ_mulE _ _)) (R.ofQ_le (by unfold qL52 Q.Le mq ofInt invSucc; decide)))

include hK10 hKs1 in
theorem rR1_sq_ge : R.Le (R.ofQ (mq 49 * invSucc 19 * (mq 49 * invSucc 19))) (R.ofQ (rR1 s K) * R.ofQ (rR1 s K)) :=
  R.le_trans (R.le_of_eqv (R.eqv_symm (ofQ_mulE _ _))) (rmul_le2 (R.ofQ_le (rR1_ge hK10 hKs1))
    (R.ofQ_le (rR1_ge hK10 hKs1)) (R.ofQ_le rR1_nonneg) (R.ofQ_le (by unfold Q.Le mq ofInt invSucc; decide)))

end Rad

theorem exp_log2 (y : R) (hy : R.PosBound y) : R.Eqv (R.exp (R.log y hy + R.log y hy)) (y * y) :=
  R.eqv_trans (R.exp_add _ _) (R.mul_respects (R.exp_log y hy) (R.exp_log y hy))

/-- Inner roots have `|a|² ≤ τ + 1/401`. -/
theorem inner_ns {K : Nat} (hK10 : 10 ≤ K) {r : Nat} {L : List Cx} {a : Cx} (ha : a ∈ rLi (K * K) (4 * (K * K)) r τq L) :
    R.Le (normSq a) (R.ofQ (τq + invSucc 400)) := by
  have hn := (mem_rLi ha).2.2
  have hN : R.Le (R.ofQ (invSucc (4 * (K * K)))) (R.ofQ (invSucc 400)) :=
    R.ofQ_le (invSucc_anti (by have := Nat.mul_le_mul hK10 hK10; omega))
  exact R.le_trans (R.upper_seq _ _) (R.le_trans (R.add_le_add (R.ofQ_le (of_decide_eq_true hn)) hN)
    (R.le_of_eqv (R.eqv_symm R.ofQ_add)))

/-- Outer roots have `|a|² ≥ τ − 1/401`. -/
theorem outer_ns {K : Nat} (hK10 : 10 ≤ K) {r : Nat} {L : List Cx} {a : Cx} (ha : a ∈ rLo (K * K) (4 * (K * K)) r τq L) :
    R.Le (R.ofQ (τq + -invSucc 400)) (normSq a) := by
  have hn := (mem_rLo ha).2.2
  have hN : R.Le (R.ofQ (invSucc (4 * (K * K)))) (R.ofQ (invSucc 400)) :=
    R.ofQ_le (invSucc_anti (by have := Nat.mul_le_mul hK10 hK10; omega))
  refine far_bd (N := 4 * (K * K)) (τ := τq) ?_ (by rw [hn]; rfl)
  exact R.le_trans (R.le_of_eqv (ofQ_sub' _ _)) (R.add_le_add (R.le_refl _) (R.neg_le_neg hN))

/-- `|Re a| ≤ 19/25` for `|a|² ≤ τ + 1/401`, so the rational approximations stay in `[−1, 1]`. -/
theorem inner_re {a : Cx} (h : R.Le (normSq a) (R.ofQ (τq + invSucc 400))) (N : Nat) (hN : 31 ≤ N) :
    Q.Le (Q.abs (a.re.seq N)) (mq 1) := by
  have h1 : R.Le (a.re * a.re) (R.ofQ (mq 19 * invSucc 24) * R.ofQ (mq 19 * invSucc 24)) := by
    refine R.le_trans (R.le_trans ?_ h) (R.le_trans (R.ofQ_le (by unfold Q.Le; decide :
      Q.Le (τq + invSucc 400) (mq 19 * invSucc 24 * (mq 19 * invSucc 24)))) (R.le_of_eqv (R.eqv_symm (ofQ_mulE _ _))))
    exact R.le_of_eqv_of_le (RE.eqv [a.re] (e1 := .mul (.var 0) (.var 0)) (e2 := .add (.mul (.var 0) (.var 0)) (.const 0))
      fun v => by qringc) (R.add_le_add (R.le_refl _) (R.mul_self_nonneg _))
  have hab : R.Le (R.abs a.re) (R.ofQ (mq 19 * invSucc 24)) :=
    R.le_of_sq_le_q (by unfold mq ofInt invSucc; decide) (R.abs_nonneg _)
      (R.le_trans (R.le_of_eqv (abs_sq_eqv _)) h1)
  have hs := abs_seq_le a.re N
  have k : R.Le (R.abs (R.ofQ (a.re.seq N))) (R.ofQ (mq 19 * invSucc 24) + R.ofQ (invSucc N)) := by
    refine R.le_trans (R.le_of_eqv (R.abs_respects (RE.eqv [a.re] (e1 := .const (a.re.seq N))
      (e2 := .add (.var 0) (.add (.const (a.re.seq N)) (.neg (.var 0)))) fun v => by qringc)))
      (R.le_trans (R.abs_add_le _ _) (R.add_le_add hab hs))
  have k2 : R.Le (R.ofQ (mq 19 * invSucc 24) + R.ofQ (invSucc N)) (R.ofQ (mq 1)) :=
    R.le_trans (R.add_le_add (R.le_refl _) (R.ofQ_le (invSucc_anti hN))) (R.le_trans (R.le_of_eqv R.ofQ_add)
      (R.ofQ_le (by unfold Q.Le mq ofInt invSucc; decide)))
  exact R.ofQ_le_reflect (R.le_trans (R.le_of_eqv (R.eqv_symm (R.abs_ofQ_eqv _))) (R.le_trans k k2))


/-! ## The logarithms that cancel -/

theorem pb_mq (Kη : Nat) : R.Le (R.ofQ (invSucc 0)) (R.ofQ (mq (Kη + 1))) :=
  R.ofQ_le (by unfold Q.Le mq ofInt invSucc; push_cast; omega)

/-- `log(K_η + 1)`. -/
def zLk (Kη : Nat) : R := R.log (R.ofQ (mq (Kη + 1))) (R.posBound_of_ge 0 (pb_mq Kη))

theorem pb_h {h : Q} (hh : Q.Le (mq 23) h) : R.Le (R.ofQ (invSucc 0)) (R.ofQ h) :=
  R.ofQ_le (Q.le_trans (by unfold Q.Le mq ofInt invSucc; decide) hh)

/-- `log h`. -/
def zLh {h : Q} (hh : Q.Le (mq 23) h) : R := R.log (R.ofQ h) (R.posBound_of_ge 0 (pb_h hh))

theorem exp_zLk (Kη : Nat) : R.Eqv (R.exp (zLk Kη + zLk Kη)) (R.ofQ (mq ((Kη + 1) * (Kη + 1)))) :=
  R.eqv_trans (exp_log2 _ _) (RE.eqv [] (e1 := .mul (.const (mq (Kη + 1))) (.const (mq (Kη + 1))))
    (e2 := .const (mq ((Kη + 1) * (Kη + 1)))) fun v => by qringc)

theorem exp_zLh {h : Q} (hh : Q.Le (mq 23) h) : R.Eqv (R.exp (zLh hh + zLh hh)) (R.ofQ h * R.ofQ h) := exp_log2 _ _

/-- `2^k ≤ e^{k·7/10}`. -/
theorem exp_kL2 (k : Nat) : R.Le (R.ofQ (mq (2 ^ k))) (R.exp (R.ofQ (mq k) * R.ofQ L2q)) := by
  exact R.le_trans (R.le_of_eqv (mq_pow 2 k)) (R.le_trans (R.pw_mono (R.ofQ_le (ofInt_nonneg 2)) exp_L2 k)
    (R.le_of_eqv (R.pw_exp _ k)))


/-- **The samples**: `|P|² ≤ e^{2Ū}`, `Ū = log(K_η + 1) + log h + k·7/10`, from `|κ P| ≤ X ≤ h 2^k`. -/
theorem ub_samp {Kη X kX : Nat} {h : Q} (hh : Q.Le (mq 23) h) (hX : Q.Le (mq X) (h * mq (2 ^ kX))) {P : Cx}
    (hP : R.Le (norm (ofR (R.ofQ (invSucc Kη)) * P)) (R.ofQ (mq X))) :
    R.Le (normSq P) (R.exp ((zLk Kη + zLh hh + R.ofQ (mq kX) * R.ofQ L2q) + (zLk Kη + zLh hh + R.ofQ (mq kX) * R.ofQ L2q))) := by
  have e1 := normSq_eta Kη P
  have h1 : R.Le (normSq (ofR (R.ofQ (invSucc Kη)) * P)) (R.ofQ (mq X) * R.ofQ (mq X)) :=
    R.le_trans (normSq_le_norm_sq _) (rmul_le2 hP hP (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _))
  have hE := exp_kL2 kX
  have hh0 : R.Le (R.ofQ 0) (R.ofQ h) := R.le_trans (R.ofQ_le (invSucc_nonneg 0)) (pb_h hh)
  have h2 : R.Le (R.ofQ (mq X)) (R.ofQ h * R.exp (R.ofQ (mq kX) * R.ofQ L2q)) :=
    R.le_trans (R.ofQ_le hX) (R.le_trans (R.le_of_eqv (R.eqv_symm (ofQ_mulE _ _))) (R.mul_le_mul_left' hh0 hE))
  have h3 := rmul_le2 h2 h2 (R.mul_nonneg hh0 (R.exp_nonneg _)) (R.ofQ_le (ofInt_nonneg _))
  have eU : R.Eqv (R.exp ((zLk Kη + zLh hh + R.ofQ (mq kX) * R.ofQ L2q) + (zLk Kη + zLh hh + R.ofQ (mq kX) * R.ofQ L2q)))
      (R.exp (zLk Kη + zLk Kη) * (R.exp (zLh hh + zLh hh) *
        (R.exp (R.ofQ (mq kX) * R.ofQ L2q) * R.exp (R.ofQ (mq kX) * R.ofQ L2q)))) := by
    refine R.eqv_trans (R.exp_respects (RE.eqv [zLk Kη, zLh hh, R.ofQ (mq kX) * R.ofQ L2q]
      (e1 := .add (.add (.add (.var 0) (.var 1)) (.var 2)) (.add (.add (.var 0) (.var 1)) (.var 2)))
      (e2 := .add (.add (.var 0) (.var 0)) (.add (.add (.var 1) (.var 1)) (.add (.var 2) (.var 2)))) fun v => by qringc)) ?_
    exact R.eqv_trans (R.exp_add _ _) (R.mul_respects (R.eqv_refl _) (R.eqv_trans (R.exp_add _ _)
      (R.mul_respects (R.eqv_refl _) (R.exp_add _ _))))
  refine R.le_trans (R.le_of_eqv e1) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.le_trans h1 h3))
    (R.le_of_eqv ?_))
  refine R.eqv_trans ?_ (R.eqv_symm (R.eqv_trans eU (R.mul_respects (exp_zLk Kη) (R.mul_respects (exp_zLh hh)
    (R.eqv_refl _)))))
  exact RE.eqv [R.ofQ h, R.exp (R.ofQ (mq kX) * R.ofQ L2q)] (e1 := .mul (.const (mq ((Kη + 1) * (Kη + 1))))
      (.mul (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1))))
    (e2 := .mul (.const (mq ((Kη + 1) * (Kη + 1)))) (.mul (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))) fun v => by qringc

/-- **The centre**: `e^{2P₀} ≤ |p(0)|²`, `P₀ = log(K_η + 1) + log h − 49/20`, from `|κ p(0)|² ≥ h²/130`. -/
theorem p0_cen {Kη : Nat} {h : Q} (hh : Q.Le (mq 23) h) {P : Cx}
    (hP : R.Le (R.ofQ h * R.ofQ h * R.ofQ (invSucc 129)) (normSq (ofR (R.ofQ (invSucc Kη)) * P))) :
    R.Le (R.exp ((zLk Kη + zLh hh + -R.ofQ c1q) + (zLk Kη + zLh hh + -R.ofQ c1q))) (normSq P) := by
  have e1 := normSq_eta Kη P
  have hc := expn_le_inv (x := R.ofQ c1q + R.ofQ c1q) (L := mq 130) (by decide) exp_c1 (u := invSucc 129)
    (by unfold Q.Le mq ofInt invSucc; decide)
  have eU : R.Eqv (R.exp ((zLk Kη + zLh hh + -R.ofQ c1q) + (zLk Kη + zLh hh + -R.ofQ c1q)))
      (R.exp (zLk Kη + zLk Kη) * (R.exp (zLh hh + zLh hh) * R.exp (-(R.ofQ c1q + R.ofQ c1q)))) := by
    refine R.eqv_trans (R.exp_respects (RE.eqv [zLk Kη, zLh hh, R.ofQ c1q]
      (e1 := .add (.add (.add (.var 0) (.var 1)) (.neg (.var 2))) (.add (.add (.var 0) (.var 1)) (.neg (.var 2))))
      (e2 := .add (.add (.var 0) (.var 0)) (.add (.add (.var 1) (.var 1)) (.neg (.add (.var 2) (.var 2))))) fun v => by qringc)) ?_
    exact R.eqv_trans (R.exp_add _ _) (R.mul_respects (R.eqv_refl _) (R.exp_add _ _))
  refine R.le_trans (R.le_of_eqv (R.eqv_trans eU (R.mul_respects (exp_zLk Kη) (R.mul_respects (exp_zLh hh) (R.eqv_refl _)))))
    (R.le_trans ?_ (R.le_of_eqv (R.eqv_symm e1)))
  refine R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.le_trans ?_ hP)
  refine R.le_trans (R.le_of_eqv (RE.eqv [R.ofQ h * R.ofQ h, R.exp (-(R.ofQ c1q + R.ofQ c1q))] (e1 := .mul (.var 0) (.var 1))
    (e2 := .mul (.var 0) (.var 1)) fun v => Q.eqv_refl _)) (R.mul_le_mul_left' (R.mul_self_nonneg _) hc)

/-- **The domination constant**: `e^{2L_c} ≥ (K_η + 1)²(9/8)(h² + 1)`, `L_c = log(K_η + 1) + log h + 13/200`. -/
theorem lc_dom {Kη : Nat} {h : Q} (hh : Q.Le (mq 23) h) :
    R.Le (R.ofQ (mq ((Kη + 1) * (Kη + 1)) * (mq 9 * invSucc 7) * (h * h + 1)))
      (R.exp ((zLk Kη + zLh hh + R.ofQ c2q) + (zLk Kη + zLh hh + R.ofQ c2q))) := by
  have eU : R.Eqv (R.exp ((zLk Kη + zLh hh + R.ofQ c2q) + (zLk Kη + zLh hh + R.ofQ c2q)))
      (R.exp (zLk Kη + zLk Kη) * (R.exp (zLh hh + zLh hh) * R.exp (R.ofQ c2q + R.ofQ c2q))) := by
    refine R.eqv_trans (R.exp_respects (RE.eqv [zLk Kη, zLh hh, R.ofQ c2q]
      (e1 := .add (.add (.add (.var 0) (.var 1)) (.var 2)) (.add (.add (.var 0) (.var 1)) (.var 2)))
      (e2 := .add (.add (.var 0) (.var 0)) (.add (.add (.var 1) (.var 1)) (.add (.var 2) (.var 2)))) fun v => by qringc)) ?_
    exact R.eqv_trans (R.exp_add _ _) (R.mul_respects (R.eqv_refl _) (R.exp_add _ _))
  refine R.le_trans ?_ (R.le_of_eqv (R.eqv_symm (R.eqv_trans eU (R.mul_respects (exp_zLk Kη)
    (R.mul_respects (exp_zLh hh) (R.eqv_refl _))))))
  -- `(9/8)(h² + 1) ≤ (9/8)(1 + 1/529) h² ≤ h² e^{2c₂}`
  have h23 : R.Le (R.ofQ (mq 23)) (R.ofQ h) := R.ofQ_le hh
  have hH : R.Le (R.ofQ (mq 529)) (R.ofQ h * R.ofQ h) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (mq 529)) (e2 := .mul (.const (mq 23)) (.const (mq 23)))
      fun v => by simp only [RE.ev]; unfold Q.Eqv mq ofInt; decide))
      (rmul_le2 h23 h23 (R.le_trans (R.ofQ_le (ofInt_nonneg _)) h23) (R.ofQ_le (ofInt_nonneg _)))
  have hH0 : R.Le (R.ofQ 0) (R.ofQ h * R.ofQ h) := R.mul_self_nonneg _
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (mq ((Kη + 1) * (Kη + 1)) * (mq 9 * invSucc 7) * (h * h + 1)))
    (e2 := .mul (.const (mq ((Kη + 1) * (Kη + 1)))) (.mul (.const (mq 9 * invSucc 7)) (.add (.mul (.const h) (.const h))
      (.const 1)))) fun v => by qringc)) ?_
  show R.Le (R.ofQ (mq ((Kη + 1) * (Kη + 1))) * (R.ofQ (mq 9 * invSucc 7) * (R.ofQ h * R.ofQ h + R.ofQ 1))) _
  generalize R.ofQ h * R.ofQ h = H at hH hH0 ⊢
  have st1 : R.Le (R.ofQ (mq 9 * invSucc 7) * (H + R.ofQ 1)) (H * R.ofQ (mq 9 * invSucc 7 * (1 + invSucc 528))) := by
    refine R.le_of_sub_nonneg (R.le_of_le_of_eqv (R.mul_nonneg (R.ofQ_le (by unfold Q.Le mq ofInt invSucc; decide :
      Q.Le 0 (mq 9 * invSucc 7 * invSucc 528))) (R.sub_nonneg hH)) ?_)
    exact RE.eqv [H] (e1 := .mul (.const (mq 9 * invSucc 7 * invSucc 528)) (.add (.var 0) (.neg (.const (mq 529)))))
      (e2 := .add (.mul (.var 0) (.const (mq 9 * invSucc 7 * (1 + invSucc 528))))
        (.neg (.mul (.const (mq 9 * invSucc 7)) (.add (.var 0) (.const 1))))) fun v => by qrcN
  have st2 := R.mul_le_mul_left' hH0 exp_c2
  exact R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.le_trans st1 st2)

/-- **The Poisson–Jensen side bound with explicit numbers.** -/
theorem pj_core {p roots : List Cx} (hp : ∀ x, Eqv (peval p x) (prodLin roots x)) {n : Nat} (hlen : roots.length ≤ n)
    {s K : Nat} (hK10 : 10 ≤ K) (hKs1 : 49 * K ≤ 20 * (s + 2)) (hKs2 : 2 * (s + 2) ≤ 5 * K)
    (hpig : ∀ a, a ∈ roots → vQ (K * K) ((normSq a).seq (4 * (K * K))) ≠ s + 2 ∧
      vQ (K * K) ((normSq a).seq (4 * (K * K))) + 1 ≠ s + 2)
    {J m w w' : Nat} (hKt : (2 * s + 3 + 1) * w ≤ 2 * J + 1) (hw : 64 * (n * (eB (2 * s + 3 + 1) + 1)) ≤ 2 ^ w)
    (hKt' : (9 + 1) * w' ≤ 2 * J + 1) (hw' : 64 * (n * (eB (9 + 1) + 1)) ≤ 2 ^ w') (hK : 2 * (2 * J) < 2 ^ m)
    {Kη X kX : Nat} {h : Q} (hh : Q.Le (mq 23) h) (hX : Q.Le (mq X) (h * mq (2 ^ kX)))
    (hU : ∀ j, j < 2 ^ m → R.Le (norm (ofR (R.ofQ (invSucc Kη)) * peval p (ofR (R.ofQ (rR1 s K)) * pow (ωm m) j)))
      (R.ofQ (mq X)))
    (hc0 : R.Le (R.ofQ h * R.ofQ h * R.ofQ (invSucc 129)) (normSq (ofR (R.ofQ (invSucc Kη)) * peval p (ofR (R.ofQ 0)))))
    {Ms : Nat} (hMs : 32 ≤ Ms)
    (hsep : ∀ a, a ∈ roots → ∀ t : Q, Q.Le (-βq) t → Q.Le t βq →
      R.Le (R.ofQ (invSucc Ms) * R.ofQ (invSucc Ms)) (normSq (ofR (R.ofQ t) + -a)))
    {g : R → R} {ωg : Nat → Nat} (hg : R.UCOn (fun x => g (x + R.ofQ qC)) 1 ωg)
    (hdom : ∀ t : Q, Q.Le (-βq) t → Q.Le t βq → ∀ Z Lc : R,
      R.Le (R.ofQ (mq ((Kη + 1) * (Kη + 1)) * (mq 9 * invSucc 7) * (h * h + 1))) (R.exp (Lc + Lc)) →
      R.Le (R.exp (Z + Z)) (normSq (peval p (ofR (R.ofQ t)))) → R.Le Z (g (R.ofQ t + R.ofQ qC) + Lc))
    (ha : Q.Le (Q.abs (-βq)) (mq 1)) (hb : Q.Le (Q.abs βq) (mq 1)) :
    R.Le (-(R.ofQ cZS + R.ofQ (mq 8 * invSucc 4) * (R.ofQ (mq kX) * R.ofQ L2q))) (R.integral hg ha hb) := by
  have hK1 : 1 ≤ K := by omega
  have hM : 1 ≤ K * K := Nat.mul_pos hK1 hK1
  have hKs : K ≤ s + 2 := by omega
  -- the classes
  have hX1 : ∀ a, a ∈ rLo (K * K) (4 * (K * K)) (s + 2) τq roots ++ rLf (K * K) (4 * (K * K)) (s + 2) τq roots →
      R.Le (R.ofQ (invSucc 1)) (normSq a) := fun a ha => by
    rcases List.mem_append.mp ha with ho | hf
    · exact R.le_trans (R.ofQ_le (by unfold Q.Le; decide)) (outer_ns hK10 ho)
    · have hf' := mem_rLf hf
      have hp' := hpig a hf'.1
      exact far_half hK1 hKs (inR_ge hM hf'.2 hp'.1 hp'.2)
  have hpL : ∀ x, Eqv (peval p x) (prodLin (rLi (K * K) (4 * (K * K)) (s + 2) τq roots) x *
      prodLin (rLo (K * K) (4 * (K * K)) (s + 2) τq roots ++ rLf (K * K) (4 * (K * K)) (s + 2) τq roots) x) :=
    fun x => eqv_trans (hp x) (rcl_prod _ _ _ _ roots x)
  -- the circle
  have hR1 : 0 < (rR1 s K).num := by unfold rR1 mq ofInt invSucc; simp only [mul_num]; push_cast; omega
  have hiR := rR1_iR s K hK1
  have hqi := rR1_qi (s := s) hK10
  have hiR0 := riR_nonneg s K
  have hΦS : ∀ j, j < 2 ^ m → R.Le (norm (phiL (2 * J) (blI (riR s K) (rLi (K * K) (4 * (K * K)) (s + 2) τq roots ++
      rLo (K * K) (4 * (K * K)) (s + 2) τq roots) ++ invL 1 (rLf (K * K) (4 * (K * K)) (s + 2) τq roots)
        (fun a ha => hX1 a (List.mem_append_right _ ha))) (ofR (R.ofQ (rR1 s K)) * pow (ωm m) j) + -ofR (R.ofQ 1)))
      (R.ofQ (invSucc 15)) := fun j _ => phiS_cls hK1 hlen hpig hKt hw _ m j
  have hU' : ∀ j, j < 2 ^ m → R.Le (normSq (peval p (ofR (R.ofQ (rR1 s K)) * pow (ωm m) j)))
      (R.exp ((zLk Kη + zLh hh + R.ofQ (mq kX) * R.ofQ L2q) + (zLk Kη + zLh hh + R.ofQ (mq kX) * R.ofQ L2q))) :=
    fun j hj => ub_samp hh hX (hU j hj)
  have hD : ∀ j, j < 2 ^ m → R.Le (swKc (2 * J) m j (segc (rqi s K) (-βq) βq)).re (R.ofQ (mq 8 * invSucc (5 * 2 ^ m - 1))) :=
    fun j _ => swKc_seg_le (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _)) (rqi_beta hKs1) _ m j
  -- the segment
  have hseg := fun (t : Q) (h1 : Q.Le (-βq) t) (h2 : Q.Le t βq) => phiSeg_cls (L := roots) hK10 hKs (Kt := 2 * J)
    (τ := τq) (β := βq) (by unfold Q.Le; decide) num_seg4 num_seg0 num_seg1 num_seg2 num_seg3 hlen hpig hKt' hw' hX1 h1 h2
  have hqb : ∀ t : Q, Q.Le (-βq) t → Q.Le t βq → ∀ b, b ∈ blI (riR s K) (rLi (K * K) (4 * (K * K)) (s + 2) τq roots) →
      R.Le (normSq (ofR (R.ofQ t) * b)) (R.ofQ qBq * R.ofQ qBq) := fun t h1 h2 b hb => by
    obtain ⟨a, ha, rfl⟩ := mem_blI hb
    have hi := riR_le hKs1
    have hii : Q.Le (riR s K * riR s K * (τq + invSucc 400)) ((mq 400 * invSucc 2400) * (mq 400 * invSucc 2400) * (τq + invSucc 400)) :=
      Q.mul_le_mul (Q.mul_nonneg hiR0 hiR0) (Q.mul_le_mul hiR0 hi hiR0 hi) (by unfold Q.Le; decide) (Q.le_refl _)
    exact seg_bl (by unfold Q.Le; decide) h1 h2 hiR0 (inner_ns hK10 ha)
      (Q.le_trans (Q.mul_le_mul (Q.mul_self_nonneg _) (Q.le_refl _) (Q.mul_nonneg (Q.mul_nonneg hiR0 hiR0) (by unfold Q.Le; decide)) hii) num_qb)
  -- the centre and the inner weight
  have hP0 := p0_cen hh hc0
  have hin : ∀ a, a ∈ rLi (K * K) (4 * (K * K)) (s + 2) τq roots →
      R.Le (normSq a * R.exp (R.ofQ l0q + R.ofQ l0q)) (R.ofQ (rR1 s K * rR1 s K)) := fun a ha => by
    have k := rmul_le2 (inner_ns hK10 ha) exp_l0 (R.ofQ_le (by unfold Q.Le; decide)) (R.exp_nonneg _)
    refine R.le_trans k (R.le_trans (R.le_of_eqv (ofQ_mulE _ _)) (R.le_trans (R.ofQ_le num_l0)
      (R.le_trans (rR1_sq_ge hK10 hKs1) (R.le_of_eqv (ofQ_mulE _ _)))))
  have hLR : R.Le (R.ofQ (rR1 s K * rR1 s K)) (R.exp (R.ofQ LRq + R.ofQ LRq)) :=
    R.le_trans (R.le_of_eqv (R.eqv_symm (ofQ_mulE _ _))) (R.le_trans (rR1_sq_le hK10 hKs2) exp_LR)
  -- the inner roots
  have hNi : 999 ≤ 32 * (Ms + 1) - 1 := by omega
  have hl : Q.Le (invSucc (32 * (Ms + 1) - 1) + invSucc (32 * (Ms + 1) - 1)) (invSucc 15 * invSucc Ms) := by
    refine Q.le_of_eqv ?_
    unfold Q.Eqv invSucc; simp only [add_num, add_den, mul_num, mul_den]; push_cast
    rw [Int.natCast_sub (by omega : 1 ≤ 32 * (Ms + 1))]; push_cast; iring
  have hsep' : ∀ t : Q, Q.Le (-βq) t → Q.Le t βq → ∀ a, a ∈ rLi (K * K) (4 * (K * K)) (s + 2) τq roots →
      R.Le (R.ofQ (invSucc Ms) * R.ofQ (invSucc Ms)) (normSq (ofR (R.ofQ t) + -a)) :=
    fun t h1 h2 a ha => hsep a (mem_rLi ha).1 t h1 h2
  have hqM : ∀ a, a ∈ rLi (K * K) (4 * (K * K)) (s + 2) τq roots → Q.Le (Q.abs (a.re.seq (32 * (Ms + 1) - 1))) (mq 1) :=
    fun a ha => inner_re (inner_ns hK10 ha) _ (by omega)
  -- the outer roots
  have hso : ∀ a, a ∈ rLo (K * K) (4 * (K * K)) (s + 2) τq roots → R.Le (R.ofQ 1) (R.ofQ (sq * sq) * normSq a) :=
    fun a ha => R.le_trans (R.ofQ_le num_out1) (R.le_trans (R.le_of_eqv (R.eqv_symm (ofQ_mulE _ _)))
      (R.mul_le_mul_left' (R.ofQ_le (Q.mul_self_nonneg _)) (outer_ns hK10 ha)))
  have hρo : ∀ a, a ∈ rLo (K * K) (4 * (K * K)) (s + 2) τq roots → R.Le (normSq a * R.ofQ (riR s K)) (R.ofQ 1) := fun a ha => by
    have hy := inR_le hM (mem_rLo ha).2.1
    have e : s + 2 - 1 = s + 1 := by omega
    rw [e] at hy
    have k := rad_in_q s (K * K) hM
    have hq1 : R.Le (R.ofQ (rq s * rq s)) (R.ofQ 1) :=
      R.le_trans (R.le_of_eqv (R.eqv_symm (ofQ_mulE _ _))) (R.le_trans (rmul_le2 (qx_le_one _) (qx_le_one _)
        (R.ofQ_le (by decide)) (R.ofQ_le (qx_nonneg _))) (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const 1) (.const 1))
          (e2 := .const 1) fun v => by simp only [RE.ev]; decide)))
    refine R.le_trans (R.le_of_eqv (R.mul_comm _ _)) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le hiR0)
      (R.le_trans hy (R.le_of_eqv (R.eqv_symm R.ofQ_add)))) (R.le_trans (R.le_of_eqv (ofQ_mulE _ _))
        (R.le_trans (R.ofQ_le k) hq1)))
  -- the integrand
  have hF := R.ucOn_add hg (R.ucOn_constR (zLk Kη + zLh hh + R.ofQ c2q) 1)
  have hdom' : ∀ t : Q, Q.Le (-βq) t → Q.Le t βq → ∀ Z : R,
      R.Le (R.exp (Z + Z)) (normSq (peval p (ofR (R.ofQ t)))) →
      R.Le Z ((fun x => g (x + R.ofQ qC) + (zLk Kη + zLh hh + R.ofQ c2q)) (R.ofQ t)) :=
    fun t h1 h2 Z hZ => hdom t h1 h2 Z _ (lc_dom hh) hZ
  have key := pj_side hpL (k := 1) hX1 hR1 hiR hqi hiR0 hK (eS := invSucc 15) (by unfold Q.Le invSucc; decide) hΦS
    eta14 hU' hD (by unfold Q.Le; decide) ha hb (e := invSucc 15) (ei := invSucc 15) (q := qBq)
    (by unfold Q.Le invSucc; decide) (by unfold Q.Le invSucc; decide) (by decide)
    (fun t h1 h2 => (hseg t h1 h2).1) (fun t h1 h2 => (hseg t h1 h2).2) hqb eta14 eta14 hP0 hin hLR
    (c := 32 * (Ms + 1) - 1) (N := 32 * (Ms + 1) - 1) (Kn := 3) (ρ := invSucc Ms) (lam := invSucc 15) (t0 := βq)
    (Q.le_refl _) (invSucc_le_one _) (invSucc_nonneg _) (invSucc_nonneg _) hl exp_Ll hsep' hqM
    (Q.le_trans (invSucc_anti (by omega : 4 ≤ 32 * (Ms + 1) - 1)) (by unfold Q.Le; decide)) (by decide) (by unfold Q.Le; decide)
    (s := sq) (y := sq * sq * (βq * βq)) (G := Gzq) (by decide) hso hρo (Q.eqv_refl _) (by unfold Q.Le; decide)
    (by unfold Q.Le; decide) (Q.le_of_eqv_of_le (by unfold Q.Eqv; simp only [mul_num, mul_den,
      show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring) num_out2)
    (num_inr (invSucc_nonneg _) (invSucc_anti hNi) (Q.le_trans (invSucc_anti (by omega : 4 ≤ 32 * (Ms + 1) - 1)) (by unfold Q.Le; decide)) m (num_D m))
    (R.le_trans (R.ofQ_le num_out3) (R.le_trans (R.le_of_eqv (R.eqv_symm (ofQ_mulE _ _)))
      (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 1)) (R.le_of_eqv (R.eqv_symm (num_D m))))))
    hF hdom'
  have hI := R.integral_add_fn hg (R.ucOn_constR (zLk Kη + zLh hh + R.ofQ c2q) 1) hF ha hb
  have hC := R.integral_constR (zLk Kη + zLh hh + R.ofQ c2q) (M := 1) (by unfold Q.Le; decide : Q.Le (-βq) βq) ha hb
  have hND := num_D m
  generalize R.integral hF ha hb = IF at key hI
  generalize R.integral (R.ucOn_constR (zLk Kη + zLh hh + R.ofQ c2q) 1) ha hb = IC at hI hC
  generalize R.integral hg ha hb = I at hI ⊢
  generalize R.ofQ (mq (2 ^ m)) * R.ofQ (mq 8 * invSucc (5 * 2 ^ m - 1)) = ND at key hND
  have key' := R.le_trans (R.le_of_eqv (R.add_respects (R.add_respects (R.mul_respects (R.add_respects (R.eqv_refl _)
    (R.eqv_symm hND)) (R.eqv_refl _)) (R.neg_respects (R.mul_respects (R.eqv_symm hND) (R.eqv_refl _)))) (R.eqv_refl _)))
    (R.le_trans key (R.le_of_eqv (R.eqv_trans hI (R.add_respects (R.eqv_refl _) hC))))
  refine R.le_of_sub_nonneg (R.le_of_le_of_eqv (R.sub_nonneg key') ?_)
  exact RE.eqv [zLk Kη, zLh hh, R.ofQ (mq kX) * R.ofQ L2q, I]
    (e1 := .add (.add (.var 3) (.mul (.add (.add (.var 0) (.var 1)) (.const c2q)) (.add (.const βq) (.neg (.const (-βq))))))
      (.neg (.add (.add (.mul (.add (.add (.const βq) (.neg (.const (-βq)))) (.const (mq 8 * invSucc 4)))
        (.add (.add (.var 0) (.var 1)) (.neg (.const c1q))))
        (.neg (.mul (.const (mq 8 * invSucc 4)) (.add (.add (.add (.var 0) (.var 1)) (.var 2)) (.const (invSucc 13))))))
        (.neg (.mul (.add (.const βq) (.neg (.const (-βq)))) (.add (.const (invSucc 13)) (.const (invSucc 13))))))))
    (e2 := .add (.var 3) (.neg (.neg (.add (.const cZS) (.mul (.const (mq 8 * invSucc 4)) (.var 2)))))) fun v => by qrcN

end Cx

end TDLean.Constructive
