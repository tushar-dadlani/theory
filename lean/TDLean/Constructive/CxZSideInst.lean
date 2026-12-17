/-
  TDLean.Constructive.CxZSideInst -- **`∫ log|ζ|` on a Turing side by Poisson–Jensen** (W734, sharp Turing sides,
  part 17: the `ζ` instance, step 7).

  `Cx.pj_core` at the side-centred model `p = zpH z T h` of `(s − 1)ζ` (W728), `h = zHt T iy` a line of `Cx.zC_line`:
  * the model precision `z = 6(zLB + 1)`, so `A ≥ 24 zLB + 28` serves the domination (`Cx.zdomH`), the separation
    (`Cx.zsepH`) and the centre (`Cx.zmodelH_c0`);
  * the circle from `Cx.rad_pig` on the roots of `p` (`n = D + 3` of them), `K = 20(2n + 1)`, `c₀ = 49(2n + 1)`, so
    `R₁ ∈ [49/20, 5/2]`; the truncation `J`, `w`, `w′` and the sample count `2^m` from `n < 2^n`;
  * the samples `X = X_L′ + X_m + 1 ≤ (T − 1)·2^k`, `k = ⌊25L/8⌋ + 13 − L`, `L = lg(T + 8)` (`Cx.zXk_le`, from
    `Cx.lg_zXs24`);
  * **`∫_{½}^{17/10} log|ζ(σ + ih)| dσ ≥ −(c + (8/5)(7/10)k)`** (`Cx.zeta_int_loPJ`), `c ≈ 7.22` (`≈ 10.4` before the sharp centre, W736): about
    `−(2.4 L + 25)`; the Jensen route (`Cx.zeta_int_loB`) had `−(2B + K_lo·6/5)` with `B, K_lo` of size `≈ 60 L`;
  * with the upper side `⌈(7/10) lg zUH⌉`, `lg zUH ≤ (14L + 32)/13 + 5` (`Cx.zeta_int_hiH`, the sharp Euler–Maclaurin bound
    `|ζ| ≲ T^{14/13}`, W738; `⌈(7/10) lg zUB⌉` in W737, `lg zUB² ≤ 14L + 22` by `Cx.zeta_int_hi` before):
    **`|∫_{½}^{17/10} log|ζ|| ≤ (3L + 24)·6/5`** (`Cx.zeta_logint_atPJ`; `8L + 28` in W737, `17L + 44` in W734, `17L + 41` in W736, was `(75L + 449)·6/5`, `Cx.zeta_logint_at`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxZSidePJ
import TDLean.Constructive.CxZetaLogJ
import TDLean.Constructive.CxEMHalf
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- The exponent of the sample bound: `k = ⌊25L/8⌋ + 13 − L`. -/
abbrev zkX (T : Nat) : Nat := 25 * lg2N (T + 8) / 8 + 13 - lg2N (T + 8)

/-- **`X_L′ + X_m + 1 ≤ (T − 1) 2^k`** for `T ≥ 24`. -/
theorem zXk_le {T : Nat} (hT : 24 ≤ T) : XL2 T + zXm T + 1 ≤ (T - 1) * 2 ^ zkX T := by
  have e : zXs T = XL2 T + zXm T + 1 := by
    show (if T < 8 then zXs0 T else if T < 24 then XL T + zXm T + 1 else XL2 T + zXm T + 1) = _
    rw [if_neg (by omega), if_neg (by omega)]
  have h1 := lg_zXs24 hT
  have h2 := lt_lg2N (zXs T)
  rw [e] at h1 h2
  have h3 : 2 ^ lg2N (XL2 T + zXm T + 1) ≤ 2 ^ (25 * lg2N (T + 8) / 8 + 11) := Nat.pow_le_pow_right (by decide) h1
  have h4 : 2 ^ Nat.log2 (T + 8) ≤ T + 8 := Nat.log2_self_le (by omega)
  have hL : 1 ≤ Nat.log2 (T + 8) := by
    have : 2 ^ 1 ≤ T + 8 := by omega
    exact Nat.le_log2 (by omega) |>.mpr this
  -- `2^{L − 2} ≤ T − 1`
  have h5 : 2 ^ (lg2N (T + 8) - 2) * 2 ≤ T + 8 := by
    have : lg2N (T + 8) - 2 + 1 = Nat.log2 (T + 8) := by unfold lg2N; omega
    rw [← Nat.pow_succ, Nat.succ_eq_add_one, this]; exact h4
  have h6 : 2 ^ (lg2N (T + 8) - 2) ≤ T - 1 := by omega
  have hk : 25 * lg2N (T + 8) / 8 + 11 = (lg2N (T + 8) - 2) + zkX T := by
    have h2L : 2 ≤ lg2N (T + 8) := by unfold lg2N; omega
    have : lg2N (T + 8) ≤ 25 * lg2N (T + 8) / 8 := by omega
    unfold zkX; omega
  calc XL2 T + zXm T + 1 ≤ 2 ^ (25 * lg2N (T + 8) / 8 + 11) := Nat.le_of_lt (Nat.lt_of_lt_of_le h2 h3)
    _ = 2 ^ (lg2N (T + 8) - 2) * 2 ^ zkX T := by rw [hk, Nat.pow_add]
    _ ≤ (T - 1) * 2 ^ zkX T := Nat.mul_le_mul_right _ h6

section Line
variable {T iy : Nat} (hT : 24 ≤ T) (hiy : iy ≤ zKc T)

include hT hiy in
/-- `log|ζ|` along the side respects equality of the abscissa. -/
theorem zlog_resp : ∀ x y, R.Eqv x y →
    R.Eqv (logAbsU (zseg (zHt T iy) (T + 1) (zHt_ge (le24_5 hT)) (zHt_abs (le24_5 hT) hiy)) (zLB T) x)
      (logAbsU (zseg (zHt T iy) (T + 1) (zHt_ge (le24_5 hT)) (zHt_abs (le24_5 hT) hiy)) (zLB T) y) := fun x y e =>
  R.mul_respects (R.eqv_refl _) (R.logC_respects _ (normSq_respects (zetaC_resp (zsp_cdom (zHt_ge (le24_5 hT))
    (zHt_abs (le24_5 hT) hiy) x) (zsp_cdom (zHt_ge (le24_5 hT)) (zHt_abs (le24_5 hT) hiy) y)
      ⟨R.clampQ_respects _ _ e, R.eqv_refl _⟩)))

include hT hiy in
/-- **`∫_{½}^{17/10} log|ζ(σ + ih)| dσ ≥ −(c + (8/5)(7/10)k)`** on the lines of `Cx.zC_line`, by Poisson–Jensen at the
  side-centred model. -/
theorem zeta_int_loPJ
    (hl : ∀ x, R.Le (R.ofQ (invSucc (zLB T))) (norm (zseg (zHt T iy) (T + 1) (zHt_ge (le24_5 hT)) (zHt_abs (le24_5 hT) hiy) x)))
    {M : Nat} (hM1 : Q.Le (Q.abs (invSucc 1)) (mq M)) (hM2 : Q.Le (Q.abs s17) (mq M)) {ω : Nat → Nat}
    (hU : R.UCOn (logAbsU (zseg (zHt T iy) (T + 1) (zHt_ge (le24_5 hT)) (zHt_abs (le24_5 hT) hiy)) (zLB T)) M ω) :
    R.Le (-(R.ofQ cZS + R.ofQ (mq 8 * invSucc 4) * (R.ofQ (mq (zkX T)) * R.ofQ L2q))) (R.integral hU hM1 hM2) := by
  -- the model
  have hA := bpA_ge (6 * (zLB T + 1)) (T + 6)
  have hp : ∀ x, Eqv (peval (zpH (6 * (zLB T + 1)) T (zHt T iy)) x)
      (prodLin (pfactor _ (zpH (6 * (zLB T + 1)) T (zHt T iy)) (zpH_len _ T _) (zpH_lead _ T _)).1 x) :=
    (pfactor _ (zpH (6 * (zLB T + 1)) T (zHt T iy)) (zpH_len _ T _) (zpH_lead _ T _)).2.2
  have hlen : (pfactor _ (zpH (6 * (zLB T + 1)) T (zHt T iy)) (zpH_len _ T _) (zpH_lead _ T _)).1.length ≤
      bpD (6 * (zLB T + 1)) (T + 6) + 3 :=
    Nat.le_of_eq (pfactor _ (zpH (6 * (zLB T + 1)) T (zHt T iy)) (zpH_len _ T _) (zpH_lead _ T _)).2.1
  have hsepA : ∀ a, a ∈ (pfactor _ (zpH (6 * (zLB T + 1)) T (zHt T iy)) (zpH_len _ T _) (zpH_lead _ T _)).1 →
      ∀ t : Q, Q.Le (-βq) t → Q.Le t βq →
      R.Le (R.ofQ (invSucc (8 * (2 * zLB T + 1 + 1) * (2 * zLB T + 1 + 1) *
        ((4 * (pBd (zpH (6 * (zLB T + 1)) T (zHt T iy)) + 1) + 1) * (4 * (pBd (zpH (6 * (zLB T + 1)) T (zHt T iy)) + 1) + 1)) ^
          (bpD (6 * (zLB T + 1)) (T + 6) + 3))) *
        R.ofQ (invSucc (8 * (2 * zLB T + 1 + 1) * (2 * zLB T + 1 + 1) *
        ((4 * (pBd (zpH (6 * (zLB T + 1)) T (zHt T iy)) + 1) + 1) * (4 * (pBd (zpH (6 * (zLB T + 1)) T (zHt T iy)) + 1) + 1)) ^
          (bpD (6 * (zLB T + 1)) (T + 6) + 3)))) (normSq (ofR (R.ofQ t) + -a)) := fun a ha t h1 h2 =>
    zsepH hT hiy hl (6 * (zLB T + 1)) (by omega) ha h1 h2
  generalize (pfactor _ (zpH (6 * (zLB T + 1)) T (zHt T iy)) (zpH_len _ T _) (zpH_lead _ T _)).1 = roots at hp hlen hsepA
  generalize bpD (6 * (zLB T + 1)) (T + 6) + 3 = n at hlen
  -- the circle
  obtain ⟨i, hi, hpig⟩ := rad_pig (20 * (2 * n + 1) * (20 * (2 * n + 1))) (4 * (20 * (2 * n + 1) * (20 * (2 * n + 1))))
    (49 * (2 * n + 1)) roots hlen
  obtain ⟨s, hs⟩ : ∃ s, 49 * (2 * n + 1) + i = s + 2 := ⟨49 * (2 * n + 1) + i - 2, by omega⟩
  rw [hs] at hpig
  have hK10 : 10 ≤ 20 * (2 * n + 1) := by omega
  have hKs1 : 49 * (20 * (2 * n + 1)) ≤ 20 * (s + 2) := by omega
  have hKs2 : 2 * (s + 2) ≤ 5 * (20 * (2 * n + 1)) := by omega
  -- the truncation
  have hw := Nat.le_of_lt (lt_two_pow' (64 * (n * (eB (2 * s + 3 + 1) + 1))))
  have hw' := Nat.le_of_lt (lt_two_pow' (64 * (n * (eB (9 + 1) + 1))))
  have hKt : (2 * s + 3 + 1) * (64 * (n * (eB (2 * s + 3 + 1) + 1))) ≤
      2 * ((2 * s + 3 + 1) * (64 * (n * (eB (2 * s + 3 + 1) + 1))) + (9 + 1) * (64 * (n * (eB (9 + 1) + 1)))) + 1 := by omega
  have hKt' : (9 + 1) * (64 * (n * (eB (9 + 1) + 1))) ≤
      2 * ((2 * s + 3 + 1) * (64 * (n * (eB (2 * s + 3 + 1) + 1))) + (9 + 1) * (64 * (n * (eB (9 + 1) + 1)))) + 1 := by omega
  generalize (2 * s + 3 + 1) * (64 * (n * (eB (2 * s + 3 + 1) + 1))) + (9 + 1) * (64 * (n * (eB (9 + 1) + 1))) = J at hKt hKt'
  have hK : 2 * (2 * J) < 2 ^ (4 * J + 1) := Nat.lt_of_lt_of_le (by omega : 2 * (2 * J) < 4 * J + 1) (Nat.le_of_lt (lt_two_pow' _))
  -- the height and the samples
  have hh : Q.Le (mq 23) (zHt T iy) := zh_ge hT zHt_lo
  have hX : Q.Le (mq (XL2 T + zXm T + 1)) (zHt T iy * mq (2 ^ zkX T)) := by
    have k := zXk_le hT
    have hq : Q.Le (mq (T - 1)) (mq T + -invSucc 3) := by
      unfold Q.Le mq ofInt invSucc; simp only [add_num, add_den, neg_num, neg_den]; push_cast
      rw [Int.natCast_sub (by omega : 1 ≤ T)]; push_cast; omega
    have hT1 : Q.Le (mq (T - 1)) (zHt T iy) := Q.le_trans hq zHt_lo
    have e : Q.Eqv (mq (T - 1) * mq (2 ^ zkX T)) (mq ((T - 1) * 2 ^ zkX T)) := by
      unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]; push_cast; iring
    exact Q.le_trans (mq_le_of k) (Q.le_of_eqv_of_le e (Q.mul_le_mul (ofInt_nonneg _) hT1 (ofInt_nonneg _) (Q.le_refl _)))
  have hU' := fun j (_ : j < 2 ^ (4 * J + 1)) => zmodelH_up hT zHt_lo (zHt_hi hiy) (6 * (zLB T + 1)) (rR1_nonneg (s := s)
    (K := 20 * (2 * n + 1))) (rR1_le hK10 hKs2) (4 * J + 1) j
  have hc0 := zmodelH_c0 hT zHt_lo (zHt_hi hiy) (6 * (zLB T + 1)) (by omega)
  have hMs : 32 ≤ 8 * (2 * zLB T + 1 + 1) * (2 * zLB T + 1 + 1) *
      ((4 * (pBd (zpH (6 * (zLB T + 1)) T (zHt T iy)) + 1) + 1) * (4 * (pBd (zpH (6 * (zLB T + 1)) T (zHt T iy)) + 1) + 1)) ^
        (bpD (6 * (zLB T + 1)) (T + 6) + 3) := by
    have h1 : 1 ≤ ((4 * (pBd (zpH (6 * (zLB T + 1)) T (zHt T iy)) + 1) + 1) * (4 * (pBd (zpH (6 * (zLB T + 1)) T (zHt T iy)) + 1) + 1)) ^
        (bpD (6 * (zLB T + 1)) (T + 6) + 3) := Nat.one_le_pow _ _ (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
    generalize ((4 * (pBd (zpH (6 * (zLB T + 1)) T (zHt T iy)) + 1) + 1) * (4 * (pBd (zpH (6 * (zLB T + 1)) T (zHt T iy)) + 1) + 1)) ^
        (bpD (6 * (zLB T + 1)) (T + 6) + 3) = P at h1 ⊢
    generalize zLB T = c
    have h2 : 2 ≤ 2 * c + 1 + 1 := by omega
    have h3 : 8 * 2 * 2 * 1 ≤ 8 * (2 * c + 1 + 1) * (2 * c + 1 + 1) * P :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_refl 8) h2) h2) h1
    exact h3
  -- the integrand
  have hf3 := logAbsU_ucOn hl (fun x => zseg_upper (zHt_ge (le24_5 hT)) (zHt_abs (le24_5 hT) hiy) x)
    (zseg_uc (zHt_ge (le24_5 hT)) (zHt_abs (le24_5 hT) hiy)) 3
  have hg := R.ucOn_shift hf3 (q := qC) (B := 2) (by unfold qC Q.abs Q.Le mq ofInt invSucc; decide) (by decide : 1 + 2 ≤ 3)
  have hdom : ∀ t : Q, Q.Le (-βq) t → Q.Le t βq → ∀ Z Lc : R,
      R.Le (R.ofQ (mq ((bpKη (6 * (zLB T + 1)) (T + 6) + 1) * (bpKη (6 * (zLB T + 1)) (T + 6) + 1)) * (mq 9 * invSucc 7) *
        (zHt T iy * zHt T iy + 1))) (R.exp (Lc + Lc)) →
      R.Le (R.exp (Z + Z)) (normSq (peval (zpH (6 * (zLB T + 1)) T (zHt T iy)) (ofR (R.ofQ t)))) →
      R.Le Z (logAbsU (zseg (zHt T iy) (T + 1) (zHt_ge (le24_5 hT)) (zHt_abs (le24_5 hT) hiy)) (zLB T)
        (R.ofQ t + R.ofQ qC) + Lc) := fun t h1 h2 Z Lc hLc hZ => by
    have k := zdomH hT hiy hl (6 * (zLB T + 1)) (by omega) h1 h2 hLc hZ
    exact R.le_trans k (R.add_le_add (R.le_of_eqv (zlog_resp hT hiy _ _ (RE.eqv [] (e1 := .const (qC + t))
      (e2 := .add (.const t) (.const qC)) fun v => by qringc))) (R.le_refl _))
  have ha : Q.Le (Q.abs (-βq)) (mq 1) := by unfold Q.abs Q.Le; decide
  have hb : Q.Le (Q.abs βq) (mq 1) := by unfold Q.abs Q.Le; decide
  have key := pj_core hp hlen hK10 hKs1 hKs2 hpig hKt hw hKt' hw' hK hh hX hU' hc0 hMs hsepA hg hdom ha hb
  -- back to `[½, 17/10]`
  have ha' : Q.Le (Q.abs (-βq + qC)) (mq 3) := by unfold Q.abs Q.Le; decide
  have hb' : Q.Le (Q.abs (βq + qC)) (mq 3) := by unfold Q.abs Q.Le; decide
  have e1 := R.integral_shift qC hf3 hg (zlog_resp hT hiy) ha hb ha' hb'
  have e2 := R.integral_endpoints hf3 hU (zlog_resp hT hiy) (a := -βq + qC) (b := βq + qC) (a' := invSucc 1) (b' := s17)
    (by unfold Q.Eqv; decide) (by unfold Q.Eqv; decide) ha' hb' hM1 hM2
  exact R.le_trans key (R.le_of_eqv (R.eqv_trans e1 e2))

/-- The lower side in the form of `Cx.logint_fin`: `−(c + (8/5)(7/10)k) ≥ −(k + 6)·6/5` for `k ≥ 13` (`k + 9` before
  W736). -/
theorem lo_form (k : Nat) (hk : 13 ≤ k) :
    R.Le (-R.ofQ (mq (2 * 0)) + -(R.ofQ (mq (k + 6)) * R.ofQ (s17 + -invSucc 1)))
      (-(R.ofQ cZS + R.ofQ (mq 8 * invSucc 4) * (R.ofQ (mq k) * R.ofQ L2q))) := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 13 := ⟨k - 13, by omega⟩
  have h0 : R.Le (R.ofQ 0) (R.ofQ (mq k)) := R.ofQ_le (ofInt_nonneg _)
  have X1 := R.mul_nonneg (R.ofQ_le (by unfold Q.Le mq ofInt invSucc s17; decide :
    Q.Le 0 (s17 + -invSucc 1 + -(mq 8 * invSucc 4 * L2q)))) h0
  have X2 : R.Le (R.ofQ 0) (R.ofQ (mq 19 * (s17 + -invSucc 1) + -(cZS + mq 8 * invSucc 4 * (mq 13 * L2q)))) :=
    R.ofQ_le (by unfold Q.Le; decide)
  have ek : R.Eqv (R.ofQ (mq (k + 13 + 6))) (R.ofQ (mq k) + R.ofQ (mq 19)) :=
    RE.eqv [] (e1 := .const (mq (k + 13 + 6))) (e2 := .add (.const (mq k)) (.const (mq 19))) fun v => by qringc
  have ek2 : R.Eqv (R.ofQ (mq (k + 13))) (R.ofQ (mq k) + R.ofQ (mq 13)) :=
    RE.eqv [] (e1 := .const (mq (k + 13))) (e2 := .add (.const (mq k)) (.const (mq 13))) fun v => by qringc
  refine R.le_trans (R.le_of_eqv (R.add_respects (R.eqv_refl _) (R.neg_respects (R.mul_respects ek (R.eqv_refl _)))))
    (R.le_of_le_of_eqv ?_ (R.neg_respects (R.add_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _)
      (R.mul_respects (R.eqv_symm ek2) (R.eqv_refl _))))))
  refine R.le_of_sub_nonneg (R.le_of_le_of_eqv (R.add_nn X1 X2) ?_)
  exact RE.eqv [R.ofQ (mq k)] (e1 := .add (.mul (.const (s17 + -invSucc 1 + -(mq 8 * invSucc 4 * L2q))) (.var 0))
      (.const (mq 19 * (s17 + -invSucc 1) + -(cZS + mq 8 * invSucc 4 * (mq 13 * L2q)))))
    (e2 := .add (.neg (.add (.const cZS) (.mul (.const (mq 8 * invSucc 4)) (.mul (.add (.var 0) (.const (mq 13))) (.const L2q)))))
      (.neg (.add (.neg (.const (mq (2 * 0)))) (.neg (.mul (.add (.var 0) (.const (mq 19))) (.add (.const s17) (.neg (.const (invSucc 1)))))))))
    fun v => by
      simp only [RE.ev]; generalize cZS = c; generalize L2q = l; generalize s17 = σ
      unfold Q.Eqv mq ofInt invSucc; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den]
      push_cast; iring

/-- `u + (k + 6) ≤ 3L + 24`, `u = ⌈(7/10) lg zUH⌉` (W738; `8L + 28` with `u = ⌈(7/10) lg zUB⌉` in W737,
  `lg zUB² + (k + 6) ≤ 17L + 41` in W736). -/
theorem zKPJ_spec (T : Nat) :
    zUuH T + 2 * 0 + (zkX T + 6) ≤ 3 * lg2N (T + 8) + 24 := by
  have hU := lg_zUH_T T
  have hk : zkX T = 25 * lg2N (T + 8) / 8 + 13 - lg2N (T + 8) := rfl
  have hu : zUuH T = (7 * lg2N (zUH (T + 1)) + 9) / 10 := rfl
  generalize lg2N (T + 8) = L at hU hk
  generalize lg2N (zUH (T + 1)) = G at hU hu
  have h1 : 13 * G ≤ 14 * L + 97 := by omega
  rcases Nat.lt_or_ge L 10 with h | h
  · rcases L with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | L <;> omega
  · omega

end Line

/-- **`|∫ log|ζ|| ≤ (3 lg(T + 8) + 24)(17/10 − ½)`** on a line of `Cx.zC_line` (W738; `8 lg(T + 8) + 28` in W737, `17 lg(T + 8) + 44` in W734, `+ 41` in W736; was `75 lg(T + 8) + 449`,
  `Cx.zeta_logint_at`): the lower side by Poisson–Jensen (`Cx.zeta_int_loPJ`), the upper side `⌈(7/10) lg zUH⌉` (`Cx.zeta_int_hiH`, sharp Euler–Maclaurin, W738; `⌈(7/10) lg zUB⌉` in W737, `lg zUB²` before). -/
theorem zeta_logint_atPJ {T : Nat} (hT : 24 ≤ T) {iy : Nat} (hiy : iy ≤ zKc T)
    (hl : ∀ x, R.Le (R.ofQ (invSucc (zLB T))) (norm (zseg (zHt T iy) (T + 1) (zHt_ge (le24_5 hT)) (zHt_abs (le24_5 hT) hiy) x))) :
    (∀ M, ∃ ω, R.UCOn (logAbsU (zseg (zHt T iy) (T + 1) (zHt_ge (le24_5 hT)) (zHt_abs (le24_5 hT) hiy)) (zLB T)) M ω) ∧
    ∀ {M : Nat} (hM1 : Q.Le (Q.abs (invSucc 1)) (mq M)) (hM2 : Q.Le (Q.abs s17) (mq M)) {ω : Nat → Nat}
      (hU : R.UCOn (logAbsU (zseg (zHt T iy) (T + 1) (zHt_ge (le24_5 hT)) (zHt_abs (le24_5 hT) hiy)) (zLB T)) M ω),
      R.Le (R.abs (R.integral hU hM1 hM2)) (R.ofQ (mq (3 * lg2N (T + 8) + 24) * Q.abs (s17 - invSucc 1))) :=
  ⟨fun M => ⟨_, logAbsU_ucOn hl (fun x => zseg_upper (zHt_ge (le24_5 hT)) (zHt_abs (le24_5 hT) hiy) x)
      (zseg_uc (zHt_ge (le24_5 hT)) (zHt_abs (le24_5 hT) hiy)) M⟩,
    fun {M} hM1 hM2 {ω} hU' => logint_fin (R.le_trans (lo_form (zkX T) (by unfold zkX; omega)) (zeta_int_loPJ hT hiy hl hM1 hM2 hU'))
      (zeta_int_hiH (le24_5 hT) hiy hl hM1 hM2 hU') (zKPJ_spec T)⟩

end Cx

end TDLean.Constructive
