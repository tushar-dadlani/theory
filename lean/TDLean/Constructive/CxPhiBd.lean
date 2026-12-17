/-
  TDLean.Constructive.CxPhiBd -- **the truncation errors of the Poisson–Jensen bound** (W730, sharp Turing sides,
  part 13: the `ζ` instance, step 3).

  Every factor `1 − v` of the Blaschke-normalised model has `|v| ≤ q = x/(x+1)` (at the samples `x ≈ 2r`, with the
  circle of `Cx.rad_pig` at distance `≈ 1/K` from all roots; on the segment much less). Here:
  * `x^{n+1} + (n+1)x^n ≤ (x+1)^{n+1}` (`Cx.binom2`), so **`(x/(x+1))^{x+1} ≤ ½`** (`Cx.qx_half`) and
    `q^{K+1} ≤ 2^{−w}` for `(x+1)w ≤ K + 1` (`Cx.qx_pow`);
  * `(1 + ε)^n − 1 ≤ 2δ` for `nε ≤ δ ≤ ½` (`Cx.bern_small`, from `Cx.bern`);
  * **`‖Π_{b∈B} Φ_K(ub) − 1‖ ≤ 1/16`** whenever `|ub| ≤ x/(x+1)` for all `b`, `|B| ≤ n` and
    `64 n (e_B(x+1) + 1) ≤ 2^w`, `(x+1)w ≤ K + 1` (`Cx.phiL_16`, `Cx.lPhiE_err` per factor);
  * `(15/16)² e^{2/14} ≥ 1` (`Cx.eta14`): the matching `η = 1/14` of `Cx.pj_side`;
  * the radius arithmetic at `R₁ = r/K`, `r = s + 2`, `N = 4K²`, `x = 2r − 1` (`Cx.rad_in_q`, `Cx.rad_out_q`: the
    differences are explicit polynomials with nonnegative coefficients), so **at the samples every factor of
    `blI(inner ++ outer) ++ invL(far)` has `|ub| ≤ (2r − 1)/(2r)` and the product is within `1/16` of `1`** (`Cx.phiS_cls`);
  * on the segment, `q = 9/10`: `|t ā/R₁²|² ≤ β²|a|²/R₁⁴` and `|t/a|² ≤ β²/|a|²` (`Cx.seg_bl`, `Cx.seg_inv`); far roots
    have `|a|² ≥ ½` once `R₁ ≥ 1` (`Cx.far_half`), so **both segment products are within `1/16` of `1`** under numeric
    conditions on `β` and the inner threshold `τ` (`Cx.phiSeg_cls`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxLogPolyE
import TDLean.Constructive.CxZetaJensen
import TDLean.Constructive.CxRadPig
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

macro "qrq" : tactic =>
  `(tactic| (simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
    mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
    show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl]; (try push_cast); (try iring)))

/-- `x^{n+1} + (n+1)x^n ≤ (x+1)^{n+1}`. -/
theorem binom2 (x : Nat) : ∀ n, x ^ (n + 1) + (n + 1) * x ^ n ≤ (x + 1) ^ (n + 1)
  | 0 => by simp only [Nat.pow_one, Nat.pow_zero, Nat.zero_add, Nat.one_mul]; omega
  | n + 1 => by
    have ih := binom2 x n
    have h1 : (x ^ (n + 1) + (n + 1) * x ^ n) * (x + 1) ≤ (x + 1) ^ (n + 1) * (x + 1) := Nat.mul_le_mul_right _ ih
    have e : (x ^ (n + 1) + (n + 1) * x ^ n) * (x + 1) =
        x ^ (n + 1 + 1) + (n + 1 + 1) * x ^ (n + 1) + (n + 1) * x ^ n := by iring
    rw [Nat.pow_succ (x + 1) (n + 1)]
    omega

/-- `2x^{x+1} ≤ (x+1)^{x+1}`. -/
theorem twox_le (x : Nat) : 2 * x ^ (x + 1) ≤ (x + 1) ^ (x + 1) := by
  have h := binom2 x x
  have h2 : x ^ (x + 1) ≤ (x + 1) * x ^ x := by rw [Nat.pow_succ, Nat.mul_comm]; exact Nat.mul_le_mul_right _ (Nat.le_succ x)
  omega

/-- **`(x/(x+1))^{x+1} ≤ ½`.** -/
theorem qx_half (x : Nat) : R.Le (R.pw (R.ofQ (mq x * invSucc x)) (x + 1)) (R.ofQ (invSucc 1)) := by
  have hq : Q.Le (mq (x ^ (x + 1)) * invSucc ((x + 1) ^ (x + 1) - 1)) (mq 1 * invSucc (2 - 1)) :=
    frac_leJ (Nat.one_le_pow _ _ (by omega)) (by decide) (by have := twox_le x; omega)
  exact R.le_of_eqv_of_le (pw_frac x x (x + 1)) (R.ofQ_le (Q.le_trans hq (Q.le_of_eqv
    (by unfold Q.Eqv mq ofInt invSucc; decide))))

theorem qx_nonneg (x : Nat) : Q.Le 0 (mq x * invSucc x) := Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _)

theorem qx_le_one (x : Nat) : R.Le (R.ofQ (mq x * invSucc x)) (R.ofQ 1) :=
  R.ofQ_le (by unfold Q.Le mq ofInt invSucc; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl]; push_cast; omega)

/-- **`q^{K+1} ≤ 2^{−w}`** for `q = x/(x+1)`, `(x+1)w ≤ K + 1`. -/
theorem qx_pow {x K w : Nat} (hK : (x + 1) * w ≤ K + 1) :
    R.Le (R.ofQ (TDLean.Constructive.qpw (mq x * invSucc x) (K + 1))) (R.ofQ (invSucc (2 ^ w - 1))) := by
  have hq0 := qx_nonneg x
  have e1 : R.Eqv (R.ofQ (TDLean.Constructive.qpw (mq x * invSucc x) (K + 1)))
      (R.pw (R.ofQ (mq x * invSucc x)) ((x + 1) * w + (K + 1 - (x + 1) * w))) := by
    rw [Nat.add_sub_cancel' hK]; exact R.eqv_symm (pw_ofQc _ _)
  have h1 : R.Le (R.pw (R.ofQ (mq x * invSucc x)) ((x + 1) * w + (K + 1 - (x + 1) * w)))
      (R.pw (R.ofQ (mq x * invSucc x)) ((x + 1) * w)) := by
    refine R.le_trans (R.le_of_eqv (R.pw_add _ _ _)) (R.le_trans (R.mul_le_mul_left' (R.pw_nonneg (R.ofQ_le hq0) _)
      (R.pw_le_one (R.ofQ_le hq0) (qx_le_one x) _)) (R.le_of_eqv (RE.eqv [R.pw (R.ofQ (mq x * invSucc x)) ((x + 1) * w)]
        (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0) fun v => by qringc)))
  have h2 : R.Le (R.pw (R.ofQ (mq x * invSucc x)) ((x + 1) * w)) (R.pw (R.ofQ (invSucc 1)) w) :=
    R.le_trans (R.le_of_eqv (R.eqv_symm (R.pw_pw _ _ _))) (R.pw_mono (R.pw_nonneg (R.ofQ_le hq0) _) (qx_half x) w)
  exact R.le_of_eqv_of_le e1 (R.le_trans h1 (R.le_trans h2 (R.le_of_eqv (inv_pow 1 w))))

/-- **`(1 + ε)^n − 1 ≤ 2δ`** for `nε ≤ δ ≤ ½`. -/
theorem bern_small {ε : R} (hε : R.Le (R.ofQ 0) ε) {n : Nat} {δ : Q} (hδ : Q.Le δ (invSucc 1))
    (hn : R.Le (R.ofQ (mq n) * ε) (R.ofQ δ)) :
    R.Le (R.pw (R.ofQ 1 + ε) n + -R.ofQ 1) (R.ofQ (δ + δ)) := by
  have hb := bern hε n
  have hP := R.pw_nonneg (R.add_nn (R.ofQ_le (show Q.Le 0 1 by unfold Q.Le; decide)) hε) n
  have hδ0 : R.Le (R.ofQ 0) (R.ofQ δ) := R.le_trans (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) hε) hn
  generalize R.pw (R.ofQ 1 + ε) n = P at hb hP ⊢
  generalize R.ofQ (mq n) * ε = t at hb hn
  -- `P/2 ≤ P(1 − t) ≤ 1`, so `P ≤ 2`, and `P − 1 ≤ P t ≤ 2δ`
  have hh : R.Le (R.ofQ (invSucc 1)) (R.ofQ 1 + -t) := R.le_trans (R.le_of_eqv (RE.eqv []
    (e1 := .const (invSucc 1)) (e2 := .add (.const 1) (.neg (.const (invSucc 1)))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv invSucc; decide))
    (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.le_trans hn (R.ofQ_le hδ))))
  have hP2 : R.Le P (R.ofQ (mq 2)) := by
    have k := R.le_trans (R.mul_le_mul_left' hP hh) hb
    refine R.le_trans (R.le_of_eqv (RE.eqv [P] (e1 := .var 0) (e2 := .mul (.const (mq 2)) (.mul (.var 0) (.const (invSucc 1))))
      fun v => by qrq)) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 2)) k) (R.le_of_eqv (RE.eqv []
        (e1 := .mul (.const (mq 2)) (.const 1)) (e2 := .const (mq 2)) fun v => by
          simp only [RE.ev]; unfold Q.Eqv mq ofInt; decide)))
  have k1 : R.Le (P * t) (R.ofQ (mq 2) * R.ofQ δ) :=
    R.le_trans (R.mul_le_mul_left' hP hn) (R.le_trans (R.le_of_eqv (R.mul_comm _ _)) (R.le_trans
      (R.mul_le_mul_left' hδ0 hP2) (R.le_of_eqv (R.mul_comm _ _))))
  refine R.le_of_sub_nonneg (R.le_of_le_of_eqv (R.add_nn (R.sub_nonneg hb) (R.sub_nonneg k1)) ?_)
  exact RE.eqv [P, t] (e1 := .add (.add (.const 1) (.neg (.mul (.var 0) (.add (.const 1) (.neg (.var 1))))))
    (.add (.mul (.const (mq 2)) (.const δ)) (.neg (.mul (.var 0) (.var 1)))))
    (e2 := .add (.const (δ + δ)) (.neg (.add (.var 0) (.neg (.const 1))))) fun v => by qrq

/-- **The product of the truncated factors is within `1/16` of `1`.** -/
theorem phiL_16 {x K w n : Nat} (hx : 1 ≤ x) (hK : (x + 1) * w ≤ K + 1)
    (hw : 64 * (n * (eB (x + 1) + 1)) ≤ 2 ^ w) {B : List Cx} (hB : B.length ≤ n) {u : Cx}
    (hb : ∀ b, b ∈ B → R.Le (normSq (u * b)) (R.ofQ (mq x * invSucc x) * R.ofQ (mq x * invSucc x))) :
    R.Le (norm (phiL K B u + -ofR (R.ofQ 1))) (R.ofQ (invSucc 15)) := by
  have hq : 0 < (mq x * invSucc x).num := by
    unfold mq ofInt invSucc; simp only [mul_num]; push_cast; omega
  have hqm : R.Le (R.ofQ (mq x * invSucc x) + R.ofQ (invSucc x)) (R.ofQ 1) :=
    R.le_of_eqv (RE.eqv [] (e1 := .add (.const (mq x * invSucc x)) (.const (invSucc x))) (e2 := .const 1) fun v => by qrq)
  have hq0 := qx_nonneg x
  have hε0 : R.Le (R.ofQ 0) (R.ofQ (bqE x K (mq x * invSucc x) + bqE x K (mq x * invSucc x))) :=
    R.ofQ_le (Q.add_nonneg (Q.mul_nonneg (ofInt_nonneg _) (qpw_nonneg' hq0 _)) (Q.mul_nonneg (ofInt_nonneg _) (qpw_nonneg' hq0 _)))
  have h1 := phiL_err hε0 B (fun b h => lPhiE_err hq hqm (hb b h) K)
  refine R.le_trans h1 (R.le_trans (R.add_le_add (R.pw_mono (R.add_nn (R.ofQ_le (by decide)) hε0)
    (R.le_refl _) _) (R.le_refl _)) ?_)
  -- `(1 + ε)^{|B|} ≤ (1 + ε)^n`, `nε ≤ 1/32`
  have hmono : R.Le (R.pw (R.ofQ 1 + R.ofQ (bqE x K (mq x * invSucc x) + bqE x K (mq x * invSucc x))) B.length)
      (R.pw (R.ofQ 1 + R.ofQ (bqE x K (mq x * invSucc x) + bqE x K (mq x * invSucc x))) n) := by
    have e := Nat.add_sub_cancel' hB
    rw [← e]
    exact R.pw_mono_exp (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 1) (e2 := .add (.const 1) (.const 0))
      fun v => by qrq)) (R.add_le_add (R.le_refl _) hε0)) _ _
  refine R.le_trans (R.add_le_add hmono (R.le_refl _)) (R.le_trans (bern_small hε0 (δ := invSucc 31)
    (by unfold Q.Le invSucc; decide) ?_) (R.le_of_eqv (R.ofQ_eqv (by unfold Q.Eqv invSucc; decide))))
  -- `n · 2(e_B + 1) q^{K+1} ≤ n · 2(e_B + 1)/2^w ≤ 1/32`
  have hp := qx_pow (x := x) hK
  have hP1 : 1 ≤ 2 ^ w := Nat.one_le_two_pow
  generalize 2 ^ w = P at hw hp hP1
  have k : R.Le (R.ofQ (mq n) * R.ofQ (bqE x K (mq x * invSucc x) + bqE x K (mq x * invSucc x)))
      (R.ofQ (mq n * (mq (eB (x + 1) + 1) * invSucc (P - 1) + mq (eB (x + 1) + 1) * invSucc (P - 1)))) := by
    refine R.le_trans (R.le_of_eqv (ofQ_mulE _ _)) (R.ofQ_le (Q.mul_le_mul (ofInt_nonneg _) (Q.le_refl _)
      (Q.add_nonneg (Q.mul_nonneg (ofInt_nonneg _) (qpw_nonneg' hq0 _)) (Q.mul_nonneg (ofInt_nonneg _) (qpw_nonneg' hq0 _)))
      (Q.add_le_add (Q.mul_le_mul (ofInt_nonneg _) (Q.le_refl _) (qpw_nonneg' hq0 _) (R.ofQ_le_reflect hp))
        (Q.mul_le_mul (ofInt_nonneg _) (Q.le_refl _) (qpw_nonneg' hq0 _) (R.ofQ_le_reflect hp)))))
  refine R.le_trans k (R.ofQ_le ?_)
  generalize eB (x + 1) = eb at hw ⊢
  have e : Q.Eqv (mq n * (mq (eb + 1) * invSucc (P - 1) + mq (eb + 1) * invSucc (P - 1)))
      (mq (2 * (n * (eb + 1))) * invSucc (P - 1)) := by
    unfold Q.Eqv mq ofInt invSucc; simp only [add_num, add_den, mul_num, mul_den]; push_cast; iring
  refine Q.le_of_eqv_of_le (Q.eqv_symm e) (Q.le_trans (frac_leJ (a := 2 * (n * (eb + 1))) (D := P) (b := 1) (M := 32) hP1 (by decide) (by omega))
    (Q.le_of_eqv (by unfold Q.Eqv mq ofInt invSucc; decide)))

/-- **`(15/16)² e^{2/14} ≥ 1`**: `η = 1/14` matches the error `e = 1/16` in `Cx.pj_side`. -/
theorem eta14 : R.Le (R.ofQ 1) (R.ofQ ((1 + -invSucc 15) * (1 + -invSucc 15)) *
    R.exp (R.ofQ (invSucc 13) + R.ofQ (invSucc 13))) := by
  have h := R.one_add_le_exp (R.add_nn (R.ofQ_le (invSucc_nonneg 13)) (R.ofQ_le (invSucc_nonneg 13)))
  have h0 : Q.Le 0 ((1 + -invSucc 15) * (1 + -invSucc 15)) := by unfold Q.Le invSucc; decide
  refine R.le_trans ?_ (R.mul_le_mul_left' (R.ofQ_le h0) h)
  exact R.le_trans (R.ofQ_le (by unfold Q.Le invSucc; decide :
    Q.Le 1 ((1 + -invSucc 15) * (1 + -invSucc 15) * (1 + (invSucc 13 + invSucc 13)))))
    (R.le_of_eqv (RE.eqv [] (e1 := .const ((1 + -invSucc 15) * (1 + -invSucc 15) * (1 + (invSucc 13 + invSucc 13))))
      (e2 := .mul (.const ((1 + -invSucc 15) * (1 + -invSucc 15))) (.add (.const 1) (.add (.const (invSucc 13)) (.const (invSucc 13)))))
      fun v => Q.eqv_refl _))

/-! ## The radius arithmetic: `r = s + 2`, `R₁ = r/K`, `M = K²`, `N = 4M`, `x = 2r − 1` -/

/-- **Inner side**: `(M/r²)((r − 1)²/M + 1/(4M + 1)) ≤ ((2r − 1)/(2r))²`. -/
theorem rad_in_q (s M : Nat) (hM : 1 ≤ M) :
    Q.Le ((mq M * invSucc ((s + 2) * (s + 2) - 1)) * (mq ((s + 1) * (s + 1)) * invSucc (M - 1) + invSucc (4 * M)))
      ((mq (2 * s + 3) * invSucc (2 * s + 3)) * (mq (2 * s + 3) * invSucc (2 * s + 3))) := by
  have h1 : 1 ≤ (s + 2) * (s + 2) := Nat.mul_pos (by omega) (by omega)
  unfold Q.Le; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt, invSucc]; push_cast
  rw [Int.natCast_sub hM, Int.natCast_sub h1]; push_cast
  obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
  push_cast
  have key : ((2 * (s : Int) + 3) * 1 * ((2 * s + 3) * 1) * (1 * ((s + 2) * (s + 2) - 1 + 1) * (1 * ((m + 1) - 1 + 1) *
      (4 * (m + 1) + 1)))) = ((m : Int) + 1) * 1 * ((s + 1) * (s + 1) * 1 * (4 * (m + 1) + 1) + 1 * (1 * ((m + 1) - 1 + 1))) *
      (1 * (2 * s + 3 + 1) * (1 * (2 * s + 3 + 1))) + ((16*m^2*s^3 + 80*m^2*s^2 + 128*m^2*s + 64*m^2 + 36*m*s^3 +
        181*m*s^2 + 292*m*s + 148*m + 20*s^3 + 101*s^2 + 164*s + 84 : Nat) : Int) := by push_cast; iring
  rw [key]; exact Int.le_add_of_nonneg_right (Int.natCast_nonneg _)

/-- **Outer side**: `r²/M ≤ ((2r − 1)/(2r))² ((r + 1)²/M − 1/(4M + 1))`. -/
theorem rad_out_q (s M : Nat) (hM : 1 ≤ M) :
    Q.Le ((mq (s + 2) * invSucc (M - 1)) * (mq (s + 2)) * 1)
      ((mq (2 * s + 3) * invSucc (2 * s + 3)) * (mq (2 * s + 3) * invSucc (2 * s + 3)) *
        (mq ((s + 3) * (s + 3)) * invSucc (M - 1) + -invSucc (4 * M))) := by
  unfold Q.Le; simp only [add_num, add_den, mul_num, mul_den, neg_num, neg_den, mq, ofInt, invSucc,
    show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast
  rw [Int.natCast_sub hM]; push_cast
  obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
  push_cast
  have key : ((2 * (s : Int) + 3) * 1 * ((2 * s + 3) * 1) * ((s + 3) * (s + 3) * 1 * (4 * (m + 1) + 1) +
      -1 * (1 * ((m + 1) - 1 + 1))) * (1 * ((m + 1) - 1 + 1) * 1 * 1)) =
      ((s : Int) + 2) * 1 * (s + 2) * 1 * (1 * (2 * s + 3 + 1) * (1 * (2 * s + 3 + 1)) * (1 * ((m + 1) - 1 + 1) *
        (4 * (m + 1) + 1))) + ((16*m^2*s^3 + 80*m^2*s^2 + 124*m^2*s + 59*m^2 + 36*m*s^3 + 181*m*s^2 + 282*m*s +
          135*m + 20*s^3 + 101*s^2 + 158*s + 76 : Nat) : Int) := by push_cast; iring
  rw [key]; exact Int.le_add_of_nonneg_right (Int.natCast_nonneg _)

/-- The radius `R₁ = r/K` and `1/R₁² = K²/r²`, `r = s + 2`. -/
abbrev rR1 (s K : Nat) : Q := mq (s + 2) * invSucc (K - 1)
abbrev riR (s K : Nat) : Q := mq (K * K) * invSucc ((s + 2) * (s + 2) - 1)
/-- `q = (2r − 1)/(2r)`. -/
abbrev rq (s : Nat) : Q := mq (2 * s + 3) * invSucc (2 * s + 3)

theorem rR1_iR (s K : Nat) (hK : 1 ≤ K) : Q.Eqv (rR1 s K * rR1 s K * riR s K) 1 := by
  have h1 : 1 ≤ (s + 2) * (s + 2) := Nat.mul_pos (by omega) (by omega)
  unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, invSucc, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl]; push_cast
  rw [Int.natCast_sub hK, Int.natCast_sub h1]; push_cast; iring

theorem rR1_sq (s K : Nat) (hK : 1 ≤ K) :
    Q.Eqv (rR1 s K * rR1 s K) ((mq (s + 2) * invSucc (K * K - 1)) * (mq (s + 2)) * 1) := by
  have hKK : 1 ≤ K * K := Nat.mul_pos hK hK
  unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, invSucc, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl]; push_cast
  rw [Int.natCast_sub hK, Int.natCast_sub hKK]; push_cast; iring

theorem riR_nonneg (s K : Nat) : Q.Le 0 (riR s K) := Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _)

theorem rad_out_pos (s M : Nat) (hM : 1 ≤ M) : 0 < (mq ((s + 3) * (s + 3)) * invSucc (M - 1) + -invSucc (4 * M)).num := by
  unfold mq ofInt invSucc; simp only [add_num, add_den, mul_num, mul_den, neg_num, neg_den]; push_cast
  rw [Int.natCast_sub hM]; push_cast
  have h9 : (9 : Int) ≤ ((s : Int) + 3) * (s + 3) := by
    have : (0 : Int) ≤ (s : Int) * s + 6 * s := Int.add_nonneg (Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))
      (Int.mul_nonneg (by decide) (Int.natCast_nonneg _))
    have e : ((s : Int) + 3) * (s + 3) = s * s + 6 * s + 9 := by iring
    omega
  have hM' : (1 : Int) ≤ (M : Int) := Int.ofNat_le.mpr hM
  have k : ((s : Int) + 3) * (s + 3) * 1 * (4 * M + 1) ≥ 9 * (4 * M + 1) :=
    Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
  omega

/-- **The samples**: `‖Π Φ_K(R₁ω^j b) − 1‖ ≤ 1/16` over the Blaschke-normalised inside roots and the inverted far
  roots of `Cx.rad_pig`, for `R₁ = r/K`, `r = s + 2`, `N = 4K²`, `x = 2r − 1`. -/
theorem phiS_cls {s K n k Kt w : Nat} (hK1 : 1 ≤ K) {τ : Q} {L : List Cx} (hL : L.length ≤ n)
    (hpig : ∀ a, a ∈ L → vQ (K * K) ((normSq a).seq (4 * (K * K))) ≠ s + 2 ∧
      vQ (K * K) ((normSq a).seq (4 * (K * K))) + 1 ≠ s + 2)
    (hKt : (2 * s + 3 + 1) * w ≤ Kt + 1) (hw : 64 * (n * (eB (2 * s + 3 + 1) + 1)) ≤ 2 ^ w)
    (hX : ∀ a, a ∈ rLf (K * K) (4 * (K * K)) (s + 2) τ L → R.Le (R.ofQ (invSucc k)) (normSq a)) (m j : Nat) :
    R.Le (norm (phiL Kt (blI (riR s K) (rLi (K * K) (4 * (K * K)) (s + 2) τ L ++ rLo (K * K) (4 * (K * K)) (s + 2) τ L) ++
      invL k (rLf (K * K) (4 * (K * K)) (s + 2) τ L) hX) (ofR (R.ofQ (rR1 s K)) * pow (ωm m) j) + -ofR (R.ofQ 1)))
      (R.ofQ (invSucc 15)) := by
  have hM : 1 ≤ K * K := Nat.mul_pos hK1 hK1
  have hlen : (blI (riR s K) (rLi (K * K) (4 * (K * K)) (s + 2) τ L ++ rLo (K * K) (4 * (K * K)) (s + 2) τ L) ++
      invL k (rLf (K * K) (4 * (K * K)) (s + 2) τ L) hX).length ≤ n := by
    rw [List.length_append, blI_length, invL_length, List.length_append]
    have e := rcl_len (K * K) (4 * (K * K)) (s + 2) τ L
    omega
  refine phiL_16 (by omega) hKt hw hlen (fun b hb => ?_)
  rcases List.mem_append.mp hb with hb | hb
  · obtain ⟨a, ha, rfl⟩ := mem_blI hb
    have hin : inR (K * K) (4 * (K * K)) (s + 2) a = true := by
      rcases List.mem_append.mp ha with h | h
      · exact (mem_rLi h).2.1
      · exact (mem_rLo h).2.1
    have hY := inR_le hM hin
    refine R.le_trans (blI_samp (Y := mq ((s + 2 - 1) * (s + 2 - 1)) * invSucc (K * K - 1) + invSucc (4 * (K * K)))
      (rR1_iR s K hK1) (riR_nonneg s K) (R.le_trans hY (R.le_of_eqv (R.eqv_symm R.ofQ_add))) ?_ m j) (R.le_refl _)
    have e : s + 2 - 1 = s + 1 := by omega
    rw [e]; exact rad_in_q s (K * K) hM
  · obtain ⟨a, ha, rfl⟩ := mem_invL hb
    have hf := mem_rLf ha
    have hp := hpig a hf.1
    have hY := inR_ge hM hf.2 hp.1 hp.2
    refine invL_samp (rad_out_pos s (K * K) hM) _ (R.le_trans (R.le_of_eqv ?_) hY)
      (Q.le_of_eqv_of_le (Q.eqv_symm (rR1_sq s K hK1)) (rad_out_q s (K * K) hM)) m j
    exact RE.eqv [] (e1 := .const (mq ((s + 3) * (s + 3)) * invSucc (K * K - 1) + -invSucc (4 * (K * K))))
      (e2 := .add (.const (mq ((s + 2 + 1) * (s + 2 + 1)) * invSucc (K * K - 1))) (.neg (.const (invSucc (4 * (K * K))))))
      fun v => by simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, mq, ofInt, invSucc]

/-! ## The segment: `q = 9/10` -/

theorem tsq_le {t β : Q} (hb : Q.Le 0 β) (h1 : Q.Le (-β) t) (h2 : Q.Le t β) : R.Le (R.ofQ t * R.ofQ t) (R.ofQ β * R.ofQ β) := by
  have ha := abs_btw (c := β) (R.ofQ_le h1) (R.ofQ_le h2) (Q.le_refl _) (Q.le_refl _)
  exact R.le_of_eqv_of_le (R.eqv_symm (abs_sq_eqv _)) (rmul_le2 ha ha (R.ofQ_le hb) (R.abs_nonneg _))

/-- `|t · ā/R₁²|² = t²|a|²/R₁⁴ ≤ β² Y i² ≤ q²`. -/
theorem seg_bl {t β iR Y q : Q} (hb : Q.Le 0 β) (h1 : Q.Le (-β) t) (h2 : Q.Le t β) (hiR0 : Q.Le 0 iR) {a : Cx}
    (ha : R.Le (normSq a) (R.ofQ Y)) (hY : Q.Le (β * β * (iR * iR * Y)) (q * q)) :
    R.Le (normSq (ofR (R.ofQ t) * (conj a * ofR (R.ofQ iR)))) (R.ofQ q * R.ofQ q) := by
  have e : R.Eqv (normSq (ofR (R.ofQ t) * (conj a * ofR (R.ofQ iR))))
      ((R.ofQ t * R.ofQ t) * (R.ofQ (iR * iR) * normSq a)) := by
    refine R.eqv_trans (normSq_mul _ _) (R.mul_respects (normSq_ofR _) (R.eqv_trans (normSq_mul _ _)
      (R.eqv_trans (R.mul_respects (normSq_conj a) (normSq_ofR _)) ?_)))
    exact RE.eqv [normSq a] (e1 := .mul (.var 0) (.mul (.const iR) (.const iR))) (e2 := .mul (.const (iR * iR)) (.var 0))
      fun v => by qringc
  have hii : Q.Le 0 (iR * iR) := Q.mul_nonneg hiR0 hiR0
  refine R.le_trans (R.le_of_eqv e) (R.le_trans (rmul_le2 (tsq_le hb h1 h2) (R.mul_le_mul_left' (R.ofQ_le hii) ha)
    (R.mul_self_nonneg _) (R.mul_nonneg (R.ofQ_le hii) (normSq_nonneg _))) ?_)
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.mul (.const β) (.const β)) (.mul (.const (iR * iR)) (.const Y)))
    (e2 := .const (β * β * (iR * iR * Y))) fun v => Q.eqv_refl _)) (R.le_trans (R.ofQ_le hY) (R.le_of_eqv (R.eqv_symm (ofQ_mulE _ _))))

/-- `|t/a|² = t²/|a|² ≤ β²/Y ≤ q²`. -/
theorem seg_inv {t β Y q : Q} (hb : Q.Le 0 β) (h1 : Q.Le (-β) t) (h2 : Q.Le t β) (hY0 : 0 < Y.num) {a : Cx} (ap : Apart0 a)
    (ha : R.Le (R.ofQ Y) (normSq a)) (hY : Q.Le (β * β) (q * q * Y)) :
    R.Le (normSq (ofR (R.ofQ t) * inv a ap)) (R.ofQ q * R.ofQ q) := by
  have e1 : R.Eqv (normSq a * normSq (inv a ap)) (R.ofQ 1) :=
    R.eqv_trans (R.eqv_symm (normSq_mul a (inv a ap))) (R.eqv_trans (normSq_respects (mul_inv a ap)) normSq_one)
  have hi0 := normSq_nonneg (inv a ap)
  have h1' : R.Le (R.ofQ Y * normSq (inv a ap)) (R.ofQ 1) := R.le_trans (R.mul_le_mul_nonneg ha hi0) (R.le_of_eqv e1)
  refine R.le_trans (R.le_of_eqv (R.eqv_trans (normSq_mul _ _) (R.mul_respects (normSq_ofR _) (R.eqv_refl _)))) ?_
  refine cancel_qmul (q := Y) hY0 ?_
  refine R.le_trans (R.le_of_eqv (RE.eqv [normSq (inv a ap), R.ofQ t * R.ofQ t]
    (e1 := .mul (.const Y) (.mul (.var 1) (.var 0))) (e2 := .mul (.var 1) (.mul (.const Y) (.var 0))) fun v => by qringc))
    (R.le_trans (R.mul_le_mul_nonneg (tsq_le hb h1 h2) (R.mul_nonneg (R.ofQ_le (qle_of_pos hY0)) hi0))
      (R.le_trans (R.mul_le_mul_left' (R.mul_self_nonneg _) h1') ?_))
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.mul (.const β) (.const β)) (.const 1))
    (e2 := .const (β * β)) fun v => by qringc)) (R.le_trans (R.ofQ_le hY) (R.le_of_eqv ?_))
  exact RE.eqv [] (e1 := .const (q * q * Y)) (e2 := .mul (.const Y) (.mul (.const q) (.const q))) fun v => by qringc

abbrev q9 : Q := mq 9 * invSucc 9

theorem one_mulQ (y : Q) : Q.Eqv (1 * y) y := by
  unfold Q.Eqv; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring

theorem riR_le1 {s K : Nat} (hKs : K ≤ s + 2) : Q.Le (riR s K) 1 := by
  have h1 : 1 ≤ (s + 2) * (s + 2) := Nat.mul_pos (by omega) (by omega)
  refine Q.le_trans (frac_leJ (b := 1) (M := 1) h1 (by decide) (by have := Nat.mul_le_mul hKs hKs; omega))
    (Q.le_of_eqv (by unfold Q.Eqv mq ofInt invSucc; decide))

/-- A far root has `|a|² ≥ 1/2` once `R₁ ≥ 1`. -/
theorem far_half {s K : Nat} (hK : 1 ≤ K) (hKs : K ≤ s + 2) {a : Cx}
    (h : R.Le (R.ofQ (mq ((s + 2 + 1) * (s + 2 + 1)) * invSucc (K * K - 1)) + -R.ofQ (invSucc (4 * (K * K)))) (normSq a)) :
    R.Le (R.ofQ (invSucc 1)) (normSq a) := by
  have hM : 1 ≤ K * K := Nat.mul_pos hK hK
  have hA : Q.Le 1 (mq ((s + 2 + 1) * (s + 2 + 1)) * invSucc (K * K - 1)) :=
    Q.le_trans (Q.le_of_eqv (by unfold Q.Eqv mq ofInt invSucc; decide : Q.Eqv 1 (mq 1 * invSucc (1 - 1))))
      (frac_leJ (by decide) hM (by rw [Nat.mul_one, Nat.one_mul]; exact Nat.mul_le_mul (by omega) (by omega)))
  have hB : Q.Le (invSucc (4 * (K * K))) (invSucc 1) := invSucc_anti (by omega)
  refine R.le_trans ?_ h
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc 1)) (e2 := .add (.const 1) (.neg (.const (invSucc 1))))
    fun v => by simp only [RE.ev]; unfold Q.Eqv invSucc; decide)) (R.add_le_add (R.ofQ_le hA) (R.neg_le_neg (R.ofQ_le hB)))

/-- **The segment**: `‖Π Φ_K(tb) − 1‖ ≤ 1/16` for `t ∈ [−β, β]`, over the inverted outer and far roots and over the
  Blaschke-normalised inner roots (`q = 9/10`), under numeric conditions on `β` and the inner threshold `τ`. -/
theorem phiSeg_cls {s K n k Kt w : Nat} (hK10 : 10 ≤ K) (hKs : K ≤ s + 2) {τ β : Q} (hβ0 : Q.Le 0 β) (hτ0 : Q.Le 0 τ)
    (hτo : 0 < (τ + -invSucc 400).num) (hso : Q.Le (β * β) (q9 * q9 * (τ + -invSucc 400)))
    (hsf : Q.Le (β * β) (q9 * q9 * invSucc 1)) (hsi : Q.Le (β * β * (τ + invSucc 400)) (q9 * q9))
    {L : List Cx} (hL : L.length ≤ n)
    (hpig : ∀ a, a ∈ L → vQ (K * K) ((normSq a).seq (4 * (K * K))) ≠ s + 2 ∧
      vQ (K * K) ((normSq a).seq (4 * (K * K))) + 1 ≠ s + 2)
    (hKt : (9 + 1) * w ≤ Kt + 1) (hw : 64 * (n * (eB (9 + 1) + 1)) ≤ 2 ^ w)
    (hX : ∀ a, a ∈ rLo (K * K) (4 * (K * K)) (s + 2) τ L ++ rLf (K * K) (4 * (K * K)) (s + 2) τ L →
      R.Le (R.ofQ (invSucc k)) (normSq a))
    {t : Q} (h1 : Q.Le (-β) t) (h2 : Q.Le t β) :
    R.Le (norm (phiL Kt (invL k (rLo (K * K) (4 * (K * K)) (s + 2) τ L ++ rLf (K * K) (4 * (K * K)) (s + 2) τ L) hX)
      (ofR (R.ofQ t)) + -ofR (R.ofQ 1))) (R.ofQ (invSucc 15)) ∧
    R.Le (norm (phiL Kt (blI (riR s K) (rLi (K * K) (4 * (K * K)) (s + 2) τ L)) (ofR (R.ofQ t)) + -ofR (R.ofQ 1)))
      (R.ofQ (invSucc 15)) := by
  have hK1 : 1 ≤ K := by omega
  have hM : 1 ≤ K * K := Nat.mul_pos hK1 hK1
  have hN : R.Le (R.ofQ (invSucc (4 * (K * K)))) (R.ofQ (invSucc 400)) :=
    R.ofQ_le (invSucc_anti (by have := Nat.mul_le_mul hK10 hK10; omega))
  have e := rcl_len (K * K) (4 * (K * K)) (s + 2) τ L
  refine ⟨phiL_16 (by decide) hKt hw (by rw [invL_length, List.length_append]; omega) (fun b hb => ?_),
    phiL_16 (by decide) hKt hw (by rw [blI_length]; omega) (fun b hb => ?_)⟩
  · obtain ⟨a, ha, rfl⟩ := mem_invL hb
    rcases List.mem_append.mp ha with ho | hf
    · -- outer: `|a|² ≥ τ − 1/401`
      have hn := (mem_rLo ho).2.2
      have hlo : R.Le (R.ofQ (τ + -invSucc 400)) (normSq a) := by
        refine far_bd (N := 4 * (K * K)) (τ := τ) ?_ (by rw [hn]; rfl)
        exact R.le_trans (R.le_of_eqv (ofQ_sub' _ _)) (R.add_le_add (R.le_refl _) (R.neg_le_neg hN))
      exact seg_inv hβ0 h1 h2 hτo _ hlo hso
    · have hf' := mem_rLf hf
      have hp := hpig a hf'.1
      exact seg_inv hβ0 h1 h2 (by unfold invSucc; decide) _ (far_half hK1 hKs (inR_ge hM hf'.2 hp.1 hp.2)) hsf
  · obtain ⟨a, ha, rfl⟩ := mem_blI hb
    have hn := (mem_rLi ha).2.2
    have hup : R.Le (normSq a) (R.ofQ (τ + invSucc 400)) :=
      R.le_trans (R.upper_seq _ _) (R.le_trans (R.add_le_add (R.ofQ_le (of_decide_eq_true hn)) hN)
        (R.le_of_eqv (R.eqv_symm R.ofQ_add)))
    have hi := riR_le1 hKs
    have hi0 := riR_nonneg s K
    have hY0 : Q.Le 0 (τ + invSucc 400) := Q.add_nonneg hτ0 (invSucc_nonneg _)
    have hii : Q.Le (riR s K * riR s K) 1 := Q.le_trans (Q.mul_le_mul hi0 hi hi0 hi) (by decide)
    have hii0 : Q.Le 0 (riR s K * riR s K) := Q.mul_nonneg hi0 hi0
    have hIY : Q.Le (riR s K * riR s K * (τ + invSucc 400)) (τ + invSucc 400) :=
      Q.le_trans (Q.mul_le_mul hii0 hii hY0 (Q.le_refl _)) (Q.le_of_eqv (one_mulQ _))
    exact seg_bl hβ0 h1 h2 hi0 hup (Q.le_trans (Q.mul_le_mul (Q.mul_self_nonneg β) (Q.le_refl _)
      (Q.mul_nonneg hii0 hY0) hIY) hsi)

end Cx

end TDLean.Constructive
