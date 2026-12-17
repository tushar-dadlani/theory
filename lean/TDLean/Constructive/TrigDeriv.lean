/-
  TDLean.Constructive.TrigDeriv -- `sin' = cos` and `cos' = −sin` at real points.

  From the addition formulas, with no new series estimates:

      sin (x+h) − sin x − cos x · h = sin x (cos h − 1) + cos x (sin h − h),
      cos (x+h) − cos x + sin x · h = cos x (cos h − 1) − sin x (sin h − h).

  The quadratic remainders `|cos h − 1|, |sin h − h| ≤ C |h²|` come from the weighted sums of
  `Pyth` (`|Σ_{n ≤ K+2} wₙ qⁿ/n! − w₀ − w₁ q| ≤ q² T_K(M)`, as `tay_quad` for `exp`), moved to the
  reals once for any series (`R.ofSeries_quad`); `|sin x|, |cos x| ≤ C` for `|x| ≤ M`. Then
  `|h²| ≤ |h|/(ω k + 1)` gives the modulus `ω k = 2C²(k+1)`, `C = Cbd (M + 2)`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.TrigAdd
import TDLean.Constructive.DerivRules
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

/-! ## The quadratic remainders on the rationals -/

theorem wt_le {w t B : Q} (hw : Le (abs w) 1) (ht : Le (abs t) B) : Le (abs (w * t)) B :=
  le_of_eqv_of_le (Q.eqv_symm (abs_mul _ _)) (le_of_le_of_eqv
    (Q.mul_le_mul (abs_nonneg _) hw (abs_nonneg _) ht) (one_mul' _))

theorem add_sub_left_eqv (X t : Q) : Eqv ((X + t) - X) t := by
  unfold Eqv; simp only [sub_def, add_num, add_den, neg_num, neg_den, Int.natCast_mul]; iring

/-- **The weighted quadratic remainder**: `|Σ_{n ≤ K+2} wₙ qⁿ/n! − (w₀ + w₁ q)| ≤ q² T_K(M)`. -/
theorem wquad {w : Nat → Q} (hw : ∀ n, Le (abs (w n)) 1) {q : Q} {M : Nat}
    (hq : Le (abs q) (mq M)) : ∀ K,
    Le (abs (sumTo (fun n => w n * tm q n) (K + 2) - (w 0 * tm q 0 + w 1 * tm q 1)))
      ((abs q * abs q) * tay (mq M) K)
  | 0 => le_of_eqv_of_le (Q.eqv_symm (abs_respects (add_sub_left_eqv _ _)))
      (wt_le (hw 2) (tm2_le hq 0))
  | K + 1 => by
    change Le (abs ((sumTo (fun n => w n * tm q n) (K + 2) + w (K + 1 + 2) * tm q (K + 1 + 2)) -
      (w 0 * tm q 0 + w 1 * tm q 1))) _
    refine le_of_eqv_of_le (Q.eqv_symm (abs_respects (quad_step_eqv _ _ _))) ?_
    exact Q.le_trans (Q.abs_add_le _ _) (le_of_le_of_eqv
      (Q.add_le_add (wquad hw hq K) (wt_le (hw _) (tm2_le hq (K + 1))))
      (Q.eqv_symm (Q.mul_add _ _ _)))

theorem quad_zero_le {a b c : Q} (h : Eqv a b) (hc : Le 0 c) : Le (abs (a - b)) c :=
  le_of_eqv_of_le (abs_respects (Q.add_respects (Q.eqv_refl a) (Q.neg_respects h)))
    (abs_sub_self_le hc)

theorem sq_nonneg' (q : Q) : Le 0 (abs q * abs q) := Q.mul_nonneg (abs_nonneg _) (abs_nonneg _)

/-- **`|cosT q K − 1| ≤ q² C`**, written `cosT q K − (0·q + 1)`. -/
theorem cos_quad {q : Q} {M : Nat} (hq : Le (abs q) (mq M)) :
    ∀ K, Le (abs (cosT q K - (0 * q + 1))) ((abs q * abs q) * ofInt (Cbd M : Int))
  | 0 => quad_zero_le (by
      change Eqv 1 (0 * q + 1)
      unfold Eqv; simp only [add_num, add_den, mul_num, mul_den,
        show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl,
        show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl, Int.natCast_mul]; iring)
      (Q.mul_nonneg (sq_nonneg' q) (ofInt_nonneg _))
  | K + 1 => by
    have e01 : Eqv (re 0 * tm q 0 + re 1 * tm q 1) (0 * q + 1) := by
      change Eqv (1 * 1 + 0 * (1 * q * invSucc 0)) (0 * q + 1)
      unfold Eqv; simp only [add_num, add_den, mul_num, mul_den, invSucc,
        show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl,
        show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl, Int.natCast_mul]; iring
    have s := cosT_sum q (K + 1)
    rw [show 2 * (K + 1) + 1 = (2 * K + 1) + 2 by iring] at s
    exact le_of_eqv_of_le (abs_respects (Q.add_respects (Q.eqv_symm s) (Q.neg_respects e01)))
      (Q.le_trans (wquad abs_re_le hq (2 * K + 1)) (Q.mul_le_mul (sq_nonneg' q) (Q.le_refl _)
        (tay_nonneg M _) (tay_le_Cbd M _)))

/-- **`|sinT q K − q| ≤ q² C`**, written `sinT q K − (1·q + 0)`. -/
theorem sin_quad {q : Q} {M : Nat} (hq : Le (abs q) (mq M)) :
    ∀ K, Le (abs (sinT q K - (1 * q + 0))) ((abs q * abs q) * ofInt (Cbd M : Int))
  | 0 => quad_zero_le (by
      change Eqv (1 * q * invSucc 0) (1 * q + 0)
      unfold Eqv; simp only [add_num, add_den, mul_num, mul_den, invSucc,
        show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl,
        show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl, Int.natCast_mul]; iring)
      (Q.mul_nonneg (sq_nonneg' q) (ofInt_nonneg _))
  | K + 1 => by
    have e01 : Eqv (im 0 * tm q 0 + im 1 * tm q 1) (1 * q + 0) := by
      change Eqv (0 * 1 + 1 * (1 * q * invSucc 0)) (1 * q + 0)
      unfold Eqv; simp only [add_num, add_den, mul_num, mul_den, invSucc,
        show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl,
        show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl, Int.natCast_mul]; iring
    have s := sinT_sum q (K + 1)
    rw [show 2 * (K + 1) + 1 = (2 * K + 1) + 2 by iring] at s
    exact le_of_eqv_of_le (abs_respects (Q.add_respects (Q.eqv_symm s) (Q.neg_respects e01)))
      (Q.le_trans (wquad abs_im_le hq (2 * K + 1)) (Q.mul_le_mul (sq_nonneg' q) (Q.le_refl _)
        (tay_nonneg M _) (tay_le_Cbd M _)))

/-! ## The quadratic remainder on the reals -/

theorem shift_eqv (P α β u w : Q) :
    Eqv (P + -(α * w + β)) ((P - (α * u + β)) + α * (u - w)) := by
  unfold Eqv; simp only [sub_def, add_num, add_den, neg_num, neg_den, mul_num, mul_den,
    Int.natCast_mul]; iring

theorem rearr_quad (X T c t : Q) : Eqv ((X + T) * c + t) (c * X + (c * T + t)) := by
  unfold Eqv; simp only [add_num, add_den, mul_num, mul_den, Int.natCast_mul]; iring

/-- Moving the remainder from the reading `u` to the reading `w`: if `|P − (αu + β)| ≤ c u²`,
  then `|P − (αw + β)| ≤ c |w²| + c t (2B) + t` for `|u − w| ≤ t`. -/
theorem quad_shift {P α β u w c t : Q} {B : Nat}
    (hP : Le (abs (P - (α * u + β))) (abs u * abs u * c)) (hc : Le 0 c) (hα : Le (abs α) 1)
    (hu : Le (abs u) (mq B)) (hw : Le (abs w) (mq B)) (ht : Le (abs (u - w)) t) :
    Le (abs (P + -(α * w + β))) (c * abs (w * w) + (c * (t * (mq B + mq B)) + t)) := by
  have s1 := le_of_eqv_of_le (Q.eqv_symm (abs_respects (shift_eqv P α β u w)))
    (Q.le_trans (Q.abs_add_le _ _) (Q.add_le_add hP (wt_le hα ht)))
  have sq := sq_sub_le (Q.le_trans (abs_abs_sub_le u w) ht)
    (le_of_eqv_of_le (Q.eqv_symm (abs_abs u)) hu) (le_of_eqv_of_le (Q.eqv_symm (abs_abs w)) hw)
  have s3 := Q.mul_le_mul (sq_nonneg' u) (le_add_of_abs_sub_le sq) hc (Q.le_refl c)
  exact Q.le_trans s1 (le_of_le_of_eqv (Q.add_le_add s3 (Q.le_refl t))
    (Q.eqv_trans (rearr_quad _ _ _ _) (Q.add_respects (Q.mul_respects (Q.eqv_refl _)
      (Q.eqv_symm (abs_mul w w))) (Q.eqv_refl _))))

/-- `|v₀ − (α v₁ + β)|`. -/
def qE1 (α β : Q) : RE := .abs (.add (.var 0) (.neg (.add (.mul (.const α) (.var 1)) (.const β))))
/-- `c |v₁ v₁|`. -/
def qE2 (c : Q) : RE := .mul (.const c) (.abs (.mul (.var 1) (.var 1)))

theorem qerr_eqv (E1 E2 C B m : Nat) :
    Eqv (ofInt (E2 : Int) * invSucc m + ((ofInt (C : Int) * ((invSucc m + invSucc m) *
        (mq B + mq B)) + (invSucc m + invSucc m)) + ofInt (E1 : Int) * invSucc m))
      (ofInt ((E1 + E2 + 4 * C * B + 2 : Nat) : Int) * invSucc m) := by
  unfold Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul]
  first | iring | (push_cast; iring)

theorem rearr_le3 (Y A B' C : Q) : Eqv (((Y + A) + B') + C) (Y + (A + (B' + C))) := by
  unfold Eqv; simp only [add_num, add_den, Int.natCast_mul]; iring

/-- **The quadratic remainder of a series function** on `|h| ≤ M`: from the rational
  `|P q K − (αq + β)| ≤ C q²` (`C = Cbd (M+2)`, on the readings' bound `M + 2`),
  `|f h − (αh + β)| ≤ C |h²|`. -/
theorem R.ofSeries_quad {S : Series} {α β : Q} {M : Nat} (hα : Q.Le (Q.abs α) 1)
    (hq : ∀ {q : Q} (K : Nat), Q.Le (Q.abs q) (mq (M + 2)) →
      Q.Le (Q.abs (S.P q K - (α * q + β))) (Q.abs q * Q.abs q * ofInt (Cbd (M + 2) : Int)))
    {h : R} (hh : R.Le (R.abs h) (R.ofQ (mq M))) :
    R.Le (R.abs (R.ofSeries S h + -(R.ofQ α * h + R.ofQ β)))
      (R.ofQ (ofInt (Cbd (M + 2) : Int)) * R.abs (h * h)) :=
  R.le_of_eventually _ _ (fun j => ((qE1 α β).err (RE.envB [R.ofSeries S h, h]) +
    (qE2 (ofInt (Cbd (M + 2) : Int))).err (RE.envB [R.ofSeries S h, h]) +
      4 * Cbd (M + 2) * (M + 2) + 2) * (j + 1)) fun j m hm => by
    dsimp only at hm
    have a1 := RE.approx (RE.env_bound [R.ofSeries S h, h]) (qE1 α β) m
    have a2 := RE.approx (RE.env_bound [R.ofSeries S h, h]) (qE2 (ofInt (Cbd (M + 2) : Int))) m
    change Q.Le (Q.abs ((R.abs (R.ofSeries S h + -(R.ofQ α * h + R.ofQ β))).seq m -
      Q.abs (S.P (h.seq (expIdx (R.bound h) m)) (deg (R.bound h) m) + -(α * h.seq m + β))))
      (ofInt (((qE1 α β).err (RE.envB [R.ofSeries S h, h]) : Nat) : Int) * invSucc m) at a1
    change Q.Le (Q.abs ((R.ofQ (ofInt (Cbd (M + 2) : Int)) * R.abs (h * h)).seq m -
      ofInt (Cbd (M + 2) : Int) * Q.abs (h.seq m * h.seq m)))
      (ofInt (((qE2 (ofInt (Cbd (M + 2) : Int))).err (RE.envB [R.ofSeries S h, h]) : Nat) :
        Int) * invSucc m) at a2
    have hu := read_le hh (expIdx (R.bound h) m)
    have hw := read_le hh m
    have ht := Q.le_trans (h.reg (expIdx (R.bound h) m) m)
      (Q.add_le_add (invSucc_anti (le_expIdx _ m)) (Q.le_refl _))
    have core := quad_shift (hq (deg (R.bound h) m) hu) (ofInt_nonneg _) hα hu hw ht
    generalize (R.abs (R.ofSeries S h + -(R.ofQ α * h + R.ofQ β))).seq m = X at a1 ⊢
    generalize (R.ofQ (ofInt (Cbd (M + 2) : Int)) * R.abs (h * h)).seq m = Y at a2 ⊢
    generalize (qE1 α β).err (RE.envB [R.ofSeries S h, h]) = E1 at a1 hm
    generalize (qE2 (ofInt (Cbd (M + 2) : Int))).err (RE.envB [R.ofSeries S h, h]) = E2 at a2 hm
    have s1 := Q.le_add_of_abs_sub_le a1
    have s3 := Q.le_add_of_abs_sub_le (Q.le_of_eqv_of_le (Q.abs_sub_comm' _ _) a2)
    have tot := Q.le_trans s1 (Q.add_le_add (Q.le_trans core (Q.add_le_add s3 (Q.le_refl _)))
      (Q.le_refl _))
    refine Q.le_trans (Q.le_of_le_of_eqv tot (rearr_le3 _ _ _ _)) (Q.add_le_add (Q.le_refl _) ?_)
    exact Q.le_trans (Q.le_of_eqv (qerr_eqv E1 E2 (Cbd (M + 2)) (M + 2) m))
      (ofInt_mul_invSucc_le (by omega))

/-- **A bounded series is bounded on the reals**: `|f x| ≤ Cbd (M + 2)` for `|x| ≤ M`. -/
theorem R.ofSeries_abs_le {S : Series} (hS : S.Bdd) {x : R} {M : Nat}
    (hx : R.Le (R.abs x) (R.ofQ (mq M))) :
    R.Le (R.abs (R.ofSeries S x)) (R.ofQ (ofInt (Cbd (M + 2) : Int))) := fun n =>
  Q.le_trans (hS (read_le hx (expIdx (R.bound x) n)) (deg (R.bound x) n))
    (Q.le_add_of_nonneg_right (add_nonneg (invSucc_nonneg n) (invSucc_nonneg n)))

/-! ## `sin' = cos`, `cos' = −sin` -/

/-- The modulus: `ω k = 2C²(k+1)`, `C = Cbd (M + 2)`. -/
def trigω (M k : Nat) : Nat := 2 * Cbd (M + 2) * Cbd (M + 2) * (k + 1)

theorem bdd_cos : cosSeries.Bdd := fun hq K => abs_cosT_le hq K
theorem bdd_sin : sinSeries.Bdd := fun hq K => abs_sinT_le hq K

/-- A bounded factor times a quadratic remainder, on `|h| ≤ 1/(ω k + 1)`. -/
theorem R.trig_piece {a A h : R} {M k : Nat}
    (ha : R.Le (R.abs a) (R.ofQ (ofInt (Cbd (M + 2) : Int))))
    (hA : R.Le (R.abs A) (R.ofQ (ofInt (Cbd (M + 2) : Int)) * R.abs (h * h)))
    (hsm : R.Le (R.abs h) (R.ofQ (invSucc (trigω M k)))) :
    R.Le (R.abs (a * A)) (R.ofQ (ofInt (Cbd (M + 2) : Int)) * (R.ofQ (ofInt (Cbd (M + 2) : Int)) *
      (R.ofQ (invSucc (trigω M k)) * R.abs h))) :=
  R.le_trans (R.abs_mul_le_of (ofInt_nonneg _) ha) (R.mul_le_mul_ofQ (ofInt_nonneg _)
    (R.le_trans hA (R.mul_le_mul_ofQ (ofInt_nonneg _)
      (R.abs_mul_le_of (invSucc_nonneg _) hsm))))

theorem trig_K_le (C k : Nat) :
    Q.Le (ofInt (C : Int) * (ofInt (C : Int) * invSucc (2 * C * C * (k + 1))) +
      ofInt (C : Int) * (ofInt (C : Int) * invSucc (2 * C * C * (k + 1)))) (invSucc k) :=
  Q.le_trans (Q.le_of_eqv (by
    unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, ofInt, invSucc, Int.natCast_mul]
    first | iring | (push_cast; iring) : Q.Eqv _ (ofInt ((2 * C * C : Nat) : Int) * invSucc (2 * C * C * (k + 1)))))
    (ofInt_mul_invSucc_le (Nat.le_succ _))

/-- Two pieces add to at most `|h|/(k+1)`. -/
theorem R.trig_collect (h : R) (M k : Nat) :
    R.Le (R.ofQ (ofInt (Cbd (M + 2) : Int)) * (R.ofQ (ofInt (Cbd (M + 2) : Int)) *
        (R.ofQ (invSucc (trigω M k)) * R.abs h)) +
      R.ofQ (ofInt (Cbd (M + 2) : Int)) * (R.ofQ (ofInt (Cbd (M + 2) : Int)) *
        (R.ofQ (invSucc (trigω M k)) * R.abs h)))
      (R.ofQ (invSucc k) * R.abs h) := by
  refine R.le_of_eqv_of_le ?_ (R.const_abs_le h (trig_K_le (Cbd (M + 2)) k))
  exact RE.eqv [h]
    (e1 := .add (.mul (.const (ofInt (Cbd (M + 2) : Int)))
        (.mul (.const (ofInt (Cbd (M + 2) : Int)))
          (.mul (.const (invSucc (trigω M k))) (.abs (.var 0)))))
      (.mul (.const (ofInt (Cbd (M + 2) : Int))) (.mul (.const (ofInt (Cbd (M + 2) : Int)))
        (.mul (.const (invSucc (trigω M k))) (.abs (.var 0))))))
    (e2 := .mul (.const (ofInt (Cbd (M + 2) : Int) * (ofInt (Cbd (M + 2) : Int) *
        invSucc (2 * Cbd (M + 2) * Cbd (M + 2) * (k + 1))) +
      ofInt (Cbd (M + 2) : Int) * (ofInt (Cbd (M + 2) : Int) *
        invSucc (2 * Cbd (M + 2) * Cbd (M + 2) * (k + 1))))) (.abs (.var 0))) fun v => by
    simp only [RE.ev, trigω]
    unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, Int.natCast_mul]; iring

theorem abs_zero_le_one : Q.Le (Q.abs 0) 1 := by unfold Q.Le; decide
theorem abs_one_le_one : Q.Le (Q.abs 1) 1 := by unfold Q.Le; decide

theorem R.cos_rem {h : R} {M : Nat} (hh : R.Le (R.abs h) (R.ofQ (mq M))) :
    R.Le (R.abs (R.cos h + -(R.ofQ 0 * h + R.ofQ 1)))
      (R.ofQ (ofInt (Cbd (M + 2) : Int)) * R.abs (h * h)) :=
  R.ofSeries_quad (S := cosSeries) abs_zero_le_one (fun K hq => cos_quad hq K) hh

theorem R.sin_rem {h : R} {M : Nat} (hh : R.Le (R.abs h) (R.ofQ (mq M))) :
    R.Le (R.abs (R.sin h + -(R.ofQ 1 * h + R.ofQ 0)))
      (R.ofQ (ofInt (Cbd (M + 2) : Int)) * R.abs (h * h)) :=
  R.ofSeries_quad (S := sinSeries) abs_one_le_one (fun K hq => sin_quad hq K) hh

/-- **`sin' = cos`** at real points of `[−M, M]`, with the modulus `ω k = 2C²(k+1)`. -/
theorem R.sin_hasDerivR (M : Nat) : R.HasDerivOnR R.sin R.cos M (trigω M) := by
  intro k x h hx hh hsm
  have e : R.Eqv (R.sin (x + h) + -R.sin x + -(R.cos x * h))
      (R.sin x * (R.cos h + -(R.ofQ 0 * h + R.ofQ 1)) +
        R.cos x * (R.sin h + -(R.ofQ 1 * h + R.ofQ 0))) :=
    R.eqv_trans (R.add_respects (R.add_respects (R.sin_add x h) (R.eqv_refl _)) (R.eqv_refl _))
      (RE.eqv [R.sin x, R.cos x, R.cos h, R.sin h, h]
        (e1 := .add (.add (.add (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3))) (.neg (.var 0)))
          (.neg (.mul (.var 1) (.var 4))))
        (e2 := .add (.mul (.var 0) (.add (.var 2) (.neg (.add (.mul (.const 0) (.var 4))
            (.const 1)))))
          (.mul (.var 1) (.add (.var 3) (.neg (.add (.mul (.const 1) (.var 4)) (.const 0))))))
        fun v => by
          simp only [RE.ev]
          unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den,
            show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl,
            show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl, Int.natCast_mul]; iring)
  have P1 := R.trig_piece (R.ofSeries_abs_le bdd_sin hx) (R.cos_rem hh) hsm
  have P2 := R.trig_piece (R.ofSeries_abs_le bdd_cos hx) (R.sin_rem hh) hsm
  exact R.le_of_eqv_of_le (R.abs_respects e) (R.le_trans (R.abs_add_le _ _)
    (R.le_trans (R.add_le_add P1 P2) (R.trig_collect h M k)))

theorem R.abs_neg_eqv (y : R) : R.Eqv (R.abs (-y)) (R.abs y) :=
  RE.eqv [y] (e1 := .abs (.neg (.var 0))) (e2 := .abs (.var 0)) fun v => by
    simp only [RE.ev]; exact abs_neg _

/-- **`cos' = −sin`** at real points of `[−M, M]`, with the same modulus. -/
theorem R.cos_hasDerivR (M : Nat) : R.HasDerivOnR R.cos (fun x => -R.sin x) M (trigω M) := by
  intro k x h hx hh hsm
  have e : R.Eqv (R.cos (x + h) + -R.cos x + -(-R.sin x * h))
      (R.cos x * (R.cos h + -(R.ofQ 0 * h + R.ofQ 1)) +
        -(R.sin x * (R.sin h + -(R.ofQ 1 * h + R.ofQ 0)))) :=
    R.eqv_trans (R.add_respects (R.add_respects (R.cos_add x h) (R.eqv_refl _)) (R.eqv_refl _))
      (RE.eqv [R.sin x, R.cos x, R.cos h, R.sin h, h]
        (e1 := .add (.add (.add (.mul (.var 1) (.var 2)) (.neg (.mul (.var 0) (.var 3))))
            (.neg (.var 1)))
          (.neg (.mul (.neg (.var 0)) (.var 4))))
        (e2 := .add (.mul (.var 1) (.add (.var 2) (.neg (.add (.mul (.const 0) (.var 4))
            (.const 1)))))
          (.neg (.mul (.var 0) (.add (.var 3) (.neg (.add (.mul (.const 1) (.var 4))
            (.const 0)))))))
        fun v => by
          simp only [RE.ev]
          unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den,
            show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl,
            show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl, Int.natCast_mul]; iring)
  have P1 := R.trig_piece (R.ofSeries_abs_le bdd_cos hx) (R.cos_rem hh) hsm
  have P2 := R.le_of_eqv_of_le (R.abs_neg_eqv _)
    (R.trig_piece (R.ofSeries_abs_le bdd_sin hx) (R.sin_rem hh) hsm)
  exact R.le_of_eqv_of_le (R.abs_respects e) (R.le_trans (R.abs_add_le _ _)
    (R.le_trans (R.add_le_add P1 P2) (R.trig_collect h M k)))

end TDLean.Constructive
