/-
  TDLean.Constructive.CxWindInt -- **`e^z = 1` forces `z = 2πin`** for an explicit integer `n`
  (`Cx.exp_one_int`): `|e^z| = 1` gives `Re z = 0`; rounding a rational approximation of
  `Im z/2π` gives `n` with `|Im z − 2πn| ≤ π + ε`, and `cos y = 1` on that range forces `y = 0`
  through `sin²(y/2) = 0` and the positivity of `sin` on `[a, π − a]`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxExpLog
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

macro "qrh2" : tactic =>
  `(tactic| (simp only [RE.ev]; unfold Q.Eqv; (try unfold invSucc); simp only [add_num, add_den, neg_num,
    neg_den, mul_num, mul_den, mq, ofInt, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
    show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl,
    show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl]; push_cast; try iring))

/-- **Rounding**: `n = ⌊q + 1/2⌋`. -/
def Q.rnd (q : Q) : Int := (2 * q.num + q.den) / (2 * q.den)

theorem Q.rnd_close (q : Q) : Q.Le (q + -ofInt (Q.rnd q)) (invSucc 1) ∧
    Q.Le (ofInt (Q.rnd q) + -q) (invSucc 1) := by
  have hd := q.den_pos
  have h2 : (0 : Int) < 2 * (q.den : Int) := by omega
  have e := Int.ediv_add_emod (2 * q.num + q.den) (2 * q.den)
  have r0 := Int.emod_nonneg (2 * q.num + q.den) (show (2 * (q.den : Int)) ≠ 0 by omega)
  have r1 := Int.emod_lt_of_pos (2 * q.num + q.den) h2
  unfold Q.rnd
  generalize (2 * q.num + q.den) / (2 * q.den) = n at e ⊢
  generalize (2 * q.num + q.den) % (2 * q.den) = r at e r0 r1
  have e' : 2 * ((q.den : Int) * n) + r = 2 * q.num + q.den := by rw [← e]; iring
  constructor
  · unfold Q.Le ofInt invSucc; simp only [add_num, add_den, neg_num, neg_den]; push_cast
    have : q.num * 1 + -n * q.den = q.num - q.den * n := by iring
    rw [this]; iring_nf; iring_nf at e'; omega
  · unfold Q.Le ofInt invSucc; simp only [add_num, add_den, neg_num, neg_den]; push_cast
    have : n * q.den + -q.num * 1 = q.den * n - q.num := by iring
    rw [this]; iring_nf; iring_nf at e'; omega

namespace Cx

/-- **`s² = 0 ⇒ s = 0`.** -/
theorem R.eqv_zero_of_sq {s : R} (h : R.Le (s * s) (R.ofQ 0)) : R.Eqv s (R.ofQ 0) := by
  have hss : R.Eqv (R.abs s * R.abs s) (s * s) := R.eqv_trans (R.eqv_symm (R.abs_mul_eqv s s))
    (R.abs_of_nonneg (R.mul_self_nonneg s))
  have hk : ∀ k, R.Le (R.abs s) (R.ofQ (invSucc k)) := fun k => R.le_of_not_lt fun hlt => by
    have hle := R.le_of_lt hlt
    have h2 := R.le_trans (rmul_le2 hle hle (R.abs_nonneg _) (R.ofQ_le (invSucc_nonneg k)))
      (R.le_trans (R.le_of_eqv hss) h)
    have h3 : Q.Le (invSucc k * invSucc k) 0 := R.ofQ_le_reflect (R.le_trans (R.le_of_eqv
      (RE.eqv [] (e1 := .const (invSucc k * invSucc k)) (e2 := .mul (.const (invSucc k)) (.const (invSucc k)))
        fun _ => Q.eqv_refl _)) h2)
    unfold Q.Le invSucc at h3; simp only [mul_num, mul_den, show (0 : Q).num = 0 from rfl,
      show (0 : Q).den = 1 from rfl] at h3; omega
  exact R.eqv_zero_of_abs_le (R.le_of_le_add_small (c := 1) fun k => R.le_trans (hk k) (R.le_of_eqv
    (RE.eqv [] (e1 := .const (invSucc k)) (e2 := .add (.const 0) (.const (ofInt ((1 : Nat) : Int) * invSucc k)))
      fun v => by simp only [RE.ev]; unfold Q.Eqv ofInt invSucc; simp only [add_num, add_den, mul_num,
        mul_den, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; first | iring | (push_cast; iring))))

theorem R.le_zero_of_one_add {y : R} (h : R.Le (R.ofQ 1 + y) (R.ofQ 1)) : R.Le y (R.ofQ 0) :=
  R.le_trans (R.le_of_eqv (RE.eqv [y] (e1 := .var 0) (e2 := .add (.add (.const 1) (.var 0)) (.neg (.const 1)))
    fun v => by qringc)) (R.le_trans (R.add_le_add h (R.le_refl _)) (R.le_of_eqv (RE.eqv []
      (e1 := .add (.const 1) (.neg (.const 1))) (e2 := .const 0) fun v => by qr2)))

theorem R.exp_eq_one {x : R} (h : R.Eqv (R.exp x) (R.ofQ 1)) : R.Eqv x (R.ofQ 0) := by
  have hA : R.Le x (R.ofQ 0) := R.le_cases x (fun hx => hx) fun hx =>
    R.le_zero_of_one_add (R.le_trans (R.one_add_le_exp hx) (R.le_of_eqv h))
  have e1 : R.Eqv (R.exp (-x)) (R.ofQ 1) := R.eqv_trans (R.eqv_symm (R.eqv_trans (R.mul_respects h
    (R.eqv_refl _)) (RE.eqv [R.exp (-x)] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0)
      fun v => by qringc))) (R.exp_mul_exp_neg x)
  have hB : R.Le (R.ofQ 0) x := R.le_cases x (fun hx => by
      have hn : R.Le (R.ofQ 0) (-x) := R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0)
        (e2 := .neg (.const 0)) fun v => by qr2)) (R.neg_le_neg hx)
      have := R.le_zero_of_one_add (R.le_trans (R.one_add_le_exp hn) (R.le_of_eqv e1))
      exact R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .neg (.const 0)) fun v => by qr2))
        (R.le_trans (R.neg_le_neg this) (R.le_of_eqv (RE.eqv [x] (e1 := .neg (.neg (.var 0)))
          (e2 := .var 0) fun v => by qring)))) fun hx => hx
  exact R.le_antisymm hA hB

theorem R.eq_one_of_sq {E : R} (h0 : R.Le (R.ofQ 0) E) (h : R.Eqv (E * E) (R.ofQ 1)) : R.Eqv E (R.ofQ 1) := by
  have hp : R.Le (R.ofQ 1) (E + R.ofQ 1) := R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 1)
    (e2 := .add (.const 0) (.const 1)) fun v => by qr2)) (R.add_le_add h0 (R.le_refl _))
  have hp0 : R.Le (R.ofQ 0) (E + R.ofQ 1) := R.le_trans (R.ofQ_le (by unfold Q.Le; decide)) hp
  have hz : R.Eqv ((E + -R.ofQ 1) * (E + R.ofQ 1)) (R.ofQ 0) :=
    R.eqv_trans (RE.eqv [E] (e1 := .mul (.add (.var 0) (.neg (.const 1))) (.add (.var 0) (.const 1)))
      (e2 := .add (.mul (.var 0) (.var 0)) (.neg (.const 1))) fun v => by qringc)
      (R.eqv_trans (R.add_respects h (R.eqv_refl _)) (RE.eqv [] (e1 := .add (.const 1) (.neg (.const 1)))
        (e2 := .const 0) fun v => by qr2))
  have hle : R.Le (R.abs (E + -R.ofQ 1)) (R.ofQ 0) :=
    R.le_trans (R.le_of_eqv (RE.eqv [R.abs (E + -R.ofQ 1)] (e1 := .var 0) (e2 := .mul (.var 0) (.const 1))
      fun v => by qringc)) (R.le_trans (R.mul_le_mul_left' (R.abs_nonneg _) hp) (R.le_of_eqv
        (R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.eqv_symm (R.abs_of_nonneg hp0)))
          (R.eqv_trans (R.eqv_symm (R.abs_mul_eqv _ _)) (R.eqv_trans (R.abs_respects hz) R.abs_zero_eqv)))))
  have := R.eqv_zero_of_abs_le hle
  exact R.eqv_trans (RE.eqv [E] (e1 := .var 0) (e2 := .add (.add (.var 0) (.neg (.const 1))) (.const 1))
    fun v => by qringc) (R.eqv_trans (R.add_respects this (R.eqv_refl _)) (RE.eqv []
      (e1 := .add (.const 0) (.const 1)) (e2 := .const 1) fun v => by qr2))

/-- **`e^w = 1` gives `Re w = 0`, `cos(Im w) = 1`, `sin(Im w) = 0`.** -/
theorem exp_one_parts {w : Cx} (h : Eqv (exp w) (ofR (R.ofQ 1))) :
    R.Eqv w.re (R.ofQ 0) ∧ R.Eqv (R.cos w.im) (R.ofQ 1) ∧ R.Eqv (R.sin w.im) (R.ofQ 0) := by
  have h1 : R.Eqv (R.exp w.re * R.cos w.im) (R.ofQ 1) := h.1
  have h2 : R.Eqv (R.exp w.re * R.sin w.im) (R.ofQ 0) := h.2
  have py := R.pyth w.im
  have hE0 := R.exp_nonneg w.re
  have hEE : R.Eqv (R.exp w.re * R.exp w.re) (R.ofQ 1) := by
    refine R.eqv_trans (RE.eqv [R.exp w.re] (e1 := .mul (.var 0) (.var 0))
      (e2 := .mul (.mul (.var 0) (.var 0)) (.const 1)) fun v => by qringc) ?_
    refine R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.eqv_symm py)) ?_
    refine R.eqv_trans (RE.eqv [R.exp w.re, R.sin w.im, R.cos w.im]
      (e1 := .mul (.mul (.var 0) (.var 0)) (.add (.mul (.var 1) (.var 1)) (.mul (.var 2) (.var 2))))
      (e2 := .add (.mul (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1)))
        (.mul (.mul (.var 0) (.var 2)) (.mul (.var 0) (.var 2)))) fun v => by qring) ?_
    refine R.eqv_trans (R.add_respects (R.mul_respects h2 h2) (R.mul_respects h1 h1)) ?_
    exact RE.eqv [] (e1 := .add (.mul (.const 0) (.const 0)) (.mul (.const 1) (.const 1)))
      (e2 := .const 1) fun v => by qr2
  have hE1 := R.eq_one_of_sq hE0 hEE
  refine ⟨R.exp_eq_one hE1, ?_, ?_⟩
  · exact R.eqv_trans (RE.eqv [R.cos w.im] (e1 := .var 0) (e2 := .mul (.const 1) (.var 0))
      fun v => by qringc) (R.eqv_trans (R.mul_respects (R.eqv_symm hE1) (R.eqv_refl _)) h1)
  · exact R.eqv_trans (RE.eqv [R.sin w.im] (e1 := .var 0) (e2 := .mul (.const 1) (.var 0))
      fun v => by qringc) (R.eqv_trans (R.mul_respects (R.eqv_symm hE1) (R.eqv_refl _)) h2)

/-- `|u| ≤ π/2 + 1/8`, `sin u = 0` give `u ≤ a` for `0 ≤ a ≤ 1/2`. -/
theorem R.le_of_sin_zero {u : R} (hs : R.Eqv (R.sin u) (R.ofQ 0))
    (hu : R.Le u (R.pi * R.ofQ (invSucc 1) + R.ofQ (invSucc 7))) {a : Q} (ha0 : Q.Lt 0 a) (ha : Q.Le a qhalf) :
    R.Le u (R.ofQ a) := R.le_of_not_lt fun hlt => by
  have hpi : R.Le u (R.pi + -R.ofQ a) := by
    refine R.le_trans hu ?_
    have h2 := R.two_le_pi
    have hq : Q.Le (invSucc 7 + a) 1 := Q.le_trans (Q.add_le_add (Q.le_refl _) ha) (by unfold Q.Le qhalf invSucc; decide)
    refine R.le_trans (R.le_of_eqv (RE.eqv [R.pi] (e1 := .add (.mul (.var 0) (.const (invSucc 1))) (.const (invSucc 7)))
      (e2 := .add (.add (.var 0) (.neg (.const a))) (.add (.add (.const (invSucc 7)) (.const a))
        (.neg (.mul (.var 0) (.const (invSucc 1)))))) fun v => by qrh2)) ?_
    refine R.le_trans (R.add_le_add (R.le_refl _) (R.le_trans (R.add_le_add (R.ofQ_le hq)
      (R.neg_le_neg (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 1) (e2 := .mul (.const 2) (.const (invSucc 1)))
        fun v => by qrh2)) (R.mul_le_mul_nonneg h2 (R.ofQ_le (invSucc_nonneg 1)))))) (R.le_of_eqv
          (RE.eqv [] (e1 := .add (.const 1) (.neg (.const 1))) (e2 := .const 0) fun v => by qr2))))
      (R.le_of_eqv (RE.eqv [R.pi + -R.ofQ a] (e1 := .add (.var 0) (.const 0)) (e2 := .var 0) fun v => by qringc))
  have hge := R.sin_ge_mid (Q.le_of_lt ha0) ha (R.le_of_lt hlt) hpi
  have hq := R.ofQ_le_reflect (R.le_trans hge (R.le_of_eqv hs))
  unfold Q.Lt at ha0; unfold Q.Le qhalf at hq
  simp only [mul_num, mul_den, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl] at ha0 hq
  omega

theorem R.cos_one_zero {y : R} (hc : R.Eqv (R.cos y) (R.ofQ 1))
    (hy : R.Le (R.abs y) (R.pi + R.ofQ (invSucc 3))) : R.Eqv y (R.ofQ 0) := by
  have huu := half_add y
  generalize hU : R.ofQ (invSucc 1) * y = u at huu
  have c2 := R.cos_two_sin u
  have e : R.Eqv (R.ofQ 1) (R.ofQ 1 + -(R.ofQ 2 * (R.sin u * R.sin u))) :=
    R.eqv_trans (R.eqv_symm hc) (R.eqv_trans (R.cos_respects (R.eqv_symm huu)) c2)
  have e2 : R.Eqv (R.ofQ 2 * (R.sin u * R.sin u)) (R.ofQ 0) :=
    R.eqv_trans (RE.eqv [R.ofQ 2 * (R.sin u * R.sin u)] (e1 := .var 0)
      (e2 := .add (.const 1) (.neg (.add (.const 1) (.neg (.var 0))))) fun v => by qringc)
      (R.eqv_trans (R.add_respects (R.eqv_refl _) (R.neg_respects (R.eqv_symm e)))
        (RE.eqv [] (e1 := .add (.const 1) (.neg (.const 1))) (e2 := .const 0) fun v => by qr2))
  have hs : R.Eqv (R.sin u) (R.ofQ 0) := R.eqv_zero_of_sq (R.le_of_eqv (R.eqv_trans
    (RE.eqv [R.sin u] (e1 := .mul (.var 0) (.var 0)) (e2 := .mul (.const (invSucc 1))
      (.mul (.const 2) (.mul (.var 0) (.var 0)))) fun v => by qrh2)
    (R.eqv_trans (R.mul_respects (R.eqv_refl _) e2) (RE.eqv [] (e1 := .mul (.const (invSucc 1)) (.const 0))
      (e2 := .const 0) fun v => by qrh2))))
  have hsn : R.Eqv (R.sin (-u)) (R.ofQ 0) := R.eqv_trans (R.sin_neg u) (R.eqv_trans (R.neg_respects hs)
    (RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun v => by qr2))
  -- `|u| ≤ π/2 + 1/8`
  have hau : R.Le (R.abs u) (R.pi * R.ofQ (invSucc 1) + R.ofQ (invSucc 7)) := by
    rw [← hU]
    refine R.le_trans (R.le_of_eqv (R.abs_mul_eqv _ _)) (R.le_trans (R.le_of_eqv (R.mul_respects
      (R.abs_of_nonneg (R.ofQ_le (invSucc_nonneg 1))) (R.eqv_refl _))) (R.le_trans
        (R.mul_le_mul_ofQ (invSucc_nonneg 1) hy) (R.le_of_eqv (RE.eqv [R.pi]
          (e1 := .mul (.const (invSucc 1)) (.add (.var 0) (.const (invSucc 3))))
          (e2 := .add (.mul (.var 0) (.const (invSucc 1))) (.const (invSucc 7))) fun v => by qrh2))))
  have hk : ∀ k, R.Le (R.abs u) (R.ofQ (invSucc (k + 1))) := fun k => by
    have ha0 : Q.Lt 0 (invSucc (k + 1)) := by
      unfold Q.Lt invSucc
      simp only [show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]
      omega
    have ha : Q.Le (invSucc (k + 1)) qhalf := by
      unfold Q.Le invSucc qhalf
      push_cast
      omega
    refine R.abs_le_of_both (R.le_of_sin_zero hs (R.le_trans (R.le_abs_self' _) hau) ha0 ha)
      (R.le_of_sin_zero hsn (R.le_trans (R.le_trans (R.le_abs_self' _) (R.le_of_eqv (R.abs_neg_eqv _))) hau) ha0 ha)
  have hu0 : R.Eqv u (R.ofQ 0) := R.eqv_zero_of_abs_le (R.le_of_le_add_small (c := 1) fun k =>
    R.le_trans (hk k) (R.le_trans (R.ofQ_le (invSucc_anti (Nat.le_succ k))) (R.le_of_eqv (RE.eqv []
      (e1 := .const (invSucc k)) (e2 := .add (.const 0) (.const (ofInt ((1 : Nat) : Int) * invSucc k)))
        fun v => by simp only [RE.ev]; unfold Q.Eqv ofInt invSucc; simp only [add_num, add_den, mul_num,
          mul_den, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; first | iring | (push_cast; iring)))))
  exact R.eqv_trans (R.eqv_symm huu) (R.eqv_trans (R.add_respects hu0 hu0) (RE.eqv []
    (e1 := .add (.const 0) (.const 0)) (e2 := .const 0) fun v => by qr2))

theorem ee_int (n : Int) : Eqv (exp (c2pi * ofR (R.ofQ (ofInt n)))) (ofR (R.ofQ 1)) := by
  cases n with
  | ofNat m => exact ee_nat m
  | negSucc m =>
    refine eqv_trans (ee_respects ?_) (ee_negnat (m + 1))
    exact RE.eqv [] (e1 := .const (ofInt (Int.negSucc m))) (e2 := .neg (.const (mq (m + 1)))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [neg_num, neg_den]; push_cast
      rw [Int.negSucc_eq] <;> (try push_cast) <;> (try iring)

theorem exp_neg_one {X : Cx} (h : Eqv (exp X) (ofR (R.ofQ 1))) : Eqv (exp (-X)) (ofR (R.ofQ 1)) :=
  eqv_trans (eqv_symm (mul_one_eqv _)) (eqv_trans (mul_respects (eqv_refl _) (eqv_symm h))
    (eqv_trans (mul_comm' _ _) (exp_mul_exp_neg' X)))

/-- **`e^z = 1` gives `z = 2πin`** for an explicit integer `n` (the rounding of `Im z/2π`). -/
theorem exp_one_int {z : Cx} (h : Eqv (exp z) (ofR (R.ofQ 1))) :
    ∃ n : Int, Eqv z (c2pi * ofR (R.ofQ (ofInt n))) := by
  have hpi := R.mul_inv R.pi R.piPB
  generalize R.inv R.pi R.piPB = pinv at hpi
  have ht := R.abs_sub_seq (R.ofQ (invSucc 1) * (z.im * pinv)) 31
  generalize (R.ofQ (invSucc 1) * (z.im * pinv)).seq 31 = q at ht
  refine ⟨Q.rnd q, ?_⟩
  have hr := Q.rnd_close q
  generalize Q.rnd q = n at hr ⊢
  have hX := ee_int n
  generalize hXd : c2pi * ofR (R.ofQ (ofInt n)) = X at hX ⊢
  have hw : Eqv (exp (z + -X)) (ofR (R.ofQ 1)) :=
    eqv_trans (exp_add _ _) (eqv_trans (mul_respects h (exp_neg_one hX)) (one_mul_eqv' _))
  obtain ⟨hre, hcos, -⟩ := exp_one_parts hw
  -- `Im(z − X) = 2π(t − n)` with `|t − n| ≤ 1/32 + 1/2`
  have him : R.Eqv (z + -X).im (R.ofQ 2 * R.pi * (R.ofQ (invSucc 1) * (z.im * pinv) + -R.ofQ (ofInt n))) := by
    rw [← hXd]
    show R.Eqv (z.im + -(R.ofQ 0 * R.ofQ 0 + R.ofQ 2 * R.pi * R.ofQ (ofInt n))) _
    refine R.eqv_trans ?_ (R.eqv_symm (RE.eqv [R.pi, z.im, pinv, R.ofQ (ofInt n)]
      (e1 := .mul (.mul (.const 2) (.var 0)) (.add (.mul (.const (invSucc 1)) (.mul (.var 1) (.var 2))) (.neg (.var 3))))
      (e2 := .add (.mul (.var 1) (.mul (.var 0) (.var 2))) (.neg (.mul (.mul (.const 2) (.var 0)) (.var 3))))
      fun v => by qrh2))
    refine R.eqv_trans (RE.eqv [z.im, R.pi, R.ofQ (ofInt n)] (e1 := .add (.var 0) (.neg (.add (.mul (.const 0) (.const 0))
      (.mul (.mul (.const 2) (.var 1)) (.var 2))))) (e2 := .add (.mul (.var 0) (.const 1)) (.neg (.mul (.mul (.const 2)
        (.var 1)) (.var 2)))) fun v => by qrh2) (R.add_respects (R.mul_respects (R.eqv_refl _) (R.eqv_symm hpi))
          (R.eqv_refl _))
  have hd : R.Le (R.abs (R.ofQ (invSucc 1) * (z.im * pinv) + -R.ofQ (ofInt n))) (R.ofQ (invSucc 31 + invSucc 1)) := by
    refine R.le_trans (R.le_of_eqv (R.abs_respects (RE.eqv [R.ofQ (invSucc 1) * (z.im * pinv), R.ofQ q, R.ofQ (ofInt n)]
      (e1 := .add (.var 0) (.neg (.var 2))) (e2 := .add (.add (.var 0) (.neg (.var 1))) (.add (.var 1) (.neg (.var 2))))
      fun v => by qring))) (R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add ht
        (R.abs_le_of_both (R.le_trans (R.le_of_eqv (R.eqv_symm (ofQ_sub _ _))) (R.ofQ_le hr.1))
          (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .neg (.add (.const q) (.neg (.const (ofInt n)))))
            (e2 := .const (ofInt n + -q)) fun v => by qring)) (R.ofQ_le hr.2)))) (R.le_of_eqv (R.eqv_symm (ofQ_add' _ _)))))
  have hb : R.Le (R.abs (z + -X).im) (R.pi + R.ofQ (invSucc 3)) := by
    refine R.le_trans (R.le_of_eqv (R.abs_respects him)) (R.le_trans (R.le_of_eqv (R.abs_mul_eqv _ _))
      (R.le_trans (R.mul_le_mul_nonneg (R.le_of_eqv (R.abs_of_nonneg (R.mul_nonneg (R.ofQ_le (by unfold Q.Le; decide))
        (R.le_trans (R.ofQ_le (by unfold Q.Le; decide)) R.two_le_pi)))) (R.abs_nonneg _)) (R.le_trans
          (R.mul_le_mul_left' (R.mul_nonneg (R.ofQ_le (by unfold Q.Le; decide)) (R.le_trans (R.ofQ_le
            (by unfold Q.Le; decide)) R.two_le_pi)) hd) ?_)))
    -- `2π(1/32 + 1/2) = π + π/16 ≤ π + 1/4`
    refine R.le_trans (R.le_of_eqv (RE.eqv [R.pi] (e1 := .mul (.mul (.const 2) (.var 0)) (.const (invSucc 31 + invSucc 1)))
      (e2 := .add (.var 0) (.mul (.var 0) (.const (invSucc 15)))) fun v => by qrh2)) (R.add_le_add (R.le_refl _)
        (R.le_trans (R.mul_le_mul_nonneg R.pi_le_four (R.ofQ_le (invSucc_nonneg 15))) (R.le_of_eqv (RE.eqv []
          (e1 := .mul (.const 4) (.const (invSucc 15))) (e2 := .const (invSucc 3)) fun v => by
            simp only [RE.ev]; unfold Q.Eqv invSucc; simp only [mul_num, mul_den,
              show (4 : Q).num = 4 from rfl, show (4 : Q).den = 1 from rfl] <;> (try push_cast) <;> (try iring)))))
  have hy0 := R.cos_one_zero hcos hb
  exact eqv_of_sub_zero ⟨hre, hy0⟩

end Cx

end TDLean.Constructive
