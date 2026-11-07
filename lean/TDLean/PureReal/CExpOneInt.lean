/-
  TDLean.PureReal.CExpOneInt -- **H151: `e^z = 1` gives `z = 2πin` for an explicit integer `n`, with no axioms at
  all** (the parts of `TDLean.Constructive.CxWindInt` the height-308 chain uses for the integrality of winding
  numbers).

  * **Rounding without division** (`Q.rnd`): the constructive rounding `(2 num + den)/(2 den)` needs the `Int`
    division lemmas, which depend on `propext`. Here `Q.rsrch` searches upwards from `0` for the first `m` with
    `q + B ≤ m + 1/2` (`B = Q.ceilQ q ≥ |q|`, fuel `2B + 1`), and `Q.rnd q = m − B` as an integer of the tower
    (a pair of naturals). `Q.rsrch_spec` is an induction on the fuel; **`|q − rnd q| ≤ 1/2`** (`Q.rnd_close`).
  * `e^{2πi m} = 1` for naturals (`C.ee_nat`) and for `m − B` (`C.ee_sub`), with `e^{−w} = 1` from `e^w = 1`
    (`C.exp_neg_one`).
  * **`C.exp_one_int`**: `e^z = 1` gives `z = 2πi · rnd(Im z/2π)`: with `X = 2πi n`, `e^{z − X} = 1`, so
    `Re(z − X) = 0`, `cos Im(z − X) = 1`, and `|Im(z − X)| ≤ 2π(1/32 + 1/2) ≤ π + 1/4` forces `Im(z − X) = 0`
    (`C.R.cos_one_zero`).

  Guards: `TDLean/Audit/PureRealWave191.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CRectCIF308
import TDLean.PureReal.CWindInt
import TDLean.PureReal.EMAlg
import TDLean.PureReal.CMellin
import TDLean.PureReal.CLogC
import TDLean.PureReal.CTaylor

set_option Elab.async false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

/-! ### Rounding by search -/

/-- The first `m` (from `m₀`, within the fuel) with `q ≤ m + 1/2`. -/
def Q.rsrch (q : Q) : Nat → Nat → Nat
  | m, 0 => m
  | m, f + 1 => if Q.Le q (qn m + invSucc 1) then m else Q.rsrch q (m + 1) f

theorem rs_alg (m : Nat) : Q.Eqv (qn m + invSucc 1) (qn (m + 1) + -invSucc 1) := by pring

theorem Q.rsrch_spec (q : Q) : ∀ (f m : Nat), Q.Le (qn m + -invSucc 1) q → Q.Le q (qn (m + f) + invSucc 1) →
    Q.Le (qn (Q.rsrch q m f) + -invSucc 1) q ∧ Q.Le q (qn (Q.rsrch q m f) + invSucc 1)
  | 0, _, h1, h2 => ⟨h1, h2⟩
  | f + 1, m, h1, h2 => by
    unfold Q.rsrch
    cases Q.decLe q (qn m + invSucc 1) with
    | isTrue h => rw [if_pos h]; exact ⟨h1, h⟩
    | isFalse h =>
      rw [if_neg h]
      have hl : Q.Le (qn (m + 1) + -invSucc 1) q :=
        Q.le_of_eqv_of_le (rs_alg m) (Q.le_of_lt (Q.lt_of_not_le h))
      exact Q.rsrch_spec q f (m + 1) hl (by rw [Nat.succ_add]; exact h2)

/-- **The rounding of `q`**, an integer of the tower: `m − B`. -/
def Q.rnd (q : Q) : Z :=
  Z.ofNat (Q.rsrch (q + qn (Q.ceilQ q)) 0 (2 * Q.ceilQ q + 1)) + -Z.ofNat (Q.ceilQ q)

theorem Q.rnd_ofZ (q : Q) : Q.Eqv (Q.ofZ (Q.rnd q))
    (qn (Q.rsrch (q + qn (Q.ceilQ q)) 0 (2 * Q.ceilQ q + 1)) + -qn (Q.ceilQ q)) :=
  Q.eqv_symm' (Q.ofZ_add _ _)

theorem rn_alg0 (B : Q) : Q.Eqv 0 (-B + B) := by pring
theorem rn_alg3 (B : Nat) : Q.Eqv (qn B + qn B) ((qn B + qn B) + 0) := by pring
theorem rn_alg3' (B : Nat) : Q.Eqv ((qn B + qn B) + (qn 1 + invSucc 1)) (qn (0 + (2 * B + 1)) + invSucc 1) := by pring
theorem rn_alg4 (q B r : Q) : Q.Eqv ((q + B) + -r) (q + -(r + -B)) := by pring
theorem rn_alg5 (r : Q) : Q.Eqv ((r + invSucc 1) + -r) (invSucc 1) := by pring
theorem rn_alg6 (q B r : Q) : Q.Eqv ((r + -invSucc 1) + (invSucc 1 + -q + -B)) ((r + -B) + -q) := by pring
theorem rn_alg7 (q B : Q) : Q.Eqv ((q + B) + (invSucc 1 + -q + -B)) (invSucc 1) := by pring
theorem rn_alg8 (q : Q) : Q.Eqv (-(-q)) q := by pring

theorem Q.neg_le_of_abs {q : Q} {c : Q} (h : Q.Le (Q.abs q) c) : Q.Le (-c) q :=
  Q.le_trans (Q.neg_le_neg' (Q.le_trans (Q.le_trans (Q.le_abs_self (-q)) (Q.le_of_eqv (Q.abs_neg q))) h))
    (Q.le_of_eqv (rn_alg8 q))

/-- **`|q − rnd q| ≤ 1/2`.** -/
theorem Q.rnd_close (q : Q) : Q.Le (q + -Q.ofZ (Q.rnd q)) (invSucc 1) ∧
    Q.Le (Q.ofZ (Q.rnd q) + -q) (invSucc 1) := by
  have e0 := Q.rnd_ofZ q
  have hB := Q.abs_le_ceil q
  generalize Q.ceilQ q = B at hB e0
  have h0 : Q.Le (qn 0 + -invSucc 1) (q + qn B) :=
    Q.le_trans (by decide : Q.Le (qn 0 + -invSucc 1) 0) (Q.le_trans (Q.le_of_eqv (rn_alg0 (qn B)))
      (Q.add_le_add (Q.neg_le_of_abs hB) (Q.le_refl (qn B))))
  have h2 : Q.Le (q + qn B) (qn (0 + (2 * B + 1)) + invSucc 1) :=
    Q.le_trans (Q.add_le_add (Q.le_trans (Q.le_abs_self q) hB) (Q.le_refl (qn B)))
      (Q.le_of_le_of_eqv (Q.le_trans (Q.le_of_eqv (rn_alg3 B)) (Q.add_le_add (Q.le_refl _)
        (by decide : Q.Le 0 (qn 1 + invSucc 1)))) (rn_alg3' B))
  have s := Q.rsrch_spec (q + qn B) (2 * B + 1) 0 h0 h2
  generalize Q.rsrch (q + qn B) 0 (2 * B + 1) = r at s e0
  refine ⟨Q.le_of_eqv_of_le (Q.eqv_trans' (rn_alg4 q (qn B) (qn r))
      (Q.add_respects (Q.eqv_refl' q) (Q.neg_respects (Q.eqv_symm' e0))))
      (Q.le_of_le_of_eqv (Q.add_le_add s.2 (Q.le_refl _)) (rn_alg5 _)), ?_⟩
  exact Q.le_of_eqv_of_le (Q.eqv_trans' (rn_alg6 q (qn B) (qn r))
      (Q.add_respects (Q.eqv_symm' e0) (Q.eqv_refl' _)))
      (Q.le_of_le_of_eqv (Q.add_le_add s.1 (Q.le_refl _)) (rn_alg7 _ _))

namespace C

/-! ### `e^{2πin} = 1` -/

theorem eem_re (t : R) : R.Eqv (c2pi * ofR t).re (R.ofQ 0) :=
  RE.eqvQ [R.twoPi, t] (e1 := .add (.mul (.const 0) (.var 1)) (.neg (.mul (.var 0) (.const 0)))) (e2 := .const 0)
    (by decide +kernel)

theorem one_of_mul_one {A B : C} (hB : Eqv B (ofR (R.ofQ 1))) (h : Eqv (B * A) (ofR (R.ofQ 1))) :
    Eqv A (ofR (R.ofQ 1)) :=
  eqv_trans (eqv_symm (one_mul_eqv A)) (eqv_trans (mul_respects (eqv_symm hB) (eqv_refl _)) h)

theorem ofQ_sub_eqv (a b : Nat) :
    R.Eqv (R.ofQ (Q.ofZ (Z.ofNat a + -Z.ofNat b))) (R.ofQ (qn a) + -R.ofQ (qn b)) :=
  R.eqv_trans (R.ofQ_eqv (Q.eqv_symm' (Q.ofZ_add _ _)))
    (RE.eqv [] (e1 := .const (qn a + -qn b)) (e2 := .add (.const (qn a)) (.neg (.const (qn b))))
      fun _ => Q.eqv_refl' _)

/-- `e^{2πi(a − b)} = 1`. -/
theorem ee_sub (a b : Nat) : Eqv (ee (R.ofQ (Q.ofZ (Z.ofNat a + -Z.ofNat b)))) (ofR (R.ofQ 1)) :=
  eqv_trans (ee_respects (ofQ_sub_eqv a b)) (eqv_trans (eqv_symm (ee_add _ _))
    (eqv_trans (mul_respects (ee_nat a) (ee_negnat b)) (one_mul_eqv _)))

theorem exp_neg_one {X : C} (h : Eqv (cexp X) (ofR (R.ofQ 1))) : Eqv (cexp (-X)) (ofR (R.ofQ 1)) :=
  one_of_mul_one h (cexp_mul_neg X)

theorem R.pi_le_four : R.Le R.pi (R.ofQ 4) :=
  R.le_trans (R.add_le_add R.piHalf_le_two R.piHalf_le_two)
    (R.le_of_eqv (RE.eqvQ [] (e1 := .add (.const 2) (.const 2)) (e2 := .const 4) (by decide +kernel)))

theorem eoi_alg (q t : Q) (h : Q.Le (t + -q) (invSucc 1)) : Q.Le (-invSucc 1) (q + -t) :=
  Q.le_trans (Q.neg_le_neg' h) (Q.le_of_eqv (by pring))

/-- **`e^z = 1` gives `z = 2πin`** for an explicit integer `n` (the rounding of `Im z/2π`). -/
theorem exp_one_int {z : C} (h : Eqv (cexp z) (ofR (R.ofQ 1))) :
    ∃ n : Z, Eqv z (c2pi * ofR (R.ofQ (Q.ofZ n))) := by
  have hpi := R.mul_div_cancel R.piPB z.im
  generalize R.inv R.pi R.piPB = pinv at hpi
  have ht := R.abs_sub_seq (R.ofQ (invSucc 1) * (z.im * pinv)) 31
  generalize (R.ofQ (invSucc 1) * (z.im * pinv)).seq 31 = q at ht
  refine ⟨Q.rnd q, ?_⟩
  have hr := Q.rnd_close q
  have hX : Eqv (cexp (c2pi * ofR (R.ofQ (Q.ofZ (Q.rnd q))))) (ofR (R.ofQ 1)) := ee_sub _ _
  generalize Q.ofZ (Q.rnd q) = tq at hr hX
  generalize hXd : c2pi * ofR (R.ofQ tq) = X at hX ⊢
  have hw : Eqv (cexp (z + -X)) (ofR (R.ofQ 1)) :=
    eqv_trans (cexp_add _ _) (eqv_trans (mul_respects h (exp_neg_one hX)) (one_mul_eqv _))
  obtain ⟨hre, hcos, -⟩ := exp_one_parts hw
  have him : R.Eqv (z + -X).im ((R.pi + R.pi) * (R.ofQ (invSucc 1) * (z.im * pinv) + -R.ofQ tq)) := by
    rw [← hXd]
    show R.Eqv (z.im + -(R.ofQ 0 * R.ofQ 0 + (R.pi + R.pi) * R.ofQ tq)) _
    refine R.eqv_trans (RE.eqvQ [z.im, R.pi, R.ofQ tq]
      (e1 := .add (.var 0) (.neg (.add (.mul (.const 0) (.const 0)) (.mul (.add (.var 1) (.var 1)) (.var 2)))))
      (e2 := .add (.var 0) (.neg (.mul (.add (.var 1) (.var 1)) (.var 2)))) (by decide +kernel)) ?_
    refine R.eqv_trans (R.add_respects (R.eqv_symm hpi) (R.eqv_refl _)) ?_
    exact RE.eqvQ [R.pi, z.im, pinv, R.ofQ tq]
      (e1 := .add (.mul (.var 0) (.mul (.var 1) (.var 2))) (.neg (.mul (.add (.var 0) (.var 0)) (.var 3))))
      (e2 := .mul (.add (.var 0) (.var 0)) (.add (.mul (.const (invSucc 1)) (.mul (.var 1) (.var 2))) (.neg (.var 3))))
      (by decide +kernel)
  have hq : R.Le (R.abs (R.ofQ q + -R.ofQ tq)) (R.ofQ (invSucc 1)) :=
    R.abs_le_of_two (R.le_trans (R.ofQ_le (eoi_alg q tq hr.2)) (R.le_of_eqv (RE.eqv []
      (e1 := .const (q + -tq)) (e2 := .add (.const q) (.neg (.const tq))) fun _ => Q.eqv_refl' _)))
      (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.const q) (.neg (.const tq))) (e2 := .const (q + -tq))
        fun _ => Q.eqv_refl' _)) (R.ofQ_le hr.1))
  have hd : R.Le (R.abs (R.ofQ (invSucc 1) * (z.im * pinv) + -R.ofQ tq)) (R.ofQ (invSucc 31) + R.ofQ (invSucc 1)) :=
    R.le_trans (R.le_of_eqv (R.abs_respects (RE.eqvQ [R.ofQ (invSucc 1) * (z.im * pinv), R.ofQ q, R.ofQ tq]
      (e1 := .add (.var 0) (.neg (.var 2))) (e2 := .add (.add (.var 0) (.neg (.var 1))) (.add (.var 1) (.neg (.var 2))))
      (by decide +kernel)))) (R.le_trans (R.abs_add_le _ _) (R.add_le_add ht hq))
  have hpp : R.Le (R.ofQ 0) (R.pi + R.pi) := two_pi_nonneg
  have hb : R.Le (R.abs (z + -X).im) (R.pi + R.ofQ (invSucc 3)) := by
    refine R.le_trans (R.le_of_eqv (R.eqv_trans (R.abs_respects him) (R.abs_mul_eqv _ _))) ?_
    refine R.le_trans (R.le_of_eqv (R.mul_respects (R.abs_of_nonneg' hpp) (R.eqv_refl _))) ?_
    refine R.le_trans (R.mul_le_mul_left' hpp hd) ?_
    refine R.le_trans (R.le_of_eqv (RE.eqvQ [R.pi]
      (e1 := .mul (.add (.var 0) (.var 0)) (.add (.const (invSucc 31)) (.const (invSucc 1))))
      (e2 := .add (.var 0) (.mul (.var 0) (.const (invSucc 15)))) (by decide +kernel))) ?_
    refine R.add_le_add (R.le_refl _) (R.le_trans (rmul_le2 R.pi_le_four (R.le_refl (R.ofQ (invSucc 15))) (R.ofQ_le (by decide)) (R.ofQ_le (Q.invSucc_nonneg 15))) ?_)
    exact R.le_of_eqv (RE.eqvQ [] (e1 := .mul (.const 4) (.const (invSucc 15))) (e2 := .const (invSucc 3))
      (by decide +kernel))
  have hy0 := R.cos_one_zero hcos hb
  exact eqv_of_sub_zeroW ⟨hre, hy0⟩

end C

end TDLean.PureReal
