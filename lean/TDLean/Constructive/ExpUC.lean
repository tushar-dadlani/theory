/-
  TDLean.Constructive.ExpUC -- `exp` is Lipschitz, hence uniformly continuous and bounded, at
  real points; so the integral machinery applies to it.

  * **`R.exp_lip`**: `|exp x − exp y| ≤ C |x − y|` on `|x|, |y| ≤ M`, `C = Cbd (M + 2)`: the
    rational Lipschitz bound `tay_lip` at a common degree, transferred by `≤` from eventual
    closeness;
  * **`R.exp_ucOn`** (modulus `C(k+1)`) and **`R.exp_bounded`** (by `C`);
  * the constructed integral of `exp` is `exp b − exp a` (`R.integral_exp_eq`), and
    `x ↦ ∫ₐˣ exp` has derivative `exp` at real points (`R.ftc_exp`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.FTCReal
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

theorem lip_combine {L1 T X : Q} {C m : Nat}
    (h1 : Le L1 (invSucc m + (T + invSucc m)))
    (h2 : Le T (ofInt (C : Int) * (X + ((invSucc m + invSucc m) + (invSucc m + invSucc m))))) :
    Le L1 (ofInt (C : Int) * X + ofInt ((2 + 4 * C : Nat) : Int) * invSucc m) := by
  refine Q.le_trans h1 (Q.le_trans (Q.add_le_add (Q.le_refl _) (Q.add_le_add h2 (Q.le_refl _)))
    (Q.le_of_eqv ?_))
  unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, ofInt, invSucc, Int.natCast_mul]
  first | iring | (push_cast; iring)

/-- **`exp` is Lipschitz** on `[−M, M]`: `|exp x − exp y| ≤ C |x − y|`, `C = Cbd (M + 2)`. -/
theorem R.exp_lip {x y : R} {M : Nat} (hx : R.Le (R.abs x) (R.ofQ (mq M)))
    (hy : R.Le (R.abs y) (R.ofQ (mq M))) :
    R.Le (R.abs (R.exp x + -R.exp y)) (R.ofQ (mq (Cbd (M + 2))) * R.abs (x + -y)) :=
  R.le_of_eventually _ _ (fun j => (2 + 4 * Cbd (M + 2)) * (j + 1)) fun j m hm => by
    dsimp only at hm
    change Q.Le (Q.abs (tay (x.seq (expIdx (R.bound x) (2 * m + 1))) (deg (R.bound x) (2 * m + 1)) +
      -tay (y.seq (expIdx (R.bound y) (2 * m + 1))) (deg (R.bound y) (2 * m + 1))))
      ((R.ofQ (mq (Cbd (M + 2))) * R.abs (x + -y)).seq m + invSucc j)
    rw [R.mul_seq]
    have hr := le_pidx (R.ofQ (mq (Cbd (M + 2)))) (R.abs (x + -y)) m
    generalize pidx (R.ofQ (mq (Cbd (M + 2)))) (R.abs (x + -y)) m = r at hr ⊢
    change Q.Le _ (mq (Cbd (M + 2)) * Q.abs (x.seq (2 * r + 1) + -y.seq (2 * r + 1)) + invSucc j)
    have hp1 := le_expIdx (R.bound x) (2 * m + 1)
    have hp2 := le_expIdx (R.bound y) (2 * m + 1)
    have k1 : deg (R.bound x) (2 * m + 1) ≤
        deg (R.bound x) (2 * m + 1) + deg (R.bound y) (2 * m + 1) := Nat.le_add_right _ _
    have k2 : deg (R.bound y) (2 * m + 1) ≤
        deg (R.bound x) (2 * m + 1) + deg (R.bound y) (2 * m + 1) := Nat.le_add_left _ _
    have hs : m ≤ 2 * (2 * m + 1) + 1 := by omega
    have t1 := Q.le_trans (Q.le_trans (Q.le_of_eqv_of_le (Q.abs_sub_comm' _ _)
      (tay_close (R.bound_spec x (expIdx (R.bound x) (2 * m + 1))) (le_deg _ _) k1))
      (tm_deg_le _ _)) (invSucc_anti hs)
    have t2 := Q.le_trans (Q.le_trans
      (tay_close (R.bound_spec y (expIdx (R.bound y) (2 * m + 1))) (le_deg _ _) k2)
      (tm_deg_le _ _)) (invSucc_anti hs)
    have lip := tay_lip (read_le hx (expIdx (R.bound x) (2 * m + 1)))
      (read_le hy (expIdx (R.bound y) (2 * m + 1)))
      (deg (R.bound x) (2 * m + 1) + deg (R.bound y) (2 * m + 1))
    have rg : ∀ (z : R) {p q : Nat}, m ≤ p → m ≤ q →
        Q.Le (Q.abs (z.seq p - z.seq q)) (invSucc m + invSucc m) := fun z p q hp hq =>
      Q.le_trans (z.reg p q) (Q.add_le_add (invSucc_anti hp) (invSucc_anti hq))
    have hd : Q.Le (Q.abs (x.seq (expIdx (R.bound x) (2 * m + 1)) -
        y.seq (expIdx (R.bound y) (2 * m + 1))))
        (Q.abs (x.seq (2 * r + 1) + -y.seq (2 * r + 1)) +
          ((invSucc m + invSucc m) + (invSucc m + invSucc m))) :=
      Q.le_of_eqv_of_le (Q.eqv_symm (Q.abs_respects (sub_split3 _ (x.seq (2 * r + 1))
        (y.seq (2 * r + 1)) _))) (Q.le_trans (Q.abs_add_le _ _) (Q.le_trans (Q.add_le_add
          (rg x (by omega) (by omega)) (Q.le_trans (Q.abs_add_le _ _) (Q.add_le_add
            (Q.le_refl _) (rg y (by omega) (by omega))))) (Q.le_of_eqv (split3_rearr _ _ _))))
    have s2 := Q.le_trans lip (Q.mul_le_mul_left' (ofInt_nonneg _) hd)
    have s1 := Q.le_of_eqv_of_le (Q.eqv_symm (Q.abs_respects (sub_split3
        (tay (x.seq (expIdx (R.bound x) (2 * m + 1))) (deg (R.bound x) (2 * m + 1)))
        (tay (x.seq (expIdx (R.bound x) (2 * m + 1)))
          (deg (R.bound x) (2 * m + 1) + deg (R.bound y) (2 * m + 1)))
        (tay (y.seq (expIdx (R.bound y) (2 * m + 1)))
          (deg (R.bound x) (2 * m + 1) + deg (R.bound y) (2 * m + 1)))
        (tay (y.seq (expIdx (R.bound y) (2 * m + 1))) (deg (R.bound y) (2 * m + 1))))))
      (Q.le_trans (Q.abs_add_le _ _) (Q.add_le_add t1 (Q.le_trans (Q.abs_add_le _ _)
        (Q.add_le_add (Q.le_refl _) t2))))
    exact Q.le_trans (lip_combine s1 s2) (Q.add_le_add (Q.le_refl _)
      (ofInt_mul_invSucc_le (Nat.le_trans hm (Nat.le_succ m))))

/-- **`exp` is uniformly continuous** on `[−M, M]`, with modulus `C(k+1)`. -/
theorem R.exp_ucOn (M : Nat) : R.UCOn R.exp M (fun k => Cbd (M + 2) * (k + 1)) := by
  intro k x y hx hy hxy
  refine R.le_trans (R.exp_lip hx hy) (R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _) hxy) ?_)
  refine R.le_of_eqv_of_le (RE.eqv [] (e1 := .mul (.const (mq (Cbd (M + 2))))
    (.const (invSucc (Cbd (M + 2) * (k + 1)))))
    (e2 := .const (mq (Cbd (M + 2)) * invSucc (Cbd (M + 2) * (k + 1)))) fun _ => Q.eqv_refl _)
    (R.ofQ_le (ofInt_mul_invSucc_le (Nat.le_succ _)))

/-- **`exp` is bounded** on `[−M, M]` by `C = Cbd (M + 2)`. -/
theorem R.exp_bounded (M : Nat) :
    ∀ y, R.Le (R.abs y) (R.ofQ (mq M)) → R.Le (R.abs (R.exp y)) (R.ofQ (mq (Cbd (M + 2)))) :=
  fun _ hy n => Q.le_trans (abs_tay_le_Cbd (read_le hy _) _)
    (Q.le_add_of_nonneg_right (add_nonneg (invSucc_nonneg n) (invSucc_nonneg n)))

/-- **The constructed integral of `exp` is `exp b − exp a`.** -/
theorem R.integral_exp_eq {M : Nat} (hM : 1 ≤ M) {a b : Q} (ha : Q.Le (Q.abs a) (mq M))
    (hb : Q.Le (Q.abs b) (mq M)) :
    R.Eqv (R.integral (R.exp_ucOn M) ha hb) (R.exp (R.ofQ b) + -R.exp (R.ofQ a)) :=
  R.integral_eq_of_deriv (R.exp_ucOn M) (R.exp_hasDerivR M) (fun _ _ h => R.exp_respects h) hM
    ha hb

/-- **`x ↦ ∫_{−(K+1)}^x exp` has derivative `exp`** at real points of `[−M, M]`, `K ≥ 2M + 4`. -/
theorem R.ftc_exp {K M : Nat} (hK : 2 * M + 4 ≤ K) :
    R.HasDerivOnR (R.Gr (R.exp_ucOn (K + 1)) (fun _ _ h => R.exp_respects h)
      (R.exp_bounded (K + 1))) R.exp M
      (fun k => 2 * ftcω (fun k => Cbd (K + 1 + 2) * (k + 1)) (2 * k + 1) + 1) :=
  R.ftcR (R.exp_ucOn (K + 1)) (fun _ _ h => R.exp_respects h) (R.exp_bounded (K + 1)) hK

end TDLean.Constructive
