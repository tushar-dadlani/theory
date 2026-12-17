/-
  TDLean.Constructive.LogDeriv -- `log' = 1/x`.

  `log` needs a lower bound as data, so on `x ≥ 1/(c+1)` it is read through the clamp
  `max(x, 1/(c+1))` (pointwise, still regular, equal to `x` there): `logC c` and `invC c` are
  functions on all of `R`. The derivative:

  * **a priori continuity** from the inverse Lipschitz bound of `exp`,
    `|v − u| ≤ G |exp v − exp u|` (`G = 2C + 1`, from `T(a) + T(a) d ≤ T(a)T(d) ≤ T(a+d) + ε`);
  * with `u = log x`, `d = log(x+h) − log x`: `h = exp u · d + R(d)` (`R` the remainder of
    `exp' = exp`), so `d − h/x = −R(d)/x`, and `|R(d)| ≤ |d|/(k'+1) ≤ G|h|/(k'+1)`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.DerivRules
import TDLean.Constructive.Log
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

/-! ## Clamping from below -/

/-- `max a b`. -/
def Q.max (a b : Q) : Q := if Le a b then b else a

theorem Q.le_max_left (a b : Q) : Le a (Q.max a b) := by
  unfold Q.max; split
  · assumption
  · exact Q.le_refl _

theorem Q.le_max_right (a b : Q) : Le b (Q.max a b) := by
  unfold Q.max; split
  · exact Q.le_refl _
  · next h => exact Q.le_of_lt (Q.lt_of_not_le h)

theorem Q.max_le_side (a b q : Q) : Le (Q.max a q) (Q.max b q + abs (a - b)) := by
  unfold Q.max
  split
  · exact Q.le_trans (Q.le_max_right b q) (Q.le_add_of_nonneg_right (abs_nonneg _))
  · exact Q.le_trans (le_add_of_abs_sub_le (Q.le_refl _))
      (Q.add_le_add (Q.le_max_left b q) (Q.le_refl _))

theorem Q.abs_max_sub_le (a b q : Q) : Le (abs (Q.max a q - Q.max b q)) (abs (a - b)) :=
  abs_sub_le_of (Q.max_le_side a b q)
    (Q.le_trans (Q.max_le_side b a q)
      (Q.add_le_add (Q.le_refl _) (Q.le_of_eqv (Q.abs_sub_comm' _ _))))

/-- `max(y, q)`, pointwise: still a real. -/
def R.clampLo (q : Q) (y : R) : R :=
  ⟨fun n => Q.max (y.seq n) q, fun m n => Q.le_trans (Q.abs_max_sub_le _ _ _) (y.reg m n)⟩

/-- On `y ≥ q` the clamp changes nothing. -/
theorem R.clamp_eqv {q : Q} {y : R} (h : R.Le (R.ofQ q) y) : R.Eqv (R.clampLo q y) y := fun n => by
  change Q.Le (Q.abs (Q.max (y.seq n) q - y.seq n)) (invSucc n + invSucc n)
  have hn : Q.Le q (y.seq n + (invSucc n + invSucc n)) := h n
  refine abs_sub_le_of ?_ (Q.le_trans (Q.le_max_left _ _) (Q.le_add_of_nonneg_right
    (add_nonneg (invSucc_nonneg n) (invSucc_nonneg n))))
  unfold Q.max; split
  · exact hn
  · exact Q.le_add_of_nonneg_right (add_nonneg (invSucc_nonneg n) (invSucc_nonneg n))

/-- The clamp's lower bound, as data. -/
def R.clampPB (c : Nat) (y : R) : R.PosBound (R.clampLo (invSucc c) y) :=
  ⟨0, c, fun _ _ => Q.le_max_right _ _⟩

/-- `log`, on `x ≥ 1/(c+1)`, as a function on all of `R`. -/
def R.logC (c : Nat) (y : R) : R := R.log (R.clampLo (invSucc c) y) (R.clampPB c y)

/-- `1/x`, on `x ≥ 1/(c+1)`, as a function on all of `R`. -/
def R.invC (c : Nat) (y : R) : R := R.inv (R.clampLo (invSucc c) y) (R.clampPB c y)

/-! ## Bounds -/

theorem R.bound_le_of {z : R} {N : Nat} (h : Q.Le (Q.abs (z.seq 0)) (mq N)) :
    R.bound z ≤ N + 3 := by
  have h' : (z.seq 0).num.natAbs ≤ (z.seq 0).den * N := by
    unfold Q.Le at h
    change ((z.seq 0).num.natAbs : Int) * ((1 : Nat) : Int) ≤ (N : Int) * ((z.seq 0).den : Int) at h
    rw [Int.natCast_one, Int.mul_one, Int.mul_comm, ← Int.natCast_mul] at h
    exact Int.ofNat_le.1 h
  unfold R.bound
  have hd := (z.seq 0).den_pos
  have : ((z.seq 0).num.natAbs + (z.seq 0).den - 1) / (z.seq 0).den < N + 1 :=
    (Nat.div_lt_iff_lt_mul hd).2 (by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]; omega)
  omega

theorem Q.abs_max_le {a q : Q} {N : Nat} (ha : Le (abs a) (mq N)) (hq0 : Le 0 q) (hq : Le q 1)
    (hN : 1 ≤ N) : Le (abs (Q.max a q)) (mq N) := by
  unfold Q.max; split
  · exact Q.le_trans (Q.le_of_eqv (Q.abs_of_nonneg hq0))
      (Q.le_trans hq (ofInt_le (Int.ofNat_le.2 hN)))
  · exact ha

/-- `|log x| ≤ A` uniformly on `|x| ≤ M`, `A = lgA (M + 5) c`. -/
theorem R.logC_bound (c M : Nat) {y : R} (hy : R.Le (R.abs y) (R.ofQ (mq M))) :
    R.Le (R.abs (R.logC c y)) (R.ofQ (mq (lgA (M + 5) c))) := fun n => by
  have hz0 : Q.Le (Q.abs ((R.clampLo (invSucc c) y).seq 0)) (mq (M + 2)) :=
    Q.abs_max_le (read_le hy 0) (invSucc_nonneg c) (invSucc_le_one c) (by omega)
  have hB := R.bound_le_of hz0
  obtain ⟨_, _, hA⟩ := lg_level (B := R.bound (R.clampLo (invSucc c) y)) (c := c) n
    ((R.clampPB c y).bound _ (Nat.le_add_right _ _))
    (Q.le_trans (le_abs_self _) (R.bound_spec _ _))
  change Q.Le (Q.abs (R.logSeq _ (R.clampPB c y) n)) (mq (lgA (M + 5) c) + (invSucc n + invSucc n))
  exact Q.le_trans (Q.le_trans hA (ofInt_le (Int.ofNat_le.2 (lgA_mono c (by omega)))))
    (Q.le_add_of_nonneg_right (add_nonneg (invSucc_nonneg n) (invSucc_nonneg n)))

/-- `|1/x| ≤ c + 1` for the clamped reciprocal. -/
theorem R.invC_bound (c : Nat) (y : R) : R.Le (R.abs (R.invC c y)) (R.ofQ (mq (c + 1))) :=
  fun n => Q.le_trans (abs_inv_le ((R.clampPB c y).bound _ (Nat.le_add_right _ _)))
    (Q.le_add_of_nonneg_right (add_nonneg (invSucc_nonneg n) (invSucc_nonneg n)))

/-! ## The inverse Lipschitz bound of `exp` -/

theorem sub_of_add_le {P X Y e : Q} (h : Le (P + X) (Y + e)) : Le X ((Y - P) + e) := by
  have s := Q.add_le_add h (Q.le_refl (-P))
  refine Q.le_of_eqv_of_le ?_ (Q.le_of_le_of_eqv s ?_)
  · unfold Eqv; simp only [add_num, add_den, neg_num, neg_den, Int.natCast_mul]; iring
  · unfold Eqv; simp only [sub_def, add_num, add_den, neg_num, neg_den, Int.natCast_mul]; iring

theorem undo_invSucc (g : Nat) (d Y : Q) (h : Le (invSucc g * d) Y) :
    Le d (ofInt ((g + 1 : Nat) : Int) * Y) := by
  refine Q.le_of_eqv_of_le ?_ (Q.mul_le_mul_left' (ofInt_nonneg _) h)
  unfold Eqv; simp only [mul_num, mul_den, ofInt, invSucc, Int.natCast_mul]; first | iring | (push_cast; iring)

/-- One side: for `b ≥ a`, `b − a ≤ G (|T(b) − T(a)| + ε)`, `G = 2C + 1`. -/
theorem inv_lip_side {a b : Q} {M : Nat} (ha : Le (abs a) (mq M)) (hdM : Le (abs (b - a)) (mq M))
    (hd0 : Le 0 (b - a)) {j e : Nat} (he1 : pe M 1 ≤ e) (hej : pe M j ≤ e) :
    Le (abs (b - a)) (ofInt ((2 * Cbd M + 1 : Nat) : Int) *
      (abs (tay b (pdeg M e) - tay a (pdeg M e)) + invSucc j)) := by
  have low := tay_lower ha he1
  have ta0 : Le 0 (tay a (pdeg M e)) := Q.le_trans (invSucc_nonneg _) low
  have hK : pdeg M e = (pdeg M e - 1) + 1 := by
    have : 1 ≤ pe M 1 := Nat.le_add_left 1 _
    unfold pdeg; omega
  have td : Le (1 + (b - a)) (tay (b - a) (pdeg M e)) := by
    rw [hK]; exact one_add_le_tay hd0 _
  have p1 := Q.mul_le_mul ta0 (Q.le_refl _) (add_nonneg one_nonneg hd0) td
  have p2 := Q.le_of_le_of_eqv (le_add_of_abs_sub_le (tay_mul_close ha hdM hej))
    (Q.add_respects (tay_respects (add_sub_cancel' a b) _) (Q.eqv_refl _))
  have p3 : Le (tay a (pdeg M e) + invSucc (2 * Cbd M) * (b - a))
      (tay a (pdeg M e) * (1 + (b - a))) :=
    Q.le_of_le_of_eqv (Q.add_le_add (Q.le_refl _)
      (Q.mul_le_mul (invSucc_nonneg _) low hd0 (Q.le_refl _)))
      (by unfold Eqv; simp only [add_num, add_den, mul_num, mul_den,
        show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, Int.natCast_mul]; iring)
  have s := sub_of_add_le (Q.le_trans p3 (Q.le_trans p1 p2))
  have s' := Q.le_trans s (Q.add_le_add (le_abs_self _) (Q.le_refl _))
  exact Q.le_trans (Q.le_of_eqv (Q.abs_of_nonneg hd0)) (undo_invSucc _ _ _ s')

theorem neg_sub_eqv (a b : Q) : Eqv (-(b - a)) (a - b) := by
  unfold Eqv; simp only [sub_def, add_num, add_den, neg_num, neg_den, Int.natCast_mul]; iring

/-- **The inverse Lipschitz bound of `T`**: `|b − a| ≤ G (|T(b) − T(a)| + ε)` at the product
  degree, for `|a|, |b|, |b − a| ≤ M`. -/
theorem tay_inv_lip {a b : Q} {M : Nat} (ha : Le (abs a) (mq M)) (hb : Le (abs b) (mq M))
    (hdM : Le (abs (b - a)) (mq M)) {j e : Nat} (he1 : pe M 1 ≤ e) (hej : pe M j ≤ e) :
    Le (abs (b - a)) (ofInt ((2 * Cbd M + 1 : Nat) : Int) *
      (abs (tay b (pdeg M e) - tay a (pdeg M e)) + invSucc j)) := by
  cases Q.instDecidableLe 0 (b - a) with
  | isTrue h => exact inv_lip_side ha hdM h he1 hej
  | isFalse h =>
    have h' : Le 0 (a - b) := Q.le_trans (neg_nonneg_of_not h) (Q.le_of_eqv (neg_sub_eqv a b))
    have s := inv_lip_side hb (Q.le_of_eqv_of_le (Q.abs_sub_comm' _ _) hdM) h' he1 hej
    refine Q.le_of_eqv_of_le (Q.abs_sub_comm' _ _) (Q.le_of_le_of_eqv s ?_)
    exact Q.mul_respects (Q.eqv_refl _) (Q.add_respects (Q.abs_sub_comm' _ _) (Q.eqv_refl _))

theorem inv_combine {L1 D T X : Q} {G m : Nat}
    (h1 : Le L1 (D + ((invSucc m + invSucc m) + (invSucc m + invSucc m))))
    (h2 : Le D (ofInt (G : Int) * (T + invSucc m))) (h3 : Le T (X + (invSucc m + invSucc m))) :
    Le L1 (ofInt (G : Int) * X + ofInt ((3 * G + 4 : Nat) : Int) * invSucc m) := by
  refine Q.le_trans h1 (Q.le_trans (Q.add_le_add (Q.le_trans h2 (Q.mul_le_mul_left'
    (ofInt_nonneg _) (Q.add_le_add h3 (Q.le_refl _)))) (Q.le_refl _)) (Q.le_of_eqv ?_))
  unfold Eqv; simp only [add_num, add_den, mul_num, mul_den, ofInt, invSucc, Int.natCast_mul]
  first | iring | (push_cast; iring)

theorem split3_rearr (P X R' : Q) : Eqv (P + (X + R')) (X + (P + R')) := by
  unfold Eqv; simp only [add_num, add_den, Int.natCast_mul]; iring

/-- **The inverse Lipschitz bound of `exp`** on the reals: for `|u|, |v| ≤ A`,
  `|v − u| ≤ G |exp v − exp u|`, `G = 2 Cbd(2(A+2)) + 1`. -/
theorem R.exp_inv_lip {u v : R} {A : Nat} (hu : R.Le (R.abs u) (R.ofQ (mq A)))
    (hv : R.Le (R.abs v) (R.ofQ (mq A))) :
    R.Le (R.abs (v + -u)) (R.ofQ (mq (2 * dC A + 1)) * R.abs (R.exp v + -R.exp u)) :=
  R.le_of_eventually _ _ (fun j => (3 * (2 * dC A + 1) + 4) * (j + 1)) fun j m hm => by
    dsimp only at hm
    change Q.Le (Q.abs (v.seq (2 * m + 1) + -u.seq (2 * m + 1)))
      ((R.ofQ (mq (2 * dC A + 1)) * R.abs (R.exp v + -R.exp u)).seq m + invSucc j)
    rw [R.mul_seq]
    have hr := le_pidx (R.ofQ (mq (2 * dC A + 1))) (R.abs (R.exp v + -R.exp u)) m
    generalize pidx (R.ofQ (mq (2 * dC A + 1))) (R.abs (R.exp v + -R.exp u)) m = r at hr ⊢
    change Q.Le (Q.abs (v.seq (2 * m + 1) + -u.seq (2 * m + 1)))
      (mq (2 * dC A + 1) * Q.abs (tay (v.seq (expIdx (R.bound v) (2 * r + 1)))
        (deg (R.bound v) (2 * r + 1)) + -tay (u.seq (expIdx (R.bound u) (2 * r + 1)))
        (deg (R.bound u) (2 * r + 1))) + invSucc j)
    have hp1 := le_expIdx (R.bound v) (2 * r + 1)
    have hp2 := le_expIdx (R.bound u) (2 * r + 1)
    have hb := mq_up (read_le hv (expIdx (R.bound v) (2 * r + 1)))
    have ha := mq_up (read_le hu (expIdx (R.bound u) (2 * r + 1)))
    have hdM := mq_sum (read_le hv (expIdx (R.bound v) (2 * r + 1)))
      (Q.le_of_eqv_of_le (Q.eqv_symm (abs_neg _)) (read_le hu (expIdx (R.bound u) (2 * r + 1))))
    obtain ⟨e, he⟩ : ∃ e, e = pe (dM2 A) 1 + pe (dM2 A) m + deg (R.bound v) (2 * r + 1) +
        deg (R.bound u) (2 * r + 1) := ⟨_, rfl⟩
    have k1 : deg (R.bound v) (2 * r + 1) ≤ pdeg (dM2 A) e := by unfold pdeg; omega
    have k2 : deg (R.bound u) (2 * r + 1) ≤ pdeg (dM2 A) e := by unfold pdeg; omega
    have core := tay_inv_lip ha hb hdM (j := m) (by omega : pe (dM2 A) 1 ≤ e) (by omega)
    have hs : m ≤ 2 * (2 * r + 1) + 1 := by omega
    have t1 := Q.le_trans (Q.le_trans (tay_close (R.bound_spec v (expIdx (R.bound v) (2 * r + 1)))
      (le_deg _ _) k1) (tm_deg_le _ _)) (invSucc_anti hs)
    have t2 := Q.le_trans (Q.le_trans (Q.le_of_eqv_of_le (Q.abs_sub_comm' _ _)
      (tay_close (R.bound_spec u (expIdx (R.bound u) (2 * r + 1))) (le_deg _ _) k2))
      (tm_deg_le _ _)) (invSucc_anti hs)
    have h3 := Q.le_of_eqv_of_le (Q.eqv_symm (Q.abs_respects (sub_split3
        (tay (v.seq (expIdx (R.bound v) (2 * r + 1))) (pdeg (dM2 A) e))
        (tay (v.seq (expIdx (R.bound v) (2 * r + 1))) (deg (R.bound v) (2 * r + 1)))
        (tay (u.seq (expIdx (R.bound u) (2 * r + 1))) (deg (R.bound u) (2 * r + 1)))
        (tay (u.seq (expIdx (R.bound u) (2 * r + 1))) (pdeg (dM2 A) e)))))
      (Q.le_trans (Q.abs_add_le _ _) (Q.le_trans (Q.add_le_add t1 (Q.le_trans (Q.abs_add_le _ _)
        (Q.add_le_add (Q.le_refl _) t2))) (Q.le_of_eqv (split3_rearr _ _ _))))
    have rg : ∀ (z : R) {p q : Nat}, m ≤ p → m ≤ q →
        Q.Le (Q.abs (z.seq p - z.seq q)) (invSucc m + invSucc m) := fun z p q hp hq =>
      Q.le_trans (z.reg p q) (Q.add_le_add (invSucc_anti hp) (invSucc_anti hq))
    have h1 : Q.Le (Q.abs (v.seq (2 * m + 1) - u.seq (2 * m + 1)))
        (Q.abs (v.seq (expIdx (R.bound v) (2 * r + 1)) - u.seq (expIdx (R.bound u) (2 * r + 1))) +
          ((invSucc m + invSucc m) + (invSucc m + invSucc m))) :=
      Q.le_of_eqv_of_le (Q.eqv_symm (Q.abs_respects (sub_split3 (v.seq (2 * m + 1))
        (v.seq (expIdx (R.bound v) (2 * r + 1))) (u.seq (expIdx (R.bound u) (2 * r + 1)))
        (u.seq (2 * m + 1)))))
      (Q.le_trans (Q.abs_add_le _ _) (Q.le_trans (Q.add_le_add (rg v (by omega) (by omega))
        (Q.le_trans (Q.abs_add_le _ _) (Q.add_le_add (Q.le_refl _) (rg u (by omega) (by omega)))))
        (Q.le_of_eqv (split3_rearr _ _ _))))
    have tot := inv_combine h1 core h3
    have hd : dC A = Cbd (dM2 A) := rfl
    rw [hd] at hm
    exact Q.le_trans tot (Q.add_le_add (Q.le_refl _) (ofInt_mul_invSucc_le (by omega)))

/-! ## `log' = 1/x` -/

/-- **A derivative on `x ≥ 1/(c+1)`**, with the modulus as data: for `x, x + h ≥ 1/(c+1)`,
  `|x|, |h| ≤ M` and `|h| ≤ 1/(ω k + 1)`, `|F(x + h) − F(x) − G(x) h| ≤ (1/(k+1)) |h|`. -/
def R.HasDerivOnPos (F G : R → R) (c M : Nat) (ω : Nat → Nat) : Prop :=
  ∀ (k : Nat) (x h : R), R.Le (R.ofQ (invSucc c)) x → R.Le (R.ofQ (invSucc c)) (x + h) →
    R.Le (R.abs x) (R.ofQ (mq M)) → R.Le (R.abs h) (R.ofQ (mq M)) →
    R.Le (R.abs h) (R.ofQ (invSucc (ω k))) →
    R.Le (R.abs (F (x + h) + -F x + -(G x * h))) (R.ofQ (invSucc k) * R.abs h)

/-- The constants: `A` bounds `log` on `|x| ≤ 2M`, `G` is the inverse Lipschitz constant. -/
def lA (c M : Nat) : Nat := lgA (2 * M + 5) c
def lG (c M : Nat) : Nat := 2 * dC (lA c M) + 1
def lK (c M k : Nat) : Nat := (c + 1) * lG c M * (k + 1)

theorem R.abs_le_double {x h : R} {M : Nat} (hx : R.Le (R.abs x) (R.ofQ (mq M)))
    (hh : R.Le (R.abs h) (R.ofQ (mq M))) : R.Le (R.abs (x + h)) (R.ofQ (mq (2 * M))) :=
  R.le_trans (R.abs_add_le _ _) (R.le_of_le_of_eqv (R.add_le_add hx hh)
    (RE.eqv [] (e1 := .add (.const (mq M)) (.const (mq M))) (e2 := .const (mq (2 * M)))
      fun _ => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mq, ofInt]; first | iring | (push_cast; iring)))

theorem R.le_double {x : R} {M : Nat} (hx : R.Le (R.abs x) (R.ofQ (mq M))) :
    R.Le (R.abs x) (R.ofQ (mq (2 * M))) :=
  R.le_trans hx (R.ofQ_le (ofInt_le (Int.ofNat_le.2 (by omega))))

theorem log_K_le (c M k : Nat) :
    Q.Le (mq (c + 1) * (invSucc (lK c M k) * mq (lG c M))) (invSucc k) := by
  refine Q.le_trans (Q.le_of_eqv ?_) (ofInt_mul_invSucc_le (S := (c + 1) * lG c M)
    (p := lK c M k) (m := k) (Nat.le_succ _))
  unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul]
  first | iring | (push_cast; iring)

/-- **`log' = 1/x`** on `x ≥ 1/(c+1)`, `|x| ≤ M`: with `u = log x`, `d = log(x+h) − log x`,
  `h = exp u · d + R(d)` and `(1/x) exp u = 1`, so the remainder is `−(1/x) R(d)`; and
  `|R(d)| ≤ |d|/(k'+1) ≤ G |h|/(k'+1)` by `exp' = exp` and the inverse Lipschitz bound. -/
theorem R.log_hasDeriv (c M : Nat) :
    R.HasDerivOnPos (R.logC c) (R.invC c) c M
      (fun k => lG c M * (dC (2 * lA c M) * dC (2 * lA c M) * (lK c M k + 1) + 1)) := by
  intro k x h hxlo hxhlo hx hh hsm
  -- `exp (log x) = x`, `exp (log (x+h)) = x + h`, both logs bounded by `A`
  have eu : R.Eqv (R.exp (R.logC c x)) x := R.eqv_trans (R.exp_log _ _) (R.clamp_eqv hxlo)
  have ev : R.Eqv (R.exp (R.logC c (x + h))) (x + h) :=
    R.eqv_trans (R.exp_log _ _) (R.clamp_eqv hxhlo)
  have hu := R.logC_bound c (2 * M) (R.le_double hx)
  have hv := R.logC_bound c (2 * M) (R.abs_le_double hx hh)
  change R.Le _ (R.ofQ (mq (lA c M))) at hu hv
  -- the a priori bound `|d| ≤ G |h|`
  have eE : R.Eqv (R.exp (R.logC c (x + h)) + -R.exp (R.logC c x)) h :=
    R.eqv_trans (R.add_respects ev (R.neg_respects eu))
      (RE.eqv [x, h] (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 0))) (e2 := .var 1)
        fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
          Int.natCast_mul]; iring)
  have hd := R.le_of_le_of_eqv (R.exp_inv_lip hu hv)
    (R.mul_respects (R.eqv_refl _) (R.abs_respects eE))
  change R.Le _ (R.ofQ (mq (lG c M)) * R.abs h) at hd
  have hds : R.Le (R.abs (R.logC c (x + h) + -R.logC c x))
      (R.ofQ (invSucc (dC (2 * lA c M) * dC (2 * lA c M) * (lK c M k + 1)))) := by
    refine R.le_trans hd (R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _) hsm) ?_)
    refine R.le_of_eqv_of_le (RE.eqv [] (e1 := .mul (.const (mq (lG c M)))
      (.const (invSucc (lG c M * (dC (2 * lA c M) * dC (2 * lA c M) * (lK c M k + 1) + 1)))))
      (e2 := .const (mq (lG c M) *
        invSucc (lG c M * (dC (2 * lA c M) * dC (2 * lA c M) * (lK c M k + 1) + 1))))
      fun _ => Q.eqv_refl _) (R.ofQ_le (ofInt_mul_invSucc_le (Nat.le_succ _)))
  have hdM : R.Le (R.abs (R.logC c (x + h) + -R.logC c x)) (R.ofQ (mq (2 * lA c M))) :=
    R.le_trans (R.abs_add_le _ _) (R.le_of_le_of_eqv (R.add_le_add hv
      (R.le_of_eqv_of_le (RE.eqv [R.logC c x] (e1 := .abs (.neg (.var 0)))
        (e2 := .abs (.var 0)) fun _ => by simp only [RE.ev]; exact abs_neg _) hu))
      (RE.eqv [] (e1 := .add (.const (mq (lA c M))) (.const (mq (lA c M))))
        (e2 := .const (mq (2 * lA c M))) fun _ => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mq, ofInt]; first | iring | (push_cast; iring)))
  -- `exp' = exp` at `u = log x` with increment `d`
  have hE := R.exp_hasDerivR (2 * lA c M) (lK c M k) (R.logC c x)
    (R.logC c (x + h) + -R.logC c x) (R.le_double hu) hdM hds
  -- `h = exp u · d + R(d)`
  have ev' : R.Eqv (R.logC c (x + h)) (R.logC c x + (R.logC c (x + h) + -R.logC c x)) :=
    RE.eqv [R.logC c x, R.logC c (x + h)] (e1 := .var 1)
      (e2 := .add (.var 0) (.add (.var 1) (.neg (.var 0)))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        Int.natCast_mul]; iring
  have eh : R.Eqv h (R.exp (R.logC c x) * (R.logC c (x + h) + -R.logC c x) +
      (R.exp (R.logC c x + (R.logC c (x + h) + -R.logC c x)) + -R.exp (R.logC c x) +
        -(R.exp (R.logC c x) * (R.logC c (x + h) + -R.logC c x)))) :=
    R.eqv_trans (R.eqv_symm eE) (R.eqv_trans
      (R.add_respects (R.exp_respects ev') (R.eqv_refl _))
      (RE.eqv [R.exp (R.logC c x + (R.logC c (x + h) + -R.logC c x)), R.exp (R.logC c x),
          R.logC c (x + h) + -R.logC c x]
        (e1 := .add (.var 0) (.neg (.var 1)))
        (e2 := .add (.mul (.var 1) (.var 2)) (.add (.add (.var 0) (.neg (.var 1)))
          (.neg (.mul (.var 1) (.var 2))))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
          mul_num, mul_den, Int.natCast_mul]; iring))
  -- `(1/x) exp u = 1`
  have eW : R.Eqv (R.invC c x * R.exp (R.logC c x)) (R.ofQ 1) :=
    R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.exp_log _ _))
      (R.eqv_trans (R.mul_comm _ _) (R.mul_inv _ _))
  generalize R.logC c (x + h) + -R.logC c x = d at hd hE eh ⊢
  generalize R.exp (R.logC c x + d) + -R.exp (R.logC c x) + -(R.exp (R.logC c x) * d) = Rr
    at hE eh
  -- the remainder of `log` is `−(1/x) R(d)`
  have eT : R.Eqv (d + -(R.invC c x * h)) (-(R.invC c x * Rr)) := by
    refine R.eqv_trans (R.add_respects (R.eqv_refl d) (R.neg_respects
      (R.mul_respects (R.eqv_refl _) eh))) ?_
    refine R.eqv_trans (R.add_respects (R.eqv_refl d) (R.neg_respects
      (RE.eqv [R.invC c x, R.exp (R.logC c x), d, Rr]
        (e1 := .mul (.var 0) (.add (.mul (.var 1) (.var 2)) (.var 3)))
        (e2 := .add (.mul (.mul (.var 0) (.var 1)) (.var 2)) (.mul (.var 0) (.var 3)))
        fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den,
          Int.natCast_mul]; iring))) ?_
    refine R.eqv_trans (R.add_respects (R.eqv_refl d) (R.neg_respects (R.add_respects
      (R.mul_respects eW (R.eqv_refl d)) (R.eqv_refl _)))) ?_
    exact RE.eqv [d, R.invC c x * Rr]
      (e1 := .add (.var 0) (.neg (.add (.mul (.const 1) (.var 0)) (.var 1))))
      (e2 := .neg (.var 1)) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num,
        mul_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl,
        Int.natCast_mul]; iring
  have eA : R.Eqv (R.abs (-(R.invC c x * Rr))) (R.abs (R.invC c x * Rr)) :=
    RE.eqv [R.invC c x * Rr] (e1 := .abs (.neg (.var 0))) (e2 := .abs (.var 0)) fun _ => by
      simp only [RE.ev]; exact abs_neg _
  refine R.le_of_eqv_of_le (R.eqv_trans (R.abs_respects eT) eA) ?_
  refine R.le_trans (R.abs_mul_le_of (ofInt_nonneg _) (R.invC_bound c x)) ?_
  refine R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _) (R.le_trans hE
    (R.mul_le_mul_ofQ (invSucc_nonneg _) hd))) ?_
  refine R.le_of_eqv_of_le ?_ (R.const_abs_le h (log_K_le c M k))
  exact RE.eqv [h]
    (e1 := .mul (.const (mq (c + 1))) (.mul (.const (invSucc (lK c M k)))
      (.mul (.const (mq (lG c M))) (.abs (.var 0)))))
    (e2 := .mul (.const (mq (c + 1) * (invSucc (lK c M k) * mq (lG c M)))) (.abs (.var 0)))
    fun v => by
    simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, Int.natCast_mul]; iring

end TDLean.Constructive
