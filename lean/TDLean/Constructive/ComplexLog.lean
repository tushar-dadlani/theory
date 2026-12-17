/-
  TDLean.Constructive.ComplexLog -- the complex logarithm on the right half-plane.

  For `z = a + bi` with `a > 0` (a `PosBound` witness),

      log z = ½ log (a² + b²) + i arctan (b/a),     exp (log z) = z.

  No square root is needed: `ρ = exp (½ log (a² + b²))` has `ρ² = a² + b²`, and with
  `θ = arctan (b/a)`, `cos² θ (1 + (b/a)²) = 1` (`sin θ = (b/a) cos θ`), so `(ρ cos θ)² = a²`;
  both are positive, hence `ρ cos θ = a`, and `ρ sin θ = (b/a) ρ cos θ = b`.

  Positivity: **`cos (arctan t) ≥ 1/(M+1)`** on `[−M, M]`, by persistence — a Lipschitz `c` with
  `c 0 ≥ ε` and `c² ≥ ε²` everywhere stays `≥ ε`: along small steps it cannot drop below `ε/2`,
  and `c ≥ 0`, `c² ≥ ε²` give `c ≥ ε` (`R.ge_of_sq`, dividing by `c + ε ≥ ε`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.ArctanTan
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

/-! ## Positivity tools -/

/-- A positive bound gives `x ≥ 0`. -/
theorem R.PosBound.nonneg {x : R} (hx : R.PosBound x) : R.Le (R.ofQ 0) x := fun n => by
  have b := hx.bound (hx.K + n) (Nat.le_add_right _ _)
  have r := x.reg n (hx.K + n)
  have k := Q.le_trans (Q.le_trans (invSucc_nonneg hx.c) b) (Q.le_add_of_abs_sub_le
    (Q.le_of_eqv_of_le (Q.abs_sub_comm' _ _) r))
  refine Q.le_trans k (Q.add_le_add (Q.le_refl _) (Q.add_le_add (Q.le_refl _)
    (invSucc_anti (by omega))))

/-- A positive bound gives `x ≥ 1/(c+1)`. -/
theorem R.PosBound.ge {x : R} (hx : R.PosBound x) : R.Le (R.ofQ (invSucc hx.c)) x :=
  R.le_of_eventually _ _ (fun _ => hx.K) fun j m hm =>
    Q.le_trans (hx.bound m hm) (Q.le_add_of_nonneg_right (invSucc_nonneg j))

/-- **A positive bound from `w ≥ 1/(e+1)`**: readings from `4e + 3` on are `≥ 1/(2e+2)`. -/
def R.posBound_of_ge {w : R} (e : Nat) (h : R.Le (R.ofQ (invSucc e)) w) : R.PosBound w where
  K := 4 * e + 3
  c := 2 * e + 1
  bound m hm := by
    have a : Q.Le (invSucc e) (w.seq m + (invSucc m + invSucc m)) := h m
    have b : Q.Le (invSucc m + invSucc m) (invSucc (2 * e + 1)) :=
      Q.le_trans (Q.add_le_add (invSucc_anti (show 2 * (2 * e + 1) + 1 ≤ m by omega))
        (invSucc_anti (show 2 * (2 * e + 1) + 1 ≤ m by omega))) (Q.le_of_eqv (invSucc_double _))
    have c := Q.le_trans a (Q.add_le_add (Q.le_refl _) b)
    have d := Q.le_of_eqv_of_le (Q.eqv_symm (invSucc_double e)) c
    exact le_of_add_le_add_right d

theorem R.nonneg_of_mul_pos {d w : R} (hw : R.PosBound w) (hdw : R.Le (R.ofQ 0) (d * w)) :
    R.Le (R.ofQ 0) d := by
  have p := R.mul_nonneg hdw (R.inv_nonneg w hw)
  refine R.le_of_le_of_eqv p ?_
  refine R.eqv_trans (RE.eqv [d, w, R.inv w hw] (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2))
    (e2 := .mul (.var 0) (.mul (.var 1) (.var 2))) fun v => by qring) ?_
  refine R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.mul_inv w hw)) ?_
  exact RE.eqv [d] (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0) fun v => by
    simp only [RE.ev]; exact Q.eqv_trans (Q.mul_comm _ _) (one_mul' _)

/-- **`x ≥ 0` and `x² ≥ ε²` give `x ≥ ε`** (`ε = 1/(e+1)`), dividing by `x + ε ≥ ε`. -/
theorem R.ge_of_sq {x : R} {e : Nat} (hx : R.Le (R.ofQ 0) x)
    (hsq : R.Le (R.ofQ (invSucc e * invSucc e)) (x * x)) : R.Le (R.ofQ (invSucc e)) x := by
  have hw : R.Le (R.ofQ (invSucc e)) (x + R.ofQ (invSucc e)) :=
    R.le_of_eqv_of_le (RE.eqv [] (e1 := .const (invSucc e))
      (e2 := .add (.const 0) (.const (invSucc e))) fun v => by
        simp only [RE.ev]; exact Q.eqv_symm (Q.zero_add_eqv _)) (R.add_le_add hx (R.le_refl _))
  have dw : R.Le (R.ofQ 0) ((x + -R.ofQ (invSucc e)) * (x + R.ofQ (invSucc e))) :=
    R.le_of_le_of_eqv (R.sub_nonneg hsq) (RE.eqv [x]
      (e1 := .add (.mul (.var 0) (.var 0)) (.neg (.const (invSucc e * invSucc e))))
      (e2 := .mul (.add (.var 0) (.neg (.const (invSucc e)))) (.add (.var 0) (.const (invSucc e))))
      fun v => by qring)
  have d0 := R.nonneg_of_mul_pos (R.posBound_of_ge e hw) dw
  exact R.le_of_eqv_of_le (RE.eqv [] (e1 := .const (invSucc e))
    (e2 := .add (.const 0) (.const (invSucc e))) fun v => by
      simp only [RE.ev]; exact Q.eqv_symm (Q.zero_add_eqv _))
    (R.le_of_le_of_eqv (R.add_le_add d0 (R.le_refl _)) (RE.eqv [x]
      (e1 := .add (.add (.var 0) (.neg (.const (invSucc e)))) (.const (invSucc e)))
      (e2 := .var 0) fun v => by qring))

/-- **Square roots are unique**: `u ≥ ε`, `v ≥ 0`, `u² = v²` give `u = v`. -/
theorem R.eqv_of_sq_eqv {u v : R} {e : Nat} (hu : R.Le (R.ofQ (invSucc e)) u)
    (hv : R.Le (R.ofQ 0) v) (h : R.Eqv (u * u) (v * v)) : R.Eqv u v := by
  have huv : R.Le (R.ofQ (invSucc e)) (R.abs (u + v)) :=
    R.le_trans (R.le_of_eqv_of_le (RE.eqv [] (e1 := .const (invSucc e))
      (e2 := .add (.const (invSucc e)) (.const 0)) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, Int.natCast_mul,
          show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; iring)
      (R.add_le_add hu hv)) (R.le_abs_self' _)
  have p := R.mul_le_mul_nonneg huv (R.abs_nonneg (u + -v))
  have z : R.Eqv (R.abs (u + v) * R.abs (u + -v)) (R.ofQ 0) :=
    R.eqv_trans (R.eqv_symm (R.abs_mul_eqv _ _)) (R.eqv_trans (R.abs_respects
      (R.eqv_trans (RE.eqv [u, v] (e1 := .mul (.add (.var 0) (.var 1))
        (.add (.var 0) (.neg (.var 1))))
        (e2 := .add (.mul (.var 0) (.var 0)) (.neg (.mul (.var 1) (.var 1)))) fun v => by qring)
        (R.eqv_trans (R.add_respects h (R.eqv_refl _)) (R.sub_self_eqv _)))) R.abs_zero_eqv)
  have q := R.mul_le_mul_ofQ (q := ofInt ((e + 1 : Nat) : Int)) (ofInt_nonneg _)
    (R.le_of_le_of_eqv p z)
  have a0 : R.Le (R.abs (u + -v)) (R.ofQ 0) :=
    R.le_of_eqv_of_le (RE.eqv [u + -v] (e1 := .abs (.var 0))
      (e2 := .mul (.const (ofInt ((e + 1 : Nat) : Int))) (.mul (.const (invSucc e))
        (.abs (.var 0)))) fun v => by
          simp only [RE.ev]; generalize Q.abs (v 0) = A; unfold Q.Eqv
          simp only [mul_num, mul_den, ofInt, invSucc, Int.natCast_mul]; first | iring | (push_cast; iring))
      (R.le_of_le_of_eqv q (RE.eqv [] (e1 := .mul (.const (ofInt ((e + 1 : Nat) : Int)))
        (.const 0)) (e2 := .const 0) fun v => by
          simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den,
            show (0 : Q).num = 0 from rfl, Int.mul_zero, Int.zero_mul]))
  exact R.eqv_of_abs_sub_le_zero a0

/-! ## Persistence of a lower bound -/

/-- The number of steps for persistence: `N = L M (2e + 2)`. -/
def perN (L M e : Nat) : Nat := L * M * (2 * e + 2)

/-- **Persistence**: a function with `|c'| ≤ L` on `[−M, M]`, `c 0 ≥ ε` and `c² ≥ ε²` there
  (`ε = 1/(e+1)`) has `c ≥ ε` on `[−M, M]`. -/
theorem R.persist {c c' : R → R} {M : Nat} {ω : Nat → Nat} (hD : R.HasDerivOnR c c' M ω)
    (hcr : ∀ {u v : R}, R.Eqv u v → R.Eqv (c u) (c v)) (hM : 1 ≤ M) {L e : Nat}
    (hc' : ∀ t, R.Le (R.abs t) (R.ofQ (mq M)) → R.Le (R.abs (c' t)) (R.ofQ (mq L)))
    (hsq : ∀ t, R.Le (R.abs t) (R.ofQ (mq M)) →
      R.Le (R.ofQ (invSucc e * invSucc e)) (c t * c t))
    (h0 : R.Le (R.ofQ (invSucc e)) (c (R.ofQ 0))) {y : R} (hy : R.Le (R.abs y) (R.ofQ (mq M))) :
    R.Le (R.ofQ (invSucc e)) (c y) := by
  have hx0 := R.abs_zero_le M
  -- one step costs at most `ε/2`
  have hstep : R.Le (R.ofQ (mq L) * R.abs (R.mvStep (R.ofQ 0) y (perN L M e)))
      (R.ofQ (invSucc (2 * e + 1))) := by
    have hs : R.Le (R.abs (R.mvStep (R.ofQ 0) y (perN L M e)))
        (R.ofQ (invSucc (perN L M e) * mq M)) :=
      R.le_trans (R.abs_ofQ_mul_le (invSucc_nonneg _) (R.le_of_eqv_of_le (R.abs_respects
        (RE.eqv [y] (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0) fun v => by
          simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
            Int.natCast_mul, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]
          iring)) hy)) (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const _) (.const _))
            (e2 := .const _) fun _ => Q.eqv_refl _))
    refine R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _) hs) (R.le_trans (R.le_of_eqv (RE.eqv []
      (e1 := .mul (.const (mq L)) (.const (invSucc (perN L M e) * mq M)))
      (e2 := .const (ofInt ((L * M : Nat) : Int) * invSucc (perN L M e))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, invSucc,
          Int.natCast_mul]; first | iring | (push_cast; iring)))
      (R.ofQ_le (ofInt_mul_invSucc_le (by
        unfold perN; rw [show 2 * e + 1 + 1 = 2 * e + 2 by omega]; omega))))
  have claim : ∀ i, i ≤ perN L M e + 1 →
      R.Le (R.ofQ (invSucc e)) (c (R.mvPt (R.ofQ 0) y (perN L M e) i)) := by
    intro i
    induction i with
    | zero => exact fun _ => R.le_of_le_of_eqv h0 (hcr (R.eqv_symm (R.mvPt_zero _ _ _)))
    | succ i ih =>
      intro hi
      have hp := R.mvPt_bound hx0 hy (N := perN L M e) (i := i) (by omega)
      have hp' := R.mvPt_bound hx0 hy (N := perN L M e) (i := i + 1) hi
      have lip := R.mean_value_le hD hcr (B := mq L) hc' (ofInt_nonneg _) hM hp hp'
      have d : R.Eqv (R.abs (R.mvPt (R.ofQ 0) y (perN L M e) (i + 1) +
          -R.mvPt (R.ofQ 0) y (perN L M e) i)) (R.abs (R.mvStep (R.ofQ 0) y (perN L M e))) :=
        R.abs_respects (R.eqv_trans (R.add_respects (R.mvPt_succ _ _ _ i) (R.eqv_refl _))
          (RE.eqv [R.mvPt (R.ofQ 0) y (perN L M e) i, R.mvStep (R.ofQ 0) y (perN L M e)]
            (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 0))) (e2 := .var 1)
            fun v => by qring))
      have g := R.ge_of_abs_add' (R.le_trans lip (R.le_trans (R.le_of_eqv
        (R.mul_respects (R.eqv_refl _) d)) hstep))
      have prev := ih (by omega)
      have hs2 := hsq _ hp'
      generalize c (R.mvPt (R.ofQ 0) y (perN L M e) (i + 1)) = X at g hs2 ⊢
      generalize c (R.mvPt (R.ofQ 0) y (perN L M e) i) = Y at g prev
      have k : R.Le (R.ofQ (invSucc (2 * e + 1))) X :=
        R.le_of_eqv_of_le (RE.eqv [] (e1 := .const (invSucc (2 * e + 1)))
          (e2 := .add (.const (invSucc e)) (.neg (.const (invSucc (2 * e + 1))))) fun v => by
            simp only [RE.ev]
            exact Q.eqv_symm (Q.eqv_trans (Q.add_respects (Q.eqv_symm (invSucc_double e))
              (Q.eqv_refl _)) (by
                unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, Int.natCast_mul]
                iring)))
          (R.le_trans (R.add_le_add (R.le_trans prev g) (R.le_refl _)) (R.le_of_eqv (RE.eqv [X]
            (e1 := .add (.add (.var 0) (.const (invSucc (2 * e + 1))))
              (.neg (.const (invSucc (2 * e + 1))))) (e2 := .var 0) fun v => by qring)))
      exact R.ge_of_sq (R.le_trans (R.ofQ_le (invSucc_nonneg _)) k) hs2
  exact R.le_of_le_of_eqv (claim _ (Nat.le_refl _)) (hcr (R.mvPt_last _ _ _))

/-! ## `cos (arctan t) > 0` -/

/-- **`cos² (arctan t) (1 + t²) = 1`.** -/
theorem R.cos_arctan_sq (t : R) :
    R.Eqv (R.cos (R.arctan t) * R.cos (R.arctan t) * (R.ofQ 1 + t * t)) (R.ofQ 1) := by
  have sc := R.sin_arctan t
  have py := R.pyth (R.arctan t)
  generalize R.sin (R.arctan t) = sn at sc py
  generalize R.cos (R.arctan t) = c at sc py ⊢
  refine R.eqv_trans (RE.eqv [c, t]
    (e1 := .mul (.mul (.var 0) (.var 0)) (.add (.const 1) (.mul (.var 1) (.var 1))))
    (e2 := .add (.mul (.mul (.var 1) (.var 0)) (.mul (.var 1) (.var 0))) (.mul (.var 0) (.var 0)))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den,
        Int.natCast_mul, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; iring) ?_
  exact R.eqv_trans (R.add_respects (R.mul_respects (R.eqv_symm sc) (R.eqv_symm sc))
    (R.eqv_refl _)) py

theorem R.cos_arctan_hasDeriv {M : Nat} (hM : 1 ≤ M) :
    ∃ ω, R.HasDerivOnR (fun t => R.cos (R.arctan t))
      (fun t => (fun y => -R.sin y) (R.arctan t) * R.atanF t) M ω := by
  obtain ⟨ωA, hA⟩ := R.arctan_hasDeriv hM
  exact ⟨_, R.HasDerivOnR.comp (F := R.cos) (G := fun y => -R.sin y) (K := R.arctan)
    (GK := R.atanF) (R.cos_hasDerivR M) hA (fun _ _ h => R.cos_respects h)
    (fun _ h => R.abs_arctan_mq hM h) (fun _ h => R.abs_neg_mq (R.abs_sin_le h))
    (fun x _ => R.le_mq_up (R.atanF_bound x) (one_le_Cbd _)) hM⟩

theorem R.cos_arctan_sq_ge {M : Nat} {t : R} (ht : R.Le (R.abs t) (R.ofQ (mq M))) :
    R.Le (R.ofQ (invSucc M * invSucc M)) (R.cos (R.arctan t) * R.cos (R.arctan t)) := by
  have one := R.cos_arctan_sq t
  have tt : R.Le (R.ofQ 1 + t * t) (R.ofQ (mq ((M + 1) * (M + 1)))) := by
    refine R.le_trans (R.add_le_add (R.le_refl _) (R.le_trans (R.le_abs_self' _)
      (R.abs_mul_mq ht ht))) (R.le_trans (R.le_of_eqv (RE.eqv []
        (e1 := .add (.const 1) (.const (mq (M * M)))) (e2 := .const (mq (1 + M * M)))
        fun v => by
          simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mq, ofInt,
            Int.natCast_mul, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]
          first | iring | (push_cast; iring))) (R.ofQ_le (ofInt_le (Int.ofNat_le.2 ?_))))
    have : (M + 1) * (M + 1) = M * M + 2 * M + 1 := by iring
    omega
  have cc := R.mul_self_nonneg (R.cos (R.arctan t))
  generalize R.cos (R.arctan t) * R.cos (R.arctan t) = C at one cc ⊢
  have p : R.Le (R.ofQ 1) (R.ofQ (mq ((M + 1) * (M + 1))) * C) :=
    R.le_of_eqv_of_le (R.eqv_trans (R.eqv_symm one) (R.mul_comm _ _))
      (R.mul_le_mul_nonneg tt cc)
  refine R.le_of_eqv_of_le (RE.eqv [] (e1 := .const (invSucc M * invSucc M))
    (e2 := .mul (.const (invSucc M * invSucc M)) (.const 1)) fun v => by
      simp only [RE.ev]; exact Q.eqv_symm (Q.eqv_trans (Q.mul_comm _ _) (one_mul' _)))
    (R.le_trans (R.mul_le_mul_ofQ (Q.mul_nonneg (invSucc_nonneg _) (invSucc_nonneg _)) p)
      (R.le_of_eqv ?_))
  exact RE.eqv [C] (e1 := .mul (.const (invSucc M * invSucc M))
      (.mul (.const (mq ((M + 1) * (M + 1)))) (.var 0))) (e2 := .var 0) fun v => by
    simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, invSucc,
      Int.natCast_mul]; first | iring | (push_cast; iring)

/-- **`cos (arctan t) ≥ 1/(M+1)`** on `[−M, M]`, by persistence from `cos (arctan 0) = 1`. -/
theorem R.cos_arctan_ge_on {M : Nat} (hM : 1 ≤ M) {y : R} (hy : R.Le (R.abs y) (R.ofQ (mq M))) :
    R.Le (R.ofQ (invSucc M)) (R.cos (R.arctan y)) := by
  obtain ⟨ω, hC⟩ := R.cos_arctan_hasDeriv hM
  refine R.persist hC (fun h => R.cos_respects (R.arctan_respects h)) hM
    (L := Cbd (M + 2) * 1) (fun t ht => R.abs_mul_mq (R.abs_neg_mq (R.abs_sin_le
      (R.abs_arctan_mq hM ht))) (R.atanF_bound t)) (fun t ht => R.cos_arctan_sq_ge ht) ?_ hy
  exact R.le_of_le_of_eqv (R.ofQ_le (invSucc_le_one M)) (R.eqv_symm (R.eqv_trans
    (R.cos_respects R.arctan_zero) R.cos_zero))

/-- **`cos (arctan t) > 0`**, with the witness `1/(bound t + 2)`. -/
theorem R.cos_arctan_ge (y : R) : R.Le (R.ofQ (invSucc (R.bound y + 1))) (R.cos (R.arctan y)) :=
  R.cos_arctan_ge_on (by omega) (R.abs_le_bound1 y)

/-! ## The complex logarithm -/

/-- **`a² + b² > 0`** from `a > 0`: readings `≥ 1/(c+1)²`. -/
def R.PosBound.sumSq {a : R} (ha : R.PosBound a) (b : R) : R.PosBound (a * a + b * b) where
  K := ha.K
  c := ha.c * ha.c + 2 * ha.c
  bound m hm := by
    change Q.Le _ ((a * a).seq (2 * m + 1) + (b * b).seq (2 * m + 1))
    rw [R.mul_seq, R.mul_seq]
    have hq := le_pidx a a (2 * m + 1)
    have h1 := ha.bound (pidx a a (2 * m + 1)) (by omega)
    have h0 := Q.le_trans (invSucc_nonneg _) h1
    refine Q.le_trans (Q.le_of_eqv ?_) (Q.le_trans (Q.mul_le_mul (invSucc_nonneg _) h1
      (invSucc_nonneg _) h1) (Q.le_add_of_nonneg_right (Q.mul_self_nonneg _)))
    unfold Q.Eqv invSucc; simp only [mul_num, mul_den, Int.natCast_mul]; first | iring | (push_cast; iring)

namespace Cx

/-- **The principal logarithm on `re z > 0`**: `½ log |z|² + i arctan (im/re)`. -/
def log (z : Cx) (ha : R.PosBound z.re) : Cx :=
  ⟨R.ofQ qhalf * R.log (z.re * z.re + z.im * z.im) (ha.sumSq z.im),
    R.arctan (z.im * R.inv z.re ha)⟩

end Cx

/-- `ρ² = a² + b²` for `ρ = exp (½ log (a² + b²))`. -/
theorem R.exp_half_log_sq {y : R} (hy : R.PosBound y) :
    R.Eqv (R.exp (R.ofQ qhalf * R.log y hy) * R.exp (R.ofQ qhalf * R.log y hy)) y :=
  R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.eqv_trans (R.exp_respects (RE.eqv [R.log y hy]
    (e1 := .add (.mul (.const qhalf) (.var 0)) (.mul (.const qhalf) (.var 0))) (e2 := .var 0)
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv qhalf; simp only [add_num, add_den, mul_num, mul_den,
        Int.natCast_mul]; iring)) (R.exp_log y hy))

/-- `a · (b/a) = b`. -/
theorem R.mul_div_cancel {a : R} (ha : R.PosBound a) (b : R) :
    R.Eqv (a * (b * R.inv a ha)) b :=
  R.eqv_trans (RE.eqv [a, b, R.inv a ha] (e1 := .mul (.var 0) (.mul (.var 1) (.var 2)))
    (e2 := .mul (.var 1) (.mul (.var 0) (.var 2))) fun v => by qring)
    (R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.mul_inv a ha)) (RE.eqv [b]
      (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0) fun v => by
        simp only [RE.ev]; exact Q.eqv_trans (Q.mul_comm _ _) (one_mul' _)))

/-- The key square: `(ρ cos θ)² = a²`. -/
theorem R.log_re_sq {a b ρ c t : R} (hρ : R.Eqv (ρ * ρ) (a * a + b * b))
    (hat : R.Eqv (a * t) b) (hc : R.Eqv (c * c * (R.ofQ 1 + t * t)) (R.ofQ 1)) :
    R.Eqv ((ρ * c) * (ρ * c)) (a * a) := by
  refine R.eqv_trans (RE.eqv [ρ, c] (e1 := .mul (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1)))
    (e2 := .mul (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) fun v => by qring)
    (R.eqv_trans (R.mul_respects hρ (R.eqv_refl _)) ?_)
  refine R.eqv_trans (R.mul_respects (R.add_respects (R.eqv_refl _)
    (R.mul_respects (R.eqv_symm hat) (R.eqv_symm hat))) (R.eqv_refl _)) ?_
  refine R.eqv_trans (RE.eqv [a, t, c * c]
    (e1 := .mul (.add (.mul (.var 0) (.var 0)) (.mul (.mul (.var 0) (.var 1))
      (.mul (.var 0) (.var 1)))) (.var 2))
    (e2 := .mul (.mul (.var 0) (.var 0)) (.mul (.var 2) (.add (.const 1) (.mul (.var 1) (.var 1)))))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den,
        Int.natCast_mul, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; iring) ?_
  exact R.eqv_trans (R.mul_respects (R.eqv_refl _) hc) (RE.eqv [a]
    (e1 := .mul (.mul (.var 0) (.var 0)) (.const 1)) (e2 := .mul (.var 0) (.var 0)) fun v => by
      simp only [RE.ev]; exact Q.eqv_trans (Q.mul_comm _ _) (one_mul' _))

/-- **`exp (log z) = z`** for `re z > 0`. -/
theorem Cx.exp_log (z : Cx) (ha : R.PosBound z.re) : Cx.Eqv (Cx.exp (Cx.log z ha)) z := by
  have hρ := R.exp_half_log_sq (ha.sumSq z.im)
  have hat := R.mul_div_cancel ha z.im
  have hc := R.cos_arctan_sq (z.im * R.inv z.re ha)
  have hc0 := R.le_trans (R.ofQ_le (invSucc_nonneg _)) (R.cos_arctan_ge (z.im * R.inv z.re ha))
  have hs := R.sin_arctan (z.im * R.inv z.re ha)
  have hρ0 := (R.expPosBound (R.ofQ qhalf * R.log (z.re * z.re + z.im * z.im)
    (ha.sumSq z.im))).nonneg
  have hge := ha.ge
  change Cx.Eqv ⟨R.exp (R.ofQ qhalf * R.log (z.re * z.re + z.im * z.im) (ha.sumSq z.im)) *
      R.cos (R.arctan (z.im * R.inv z.re ha)),
    R.exp (R.ofQ qhalf * R.log (z.re * z.re + z.im * z.im) (ha.sumSq z.im)) *
      R.sin (R.arctan (z.im * R.inv z.re ha))⟩ z
  generalize R.exp (R.ofQ qhalf * R.log (z.re * z.re + z.im * z.im) (ha.sumSq z.im)) = ρ
    at hρ hρ0 ⊢
  generalize R.sin (R.arctan (z.im * R.inv z.re ha)) = sn at hs ⊢
  generalize R.cos (R.arctan (z.im * R.inv z.re ha)) = c at hc hc0 hs ⊢
  generalize z.im * R.inv z.re ha = t at hat hc hs
  have sq := R.log_re_sq hρ hat hc
  have re := R.eqv_symm (R.eqv_of_sq_eqv hge (R.mul_nonneg hρ0 hc0) (R.eqv_symm sq))
  refine ⟨re, ?_⟩
  refine R.eqv_trans (R.mul_respects (R.eqv_refl _) hs) (R.eqv_trans (RE.eqv [ρ, t, c]
    (e1 := .mul (.var 0) (.mul (.var 1) (.var 2))) (e2 := .mul (.mul (.var 0) (.var 2)) (.var 1))
    fun v => by qring) ?_)
  exact R.eqv_trans (R.mul_respects re (R.eqv_refl _)) hat

end TDLean.Constructive
