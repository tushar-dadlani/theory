/-
  TDLean.Constructive.Deriv -- derivatives with a modulus of differentiability; `exp' = exp`.

  Bishop's derivative: `G` is a derivative of `F` on `[−M, M]` with modulus `ω` when

      |h| ≤ 1/(ω k + 1)   ⟹   |F(a + h) − F(a) − G(a) h| ≤ |h|/(k+1),

  the modulus being data (`R.HasDerivOn`, here at rational points `a`, `h`). The first test is
  `exp' = exp`, with `ω k = C²(k+1)`, `C = Cbd M`. The rational core:

  * `|T(h) − 1 − h| ≤ h² · T(M)`, from `|h^{k+2}/(k+2)!| ≤ h² · M^k/k!`;
  * `T(a + h) − T(a) − T(a) h = (T(a + h) − T(a)T(h)) + T(a)(T(h) − 1 − h)`, the first part the
    Cauchy product error, the second at most `C · h² C`.

  On the reals, each of the three `exp` readings is within a tail of a common far degree, and the
  product's reading of `h` costs at most `bound h` times a tail. Nothing here uses
  `Classical.choice`.
-/
import TDLean.Constructive.ExpMono

namespace TDLean.Constructive

open Q

/-! ## The quadratic remainder of `T` -/

theorem quad_term_eqv (t h I J : Q) :
    Eqv (t * h * I * h * J) ((h * h) * (t * (I * J))) := by
  unfold Eqv; simp only [mul_num, mul_den, Int.natCast_mul]; ring

/-- `|h^{k+2}/(k+2)!| ≤ h² · M^k/k!` for `|h| ≤ M`. -/
theorem tm2_le {h : Q} {M : Nat} (hh : Le (abs h) (mq M)) (k : Nat) :
    Le (abs (tm h (k + 2))) ((abs h * abs h) * tm (mq M) k) := by
  change Le (abs (tm h k * h * invSucc k * h * invSucc (k + 1))) _
  have e := Q.eqv_trans (abs_respects (quad_term_eqv (tm h k) h (invSucc k) (invSucc (k + 1))))
    (Q.eqv_trans (abs_mul _ _) (Q.mul_respects (abs_mul _ _)
      (Q.eqv_trans (abs_mul _ _) (Q.mul_respects (Q.eqv_refl _) (Q.eqv_trans (abs_mul _ _)
        (Q.mul_respects (abs_invSucc _) (abs_invSucc _)))))))
  have II : Le (invSucc k * invSucc (k + 1)) 1 :=
    le_of_le_of_eqv (Q.mul_le_mul (invSucc_nonneg _) (invSucc_le_one _) (invSucc_nonneg _)
      (invSucc_le_one _)) (by unfold Eqv; decide)
  have t := le_of_le_of_eqv (Q.mul_le_mul (abs_nonneg _) (abs_tm_le hh k)
    (Q.mul_nonneg (invSucc_nonneg _) (invSucc_nonneg _)) II)
    (by unfold Eqv; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl,
      show (1 : Q).den = 1 from rfl, Int.natCast_mul]; push_cast; ring)
  exact le_of_eqv_of_le (Q.eqv_symm e)
    (Q.mul_le_mul (Q.mul_nonneg (abs_nonneg _) (abs_nonneg _)) (Q.le_refl _)
      (Q.mul_nonneg (abs_nonneg _) (Q.mul_nonneg (invSucc_nonneg _) (invSucc_nonneg _))) t)

theorem quad_base_eqv (h t : Q) :
    Eqv ((1 + 1 * h * invSucc 0) + t - (1 + h)) t := by
  unfold Eqv; simp only [sub_def, add_num, add_den, neg_num, neg_den, mul_num, mul_den, invSucc,
    show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, Int.natCast_mul]
  push_cast; ring

theorem quad_step_eqv (X t c : Q) : Eqv ((X + t) - c) ((X - c) + t) := by
  unfold Eqv; simp only [sub_def, add_num, add_den, neg_num, neg_den, Int.natCast_mul]; ring

/-- **The quadratic remainder**: `|T_{K+2}(h) − (1 + h)| ≤ h² · T_K(M)` for `|h| ≤ M`. -/
theorem tay_quad {h : Q} {M : Nat} (hh : Le (abs h) (mq M)) :
    ∀ K, Le (abs (tay h (K + 2) - (1 + h))) ((abs h * abs h) * tay (mq M) K)
  | 0 => by
    change Le (abs ((1 + 1 * h * invSucc 0) + tm h 2 - (1 + h))) _
    exact le_of_eqv_of_le (Q.eqv_symm (abs_respects (quad_base_eqv h _))) (tm2_le hh 0)
  | K + 1 => by
    change Le (abs ((tay h (K + 2) + tm h (K + 1 + 2)) - (1 + h))) _
    refine le_of_eqv_of_le (Q.eqv_symm (abs_respects (quad_step_eqv _ _ _))) ?_
    exact Q.le_trans (Q.abs_add_le _ _) (le_of_le_of_eqv
      (Q.add_le_add (tay_quad hh K) (tm2_le hh (K + 1))) (Q.eqv_symm (Q.mul_add _ _ _)))

/-! ## The rational derivative estimate -/

theorem deriv_split_eqv (P A T H : Q) :
    Eqv (P - A - A * H) ((P - A * T) + A * (T - (1 + H))) := by
  unfold Eqv; simp only [sub_def, add_num, add_den, neg_num, neg_den, mul_num, mul_den,
    show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, Int.natCast_mul]; ring

theorem CC_eqv (C : Nat) (q : Q) :
    Eqv (ofInt (C : Int) * (q * ofInt (C : Int))) (ofInt ((C * C : Nat) : Int) * q) := by
  unfold Eqv; simp only [mul_num, mul_den, ofInt, Int.natCast_mul]; push_cast; ring

/-- **The derivative estimate on the rationals**: at the product degree `L = pdeg M e`, for
  `|a|, |h| ≤ M`, `|T(a+h) − T(a) − T(a) h| ≤ C² h² + 1/(j+1)`. -/
theorem tay_deriv {a h : Q} {M : Nat} (ha : Le (abs a) (mq M)) (hh : Le (abs h) (mq M))
    {j e : Nat} (he : pe M j ≤ e) :
    Le (abs (tay (a + h) (pdeg M e) - tay a (pdeg M e) - tay a (pdeg M e) * h))
      (ofInt ((Cbd M * Cbd M : Nat) : Int) * (abs h * abs h) + invSucc j) := by
  have hL : pdeg M e = (pdeg M e - 2) + 2 := by
    have : 1 ≤ pe M j := Nat.le_add_left 1 _
    unfold pdeg; omega
  have p1 := le_of_eqv_of_le (Q.abs_sub_comm' _ _) (tay_mul_close ha hh he)
  have q := tay_quad hh (pdeg M e - 2)
  rw [← hL] at q
  have q' := Q.le_trans q (Q.mul_le_mul (Q.mul_nonneg (abs_nonneg _) (abs_nonneg _))
    (Q.le_refl _) (tay_nonneg M _) (tay_le_Cbd M _))
  have p2 := le_of_eqv_of_le (Q.eqv_symm (abs_mul _ _))
    (Q.mul_le_mul (abs_nonneg _) (abs_tay_le_Cbd ha (pdeg M e)) (abs_nonneg _) q')
  refine le_of_eqv_of_le (Q.eqv_symm (abs_respects (deriv_split_eqv _ _
    (tay h (pdeg M e)) h))) ?_
  exact le_of_le_of_eqv (Q.le_trans (Q.abs_add_le _ _) (Q.add_le_add p1 p2))
    (Q.eqv_trans (Q.add_comm _ _) (Q.add_respects (CC_eqv _ _) (Q.eqv_refl _)))

/-! ## Absolute value of a real, and the definition -/

theorem abs_abs_sub_le (a b : Q) : Le (abs (abs a - abs b)) (abs (a - b)) :=
  abs_sub_le_of
    (le_of_eqv_of_le (Q.eqv_symm (abs_respects (eq_add_sub a b))) (Q.abs_add_le _ _))
    (Q.le_trans (le_of_eqv_of_le (Q.eqv_symm (abs_respects (eq_add_sub b a))) (Q.abs_add_le _ _))
      (Q.add_le_add (Q.le_refl _) (Q.le_of_eqv (Q.abs_sub_comm' _ _))))

/-- `|x|`, pointwise. -/
def R.abs (x : R) : R :=
  ⟨fun n => Q.abs (x.seq n), fun m n => Q.le_trans (abs_abs_sub_le _ _) (x.reg m n)⟩

/-- **Bishop's derivative, with the modulus as data**, at rational points of `[−M, M]`:
  `|h| ≤ 1/(ω k + 1)` gives `|F(a + h) − F(a) − G(a) h| ≤ |h|/(k+1)`. -/
def R.HasDerivOn (F G : R → R) (M : Nat) (ω : Nat → Nat) : Prop :=
  ∀ (k : Nat) (a h : Q), Q.Le (Q.abs a) (mq M) → Q.Le (Q.abs h) (mq M) →
    Q.Le (Q.abs h) (invSucc (ω k)) →
    R.Le (R.abs (F (R.ofQ (a + h)) + -F (R.ofQ a) + -(G (R.ofQ a) * R.ofQ h)))
      (R.ofQ (Q.abs h * invSucc k))

theorem R.ofQ_le {p q : Q} (h : Q.Le p q) : R.Le (R.ofQ p) (R.ofQ q) := fun n =>
  Q.le_trans h (Q.le_add_of_nonneg_right (add_nonneg (invSucc_nonneg n) (invSucc_nonneg n)))

/-! ## `exp' = exp` -/

theorem close3 (p q w p' q' w' : Q) :
    Le (abs ((p + -q) + -w))
      (abs (p' - q' - w') + (abs (p - p') + (abs (q - q') + abs (w - w')))) := by
  have e : Eqv ((p + -q) + -w) ((p' - q' - w') + ((p - p') + (-(q - q') + -(w - w')))) := by
    unfold Eqv; simp only [sub_def, add_num, add_den, neg_num, neg_den, Int.natCast_mul]; ring
  refine le_of_eqv_of_le (Q.eqv_symm (abs_respects e)) (Q.le_trans (Q.abs_add_le _ _)
    (Q.add_le_add (Q.le_refl _) (Q.le_trans (Q.abs_add_le _ _) (Q.add_le_add (Q.le_refl _)
      (Q.le_trans (Q.abs_add_le _ _) (Q.add_le_add (Q.le_of_eqv (abs_neg _))
        (Q.le_of_eqv (abs_neg _))))))))

theorem mul_sub_mul_right (x y h : Q) : Eqv (x * h - y * h) ((x - y) * h) := by
  unfold Eqv; simp only [sub_def, add_num, add_den, neg_num, neg_den, mul_num, mul_den,
    Int.natCast_mul]; ring

theorem final_rearr (D J : Q) : Eqv ((D + J) + (J + (J + J))) (D + ((J + J) + (J + J))) := by
  unfold Eqv; simp only [add_num, add_den, Int.natCast_mul]; ring

/-- **The quadratic estimate for `exp`**, on the reals: for rationals `|a|, |h| ≤ M`,
  `|exp (a + h) − exp a − exp a · h| ≤ C² h²`, `C = Cbd M`. -/
theorem R.exp_quad {M : Nat} {a h : Q} (ha : Q.Le (Q.abs a) (mq M)) (hh : Q.Le (Q.abs h) (mq M)) :
    R.Le (R.abs (R.exp (R.ofQ (a + h)) + -R.exp (R.ofQ a) + -(R.exp (R.ofQ a) * R.ofQ h)))
      (R.ofQ (ofInt ((Cbd M * Cbd M : Nat) : Int) * (Q.abs h * Q.abs h))) := fun n => by
  change Q.Le (Q.abs ((tay (a + h) (deg (R.bound (R.ofQ (a + h))) (2 * (2 * n + 1) + 1)) +
      -tay a (deg (R.bound (R.ofQ a)) (2 * (2 * n + 1) + 1))) +
      -(tay a (deg (R.bound (R.ofQ a)) (2 * (R.bound (R.exp (R.ofQ a)) + R.bound (R.ofQ h)) *
        (2 * n + 1) + 2 * (R.bound (R.exp (R.ofQ a)) + R.bound (R.ofQ h)) - 1)) * h)))
    (ofInt ((Cbd M * Cbd M : Nat) : Int) * (Q.abs h * Q.abs h) + (invSucc n + invSucc n))
  -- the product's read index `r`, and `bound h · 1/(2r+2) ≤ 1/(4n+4)`
  have hBh : R.bound (R.ofQ h) ≤ R.bound (R.exp (R.ofQ a)) + R.bound (R.ofQ h) :=
    Nat.le_add_left _ _
  have hB : 1 ≤ R.bound (R.exp (R.ofQ a)) + R.bound (R.ofQ h) := by
    have : 3 ≤ R.bound (R.ofQ h) := Nat.le_add_left 3 _
    omega
  have hr : R.bound (R.ofQ h) * (2 * (2 * n + 1) + 1 + 1) ≤
      2 * (2 * (R.bound (R.exp (R.ofQ a)) + R.bound (R.ofQ h)) * (2 * n + 1) +
        2 * (R.bound (R.exp (R.ofQ a)) + R.bound (R.ofQ h)) - 1) + 1 + 1 := by
    generalize R.bound (R.exp (R.ofQ a)) + R.bound (R.ofQ h) = B at hBh hB
    generalize R.bound (R.ofQ h) = Bh at hBh
    have e1 : 2 * B * (2 * n + 1) + 2 * B = 4 * (B * (n + 1)) := by ring
    have e2 : Bh * (2 * (2 * n + 1) + 1 + 1) = 4 * (Bh * (n + 1)) := by ring
    have m1 : Bh * (n + 1) ≤ B * (n + 1) := Nat.mul_le_mul_right _ hBh
    have m2 : 1 ≤ B * (n + 1) := Nat.mul_pos hB (Nat.succ_pos n)
    omega
  have hrn : 2 * (2 * n + 1) + 1 ≤ 2 * (2 * (R.bound (R.exp (R.ofQ a)) + R.bound (R.ofQ h)) *
      (2 * n + 1) + 2 * (R.bound (R.exp (R.ofQ a)) + R.bound (R.ofQ h)) - 1) + 1 := by
    have := R.le_mul_idx (2 * n + 1) hB
    omega
  generalize 2 * (R.bound (R.exp (R.ofQ a)) + R.bound (R.ofQ h)) * (2 * n + 1) +
    2 * (R.bound (R.exp (R.ofQ a)) + R.bound (R.ofQ h)) - 1 = r at hr hrn ⊢
  -- the common far degree
  have hp := R.bound_spec (R.ofQ (a + h)) 0
  have hq := R.bound_spec (R.ofQ a) 0
  have hhb := R.bound_spec (R.ofQ h) 0
  change Q.Le (Q.abs (a + h)) _ at hp
  change Q.Le (Q.abs a) _ at hq
  change Q.Le (Q.abs h) _ at hhb
  obtain ⟨e, he⟩ : ∃ e, e = pe M (2 * (2 * n + 1) + 1) +
      deg (R.bound (R.ofQ (a + h))) (2 * (2 * n + 1) + 1) +
      deg (R.bound (R.ofQ a)) (2 * (2 * n + 1) + 1) + deg (R.bound (R.ofQ a)) r := ⟨_, rfl⟩
  have core := tay_deriv ha hh (j := 2 * (2 * n + 1) + 1) (e := e) (by omega)
  have k1 : deg (R.bound (R.ofQ (a + h))) (2 * (2 * n + 1) + 1) ≤ pdeg M e := by
    unfold pdeg; omega
  have k2 : deg (R.bound (R.ofQ a)) (2 * (2 * n + 1) + 1) ≤ pdeg M e := by unfold pdeg; omega
  have k3 : deg (R.bound (R.ofQ a)) r ≤ pdeg M e := by unfold pdeg; omega
  have hs : 2 * (2 * n + 1) + 1 ≤ 2 * (2 * (2 * n + 1) + 1) + 1 := by omega
  have d1 := Q.le_trans (Q.le_trans (le_of_eqv_of_le (Q.abs_sub_comm' _ _)
    (tay_close hp (le_deg _ _) k1)) (tm_deg_le _ _)) (invSucc_anti hs)
  have d2 := Q.le_trans (Q.le_trans (le_of_eqv_of_le (Q.abs_sub_comm' _ _)
    (tay_close hq (le_deg _ _) k2)) (tm_deg_le _ _)) (invSucc_anti hs)
  have d3a := Q.le_trans (le_of_eqv_of_le (Q.abs_sub_comm' _ _)
    (tay_close hq (le_deg _ _) k3)) (tm_deg_le _ r)
  have d3 := Q.le_trans (le_of_eqv_of_le (Q.eqv_symm (Q.eqv_trans
      (abs_respects (mul_sub_mul_right _ _ h)) (abs_mul _ _)))
    (le_of_le_of_eqv (Q.mul_le_mul (abs_nonneg _) d3a (abs_nonneg _) hhb) (Q.mul_comm _ _)))
    (ofInt_mul_invSucc_le hr)
  have tot := Q.le_trans (close3 _ _ _ (tay (a + h) (pdeg M e)) (tay a (pdeg M e))
    (tay a (pdeg M e) * h)) (Q.add_le_add core (Q.add_le_add d1 (Q.add_le_add d2 d3)))
  refine Q.le_trans (le_of_le_of_eqv tot (final_rearr _ _)) (Q.add_le_add (Q.le_refl _) ?_)
  exact le_of_le_of_eqv (Q.le_refl _) (Q.eqv_trans (Q.add_respects (invSucc_double _)
    (invSucc_double _)) (Q.eqv_trans (invSucc_double n) (Q.eqv_symm (Q.eqv_refl _))))
    |> fun h1 => Q.le_trans h1 (Q.le_add_of_nonneg_right (invSucc_nonneg n))

/-- **`exp' = exp`**: `exp` has derivative `exp` on `[−M, M]` (at rational points), with the
  modulus of differentiability `ω k = C²(k+1)`, `C = Cbd M`. -/
theorem R.exp_hasDeriv (M : Nat) :
    R.HasDerivOn R.exp R.exp M (fun k => Cbd M * Cbd M * (k + 1)) := by
  intro k a h ha hh hω
  refine R.le_trans (R.exp_quad ha hh) (R.ofQ_le ?_)
  -- `C² h² = |h| · (C² |h|) ≤ |h| · 1/(k+1)`
  have s := Q.mul_le_mul (abs_nonneg h) (Q.le_refl _) (Q.mul_nonneg (ofInt_nonneg _)
    (abs_nonneg h)) (Q.le_trans (Q.mul_le_mul (ofInt_nonneg _) (Q.le_refl _) (abs_nonneg _) hω)
      (ofInt_mul_invSucc_le (Nat.le_succ _)))
  exact le_of_eqv_of_le (by unfold Q.Eqv; simp only [mul_num, mul_den, Int.natCast_mul]; ring) s

theorem id_deriv_eqv (a h : Q) : Eqv (((a + h) + -a) + -(1 * h)) ((0 : Q) - 0) := by
  unfold Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, sub_def,
    show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl,
    show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl, Int.natCast_mul]; ring

/-- A sanity check of the definition: `x' = 1`, with any modulus. -/
theorem R.id_hasDeriv (M : Nat) (ω : Nat → Nat) : R.HasDerivOn id (fun _ => R.ofQ 1) M ω := by
  intro k a h _ _ _ n
  change Q.Le (Q.abs (((a + h) + -a) + -(1 * h))) (Q.abs h * invSucc k + (invSucc n + invSucc n))
  exact le_of_eqv_of_le (abs_respects (Q.eqv_symm (id_deriv_eqv a h)))
    (abs_sub_self_le (add_nonneg (Q.mul_nonneg (abs_nonneg _) (invSucc_nonneg _))
      (add_nonneg (invSucc_nonneg _) (invSucc_nonneg _))))

end TDLean.Constructive
