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
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

/-! ## The quadratic remainder of `T` -/

theorem quad_term_eqv (t h I J : Q) :
    Eqv (t * h * I * h * J) ((h * h) * (t * (I * J))) := by
  unfold Eqv; simp only [mul_num, mul_den, Int.natCast_mul]; iring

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
      show (1 : Q).den = 1 from rfl, Int.natCast_mul]; first | iring | (push_cast; iring))
  exact le_of_eqv_of_le (Q.eqv_symm e)
    (Q.mul_le_mul (Q.mul_nonneg (abs_nonneg _) (abs_nonneg _)) (Q.le_refl _)
      (Q.mul_nonneg (abs_nonneg _) (Q.mul_nonneg (invSucc_nonneg _) (invSucc_nonneg _))) t)

theorem quad_base_eqv (h t : Q) :
    Eqv ((1 + 1 * h * invSucc 0) + t - (1 + h)) t := by
  unfold Eqv; simp only [sub_def, add_num, add_den, neg_num, neg_den, mul_num, mul_den, invSucc,
    show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, Int.natCast_mul]
  first | iring | (push_cast; iring)

theorem quad_step_eqv (X t c : Q) : Eqv ((X + t) - c) ((X - c) + t) := by
  unfold Eqv; simp only [sub_def, add_num, add_den, neg_num, neg_den, Int.natCast_mul]; iring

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
    show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, Int.natCast_mul]; iring

theorem CC_eqv (C : Nat) (q : Q) :
    Eqv (ofInt (C : Int) * (q * ofInt (C : Int))) (ofInt ((C * C : Nat) : Int) * q) := by
  unfold Eqv; simp only [mul_num, mul_den, ofInt, Int.natCast_mul]; first | iring | (push_cast; iring)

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
    unfold Eqv; simp only [sub_def, add_num, add_den, neg_num, neg_den, Int.natCast_mul]; iring
  refine le_of_eqv_of_le (Q.eqv_symm (abs_respects e)) (Q.le_trans (Q.abs_add_le _ _)
    (Q.add_le_add (Q.le_refl _) (Q.le_trans (Q.abs_add_le _ _) (Q.add_le_add (Q.le_refl _)
      (Q.le_trans (Q.abs_add_le _ _) (Q.add_le_add (Q.le_of_eqv (abs_neg _))
        (Q.le_of_eqv (abs_neg _))))))))

theorem mul_sub_mul_right (x y h : Q) : Eqv (x * h - y * h) ((x - y) * h) := by
  unfold Eqv; simp only [sub_def, add_num, add_den, neg_num, neg_den, mul_num, mul_den,
    Int.natCast_mul]; iring

theorem final_rearr (D J : Q) : Eqv ((D + J) + (J + (J + J))) (D + ((J + J) + (J + J))) := by
  unfold Eqv; simp only [add_num, add_den, Int.natCast_mul]; iring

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
    have : 2 ≤ R.bound (R.ofQ h) := Nat.le_add_left 2 _
    omega
  have hr : R.bound (R.ofQ h) * (2 * (2 * n + 1) + 1 + 1) ≤
      2 * (2 * (R.bound (R.exp (R.ofQ a)) + R.bound (R.ofQ h)) * (2 * n + 1) +
        2 * (R.bound (R.exp (R.ofQ a)) + R.bound (R.ofQ h)) - 1) + 1 + 1 := by
    generalize R.bound (R.exp (R.ofQ a)) + R.bound (R.ofQ h) = B at hBh hB
    generalize R.bound (R.ofQ h) = Bh at hBh
    have e1 : 2 * B * (2 * n + 1) + 2 * B = 4 * (B * (n + 1)) := by iring
    have e2 : Bh * (2 * (2 * n + 1) + 1 + 1) = 4 * (Bh * (n + 1)) := by iring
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
  exact le_of_eqv_of_le (by unfold Q.Eqv; simp only [mul_num, mul_den, Int.natCast_mul]; iring) s

theorem id_deriv_eqv (a h : Q) : Eqv (((a + h) + -a) + -(1 * h)) ((0 : Q) - 0) := by
  unfold Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, sub_def,
    show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl,
    show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl, Int.natCast_mul]; iring

/-- A sanity check of the definition: `x' = 1`, with any modulus. -/
theorem R.id_hasDeriv (M : Nat) (ω : Nat → Nat) : R.HasDerivOn id (fun _ => R.ofQ 1) M ω := by
  intro k a h _ _ _ n
  change Q.Le (Q.abs (((a + h) + -a) + -(1 * h))) (Q.abs h * invSucc k + (invSucc n + invSucc n))
  exact le_of_eqv_of_le (abs_respects (Q.eqv_symm (id_deriv_eqv a h)))
    (abs_sub_self_le (add_nonneg (Q.mul_nonneg (abs_nonneg _) (invSucc_nonneg _))
      (add_nonneg (invSucc_nonneg _) (invSucc_nonneg _))))

/-! ## Derivatives at real points -/

theorem ev_rearr (yn In Im Ij : Q) :
    Eqv (((yn + (Im + In)) + Ij) + (In + Im)) ((yn + (In + In)) + ((Im + Im) + Ij)) := by
  unfold Eqv; simp only [add_num, add_den, Int.natCast_mul]; iring

/-- **`≤` from eventual closeness**, with the index function `N` as data: if from `N j` on
  `xₘ ≤ yₘ + 1/(j+1)`, then `x ≤ y`. Through the far index `m = N j + n + j`. -/
theorem R.le_of_eventually (x y : R) (N : Nat → Nat)
    (h : ∀ j m, N j ≤ m → Q.Le (x.seq m) (y.seq m + invSucc j)) : R.Le x y := fun n =>
  le_of_forall_le_add_frac fun j => by
    have a1 := le_add_of_abs_sub_le (x.reg n (N j + n + j))
    have a2 := h j (N j + n + j) (by omega)
    have a3 := le_add_of_abs_sub_le (y.reg (N j + n + j) n)
    have hm : Q.Le (invSucc (N j + n + j)) (invSucc j) := invSucc_anti (by omega)
    have s1 := Q.le_trans a1 (Q.add_le_add (Q.le_trans a2 (Q.add_le_add a3 (Q.le_refl _)))
      (Q.le_refl _))
    refine Q.le_trans (le_of_le_of_eqv s1 (ev_rearr _ _ _ _)) (Q.add_le_add (Q.le_refl _) ?_)
    exact Q.le_trans (Q.add_le_add (Q.add_le_add hm hm) (Q.le_refl _)) (three_le_six j)

theorem Z_eqv (D θ : Q) (C M : Nat) :
    Eqv ((D + θ) + ((θ + ofInt (C : Int) * θ) + (θ + (ofInt (C : Int) * θ +
        mq M * (θ + ofInt (C : Int) * θ)))))
      (D + ofInt ((3 + 2 * C + M + M * C : Nat) : Int) * θ) := by
  unfold Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt, Int.natCast_mul]
  first | iring | (push_cast; iring)

/-- **The rational core at real points**: the three `exp` readings `T_{K₁}(u₁)`, `T_{K₂}(a)`,
  `T_{K₃}(u₃)` and the reading `h_r`, each within `θ` (tails, and `u₁ ≈ a + η`, `u₃ ≈ a`,
  `h_r ≈ η`) of the exact estimate at `(a, η)`. -/
theorem deriv_core {M : Nat} {u1 a u3 hr η θ : Q} {K1 K2 K3 j e : Nat}
    (ha : Le (abs a) (mq M)) (hη : Le (abs η) (mq M)) (hu1 : Le (abs u1) (mq M))
    (haη : Le (abs (a + η)) (mq M)) (hu3 : Le (abs u3) (mq M))
    (he : pe M j ≤ e) (hj : Le (invSucc j) θ)
    (t1 : Le (abs (tay u1 K1 - tay u1 (pdeg M e))) θ)
    (t2 : Le (abs (tay a K2 - tay a (pdeg M e))) θ)
    (t3 : Le (abs (tay u3 K3 - tay u3 (pdeg M e))) θ)
    (d1 : Le (abs (u1 - (a + η))) θ) (d3 : Le (abs (u3 - a)) θ) (dh : Le (abs (hr - η)) θ) :
    Le (abs ((tay u1 K1 + -tay a K2) + -(tay u3 K3 * hr)))
      (ofInt ((Cbd M * Cbd M : Nat) : Int) * (abs η * abs η) +
        ofInt ((3 + 2 * Cbd M + M + M * Cbd M : Nat) : Int) * θ) := by
  have hθ : Le 0 θ := Q.le_trans (abs_nonneg _) d3
  have core := Q.le_trans (tay_deriv ha hη he) (Q.add_le_add (Q.le_refl _) hj)
  have lipθ : ∀ {p q : Q}, Le (abs p) (mq M) → Le (abs q) (mq M) → Le (abs (p - q)) θ →
      Le (abs (tay p (pdeg M e) - tay q (pdeg M e))) (ofInt (Cbd M : Int) * θ) :=
    fun hp hq hd => Q.le_trans (tay_lip hp hq _)
      (Q.mul_le_mul (ofInt_nonneg _) (Q.le_refl _) (abs_nonneg _) hd)
  have tri : ∀ (p q w : Q), Le (abs (p - w)) (abs (p - q) + abs (q - w)) := fun p q w =>
    le_of_eqv_of_le (Q.eqv_symm (abs_respects (sub_split p q w))) (Q.abs_add_le _ _)
  have e1 := Q.le_trans (tri _ (tay u1 (pdeg M e)) _) (Q.add_le_add t1 (lipθ hu1 haη d1))
  have e3a := Q.le_trans (tri _ (tay u3 (pdeg M e)) _) (Q.add_le_add t3 (lipθ hu3 ha d3))
  have e3 := le_of_eqv_of_le (Q.eqv_symm (abs_respects (mul_sub_mul (tay u3 K3) hr
      (tay a (pdeg M e)) η)))
    (Q.le_trans (Q.abs_add_le _ _) (Q.add_le_add
      (le_of_eqv_of_le (Q.eqv_symm (abs_mul _ _))
        (Q.mul_le_mul (abs_nonneg _) (abs_tay_le_Cbd hu3 K3) (abs_nonneg _) dh))
      (le_of_eqv_of_le (Q.eqv_symm (abs_mul _ _))
        (Q.mul_le_mul (abs_nonneg _) hη (abs_nonneg _) e3a))))
  have tot := Q.le_trans (close3 _ _ _ (tay (a + η) (pdeg M e)) (tay a (pdeg M e))
    (tay a (pdeg M e) * η)) (Q.add_le_add core (Q.add_le_add e1 (Q.add_le_add t2 e3)))
  exact le_of_le_of_eqv tot (Z_eqv _ _ _ _)

/-- `C₂ η² ≤ |η|/(k+1) + M · C₂ s` when `|η| ≤ 1/(w+1) + s`, `C₂(k+1) ≤ w + 1`, `|η| ≤ M`. -/
theorem quad_to_lin {η s : Q} {C2 k w M : Nat} (hw : C2 * (k + 1) ≤ w + 1)
    (hη : Le (abs η) (invSucc w + s)) (hηM : Le (abs η) (mq M)) (hs : Le 0 s) :
    Le (ofInt (C2 : Int) * (abs η * abs η))
      (invSucc k * abs η + mq M * (ofInt (C2 : Int) * s)) := by
  have e1 : Eqv (ofInt (C2 : Int) * (abs η * abs η)) (abs η * (ofInt (C2 : Int) * abs η)) := by
    unfold Eqv; simp only [mul_num, mul_den, Int.natCast_mul]; iring
  have s1 : Le (ofInt (C2 : Int) * abs η) (invSucc k + ofInt (C2 : Int) * s) :=
    Q.le_trans (Q.mul_le_mul (ofInt_nonneg _) (Q.le_refl _) (abs_nonneg _) hη)
      (le_of_eqv_of_le (Q.eqv_symm (Q.mul_add _ _ _))
        (Q.add_le_add (ofInt_mul_invSucc_le hw) (Q.le_refl _)))
  have s2 := Q.mul_le_mul (abs_nonneg η) (Q.le_refl _)
    (Q.mul_nonneg (ofInt_nonneg _) (abs_nonneg _)) s1
  refine Q.le_trans (le_of_eqv_of_le (Q.eqv_symm e1) s2) ?_
  refine le_of_eqv_of_le (Q.eqv_symm (Q.mul_add _ _ _)) (Q.add_le_add
    (Q.le_of_eqv (Q.mul_comm _ _)) ?_)
  exact Q.mul_le_mul (abs_nonneg _) hηM (Q.mul_nonneg (ofInt_nonneg _) hs) (Q.le_refl _)

/-- **Bishop's derivative at real points**, with the modulus as data: for reals `|x|, |h| ≤ M`
  with `|h| ≤ 1/(ω k + 1)`, `|F(x + h) − F(x) − G(x) h| ≤ (1/(k+1)) |h|`. -/
def R.HasDerivOnR (F G : R → R) (M : Nat) (ω : Nat → Nat) : Prop :=
  ∀ (k : Nat) (x h : R), R.Le (R.abs x) (R.ofQ (mq M)) → R.Le (R.abs h) (R.ofQ (mq M)) →
    R.Le (R.abs h) (R.ofQ (invSucc (ω k))) →
    R.Le (R.abs (F (x + h) + -F x + -(G x * h))) (R.ofQ (invSucc k) * R.abs h)

/-- The constants for `exp` at real points: readings are bounded by `M + 2`, sums by
  `2(M + 2)`. -/
def dM2 (M : Nat) : Nat := 2 * (M + 2)
def dC (M : Nat) : Nat := Cbd (dM2 M)
def dZ (M : Nat) : Nat := 3 + 2 * dC M + dM2 M + dM2 M * dC M

theorem read_le {x : R} {M : Nat} (hx : R.Le (R.abs x) (R.ofQ (mq M))) (k : Nat) :
    Q.Le (Q.abs (x.seq k)) (mq (M + 2)) :=
  Q.le_trans (show Q.Le (Q.abs (x.seq k)) (mq M + (invSucc k + invSucc k)) from hx k)
    (le_of_le_of_eqv (Q.add_le_add (Q.le_refl _)
    (Q.add_le_add (invSucc_le_one k) (invSucc_le_one k)))
    (by unfold Q.Eqv; simp only [add_num, add_den, mq, ofInt, show (1 : Q).num = 1 from rfl,
      show (1 : Q).den = 1 from rfl, Int.natCast_mul]; first | iring | (push_cast; iring)))

theorem mq_up {w : Q} {M : Nat} (h : Q.Le (Q.abs w) (mq (M + 2))) :
    Q.Le (Q.abs w) (mq (dM2 M)) :=
  Q.le_trans h (ofInt_le (Int.ofNat_le.2 (by unfold dM2; omega)))

theorem mq_sum {w v : Q} {M : Nat} (hw : Q.Le (Q.abs w) (mq (M + 2)))
    (hv : Q.Le (Q.abs v) (mq (M + 2))) : Q.Le (Q.abs (w + v)) (mq (dM2 M)) :=
  Q.le_trans (Q.abs_add_le _ _) (le_of_le_of_eqv (Q.add_le_add hw hv)
    (by unfold Q.Eqv dM2; simp only [add_num, add_den, mq, ofInt, Int.natCast_mul]
        first | iring | (push_cast; iring)))

theorem im_le_err4 (m : Nat) : Q.Le (invSucc m) (R.err4 m) :=
  Q.le_trans (Q.le_add_of_nonneg_right (invSucc_nonneg m))
    (Q.le_add_of_nonneg_right (add_nonneg (invSucc_nonneg m) (invSucc_nonneg m)))

theorem two_le_err4 {p q m : Nat} (hp : m ≤ p) (hq : m ≤ q) :
    Q.Le (invSucc p + invSucc q) (R.err4 m) :=
  Q.le_trans (Q.add_le_add (invSucc_anti hp) (invSucc_anti hq))
    (Q.le_add_of_nonneg_right (add_nonneg (invSucc_nonneg m) (invSucc_nonneg m)))

theorem final_err_eqv (M2 CC Z m : Nat) :
    Eqv (mq M2 * (ofInt (CC : Int) * (invSucc m + invSucc m)) + ofInt (Z : Int) * R.err4 m)
      (ofInt ((2 * (M2 * CC) + 4 * Z : Nat) : Int) * invSucc m) := by
  unfold Eqv R.err4; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt, invSucc,
    Int.natCast_mul]; first | iring | (push_cast; iring)

/-- **`exp' = exp` at real points**, with `ω k = C²(k+1)`, `C = Cbd (2(M + 2))`. By `≤` from
  eventual closeness with `N j = (2 M₂ C² + 4Z)(j+1)`: at index `m`, with `a` the reading of `x`
  in `exp x` and `η` the reading of `h` in the right side, `deriv_core` and `quad_to_lin`. -/
theorem R.exp_hasDerivR (M : Nat) :
    R.HasDerivOnR R.exp R.exp M (fun k => dC M * dC M * (k + 1)) := by
  intro k x h hx hh hsm
  refine R.le_of_eventually _ _ (fun j => (2 * (dM2 M * (dC M * dC M)) + 4 * dZ M) * (j + 1))
    fun j m hm => ?_
  dsimp only at hm
  change Q.Le (Q.abs ((tay (x.seq (2 * expIdx (R.bound (x + h)) (2 * (2 * m + 1) + 1) + 1) +
        h.seq (2 * expIdx (R.bound (x + h)) (2 * (2 * m + 1) + 1) + 1))
        (deg (R.bound (x + h)) (2 * (2 * m + 1) + 1)) +
      -tay (x.seq (expIdx (R.bound x) (2 * (2 * m + 1) + 1)))
        (deg (R.bound x) (2 * (2 * m + 1) + 1))) +
      -(tay (x.seq (expIdx (R.bound x) (2 * (R.bound (R.exp x) + R.bound h) * (2 * m + 1) +
          2 * (R.bound (R.exp x) + R.bound h) - 1)))
        (deg (R.bound x) (2 * (R.bound (R.exp x) + R.bound h) * (2 * m + 1) +
          2 * (R.bound (R.exp x) + R.bound h) - 1)) *
        h.seq (2 * (R.bound (R.exp x) + R.bound h) * (2 * m + 1) +
          2 * (R.bound (R.exp x) + R.bound h) - 1))))
    (invSucc k * Q.abs (h.seq (2 * (R.bound (R.ofQ (invSucc k)) + R.bound (R.abs h)) * m +
      2 * (R.bound (R.ofQ (invSucc k)) + R.bound (R.abs h)) - 1)) + invSucc j)
  -- the indices, all at least `m`
  have hB1 : 1 ≤ R.bound (R.exp x) + R.bound h := by
    have : 2 ≤ R.bound h := Nat.le_add_left 2 _
    omega
  have hB2 : 1 ≤ R.bound (R.ofQ (invSucc k)) + R.bound (R.abs h) := by
    have : 2 ≤ R.bound (R.abs h) := Nat.le_add_left 2 _
    omega
  have hr := R.le_mul_idx (2 * m + 1) hB1
  have hi := R.le_mul_idx m hB2
  generalize 2 * (R.bound (R.exp x) + R.bound h) * (2 * m + 1) +
    2 * (R.bound (R.exp x) + R.bound h) - 1 = r at hr ⊢
  generalize 2 * (R.bound (R.ofQ (invSucc k)) + R.bound (R.abs h)) * m +
    2 * (R.bound (R.ofQ (invSucc k)) + R.bound (R.abs h)) - 1 = i at hi ⊢
  have hp1 := le_expIdx (R.bound (x + h)) (2 * (2 * m + 1) + 1)
  have hp2 := le_expIdx (R.bound x) (2 * (2 * m + 1) + 1)
  have hp3 := le_expIdx (R.bound x) r
  -- bounds
  have bu1 := R.bound_spec (x + h) (expIdx (R.bound (x + h)) (2 * (2 * m + 1) + 1))
  have bu2 := R.bound_spec x (expIdx (R.bound x) (2 * (2 * m + 1) + 1))
  have bu3 := R.bound_spec x (expIdx (R.bound x) r)
  change Q.Le (Q.abs (x.seq (2 * expIdx (R.bound (x + h)) (2 * (2 * m + 1) + 1) + 1) +
    h.seq (2 * expIdx (R.bound (x + h)) (2 * (2 * m + 1) + 1) + 1))) _ at bu1
  have ha := mq_up (read_le hx (expIdx (R.bound x) (2 * (2 * m + 1) + 1)))
  have hη := mq_up (read_le hh i)
  have hu1 := mq_sum (read_le hx (2 * expIdx (R.bound (x + h)) (2 * (2 * m + 1) + 1) + 1))
    (read_le hh (2 * expIdx (R.bound (x + h)) (2 * (2 * m + 1) + 1) + 1))
  have haη := mq_sum (read_le hx (expIdx (R.bound x) (2 * (2 * m + 1) + 1))) (read_le hh i)
  have hu3 := mq_up (read_le hx (expIdx (R.bound x) r))
  -- the common far degree
  obtain ⟨e, he⟩ : ∃ e, e = pe (dM2 M) m + deg (R.bound (x + h)) (2 * (2 * m + 1) + 1) +
      deg (R.bound x) (2 * (2 * m + 1) + 1) + deg (R.bound x) r := ⟨_, rfl⟩
  have k1 : deg (R.bound (x + h)) (2 * (2 * m + 1) + 1) ≤ pdeg (dM2 M) e := by
    unfold pdeg; omega
  have k2 : deg (R.bound x) (2 * (2 * m + 1) + 1) ≤ pdeg (dM2 M) e := by unfold pdeg; omega
  have k3 : deg (R.bound x) r ≤ pdeg (dM2 M) e := by unfold pdeg; omega
  have tailθ : ∀ {q : Q} {B K L : Nat}, Q.Le (Q.abs q) (mq B) → m ≤ K → deg B K ≤ L →
      Q.Le (Q.abs (tay q (deg B K) - tay q L)) (R.err4 m) := fun {q B K L} hq hK hL =>
    Q.le_trans (Q.le_trans (Q.le_trans (le_of_eqv_of_le (Q.abs_sub_comm' _ _)
      (tay_close hq (le_deg B K) hL)) (tm_deg_le B K)) (invSucc_anti (by omega)))
      (im_le_err4 m)
  have t1 := tailθ bu1 (K := 2 * (2 * m + 1) + 1) (by omega) k1
  have t2 := tailθ bu2 (K := 2 * (2 * m + 1) + 1) (by omega) k2
  have t3 := tailθ bu3 (K := r) (by omega) k3
  have rg : ∀ (z : R) {p q : Nat}, m ≤ p → m ≤ q →
      Q.Le (Q.abs (z.seq p - z.seq q)) (invSucc m + invSucc m) := fun z p q hp hq =>
    Q.le_trans (z.reg p q) (Q.add_le_add (invSucc_anti hp) (invSucc_anti hq))
  have d1 : Q.Le (Q.abs ((x.seq (2 * expIdx (R.bound (x + h)) (2 * (2 * m + 1) + 1) + 1) +
      h.seq (2 * expIdx (R.bound (x + h)) (2 * (2 * m + 1) + 1) + 1)) -
      (x.seq (expIdx (R.bound x) (2 * (2 * m + 1) + 1)) + h.seq i))) (R.err4 m) :=
    le_of_eqv_of_le (Q.eqv_symm (abs_respects (sub_add_sub _ _ _ _)))
      (Q.le_trans (Q.abs_add_le _ _) (Q.add_le_add (rg x (by omega) (by omega))
        (rg h (by omega) hi)))
  have d3 := Q.le_trans (x.reg (expIdx (R.bound x) r) (expIdx (R.bound x) (2 * (2 * m + 1) + 1)))
    (two_le_err4 (m := m) (by omega) (by omega))
  have dh := Q.le_trans (h.reg r i) (two_le_err4 (m := m) (by omega) hi)
  have core := deriv_core ha hη hu1 haη hu3 (by omega : pe (dM2 M) m ≤ e) (im_le_err4 m)
    t1 t2 t3 d1 d3 dh
  have conv := quad_to_lin (C2 := dC M * dC M) (k := k) (w := dC M * dC M * (k + 1))
    (M := dM2 M) (Nat.le_succ _)
    (show Q.Le (Q.abs (h.seq i)) (invSucc (dC M * dC M * (k + 1)) + (invSucc i + invSucc i))
      from hsm i) hη (add_nonneg (invSucc_nonneg i) (invSucc_nonneg i))
  have s2 := le_of_le_of_eqv (Q.le_trans core (Q.add_le_add conv (Q.le_refl _)))
    (Q.add_assoc _ _ _)
  have hm' : (2 * (dM2 M * (dC M * dC M)) + 4 * dZ M) * (j + 1) ≤ m + 1 := by omega
  have piece := Q.le_trans (Q.add_le_add (Q.mul_le_mul (ofInt_nonneg _) (Q.le_refl _)
      (Q.mul_nonneg (ofInt_nonneg _) (add_nonneg (invSucc_nonneg _) (invSucc_nonneg _)))
      (Q.mul_le_mul (ofInt_nonneg _) (Q.le_refl _)
        (add_nonneg (invSucc_nonneg _) (invSucc_nonneg _))
        (Q.add_le_add (invSucc_anti hi) (invSucc_anti hi)))) (Q.le_refl _))
    (le_of_le_of_eqv (Q.le_refl _) (final_err_eqv (dM2 M) (dC M * dC M) (dZ M) m))
  exact Q.le_trans s2 (Q.add_le_add (Q.le_refl _)
    (Q.le_trans piece (ofInt_mul_invSucc_le hm')))

end TDLean.Constructive
