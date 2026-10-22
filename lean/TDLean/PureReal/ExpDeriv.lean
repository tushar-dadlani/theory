/-
  TDLean.PureReal.ExpDeriv -- **R6: `exp' = exp` at real points, with no axioms at all** (the port
  of `TDLean.Constructive.Deriv`).

  * `|T_{K+2}(h) − (1 + h)| ≤ h² · T_K(M)` (`tay_quad`);
  * on the rationals, at the product degree `L`, `|T(a+h) − T(a) − T(a) h| ≤ C² h² + 1/(j+1)`
    (`tay_deriv`: the Cauchy product error plus `T(a)(T(h) − 1 − h)`);
  * **`R.exp_hasDerivR`**: `exp' = exp` on `[−M, M]`, with `ω k = C²(k+1)`, `C = Cbd (2(M+2))`.

  Changed from the original: the product degree is taken at `e + 1`, so `L = 2(2M + 2e + 1) + 2`
  needs no subtraction.

  Guards: `TDLean/Audit/PureRealWave6.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.Calculus

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

/-! ### The quadratic remainder of `T` -/

theorem quad_term_eqv (t h I J : Q) : Q.Eqv (t * h * I * h * J) ((h * h) * (t * (I * J))) := by pring

/-- `|h^{k+2}/(k+2)!| ≤ h² · M^k/k!` for `|h| ≤ M`. -/
theorem tm2_le {h : Q} {M : Nat} (hh : Q.Le (Q.abs h) (qn M)) (k : Nat) :
    Q.Le (Q.abs (tm h (k + 2))) ((Q.abs h * Q.abs h) * tm (qn M) k) := by
  show Q.Le (Q.abs (tm h k * h * invSucc k * h * invSucc (k + 1))) _
  have e := Q.eqv_trans' (Q.abs_respects (quad_term_eqv (tm h k) h (invSucc k) (invSucc (k + 1))))
    (Q.eqv_trans' (Q.abs_mul _ _) (Q.mul_respects (Q.abs_mul _ _)
      (Q.eqv_trans' (Q.abs_mul _ _) (Q.mul_respects (Q.eqv_refl' _)
        (Q.abs_of_nonneg (Q.mul_nonneg (Q.invSucc_nonneg _) (Q.invSucc_nonneg _)))))))
  have II : Q.Le (invSucc k * invSucc (k + 1)) 1 :=
    Q.le_of_le_of_eqv (Q.mul_le_mul (Q.invSucc_nonneg _) (Q.invSucc_le_one _) (Q.invSucc_nonneg _)
      (Q.invSucc_le_one _)) (by pring)
  have t := Q.le_of_le_of_eqv (Q.mul_le_mul (Q.abs_nonneg _) (abs_tm_le hh k)
    (Q.mul_nonneg (Q.invSucc_nonneg _) (Q.invSucc_nonneg _)) II) (show Q.Eqv (tm (qn M) k * 1) (tm (qn M) k) by pring)
  exact Q.le_of_eqv_of_le (Q.eqv_symm' e)
    (Q.mul_le_mul (Q.mul_nonneg (Q.abs_nonneg _) (Q.abs_nonneg _)) (Q.le_refl _)
      (Q.mul_nonneg (Q.abs_nonneg _) (Q.mul_nonneg (Q.invSucc_nonneg _) (Q.invSucc_nonneg _))) t)

theorem quad_base_eqv (h t : Q) : Q.Eqv ((1 + 1 * h * invSucc 0) + t - (1 + h)) t := by pring

theorem quad_step_eqv (X t c : Q) : Q.Eqv ((X + t) - c) ((X - c) + t) := by pring

/-- **The quadratic remainder**: `|T_{K+2}(h) − (1 + h)| ≤ h² · T_K(M)` for `|h| ≤ M`. -/
theorem tay_quad {h : Q} {M : Nat} (hh : Q.Le (Q.abs h) (qn M)) :
    ∀ K, Q.Le (Q.abs (tay h (K + 2) - (1 + h))) ((Q.abs h * Q.abs h) * tay (qn M) K)
  | 0 => by
    show Q.Le (Q.abs ((1 + 1 * h * invSucc 0) + tm h 2 - (1 + h))) ((Q.abs h * Q.abs h) * tm (qn M) 0)
    exact Q.le_of_eqv_of_le (Q.eqv_symm' (Q.abs_respects (quad_base_eqv h _))) (tm2_le hh 0)
  | K + 1 => by
    show Q.Le (Q.abs ((tay h (K + 2) + tm h (K + 1 + 2)) - (1 + h)))
      ((Q.abs h * Q.abs h) * (tay (qn M) K + tm (qn M) (K + 1)))
    refine Q.le_of_eqv_of_le (Q.eqv_symm' (Q.abs_respects (quad_step_eqv _ _ _))) ?_
    exact Q.le_trans (Q.abs_add_le _ _) (Q.le_of_le_of_eqv
      (Q.add_le_add (tay_quad hh K) (tm2_le hh (K + 1))) (Q.eqv_symm' (Q.mul_add _ _ _)))

/-! ### The rational derivative estimate -/

theorem deriv_split_eqv (P A T H : Q) : Q.Eqv (P - A - A * H) ((P - A * T) + A * (T - (1 + H))) := by pring

theorem CC_eqv (C : Nat) (J S : Q) : Q.Eqv (J + qn C * (S * qn C)) (qn (C * C) * S + J) := by pring

/-- **The derivative estimate on the rationals**: at the product degree `L = pdeg M (e + 1)`, for
`|a|, |h| ≤ M`, `|T(a+h) − T(a) − T(a) h| ≤ C² h² + 1/(j+1)`. -/
theorem tay_deriv {a h : Q} {M : Nat} (ha : Q.Le (Q.abs a) (qn M)) (hh : Q.Le (Q.abs h) (qn M))
    {j e : Nat} (he : pe M j ≤ e) :
    Q.Le (Q.abs (tay (a + h) (pdeg M (e + 1)) - tay a (pdeg M (e + 1)) - tay a (pdeg M (e + 1)) * h))
      (qn (Cbd M * Cbd M) * (Q.abs h * Q.abs h) + invSucc j) := by
  have p1 := Q.le_of_eqv_of_le (Q.abs_sub_comm' _ _) (tay_mul_close ha hh (Nat.le_succ_of_le he))
  have q := tay_quad hh (2 * (2 * M + 2 * e + 1))
  rw [show 2 * (2 * M + 2 * e + 1) + 2 = pdeg M (e + 1) by unfold pdeg; nring] at q
  have q' := Q.le_trans q (Q.mul_le_mul (Q.mul_nonneg (Q.abs_nonneg _) (Q.abs_nonneg _))
    (Q.le_refl _) (tay_nonneg M _) (tay_le_Cbd M _))
  have p2 := Q.le_of_eqv_of_le (Q.eqv_symm' (Q.abs_mul _ _))
    (Q.mul_le_mul (Q.abs_nonneg _) (abs_tay_le_Cbd ha (pdeg M (e + 1))) (Q.abs_nonneg _) q')
  refine Q.le_of_eqv_of_le (Q.eqv_symm' (Q.abs_respects (deriv_split_eqv _ _ (tay h (pdeg M (e + 1))) h))) ?_
  exact Q.le_of_le_of_eqv (Q.le_trans (Q.abs_add_le _ _) (Q.add_le_add p1 p2)) (CC_eqv _ _ _)

/-! ### At real points -/

theorem close3 (p q w p' q' w' : Q) :
    Q.Le (Q.abs ((p + -q) + -w))
      (Q.abs (p' - q' - w') + (Q.abs (p - p') + (Q.abs (q - q') + Q.abs (w - w')))) := by
  have e : Q.Eqv ((p + -q) + -w) ((p' - q' - w') + ((p - p') + (-(q - q') + -(w - w')))) := by pring
  refine Q.le_of_eqv_of_le (Q.eqv_symm' (Q.abs_respects e)) (Q.le_trans (Q.abs_add_le _ _)
    (Q.add_le_add (Q.le_refl _) (Q.le_trans (Q.abs_add_le _ _) (Q.add_le_add (Q.le_refl _)
      (Q.le_trans (Q.abs_add_le _ _) (Q.add_le_add (Q.le_of_eqv (Q.abs_neg _))
        (Q.le_of_eqv (Q.abs_neg _))))))))

/-- The constants for `exp` at real points: readings are bounded by `M + 2`, sums by `2(M + 2)`. -/
def dM2 (M : Nat) : Nat := 2 * (M + 2)
def dC (M : Nat) : Nat := Cbd (dM2 M)
def dZ (M : Nat) : Nat := 3 + 2 * dC M + dM2 M + dM2 M * dC M

theorem mq_up {w : Q} {M : Nat} (h : Q.Le (Q.abs w) (qn (M + 2))) : Q.Le (Q.abs w) (qn (dM2 M)) :=
  Q.le_trans h (Q.ofZ_le (Z.ofNat_le (show M + 2 ≤ 2 * (M + 2) from
    Nat.le_mul_of_pos_left (M + 2) (by decide : 0 < 2))))

theorem mq_sum {w v : Q} {M : Nat} (hw : Q.Le (Q.abs w) (qn (M + 2)))
    (hv : Q.Le (Q.abs v) (qn (M + 2))) : Q.Le (Q.abs (w + v)) (qn (dM2 M)) :=
  Q.le_trans (Q.abs_add_le _ _) (Q.le_of_le_of_eqv (Q.add_le_add hw hv)
    (show Q.Eqv (qn (M + 2) + qn (M + 2)) (qn (2 * (M + 2))) by pring))

theorem im_le_err4 (m : Nat) : Q.Le (invSucc m) (R.err4 m) :=
  Q.le_trans (Q.le_add_of_nonneg_right (Q.invSucc_nonneg m))
    (Q.le_add_of_nonneg_right (Q.add_nonneg (Q.invSucc_nonneg m) (Q.invSucc_nonneg m)))

theorem two_le_err4 {p q m : Nat} (hp : m ≤ p) (hq : m ≤ q) : Q.Le (invSucc p + invSucc q) (R.err4 m) :=
  Q.le_trans (Q.add_le_add (Q.invSucc_anti hp) (Q.invSucc_anti hq))
    (Q.le_add_of_nonneg_right (Q.add_nonneg (Q.invSucc_nonneg m) (Q.invSucc_nonneg m)))

theorem Z_eqv (D θ : Q) (C M : Nat) :
    Q.Eqv ((D + θ) + ((θ + qn C * θ) + (θ + (qn C * θ + qn M * (θ + qn C * θ)))))
      (D + qn (3 + 2 * C + M + M * C) * θ) := by pring

/-- **The rational core at real points**: the three `exp` readings `T_{K₁}(u₁)`, `T_{K₂}(a)`,
`T_{K₃}(u₃)` and the reading `h_r`, each within `θ` (tails, and `u₁ ≈ a + η`, `u₃ ≈ a`,
`h_r ≈ η`) of the exact estimate at `(a, η)`. -/
theorem deriv_core {M : Nat} {u1 a u3 hr η θ : Q} {K1 K2 K3 j e : Nat}
    (ha : Q.Le (Q.abs a) (qn M)) (hη : Q.Le (Q.abs η) (qn M)) (hu1 : Q.Le (Q.abs u1) (qn M))
    (haη : Q.Le (Q.abs (a + η)) (qn M)) (hu3 : Q.Le (Q.abs u3) (qn M))
    (he : pe M j ≤ e) (hj : Q.Le (invSucc j) θ)
    (t1 : Q.Le (Q.abs (tay u1 K1 - tay u1 (pdeg M (e + 1)))) θ)
    (t2 : Q.Le (Q.abs (tay a K2 - tay a (pdeg M (e + 1)))) θ)
    (t3 : Q.Le (Q.abs (tay u3 K3 - tay u3 (pdeg M (e + 1)))) θ)
    (d1 : Q.Le (Q.abs (u1 - (a + η))) θ) (d3 : Q.Le (Q.abs (u3 - a)) θ) (dh : Q.Le (Q.abs (hr - η)) θ) :
    Q.Le (Q.abs ((tay u1 K1 + -tay a K2) + -(tay u3 K3 * hr)))
      (qn (Cbd M * Cbd M) * (Q.abs η * Q.abs η) + qn (3 + 2 * Cbd M + M + M * Cbd M) * θ) := by
  have core := Q.le_trans (tay_deriv ha hη he) (Q.add_le_add (Q.le_refl _) hj)
  have lipθ : ∀ {p q : Q}, Q.Le (Q.abs p) (qn M) → Q.Le (Q.abs q) (qn M) → Q.Le (Q.abs (p - q)) θ →
      Q.Le (Q.abs (tay p (pdeg M (e + 1)) - tay q (pdeg M (e + 1)))) (qn (Cbd M) * θ) :=
    fun hp hq hd => Q.le_trans (tay_lip hp hq _)
      (Q.mul_le_mul (Q.ofNat_nonneg _) (Q.le_refl _) (Q.abs_nonneg _) hd)
  have tri : ∀ (p q w : Q), Q.Le (Q.abs (p - w)) (Q.abs (p - q) + Q.abs (q - w)) := fun p q w =>
    Q.le_of_eqv_of_le (Q.eqv_symm' (Q.abs_respects (Q.sub_split p q w))) (Q.abs_add_le _ _)
  have e1 := Q.le_trans (tri _ (tay u1 (pdeg M (e + 1))) _) (Q.add_le_add t1 (lipθ hu1 haη d1))
  have e3a := Q.le_trans (tri _ (tay u3 (pdeg M (e + 1))) _) (Q.add_le_add t3 (lipθ hu3 ha d3))
  have e3 := Q.le_of_eqv_of_le (Q.eqv_symm' (Q.abs_respects (Q.mul_sub_mul (tay u3 K3) hr (tay a (pdeg M (e + 1))) η)))
    (Q.le_trans (Q.abs_add_le _ _) (Q.add_le_add
      (Q.le_of_eqv_of_le (Q.eqv_symm' (Q.abs_mul _ _))
        (Q.mul_le_mul (Q.abs_nonneg _) (abs_tay_le_Cbd hu3 K3) (Q.abs_nonneg _) dh))
      (Q.le_of_eqv_of_le (Q.eqv_symm' (Q.abs_mul _ _))
        (Q.mul_le_mul (Q.abs_nonneg _) hη (Q.abs_nonneg _) e3a))))
  have tot := Q.le_trans (close3 _ _ _ (tay (a + η) (pdeg M (e + 1))) (tay a (pdeg M (e + 1)))
    (tay a (pdeg M (e + 1)) * η)) (Q.add_le_add core (Q.add_le_add e1 (Q.add_le_add t2 e3)))
  exact Q.le_of_le_of_eqv tot (Z_eqv _ _ _ _)

/-- `C₂ η² ≤ |η|/(k+1) + M · C₂ s` when `|η| ≤ 1/(w+1) + s`, `C₂(k+1) ≤ w + 1`, `|η| ≤ M`. -/
theorem quad_to_lin {η s : Q} {C2 k w M : Nat} (hw : C2 * (k + 1) ≤ w + 1)
    (hη : Q.Le (Q.abs η) (invSucc w + s)) (hηM : Q.Le (Q.abs η) (qn M)) (hs : Q.Le 0 s) :
    Q.Le (qn C2 * (Q.abs η * Q.abs η)) (invSucc k * Q.abs η + qn M * (qn C2 * s)) := by
  have e1 : Q.Eqv (qn C2 * (Q.abs η * Q.abs η)) (Q.abs η * (qn C2 * Q.abs η)) := by pring
  have s1 : Q.Le (qn C2 * Q.abs η) (invSucc k + qn C2 * s) :=
    Q.le_trans (Q.mul_le_mul (Q.ofNat_nonneg _) (Q.le_refl _) (Q.abs_nonneg _) hη)
      (Q.le_of_eqv_of_le (Q.eqv_symm' (Q.mul_add _ _ _)) (Q.add_le_add (Q.ofNat_mul_invSucc_le hw) (Q.le_refl _)))
  have s2 := Q.mul_le_mul (Q.abs_nonneg η) (Q.le_refl _) (Q.mul_nonneg (Q.ofNat_nonneg _) (Q.abs_nonneg _)) s1
  refine Q.le_trans (Q.le_of_eqv_of_le (Q.eqv_symm' e1) s2) ?_
  refine Q.le_of_eqv_of_le (Q.eqv_symm' (Q.mul_add _ _ _)) (Q.add_le_add (Q.le_of_eqv (Q.mul_comm _ _)) ?_)
  exact Q.mul_le_mul (Q.abs_nonneg _) hηM (Q.mul_nonneg (Q.ofNat_nonneg _) hs) (Q.le_refl _)

theorem final_err_eqv (M2 CC Z m : Nat) :
    Q.Eqv (qn M2 * (qn CC * (invSucc m + invSucc m)) + qn Z * R.err4 m)
      (qn (2 * (M2 * CC) + 4 * Z) * invSucc m) := by
  unfold R.err4; pring

theorem sum4_le {a b c d e : Nat} (he : a + b + c + d = e) : a ≤ e ∧ b ≤ e ∧ c ≤ e ∧ d ≤ e := by
  subst he
  exact ⟨Nat.le_trans (Nat.le_trans (Nat.le_add_right a b) (Nat.le_add_right _ c)) (Nat.le_add_right _ d),
    Nat.le_trans (Nat.le_trans (Nat.le_add_left b a) (Nat.le_add_right _ c)) (Nat.le_add_right _ d),
    Nat.le_trans (Nat.le_add_left c (a + b)) (Nat.le_add_right _ d), Nat.le_add_left d _⟩

theorem le_two_succ_of {m n : Nat} (h : m ≤ n) : m ≤ 2 * n + 1 :=
  Nat.le_succ_of_le (Nat.le_trans h (Nat.le_mul_of_pos_left n (by decide : 0 < 2)))

/-- **`exp' = exp` at real points**, with `ω k = C²(k+1)`, `C = Cbd (2(M + 2))`. By `≤` from
eventual closeness with `N j = (2 M₂ C² + 4Z)(j+1)`: at index `m`, with `a` the reading of `x`
in `exp x` and `η` the reading of `h` in the right side, `deriv_core` and `quad_to_lin`. -/
theorem R.exp_hasDerivR (M : Nat) : R.HasDerivOnR R.exp R.exp M (fun k => dC M * dC M * (k + 1)) := by
  intro k x h hx hh hsm
  refine R.le_of_eventually _ _ (fun j => (2 * (dM2 M * (dC M * dC M)) + 4 * dZ M) * (j + 1))
    fun j m hm => ?_
  have hm' : (2 * (dM2 M * (dC M * dC M)) + 4 * dZ M) * (j + 1) ≤ m + 1 := Nat.le_succ_of_le hm
  show Q.Le (Q.abs ((tay (x.seq (2 * expIdx (R.bound (x + h)) (2 * (2 * m + 1) + 1) + 1) +
        h.seq (2 * expIdx (R.bound (x + h)) (2 * (2 * m + 1) + 1) + 1))
        (deg (R.bound (x + h)) (2 * (2 * m + 1) + 1)) +
      -tay (x.seq (expIdx (R.bound x) (2 * (2 * m + 1) + 1))) (deg (R.bound x) (2 * (2 * m + 1) + 1))) +
      -(tay (x.seq (expIdx (R.bound x) (R.midx (R.bound (R.exp x) + R.bound h) (2 * m + 1))))
          (deg (R.bound x) (R.midx (R.bound (R.exp x) + R.bound h) (2 * m + 1))) *
        h.seq (R.midx (R.bound (R.exp x) + R.bound h) (2 * m + 1)))))
    (invSucc k * Q.abs (h.seq (R.midx (R.bound (R.ofQ (invSucc k)) + R.bound (R.abs h)) m)) + invSucc j)
  -- the indices, all at least `m`
  have hB1 : 1 ≤ R.bound (R.exp x) + R.bound h := Nat.le_trans (R.one_le_bound h) (Nat.le_add_left _ _)
  have hB2 : 1 ≤ R.bound (R.ofQ (invSucc k)) + R.bound (R.abs h) :=
    Nat.le_trans (R.one_le_bound _) (Nat.le_add_right _ _)
  have hr := Nat.le_trans (le_two_succ_of (Nat.le_refl m)) (R.le_midx (2 * m + 1) hB1)
  have hi := R.le_midx m hB2
  generalize R.midx (R.bound (R.exp x) + R.bound h) (2 * m + 1) = r at hr ⊢
  generalize R.midx (R.bound (R.ofQ (invSucc k)) + R.bound (R.abs h)) m = i at hi ⊢
  have hP : m ≤ 2 * (2 * m + 1) + 1 := le_two_succ_of (le_two_succ_of (Nat.le_refl m))
  generalize 2 * (2 * m + 1) + 1 = P at hP ⊢
  have hq1 := le_two_succ_of (Nat.le_trans hP (le_expIdx (R.bound (x + h)) P))
  have hp2 := Nat.le_trans hP (le_expIdx (R.bound x) P)
  have hp3 := Nat.le_trans hr (le_expIdx (R.bound x) r)
  -- bounds
  have bu1 : Q.Le (Q.abs (x.seq (2 * expIdx (R.bound (x + h)) P + 1) + h.seq (2 * expIdx (R.bound (x + h)) P + 1)))
      (qn (R.bound (x + h))) := R.bound_spec (x + h) (expIdx (R.bound (x + h)) P)
  have bu2 := R.bound_spec x (expIdx (R.bound x) P)
  have bu3 := R.bound_spec x (expIdx (R.bound x) r)
  have ha := mq_up (read_le hx (expIdx (R.bound x) P))
  have hη := mq_up (read_le hh i)
  have hu1 := mq_sum (read_le hx (2 * expIdx (R.bound (x + h)) P + 1)) (read_le hh (2 * expIdx (R.bound (x + h)) P + 1))
  have haη := mq_sum (read_le hx (expIdx (R.bound x) P)) (read_le hh i)
  have hu3 := mq_up (read_le hx (expIdx (R.bound x) r))
  -- the common far degree
  obtain ⟨e, k0, k1, k2, k3⟩ : ∃ e, pe (dM2 M) m ≤ e ∧ deg (R.bound (x + h)) P ≤ e ∧
      deg (R.bound x) P ≤ e ∧ deg (R.bound x) r ≤ e := ⟨_, sum4_le rfl⟩
  have tailθ : ∀ {q : Q} {B K L : Nat}, Q.Le (Q.abs q) (qn B) → m ≤ K → deg B K ≤ L →
      Q.Le (Q.abs (tay q (deg B K) - tay q L)) (R.err4 m) := fun {q B K L} hq hK hL =>
    Q.le_trans (Q.le_trans (Q.le_trans (Q.le_of_eqv_of_le (Q.abs_sub_comm' _ _)
      (tay_close hq (le_deg B K) hL)) (tm_deg_le B K)) (Q.invSucc_anti (le_two_succ_of hK)))
      (im_le_err4 m)
  have t1 := tailθ bu1 hP (le_pdeg (dM2 M) (Nat.le_succ_of_le k1))
  have t2 := tailθ bu2 hP (le_pdeg (dM2 M) (Nat.le_succ_of_le k2))
  have t3 := tailθ bu3 hr (le_pdeg (dM2 M) (Nat.le_succ_of_le k3))
  have rg : ∀ (z : R) {p q : Nat}, m ≤ p → m ≤ q →
      Q.Le (Q.abs (z.seq p - z.seq q)) (invSucc m + invSucc m) := fun z p q hp hq =>
    Q.le_trans (z.reg p q) (Q.add_le_add (Q.invSucc_anti hp) (Q.invSucc_anti hq))
  have d1 : Q.Le (Q.abs ((x.seq (2 * expIdx (R.bound (x + h)) P + 1) + h.seq (2 * expIdx (R.bound (x + h)) P + 1)) -
      (x.seq (expIdx (R.bound x) P) + h.seq i))) (R.err4 m) :=
    Q.le_of_eqv_of_le (Q.eqv_symm' (Q.abs_respects (Q.sub_add_sub _ _ _ _)))
      (Q.le_trans (Q.abs_add_le _ _) (Q.add_le_add (rg x hq1 hp2) (rg h hq1 hi)))
  have d3 := Q.le_trans (x.reg (expIdx (R.bound x) r) (expIdx (R.bound x) P)) (two_le_err4 hp3 hp2)
  have dh := Q.le_trans (h.reg r i) (two_le_err4 hr hi)
  have core := deriv_core ha hη hu1 haη hu3 k0 (im_le_err4 m) t1 t2 t3 d1 d3 dh
  have conv := quad_to_lin (C2 := dC M * dC M) (k := k) (w := dC M * dC M * (k + 1))
    (M := dM2 M) (Nat.le_succ _)
    (show Q.Le (Q.abs (h.seq i)) (invSucc (dC M * dC M * (k + 1)) + (invSucc i + invSucc i)) from hsm i)
    hη (Q.add_nonneg (Q.invSucc_nonneg i) (Q.invSucc_nonneg i))
  have s2 := Q.le_of_le_of_eqv (Q.le_trans core (Q.add_le_add conv (Q.le_refl _))) (Q.add_assoc _ _ _)
  have piece := Q.le_trans (Q.add_le_add (Q.mul_le_mul (Q.ofNat_nonneg _) (Q.le_refl _)
      (Q.mul_nonneg (Q.ofNat_nonneg _) (Q.add_nonneg (Q.invSucc_nonneg _) (Q.invSucc_nonneg _)))
      (Q.mul_le_mul (Q.ofNat_nonneg _) (Q.le_refl _)
        (Q.add_nonneg (Q.invSucc_nonneg _) (Q.invSucc_nonneg _))
        (Q.add_le_add (Q.invSucc_anti hi) (Q.invSucc_anti hi)))) (Q.le_refl _))
    (Q.le_of_eqv (final_err_eqv (dM2 M) (dC M * dC M) (dZ M) m))
  exact Q.le_trans s2 (Q.add_le_add (Q.le_refl _) (Q.le_trans piece (Q.ofNat_mul_invSucc_le hm')))

end TDLean.PureReal
