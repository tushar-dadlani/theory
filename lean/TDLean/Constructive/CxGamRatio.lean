/-
  TDLean.Constructive.CxGamRatio -- **W323: EF8a, `|Γ|` along horizontal lines grows like `Γ` on the real axis**.

  For `0 < a ≤ b` and any `y`: **`|Γ(a+iy)|²·Γ(b)² ≤ |Γ(b±iy)|²·Γ(a)²`** (`Cx.gam_hratio`), i.e. moving right along
  a horizontal line, `|Γ|` grows at least by the factor `Γ(b)/Γ(a)`, uniformly in the height. No asymptotics are
  needed: in Gauss's product `Γ(w) = lim N^w N!/(w(w+1)⋯(w+N))` the powers `N^w` have the same modulus at `a+iy`
  and `a`, and each factor obeys
  `|b+k+iy|²·(a+k)² ≤ |a+k+iy|²·(b+k)²` (`Cx.term_le`), so the inequality holds for every Gauss term
  (`Cx.gn_le`) and passes to the limit with the rate of `Cx.gauss_rate` (`Cx.lim4`).

  This replaces the crude bounds in the reflection `|ζ(s)| ↔ |ζ(1−s)|`, where `Γ(s/2)` and `Γ((1−s)/2)` were bounded
  separately (one factorially, one through a shift by the astronomically large `Z₀`), by a ratio that does not
  depend on the height at all.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxEFJoin3

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Finite products -/

/-- `∏_{k ≤ N} |w + k|²`. -/
def PiS (w : Cx) : Nat → R
  | 0 => normSq w
  | N + 1 => PiS w N * normSq (w + ofR (R.ofQ (mq (N + 1))))

theorem PiS_nonneg (w : Cx) : ∀ N, R.Le (R.ofQ 0) (PiS w N)
  | 0 => normSq_nonneg w
  | N + 1 => R.mul_nonneg (PiS_nonneg w N) (normSq_nonneg _)

theorem nsq_one : R.Eqv (normSq (ofR (R.ofQ 1))) (R.ofQ 1) :=
  RE.eqv [] (e1 := .add (.mul (.const 1) (.const 1)) (.mul (.const 0) (.const 0))) (e2 := .const 1) fun v => by qrpr; decide

theorem nsq_inv (z : Cx) (a : Apart0 z) : R.Eqv (normSq (inv z a) * normSq z) (R.ofQ 1) :=
  R.eqv_trans (R.eqv_symm (normSq_mul _ _)) (R.eqv_trans (normSq_respects (eqv_trans (mul_comm' _ _) (mul_inv z a)))
    nsq_one)

theorem swap4R (a b c d : R) : R.Eqv ((a * b) * (c * d)) ((a * c) * (b * d)) :=
  RE.eqv [a, b, c, d] (e1 := .mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 3)))
    (e2 := .mul (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3))) fun v => by qrpr

theorem one_one : R.Eqv (R.ofQ 1 * R.ofQ 1) (R.ofQ 1) :=
  RE.eqv [] (e1 := .mul (.const 1) (.const 1)) (e2 := .const 1) fun v => by qrpr; decide

/-- `|∏ 1/(w+k)|² · ∏ |w+k|² = 1`. -/
theorem ip_pis {j : Nat} (w : Cx) (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re) :
    ∀ N, R.Eqv (normSq (IP w hd N) * PiS w N) (R.ofQ 1)
  | 0 => nsq_inv w _
  | N + 1 => by
    show R.Eqv (normSq (IP w hd N * inv (w + ofR (R.ofQ (mq (N + 1)))) (apart_of_re (re_shift hd (N + 1)))) *
      (PiS w N * normSq (w + ofR (R.ofQ (mq (N + 1)))))) _
    exact R.eqv_trans (R.mul_respects (normSq_mul _ _) (R.eqv_refl _)) (R.eqv_trans (swap4R _ _ _ _)
      (R.eqv_trans (R.mul_respects (ip_pis w hd N) (nsq_inv _ _)) one_one))

/-! ## One factor -/

section
variable {u v : Cx} (h0 : R.Le (R.ofQ 0) u.re) (h1 : R.Le u.re v.re) (him : R.Eqv (v.im * v.im) (u.im * u.im))
include h0 h1 him

/-- **`|b+k+iy|²·(a+k)² ≤ |a+k+iy|²·(b+k)²`.** -/
theorem term_le {k : R} (hk : R.Le (R.ofQ 0) k) :
    R.Le (normSq (v + ofR k) * normSq (ofR u.re + ofR k)) (normSq (u + ofR k) * normSq (ofR v.re + ofR k)) := by
  have hA : R.Le (R.ofQ 0) (u.re + k) := R.add_nn h0 hk
  have hAB : R.Le (u.re + k) (v.re + k) := R.add_le_add h1 (R.le_refl _)
  have hB : R.Le (R.ofQ 0) (v.re + k) := R.le_trans hA hAB
  have hsq : R.Le ((u.re + k) * (u.re + k)) ((v.re + k) * (v.re + k)) := rmul_le2 hAB hAB hB hA
  have hY : R.Le (R.ofQ 0) (u.im * u.im) := R.mul_self_nonneg _
  have eL : R.Eqv (normSq (v + ofR k) * normSq (ofR u.re + ofR k))
      ((u.re + k) * (u.re + k) * ((v.re + k) * (v.re + k)) + u.im * u.im * ((u.re + k) * (u.re + k))) := by
    refine R.eqv_trans (RE.eqv [v.re, v.im, u.re, k]
      (e1 := .mul (.add (.mul (.add (.var 0) (.var 3)) (.add (.var 0) (.var 3)))
          (.mul (.add (.var 1) (.const 0)) (.add (.var 1) (.const 0))))
        (.add (.mul (.add (.var 2) (.var 3)) (.add (.var 2) (.var 3))) (.mul (.add (.const 0) (.const 0))
          (.add (.const 0) (.const 0)))))
      (e2 := .add (.mul (.mul (.add (.var 2) (.var 3)) (.add (.var 2) (.var 3)))
          (.mul (.add (.var 0) (.var 3)) (.add (.var 0) (.var 3))))
        (.mul (.mul (.var 1) (.var 1)) (.mul (.add (.var 2) (.var 3)) (.add (.var 2) (.var 3))))) fun v => by qrpr) ?_
    exact R.add_respects (R.eqv_refl _) (R.mul_respects him (R.eqv_refl _))
  have eR : R.Eqv (normSq (u + ofR k) * normSq (ofR v.re + ofR k))
      ((u.re + k) * (u.re + k) * ((v.re + k) * (v.re + k)) + u.im * u.im * ((v.re + k) * (v.re + k))) :=
    RE.eqv [u.re, u.im, v.re, k]
      (e1 := .mul (.add (.mul (.add (.var 0) (.var 3)) (.add (.var 0) (.var 3)))
          (.mul (.add (.var 1) (.const 0)) (.add (.var 1) (.const 0))))
        (.add (.mul (.add (.var 2) (.var 3)) (.add (.var 2) (.var 3))) (.mul (.add (.const 0) (.const 0))
          (.add (.const 0) (.const 0)))))
      (e2 := .add (.mul (.mul (.add (.var 0) (.var 3)) (.add (.var 0) (.var 3)))
          (.mul (.add (.var 2) (.var 3)) (.add (.var 2) (.var 3))))
        (.mul (.mul (.var 1) (.var 1)) (.mul (.add (.var 2) (.var 3)) (.add (.var 2) (.var 3))))) fun v => by qrpr
  exact R.le_of_eqv_of_le eL (R.le_of_le_of_eqv (R.add_le_add (R.le_refl _) (R.mul_le_mul_left' hY hsq))
    (R.eqv_symm eR))

theorem pis_mono : ∀ N, R.Le (PiS v N * PiS (ofR u.re) N) (PiS u N * PiS (ofR v.re) N)
  | 0 => by
    have t := term_le h0 h1 him (k := R.ofQ 0) (R.le_refl _)
    exact R.le_of_eqv_of_le (R.mul_respects (normSq_respects (add_zero' v)) (normSq_respects (add_zero' _)))
      (R.le_of_le_of_eqv t (R.mul_respects (normSq_respects (eqv_symm (add_zero' u)))
        (normSq_respects (eqv_symm (add_zero' _)))))
  | N + 1 => by
    show R.Le ((PiS v N * normSq (v + ofR (R.ofQ (mq (N + 1))))) *
        (PiS (ofR u.re) N * normSq (ofR u.re + ofR (R.ofQ (mq (N + 1))))))
      ((PiS u N * normSq (u + ofR (R.ofQ (mq (N + 1))))) *
        (PiS (ofR v.re) N * normSq (ofR v.re + ofR (R.ofQ (mq (N + 1))))))
    have t := term_le h0 h1 him (k := R.ofQ (mq (N + 1))) (R.ofQ_le (ofInt_nonneg _))
    refine R.le_of_eqv_of_le (swap4R _ _ _ _) (R.le_of_le_of_eqv ?_ (R.eqv_symm (swap4R _ _ _ _)))
    exact rmul_le2 (pis_mono N) t (R.mul_nonneg (PiS_nonneg _ _) (PiS_nonneg _ _))
      (R.mul_nonneg (normSq_nonneg _) (normSq_nonneg _))

end

/-! ## The Gauss terms -/

theorem rmul1 (x : R) : R.Eqv (x * R.ofQ 1) x :=
  RE.eqv [x] (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0) fun v => by qrpr

theorem xy_le {x y A B : R} (hx : R.Le (R.ofQ 0) x) (hy : R.Le (R.ofQ 0) y) (hxA : R.Eqv (x * A) (R.ofQ 1))
    (hyB : R.Eqv (y * B) (R.ofQ 1)) (hBA : R.Le B A) : R.Le x y := by
  have e1 : R.Eqv x (x * (y * B)) := R.eqv_trans (R.eqv_symm (rmul1 x)) (R.mul_respects (R.eqv_refl _)
    (R.eqv_symm hyB))
  have e2 : R.Eqv (x * (y * A)) y := R.eqv_trans (RE.eqv [x, y, A] (e1 := .mul (.var 0) (.mul (.var 1) (.var 2)))
    (e2 := .mul (.var 1) (.mul (.var 0) (.var 2))) fun v => by qrpr)
    (R.eqv_trans (R.mul_respects (R.eqv_refl _) hxA) (rmul1 y))
  exact R.le_of_eqv_of_le e1 (R.le_of_le_of_eqv (R.mul_le_mul_left' hx (R.mul_le_mul_left' hy hBA)) e2)

theorem gn_nsq {j : Nat} (w : Cx) (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re) (L : R) (n : Nat) :
    R.Eqv (normSq (exp (w * ofR L) * Pc w hd n))
      (R.exp (w.re * L + w.re * L) * (R.ofQ (mq (fact n)) * R.ofQ (mq (fact n)) * normSq (IP w hd n))) := by
  refine R.eqv_trans (normSq_mul _ _) (R.mul_respects (R.eqv_trans (normSq_exp _) (R.exp_respects ?_))
    (normSq_ofR_mul _ _))
  exact RE.eqv [w.re, w.im, L] (e1 := .add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.const 0))))
      (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.const 0)))))
    (e2 := .add (.mul (.var 0) (.var 2)) (.mul (.var 0) (.var 2))) fun v => by qrpr

section
variable {j : Nat} {u v : Cx} (hdu : R.Le (R.ofQ (invSucc (2 * j + 1))) u.re)
  (hdv : R.Le (R.ofQ (invSucc (2 * j + 1))) v.re) (hdur : R.Le (R.ofQ (invSucc (2 * j + 1))) (ofR u.re).re)
  (hdvr : R.Le (R.ofQ (invSucc (2 * j + 1))) (ofR v.re).re) (h1 : R.Le u.re v.re)
  (him : R.Eqv (v.im * v.im) (u.im * u.im))
include h1 him

/-- **The inequality for every Gauss term.** -/
theorem gn_le (n : Nat) :
    R.Le (normSq (exp (u * ofR (R.lnat n)) * Pc u hdu (n + 1)) *
        normSq (exp (ofR v.re * ofR (R.lnat n)) * Pc (ofR v.re) hdvr (n + 1)))
      (normSq (exp (v * ofR (R.lnat n)) * Pc v hdv (n + 1)) *
        normSq (exp (ofR u.re * ofR (R.lnat n)) * Pc (ofR u.re) hdur (n + 1))) := by
  have h0 : R.Le (R.ofQ 0) u.re := R.le_trans (R.ofQ_le (invSucc_nonneg _)) hdu
  have hx := R.mul_nonneg (normSq_nonneg (IP u hdu (n + 1))) (normSq_nonneg (IP (ofR v.re) hdvr (n + 1)))
  have hy := R.mul_nonneg (normSq_nonneg (IP v hdv (n + 1))) (normSq_nonneg (IP (ofR u.re) hdur (n + 1)))
  have hxA : R.Eqv ((normSq (IP u hdu (n + 1)) * normSq (IP (ofR v.re) hdvr (n + 1))) *
      (PiS u (n + 1) * PiS (ofR v.re) (n + 1))) (R.ofQ 1) :=
    R.eqv_trans (swap4R _ _ _ _) (R.eqv_trans (R.mul_respects (ip_pis u hdu _) (ip_pis _ hdvr _)) one_one)
  have hyB : R.Eqv ((normSq (IP v hdv (n + 1)) * normSq (IP (ofR u.re) hdur (n + 1))) *
      (PiS v (n + 1) * PiS (ofR u.re) (n + 1))) (R.ofQ 1) :=
    R.eqv_trans (swap4R _ _ _ _) (R.eqv_trans (R.mul_respects (ip_pis v hdv _) (ip_pis _ hdur _)) one_one)
  have hr := xy_le hx hy hxA hyB (pis_mono h0 h1 him (n + 1))
  have eL := R.mul_respects (gn_nsq u hdu (R.lnat n) (n + 1)) (gn_nsq (ofR v.re) hdvr (R.lnat n) (n + 1))
  have eR := R.mul_respects (gn_nsq v hdv (R.lnat n) (n + 1)) (gn_nsq (ofR u.re) hdur (R.lnat n) (n + 1))
  have hE := R.mul_nonneg (R.mul_nonneg (R.exp_nonneg (u.re * R.lnat n + u.re * R.lnat n))
    (R.exp_nonneg (v.re * R.lnat n + v.re * R.lnat n)))
    (R.mul_self_nonneg (R.ofQ (mq (fact (n + 1))) * R.ofQ (mq (fact (n + 1)))))
  refine R.le_of_eqv_of_le eL (R.le_of_le_of_eqv ?_ (R.eqv_symm eR))
  refine R.le_of_eqv_of_le ?_ (R.le_of_le_of_eqv (R.mul_le_mul_left' hE hr) ?_)
  · exact RE.eqv [R.exp (u.re * R.lnat n + u.re * R.lnat n), R.exp (v.re * R.lnat n + v.re * R.lnat n),
        R.ofQ (mq (fact (n + 1))), normSq (IP u hdu (n + 1)), normSq (IP (ofR v.re) hdvr (n + 1))]
      (e1 := .mul (.mul (.var 0) (.mul (.mul (.var 2) (.var 2)) (.var 3)))
        (.mul (.var 1) (.mul (.mul (.var 2) (.var 2)) (.var 4))))
      (e2 := .mul (.mul (.mul (.var 0) (.var 1)) (.mul (.mul (.var 2) (.var 2)) (.mul (.var 2) (.var 2))))
        (.mul (.var 3) (.var 4))) fun v => by qrpr
  · exact RE.eqv [R.exp (u.re * R.lnat n + u.re * R.lnat n), R.exp (v.re * R.lnat n + v.re * R.lnat n),
        R.ofQ (mq (fact (n + 1))), normSq (IP v hdv (n + 1)), normSq (IP (ofR u.re) hdur (n + 1))]
      (e1 := .mul (.mul (.mul (.var 0) (.var 1)) (.mul (.mul (.var 2) (.var 2)) (.mul (.var 2) (.var 2))))
        (.mul (.var 3) (.var 4)))
      (e2 := .mul (.mul (.var 1) (.mul (.mul (.var 2) (.var 2)) (.var 3)))
        (.mul (.var 0) (.mul (.mul (.var 2) (.var 2)) (.var 4)))) fun v => by qrpr

end

/-! ## The limit -/

theorem rabsd_le (X Y : R) : R.Le X (Y + R.abs (X + -Y)) :=
  R.le_of_eqv_of_le (RE.eqv [X, Y] (e1 := .var 0) (e2 := .add (.var 1) (.add (.var 0) (.neg (.var 1))))
    fun v => by qrpr) (R.add_le_add (R.le_refl _) (R.le_abs_self' _))

theorem rabsd_le' (X Y : R) : R.Le Y (X + R.abs (X + -Y)) := by
  refine R.le_of_eqv_of_le (RE.eqv [X, Y] (e1 := .var 1) (e2 := .add (.var 0) (.add (.var 1) (.neg (.var 0))))
    fun v => by qrpr) (R.add_le_add (R.le_refl _) (R.le_trans (R.le_abs_self' _) (R.le_of_eqv ?_)))
  exact R.eqv_trans (R.abs_respects (RE.eqv [X, Y] (e1 := .add (.var 1) (.neg (.var 0)))
    (e2 := .neg (.add (.var 0) (.neg (.var 1)))) fun v => by qrpr)) (R.abs_neg_eqv _)

theorem nsq_diff (u v : Cx) :
    R.Le (R.abs (normSq u + -normSq v)) ((norm u + norm v) * norm (u + -v)) := by
  have e : R.Eqv (normSq u + -normSq v)
      ((u.re + -v.re) * (u.re + v.re) + (u.im + -v.im) * (u.im + v.im)) :=
    RE.eqv [u.re, u.im, v.re, v.im]
      (e1 := .add (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))
        (.neg (.add (.mul (.var 2) (.var 2)) (.mul (.var 3) (.var 3)))))
      (e2 := .add (.mul (.add (.var 0) (.neg (.var 2))) (.add (.var 0) (.var 2)))
        (.mul (.add (.var 1) (.neg (.var 3))) (.add (.var 1) (.var 3)))) fun v => by qrpr
  have s1 : R.Le (R.abs (u.re + v.re)) (norm u + norm v) :=
    R.le_trans (R.abs_add_le _ _) (R.add_le_add (abs_re_le u) (abs_re_le v))
  have s2 : R.Le (R.abs (u.im + v.im)) (norm u + norm v) :=
    R.le_trans (R.abs_add_le _ _) (R.add_le_add (abs_im_le u) (abs_im_le v))
  refine R.le_trans (R.le_of_eqv (R.abs_respects e)) (R.le_trans (R.abs_add_le _ _) ?_)
  refine R.le_trans (R.add_le_add (R.le_of_eqv (R.abs_mul_eqv _ _)) (R.le_of_eqv (R.abs_mul_eqv _ _))) ?_
  refine R.le_trans (R.add_le_add (R.mul_le_mul_left' (R.abs_nonneg _) s1) (R.mul_le_mul_left' (R.abs_nonneg _) s2)) ?_
  exact R.le_of_eqv (RE.eqv [R.abs (u.re + -v.re), R.abs (u.im + -v.im), norm u + norm v]
    (e1 := .add (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 2)))
    (e2 := .mul (.var 2) (.add (.var 0) (.var 1))) fun v => by qrpr)

theorem pq_close (p q p' q' : R) :
    R.Le (R.abs (p * q + -(p' * q'))) (R.abs (p + -p') * R.abs q + R.abs p' * R.abs (q + -q')) := by
  refine R.le_trans (R.le_of_eqv (R.abs_respects (RE.eqv [p, q, p', q']
    (e1 := .add (.mul (.var 0) (.var 1)) (.neg (.mul (.var 2) (.var 3))))
    (e2 := .add (.mul (.add (.var 0) (.neg (.var 2))) (.var 1)) (.mul (.var 2) (.add (.var 1) (.neg (.var 3)))))
    fun v => by qrpr))) (R.le_trans (R.abs_add_le _ _) ?_)
  exact R.add_le_add (R.le_of_eqv (R.abs_mul_eqv _ _)) (R.le_of_eqv (R.abs_mul_eqv _ _))

theorem nsq_bd {z : Cx} {B : R} (h : R.Le (norm z) B) : R.Le (R.abs (normSq z)) (B * B) :=
  R.le_trans (R.le_of_eqv (R.abs_of_nonneg (normSq_nonneg z))) (R.le_trans (normSq_le_norm_sq z)
    (rmul_le2 h h (R.le_trans (norm_nonneg z) h) (norm_nonneg z)))

theorem inv_le1 (n : Nat) : R.Le (R.ofQ (invSucc n)) (R.ofQ 1) := R.ofQ_le (invSucc_le_one n)

/-- Products of `|·|²` at nearby points are close. -/
theorem pair_close {g g' h h' : Cx} {B C : R} (hC : R.Le (R.ofQ 0) C) (hg : R.Le (norm g) B)
    (hg' : R.Le (norm g') B) {n : Nat} (c : R.Le (norm (g + -h)) (C * R.ofQ (invSucc n)))
    (c' : R.Le (norm (g' + -h')) (C * R.ofQ (invSucc n))) :
    R.Le (R.abs (normSq g * normSq g' + -(normSq h * normSq h')))
      (((B + (B + C)) * C * (B * B) + (B + C) * (B + C) * ((B + (B + C)) * C)) * R.ofQ (invSucc n)) := by
  have ci : R.Le (C * R.ofQ (invSucc n)) C :=
    R.le_of_le_of_eqv (R.mul_le_mul_left' hC (inv_le1 n)) (rmul1 C)
  have hh : R.Le (norm h) (B + C) :=
    R.le_trans (R.le_of_eqv (norm_respects (show Eqv h (g + -(g + -h)) from
      ⟨RE.eqv [g.re, h.re] (e1 := .var 1) (e2 := .add (.var 0) (.neg (.add (.var 0) (.neg (.var 1)))))
        fun v => by qrpr,
       RE.eqv [g.im, h.im] (e1 := .var 1) (e2 := .add (.var 0) (.neg (.add (.var 0) (.neg (.var 1)))))
        fun v => by qrpr⟩)))
      (R.le_trans (norm_add_le _ _) (R.add_le_add hg (R.le_of_eqv_of_le (norm_neg _) (R.le_trans c ci))))
  have hB : R.Le (R.ofQ 0) B := R.le_trans (norm_nonneg g) hg
  have d1 : R.Le (R.abs (normSq g + -normSq h)) ((B + (B + C)) * (C * R.ofQ (invSucc n))) :=
    R.le_trans (nsq_diff g h) (rmul_le2 (R.add_le_add hg hh) c (R.add_nn hB (R.add_nn hB hC)) (norm_nonneg _))
  have d2 : R.Le (R.abs (normSq g' + -normSq h')) ((B + (B + C)) * (C * R.ofQ (invSucc n))) := by
    have hh' : R.Le (norm h') (B + C) :=
      R.le_trans (R.le_of_eqv (norm_respects (show Eqv h' (g' + -(g' + -h')) from
        ⟨RE.eqv [g'.re, h'.re] (e1 := .var 1) (e2 := .add (.var 0) (.neg (.add (.var 0) (.neg (.var 1)))))
          fun v => by qrpr,
         RE.eqv [g'.im, h'.im] (e1 := .var 1) (e2 := .add (.var 0) (.neg (.add (.var 0) (.neg (.var 1)))))
          fun v => by qrpr⟩)))
        (R.le_trans (norm_add_le _ _) (R.add_le_add hg' (R.le_of_eqv_of_le (norm_neg _) (R.le_trans c' ci))))
    exact R.le_trans (nsq_diff g' h') (rmul_le2 (R.add_le_add hg' hh') c' (R.add_nn hB (R.add_nn hB hC))
      (norm_nonneg _))
  have hBC : R.Le (R.ofQ 0) (B + C) := R.add_nn hB hC
  refine R.le_trans (pq_close _ _ _ _) (R.le_trans (R.add_le_add
    (rmul_le2 d1 (nsq_bd hg') (R.mul_nonneg (R.add_nn hB hBC) (R.mul_nonneg hC (R.ofQ_le (invSucc_nonneg n))))
      (R.abs_nonneg _))
    (rmul_le2 (nsq_bd hh) d2 (R.mul_nonneg hBC hBC) (R.abs_nonneg _))) (R.le_of_eqv ?_))
  exact RE.eqv [B, C, R.ofQ (invSucc n)]
    (e1 := .add (.mul (.mul (.add (.var 0) (.add (.var 0) (.var 1))) (.mul (.var 1) (.var 2))) (.mul (.var 0) (.var 0)))
      (.mul (.mul (.add (.var 0) (.var 1)) (.add (.var 0) (.var 1)))
        (.mul (.add (.var 0) (.add (.var 0) (.var 1))) (.mul (.var 1) (.var 2)))))
    (e2 := .mul (.add (.mul (.mul (.add (.var 0) (.add (.var 0) (.var 1))) (.var 1)) (.mul (.var 0) (.var 0)))
      (.mul (.mul (.add (.var 0) (.var 1)) (.add (.var 0) (.var 1)))
        (.mul (.add (.var 0) (.add (.var 0) (.var 1))) (.var 1)))) (.var 2)) fun v => by qrpr

/-- An inequality between products of `|·|²` passes to the limit. -/
theorem lim4 {g1 g2 g3 g4 : Cx} {h1 h2 h3 h4 : Nat → Cx} {K1 K2 : R} (hK : R.Le (R.ofQ 0) (K1 + K2))
    (p12 : ∀ n, R.Le (R.abs (normSq g1 * normSq g2 + -(normSq (h1 n) * normSq (h2 n)))) (K1 * R.ofQ (invSucc n)))
    (p34 : ∀ n, R.Le (R.abs (normSq g3 * normSq g4 + -(normSq (h3 n) * normSq (h4 n)))) (K2 * R.ofQ (invSucc n)))
    (hle : ∀ n, R.Le (normSq (h1 n) * normSq (h2 n)) (normSq (h3 n) * normSq (h4 n))) :
    R.Le (normSq g1 * normSq g2) (normSq g3 * normSq g4) := by
  refine le_of_small_R hK fun n => ?_
  refine R.le_trans (rabsd_le _ (normSq (h1 n) * normSq (h2 n))) (R.le_trans (R.add_le_add (hle n) (p12 n)) ?_)
  refine R.le_trans (R.add_le_add (R.le_trans (rabsd_le' (normSq g3 * normSq g4) _)
    (R.add_le_add (R.le_refl _) (p34 n))) (R.le_refl _)) (R.le_of_eqv ?_)
  exact RE.eqv [normSq g3 * normSq g4, K1, K2, R.ofQ (invSucc n)]
    (e1 := .add (.add (.var 0) (.mul (.var 2) (.var 3))) (.mul (.var 1) (.var 3)))
    (e2 := .add (.var 0) (.mul (.add (.var 1) (.var 2)) (.var 3))) fun v => by qrpr

theorem le_add_r (x : R) {y : R} (hy : R.Le (R.ofQ 0) y) : R.Le x (x + y) :=
  R.le_of_eqv_of_le (RE.eqv [x] (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by qrpr)
    (R.add_le_add (R.le_refl _) hy)

theorem le_add_l {x : R} (y : R) (hx : R.Le (R.ofQ 0) x) : R.Le y (x + y) :=
  R.le_of_eqv_of_le (RE.eqv [y] (e1 := .var 0) (e2 := .add (.const 0) (.var 0)) fun v => by qrpr)
    (R.add_le_add hx (R.le_refl _))

theorem kpos {B C : R} (hB : R.Le (R.ofQ 0) B) (hC : R.Le (R.ofQ 0) C) :
    R.Le (R.ofQ 0) ((B + (B + C)) * C * (B * B) + (B + C) * (B + C) * ((B + (B + C)) * C)) :=
  R.add_nn (R.mul_nonneg (R.mul_nonneg (R.add_nn hB (R.add_nn hB hC)) hC) (R.mul_nonneg hB hB))
    (R.mul_nonneg (R.mul_nonneg (R.add_nn hB hC) (R.add_nn hB hC)) (R.mul_nonneg (R.add_nn hB (R.add_nn hB hC)) hC))

/-- **`|Γ(a+iy)|²·Γ(b)² ≤ |Γ(b+iy′)|²·Γ(a)²`** for `0 < a ≤ b`, `y′² = y²`. -/
theorem gam_hratio {j S : Nat} {u v : Cx} (hdu : R.Le (R.ofQ (invSucc (2 * j + 1))) u.re)
    (hdv : R.Le (R.ofQ (invSucc (2 * j + 1))) v.re) (hdur : R.Le (R.ofQ (invSucc (2 * j + 1))) (ofR u.re).re)
    (hdvr : R.Le (R.ofQ (invSucc (2 * j + 1))) (ofR v.re).re) (hSu : R.Le (norm u) (R.ofQ (mq S)))
    (hSv : R.Le (norm v) (R.ofQ (mq S))) (hSur : R.Le (norm (ofR u.re)) (R.ofQ (mq S)))
    (hSvr : R.Le (norm (ofR v.re)) (R.ofQ (mq S))) (h1 : R.Le u.re v.re)
    (him : R.Eqv (v.im * v.im) (u.im * u.im)) :
    R.Le (normSq (Gam (2 * j + 1) S u hdu hSu) * normSq (Gam (2 * j + 1) S (ofR v.re) hdvr hSvr))
      (normSq (Gam (2 * j + 1) S v hdv hSv) * normSq (Gam (2 * j + 1) S (ofR u.re) hdur hSur)) := by
  have c0 : ∀ (w : Cx) (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re) (hS : R.Le (norm w) (R.ofQ (mq S))),
      R.Le (R.ofQ 0) (R.ofQ (mq 4) * norm (Gam (2 * j + 1) (S + 2) (ofR (w.re + R.ofQ (mq 2))) (zs2 hd) (ns2 hS))) :=
    fun _ _ _ => R.mul_nonneg (R.ofQ_le (ofInt_nonneg 4)) (norm_nonneg _)
  have C1 := c0 u hdu hSu
  have C2 := c0 _ hdvr hSvr
  have C3 := c0 v hdv hSv
  have C4 := c0 _ hdur hSur
  have w1 : ∀ {a b : R} (n : Nat), R.Le (R.ofQ 0) b → R.Le (a * R.ofQ (invSucc n)) ((a + b) * R.ofQ (invSucc n)) :=
    fun n hb => R.mul_le_mul_nonneg (le_add_r _ hb) (R.ofQ_le (invSucc_nonneg n))
  have w2 : ∀ {a b : R} (n : Nat), R.Le (R.ofQ 0) a → R.Le (b * R.ofQ (invSucc n)) ((a + b) * R.ofQ (invSucc n)) :=
    fun n ha => R.mul_le_mul_nonneg (le_add_l _ ha) (R.ofQ_le (invSucc_nonneg n))
  have B12 := R.add_nn (norm_nonneg (Gam (2 * j + 1) S u hdu hSu)) (norm_nonneg (Gam (2 * j + 1) S (ofR v.re) hdvr hSvr))
  have B34 := R.add_nn (norm_nonneg (Gam (2 * j + 1) S v hdv hSv)) (norm_nonneg (Gam (2 * j + 1) S (ofR u.re) hdur hSur))
  refine lim4 (R.add_nn (kpos B12 (R.add_nn C1 C2)) (kpos B34 (R.add_nn C3 C4)))
    (fun n => pair_close (R.add_nn C1 C2) (le_add_r _ (norm_nonneg _)) (le_add_l _ (norm_nonneg _))
      (R.le_trans (gauss_rate hdu hSu n) (w1 n C2)) (R.le_trans (gauss_rate hdvr hSvr n) (w2 n C1)))
    (fun n => pair_close (R.add_nn C3 C4) (le_add_r _ (norm_nonneg _)) (le_add_l _ (norm_nonneg _))
      (R.le_trans (gauss_rate hdv hSv n) (w1 n C4)) (R.le_trans (gauss_rate hdur hSur n) (w2 n C3)))
    (fun n => gn_le hdu hdv hdur hdvr h1 him n)

end Cx

end TDLean.Constructive
