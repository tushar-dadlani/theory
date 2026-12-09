import TDLean.Millennium.BSDRVZP1
import TDLean.Millennium.BSDRVZP2

/-!
# Route T, M1, piece (b3), part 2: the estimates for the `K_{1/2}` terms `β_m f_{α_j, β_m}`, choice-free

For rows `α_j ≥ (j+1)/(D+1)` and frequencies `β_m = (m+1)/(E+1)` (`BSDRVZP1.rpB`), with
`f_{α,β}(t) = e^{−t/2 − π(α²eᵗ + β²e^{−t})}` (`rkf`):

* **`rk_gdec`**: `y ≥ a q`, `q² K = 1` ⟹ `e^{−y} a² ≤ 4K` (from `e^{−Y} Y² ≤ 4`);
* **`rk_box`** (domination on the box, for `sdc_lim`): `β_m f_{α_j, β_m}(s) ≤ K_F(D, E, N) (j+1)^{−2} (m+1)^{−2}` for
  `|s| ≤ N`;
* **`rk_ebd`** (the values): `e^{−2π α_j β_m} ≤ K_C(D, E) (j+1)^{−2} (m+1)^{−2}`, so `Σ_{j,m} e^{−2π α_j β_m}` converges
  absolutely with explicit tails, geometric decay being replaced by the cruder `(j+1)^{−2}(m+1)^{−2}` that the
  `DBound` series library uses;
* **`rkKf_lip`, `rkf_lip`**: Lipschitz bounds for the exponent and for `f` on `[−N, N]`, and hence
  **`rk_term_uci`**: the clamped term `t ↦ φ β f_{α,β}(clM N t)` is uniformly continuous with an explicit
  modulus (no existential: the moduli of infinitely many terms must be given as one function).

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.BSD.RVZ

open TDLean.Constructive TDLean.Constructive.Cx Q

set_option linter.style.longLine false
set_option linter.unusedSimpArgs false

theorem rk_ofQ_mul (a b : Q) : R.Eqv (R.ofQ (a * b)) (R.ofQ a * R.ofQ b) :=
  RE.eqv [] (e1 := .const (a * b)) (e2 := .mul (.const a) (.const b)) fun v => by rkq

/-- **Gaussian decay at a rational rate**: `y ≥ a q` and `q² K = 1` give `e^{−y} a² ≤ 4K`. -/
theorem rk_gdec {y : R} {q : Q} {Kq a : Nat} (hq0 : Q.Le 0 q) (hq : Q.Eqv (q * q * mq Kq) 1)
    (hy : R.Le (R.ofQ (mq a * q)) y) :
    R.Le (R.exp (-y) * (R.ofQ (mq a) * R.ofQ (mq a))) (R.ofQ (mq (4 * Kq))) := by
  have hY0 : R.Le (R.ofQ 0) (R.ofQ (mq a * q)) :=
    R.le_of_le_of_eqv (R.mul_nonneg (rv_mq_nn a) (R.ofQ_le hq0)) (R.eqv_symm (rk_ofQ_mul _ _))
  have s := rv_expneg_sq hY0
  have m1 : R.Le (R.exp (-y)) (R.exp (-(R.ofQ (mq a * q)))) := R.exp_mono (R.neg_le_neg hy)
  have e : R.Eqv (R.ofQ (mq a) * R.ofQ (mq a)) (R.ofQ (mq a * q) * R.ofQ (mq a * q) * R.ofQ (mq Kq)) := by
    refine R.eqv_trans (RE.eqv [] (e1 := .mul (.const (mq a)) (.const (mq a))) (e2 := .const (mq a * mq a * 1)) fun v => by rkq) ?_
    refine R.eqv_trans (R.ofQ_eqv (Q.mul_respects (Q.eqv_refl _) (Q.eqv_symm hq))) ?_
    exact RE.eqv [] (e1 := .const (mq a * mq a * (q * q * mq Kq)))
      (e2 := .mul (.mul (.const (mq a * q)) (.const (mq a * q))) (.const (mq Kq))) fun v => by rkq
  refine R.le_trans (R.mul_le_mul_nonneg m1 (R.mul_nonneg (rv_mq_nn a) (rv_mq_nn a))) ?_
  refine R.le_trans (R.le_of_eqv (R.eqv_trans (R.mul_respects (R.eqv_refl _) e) ?_))
    (R.le_trans (R.mul_le_mul_nonneg s (rv_mq_nn Kq)) (R.le_of_eqv (rv_mqmul 4 Kq)))
  exact RE.eqv [R.exp (-(R.ofQ (mq a * q))), R.ofQ (mq a * q), R.ofQ (mq Kq)]
    (e1 := .mul (.var 0) (.mul (.mul (.var 1) (.var 1)) (.var 2)))
    (e2 := .mul (.mul (.var 0) (.mul (.var 1) (.var 1))) (.var 2)) fun v => by rkq

/-- `n ≤ n²` for the square of a natural `≥ 1`, in the form needed below. -/
theorem rk_sq_le (i : Nat) : R.Le (R.ofQ (mq (i + 1)) * R.ofQ (mq (i + 1)))
    (R.ofQ (mq ((i + 1) * (i + 1))) * R.ofQ (mq ((i + 1) * (i + 1)))) := by
  refine R.le_trans (R.le_of_eqv (rv_mqmul _ _)) (R.le_trans (rv_mq_mono ?_) (R.le_of_eqv (R.eqv_symm (rv_mqmul _ _))))
  exact Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.succ_pos i) (Nat.succ_pos i))

/-- The constant `q² K = 1` for `q = 1/((a+1)(b+1)(c+1))`, `K = ((a+1)(b+1)(c+1))²`. -/
theorem rk_q3 (a b c : Nat) : Q.Eqv (invSucc a * invSucc b * invSucc c * (invSucc a * invSucc b * invSucc c) *
    mq ((a + 1) * (b + 1) * (c + 1) * ((a + 1) * (b + 1) * (c + 1)))) 1 := by
  unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl]; push_cast; ring

theorem rk_q2 (a b : Nat) : Q.Eqv (invSucc a * invSucc b * (invSucc a * invSucc b) *
    mq ((a + 1) * (b + 1) * ((a + 1) * (b + 1)))) 1 := by
  unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl]; push_cast; ring

theorem rk_q3_nn (a b c : Nat) : Q.Le 0 (invSucc a * invSucc b * invSucc c) := by
  unfold Q.Le; simp only [mul_num, mul_den, invSucc, show (0 : Q).num = 0 from rfl]; push_cast; omega

theorem rk_q2_nn (a b : Nat) : Q.Le 0 (invSucc a * invSucc b) := by
  unfold Q.Le; simp only [mul_num, mul_den, invSucc, show (0 : Q).num = 0 from rfl]; push_cast; omega

/-- `K_α = ((D+1)(D+1)(e^N+1))²`. -/
abbrev rkKa (D N : Nat) : Nat := (D + 1) * (D + 1) * (eB N + 1) * ((D + 1) * (D + 1) * (eB N + 1))

/-- **The box constant** `K_F = e^N · 4K_α · 4K_β`. -/
abbrev rkKF (D E N : Nat) : Nat := eB N * (4 * rkKa D N) * (4 * rkKa E N)

/-- **The value constant** `K_C = 4((D+1)(E+1))²`. -/
abbrev rkKC (D E : Nat) : Nat := 4 * ((D + 1) * (E + 1) * ((D + 1) * (E + 1)))

theorem rk_ofR_sub (x y : R) : Eqv (ofR (x + -y)) (ofR x + -ofR y) :=
  ⟨R.eqv_refl _, RE.eqv [] (e1 := .const 0) (e2 := .add (.const 0) (.neg (.const 0))) fun v => by rkq⟩

/-- `ab ≤ π a b` for `ab ≥ 0`. -/
theorem rk_le_pi2 {a b : R} (h : R.Le (R.ofQ 0) (a * b)) : R.Le (a * b) (R.pi * a * b) :=
  R.le_trans (rv_le_pi_mul h) (R.le_of_eqv (RE.eqv [R.pi, a, b] (e1 := .mul (.var 0) (.mul (.var 1) (.var 2)))
    (e2 := .mul (.mul (.var 0) (.var 1)) (.var 2)) fun v => by rkq))

theorem rpB_nn (E m : Nat) : R.Le (R.ofQ 0) (rpB E m) :=
  R.le_of_le_of_eqv (R.mul_nonneg (rv_mq_nn _) (R.ofQ_le (invSucc_nonneg E))) (R.eqv_symm (rk_ofQ_mul _ _))

theorem rpB_le (E m : Nat) : R.Le (rpB E m) (R.ofQ (mq (m + 1))) :=
  R.le_trans (R.le_of_eqv (rk_ofQ_mul _ _)) (R.le_trans (R.mul_le_mul_left' (rv_mq_nn _) (R.ofQ_le (invSucc_le_one E)))
    (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq (m + 1))) (.const 1)) (e2 := .const (mq (m + 1))) fun v => by rkq)))

section
variable {α : R} {D E j m : Nat} (hα : R.Le (R.ofQ (mq (j + 1) * invSucc D)) α)
include hα

theorem rk_alpha_nn : R.Le (R.ofQ 0) α :=
  R.le_trans (R.le_of_le_of_eqv (R.mul_nonneg (rv_mq_nn _) (R.ofQ_le (invSucc_nonneg D))) (R.eqv_symm (rk_ofQ_mul _ _))) hα

/-- **Domination on the box**: `β_m f_{α, β_m}(s) ≤ K_F (j+1)^{−2} (m+1)^{−2}` for `|s| ≤ N`. -/
theorem rk_box {N : Nat} {s : R} (hs : R.Le (R.abs s) (R.ofQ (mq N))) :
    R.Le (rpB E m * rkf α (rpB E m) s) (R.ofQ (mq (rkKF D E N)) * (rvrp j * rvrp m)) := by
  have hα0 := rk_alpha_nn hα
  have hb := exp_two_bounds hs
  have hb' := exp_two_bounds (R.le_of_eqv_of_le (TDLean.Constructive.R.abs_neg_eqv s) hs)
  -- the three factors
  have bh : R.Le (R.exp (-(rkh * s))) (R.ofQ (mq (eB N))) := rv_exp_le (rv_neg_bd (rv_half_bd hs))
  -- `e^{−π α² eˢ} ≤ 4K_α (j+1)^{−2}`
  have ya : R.Le (R.ofQ (mq ((j + 1) * (j + 1)) * (invSucc D * invSucc D * invSucc (eB N)))) (R.pi * (α * α) * R.exp s) := by
    have c0 : R.Le (R.ofQ 0) (R.ofQ (mq (j + 1) * invSucc D)) :=
      R.le_of_le_of_eqv (R.mul_nonneg (rv_mq_nn _) (R.ofQ_le (invSucc_nonneg D))) (R.eqv_symm (rk_ofQ_mul _ _))
    have h2 := rmul_le2 hα hα hα0 c0
    have h3 := rmul_le2 h2 hb.1 (R.mul_nonneg hα0 hα0) (R.ofQ_le (invSucc_nonneg _))
    refine R.le_trans (R.le_of_eqv ?_) (R.le_trans h3 (rk_le_pi2 (R.mul_nonneg (R.mul_nonneg hα0 hα0) (R.exp_nonneg s))))
    exact RE.eqv [] (e1 := .const (mq ((j + 1) * (j + 1)) * (invSucc D * invSucc D * invSucc (eB N))))
      (e2 := .mul (.mul (.const (mq (j + 1) * invSucc D)) (.const (mq (j + 1) * invSucc D))) (.const (invSucc (eB N)))) fun v => by rkq
  have ga := rk_gdec (rk_q3_nn D D (eB N)) (rk_q3 D D (eB N)) ya
  have ba : R.Le (R.exp (-(R.pi * (α * α) * R.exp s))) (R.ofQ (mq (4 * rkKa D N)) * rvrp j) :=
    rv_div_rp (R.le_trans (R.mul_le_mul_left' (R.exp_nonneg _) (rk_sq_le j)) ga)
  -- `β e^{−π β² e^{−s}} ≤ 4K_β (m+1)^{−2}`
  have yb : R.Le (R.ofQ (mq ((m + 1) * (m + 1)) * (invSucc E * invSucc E * invSucc (eB N))))
      (R.pi * (rpB E m * rpB E m * R.exp (-s))) := by
    have h3 := R.mul_le_mul_left' (R.mul_nonneg (rpB_nn E m) (rpB_nn E m)) hb'.1
    refine R.le_trans (R.le_of_eqv ?_) (R.le_trans h3 (rv_le_pi_mul (R.mul_nonneg (R.mul_nonneg (rpB_nn E m) (rpB_nn E m)) (R.exp_nonneg _))))
    unfold rpB
    exact RE.eqv [] (e1 := .const (mq ((m + 1) * (m + 1)) * (invSucc E * invSucc E * invSucc (eB N))))
      (e2 := .mul (.mul (.const (mq (m + 1) * invSucc E)) (.const (mq (m + 1) * invSucc E))) (.const (invSucc (eB N)))) fun v => by rkq
  have gb := rk_gdec (rk_q3_nn E E (eB N)) (rk_q3 E E (eB N)) yb
  have bb : R.Le (rpB E m * R.exp (-(R.pi * (rpB E m * rpB E m * R.exp (-s))))) (R.ofQ (mq (4 * rkKa E N)) * rvrp m) := by
    have q1 : R.Le (rpB E m * (R.ofQ (mq (m + 1)) * R.ofQ (mq (m + 1))))
        (R.ofQ (mq ((m + 1) * (m + 1))) * R.ofQ (mq ((m + 1) * (m + 1)))) := by
      refine R.le_trans (R.mul_le_mul_nonneg (rpB_le E m) (R.mul_nonneg (rv_mq_nn _) (rv_mq_nn _))) ?_
      refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq (m + 1))) (.mul (.const (mq (m + 1))) (.const (mq (m + 1)))))
        (e2 := .const (mq ((m + 1) * ((m + 1) * (m + 1))))) fun v => by rkq)) (R.le_trans (rv_mq_mono ?_) (R.le_of_eqv (R.eqv_symm (rv_mqmul _ _))))
      exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (Nat.succ_pos m))
    have q2 := R.le_trans (R.mul_le_mul_left' (R.exp_nonneg (-(R.pi * (rpB E m * rpB E m * R.exp (-s))))) q1) gb
    refine rv_div_rp (R.le_trans (R.le_of_eqv ?_) q2)
    exact RE.eqv [rpB E m, R.exp (-(R.pi * (rpB E m * rpB E m * R.exp (-s)))), R.ofQ (mq (m + 1))]
      (e1 := .mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 2))) (e2 := .mul (.var 1) (.mul (.var 0) (.mul (.var 2) (.var 2)))) fun v => by rkq
  -- assemble
  refine R.le_trans (R.le_of_eqv (R.eqv_trans (R.mul_respects (R.eqv_refl _) (rp_e4 α s _)) ?_))
    (R.le_trans (rmul_le2 (rmul_le2 bh ba (rv_mq_nn _) (R.exp_nonneg _)) bb
      (R.mul_nonneg (rv_mq_nn _) (R.mul_nonneg (rv_mq_nn _) (R.rpow_nonneg _ _))) (R.mul_nonneg (rpB_nn E m) (R.exp_nonneg _))) (R.le_of_eqv ?_))
  · exact RE.eqv [rpB E m, R.exp (-(rkh * s)), R.exp (-(R.pi * (α * α) * R.exp s)), R.exp (-(R.pi * (rpB E m * rpB E m * R.exp (-s))))]
      (e1 := .mul (.var 0) (.mul (.mul (.var 1) (.var 2)) (.var 3))) (e2 := .mul (.mul (.var 1) (.var 2)) (.mul (.var 0) (.var 3))) fun v => by rkq
  · exact RE.eqv [rvrp j, rvrp m] (e1 := .mul (.mul (.const (mq (eB N))) (.mul (.const (mq (4 * rkKa D N))) (.var 0)))
        (.mul (.const (mq (4 * rkKa E N))) (.var 1)))
      (e2 := .mul (.const (mq (rkKF D E N))) (.mul (.var 0) (.var 1))) fun v => by rkq

/-- **The values decay**: `e^{−2π α_j β_m} ≤ K_C (j+1)^{−2} (m+1)^{−2}`. -/
theorem rk_ebd : R.Le (R.exp (-rkc α (rpB E m))) (R.ofQ (mq (rkKC D E)) * (rvrp j * rvrp m)) := by
  have hα0 := rk_alpha_nn hα
  have y : R.Le (R.ofQ (mq ((j + 1) * (m + 1)) * (invSucc D * invSucc E))) (rkc α (rpB E m)) := by
    have c0 : R.Le (R.ofQ 0) (R.ofQ (mq (j + 1) * invSucc D)) :=
      R.le_of_le_of_eqv (R.mul_nonneg (rv_mq_nn _) (R.ofQ_le (invSucc_nonneg D))) (R.eqv_symm (rk_ofQ_mul _ _))
    have h2 := R.mul_le_mul_nonneg hα (rpB_nn E m)
    have h3 : R.Le (α * rpB E m) (rkc α (rpB E m)) := by
      have hp := R.mul_nonneg hα0 (rpB_nn E m)
      have hq := rv_le_pi_mul hp
      refine R.le_trans hq (R.le_trans (R.le_of_eqv (RE.eqv [R.pi * (α * rpB E m)] (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by rkq))
        (R.le_trans (R.add_le_add (R.le_refl _) (R.mul_nonneg rv_pi_nn hp)) (R.le_of_eqv ?_)))
      unfold rkc
      exact RE.eqv [R.pi * (α * rpB E m)] (e1 := .add (.var 0) (.var 0)) (e2 := .mul (.const (mq 2)) (.var 0)) fun v => by rkq
    refine R.le_trans (R.le_of_eqv ?_) (R.le_trans h2 h3)
    unfold rpB
    exact RE.eqv [] (e1 := .const (mq ((j + 1) * (m + 1)) * (invSucc D * invSucc E)))
      (e2 := .mul (.const (mq (j + 1) * invSucc D)) (.const (mq (m + 1) * invSucc E))) fun v => by rkq
  have g := rk_gdec (rk_q2_nn D E) (rk_q2 D E) y
  have g1 : R.Le (R.exp (-rkc α (rpB E m)) * (R.ofQ (mq (j + 1)) * R.ofQ (mq (j + 1))) * (R.ofQ (mq (m + 1)) * R.ofQ (mq (m + 1))))
      (R.ofQ (mq (rkKC D E))) := by
    refine R.le_trans (R.le_of_eqv ?_) g
    exact RE.eqv [R.exp (-rkc α (rpB E m))] (e1 := .mul (.mul (.var 0) (.mul (.const (mq (j + 1))) (.const (mq (j + 1)))))
        (.mul (.const (mq (m + 1))) (.const (mq (m + 1)))))
      (e2 := .mul (.var 0) (.mul (.const (mq ((j + 1) * (m + 1)))) (.const (mq ((j + 1) * (m + 1)))))) fun v => by rkq
  have g2 := rv_div_rp g1
  have g3 : R.Le (R.exp (-rkc α (rpB E m)) * (R.ofQ (mq (j + 1)) * R.ofQ (mq (j + 1)))) (R.ofQ (mq (rkKC D E)) * rvrp m) := g2
  refine R.le_trans (rv_div_rp (m := j) g3) (R.le_of_eqv ?_)
  exact RE.eqv [rvrp j, rvrp m] (e1 := .mul (.mul (.const (mq (rkKC D E))) (.var 1)) (.var 0))
    (e2 := .mul (.const (mq (rkKC D E))) (.mul (.var 0) (.var 1))) fun v => by rkq

end

/-! ## Lipschitz bounds and explicit moduli -/

section
variable {α β : R} {A : Nat} (hα : R.Le (R.abs α) (R.ofQ (mq A))) (hβ : R.Le (R.abs β) (R.ofQ (mq A)))
include hα hβ

/-- **The exponent is Lipschitz** on `[−N, N]`: `|K(x) − K(y)| ≤ (1 + 4 S_b) |x − y|`. -/
theorem rkKf_lip {N : Nat} {x y : R} (hx : R.Le (R.abs x) (R.ofQ (mq N))) (hy : R.Le (R.abs y) (R.ofQ (mq N))) :
    R.Le (R.abs (rkKf α β x + -rkKf α β y)) (R.ofQ (mq (1 + 4 * rkSb A N)) * R.abs (x + -y)) := by
  have l1 := R.exp_lip hx hy
  have l2 := R.exp_lip (R.le_of_eqv_of_le (TDLean.Constructive.R.abs_neg_eqv x) hx) (R.le_of_eqv_of_le (TDLean.Constructive.R.abs_neg_eqv y) hy)
  have d2 : R.Eqv (R.abs (-x + -(-y))) (R.abs (x + -y)) :=
    R.eqv_trans (R.abs_respects (RE.eqv [x, y] (e1 := .add (.neg (.var 0)) (.neg (.neg (.var 1))))
      (e2 := .neg (.add (.var 0) (.neg (.var 1)))) fun v => by rkq)) (TDLean.Constructive.R.abs_neg_eqv _)
  have e : R.Eqv (rkKf α β x + -rkKf α β y)
      (-(rkh * (x + -y)) + -(R.pi * (α * α * (R.exp x + -R.exp y) + β * β * (R.exp (-x) + -R.exp (-y))))) := by
    unfold rkKf rkS
    exact RE.eqv [rkh, x, y, R.pi, α, β, R.exp x, R.exp y, R.exp (-x), R.exp (-y)]
      (e1 := .add (.add (.neg (.mul (.var 0) (.var 1))) (.neg (.mul (.var 3) (.add (.mul (.mul (.var 4) (.var 4)) (.var 6)) (.mul (.mul (.var 5) (.var 5)) (.var 8))))))
        (.neg (.add (.neg (.mul (.var 0) (.var 2))) (.neg (.mul (.var 3) (.add (.mul (.mul (.var 4) (.var 4)) (.var 7)) (.mul (.mul (.var 5) (.var 5)) (.var 9))))))))
      (e2 := .add (.neg (.mul (.var 0) (.add (.var 1) (.neg (.var 2)))))
        (.neg (.mul (.var 3) (.add (.mul (.mul (.var 4) (.var 4)) (.add (.var 6) (.neg (.var 7)))) (.mul (.mul (.var 5) (.var 5)) (.add (.var 8) (.neg (.var 9))))))))
      fun v => by rkq
  have l2' : R.Le (R.abs (R.exp (-x) + -R.exp (-y))) (R.ofQ (mq (Cbd (N + 2))) * R.abs (x + -y)) :=
    R.le_trans l2 (R.le_of_eqv (R.mul_respects (R.eqv_refl _) d2))
  have hAA : R.Le (R.abs (α * α)) (R.ofQ (mq (A * A))) := rkb_mul hα hα
  have hBB : R.Le (R.abs (β * β)) (R.ofQ (mq (A * A))) := rkb_mul hβ hβ
  have t1 : R.Le (R.abs (α * α * (R.exp x + -R.exp y))) (R.ofQ (mq (A * A)) * (R.ofQ (mq (Cbd (N + 2))) * R.abs (x + -y))) :=
    R.le_trans (R.abs_mul_le_of (ofInt_nonneg _) hAA) (R.mul_le_mul_left' (rv_mq_nn _) l1)
  have t2 : R.Le (R.abs (β * β * (R.exp (-x) + -R.exp (-y)))) (R.ofQ (mq (A * A)) * (R.ofQ (mq (Cbd (N + 2))) * R.abs (x + -y))) :=
    R.le_trans (R.abs_mul_le_of (ofInt_nonneg _) hBB) (R.mul_le_mul_left' (rv_mq_nn _) l2')
  have t3 := R.le_trans (R.abs_mul_le_of (ofInt_nonneg _) rk_pi_abs) (R.mul_le_mul_left' (rv_mq_nn 4)
    (R.le_trans (R.abs_add_le _ _) (R.add_le_add t1 t2)))
  have t4 : R.Le (R.abs (rkh * (x + -y))) (R.ofQ 1 * R.abs (x + -y)) :=
    R.abs_mul_le_of (by unfold Q.Le; decide) (R.abs_ofQ_le (by unfold Q.Le Q.abs invSucc; decide))
  refine R.le_of_eqv_of_le (R.abs_respects e) (R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add
    (R.le_of_eqv_of_le (TDLean.Constructive.R.abs_neg_eqv _) t4) (R.le_of_eqv_of_le (TDLean.Constructive.R.abs_neg_eqv _) t3)) (R.le_of_eqv ?_)))
  unfold rkSb
  exact RE.eqv [R.abs (x + -y)] (e1 := .add (.mul (.const 1) (.var 0)) (.mul (.const (mq 4))
      (.add (.mul (.const (mq (A * A))) (.mul (.const (mq (Cbd (N + 2)))) (.var 0)))
        (.mul (.const (mq (A * A))) (.mul (.const (mq (Cbd (N + 2)))) (.var 0))))))
    (e2 := .mul (.const (mq (1 + 4 * (A * A * Cbd (N + 2) + A * A * Cbd (N + 2))))) (.var 0)) fun v => by rkq

/-- The Lipschitz constant of `f` on `[−N, N]`. -/
abbrev rkL (A N : Nat) : Nat := Cbd (N + 4 * rkSb A N + 2) * (1 + 4 * rkSb A N)

/-- **`f` is Lipschitz on `[−N, N]`** with constant `rkL A N`. -/
theorem rkf_lip {N : Nat} {x y : R} (hx : R.Le (R.abs x) (R.ofQ (mq N))) (hy : R.Le (R.abs y) (R.ofQ (mq N))) :
    R.Le (R.abs (rkf α β x + -rkf α β y)) (R.ofQ (mq (rkL A N)) * R.abs (x + -y)) := by
  have l := R.exp_lip (rkKf_bd hα hβ hx) (rkKf_bd hα hβ hy)
  have k := rkKf_lip hα hβ hx hy
  refine R.le_trans l (R.le_trans (R.mul_le_mul_left' (rv_mq_nn _) k) (R.le_of_eqv ?_))
  exact RE.eqv [R.abs (x + -y)] (e1 := .mul (.const (mq (Cbd (N + 4 * rkSb A N + 2)))) (.mul (.const (mq (1 + 4 * rkSb A N))) (.var 0)))
    (e2 := .mul (.const (mq (rkL A N))) (.var 0)) fun v => by rkq

/-- **The clamped term is uniformly continuous**, with the explicit modulus `k ↦ 4A·rkL(A, N)·(k+1)`. -/
theorem rk_term_uci {φ : Cx} (hφ : R.Le (norm φ) (R.ofQ (mq 4))) (N : Nat) :
    UCI (fun t => φ * ofR (β * rkf α β (clM N t))) N (fun k => 4 * (A * rkL A N) * (k + 1)) := by
  refine lip_uci fun t t' => ?_
  have hl := rkf_lip hα hβ (clM_abs N t) (clM_abs N t')
  have hc := R.abs_clampQ_sub (-(mq N)) (mq N) t t'
  have e : Eqv (φ * ofR (β * rkf α β (clM N t)) + -(φ * ofR (β * rkf α β (clM N t'))))
      (φ * ofR (β * (rkf α β (clM N t) + -rkf α β (clM N t')))) := by
    refine eqv_trans ?_ (mul_respects (eqv_refl _) (eqv_symm (ofR_respects (RE.eqv [β, rkf α β (clM N t), rkf α β (clM N t')]
      (e1 := .mul (.var 0) (.add (.var 1) (.neg (.var 2)))) (e2 := .add (.mul (.var 0) (.var 1)) (.neg (.mul (.var 0) (.var 2)))) fun v => by rkq))))
    refine eqv_trans ?_ (mul_respects (eqv_refl _) (eqv_symm (rk_ofR_sub _ _)))
    exact CE.eqv [φ, ofR (β * rkf α β (clM N t)), ofR (β * rkf α β (clM N t'))]
      (e1 := .add (.mul (.var 0) (.var 1)) (.neg (.mul (.var 0) (.var 2))))
      (e2 := .mul (.var 0) (.add (.var 1) (.neg (.var 2)))) (fun v => by cering) (fun v => by cering)
  refine R.le_of_eqv_of_le (norm_respects e) (R.le_trans (norm_mul_le_of hφ) (R.le_trans (R.mul_le_mul_left' (rv_mq_nn 4)
    (R.le_of_eqv_of_le (norm_ofR _) (R.le_trans (R.abs_mul_le_of (ofInt_nonneg _) hβ) (R.mul_le_mul_left' (rv_mq_nn A)
      (R.le_trans hl (R.mul_le_mul_left' (rv_mq_nn _) hc)))))) (R.le_of_eqv ?_)))
  exact RE.eqv [R.abs (t + -t')] (e1 := .mul (.const (mq 4)) (.mul (.const (mq A)) (.mul (.const (mq (rkL A N))) (.var 0))))
    (e2 := .mul (.const (mq (4 * (A * rkL A N)))) (.var 0)) fun v => by rkq

end

end TDLean.Millennium.BSD.RVZ

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rk_ofQ_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rk_ofQ_mul

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rk_gdec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rk_gdec

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rk_sq_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rk_sq_le

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rk_q3' depends on axioms: [propext] -/
#guard_msgs in
#print axioms rk_q3

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rk_q2' depends on axioms: [propext] -/
#guard_msgs in
#print axioms rk_q2

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rk_q3_nn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rk_q3_nn

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rk_q2_nn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rk_q2_nn

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rk_ofR_sub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rk_ofR_sub

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rk_le_pi2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rk_le_pi2

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rpB_nn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rpB_nn

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rpB_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rpB_le

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rk_alpha_nn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rk_alpha_nn

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rk_box' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rk_box

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rk_ebd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rk_ebd

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rkKf_lip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rkKf_lip

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rkf_lip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rkf_lip

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rk_term_uci' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rk_term_uci
