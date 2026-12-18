/-
  TDLean.Constructive.CxEllProd -- **C3-1: the theta product formulas P1, P3 (nome `q²`) and the bilinear
  identity T1**, for all complex arguments, choice-free.

  With the theta functions of `CxEllTheta` (`q = e^{−π}`, `θ̃_k = θ_k(· | q²)`), for all `x, y, a, b : Cx`:
  * **`Cx.ell_P3`**: `θ₃(x)θ₃(y) = θ̃₃(x+y)θ̃₃(x−y) + θ̃₂(x+y)θ̃₂(x−y)`;
  * **`Cx.ell_P1`**: `θ₁(x)θ₁(y) = θ̃₃(x+y)θ̃₂(x−y) − θ̃₂(x+y)θ̃₃(x−y)`;
  * **`Cx.ell_T1`**: `θ₃(0)²·θ₁(a+b)θ₁(a−b) = θ₁(a)²θ₃(b)² − θ₃(a)²θ₁(b)²`.
  Proof of P1/P3 (the `lattice_bi` shape, `CxBSDTh6`): write the product as an iterated sum over `ℤ²`, shear
  `a = d + b` (`Cx.bzs_shift`), swap (`Cx.bzs_fubini`), split `d` by parity (`Cx.bzs_parity`) and shear again
  (`b = c − n`, resp. `b = c − n − 1`); now each term factorises exactly,
  `e^{−π(j_a²+j_b²)/4} e^{i(j_a x + j_b y)} = e^{−πu²/2} e^{iu(x+y)} · e^{−πv²/2} e^{iv(x−y)}` for
  `j_a = u + v`, `j_b = u − v` (`Cx.ellTm_mul`). The generic step is **`Cx.ell_prod`**. The product
  domination comes from `Cx.ellTm_bd` and the shear inequalities (`Cx.ell_sh0`, `Cx.ell_sh1`).
  T1 is ring algebra (`CE.eqv`) on P1 and P3 at `(a, a)`, `(b, b)`, `(0, 0)` and `(a+b, a−b)`, with
  `A_x = θ̃₃(2x)`, `B_x = θ̃₂(2x)`, `α = θ̃₃(0)`, `β = θ̃₂(0)`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxEllTheta

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## The generic product step -/

/-- **Product of two series by the `ℤ²` shear**: if the sheared terms `f(d+b)g(b)` have a product domination and,
after the second shear, factorise as `F₀(c)G₀(n)` (even `d = 2n`, `b = c − n`) and `F₁(c)G₁(n)` (odd `d = 2n+1`,
`b = c + s(n)`), then `(Σf)(Σg) = (ΣF₀)(ΣG₀) + (ΣF₁)(ΣG₁)`. -/
theorem ell_prod {f g F0 G0 F1 G1 : Int → Cx} {Kf Kg K0 K0' K1 K1' A B : Nat}
    (hf : BZD f Kf 0) (hg : BZD g Kg 0) (hF0 : BZD F0 K0 0) (hG0 : BZD G0 K0' 0)
    (hF1 : BZD F1 K1 0) (hG1 : BZD G1 K1' 0)
    (ht : ∀ b d, R.Le (norm (f (d + b) * g b)) ((R.ofQ (mq A) * bRp 0 (zi b)) * (R.ofQ (mq B) * bRp 0 (zi d))))
    (s : Int → Int)
    (hE : ∀ n c, Eqv (f (2 * n + (c + -n)) * g (c + -n)) (F0 c * G0 n))
    (hO : ∀ n c, Eqv (f (2 * n + 1 + (c + s n)) * g (c + s n)) (F1 c * G1 n)) :
    Eqv (bzs f hf * bzs g hg) (bzs F0 hF0 * bzs G0 hG0 + bzs F1 hF1 * bzs G1 hG1) := by
  have hRow : BZD (fun b => bzs (fun a => f a * g b) (zd_mulc (g b) hf)) (cxM (bzs f hf) * Kg) 0 :=
    zd_of_eqv (zd_cmul (bzs f hf) hg) fun b => bzs_mulc (g b) hf (zd_mulc (g b) hf)
  have E1 : Eqv (bzs _ hRow) (bzs f hf * bzs g hg) :=
    eqv_trans (bzs_congr hRow (zd_cmul (bzs f hf) hg) fun b => bzs_mulc (g b) hf (zd_mulc (g b) hf))
      (bzs_cmul _ hg _)
  have E2 : Eqv (bzs _ hRow) (bzs _ (pd_R ht)) :=
    bzs_congr _ _ fun b => eqv_symm (bzs_shift (zd_mulc (g b) hf) b (pd_row ht b))
  have E3 := bzs_fubini ht (pd_row ht) (pd_col ht) (pd_R ht) (pd_C ht)
  have hEv := zd_comp (pd_C ht) (fun n => 2 * n) zi_two
  have hOd := zd_comp (pd_C ht) (fun n => 2 * n + 1) zi_two1
  have E4 := bzs_parity (pd_C ht) hEv hOd
  have C0 : ∀ n, Eqv (bzs (fun b => f (2 * n + b) * g b) (pd_col ht (2 * n))) (bzs F0 hF0 * G0 n) := fun n => by
    have h' : BZD (fun c => f (2 * n + (c + -n)) * g (c + -n)) _ 0 := zd_of_eqv (zd_mulc (G0 n) hF0) (hE n)
    have sh := bzs_shift (pd_col ht (2 * n)) (-n) h'
    exact eqv_trans (eqv_symm sh) (eqv_trans (bzs_congr h' (zd_mulc (G0 n) hF0) (hE n)) (bzs_mulc _ hF0 _))
  have C1 : ∀ n, Eqv (bzs (fun b => f (2 * n + 1 + b) * g b) (pd_col ht (2 * n + 1))) (bzs F1 hF1 * G1 n) :=
    fun n => by
    have h' : BZD (fun c => f (2 * n + 1 + (c + s n)) * g (c + s n)) _ 0 := zd_of_eqv (zd_mulc (G1 n) hF1) (hO n)
    have sh := bzs_shift (pd_col ht (2 * n + 1)) (s n) h'
    exact eqv_trans (eqv_symm sh) (eqv_trans (bzs_congr h' (zd_mulc (G1 n) hF1) (hO n)) (bzs_mulc _ hF1 _))
  have E5 : Eqv (bzs _ hEv) (bzs F0 hF0 * bzs G0 hG0) :=
    eqv_trans (bzs_congr hEv (zd_cmul _ hG0) C0) (bzs_cmul _ hG0 _)
  have E6 : Eqv (bzs _ hOd) (bzs F1 hF1 * bzs G1 hG1) :=
    eqv_trans (bzs_congr hOd (zd_cmul _ hG1) C1) (bzs_cmul _ hG1 _)
  exact eqv_trans (eqv_symm E1) (eqv_trans E2 (eqv_trans E3 (eqv_trans E4 (add_respects E5 E6))))

/-! ## Product dominations -/

theorem ell_sh1 (b d : Int) :
    (((zi b : Nat) : Int) + 1) * (((zi b : Nat) : Int) + 1) + (((zi d : Nat) : Int) + 1) * (((zi d : Nat) : Int) + 1)
      ≤ 16 * (((2 * (d + b) + 1) * (2 * (d + b) + 1) + 1) + ((2 * b + 1) * (2 * b + 1) + 1)) := by
  have h := shear_le b d
  generalize (((zi b : Nat) : Int) + 1) * (((zi b : Nat) : Int) + 1) = X at *
  generalize (((zi d : Nat) : Int) + 1) * (((zi d : Nat) : Int) + 1) = Y at *
  generalize (2 * (d + b) + 1) * (2 * (d + b) + 1) = U at *
  generalize (2 * b + 1) * (2 * b + 1) = V at *
  omega

theorem ell_sh0 (b d : Int) :
    (((zi b : Nat) : Int) + 1) * (((zi b : Nat) : Int) + 1) + (((zi d : Nat) : Int) + 1) * (((zi d : Nat) : Int) + 1)
      ≤ 16 * (((2 * (d + b)) * (2 * (d + b)) + 1) + ((2 * b) * (2 * b) + 1)) := by
  have g1 := zi_sq_le2 b
  have g2 := zi_sq_le2 d
  have f1 := bsq_nn (d + 2 * b)
  have f2 := bsq_nn (d + b)
  have f3 := bsq_nn d
  have f4 := bsq_nn b
  generalize (((zi b : Nat) : Int) + 1) * (((zi b : Nat) : Int) + 1) = X at *
  generalize (((zi d : Nat) : Int) + 1) * (((zi d : Nat) : Int) + 1) = Y at *
  have e1 : (d + 2 * b) * (d + 2 * b) = d * d + 4 * (d * b) + 4 * (b * b) := by iring
  have e2 : (2 * (d + b)) * (2 * (d + b)) = 4 * (d * d) + 8 * (d * b) + 4 * (b * b) := by iring
  have e3 : (2 * b) * (2 * b) = 4 * (b * b) := by iring
  have e4 : (d + b) * (d + b) = d * d + 2 * (d * b) + b * b := by iring
  omega

/-- **The sheared product domination** from termwise Gaussian bounds and a shear inequality. -/
theorem ell_ht {f g : Int → Cx} {φ ψ : Int → Int} {C1 C2 : Nat}
    (hf : ∀ n, R.Le (norm (f n)) (R.ofQ (mq C1) * norm (gq (R.ofQ (invSucc 7)) (φ n * φ n + 1))))
    (hg : ∀ n, R.Le (norm (g n)) (R.ofQ (mq C2) * norm (gq (R.ofQ (invSucc 7)) (ψ n * ψ n + 1))))
    (hsh : ∀ b d, (((zi b : Nat) : Int) + 1) * (((zi b : Nat) : Int) + 1)
      + (((zi d : Nat) : Int) + 1) * (((zi d : Nat) : Int) + 1)
      ≤ 16 * ((φ (d + b) * φ (d + b) + 1) + (ψ b * ψ b + 1))) (b d : Int) :
    R.Le (norm (f (d + b) * g b))
      ((R.ofQ (mq (C1 * C2 * latKP 7)) * bRp 0 (zi b)) * (R.ofQ (mq (latKP 7)) * bRp 0 (zi d))) := by
  have y0 : R.Le (R.ofQ 0) (R.ofQ (invSucc 7)) := R.ofQ_le (invSucc_nonneg 7)
  have h1 := R.le_trans (norm_mul_le (f (d + b)) (g b)) (rmul_le2 (hf (d + b)) (hg b)
    (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _)) (norm_nonneg _))
  have hG : R.Le (norm (gq (R.ofQ (invSucc 7)) (φ (d + b) * φ (d + b) + 1)) * norm (gq (R.ofQ (invSucc 7)) (ψ b * ψ b + 1)))
      (norm (pt (R.ofQ (invSucc 15) * R.ofQ (invSucc 7)) (zi b)) * norm (pt (R.ofQ (invSucc 15) * R.ofQ (invSucc 7)) (zi d))) :=
    R.le_of_eqv_of_le (R.eqv_trans (R.mul_respects (norm_ofR _) (R.eqv_refl _))
    (R.eqv_trans (R.eqv_symm (norm_ofR_mul _ _)) (norm_respects (gq_mul _ _ _)))) (gq_le_pt2 y0 (hsh b d))
  have hP := rmul_le2 (lat_dP ell_hy7 (zi b)) (lat_dP ell_hy7 (zi d))
    (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.rpow_nonneg _ _)) (norm_nonneg _)
  generalize norm (gq (R.ofQ (invSucc 7)) (φ (d + b) * φ (d + b) + 1)) = G1 at h1 hG
  generalize norm (gq (R.ofQ (invSucc 7)) (ψ b * ψ b + 1)) = G2 at h1 hG
  refine R.le_trans h1 (R.le_trans (R.le_of_eqv (RE.eqv [G1, G2]
    (e1 := .mul (.mul (.const (mq C1)) (.var 0)) (.mul (.const (mq C2)) (.var 1)))
    (e2 := .mul (.const (mq (C1 * C2))) (.mul (.var 0) (.var 1))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt
      simp only [mul_num, mul_den, Int.natCast_mul]; push_cast; iring))
    (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.le_trans hG hP)) (R.le_of_eqv ?_)))
  exact RE.eqv [bRp 0 (zi b), bRp 0 (zi d)]
    (e1 := .mul (.const (mq (C1 * C2))) (.mul (.mul (.const (mq (latKP 7))) (.var 0))
      (.mul (.const (mq (latKP 7))) (.var 1))))
    (e2 := .mul (.mul (.const (mq (C1 * C2 * latKP 7))) (.var 0)) (.mul (.const (mq (latKP 7))) (.var 1)))
    fun v => by
      simp only [RE.ev]; generalize latKP 7 = K; unfold Q.Eqv mq ofInt
      simp only [mul_num, mul_den, Int.natCast_mul]; push_cast; iring

/-! ## Products of terms -/

theorem ell4_alg (g1 p1 g2 p2 : Cx) : Eqv ((g1 * p1) * (g2 * p2)) ((g1 * g2) * (p1 * p2)) :=
  CE.eqv [g1, p1, g2, p2] (e1 := .mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 3)))
    (e2 := .mul (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3))) (fun v => by cering) (fun v => by cering)

/-- **The term identity**: `e^{−πw_a a²/4}e^{iax} · e^{−πw_b b²/4}e^{iby} = e^{−πw_u u²/4}e^{iu(x+y)} · e^{−πw_v v²/4}e^{iv(x−y)}`
for `a = u + v`, `b = u − v`, `w_a a² + w_b b² = w_u u² + w_v v²`. -/
theorem ellTm_mul {wa wb wu wv a b u v : Int} (x y : Cx)
    (hN : wa * (a * a) + wb * (b * b) = wu * (u * u) + wv * (v * v)) (ha : a = u + v) (hb : b = u + -v) :
    Eqv (ellTm wa a x * ellTm wb b y) (ellTm wu u (x + y) * ellTm wv v (x + -y)) := by
  have hp : Eqv (ofZ a * (cI * x) + ofZ b * (cI * y)) (ofZ u * (cI * (x + y)) + ofZ v * (cI * (x + -y))) := by
    subst ha hb
    refine eqv_trans (add_respects (mul_respects (eqv_symm (ofZ_add u v)) (eqv_refl _))
      (mul_respects (eqv_trans (eqv_symm (ofZ_add u (-v))) (add_respects (eqv_refl _) (ofZ_negE v)))
        (eqv_refl _))) ?_
    exact CE.eqv [ofZ u, ofZ v, x, y]
      (e1 := .add (.mul (.add (.var 0) (.var 1)) (.mul .ci (.var 2)))
        (.mul (.add (.var 0) (.neg (.var 1))) (.mul .ci (.var 3))))
      (e2 := .add (.mul (.var 0) (.mul .ci (.add (.var 2) (.var 3))))
        (.mul (.var 1) (.mul .ci (.add (.var 2) (.neg (.var 3))))))
      (fun v => by cering) (fun v => by cering)
  have hph : Eqv (ellPh a x * ellPh b y) (ellPh u (x + y) * ellPh v (x + -y)) :=
    eqv_trans (eqv_symm (exp_add _ _)) (eqv_trans (exp_respects hp) (exp_add _ _))
  have hg : Eqv (gq (R.ofQ (invSucc 3)) (wa * (a * a)) * gq (R.ofQ (invSucc 3)) (wb * (b * b)))
      (gq (R.ofQ (invSucc 3)) (wu * (u * u)) * gq (R.ofQ (invSucc 3)) (wv * (v * v))) :=
    eqv_trans (gq_mul _ _ _) (eqv_trans (gq_congr _ hN) (eqv_symm (gq_mul _ _ _)))
  exact eqv_trans (ell4_alg _ _ _ _) (eqv_trans (mul_respects hg hph) (eqv_symm (ell4_alg _ _ _ _)))

/-- The term identity with integer coefficients. -/
theorem ellTm_mulS {α β γ wa wb wu wv a b u v : Int} (x y : Cx) (hs : α * β = γ)
    (hN : wa * (a * a) + wb * (b * b) = wu * (u * u) + wv * (v * v)) (ha : a = u + v) (hb : b = u + -v) :
    Eqv ((ofZ α * ellTm wa a x) * (ofZ β * ellTm wb b y))
      (ofZ γ * (ellTm wu u (x + y) * ellTm wv v (x + -y))) :=
  eqv_trans (ell4_alg _ _ _ _) (mul_respects (eqv_trans (eqv_symm (ofZ_mul α β)) (by rw [hs]; exact eqv_refl _))
    (ellTm_mul x y hN ha hb))

theorem ell_one_mul (X : Cx) : Eqv (ofZ 1 * X) X :=
  eqv_trans (mul_respects ofZ_one (eqv_refl _)) (CE.eqv [X] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0)
    (fun v => by cering) (fun v => by cering))

theorem ell_m1_alg (c A B : Cx) : Eqv (c * (A * B)) (A * (c * B)) :=
  CE.eqv [c, A, B] (e1 := .mul (.var 0) (.mul (.var 1) (.var 2))) (e2 := .mul (.var 1) (.mul (.var 0) (.var 2)))
    (fun v => by cering) (fun v => by cering)

/-! ## P3 and P1 -/

/-- **P3**: `θ₃(x)θ₃(y) = θ̃₃(x+y)θ̃₃(x−y) + θ̃₂(x+y)θ̃₂(x−y)`. -/
theorem ell_P3 (x y : Cx) :
    Eqv (ellTh3 x * ellTh3 y) (ellTq3 (x + y) * ellTq3 (x + -y) + ellTq2 (x + y) * ellTq2 (x + -y)) := by
  unfold ellTh3 ellTq3 ellTq2
  exact ell_prod (zd_ell3 ell_w1 (norm_le_cxM x)) (zd_ell3 ell_w1 (norm_le_cxM y))
    (zd_ell3 ell_w2 (norm_le_cxM (x + y))) (zd_ell3 ell_w2 (norm_le_cxM (x + -y)))
    (zd_ell2 ell_w2 (norm_le_cxM (x + y))) (zd_ell2 ell_w2 (norm_le_cxM (x + -y)))
    (ell_ht (φ := fun n => 2 * n) (ψ := fun n => 2 * n) (ell3t_bd ell_w1 (norm_le_cxM x))
      (ell3t_bd ell_w1 (norm_le_cxM y)) ell_sh0) (fun n => -n)
    (fun n c => ellTm_mul (wu := 2) (wv := 2) (u := 2 * c) (v := 2 * n) x y ((by (try dsimp only); iring)) ((by (try dsimp only); iring)) ((by (try dsimp only); iring)))
    (fun n c => ellTm_mul (wu := 2) (wv := 2) (u := 2 * c + 1) (v := 2 * n + 1) x y ((by (try dsimp only); iring)) ((by (try dsimp only); iring)) ((by (try dsimp only); iring)))

theorem ell_sgnE (n c : Int) : bsgn (2 * n + (c + -n)) * bsgn (c + -n) = 1 := by
  rw [← bsg_add]; simp only [bsgn]; omega

theorem ell_sgnO (n c : Int) : bsgn (2 * n + 1 + (c + -(n + 1))) * bsgn (c + -(n + 1)) = -1 := by
  rw [← bsg_add]; simp only [bsgn]; omega

theorem ell_P1_alg (X Y : Cx) : Eqv (-(cI * X) * -(cI * Y)) (-(X * Y)) :=
  CE.eqv [X, Y] (e1 := .mul (.neg (.mul .ci (.var 0))) (.neg (.mul .ci (.var 1))))
    (e2 := .neg (.mul (.var 0) (.var 1))) (fun v => by cering) (fun v => by cering)

theorem ell_P1_alg2 (P Q U V : Cx) : Eqv (-(P * Q + U * (-ofR (R.ofQ 1) * V))) (U * V + -(P * Q)) :=
  CE.eqv [P, Q, U, V] (e1 := .neg (.add (.mul (.var 0) (.var 1)) (.mul (.var 2) (.mul (.neg (.const 1)) (.var 3)))))
    (e2 := .add (.mul (.var 2) (.var 3)) (.neg (.mul (.var 0) (.var 1)))) (fun v => by cering) (fun v => by cering)

/-- **P1**: `θ₁(x)θ₁(y) = θ̃₃(x+y)θ̃₂(x−y) − θ̃₂(x+y)θ̃₃(x−y)`. -/
theorem ell_P1 (x y : Cx) :
    Eqv (ellTh1 x * ellTh1 y) (ellTq3 (x + y) * ellTq2 (x + -y) + -(ellTq2 (x + y) * ellTq3 (x + -y))) := by
  have hG1 := zd_cmul (ofZ (-1)) (zd_ell2 ell_w2 (norm_le_cxM (x + -y)))
  have P := ell_prod (zd_ell1 (norm_le_cxM x)) (zd_ell1 (norm_le_cxM y))
    (zd_ell2 ell_w2 (norm_le_cxM (x + y))) (zd_ell3 ell_w2 (norm_le_cxM (x + -y)))
    (zd_ell3 ell_w2 (norm_le_cxM (x + y))) hG1
    (ell_ht (φ := fun n => 2 * n + 1) (ψ := fun n => 2 * n + 1) (ell1t_bd (norm_le_cxM x))
      (ell1t_bd (norm_le_cxM y)) ell_sh1) (fun n => -(n + 1))
    (fun n c => eqv_trans (ellTm_mulS (wu := 2) (wv := 2) (u := 2 * c + 1) (v := 2 * n) x y (ell_sgnE n c)
      ((by (try dsimp only); iring)) ((by (try dsimp only); iring)) ((by (try dsimp only); iring))) (ell_one_mul _))
    (fun n c => eqv_trans (ellTm_mulS (wu := 2) (wv := 2) (u := 2 * c) (v := 2 * n + 1) x y (ell_sgnO n c)
      ((by (try dsimp only); iring)) ((by (try dsimp only); iring)) ((by (try dsimp only); iring))) (ell_m1_alg _ _ _))
  have c1 := bzs_cmul (ofZ (-1)) (zd_ell2 ell_w2 (norm_le_cxM (x + -y))) hG1
  unfold ellTh1 ellTq3 ellTq2
  refine eqv_trans (ell_P1_alg _ _) (eqv_trans (neg_respects P) ?_)
  refine eqv_trans (neg_respects (add_respects (eqv_refl _) (mul_respects (eqv_refl _)
    (eqv_trans c1 (mul_respects (eqv_trans (ofZ_negE 1) (neg_respects ofZ_one)) (eqv_refl _)))))) ?_
  exact ell_P1_alg2 _ _ _ _

/-! ## T1 -/

theorem ell_sq3 (x : Cx) : Eqv (ellTh3 x * ellTh3 x)
    (ellTq3 (x + x) * ellTq3 (ofR (R.ofQ 0)) + ellTq2 (x + x) * ellTq2 (ofR (R.ofQ 0))) :=
  eqv_trans (ell_P3 x x) (add_respects (mul_respects (eqv_refl _) (ellTq3_congr (sub_self_zero x)))
    (mul_respects (eqv_refl _) (ellTq2_congr (sub_self_zero x))))

theorem ell_sq1 (x : Cx) : Eqv (ellTh1 x * ellTh1 x)
    (ellTq3 (x + x) * ellTq2 (ofR (R.ofQ 0)) + -(ellTq2 (x + x) * ellTq3 (ofR (R.ofQ 0)))) :=
  eqv_trans (ell_P1 x x) (add_respects (mul_respects (eqv_refl _) (ellTq2_congr (sub_self_zero x)))
    (neg_respects (mul_respects (eqv_refl _) (ellTq3_congr (sub_self_zero x)))))

theorem ell_pm1 (a b : Cx) : Eqv ((a + b) + (a + -b)) (a + a) :=
  CE.eqv [a, b] (e1 := .add (.add (.var 0) (.var 1)) (.add (.var 0) (.neg (.var 1))))
    (e2 := .add (.var 0) (.var 0)) (fun v => by cering) (fun v => by cering)

theorem ell_pm2 (a b : Cx) : Eqv ((a + b) + -(a + -b)) (b + b) :=
  CE.eqv [a, b] (e1 := .add (.add (.var 0) (.var 1)) (.neg (.add (.var 0) (.neg (.var 1)))))
    (e2 := .add (.var 1) (.var 1)) (fun v => by cering) (fun v => by cering)

theorem ell_T1_alg (Aa Ba Ab Bb α β : Cx) :
    Eqv ((α * α + β * β) * (Aa * Bb + -(Ba * Ab)))
      ((Aa * β + -(Ba * α)) * (Ab * α + Bb * β) + -((Aa * α + Ba * β) * (Ab * β + -(Bb * α)))) :=
  CE.eqv [Aa, Ba, Ab, Bb, α, β]
    (e1 := .mul (.add (.mul (.var 4) (.var 4)) (.mul (.var 5) (.var 5)))
      (.add (.mul (.var 0) (.var 3)) (.neg (.mul (.var 1) (.var 2)))))
    (e2 := .add (.mul (.add (.mul (.var 0) (.var 5)) (.neg (.mul (.var 1) (.var 4))))
        (.add (.mul (.var 2) (.var 4)) (.mul (.var 3) (.var 5))))
      (.neg (.mul (.add (.mul (.var 0) (.var 4)) (.mul (.var 1) (.var 5)))
        (.add (.mul (.var 2) (.var 5)) (.neg (.mul (.var 3) (.var 4)))))))
    (fun v => by cering) (fun v => by cering)

/-- **T1**: `θ₃(0)²·θ₁(a+b)θ₁(a−b) = θ₁(a)²θ₃(b)² − θ₃(a)²θ₁(b)²` for all complex `a, b`. -/
theorem ell_T1 (a b : Cx) :
    Eqv (ellTh3 (ofR (R.ofQ 0)) * ellTh3 (ofR (R.ofQ 0)) * (ellTh1 (a + b) * ellTh1 (a + -b)))
      (ellTh1 a * ellTh1 a * (ellTh3 b * ellTh3 b) + -(ellTh3 a * ellTh3 a * (ellTh1 b * ellTh1 b))) := by
  have z0 : Eqv (ofR (R.ofQ 0) + ofR (R.ofQ 0)) (ofR (R.ofQ 0)) := zero_add' _
  have c0 : Eqv (ellTh3 (ofR (R.ofQ 0)) * ellTh3 (ofR (R.ofQ 0)))
      (ellTq3 (ofR (R.ofQ 0)) * ellTq3 (ofR (R.ofQ 0)) + ellTq2 (ofR (R.ofQ 0)) * ellTq2 (ofR (R.ofQ 0))) :=
    eqv_trans (ell_sq3 _) (add_respects (mul_respects (ellTq3_congr z0) (eqv_refl _))
      (mul_respects (ellTq2_congr z0) (eqv_refl _)))
  have pr : Eqv (ellTh1 (a + b) * ellTh1 (a + -b))
      (ellTq3 (a + a) * ellTq2 (b + b) + -(ellTq2 (a + a) * ellTq3 (b + b))) :=
    eqv_trans (ell_P1 _ _) (add_respects (mul_respects (ellTq3_congr (ell_pm1 a b)) (ellTq2_congr (ell_pm2 a b)))
      (neg_respects (mul_respects (ellTq2_congr (ell_pm1 a b)) (ellTq3_congr (ell_pm2 a b)))))
  refine eqv_trans (mul_respects c0 pr) (eqv_trans (ell_T1_alg _ _ _ _ _ _) ?_)
  exact eqv_symm (add_respects (mul_respects (ell_sq1 a) (ell_sq3 b))
    (neg_respects (mul_respects (ell_sq3 a) (ell_sq1 b))))

/-! ## Axiom guards -/

/-- info: 'TDLean.Constructive.Cx.ell_P3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Constructive.Cx.ell_P3

/-- info: 'TDLean.Constructive.Cx.ell_P1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Constructive.Cx.ell_P1

/-- info: 'TDLean.Constructive.Cx.ell_T1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Constructive.Cx.ell_T1

end Cx

end TDLean.Constructive
