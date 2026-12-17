/-
  TDLean.Constructive.CxPoisson -- **Poisson summation for the Gaussian**, toward
  `θ(x) = A(x) θ(1/x)`.

  Series of functions on `[0, 1]`: uniform limits of uniformly continuous partial sums are
  uniformly continuous, and integrate termwise.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxFejer
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Series on `[0, 1]` -/

section
variable {f : Nat → R → Cx} {ω : Nat → Nat → Nat} (hf : ∀ n, UC01 (f n) (ω n)) {K j : Nat}
  (hD : ∀ t, DBound (fun n => f n t) K j)

/-- The sum `S(t) = Σₙ fₙ(t)`. -/
def sum01 (t : R) : Cx := dLim (fun n => f n t) (hD t)

/-- The partial sums are uniformly continuous. -/
def ωD (ω : Nat → Nat → Nat) : Nat → Nat → Nat
  | 0 => ω 0
  | N + 1 => fun k => ωD ω N (2 * k + 1) + ω (N + 1) (2 * k + 1)

include hf in
theorem uc_dsum : ∀ N, UC01 (fun t => dsum (fun n => f n t) N) (ωD ω N)
  | 0 => hf 0
  | N + 1 => uc_add (uc_dsum N) (hf (N + 1))

include hf in
/-- **The sum is uniformly continuous**, modulus `ωD ω (dμ K j (5k+4)) (5k+4)`. -/
theorem uc_sum01 : UC01 (sum01 hD) (fun k => ωD ω (dμ K j (5 * k + 4)) (5 * k + 4)) := by
  intro k x y hx hy h
  have tx : R.Le (norm (sum01 hD x + -dsum (fun n => f n x) (dμ K j (5 * k + 4))))
      (R.ofQ (invSucc (5 * k + 4) + invSucc (5 * k + 4))) :=
    R.le_of_eqv_of_le (norm_sub_comm _ _) (dLim_spec (hD x) (5 * k + 4) _ (Nat.le_refl _))
  have ty : R.Le (norm (sum01 hD y + -dsum (fun n => f n y) (dμ K j (5 * k + 4))))
      (R.ofQ (invSucc (5 * k + 4) + invSucc (5 * k + 4))) :=
    R.le_of_eqv_of_le (norm_sub_comm _ _) (dLim_spec (hD y) (5 * k + 4) _ (Nat.le_refl _))
  have mid : R.Le (norm (dsum (fun n => f n x) (dμ K j (5 * k + 4)) +
      -dsum (fun n => f n y) (dμ K j (5 * k + 4)))) (R.ofQ (invSucc (5 * k + 4))) :=
    uc_dsum hf (dμ K j (5 * k + 4)) (5 * k + 4) x y hx hy h
  generalize sum01 hD x = Sx at tx ⊢
  generalize sum01 hD y = Sy at ty ⊢
  generalize dsum (fun n => f n x) (dμ K j (5 * k + 4)) = Dx at tx mid
  generalize dsum (fun n => f n y) (dμ K j (5 * k + 4)) = Dy at ty mid
  refine R.le_of_eqv_of_le (norm_respects (three_alg Sx Sy Dx Dy)) (R.le_trans (norm_add_le _ _)
    (R.le_trans (R.add_le_add tx (R.le_trans (norm_add_le _ _) (R.add_le_add mid
      (R.le_of_eqv_of_le (norm_neg _) ty)))) (R.le_of_eqv ?_)))
  exact RE.eqv [] (e1 := .add (.const (invSucc (5 * k + 4) + invSucc (5 * k + 4)))
      (.add (.const (invSucc (5 * k + 4))) (.const (invSucc (5 * k + 4) + invSucc (5 * k + 4)))))
    (e2 := .const (invSucc k)) fun v => by
      simp only [RE.ev]; unfold Q.Eqv invSucc; simp only [add_num, add_den]; first | iring | (push_cast; iring)

include hf in
theorem int01_dsum : ∀ N, Eqv (int01 _ (uc_dsum hf N)) (dsum (fun n => int01 (f n) (hf n)) N)
  | 0 => eqv_refl _
  | N + 1 => eqv_trans (int01_add (uc_dsum hf N) (hf (N + 1)) (uc_dsum hf (N + 1)))
      (add_respects (int01_dsum N) (eqv_refl _))

include hf hD in
theorem int01_dbound : DBound (fun n => int01 (f n) (hf n)) (2 * K) j := fun n => by
  have hC : R.Le (R.ofQ 0) (R.ofQ (mq K) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j)) n) :=
    R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.rpow_nonneg _ n)
  exact R.le_trans (intI_bound_R (hf n) q_abs0 q_abs1 hC fun t _ => hD t n)
    (R.le_of_eqv (R.eqv_trans (q10_eqv _) (two_C_eqv _ _)))

include hf in
/-- **Termwise integration on `[0, 1]`**: `∫₀¹ Σₙ fₙ = Σₙ ∫₀¹ fₙ`. -/
theorem int01_sum01 :
    Eqv (int01 (sum01 hD) (uc_sum01 hf hD)) (dLim (fun n => int01 (f n) (hf n)) (int01_dbound hf hD)) := by
  refine eqv_symm (dLim_eqv_of (int01_dbound hf hD) (C := 4) (fun k => dμ K j k) fun k N hN => ?_)
  have hS := uc_sum01 hf hD
  have hN' := uc_neg hS
  have hdiff := uc_add (uc_dsum hf N) hN'
  have e := eqv_trans (add_respects (eqv_symm (int01_dsum hf N)) (eqv_symm (int01_neg hS hN')))
    (eqv_symm (int01_add (uc_dsum hf N) hN' hdiff))
  have hC : R.Le (R.ofQ 0) (R.ofQ (invSucc k + invSucc k)) :=
    R.ofQ_le (add_nonneg (invSucc_nonneg _) (invSucc_nonneg _))
  refine R.le_of_eqv_of_le (norm_respects e) (R.le_trans (intI_bound_R hdiff q_abs0 q_abs1 hC
    fun t _ => dLim_spec (hD t) k N hN) (R.le_of_eqv ?_))
  exact R.eqv_trans (q10_eqv _) (RE.eqv [] (e1 := .mul (.const (mq 2)) (.const (invSucc k + invSucc k)))
    (e2 := .const (ofInt ((4 : Nat) : Int) * invSucc k)) fun v => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc
      simp only [add_num, add_den, mul_num, mul_den]; first | iring | (push_cast; iring))

end

/-! ## The periodization `F(t) = Σₙ g(t + n)` -/

section
variable {h : R → Cx} {ω : Nat → Nat → Nat} (hU : LocUC h ω) {K : Nat} (hD : TDecay h K)

/-- The `n`-th term `h(n + t) + h(t − n − 1)` on `[0, 1]`. -/
abbrev pterm (h : R → Cx) (n : Nat) (t : R) : Cx :=
  h (R.ofQ (mq n) + R.clampQ 0 1 t) + h (-R.ofQ (mq (n + 1)) + R.clampQ 0 1 t)

include hU in
theorem pterm_uc (n : Nat) :
    UC01 (pterm h n) (fun k => ω (n + 1) (2 * k + 1) + ω (n + 1) (2 * k + 1)) :=
  uc_add (pc_uc hU (argR_abs n)) (pc_uc hU (argL_abs n))

theorem argR_absge (n : Nat) (t : R) :
    R.Le (R.ofQ (mq n)) (R.abs (R.ofQ (mq n) + R.clampQ 0 1 t)) :=
  R.le_trans (argR_ge n t) (R.le_abs_self' _)

theorem argL_absge (n : Nat) (t : R) :
    R.Le (R.ofQ (mq n)) (R.abs (-R.ofQ (mq (n + 1)) + R.clampQ 0 1 t)) :=
  R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (mq n))
    (e2 := .neg (.neg (.const (mq n)))) fun v => by qr2)) (R.neg_le_neg (argL_le n t)))
    (R.le_trans (R.le_abs_self' _) (R.le_of_eqv (R.abs_neg_eqv _)))

include hD in
theorem pterm_dbound (t : R) : DBound (fun n => pterm h n t) (K + K) 0 :=
  DBound_add (fun n => hD n _ (argR_absge n t)) (fun n => hD n _ (argL_absge n t))

end

section
variable {h : R → Cx} {ω : Nat → Nat → Nat} (hU : LocUC h ω)

include hU in
theorem reflL_uc (n : Nat) :
    UCI (fun x => h (-R.ofQ (mq (n + 1)) + R.clampQ 0 1 (R.ofQ 1 + -x))) 1 (ω (n + 1)) :=
  fun k x y _ _ hxy => hU (n + 1) k _ _ (argL_abs n _) (argL_abs n _) (R.le_trans (R.le_of_eqv
    (R.abs_respects (RE.eqv [-R.ofQ (mq (n + 1)), R.clampQ 0 1 (R.ofQ 1 + -x),
      R.clampQ 0 1 (R.ofQ 1 + -y)]
      (e1 := .add (.add (.var 0) (.var 1)) (.neg (.add (.var 0) (.var 2))))
      (e2 := .add (.var 1) (.neg (.var 2))) fun v => by qring))) (R.le_trans
        (R.abs_clampQ_sub _ _ _ _) (R.le_trans (R.le_of_eqv (R.eqv_trans (R.abs_respects
          (RE.eqv [x, y] (e1 := .add (.add (.const 1) (.neg (.var 0))) (.neg (.add (.const 1)
            (.neg (.var 1))))) (e2 := .neg (.add (.var 0) (.neg (.var 1)))) fun v => by qring))
          (R.abs_neg_eqv _))) hxy)))

include hU in
/-- **A left piece is a reflected right piece**. -/
theorem left_refl (n : Nat) :
    Eqv (hpiece (fun u => h (-u)) (locuc_neg hU) n)
      (intI (fun τ => h (-R.ofQ (mq (n + 1)) + R.clampQ 0 1 τ)) (pc_uc hU (argL_abs n))
        q_abs0 q_abs1) := by
  have resp : ∀ x y, R.Eqv x y → Eqv (h (-R.ofQ (mq (n + 1)) + R.clampQ 0 1 x))
      (h (-R.ofQ (mq (n + 1)) + R.clampQ 0 1 y)) := fun _ _ e =>
    locuc_respects hU (R.add_respects (R.eqv_refl _) (R.clampQ_respects 0 1 e))
  have h11 : Q.Le (Q.abs (1 - 1)) (mq 1) := by unfold Q.Le; decide
  have h10 : Q.Le (Q.abs (1 - 0)) (mq 1) := by unfold Q.Le; decide
  have r := intI_refl 1 (pc_uc hU (argL_abs n)) (reflL_uc hU n) resp
    (by unfold Q.Le; decide) q_abs0 q_abs1 h11 h10
  have en := intI_endpoints (pc_uc hU (argL_abs n)) (pc_uc hU (argL_abs n)) resp
    (by unfold Q.Eqv; decide : Q.Eqv (1 - 1) 0) (by unfold Q.Eqv; decide : Q.Eqv (1 - 0) 1)
    h11 h10 q_abs0 q_abs1
  refine eqv_trans ?_ (eqv_trans r en)
  exact intI_congr_on (pc_uc (locuc_neg hU) (argR_abs n)) (reflL_uc hU n) q_abs0 q_abs1 q_abs0
    q_abs1 (by unfold Q.Le; decide) fun x hx0 hx1 => locuc_respects hU (R.eqv_trans (R.neg_respects
      (R.add_respects (R.eqv_refl _) (clamp_self hx0 hx1))) (R.eqv_trans (RE.eqv [R.ofQ x]
        (e1 := .neg (.add (.const (mq n)) (.var 0)))
        (e2 := .add (.neg (.const (mq (n + 1)))) (.add (.const 1) (.neg (.var 0)))) fun v => by
          simp only [RE.ev]; generalize v 0 = a; unfold Q.Eqv mq ofInt
          simp only [add_num, add_den, neg_num, neg_den, show (1 : Q).num = 1 from rfl,
            show (1 : Q).den = 1 from rfl]; first | iring | (push_cast; iring))
        (R.add_respects (R.eqv_refl _) (R.eqv_symm (R.eqv_trans (R.clampQ_respects 0 1
          (RE.eqv [] (e1 := .add (.const 1) (.neg (.const x))) (e2 := .const (1 + -x))
            fun _ => Q.eqv_refl _)) (R.eqv_trans (clamp_self (Q.sub_nonneg' hx1)
              (Q.le_trans (Q.add_le_add (Q.le_refl 1) (Q.neg_le_neg' hx0)) (by unfold Q.Le; decide)))
              (RE.eqv [] (e1 := .const (1 + -x)) (e2 := .add (.const 1) (.neg (.const x)))
                fun _ => Q.eqv_refl _)))))))

variable {K : Nat} (hD : TDecay h K)

include hU hD in
/-- **The periodization integrates to the line integral**: `Σₙ ∫₀¹ (h(n+t) + h(t−n−1)) dt = ∫_ℝ h`. -/
theorem pterm_LInt :
    Eqv (dLim (fun n => int01 (pterm h n) (pterm_uc hU n))
        (int01_dbound (fun n => pterm_uc hU n) (pterm_dbound hD)))
      (LInt h hU hD) := by
  have hR := hpiece_bound hU (rdecay_of hD)
  have hL := hpiece_bound (locuc_neg hU) (rdecay_neg hD)
  have hRL := DBound_add hR hL
  have e1 := dLim_congr (int01_dbound (fun n => pterm_uc hU n) (pterm_dbound hD)) hRL fun n =>
    eqv_trans (int01_add (pc_uc hU (argR_abs n)) (pc_uc hU (argL_abs n)) (pterm_uc hU n))
      (add_respects (eqv_refl _) (eqv_symm (left_refl hU n)))
  exact eqv_trans e1 (dLim_add hR hL hRL)

end

/-! ## Integer periodicity of `e(ju) e(−lu)` -/

theorem ee_one_mul (s x : R) (h : Eqv (ee s) (ofR (R.ofQ 1))) : Eqv (ee (s + x)) (ee x) :=
  eqv_trans (eqv_symm (ee_add s x)) (eqv_trans (mul_respects h (eqv_refl _)) (one_mul_eqv' _))

theorem ee_mqmul (j n : Nat) : Eqv (ee (R.ofQ (mq j) * R.ofQ (mq n))) (ofR (R.ofQ 1)) :=
  eqv_trans (ee_respects (RE.eqv [] (e1 := .mul (.const (mq j)) (.const (mq n)))
    (e2 := .const (mq (j * n))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, Int.natCast_mul]
      first | iring | (push_cast; iring))) (ee_nat _)

theorem ee_mqmul_neg (j n : Nat) : Eqv (ee (-(R.ofQ (mq j) * R.ofQ (mq n)))) (ofR (R.ofQ 1)) :=
  eqv_trans (ee_respects (RE.eqv [] (e1 := .neg (.mul (.const (mq j)) (.const (mq n))))
    (e2 := .neg (.const (mq (j * n)))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [neg_num, neg_den, mul_num, mul_den,
        Int.natCast_mul]; first | iring | (push_cast; iring))) (ee_negnat _)

/-- `e(j(s + x)) = e(jx)` when `e(js) = 1`. -/
theorem fe_shift (j : Nat) (s x : R) (h : Eqv (ee (R.ofQ (mq j) * s)) (ofR (R.ofQ 1))) :
    Eqv (fe j (s + x)) (fe j x) :=
  eqv_trans (ee_respects (RE.eqv [R.ofQ (mq j), s, x] (e1 := .mul (.var 0) (.add (.var 1) (.var 2)))
    (e2 := .add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 2))) fun v => by qring))
    (ee_one_mul _ _ h)

theorem fc_shift (l : Nat) (s x : R) (h : Eqv (ee (-(R.ofQ (mq l) * s))) (ofR (R.ofQ 1))) :
    Eqv (fc l (s + x)) (fc l x) :=
  eqv_trans (ee_respects (RE.eqv [R.ofQ (mq l), s, x]
    (e1 := .neg (.mul (.var 0) (.add (.var 1) (.var 2))))
    (e2 := .add (.neg (.mul (.var 0) (.var 1))) (.neg (.mul (.var 0) (.var 2)))) fun v => by qring))
    (ee_one_mul _ _ h)

/-- `φ(u) = e(ju) e(−lu)`. -/
abbrev phiJL (j l : Nat) (u : R) : Cx := fe j u * fc l u

theorem phi_shiftR (j l n : Nat) (x : R) : Eqv (phiJL j l (R.ofQ (mq n) + x)) (phiJL j l x) :=
  mul_respects (fe_shift j _ x (ee_mqmul j n)) (fc_shift l _ x (ee_mqmul_neg l n))

theorem phi_shiftL (j l n : Nat) (x : R) : Eqv (phiJL j l (-R.ofQ (mq (n + 1)) + x)) (phiJL j l x) :=
  mul_respects (fe_shift j _ x (eqv_trans (ee_respects (RE.eqv [R.ofQ (mq j), R.ofQ (mq (n + 1))]
      (e1 := .mul (.var 0) (.neg (.var 1))) (e2 := .neg (.mul (.var 0) (.var 1))) fun v => by qring))
      (ee_mqmul_neg j (n + 1))))
    (fc_shift l _ x (eqv_trans (ee_respects (RE.eqv [R.ofQ (mq l), R.ofQ (mq (n + 1))]
      (e1 := .neg (.mul (.var 0) (.neg (.var 1)))) (e2 := .mul (.var 0) (.var 1)) fun v => by qring))
      (ee_mqmul l (n + 1))))

/-! ## Products with `φ` -/

theorem prod_sub_alg (a b c d : Cx) : Eqv (a * b + -(c * d)) ((a + -c) * b + c * (b + -d)) :=
  ⟨RE.eqv [a.re, a.im, b.re, b.im, c.re, c.im, d.re, d.im]
      (e1 := .add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3))))
        (.neg (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7))))))
      (e2 := .add (.add (.mul (.add (.var 0) (.neg (.var 4))) (.var 2))
        (.neg (.mul (.add (.var 1) (.neg (.var 5))) (.var 3))))
        (.add (.mul (.var 4) (.add (.var 2) (.neg (.var 6))))
        (.neg (.mul (.var 5) (.add (.var 3) (.neg (.var 7))))))) fun v => by qring,
   RE.eqv [a.re, a.im, b.re, b.im, c.re, c.im, d.re, d.im]
      (e1 := .add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2)))
        (.neg (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6)))))
      (e2 := .add (.add (.mul (.add (.var 0) (.neg (.var 4))) (.var 3))
        (.mul (.add (.var 1) (.neg (.var 5))) (.var 2)))
        (.add (.mul (.var 4) (.add (.var 3) (.neg (.var 7))))
        (.mul (.var 5) (.add (.var 2) (.neg (.var 6)))))) fun v => by qring⟩

/-- **Products of locally uniformly continuous functions** bounded by `B1`, `B2`. -/
theorem locuc_mul {f g : R → Cx} {ω1 ω2 : Nat → Nat → Nat} {B1 B2 : Nat} (hf : LocUC f ω1)
    (hg : LocUC g ω2) (bf : ∀ u, R.Le (norm (f u)) (R.ofQ (mq B1)))
    (bg : ∀ u, R.Le (norm (g u)) (R.ofQ (mq B2))) :
    LocUC (fun u => f u * g u)
      (fun A k => ω1 A (B2 * (2 * k + 1 + 1)) + ω2 A (B1 * (2 * k + 1 + 1))) := by
  intro A k x y hx hy h
  have h1 := hf A (B2 * (2 * k + 1 + 1)) x y hx hy (R.le_trans h (R.ofQ_le (invSucc_anti
    (Nat.le_add_right _ _))))
  have h2 := hg A (B1 * (2 * k + 1 + 1)) x y hx hy (R.le_trans h (R.ofQ_le (invSucc_anti
    (Nat.le_add_left _ _))))
  have cst : ∀ B : Nat, R.Le (R.ofQ (mq B) * R.ofQ (invSucc (B * (2 * k + 1 + 1))))
      (R.ofQ (invSucc (2 * k + 1))) := fun B =>
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq B)) (.const (invSucc (B * (2 * k + 1 + 1)))))
      (e2 := .const (ofInt ((B : Nat) : Int) * invSucc (B * (2 * k + 1 + 1)))) fun _ => Q.eqv_refl _))
      (R.ofQ_le (ofInt_mul_invSucc_le (Nat.le_succ _)))
  have s1 : R.Le (norm ((f x + -f y) * g x)) (R.ofQ (invSucc (2 * k + 1))) :=
    R.le_trans (norm_mul_le _ _) (R.le_trans (R.le_of_eqv (R.mul_comm _ _)) (R.le_trans
      (rmul_le2 (bg x) h1 (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _)) (cst B2)))
  have s2 : R.Le (norm (f y * (g x + -g y))) (R.ofQ (invSucc (2 * k + 1))) :=
    R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 (bf y) h2 (R.ofQ_le (ofInt_nonneg _))
      (norm_nonneg _)) (cst B1))
  refine R.le_of_eqv_of_le (norm_respects (prod_sub_alg _ _ _ _)) (R.le_trans (norm_add_le _ _)
    (R.le_trans (R.add_le_add s1 s2) (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (invSucc (2 * k + 1)))
      (.const (invSucc (2 * k + 1)))) (e2 := .const (invSucc k)) fun v => by
        simp only [RE.ev]; exact invSucc_double k))))

/-! ## Fourier coefficients of the periodization -/

theorem gHl0_bd {a : R} (ha0 : R.Le (R.ofQ 0) a) (u : R) :
    R.Le (norm (gHl a 0 u)) (R.ofQ (mq 2)) := by
  refine R.le_trans (gF_norm_le a u _) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
    (R.le_trans (R.exp_mono (R.le_trans (R.add_le_add (R.le_of_eqv (RE.eqv [a]
      (e1 := .mul (.var 0) (.mul (.const 0) (.const 0))) (e2 := .const 0) fun v => by qringc))
      (R.neg_le_neg (R.mul_nonneg ha0 (R.mul_self_nonneg u)))) (R.le_of_eqv (RE.eqv []
        (e1 := .add (.const 0) (.neg (.const 0))) (e2 := .const 0) fun v => by qr2))))
      (R.le_of_eqv R.exp_zero))) (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq 2)) (.const 1))
        (e2 := .const (mq 2)) fun v => by qr2)))

theorem phiJL_bd (j l : Nat) (u : R) : R.Le (norm (phiJL j l u)) (R.ofQ (mq (2 * 2))) :=
  bd_mul (norm_ee_le _) (norm_ee_le _)

section
variable {g : R → Cx} {ω : Nat → Nat → Nat} (hU : LocUC g ω) {K : Nat} (hD : TDecay g K)
  (hg2 : ∀ u, R.Le (norm (g u)) (R.ofQ (mq 2))) (j l : Nat)

include hg2 in
theorem pterm_bd2 (n : Nat) (t : R) : R.Le (norm (pterm g n t)) (R.ofQ (mq (2 + 2))) :=
  bd_add (hg2 _) (hg2 _)

include hD in
theorem phpt_dbound (t : R) :
    DBound (fun n => phiJL j l t * pterm g n t) ((2 * 2) * (K + K)) 0 := fun n =>
  R.le_trans (norm_mul_le_of (phiJL_bd j l t)) (R.le_trans (R.mul_le_mul_left'
    (R.ofQ_le (ofInt_nonneg _)) (pterm_dbound hD t n)) (R.le_of_eqv (RE.eqv [r2 n]
      (e1 := .mul (.const (mq (2 * 2))) (.mul (.const (mq (K + K))) (.var 0)))
      (e2 := .mul (.const (mq (2 * 2 * (K + K)))) (.var 0)) fun v => by
        simp only [RE.ev]; generalize v 0 = x; unfold Q.Eqv mq ofInt
        simp only [mul_num, mul_den, Int.natCast_mul, Int.natCast_add]; first | iring | (push_cast; iring))))

include hU hg2 in
theorem phpt_uc (n : Nat) :
    UC01 (fun t => phiJL j l t * pterm g n t) (fun k =>
      (eeSω (j + l) 0 + (16 * (j + l) + 1) * ((2 + 2) * (2 * k + 1 + 1) + 1)) +
      (ω (n + 1) (2 * ((2 * 2) * (2 * k + 1 + 1)) + 1) +
        ω (n + 1) (2 * ((2 * 2) * (2 * k + 1 + 1)) + 1))) := by
  have b1 : ∀ t, R.Le (R.abs t) (R.ofQ (mq 1)) → R.Le (norm (phiJL j l t)) (R.ofQ (mq (2 * 2))) :=
    fun t _ => phiJL_bd j l t
  have b2 : ∀ t, R.Le (R.abs t) (R.ofQ (mq 1)) → R.Le (norm (pterm g n t)) (R.ofQ (mq (2 + 2))) :=
    fun t _ => pterm_bd2 hg2 n t
  have h := uc_mul (fefc_uc j l) (pterm_uc hU n) b1 b2
  exact h

include hU hD hg2 in
/-- **The Fourier coefficients of the periodization**: `∫₀¹ F φ = ∫_ℝ g φ` for
  `φ(u) = e(ju) e(−lu)`. -/
theorem coefF {ωF : Nat → Nat} (hFφ : UC01 (fun t => sum01 (pterm_dbound hD) t * phiJL j l t) ωF)
    {ωh : Nat → Nat → Nat} {Kh : Nat} (hUh : LocUC (fun u => g u * phiJL j l u) ωh)
    (hDh : TDecay (fun u => g u * phiJL j l u) Kh) :
    Eqv (int01 _ hFφ) (LInt _ hUh hDh) := by
  have hS := uc_sum01 (fun n => phpt_uc hU hg2 j l n) (phpt_dbound hD j l)
  have e1 : Eqv (int01 _ hFφ) (int01 _ hS) := int01_congr hFφ hS fun t =>
    eqv_trans (mul_comm _ _) (eqv_symm (dLim_cmul (phiJL j l t) (pterm_dbound hD t)
      (phpt_dbound hD j l t)))
  have e2 := int01_sum01 (fun n => phpt_uc hU hg2 j l n) (phpt_dbound hD j l)
  have e4 := pterm_LInt hUh hDh
  refine eqv_trans e1 (eqv_trans e2 (eqv_trans (dLim_congr _ _ fun n => ?_) e4))
  refine intI_congr_on (phpt_uc hU hg2 j l n) (pterm_uc hUh n) q_abs0 q_abs1 q_abs0 q_abs1
    (by unfold Q.Le; decide) fun q h0 h1 => ?_
  have c := clamp_self h0 h1
  have pR : Eqv (phiJL j l (R.ofQ q)) (phiJL j l (R.ofQ (mq n) + R.clampQ 0 1 (R.ofQ q))) :=
    eqv_symm (eqv_trans (phi_shiftR j l n _) (mul_respects (ee_respects (R.mul_respects
      (R.eqv_refl _) c)) (ee_respects (R.neg_respects (R.mul_respects (R.eqv_refl _) c)))))
  have pL : Eqv (phiJL j l (R.ofQ q)) (phiJL j l (-R.ofQ (mq (n + 1)) + R.clampQ 0 1 (R.ofQ q))) :=
    eqv_symm (eqv_trans (phi_shiftL j l n _) (mul_respects (ee_respects (R.mul_respects
      (R.eqv_refl _) c)) (ee_respects (R.neg_respects (R.mul_respects (R.eqv_refl _) c)))))
  exact eqv_trans (eqv_trans (mul_comm _ _) (rdist_alg _ _ _))
    (add_respects (mul_respects (eqv_refl _) pR) (mul_respects (eqv_refl _) pL))

end

end Cx

end TDLean.Constructive
