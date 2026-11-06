/-
  TDLean.PureReal.CPoisson -- **H67: series on `[0, 1]` and the Fourier coefficients of a periodization, with no axioms at all**
  (the parts of `TDLean.Constructive.CxPoisson` the RH chain uses), toward Poisson summation for the Gaussian.

  Uniform limits of uniformly continuous partial sums are uniformly continuous (`C.uc_sum01`) and integrate termwise
  (`C.int01_sum01`); the periodization `Σₙ (h(n+t) + h(t−n−1))` integrates to `∫_ℝ h` (`C.pterm_LInt`); with
  `φ(u) = e(ju) e(−lu)` integer-periodic, **`C.coefF`**: `∫₀¹ F φ = ∫_ℝ g φ`.

  Guards: `TDLean/Audit/PureRealWave107.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CFejer

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

def prod_sub_algL : CE := (.add (.mul (.var 0) (.var 1)) (.neg (.mul (.var 2) (.var 3))))
def prod_sub_algR : CE := (.add (.mul (.add (.var 0) (.neg (.var 2))) (.var 1)) (.mul (.var 2) (.add (.var 1) (.neg (.var 3)))))

theorem prod_sub_alg (a b c d : C) : Eqv ((a * b) + (-((c * d)))) (((a + (-c)) * b) + (c * (b + (-d)))) := by
  have e : Eqv (prod_sub_algL.toC [a, b, c, d]) (prod_sub_algR.toC [a, b, c, d]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e


/-! ### Series on `[0, 1]` -/

section
variable {f : Nat → R → C} {ω : Nat → Nat → Nat} (hf : ∀ n, UC01 (f n) (ω n)) {K j : Nat} (hD : ∀ t, DBound (fun n => f n t) K j)

/-- The sum `S(t) = Σₙ fₙ(t)`. -/
def sum01 (t : R) : C := dLim (fun n => f n t) (hD t)

/-- The partial sums are uniformly continuous. -/
def ωD (ω : Nat → Nat → Nat) : Nat → Nat → Nat
  | 0 => ω 0
  | N + 1 => fun k => ωD ω N (2 * k + 1) + ω (N + 1) (2 * k + 1)

include hf in
theorem uc_dsum : ∀ N, UC01 (fun t => dsum (fun n => f n t) N) (ωD ω N)
  | 0 => hf 0
  | N + 1 => uc_add (uc_dsum N) (hf (N + 1))

theorem sum5_eqv (k : Nat) :
    R.Eqv (R.ofQ (invSucc (5 * k + 4) + invSucc (5 * k + 4)) + (R.ofQ (invSucc (5 * k + 4)) + R.ofQ (invSucc (5 * k + 4) + invSucc (5 * k + 4))))
      (R.ofQ (invSucc k)) :=
  R.eqv_trans (R.add_respects (R.eqv_refl _) R.ofQ_add) (R.eqv_trans R.ofQ_add (R.ofQ_eqv (by pring)))

include hf in
/-- **The sum is uniformly continuous**, modulus `ωD ω (dμ K j (5k+4)) (5k+4)`. -/
theorem uc_sum01 : UC01 (sum01 hD) (fun k => ωD ω (dμ K j (5 * k + 4)) (5 * k + 4)) := by
  intro k x y hx hy h
  have tx : R.Le (n1 (sum01 hD x + -dsum (fun n => f n x) (dμ K j (5 * k + 4)))) (R.ofQ (invSucc (5 * k + 4) + invSucc (5 * k + 4))) :=
    R.le_of_eqv_of_le (n1_sub_comm _ _) (dLim_spec (hD x) (5 * k + 4) _ (Nat.le_refl _))
  have ty : R.Le (n1 (sum01 hD y + -dsum (fun n => f n y) (dμ K j (5 * k + 4)))) (R.ofQ (invSucc (5 * k + 4) + invSucc (5 * k + 4))) :=
    R.le_of_eqv_of_le (n1_sub_comm _ _) (dLim_spec (hD y) (5 * k + 4) _ (Nat.le_refl _))
  have mid : R.Le (n1 (dsum (fun n => f n x) (dμ K j (5 * k + 4)) + -dsum (fun n => f n y) (dμ K j (5 * k + 4)))) (R.ofQ (invSucc (5 * k + 4))) :=
    uc_dsum hf (dμ K j (5 * k + 4)) (5 * k + 4) x y hx hy h
  generalize sum01 hD x = Sx at tx ⊢
  generalize sum01 hD y = Sy at ty ⊢
  generalize dsum (fun n => f n x) (dμ K j (5 * k + 4)) = Dx at tx mid
  generalize dsum (fun n => f n y) (dμ K j (5 * k + 4)) = Dy at ty mid
  exact R.le_of_eqv_of_le (n1_respects (three_alg Sx Sy Dx Dy)) (R.le_trans (n1_add_le _ _)
    (R.le_trans (R.add_le_add tx (R.le_trans (n1_add_le _ _) (R.add_le_add mid (R.le_of_eqv_of_le (n1_neg _) ty)))) (R.le_of_eqv (sum5_eqv k))))

include hf in
theorem int01_dsum : ∀ N, Eqv (int01 _ (uc_dsum hf N)) (dsum (fun n => int01 (f n) (hf n)) N)
  | 0 => eqv_refl _
  | N + 1 => eqv_trans (int01_add (uc_dsum hf N) (hf (N + 1)) (uc_dsum hf (N + 1))) (add_respects (int01_dsum N) (eqv_refl _))

include hf hD in
theorem int01_dbound : DBound (fun n => int01 (f n) (hf n)) (2 * K) j := fun n => by
  have hC : R.Le (R.ofQ 0) (R.ofQ (qn K) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j)) n) := R.mul_nonneg (R.ofQ_le (Q.ofNat_nonneg _)) (R.rpow_nonneg _ n)
  exact R.le_trans (intI_bound_R (hf n) q_abs0 q_abs1 hC fun t _ => hD t n) (R.le_of_eqv (R.eqv_trans (q10_eqv _) (two_C_eqv _ _)))

include hf in
/-- **Termwise integration on `[0, 1]`**: `∫₀¹ Σₙ fₙ = Σₙ ∫₀¹ fₙ`. -/
theorem int01_sum01 : Eqv (int01 (sum01 hD) (uc_sum01 hf hD)) (dLim (fun n => int01 (f n) (hf n)) (int01_dbound hf hD)) := by
  refine eqv_symm (dLim_eqv_of (int01_dbound hf hD) (Cn := 4) (fun k => dμ K j k) fun k N hN => ?_)
  have hS := uc_sum01 hf hD
  have hN' := uc_neg hS
  have hdiff := uc_add (uc_dsum hf N) hN'
  have e := eqv_trans (add_respects (eqv_symm (int01_dsum hf N)) (eqv_symm (int01_neg hS hN'))) (eqv_symm (int01_add (uc_dsum hf N) hN' hdiff))
  have hC : R.Le (R.ofQ 0) (R.ofQ (invSucc k + invSucc k)) := R.ofQ_le (Q.add_nonneg (Q.invSucc_nonneg _) (Q.invSucc_nonneg _))
  refine R.le_of_eqv_of_le (n1_respects e) (R.le_trans (intI_bound_R hdiff q_abs0 q_abs1 hC fun t _ => dLim_spec (hD t) k N hN) (R.le_of_eqv ?_))
  exact R.eqv_trans (q10_eqv _) (R.eqv_trans (R.ofQ_mulE _ _) (R.ofQ_eqv (by generalize invSucc k = i; pring)))

end

/-! ### The periodization `F(t) = Σₙ g(t + n)` -/

section
variable {h : R → C} {ω : Nat → Nat → Nat} (hU : LocUC h ω) {K : Nat} (hD : TDecay h K)

/-- The `n`-th term `h(n + t) + h(t − n − 1)` on `[0, 1]`. -/
abbrev pterm (h : R → C) (n : Nat) (t : R) : C := h (R.ofQ (qn n) + R.clampQ 0 1 t) + h (-R.ofQ (qn (n + 1)) + R.clampQ 0 1 t)

include hU in
theorem pterm_uc (n : Nat) : UC01 (pterm h n) (fun k => ω (n + 1) (2 * k + 1) + ω (n + 1) (2 * k + 1)) :=
  uc_add (pc_uc hU (argR_abs n)) (pc_uc hU (argL_abs n))

theorem argR_absge (n : Nat) (t : R) : R.Le (R.ofQ (qn n)) (R.abs (R.ofQ (qn n) + R.clampQ 0 1 t)) := R.le_trans (argR_ge n t) (R.le_abs_self' _)

theorem argL_absge (n : Nat) (t : R) : R.Le (R.ofQ (qn n)) (R.abs (-R.ofQ (qn (n + 1)) + R.clampQ 0 1 t)) :=
  R.le_trans (R.le_trans (R.le_of_eqv (R.eqv_symm (R.neg_neg_eqv _))) (R.neg_le_neg (argL_le n t)))
    (R.le_trans (R.le_abs_self' _) (R.le_of_eqv (R.abs_neg_eqv _)))

include hD in
theorem pterm_dbound (t : R) : DBound (fun n => pterm h n t) (K + K) 0 :=
  DBound_add (fun n => hD n _ (argR_absge n t)) (fun n => hD n _ (argL_absge n t))

end

section
variable {h : R → C} {ω : Nat → Nat → Nat} (hU : LocUC h ω)

include hU in
theorem reflL_uc (n : Nat) : UCI (fun x => h (-R.ofQ (qn (n + 1)) + R.clampQ 0 1 (R.ofQ 1 + -x))) 1 (ω (n + 1)) :=
  fun k x y _ _ hxy => hU (n + 1) k _ _ (argL_abs n _) (argL_abs n _) (R.le_trans (R.le_of_eqv
    (R.abs_respects (RE.eqv [-R.ofQ (qn (n + 1)), R.clampQ 0 1 (R.ofQ 1 + -x), R.clampQ 0 1 (R.ofQ 1 + -y)]
      (e1 := .add (.add (.var 0) (.var 1)) (.neg (.add (.var 0) (.var 2)))) (e2 := .add (.var 1) (.neg (.var 2))) fun v => by
        show Q.Eqv (v 0 + v 1 + -(v 0 + v 2)) (v 1 + -v 2)
        generalize v 0 = a; generalize v 1 = b; generalize v 2 = c; pring)))
    (R.le_trans (R.clampQ_lip _ _ _ _) (R.le_trans (R.le_of_eqv (R.eqv_trans (R.abs_respects (RE.eqv [x, y]
      (e1 := .add (.add (.const 1) (.neg (.var 0))) (.neg (.add (.const 1) (.neg (.var 1))))) (e2 := .neg (.add (.var 0) (.neg (.var 1)))) fun v => by
        show Q.Eqv (1 + -v 0 + -(1 + -v 1)) (-(v 0 + -v 1))
        generalize v 0 = a; generalize v 1 = b; pring)) (R.abs_neg_eqv _))) hxy)))

include hU in
/-- **A left piece is a reflected right piece**. -/
theorem left_refl (n : Nat) :
    Eqv (hpiece (fun u => h (-u)) (locuc_neg hU) n) (intI (fun τ => h (-R.ofQ (qn (n + 1)) + R.clampQ 0 1 τ)) (pc_uc hU (argL_abs n)) q_abs0 q_abs1) := by
  have resp : ∀ x y, R.Eqv x y → Eqv (h (-R.ofQ (qn (n + 1)) + R.clampQ 0 1 x)) (h (-R.ofQ (qn (n + 1)) + R.clampQ 0 1 y)) := fun _ _ e =>
    locuc_respects hU (R.add_respects (R.eqv_refl _) (R.clampQ_respects 0 1 e))
  have h11 : Q.Le (Q.abs (1 - 1)) (qn 1) := by decide
  have h10 : Q.Le (Q.abs (1 - 0)) (qn 1) := by decide
  have r := intI_refl 1 (pc_uc hU (argL_abs n)) (reflL_uc hU n) resp (by decide) q_abs0 q_abs1 h11 h10
  have en := intI_endpoints (pc_uc hU (argL_abs n)) (pc_uc hU (argL_abs n)) resp (by decide : Q.Eqv (1 - 1) 0) (by decide : Q.Eqv (1 - 0) 1)
    h11 h10 q_abs0 q_abs1
  refine eqv_trans ?_ (eqv_trans r en)
  exact intI_congr_on (pc_uc (locuc_neg hU) (argR_abs n)) (reflL_uc hU n) q_abs0 q_abs1 q_abs0 q_abs1 (by decide) fun x hx0 hx1 =>
    locuc_respects hU (R.eqv_trans (R.neg_respects (R.add_respects (R.eqv_refl _) (clamp_self hx0 hx1))) (R.eqv_trans (RE.eqv [R.ofQ x]
        (e1 := .neg (.add (.const (qn n)) (.var 0))) (e2 := .add (.neg (.const (qn (n + 1)))) (.add (.const 1) (.neg (.var 0)))) fun v => by
          show Q.Eqv (-(qn n + v 0)) (-qn (n + 1) + (1 + -v 0))
          generalize v 0 = a; pring)
      (R.add_respects (R.eqv_refl _) (R.eqv_symm (R.eqv_trans (R.clampQ_respects 0 1
        (RE.eqv [] (e1 := .add (.const 1) (.neg (.const x))) (e2 := .const (1 + -x)) fun _ => Q.eqv_refl' _))
        (R.eqv_trans (clamp_self (Q.sub_nonneg' hx1) (Q.le_trans (Q.add_le_add (Q.le_refl 1) (Q.neg_le_neg' hx0)) (by decide : Q.Le (1 + -0) 1)))
          (RE.eqv [] (e1 := .const (1 + -x)) (e2 := .add (.const 1) (.neg (.const x))) fun _ => Q.eqv_refl' _)))))))

variable {K : Nat} (hD : TDecay h K)

include hU hD in
/-- **The periodization integrates to the line integral**: `Σₙ ∫₀¹ (h(n+t) + h(t−n−1)) dt = ∫_ℝ h`. -/
theorem pterm_LInt :
    Eqv (dLim (fun n => int01 (pterm h n) (pterm_uc hU n)) (int01_dbound (fun n => pterm_uc hU n) (pterm_dbound hD))) (LInt h hU hD) := by
  have hR := hpiece_bound hU (rdecay_of hD)
  have hL := hpiece_bound (locuc_neg hU) (rdecay_neg hD)
  have hRL := DBound_add hR hL
  have e1 := dLim_congr (int01_dbound (fun n => pterm_uc hU n) (pterm_dbound hD)) hRL fun n =>
    eqv_trans (int01_add (pc_uc hU (argR_abs n)) (pc_uc hU (argL_abs n)) (pterm_uc hU n)) (add_respects (eqv_refl _) (eqv_symm (left_refl hU n)))
  exact eqv_trans e1 (dLim_add hR hL hRL)

end

/-! ### Integer periodicity of `e(ju) e(−lu)` -/

theorem ee_one_mul (s x : R) (h : Eqv (ee s) (ofR (R.ofQ 1))) : Eqv (ee (s + x)) (ee x) :=
  eqv_trans (eqv_symm (ee_add s x)) (eqv_trans (mul_respects h (eqv_refl _)) (onemul_alg _))

theorem ee_mqmul (j n : Nat) : Eqv (ee (R.ofQ (qn j) * R.ofQ (qn n))) (ofR (R.ofQ 1)) :=
  eqv_trans (ee_respects (R.eqv_trans (R.ofQ_mulE _ _) (R.ofQ_eqv (show Q.Eqv (qn j * qn n) (qn (j * n)) by pring)))) (ee_nat _)

theorem ee_mqmul_neg (j n : Nat) : Eqv (ee (-(R.ofQ (qn j) * R.ofQ (qn n)))) (ofR (R.ofQ 1)) :=
  eqv_trans (ee_respects (R.neg_respects (R.eqv_trans (R.ofQ_mulE _ _) (R.ofQ_eqv (show Q.Eqv (qn j * qn n) (qn (j * n)) by pring))))) (ee_negnat _)

/-- `e(j(s + x)) = e(jx)` when `e(js) = 1`. -/
theorem fe_shift (j : Nat) (s x : R) (h : Eqv (ee (R.ofQ (qn j) * s)) (ofR (R.ofQ 1))) : Eqv (fe j (s + x)) (fe j x) :=
  eqv_trans (ee_respects (RE.eqv [R.ofQ (qn j), s, x] (e1 := .mul (.var 0) (.add (.var 1) (.var 2))) (e2 := .add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 2)))
    fun v => by
      show Q.Eqv (v 0 * (v 1 + v 2)) (v 0 * v 1 + v 0 * v 2)
      generalize v 0 = a; generalize v 1 = b; generalize v 2 = c; pring)) (ee_one_mul _ _ h)

theorem fc_shift (l : Nat) (s x : R) (h : Eqv (ee (-(R.ofQ (qn l) * s))) (ofR (R.ofQ 1))) : Eqv (fc l (s + x)) (fc l x) :=
  eqv_trans (ee_respects (RE.eqv [R.ofQ (qn l), s, x] (e1 := .neg (.mul (.var 0) (.add (.var 1) (.var 2))))
    (e2 := .add (.neg (.mul (.var 0) (.var 1))) (.neg (.mul (.var 0) (.var 2)))) fun v => by
      show Q.Eqv (-(v 0 * (v 1 + v 2))) (-(v 0 * v 1) + -(v 0 * v 2))
      generalize v 0 = a; generalize v 1 = b; generalize v 2 = c; pring)) (ee_one_mul _ _ h)

/-- `φ(u) = e(ju) e(−lu)`. -/
abbrev phiJL (j l : Nat) (u : R) : C := fe j u * fc l u

theorem phi_shiftR (j l n : Nat) (x : R) : Eqv (phiJL j l (R.ofQ (qn n) + x)) (phiJL j l x) :=
  mul_respects (fe_shift j _ x (ee_mqmul j n)) (fc_shift l _ x (ee_mqmul_neg l n))

theorem phi_shiftL (j l n : Nat) (x : R) : Eqv (phiJL j l (-R.ofQ (qn (n + 1)) + x)) (phiJL j l x) :=
  mul_respects (fe_shift j _ x (eqv_trans (ee_respects (RE.eqv [R.ofQ (qn j), R.ofQ (qn (n + 1))] (e1 := .mul (.var 0) (.neg (.var 1)))
      (e2 := .neg (.mul (.var 0) (.var 1))) fun v => by
        show Q.Eqv (v 0 * -v 1) (-(v 0 * v 1))
        generalize v 0 = a; generalize v 1 = b; pring)) (ee_mqmul_neg j (n + 1))))
    (fc_shift l _ x (eqv_trans (ee_respects (RE.eqv [R.ofQ (qn l), R.ofQ (qn (n + 1))] (e1 := .neg (.mul (.var 0) (.neg (.var 1)))) (e2 := .mul (.var 0) (.var 1))
      fun v => by
        show Q.Eqv (-(v 0 * -v 1)) (v 0 * v 1)
        generalize v 0 = a; generalize v 1 = b; pring)) (ee_mqmul l (n + 1))))

/-! ### Products with `φ` -/

theorem half2_eqv (k : Nat) : R.Eqv (R.ofQ (invSucc (2 * k + 1)) + R.ofQ (invSucc (2 * k + 1))) (R.ofQ (invSucc k)) :=
  R.eqv_trans R.ofQ_add (R.ofQ_eqv (Q.invSucc_double k))

/-- **Products of locally uniformly continuous functions** bounded by `B1`, `B2`. -/
theorem locuc_mul {f g : R → C} {ω1 ω2 : Nat → Nat → Nat} {B1 B2 : Nat} (hf : LocUC f ω1) (hg : LocUC g ω2) (bf : ∀ u, R.Le (n1 (f u)) (R.ofQ (qn B1)))
    (bg : ∀ u, R.Le (n1 (g u)) (R.ofQ (qn B2))) : LocUC (fun u => f u * g u) (fun A k => ω1 A (B2 * (2 * k + 1 + 1)) + ω2 A (B1 * (2 * k + 1 + 1))) := by
  intro A k x y hx hy h
  have h1 := hf A (B2 * (2 * k + 1 + 1)) x y hx hy (R.le_trans h (R.ofQ_le (Q.invSucc_anti (Nat.le_add_right _ _))))
  have h2 := hg A (B1 * (2 * k + 1 + 1)) x y hx hy (R.le_trans h (R.ofQ_le (Q.invSucc_anti (Nat.le_add_left _ _))))
  have s1 : R.Le (n1 ((f x + -f y) * g x)) (R.ofQ (invSucc (2 * k + 1))) :=
    R.le_trans (n1_mul_le _ _) (R.le_trans (R.le_of_eqv (R.mul_comm _ _)) (R.le_trans (rmul_le2 (bg x) h1 (R.ofQ_le (Q.ofNat_nonneg _)) (n1_nonneg _))
      (small_mul (R.le_refl _))))
  have s2 : R.Le (n1 (f y * (g x + -g y))) (R.ofQ (invSucc (2 * k + 1))) :=
    R.le_trans (n1_mul_le _ _) (R.le_trans (rmul_le2 (bf y) h2 (R.ofQ_le (Q.ofNat_nonneg _)) (n1_nonneg _)) (small_mul (R.le_refl _)))
  exact R.le_of_eqv_of_le (n1_respects (prod_sub_alg _ _ _ _)) (R.le_trans (n1_add_le _ _) (R.le_trans (R.add_le_add s1 s2) (R.le_of_eqv (half2_eqv k))))

/-! ### Fourier coefficients of the periodization -/

theorem gHl0_bd {a : R} (ha0 : R.Le (R.ofQ 0) a) (u : R) : R.Le (n1 (gHl a 0 u)) (R.ofQ (qn 2)) := by
  refine R.le_trans (gF_norm_le a u _) (R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) (R.le_trans (R.exp_mono (R.le_trans
    (R.add_le_add (R.le_of_eqv (RE.eqv [a] (e1 := .mul (.var 0) (.mul (.const 0) (.const 0))) (e2 := .const 0) fun v => by
      show Q.Eqv (v 0 * (0 * 0)) 0
      generalize v 0 = x; pring)) (R.neg_le_neg (R.mul_nonneg ha0 (R.sq_nonneg u)))) (R.le_of_eqv (R.self_sub_eqv _)))) (R.le_of_eqv R.exp_zero)))
    (R.le_of_eqv (R.mul_one_eqv _)))

theorem phiJL_bd (j l : Nat) (u : R) : R.Le (n1 (phiJL j l u)) (R.ofQ (qn (2 * 2))) := bd_mul (n1_ee_le _) (n1_ee_le _)

section
variable {g : R → C} {ω : Nat → Nat → Nat} (hU : LocUC g ω) {K : Nat} (hD : TDecay g K) (hg2 : ∀ u, R.Le (n1 (g u)) (R.ofQ (qn 2))) (j l : Nat)

include hg2 in
theorem pterm_bd2 (n : Nat) (t : R) : R.Le (n1 (pterm g n t)) (R.ofQ (qn (2 + 2))) := bd_add (hg2 _) (hg2 _)

include hD in
theorem phpt_dbound (t : R) : DBound (fun n => phiJL j l t * pterm g n t) ((2 * 2) * (K + K)) 0 := fun n =>
  R.le_trans (n1_mul_le_ofQ (phiJL_bd j l t)) (R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) (pterm_dbound hD t n)) (R.le_of_eqv (qmul_c _ _ _)))

include hU hg2 in
theorem phpt_uc (n : Nat) :
    UC01 (fun t => phiJL j l t * pterm g n t) (fun k => (eeSω (j + l) 0 + (16 * (j + l) + 1) * ((2 + 2) * (2 * k + 1 + 1) + 1)) +
      (ω (n + 1) (2 * ((2 * 2) * (2 * k + 1 + 1)) + 1) + ω (n + 1) (2 * ((2 * 2) * (2 * k + 1 + 1)) + 1))) := by
  have b1 : ∀ t, R.Le (R.abs t) (R.ofQ (qn 1)) → R.Le (n1 (phiJL j l t)) (R.ofQ (qn (2 * 2))) := fun t _ => phiJL_bd j l t
  have b2 : ∀ t, R.Le (R.abs t) (R.ofQ (qn 1)) → R.Le (n1 (pterm g n t)) (R.ofQ (qn (2 + 2))) := fun t _ => pterm_bd2 hg2 n t
  have h := uc_mul (B1 := 2 * 2) (B2 := 2 + 2) (fefc_uc j l) (pterm_uc hU n) b1 b2
  exact h

include hU hD hg2 in
/-- **The Fourier coefficients of the periodization**: `∫₀¹ F φ = ∫_ℝ g φ` for `φ(u) = e(ju) e(−lu)`. -/
theorem coefF {ωF : Nat → Nat} (hFφ : UC01 (fun t => sum01 (pterm_dbound hD) t * phiJL j l t) ωF) {ωh : Nat → Nat → Nat} {Kh : Nat}
    (hUh : LocUC (fun u => g u * phiJL j l u) ωh) (hDh : TDecay (fun u => g u * phiJL j l u) Kh) : Eqv (int01 _ hFφ) (LInt _ hUh hDh) := by
  have hS := uc_sum01 (fun n => phpt_uc hU hg2 j l n) (phpt_dbound hD j l)
  have e1 : Eqv (int01 _ hFφ) (int01 _ hS) := int01_congr hFφ hS fun t =>
    eqv_trans (mul_comm _ _) (eqv_symm (dLim_cmul (phiJL j l t) (pterm_dbound hD t) (phpt_dbound hD j l t)))
  have e2 := int01_sum01 (fun n => phpt_uc hU hg2 j l n) (phpt_dbound hD j l)
  have e4 := pterm_LInt hUh hDh
  refine eqv_trans e1 (eqv_trans e2 (eqv_trans (dLim_congr _ _ fun n => ?_) e4))
  refine intI_congr_on (phpt_uc hU hg2 j l n) (pterm_uc hUh n) q_abs0 q_abs1 q_abs0 q_abs1 (by decide) fun q h0 h1 => ?_
  have c := clamp_self h0 h1
  have pR : Eqv (phiJL j l (R.ofQ q)) (phiJL j l (R.ofQ (qn n) + R.clampQ 0 1 (R.ofQ q))) :=
    eqv_symm (eqv_trans (phi_shiftR j l n _) (mul_respects (ee_respects (R.mul_respects (R.eqv_refl _) c)) (ee_respects (R.neg_respects (R.mul_respects (R.eqv_refl _) c)))))
  have pL : Eqv (phiJL j l (R.ofQ q)) (phiJL j l (-R.ofQ (qn (n + 1)) + R.clampQ 0 1 (R.ofQ q))) :=
    eqv_symm (eqv_trans (phi_shiftL j l n _) (mul_respects (ee_respects (R.mul_respects (R.eqv_refl _) c)) (ee_respects (R.neg_respects (R.mul_respects (R.eqv_refl _) c)))))
  exact eqv_trans (eqv_trans (mul_comm _ _) (rdist_alg _ _ _)) (add_respects (mul_respects (eqv_refl _) pR) (mul_respects (eqv_refl _) pL))

end

end C

end TDLean.PureReal
