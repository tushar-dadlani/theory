/-
  TDLean.Constructive.CxClassLimit4 -- **C2, part 4: the class sum as the integral of its theta integrand**,
  `Σ_{α ≡ β} e^{−π|α|²y}/ᾱ = π ∫_y^∞ Σ_{α ≡ β} α e^{−π|α|²s} ds` (Mellin variable), choice-free.

  For a class `(r, s) mod M` and `y ≥ 1/(L+1)` put, for `(a, b) ∈ ℤ²` and real `x`
  (`σ = |x|`, `Nα = a² + b²`, `N′ = max(Nα, 1)`, `λ = πN′y`),

    `Cx.phiC P r s y a b x = π y [a≡r][b≡s] (a + bi) e^{σ − λe^σ}`
                          `= π (ye^σ) [a≡r][b≡s] α e^{−πNα·ye^σ}`   (`α ≠ 0`; both vanish at `α = 0`),

  the termwise derivative of the class sum in the Mellin variable (FTC in the form `λ T_λ(1) = e^{−λ}`,
  `Cx.Tint_rec` of `CxRSGam`). UNCONDITIONAL:
  * **`Cx.phiC_dom`**: the product decay `‖phiC a b x‖ ≤ (A (|a|′+1)^{−2})(B (|b|′+1)^{−2})(n+1)^{−2}` for
    `|x| ≥ n` (explicit `A`, `B`; `x e^{−x} ≤ 2e^{−x/2}`, `Cx.absorb_kappa`, the Jacobi series at `y/64`);
  * **`Cx.phiC_int`**: `∫_0^∞ phiC a b = [a≡r][b≡s] e^{−πNα y}/ᾱ` (`= Cx.cgS`), for every lattice point;
  * **`Cx.Cls1_int`**: **the class sum is the integral of the lattice integrand**,
    `Cls1 P r s hy = ∫_0^∞ Σ_a Σ_b phiC a b` (`Cx.HInt_bzs2` of `CxClassLimit3`);
  * **`Cx.phiC_sum`**: pointwise in `x`, `Σ_a Σ_b phiC a b x = π (ye^{|x|}) · Th1(ye^{|x|})` (the lattice theta
    integrand of `CxClassLimit2`), which by `Cx.Th1_eq`/`Cx.Th1_cgTh` is `π e^{t+σ} Θ_{r,s}(t + σ)` at `y = eᵗ`,
    `Θ = Ocl·Ecl + i Ecl·Ocl`.
  Together: **`Cls(t) = ∫_0^∞ π e^{t+σ} Θ(t+σ) dσ = π ∫_{eᵗ}^∞ Θ`**, the class-sum derivative/FTC step of C2,
  with every interchange justified (product domination, `Cx.HInt_tsum` twice).

  WHAT REMAINS for C2 / (Dist) / (Kg) (docs/c13_scoping.md §3.2, §5):
  * a `Th1` congruence in `y` (`Th1` at `eᵗ·e^σ` vs. at `e^{t+σ}`), to state `phiC_sum` directly with
    `Cx.cgTh` and to rewrite `ClsInt` as `HInt (σ ↦ π e^{t+σ} cgTh(t+σ))`;
  * the left half-line: decay of `e^u Θ(u)` as `u → −∞` from `Cx.cg_poisson` (the dual series has no
    `λ = 0` term, `Cx.cgTh_zero_mode`), hence the tail bound `‖Cls(t) − L‖ ≤ C e^{−c e^{−t}}` (`cls_split`) and
    the existence of the class limit `Lg(β) = Cls(0) + ∫_{−∞}^0 π eᵘ Θ(u) du` (`Cx.LInt`);
  * the closed form of `Lg` via the dual series (the same `Cx.HInt_bzs2` applied to the dual weights
    `Cx.cgWd`) and the combination over the two classes of `Cx.cgW` for `β mod g`;
  * (Dist) and (Kg) proper, and C1.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxClassLimit3
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## The integrand -/

/-- `N′ = max(a² + b², 1)`. -/
abbrev Nn (a b : Int) : Nat := (a * a + b * b).toNat - 1 + 1

/-- `λ = π N′ y`. -/
abbrev lamC (y : R) (a b : Int) : Cx := ofR (R.pi * R.ofQ (mq (Nn a b)) * y)

/-- The coefficient `π y [a≡r][b≡s] (a + bi)`. -/
abbrev cA (P r s : Nat) (y : R) (a b : Int) : Cx :=
  ofR (R.pi * y) * (icl P r a * (icl P s b * (ofZ a + I * ofZ b)))

/-- **The integrand at a lattice point**: `π y [a≡r][b≡s] α e^{σ − λe^σ}`, `σ = |x|`. -/
abbrev phiC (P r s : Nat) (y : R) (a b : Int) (x : R) : Cx :=
  cA P r s y a b * eE (ofR (R.ofQ 1)) (-lamC y a b) (R.abs x)

theorem locuc_absC {f : R → Cx} {ω : Nat → Nat → Nat} (hU : LocUC f ω) : LocUC (fun x => f (R.abs x)) ω :=
  fun A k x y hx hy h => hU A k (R.abs x) (R.abs y)
    (R.le_trans (R.le_of_eqv (R.abs_of_nonneg (R.abs_nonneg x))) hx)
    (R.le_trans (R.le_of_eqv (R.abs_of_nonneg (R.abs_nonneg y))) hy) (R.le_trans (R.abs_abs_sub x y) h)

/-- The modulus of the integrand. -/
abbrev ωφ (P r s : Nat) (y : R) (a b : Int) : Nat → Nat → Nat :=
  fun A k => ωEU (ofR (R.ofQ 1)) (-lamC y a b) (A + 1) (cxM (cA P r s y a b) * (k + 1))

theorem phiC_locuc (P r s : Nat) (y : R) (a b : Int) : LocUC (phiC P r s y a b) (ωφ P r s y a b) :=
  locuc_cmul (cA P r s y a b) (locuc_absC (eE_locuc (ofR (R.ofQ 1)) (lamC y a b)))

/-! ## Real inequalities -/

/-- **`w e^{−w} ≤ 2 e^{−w/2}`** for `w ≥ 0`. -/
theorem xexp_le {w : R} (hw : R.Le (R.ofQ 0) w) :
    R.Le (w * R.exp (-w)) (R.ofQ (mq 2) * R.exp (-(R.ofQ (invSucc 1) * w))) := by
  have hh : R.Le (R.ofQ 0) (R.ofQ (invSucc 1) * w) := R.mul_nonneg (R.ofQ_le (invSucc_nonneg 1)) hw
  have h1 : R.Le w (R.ofQ (mq 2) * R.exp (R.ofQ (invSucc 1) * w)) := by
    refine R.le_trans (R.le_of_eqv (RE.eqv [w] (e1 := .var 0)
      (e2 := .mul (.const (mq 2)) (.add (.const 0) (.mul (.const (invSucc 1)) (.var 0)))) fun v => by
        simp only [RE.ev]; generalize v 0 = x; unfold Q.Eqv mq ofInt invSucc
        simp only [add_num, add_den, mul_num, mul_den, show (0 : Q).num = 0 from rfl,
          show (0 : Q).den = 1 from rfl]; push_cast; iring)) ?_
    refine R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.le_trans (R.add_le_add
      (R.ofQ_le (show Q.Le 0 1 by unfold Q.Le; decide)) (R.le_refl _)) (R.one_add_le_exp hh))
  refine R.le_trans (R.mul_le_mul_nonneg h1 (R.exp_nonneg _)) (R.le_of_eqv ?_)
  refine R.eqv_trans (RE.eqv [R.exp (R.ofQ (invSucc 1) * w), R.exp (-w)]
    (e1 := .mul (.mul (.const (mq 2)) (.var 0)) (.var 1)) (e2 := .mul (.const (mq 2)) (.mul (.var 0) (.var 1)))
    fun v => by qring) (R.mul_respects (R.eqv_refl _) ?_)
  refine R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.exp_respects ?_)
  exact RE.eqv [w] (e1 := .add (.mul (.const (invSucc 1)) (.var 0)) (.neg (.var 0)))
    (e2 := .neg (.mul (.const (invSucc 1)) (.var 0))) fun v => by
      simp only [RE.ev]; generalize v 0 = x; unfold Q.Eqv invSucc
      simp only [add_num, add_den, mul_num, mul_den, neg_num, neg_den]; push_cast; iring

theorem le_mul_E {X E : R} (hX : R.Le (R.ofQ 0) X) (hE : R.Le (R.ofQ 1) E) : R.Le X (X * E) :=
  R.le_trans (R.le_of_eqv (RE.eqv [X] (e1 := .var 0) (e2 := .mul (.var 0) (.const 1)) fun v => by qringc))
    (R.mul_le_mul_left' hX hE)

/-- `1 ≤ π N′`. -/
theorem one_le_piN (a b : Int) : R.Le (R.ofQ 1) (R.pi * R.ofQ (mq (Nn a b))) := by
  have h1 : R.Le (R.ofQ 1) R.pi := R.le_trans (R.le_of_eqv (R.ofQ_eqv (by unfold Q.Eqv invSucc; decide)))
    R.one_le_pi
  have h2 : R.Le (R.ofQ 1) (R.ofQ (mq (Nn a b))) := R.ofQ_le (by
    unfold Q.Le mq ofInt; show (1 : Int) * 1 ≤ ((Nn a b : Nat) : Int) * 1; unfold Nn; omega)
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 1) (e2 := .mul (.const 1) (.const 1)) fun v => by qr2))
    (cl_mul_le h1 h2 (R.ofQ_le (by unfold Q.Le; decide)) (R.ofQ_le (by unfold Q.Le; decide)))

/-- `|a| + |b| ≤ N′`. -/
theorem ab_le_Nn (a b : Int) : a.natAbs + b.natAbs ≤ Nn a b := by
  have h1 := nat_le_sq a
  have h2 := nat_le_sq b
  have h3 := bsq_nn a
  have h4 := bsq_nn b
  have hT : (((a * a + b * b).toNat : Nat) : Int) = a * a + b * b := Int.toNat_of_nonneg (by omega)
  unfold Nn
  generalize (a * a + b * b).toNat = T at *
  generalize a.natAbs = A at *
  generalize b.natAbs = B at *
  generalize a * a = X at *
  generalize b * b = Y at *
  omega

/-- `a² + b² ≤ N′`. -/
theorem sq_le_Nn (a b : Int) : a * a + b * b ≤ ((Nn a b : Nat) : Int) := by
  have h3 := bsq_nn a
  have h4 := bsq_nn b
  have hT : (((a * a + b * b).toNat : Nat) : Int) = a * a + b * b := Int.toNat_of_nonneg (by omega)
  unfold Nn
  rw [Int.natCast_add]
  generalize (a * a + b * b).toNat = T at *
  generalize a * a = X at *
  generalize b * b = Y at *
  omega

theorem pi_one : R.Le (R.ofQ 1) R.pi :=
  R.le_trans (R.le_of_eqv (R.ofQ_eqv (by unfold Q.Eqv invSucc; decide))) R.one_le_pi

theorem q0le1 : Q.Le 0 1 := by unfold Q.Le; decide

/-! ## The product decay of the integrand -/

section Dom

variable {L : Nat} {y : R} (hy : R.Le (R.ofQ (invSucc L)) y)

include hy in
/-- `y/4 ≥ 1/(4L+4)`. -/
theorem hy4 : R.Le (R.ofQ (invSucc (4 * L + 3))) (R.ofQ (invSucc 3) * y) := by
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc (4 * L + 3)))
    (e2 := .mul (.const (invSucc 3)) (.const (invSucc L))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv invSucc; simp only [mul_num, mul_den]; push_cast; iring))
    (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 3)) hy)

/-- `‖πy[a≡r][b≡s]α‖ ≤ πy N′`. -/
theorem cA_le (P r s : Nat) {y : R} (hy0 : R.Le (R.ofQ 0) y) (a b : Int) :
    R.Le (norm (cA P r s y a b)) ((R.pi * y) * R.ofQ (mq (Nn a b))) := by
  have hc : R.Le (R.ofQ 0) (R.pi * y) := R.mul_nonneg bpi_nn hy0
  refine R.le_trans (norm_mul_le _ _) (cl_mul_le (R.le_of_eqv (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg hc)))
    (R.le_trans (icl_mul_le P r a _) (R.le_trans (icl_mul_le P s b _) (R.le_trans (alpha_le a b)
      (R.ofQ_le (ofInt_le (Int.ofNat_le.2 (ab_le_Nn a b))))))) (norm_nonneg _) (norm_nonneg _))

/-- `‖e^{σ − λe^σ}‖ ≤ 2 e^{σ − Re λ e^σ}`. -/
theorem eE1_le (y : R) (a b : Int) (σ : R) :
    R.Le (norm (eE (ofR (R.ofQ 1)) (-lamC y a b) σ))
      (R.ofQ (mq 2) * R.exp (R.ofQ 1 * σ + -((R.pi * R.ofQ (mq (Nn a b)) * y) * R.exp σ))) :=
  R.le_trans (norm_exp_le2 _) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
    (R.le_of_eqv (R.exp_respects (eE_re _ _ _))))

/-- `πyN′ · 2e^{σ − w} = 2 w e^{−w}`, `w = πN′y e^σ`. -/
theorem wexp_alg (y N σ : R) :
    R.Eqv (((R.pi * y) * N) * (R.ofQ (mq 2) * R.exp (R.ofQ 1 * σ + -((R.pi * N * y) * R.exp σ))))
      (R.ofQ (mq 2) * (((R.pi * N * y) * R.exp σ) * R.exp (-((R.pi * N * y) * R.exp σ)))) := by
  have e : R.Eqv (R.exp (R.ofQ 1 * σ + -((R.pi * N * y) * R.exp σ)))
      (R.exp σ * R.exp (-((R.pi * N * y) * R.exp σ))) :=
    R.eqv_trans (R.exp_respects (R.add_respects (RE.eqv [σ] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0)
      fun v => by qringc) (R.eqv_refl _))) (R.exp_add _ _)
  refine R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _) e)) ?_
  exact RE.eqv [R.pi, y, N, R.exp σ, R.exp (-((R.pi * N * y) * R.exp σ))]
    (e1 := .mul (.mul (.mul (.var 0) (.var 1)) (.var 2)) (.mul (.const (mq 2)) (.mul (.var 3) (.var 4))))
    (e2 := .mul (.const (mq 2)) (.mul (.mul (.mul (.mul (.var 0) (.var 2)) (.var 1)) (.var 3)) (.var 4)))
    fun v => by qring

include hy in
/-- The exponent split: `π a² y/4 + π b² y/4 + κ e^σ ≤ w/2`. -/
theorem expo_split (a b : Int) {σ : R} (hσ : R.Le (R.ofQ 0) σ) :
    R.Le (R.pi * R.ofQ (ofInt (a * a)) * (R.ofQ (invSucc 3) * y) + R.pi * R.ofQ (ofInt (b * b)) *
        (R.ofQ (invSucc 3) * y) + R.ofQ (invSucc (4 * L + 3)) * R.exp σ)
      (R.ofQ (invSucc 1) * ((R.pi * R.ofQ (mq (Nn a b)) * y) * R.exp σ)) := by
  have hy0 : R.Le (R.ofQ 0) y := lat_y0 hy
  have hy4' : R.Le (R.ofQ 0) (R.ofQ (invSucc 3) * y) := R.mul_nonneg (R.ofQ_le (invSucc_nonneg 3)) hy0
  have hu : R.Le (R.ofQ 0) (R.pi * (R.ofQ (invSucc 3) * y)) := R.mul_nonneg bpi_nn hy4'
  have hE : R.Le (R.ofQ 1) (R.exp σ) := R.one_le_exp hσ
  have hN : R.Le (R.ofQ 1) (R.ofQ (mq (Nn a b))) := R.ofQ_le (by
    unfold Q.Le mq ofInt; show (1 : Int) * 1 ≤ ((Nn a b : Nat) : Int) * 1; unfold Nn; omega)
  have hsq : R.Le (R.ofQ (ofInt (a * a)) + R.ofQ (ofInt (b * b))) (R.ofQ (mq (Nn a b))) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (ofInt (a * a))) (.const (ofInt (b * b))))
      (e2 := .const (ofInt (a * a + b * b))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv ofInt; simp only [add_num, add_den]; push_cast; iring))
      (R.ofQ_le (ofInt_le (sq_le_Nn a b)))
  -- κ ≤ π y/4
  have hk : R.Le (R.ofQ (invSucc (4 * L + 3))) (R.pi * (R.ofQ (invSucc 3) * y)) :=
    R.le_trans (hy4 hy) (R.le_trans (R.le_of_eqv (RE.eqv [R.ofQ (invSucc 3) * y] (e1 := .var 0)
      (e2 := .mul (.const 1) (.var 0)) fun v => by qringc)) (R.mul_le_mul_nonneg pi_one hy4'))
  have hE0 : R.Le (R.ofQ 0) (R.exp σ) := R.exp_nonneg σ
  -- step 1: ≤ u N + u E, u = π y/4
  have s1 : R.Le (R.pi * R.ofQ (ofInt (a * a)) * (R.ofQ (invSucc 3) * y) + R.pi * R.ofQ (ofInt (b * b)) *
        (R.ofQ (invSucc 3) * y) + R.ofQ (invSucc (4 * L + 3)) * R.exp σ)
      ((R.pi * (R.ofQ (invSucc 3) * y)) * R.ofQ (mq (Nn a b)) + (R.pi * (R.ofQ (invSucc 3) * y)) * R.exp σ) := by
    refine R.add_le_add (R.le_trans (R.le_of_eqv ?_) (R.mul_le_mul_left' hu hsq))
      (R.mul_le_mul_nonneg hk hE0)
    exact RE.eqv [R.pi, R.ofQ (ofInt (a * a)), R.ofQ (ofInt (b * b)), R.ofQ (invSucc 3) * y]
      (e1 := .add (.mul (.mul (.var 0) (.var 1)) (.var 3)) (.mul (.mul (.var 0) (.var 2)) (.var 3)))
      (e2 := .mul (.mul (.var 0) (.var 3)) (.add (.var 1) (.var 2))) fun v => by qring
  refine R.le_trans s1 ?_
  -- step 2: u N + u E ≤ 2 u N E
  have p1 : R.Le (R.ofQ 0) ((R.pi * (R.ofQ (invSucc 3) * y)) * (R.ofQ (mq (Nn a b)) * (R.exp σ + -R.ofQ 1))) :=
    R.mul_nonneg hu (R.mul_nonneg (R.le_trans (R.ofQ_le q0le1) hN) (R.sub_nonneg hE))
  have p2 : R.Le (R.ofQ 0) ((R.pi * (R.ofQ (invSucc 3) * y)) * (R.exp σ * (R.ofQ (mq (Nn a b)) + -R.ofQ 1))) :=
    R.mul_nonneg hu (R.mul_nonneg hE0 (R.sub_nonneg hN))
  refine R.le_trans (R.le_of_eqv (RE.eqv [(R.pi * (R.ofQ (invSucc 3) * y)) * R.ofQ (mq (Nn a b)) +
      (R.pi * (R.ofQ (invSucc 3) * y)) * R.exp σ] (e1 := .var 0)
      (e2 := .add (.add (.var 0) (.const 0)) (.const 0)) fun v => by qringc))
    (R.le_trans (R.add_le_add (R.add_le_add (R.le_refl _) p1) p2) (R.le_of_eqv ?_))
  exact RE.eqv [R.pi, R.ofQ (mq (Nn a b)), y, R.exp σ]
    (e1 := .add (.add (.add (.mul (.mul (.var 0) (.mul (.const (invSucc 3)) (.var 2))) (.var 1))
        (.mul (.mul (.var 0) (.mul (.const (invSucc 3)) (.var 2))) (.var 3)))
      (.mul (.mul (.var 0) (.mul (.const (invSucc 3)) (.var 2))) (.mul (.var 1) (.add (.var 3) (.neg (.const 1))))))
      (.mul (.mul (.var 0) (.mul (.const (invSucc 3)) (.var 2))) (.mul (.var 3) (.add (.var 1) (.neg (.const 1))))))
    (e2 := .mul (.const (invSucc 1)) (.mul (.mul (.mul (.var 0) (.var 1)) (.var 2)) (.var 3))) fun v => by
      simp only [RE.ev]; generalize v 0 = x0; generalize v 1 = x1; generalize v 2 = x2; generalize v 3 = x3
      unfold Q.Eqv invSucc
      simp only [add_num, add_den, mul_num, mul_den, neg_num, neg_den, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl]; push_cast; iring

/-- The decay constants of the integrand. -/
abbrev phiB (L : Nat) : Nat := latKP (4 * L + 3) + 1
abbrev phiEB (L : Nat) : Nat := eB ((0 + 1) * (0 + 1) * (2 * (4 * L + 3) + 1 + 1))
abbrev phiA (L : Nat) : Nat := 4 * phiB L * phiEB L * 6

theorem phi_exp3_alg (A B C : R) : R.Eqv (R.exp (-(A + B + C))) ((R.exp (-A) * R.exp (-B)) * R.exp (-C)) := by
  refine R.eqv_trans (R.exp_respects (RE.eqv [A, B, C] (e1 := .neg (.add (.add (.var 0) (.var 1)) (.var 2)))
    (e2 := .add (.add (.neg (.var 0)) (.neg (.var 1))) (.neg (.var 2))) fun v => by qring)) ?_
  exact R.eqv_trans (R.exp_add _ _) (R.mul_respects (R.exp_add _ _) (R.eqv_refl _))

theorem phi_fin_alg (Kg E : Nat) (ba bb r : R) :
    R.Eqv (R.ofQ (mq 2) * (R.ofQ (mq 2) * (((R.ofQ (mq Kg) * ba) * (R.ofQ (mq Kg) * bb)) *
        (R.ofQ (mq E) * (R.ofQ (mq 6) * r)))))
      (((R.ofQ (mq (4 * Kg * E * 6)) * ba) * (R.ofQ (mq Kg) * bb)) * r) :=
  RE.eqv [ba, bb, r]
    (e1 := .mul (.const (mq 2)) (.mul (.const (mq 2)) (.mul (.mul (.mul (.const (mq Kg)) (.var 0))
      (.mul (.const (mq Kg)) (.var 1))) (.mul (.const (mq E)) (.mul (.const (mq 6)) (.var 2))))))
    (e2 := .mul (.mul (.mul (.const (mq (4 * Kg * E * 6))) (.var 0)) (.mul (.const (mq Kg)) (.var 1))) (.var 2))
    fun v => by
      simp only [RE.ev]; generalize v 0 = x0; generalize v 1 = x1; generalize v 2 = x2
      unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, Int.natCast_mul]; push_cast; iring

include hy in
/-- **The product decay of the lattice integrand**:
`‖phiC a b x‖ ≤ (phiA (|a|′+1)^{−2}) (phiB (|b|′+1)^{−2}) (n+1)^{−2}` for `|x| ≥ n`. -/
theorem phiC_dom (P r s : Nat) (a b : Int) (n : Nat) (x : R) (hx : R.Le (R.ofQ (mq n)) (R.abs x)) :
    R.Le (norm (phiC P r s y a b x))
      (((R.ofQ (mq (phiA L)) * bRp 0 (zi a)) * (R.ofQ (mq (phiB L)) * bRp 0 (zi b))) * r2 n) := by
  have hy0 : R.Le (R.ofQ 0) y := lat_y0 hy
  have hσ : R.Le (R.ofQ 0) (R.abs x) := R.abs_nonneg x
  have hw : R.Le (R.ofQ 0) ((R.pi * R.ofQ (mq (Nn a b)) * y) * R.exp (R.abs x)) :=
    R.mul_nonneg (R.mul_nonneg (R.mul_nonneg bpi_nn (R.ofQ_le (ofInt_nonneg _))) hy0) (R.exp_nonneg _)
  have hg := zd_gE (hy4 hy)
  -- the three exponential factors
  have hA : R.Le (R.exp (-(R.pi * R.ofQ (ofInt (a * a)) * (R.ofQ (invSucc 3) * y))))
      (R.ofQ (mq (phiB L)) * bRp 0 (zi a)) := R.le_of_eqv_of_le (R.eqv_symm (gq_norm _ _)) (hg a)
  have hB : R.Le (R.exp (-(R.pi * R.ofQ (ofInt (b * b)) * (R.ofQ (invSucc 3) * y))))
      (R.ofQ (mq (phiB L)) * bRp 0 (zi b)) := R.le_of_eqv_of_le (R.eqv_symm (gq_norm _ _)) (hg b)
  have hK : R.Le (R.exp (-(R.ofQ (invSucc (4 * L + 3)) * R.exp (R.abs x))))
      (R.ofQ (mq (phiEB L)) * (R.ofQ (mq 6) * r2 n)) := by
    refine R.le_of_eqv_of_le (R.exp_respects (RE.eqv [R.abs x, R.ofQ (invSucc (4 * L + 3)) * R.exp (R.abs x)]
      (e1 := .neg (.var 1)) (e2 := .add (.mul (.const (mq 0)) (.var 0)) (.neg (.var 1))) fun v => by
        simp only [RE.ev]; generalize v 0 = x0; generalize v 1 = x1; unfold Q.Eqv mq ofInt
        simp only [add_num, add_den, mul_num, mul_den, neg_num, neg_den]; push_cast; iring))
      (R.le_trans (absorb_kappa 0 (4 * L + 3) hσ) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
        (R.le_trans (R.exp_mono (R.neg_le_neg hx)) (exp_neg_n_le n))))
  have h3 : R.Le (R.exp (-(R.ofQ (invSucc 1) * ((R.pi * R.ofQ (mq (Nn a b)) * y) * R.exp (R.abs x)))))
      (((R.ofQ (mq (phiB L)) * bRp 0 (zi a)) * (R.ofQ (mq (phiB L)) * bRp 0 (zi b))) *
        (R.ofQ (mq (phiEB L)) * (R.ofQ (mq 6) * r2 n))) :=
    R.le_trans (R.exp_mono (R.neg_le_neg (expo_split hy a b hσ))) (R.le_of_eqv_of_le (phi_exp3_alg _ _ _)
      (cl_mul_le (cl_mul_le hA hB (R.exp_nonneg _) (R.exp_nonneg _)) hK
        (R.mul_nonneg (R.exp_nonneg _) (R.exp_nonneg _)) (R.exp_nonneg _)))
  refine R.le_trans (norm_mul_le _ _) (R.le_trans (cl_mul_le (cA_le P r s hy0 a b) (eE1_le y a b _)
    (norm_nonneg _) (norm_nonneg _)) (R.le_of_eqv_of_le (wexp_alg _ _ _) ?_))
  refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (xexp_le hw)) ?_
  exact R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.mul_le_mul_left'
    (R.ofQ_le (ofInt_nonneg _)) h3)) (R.le_of_eqv (phi_fin_alg _ _ _ _ _))

end Dom

/-- Constant-only `CE` goals. -/
macro "clcer" : tactic => `(tactic| first | cering | (simp only [CE.ri, RE.ev]; done) |
  (simp only [CE.ri, RE.ev]; unfold Q.Eqv; decide))

/-! ## The integral of one lattice term (FTC: `λ T_λ(1) = e^{−λ}`) -/

theorem cl_ofR_mul (a b : R) : Eqv (ofR a * ofR b) (ofR (a * b)) :=
  ⟨RE.eqv [a, b] (e1 := .add (.mul (.var 0) (.var 1)) (.neg (.mul (.const 0) (.const 0))))
      (e2 := .mul (.var 0) (.var 1)) fun v => by qringc,
   RE.eqv [a, b] (e1 := .add (.mul (.var 0) (.const 0)) (.mul (.const 0) (.var 1))) (e2 := .const 0)
     fun v => by qringc⟩

theorem cl_neg_ofR (x : R) : Eqv (-(ofR x)) (ofR (-x)) :=
  ⟨R.eqv_refl _, RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun v => by qr2⟩

/-- `1/N′ · N′ = 1`. -/
theorem clnq_Nn (a b : Int) : Q.Eqv (clnq a b * mq (Nn a b)) 1 := by
  unfold clnq Nn
  generalize (a * a + b * b).toNat - 1 = k
  unfold Q.Eqv invSucc mq ofInt; simp only [mul_num, mul_den]
  show (1 * ((k + 1 : Nat) : Int)) * 1 = 1 * (((k + 1) * 1 : Nat) : Int)
  push_cast; iring

/-- `π y = (1/N′) λ`. -/
theorem piy_eq (y : R) (a b : Int) : Eqv (ofR (R.pi * y)) (ofR (R.ofQ (clnq a b)) * lamC y a b) := by
  refine eqv_trans (ofR_respects' ?_) (eqv_symm (cl_ofR_mul _ _))
  refine R.eqv_trans (RE.eqv [R.pi * y] (e1 := .var 0) (e2 := .mul (.const 1) (.var 0)) fun v => by qringc) ?_
  refine R.eqv_trans (R.mul_respects (R.ofQ_eqv (Q.eqv_symm (clnq_Nn a b))) (R.eqv_refl _)) ?_
  refine RE.eqv [R.pi, y] (e1 := .mul (.const (clnq a b * mq (Nn a b))) (.mul (.var 0) (.var 1)))
    (e2 := .mul (.const (clnq a b)) (.mul (.mul (.var 0) (.const (mq (Nn a b)))) (.var 1))) fun v => ?_
  simp only [RE.ev]
  generalize clnq a b = c; generalize mq (Nn a b) = m; generalize v 0 = x0; generalize v 1 = x1
  unfold Q.Eqv; simp only [mul_num, mul_den]; push_cast; iring

theorem term_alg (c lam ir is α T E : Cx) (hT : Eqv (lam * T) E) :
    Eqv (((c * lam) * (ir * (is * α))) * T) (ir * (is * ((c * α) * E))) := by
  refine eqv_trans (CE.eqv [c, lam, ir, is, α, T]
    (e1 := .mul (.mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.mul (.var 3) (.var 4)))) (.var 5))
    (e2 := .mul (.var 2) (.mul (.var 3) (.mul (.mul (.var 0) (.var 4)) (.mul (.var 1) (.var 5)))))
    (fun v => by cering) (fun v => by cering)) ?_
  exact mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) hT))

/-- `e^{−λ} = e^{−πa²y} e^{−πb²y}` off the origin. -/
theorem expl_gq (y : R) {a b : Int} (h : a * a + b * b ≠ 0) :
    Eqv (exp (-lamC y a b)) (gq y (a * a) * gq y (b * b)) := by
  have h3 := bsq_nn a
  have h4 := bsq_nn b
  have hT : (((a * a + b * b).toNat : Nat) : Int) = a * a + b * b := Int.toNat_of_nonneg (by omega)
  have hN : ((Nn a b : Nat) : Int) = a * a + b * b := by unfold Nn; omega
  have hq : R.Eqv (R.pi * R.ofQ (mq (Nn a b)) * y)
      (R.pi * R.ofQ (ofInt (a * a)) * y + R.pi * R.ofQ (ofInt (b * b)) * y) := by
    refine RE.eqv [R.pi, y] (e1 := .mul (.mul (.var 0) (.const (mq (Nn a b)))) (.var 1))
      (e2 := .add (.mul (.mul (.var 0) (.const (ofInt (a * a)))) (.var 1))
        (.mul (.mul (.var 0) (.const (ofInt (b * b)))) (.var 1))) fun v => ?_
    simp only [RE.ev]; unfold mq; rw [hN]
    generalize a * a = X; generalize b * b = Y; generalize v 0 = x0; generalize v 1 = x1
    unfold Q.Eqv ofInt; simp only [add_num, add_den, mul_num, mul_den]; push_cast; iring
  refine eqv_trans (exp_respects (cl_neg_ofR _)) (eqv_trans (exp_ofR _) ?_)
  refine eqv_trans (ofR_respects' ?_) (eqv_symm (cl_ofR_mul _ _))
  refine R.eqv_trans (R.exp_respects (R.neg_respects hq)) (R.eqv_trans (R.exp_respects ?_) (R.exp_add _ _))
  exact RE.eqv [R.pi * R.ofQ (ofInt (a * a)) * y, R.pi * R.ofQ (ofInt (b * b)) * y]
    (e1 := .neg (.add (.var 0) (.var 1))) (e2 := .add (.neg (.var 0)) (.neg (.var 1))) fun v => by qring

theorem alpha_zero : Eqv (ofZ 0 + I * ofZ 0) (ofR (R.ofQ 0)) := by
  have e : Eqv (ofZ 0) (ofR (R.ofQ 0)) := ofR_respects' (R.ofQ_eqv (by unfold Q.Eqv ofInt; decide))
  exact eqv_trans (add_respects e (eqv_trans (mul_respects (eqv_refl _) e) (mul_zero_eqv _)))
    (CE.eqv [] (e1 := .add (.const 0) (.const 0)) (e2 := .const 0) (fun v => by clcer) (fun v => by clcer))

theorem term_zero (c ir is α X Y : Cx) (hα : Eqv α (ofR (R.ofQ 0))) :
    Eqv (ir * (is * ((c * α) * X))) (ir * (is * ((c * α) * Y))) := by
  have h : ∀ Z : Cx, Eqv ((c * α) * Z) (ofR (R.ofQ 0)) := fun Z =>
    eqv_trans (mul_respects (eqv_trans (mul_respects (eqv_refl _) hα) (mul_zero_eqv _)) (eqv_refl _))
      (zero_mul_eqv _)
  exact mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (eqv_trans (h X) (eqv_symm (h Y))))

theorem lamC_re {L : Nat} {y : R} (hy : R.Le (R.ofQ (invSucc L)) y) (a b : Int) :
    R.Le (R.ofQ (invSucc L)) (lamC y a b).re :=
  R.le_trans hy (R.le_trans (R.le_of_eqv (RE.eqv [y] (e1 := .var 0) (e2 := .mul (.const 1) (.var 0))
    fun v => by qringc)) (R.mul_le_mul_nonneg (one_le_piN a b) (lat_y0 hy)))

theorem norm_one_sub : R.Le (norm (ofR (R.ofQ 1) + -ofR (R.ofQ 1))) (R.ofQ (mq 0)) :=
  R.le_trans (R.le_of_eqv (norm_respects (CE.eqv [] (e1 := .add (.const 1) (.neg (.const 1))) (e2 := .const 0)
    (fun v => by clcer) (fun v => by clcer)))) (R.le_of_eqv (R.eqv_trans (norm_ofR _)
      (R.abs_of_nonneg (R.ofQ_le (by unfold Q.Le; decide)))))

/-- **`∫_0^∞ phiC a b = [a≡r][b≡s] e^{−π(a²+b²)y}/ᾱ`** (the class-sum summand `Cx.cgS`). -/
theorem phiC_int (P r s : Nat) {L : Nat} {y : R} (hy : R.Le (R.ofQ (invSucc L)) y) (a b : Int) {K : Nat}
    (hD : RDecay (phiC P r s y a b) K) :
    Eqv (HInt (phiC P r s y a b) (phiC_locuc P r s y a b) hD) (cgS P r s y a b) := by
  have hS : R.Le (norm (ofR (R.ofQ 1))) (R.ofQ (mq 1)) := norm_one_le
  have hl := lamC_re hy a b
  have hU0 := eE_locuc (ofR (R.ofQ 1)) (lamC y a b)
  have hD0 := eE_rdecay hS hl
  have e1 := HInt_congr_nonneg (phiC_locuc P r s y a b) hD (locuc_cmul (cA P r s y a b) hU0)
    (rdecay_cmul' (cA P r s y a b) hD0) fun u hu =>
      mul_respects (eqv_refl _) (eE_resp _ _ _ _ (R.abs_of_nonneg hu))
  have e2 := HInt_cmul (cA P r s y a b) hU0 hD0 (locuc_cmul (cA P r s y a b) hU0) (rdecay_cmul' (cA P r s y a b) hD0)
  refine eqv_trans e1 (eqv_trans e2 ?_)
  -- `λ T = e^{−λ}`
  have hrec := Tint_rec hS norm_one_sub hl
  have hT : Eqv (lamC y a b * Tint (ofR (R.ofQ 1)) (lamC y a b) hS hl) (exp (-lamC y a b)) :=
    eqv_trans hrec (eqv_trans (add_respects (eqv_refl _) (eqv_trans (mul_respects (CE.eqv []
      (e1 := .add (.const 1) (.neg (.const 1))) (e2 := .const 0) (fun v => by clcer) (fun v => by clcer))
      (eqv_refl _)) (zero_mul_eqv _))) (CE.eqv [exp (-lamC y a b)] (e1 := .add (.var 0) (.const 0))
        (e2 := .var 0) (fun v => by cering) (fun v => by cering)))
  have e3 := term_alg (ofR (R.ofQ (clnq a b))) (lamC y a b) (icl P r a) (icl P s b) (ofZ a + I * ofZ b) _ _ hT
  refine eqv_trans (mul_respects (mul_respects (piy_eq y a b) (eqv_refl _)) (eqv_refl _)) (eqv_trans e3 ?_)
  unfold cgS cgT wA
  by_cases h : a * a + b * b = 0
  · have h1 := nat_le_sq a
    have h2 := nat_le_sq b
    have h3 := bsq_nn a
    have h4 := bsq_nn b
    have hab : a.natAbs = 0 ∧ b.natAbs = 0 := by
      generalize a * a = X at *
      generalize b * b = Y at *
      exact ⟨by omega, by omega⟩
    have ha : a = 0 := Int.natAbs_eq_zero.1 hab.1
    have hb : b = 0 := Int.natAbs_eq_zero.1 hab.2
    subst ha; subst hb
    exact term_zero _ _ _ _ _ _ alpha_zero
  · exact mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (expl_gq y h)))

/-! ## The class sum as an integral -/

section ClsInt

variable (P r s : Nat) {L : Nat} {y : R} (hy : R.Le (R.ofQ (invSucc L)) y)

/-- **The integrated lattice integrand** `∫_0^∞ Σ_a Σ_b phiC a b` (iterated two-sided series inside). -/
def ClsInt : Cx :=
  HInt (tsumF (hbOut (phiC P r s y) (hb_tpb_in (phiC_dom hy P r s))) (hb_tpb_out (phiC_dom hy P r s)))
    (locuc_tsum (hb_locuc_out (phiC_locuc P r s y) (phiC_dom hy P r s)) (hb_tpb_out (phiC_dom hy P r s)))
    (rdecay_of (tdecay_tsum (hb_tpb_out (phiC_dom hy P r s))))

/-- **The class sum is the integral of its lattice integrand**:
`Σ_{α ≡ r+si} e^{−π|α|²y}/ᾱ = ∫_0^∞ Σ_a Σ_b phiC a b` (termwise FTC + `Cx.HInt_bzs2`). -/
theorem Cls1_int : Eqv (Cls1 P r s hy) (ClsInt P r s hy) := by
  refine eqv_symm (eqv_trans (HInt_bzs2 (phiC_locuc P r s y) (phiC_dom hy P r s)) ?_)
  exact bzs_congr _ _ fun a => bzs_congr _ _ fun b => phiC_int P r s hy a b _

end ClsInt

/-! ## The integrand is the theta integrand at `y e^σ` -/

theorem clThS_alg (ir is A B Ga Gb : Cx) :
    Eqv ((ir * (A * Ga)) * (is * Gb) + I * ((ir * Ga) * (is * (B * Gb)))) ((ir * (is * (A + I * B))) * (Ga * Gb)) :=
  CE.eqv [ir, is, A, B, Ga, Gb, I]
    (e1 := .add (.mul (.mul (.var 0) (.mul (.var 2) (.var 4))) (.mul (.var 1) (.var 5)))
      (.mul (.var 6) (.mul (.mul (.var 0) (.var 4)) (.mul (.var 1) (.mul (.var 3) (.var 5))))))
    (e2 := .mul (.mul (.var 0) (.mul (.var 1) (.add (.var 2) (.mul (.var 6) (.var 3))))) (.mul (.var 4) (.var 5)))
    (fun v => by cering) (fun v => by cering)

theorem cl_ofR_add (x h : R) : Eqv (ofR x + ofR h) (ofR (x + h)) :=
  ⟨R.eqv_refl _, RE.eqv [] (e1 := .add (.const 0) (.const 0)) (e2 := .const 0) fun v => by qr2⟩

theorem eE1_core (σ X : R) :
    R.Eqv (σ + -X * R.exp σ) (σ + -(X * R.exp σ)) :=
  R.add_respects (R.eqv_refl _) (RE.eqv [X, R.exp σ] (e1 := .mul (.neg (.var 0)) (.var 1))
    (e2 := .neg (.mul (.var 0) (.var 1))) fun v => by qring)

/-- `e^{σ − λe^σ}` is real. -/
theorem eE1_real (y : R) (a b : Int) (σ : R) :
    Eqv (eE (ofR (R.ofQ 1)) (-lamC y a b) σ)
      (ofR (R.exp (σ + -((R.pi * R.ofQ (mq (Nn a b)) * y) * R.exp σ)))) := by
  refine eqv_trans (exp_respects ?_) (exp_ofR _)
  refine eqv_trans (add_respects (one_mul_eqv' _) (eqv_trans (mul_respects (cl_neg_ofR _) (exp_ofR σ))
    (cl_ofR_mul _ _))) ?_
  exact eqv_trans (cl_ofR_add _ _) (ofR_respects' (eE1_core σ _))

theorem real_core (p y A B X : R) (σ : R) (hq : R.Eqv (X * R.exp σ) (A + B)) :
    R.Eqv ((p * y) * R.exp (σ + -(X * R.exp σ))) ((p * (y * R.exp σ)) * (R.exp (-A) * R.exp (-B))) := by
  have e1 : R.Eqv (R.exp (σ + -(X * R.exp σ))) (R.exp σ * (R.exp (-A) * R.exp (-B))) := by
    refine R.eqv_trans (R.exp_add _ _) (R.mul_respects (R.eqv_refl _) ?_)
    refine R.eqv_trans (R.exp_respects (R.neg_respects hq)) (R.eqv_trans (R.exp_respects ?_) (R.exp_add _ _))
    exact RE.eqv [A, B] (e1 := .neg (.add (.var 0) (.var 1))) (e2 := .add (.neg (.var 0)) (.neg (.var 1)))
      fun v => by qring
  refine R.eqv_trans (R.mul_respects (R.eqv_refl _) e1) ?_
  exact RE.eqv [p, y, R.exp σ, R.exp (-A), R.exp (-B)]
    (e1 := .mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.mul (.var 3) (.var 4))))
    (e2 := .mul (.mul (.var 0) (.mul (.var 1) (.var 2))) (.mul (.var 3) (.var 4))) fun v => by qring

/-- Off the origin: `π y e^{σ − πN y e^σ} = π (ye^σ) e^{−πa²ye^σ} e^{−πb²ye^σ}`. -/
theorem real_gq (y σ : R) {a b : Int} (h : a * a + b * b ≠ 0) :
    Eqv (ofR (R.pi * y) * ofR (R.exp (σ + -((R.pi * R.ofQ (mq (Nn a b)) * y) * R.exp σ))))
      (ofR (R.pi * (y * R.exp σ)) * (gq (y * R.exp σ) (a * a) * gq (y * R.exp σ) (b * b))) := by
  have h3 := bsq_nn a
  have h4 := bsq_nn b
  have hT : (((a * a + b * b).toNat : Nat) : Int) = a * a + b * b := Int.toNat_of_nonneg (by omega)
  have hN : ((Nn a b : Nat) : Int) = a * a + b * b := by unfold Nn; omega
  have hq : R.Eqv ((R.pi * R.ofQ (mq (Nn a b)) * y) * R.exp σ)
      (R.pi * R.ofQ (ofInt (a * a)) * (y * R.exp σ) + R.pi * R.ofQ (ofInt (b * b)) * (y * R.exp σ)) := by
    refine RE.eqv [R.pi, y, R.exp σ] (e1 := .mul (.mul (.mul (.var 0) (.const (mq (Nn a b)))) (.var 1)) (.var 2))
      (e2 := .add (.mul (.mul (.var 0) (.const (ofInt (a * a)))) (.mul (.var 1) (.var 2)))
        (.mul (.mul (.var 0) (.const (ofInt (b * b)))) (.mul (.var 1) (.var 2)))) fun v => ?_
    simp only [RE.ev]; unfold mq; rw [hN]
    generalize a * a = X; generalize b * b = Y; generalize v 0 = x0; generalize v 1 = x1; generalize v 2 = x2
    unfold Q.Eqv ofInt; simp only [add_num, add_den, mul_num, mul_den]; push_cast; iring
  refine eqv_trans (cl_ofR_mul _ _) (eqv_trans (ofR_respects' (real_core _ _ _ _ _ σ hq)) ?_)
  exact eqv_symm (eqv_trans (mul_respects (eqv_refl _) (cl_ofR_mul _ _)) (cl_ofR_mul _ _))

theorem sw3_alg (A B C : Cx) : Eqv ((A * B) * C) (B * (A * C)) :=
  CE.eqv [A, B, C] (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2)) (e2 := .mul (.var 1) (.mul (.var 0) (.var 2)))
    (fun v => by cering) (fun v => by cering)

theorem sw3b_alg (A B C : Cx) : Eqv (A * (B * C)) (B * (A * C)) :=
  CE.eqv [A, B, C] (e1 := .mul (.var 0) (.mul (.var 1) (.var 2))) (e2 := .mul (.var 1) (.mul (.var 0) (.var 2)))
    (fun v => by cering) (fun v => by cering)

/-- **Pointwise**: `phiC a b x = π (ye^σ) · clThS (ye^σ) a b` (`σ = |x|`). -/
theorem phiC_pt (P r s : Nat) (y : R) (a b : Int) (x : R) :
    Eqv (phiC P r s y a b x) (ofR (R.pi * (y * R.exp (R.abs x))) * clThS P r s (y * R.exp (R.abs x)) a b) := by
  have e1 := clThS_alg (icl P r a) (icl P s b) (ofZ a) (ofZ b) (gq (y * R.exp (R.abs x)) (a * a))
    (gq (y * R.exp (R.abs x)) (b * b))
  refine eqv_trans (mul_respects (eqv_refl _) (eE1_real y a b (R.abs x))) ?_
  refine eqv_trans ?_ (mul_respects (eqv_refl _) (eqv_symm e1))
  refine eqv_trans (sw3_alg _ _ _) (eqv_trans ?_ (sw3b_alg _ _ _))
  by_cases h : a * a + b * b = 0
  · have h1 := nat_le_sq a
    have h2 := nat_le_sq b
    have h3 := bsq_nn a
    have h4 := bsq_nn b
    have hab : a.natAbs = 0 ∧ b.natAbs = 0 := by
      generalize a * a = X at *
      generalize b * b = Y at *
      exact ⟨by omega, by omega⟩
    have hα : Eqv (ofZ a + I * ofZ b) (ofR (R.ofQ 0)) := by
      rw [Int.natAbs_eq_zero.1 hab.1, Int.natAbs_eq_zero.1 hab.2]; exact alpha_zero
    have z : ∀ W : Cx, Eqv ((icl P r a * (icl P s b * (ofZ a + I * ofZ b))) * W) (ofR (R.ofQ 0)) := fun W =>
      eqv_trans (mul_respects (mul_respects (eqv_refl _) (eqv_trans (mul_respects (eqv_refl _) hα)
        (mul_zero_eqv _))) (eqv_refl _)) (eqv_trans (mul_respects (mul_zero_eqv _) (eqv_refl _)) (zero_mul_eqv _))
    exact eqv_trans (z _) (eqv_symm (z _))
  · exact mul_respects (eqv_refl _) (real_gq y (R.abs x) h)

theorem yexp_ge {L : Nat} {y : R} (hy : R.Le (R.ofQ (invSucc L)) y) (σ : R) (hσ : R.Le (R.ofQ 0) σ) :
    R.Le (R.ofQ (invSucc L)) (y * R.exp σ) :=
  R.le_trans hy (le_mul_E (lat_y0 hy) (R.one_le_exp hσ))

section Sum

variable (P r s : Nat) {L : Nat} {y : R} (hy : R.Le (R.ofQ (invSucc L)) y)

/-- **The summed integrand is `π (ye^σ) Θ(ye^σ)`**: `Σ_a Σ_b phiC a b x = π ye^{|x|} · Th1(ye^{|x|})`. -/
theorem phiC_sum (x : R) :
    Eqv (tsumF (hbOut (phiC P r s y) (hb_tpb_in (phiC_dom hy P r s))) (hb_tpb_out (phiC_dom hy P r s)) x)
      (ofR (R.pi * (y * R.exp (R.abs x))) * Th1 P r s (yexp_ge hy (R.abs x) (R.abs_nonneg x))) := by
  have hY := yexp_ge hy (R.abs x) (R.abs_nonneg x)
  have hin : ∀ a, Eqv (tsumF (hbIn (phiC P r s y) a) (hb_tpb_in (phiC_dom hy P r s) a) x)
      (ofR (R.pi * (y * R.exp (R.abs x))) * bzs (fun b => clThS P r s (y * R.exp (R.abs x)) a b)
        (pd_row (clThS_dom hY P r s) a)) := fun a =>
    eqv_trans (dLim_congr _ (zd_bzt (zd_cmul (ofR (R.pi * (y * R.exp (R.abs x)))) (pd_row (clThS_dom hY P r s) a)))
      fun m => add_respects (phiC_pt P r s y a _ x) (phiC_pt P r s y a _ x))
      (bzs_cmul _ (pd_row (clThS_dom hY P r s) a) (zd_cmul _ (pd_row (clThS_dom hY P r s) a)))
  unfold Th1
  exact eqv_trans (dLim_congr _ (zd_bzt (zd_cmul (ofR (R.pi * (y * R.exp (R.abs x)))) (pd_R (clThS_dom hY P r s))))
    fun m => add_respects (hin _) (hin _)) (bzs_cmul _ (pd_R (clThS_dom hY P r s)) (zd_cmul _ (pd_R (clThS_dom hY P r s))))

end Sum

end Cx

/-! ## Axiom audit -/

/-- info: 'TDLean.Constructive.Cx.phiC_dom' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Constructive.Cx.phiC_dom

/-- info: 'TDLean.Constructive.Cx.phiC_int' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Constructive.Cx.phiC_int

/-- info: 'TDLean.Constructive.Cx.Cls1_int' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Constructive.Cx.Cls1_int

/-- info: 'TDLean.Constructive.Cx.ClsInt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Constructive.Cx.ClsInt

/-- info: 'TDLean.Constructive.Cx.phiC_sum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Constructive.Cx.phiC_sum

/-- info: 'TDLean.Constructive.Cx.phiC_pt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Constructive.Cx.phiC_pt

/-- info: 'TDLean.Constructive.Cx.phiC_locuc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Constructive.Cx.phiC_locuc

/-- info: 'TDLean.Constructive.Cx.xexp_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Constructive.Cx.xexp_le

/-- info: 'TDLean.Constructive.Cx.expo_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Constructive.Cx.expo_split

end TDLean.Constructive
