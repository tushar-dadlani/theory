/-
  TDLean.Constructive.CxJgOddB -- **W1083: odd Taylor identities of the theta kernel at `0`** (move 15, P4).

  The real theta transformation `Cx.theta_u`, `e^{u/2}(1 + 2ψ(eᵘ)) = 1 + 2ψ(e^{−u})`, is the level-0 statement of
  `Cx.jo_step` (CxJgOddA) for the list `L₀ = [(2, +, 0, 1/2), (−2, −, 0, 0)]` and `X = e^{u/2} − 1`
  (`Cx.jo_lev0`). Five applications of the level lemma give the derivatives of order `k ≤ 5` of the identity on
  `|u| ≤ 1/4 − k/32` (`Cx.jo_lev1` … `Cx.jo_lev5`); at `u = 0` they read `Σₙ P_k(λₙ) e^{−λₙ} = −2^{−k}` with explicit
  polynomials `P_k` (the coefficients of the lists `Cx.jL k`). Linear combinations of the cases `k = 1, 3, 5` give,
  with `λₙ = π(n+1)²`:

  * **`Cx.jo_id_n1`**: `Σₙ (λₙ − 1/4) e^{−λₙ} = 1/8` (i.e. `4ψ′(1) + ψ(1) = −1/2`);
  * **`Cx.jo_id_c1`**: `Σₙ (−λₙ³ + (15/4)λₙ² − (15/8)λₙ) e^{−λₙ} = 0`, i.e. `Φ̃′(0) = 0` for CNV's kernel
    `Φ̃(u) = Σₙ λₙ e^{(5/4)u − λₙeᵘ}(λₙeᵘ − 3/2)`;
  * **`Cx.jo_id_c3`**: `Σₙ (−λₙ⁵ + (45/4)λₙ⁴ − (529/16)λₙ³ + (1635/64)λₙ² − (375/128)λₙ) e^{−λₙ} = 0`, i.e. `Φ̃‴(0) = 0`.

  These are the exact identities that the log-concavity of `Φ̃` near `u = 0` needs (move 15, §7 P4 state, obstacle 1(a)).
  RH is open; nothing here bears on it. Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxJgOddA

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- `joqr` without `push_cast` (core `push_cast` hits maxRecDepth here). -/
local macro "joqrN" : tactic =>
  `(tactic| (simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl]; (try iring)))


/-! ## Series helpers -/

theorem jo_db_congr {f g : Nat → Cx} {K j : Nat} (hf : DBound f K j) (h : ∀ n, Eqv (f n) (g n)) : DBound g K j :=
  fun n => R.le_of_eqv_of_le (norm_respects (eqv_symm (h n))) (hf n)

theorem jo_db_add {f g : Nat → Cx} {K K' j : Nat} (hf : DBound f K j) (hg : DBound g K' j) :
    DBound (fun n => f n + g n) (K + K') j := fun n =>
  R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (hf n) (hg n)) (R.le_of_eqv (RE.eqv
    [R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j)) n] (e1 := .add (.mul (.const (mq K)) (.var 0)) (.mul (.const (mq K')) (.var 0)))
    (e2 := .mul (.const (mq (K + K'))) (.var 0)) fun v => by joqr)))

theorem jo_db_cmul (c : Cx) {Kc : Nat} (hc : R.Le (norm c) (R.ofQ (mq Kc))) {f : Nat → Cx} {K j : Nat}
    (hf : DBound f K j) : DBound (fun n => c * f n) (Kc * K) j := fun n =>
  R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 hc (hf n) (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _))
    (R.le_of_eqv (RE.eqv [R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j)) n]
      (e1 := .mul (.const (mq Kc)) (.mul (.const (mq K)) (.var 0))) (e2 := .mul (.const (mq (Kc * K))) (.var 0))
      fun v => by joqr)))

/-! ## The lists -/

/-- `L₀ = [(2, +, 0, 1/2), (−2, −, 0, 0)]`: the terms `2e^{u/2}e^{−λeᵘ} − 2e^{−λe^{−u}}`. -/
def jL0 : List JoE := [(2, true, 0, invSucc 1), (-2, false, 0, 0)]

/-- `L_k = joDl^k L₀`. -/
def jL : Nat → List JoE
  | 0 => jL0
  | k + 1 => joDl (jL k)

/-- The domains `|u| ≤ 1/4 − k/32`. -/
def jRho : Nat → Q
  | 0 => invSucc 3
  | k + 1 => jRho k + -invSucc 31

/-! ## Level 0: the theta transformation -/

theorem jo_lev0_term (n : Nat) (u : R) :
    Eqv (joF jL0 n ⟨u, R.ofQ 0⟩)
      (ofR (R.ofQ 2 * R.exp (R.ofQ (invSucc 1) * u)) * qt u n + ofR (R.ofQ (-2)) * qt (-u) n) := by
  have ea : R.Eqv (R.exp (R.ofQ (invSucc 1) * u + -(lamN n * R.exp u)))
      (R.exp (R.ofQ (invSucc 1) * u) * R.exp (-(lamN n * R.exp u))) := R.exp_add _ _
  have eb : R.Eqv (R.exp (R.ofQ 0 * -u + -(lamN n * R.exp (-u)))) (R.exp (-(lamN n * R.exp (-u)))) :=
    R.exp_respects (RE.eqv [u, lamN n * R.exp (-u)] (e1 := .add (.mul (.const 0) (.neg (.var 0))) (.neg (.var 1)))
      (e2 := .neg (.var 1)) fun v => by joqr)
  refine ⟨?_, ?_⟩
  · show R.Eqv (R.ofQ 2 * (R.ofQ 1 * R.exp (R.ofQ (invSucc 1) * u + -(lamN n * R.exp u))) +
        (R.ofQ (-2) * (R.ofQ 1 * R.exp (R.ofQ 0 * -u + -(lamN n * R.exp (-u)))) + R.ofQ 0))
      (R.ofQ 2 * R.exp (R.ofQ (invSucc 1) * u) * R.exp (-(lamN n * R.exp u)) + -(R.ofQ 0 * R.ofQ 0) +
        (R.ofQ (-2) * R.exp (-(lamN n * R.exp (-u))) + -(R.ofQ 0 * R.ofQ 0)))
    refine R.eqv_trans (R.add_respects (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _) ea))
      (R.add_respects (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _) eb)) (R.eqv_refl _))) ?_
    exact RE.eqv [R.exp (R.ofQ (invSucc 1) * u), R.exp (-(lamN n * R.exp u)), R.exp (-(lamN n * R.exp (-u)))]
      (e1 := .add (.mul (.const 2) (.mul (.const 1) (.mul (.var 0) (.var 1))))
        (.add (.mul (.const (-2)) (.mul (.const 1) (.var 2))) (.const 0)))
      (e2 := .add (.add (.mul (.mul (.const 2) (.var 0)) (.var 1)) (.neg (.mul (.const 0) (.const 0))))
        (.add (.mul (.const (-2)) (.var 2)) (.neg (.mul (.const 0) (.const 0))))) fun v => by joqr
  · show R.Eqv (R.ofQ 0) (R.ofQ 2 * R.exp (R.ofQ (invSucc 1) * u) * R.ofQ 0 + R.ofQ 0 * R.exp (-(lamN n * R.exp u)) +
      (R.ofQ (-2) * R.ofQ 0 + R.ofQ 0 * R.exp (-(lamN n * R.exp (-u)))))
    exact RE.eqv [R.exp (R.ofQ (invSucc 1) * u), R.exp (-(lamN n * R.exp u)), R.exp (-(lamN n * R.exp (-u)))]
      (e1 := .const 0) (e2 := .add (.add (.mul (.mul (.const 2) (.var 0)) (.const 0)) (.mul (.const 0) (.var 1)))
        (.add (.mul (.const (-2)) (.const 0)) (.mul (.const 0) (.var 2)))) fun v => by joqr

theorem jo_lev0_alg (e P1 P2 : Cx) :
    Eqv (ofR (R.ofQ 1) * e + ofR (R.ofQ (-1)) + (ofR (R.ofQ 2) * e * P1 + ofR (R.ofQ (-2)) * P2))
      (e * Th P1 + -Th P2) :=
  CE.eqv [e, P1, P2]
    (e1 := .add (.add (.mul (.const 1) (.var 0)) (.const (-1))) (.add (.mul (.mul (.const 2) (.var 0)) (.var 1))
      (.mul (.const (-2)) (.var 2))))
    (e2 := .add (.mul (.var 0) (.add (.const 1) (.add (.var 1) (.var 1)))) (.neg (.add (.const 1) (.add (.var 2) (.var 2)))))
    (fun v => by cering) (fun v => by cering)

theorem jo_norm_exp_half {u : R} (hu : R.Le (R.abs u) (R.ofQ (invSucc 3))) :
    R.Le (norm (ofR (R.ofQ 2 * R.exp (R.ofQ (invSucc 1) * u)))) (R.ofQ (mq 4)) := by
  have hE : R.Le (R.exp (R.ofQ (invSucc 1) * u)) (R.ofQ (mq 2)) := by
    refine R.le_trans (R.exp_mono (R.le_trans (R.le_abs_self' _) (R.le_trans (R.le_of_eqv (R.eqv_trans (R.abs_mul_eqv _ _)
      (R.mul_respects (R.abs_of_nonneg (R.ofQ_le (invSucc_nonneg 1))) (R.eqv_refl _)))) (R.le_trans
        (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 1)) hu) (R.le_of_eqv (R.eqv_symm (jo_ofQ_mul (invSucc 1) (invSucc 3))))))))
      ?_
    exact R.le_trans (R.exp_ofQ_le (invSucc 1 * invSucc 3) (K := 12) (by decide)) (R.ofQ_le (by decide +kernel))
  refine R.le_trans (R.le_of_eqv (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (R.mul_nonneg (R.ofQ_le (by decide))
    (R.exp_nonneg _))))) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (by decide)) hE) (R.le_of_eqv (RE.eqv []
      (e1 := .mul (.const 2) (.const (mq 2))) (e2 := .const (mq 4)) fun v => by joqr)))

theorem jo_norm_m2 : R.Le (norm (ofR (R.ofQ (-2)))) (R.ofQ (mq 2)) :=
  R.le_of_eqv (R.eqv_trans (norm_ofR _) (R.eqv_trans (R.abs_ofQ_eqv _) (RE.eqv [] (e1 := .const (Q.abs (-2)))
    (e2 := .const (mq 2)) fun _ => by simp only [RE.ev]; decide)))

/-- **Level 0** (`Cx.theta_u`): `e^{u/2} − 1 + Σₙ (2e^{u/2}e^{−λₙeᵘ} − 2e^{−λₙe^{−u}}) = 0` for `|u| ≤ 1/4`. -/
theorem jo_lev0 : ∀ z, joDom (jRho 0) z → ∀ hb : DBound (fun n => joF (jL 0) n z) 24 0,
    Eqv (ofR (joX 1 (-1) z.re) + dLim _ hb) (ofR (R.ofQ 0)) := by
  intro z hz hb
  obtain ⟨u, y⟩ := z
  have hu : R.Le (R.abs u) (R.ofQ (invSucc 3)) := hz.2
  have hu1 : R.Le (R.abs u) (R.ofQ (mq 1)) := R.le_trans hu (R.ofQ_le (by decide))
  have hu1' : R.Le (R.abs (-u)) (R.ofQ (mq 1)) := R.le_of_eqv_of_le (R.abs_neg_eqv u) hu1
  have h1 := qt_dbound hu1
  have h2 := qt_dbound hu1'
  have t := theta_u hu1 h1 h2
  -- the terms only see `Re z`
  have eT : ∀ n, Eqv (joF (jL 0) n ⟨u, y⟩)
      (ofR (R.ofQ 2 * R.exp (R.ofQ (invSucc 1) * u)) * qt u n + ofR (R.ofQ (-2)) * qt (-u) n) := fun n =>
    jo_lev0_term n u
  have hA := jo_db_cmul _ (jo_norm_exp_half hu) h1
  have hB := jo_db_cmul _ jo_norm_m2 h2
  have hAB := jo_db_add hA hB
  have e1 := dLim_congr hb hAB eT
  have e2 := dLim_add hA hB hAB
  have e3 := dLim_cmul _ h1 hA
  have e4 := dLim_cmul _ h2 hB
  refine eqv_trans (add_respects (eqv_refl _) (eqv_trans e1 (eqv_trans e2 (add_respects e3 e4)))) ?_
  show Eqv (ofR (R.ofQ 1 * R.exp (R.ofQ (invSucc 1) * u) + R.ofQ (-1)) +
    (ofR (R.ofQ 2 * R.exp (R.ofQ (invSucc 1) * u)) * dLim (qt u) h1 + ofR (R.ofQ (-2)) * dLim (qt (-u)) h2)) _
  refine eqv_trans (add_respects (eqv_trans (ofR_add' _ _) (add_respects (ofR_mul' _ _) (eqv_refl _)))
    (add_respects (mul_respects (ofR_mul' _ _) (eqv_refl _)) (eqv_refl _))) ?_
  refine eqv_trans (jo_lev0_alg _ _ _) ?_
  refine eqv_trans (add_respects t (eqv_refl _)) ?_
  exact CE.eqv [Th (dLim (qt (-u)) h2)] (e1 := .add (.var 0) (.neg (.var 0))) (e2 := .const 0)
    (fun v => by cering) (fun v => by cering)

/-! ## Levels 1–5 -/

theorem jo_lev1 : ∀ z, joDom (jRho 1) z → ∀ hb : DBound (fun n => joF (jL 1) n z) 102 0,
    Eqv (ofR (joX (1 * invSucc 1) 0 z.re) + dLim _ hb) (ofR (R.ofQ 0)) :=
  jo_step (jL 0) (by decide +kernel) (by decide +kernel) (K := 24) (K' := 102) (K2 := 4256) (CX := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (ρ := jRho 0) (by decide +kernel) 1 (-1) (by decide +kernel) jo_lev0

theorem jo_lev2 : ∀ z, joDom (jRho 2) z → ∀ hb : DBound (fun n => joF (jL 2) n z) 723 0,
    Eqv (ofR (joX (1 * invSucc 1 * invSucc 1) 0 z.re) + dLim _ hb) (ofR (R.ofQ 0)) :=
  jo_step (jL 1) (by decide +kernel) (by decide +kernel) (K := 102) (K' := 723) (K2 := 28072) (CX := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (ρ := jRho 1) (by decide +kernel) (1 * invSucc 1) 0 (by decide +kernel) jo_lev1

theorem jo_lev3 : ∀ z, joDom (jRho 3) z → ∀ hb : DBound (fun n => joF (jL 3) n z) 6974 0,
    Eqv (ofR (joX (1 * invSucc 1 * invSucc 1 * invSucc 1) 0 z.re) + dLim _ hb) (ofR (R.ofQ 0)) :=
  jo_step (jL 2) (by decide +kernel) (by decide +kernel) (K := 723) (K' := 6974) (K2 := 275284) (CX := 1) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (ρ := jRho 2) (by decide +kernel) (1 * invSucc 1 * invSucc 1) 0 (by decide +kernel) jo_lev2

theorem jo_lev4 : ∀ z, joDom (jRho 4) z → ∀ hb : DBound (fun n => joF (jL 4) n z) 84817 0,
    Eqv (ofR (joX (1 * invSucc 1 * invSucc 1 * invSucc 1 * invSucc 1) 0 z.re) + dLim _ hb) (ofR (R.ofQ 0)) :=
  jo_step (jL 3) (by decide +kernel) (by decide +kernel) (K := 6974) (K' := 84817) (K2 := 3485818) (CX := 1) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (ρ := jRho 3) (by decide +kernel) (1 * invSucc 1 * invSucc 1 * invSucc 1) 0 (by decide +kernel) jo_lev3

theorem jo_lev5 : ∀ z, joDom (jRho 5) z → ∀ hb : DBound (fun n => joF (jL 5) n z) 1243492 0,
    Eqv (ofR (joX (1 * invSucc 1 * invSucc 1 * invSucc 1 * invSucc 1 * invSucc 1) 0 z.re) + dLim _ hb) (ofR (R.ofQ 0)) :=
  jo_step (jL 4) (by decide +kernel) (by decide +kernel) (K := 84817) (K' := 1243492) (K2 := 53686597) (CX := 1) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (ρ := jRho 4) (by decide +kernel) (1 * invSucc 1 * invSucc 1 * invSucc 1 * invSucc 1) 0 (by decide +kernel) jo_lev4

/-! ## Polynomials in `λ` -/

/-- `Σ_{e∈L} q x^d`. -/
def joPv : List JoE → R → R
  | [], _ => R.ofQ 0
  | e :: L, x => R.ofQ e.1 * R.pw x e.2.2.1 + joPv L x

theorem jo_arg0 (s : Bool) : R.Eqv (joArg s (R.ofQ 0)) (R.ofQ 0) := by
  cases s
  · exact RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun v => by joqr
  · exact R.eqv_refl _

theorem jo_B0 (d : Nat) (a : Q) (n : Nat) (s : Bool) :
    R.Eqv (joB d a n (joArg s (R.ofQ 0))) (R.pw (lamN n) d * R.exp (-lamN n)) := by
  refine R.eqv_trans (jo_B_resp d a n (jo_arg0 s)) (R.mul_respects (R.eqv_refl _) (R.exp_respects ?_))
  refine R.eqv_trans (R.add_respects (R.eqv_refl _) (R.neg_respects (R.mul_respects (R.eqv_refl _) R.exp_zero))) ?_
  exact RE.eqv [lamN n] (e1 := .add (.mul (.const a) (.const 0)) (.neg (.mul (.var 0) (.const 1)))) (e2 := .neg (.var 0))
    fun v => by joqr

/-- **A combination at `u = 0`**: `Σ q B(n, 0) = (Σ q λₙ^d) e^{−λₙ}`. -/
theorem jo_C_zero : ∀ (L : List JoE) (n : Nat), R.Eqv (joC L n (R.ofQ 0)) (joPv L (lamN n) * R.exp (-lamN n))
  | [], n => RE.eqv [R.exp (-lamN n)] (e1 := .const 0) (e2 := .mul (.const 0) (.var 0)) fun v => by joqr
  | e :: L, n => by
    show R.Eqv (R.ofQ e.1 * joB e.2.2.1 e.2.2.2 n (joArg e.2.1 (R.ofQ 0)) + joC L n (R.ofQ 0))
      ((R.ofQ e.1 * R.pw (lamN n) e.2.2.1 + joPv L (lamN n)) * R.exp (-lamN n))
    refine R.eqv_trans (R.add_respects (R.mul_respects (R.eqv_refl _) (jo_B0 _ _ n _)) (jo_C_zero L n)) ?_
    exact RE.eqv [R.ofQ e.1, R.pw (lamN n) e.2.2.1, joPv L (lamN n), R.exp (-lamN n)]
      (e1 := .add (.mul (.var 0) (.mul (.var 1) (.var 3))) (.mul (.var 2) (.var 3)))
      (e2 := .mul (.add (.mul (.var 0) (.var 1)) (.var 2)) (.var 3)) fun v => by joqr

/-- The coefficient of `x^d`. -/
def joCo : List JoE → Nat → Q
  | [], _ => 0
  | e :: L, d => (if e.2.2.1 = d then e.1 else 0) + joCo L d

/-- All degrees `≤ D`. -/
def joDegb : List JoE → Nat → Bool
  | [], _ => true
  | e :: L, D => decide (e.2.2.1 ≤ D) && joDegb L D

/-- `Σ_{d ≤ D} c_d x^d`. -/
def joPs (c : Nat → Q) (x : R) : Nat → R
  | 0 => R.ofQ (c 0) * R.pw x 0
  | D + 1 => joPs c x D + R.ofQ (c (D + 1)) * R.pw x (D + 1)

theorem jo_Ps_add (c c' : Nat → Q) (x : R) : ∀ D, R.Eqv (joPs (fun d => c d + c' d) x D) (joPs c x D + joPs c' x D)
  | 0 => RE.eqv [R.pw x 0] (e1 := .mul (.const (c 0 + c' 0)) (.var 0))
      (e2 := .add (.mul (.const (c 0)) (.var 0)) (.mul (.const (c' 0)) (.var 0))) fun v => by joqr
  | D + 1 => R.eqv_trans (R.add_respects (jo_Ps_add c c' x D) (R.eqv_refl _)) (RE.eqv [joPs c x D, joPs c' x D, R.pw x (D + 1)]
      (e1 := .add (.add (.var 0) (.var 1)) (.mul (.const (c (D + 1) + c' (D + 1))) (.var 2)))
      (e2 := .add (.add (.var 0) (.mul (.const (c (D + 1))) (.var 2))) (.add (.var 1) (.mul (.const (c' (D + 1))) (.var 2))))
      fun v => by joqr)

theorem jo_Ps_cmul (α : Q) (c : Nat → Q) (x : R) : ∀ D, R.Eqv (joPs (fun d => α * c d) x D) (R.ofQ α * joPs c x D)
  | 0 => RE.eqv [R.pw x 0] (e1 := .mul (.const (α * c 0)) (.var 0)) (e2 := .mul (.const α) (.mul (.const (c 0)) (.var 0)))
      fun v => by joqr
  | D + 1 => R.eqv_trans (R.add_respects (jo_Ps_cmul α c x D) (R.eqv_refl _)) (RE.eqv [joPs c x D, R.pw x (D + 1)]
      (e1 := .add (.mul (.const α) (.var 0)) (.mul (.const (α * c (D + 1))) (.var 1)))
      (e2 := .mul (.const α) (.add (.var 0) (.mul (.const (c (D + 1))) (.var 1)))) fun v => by joqr)

theorem jo_Ps_congr (c c' : Nat → Q) (x : R) : ∀ D, (∀ d, d ≤ D → Q.Eqv (c d) (c' d)) →
    R.Eqv (joPs c x D) (joPs c' x D)
  | 0, h => R.mul_respects (R.ofQ_eqv (h 0 (Nat.le_refl 0))) (R.eqv_refl _)
  | D + 1, h => R.add_respects (jo_Ps_congr c c' x D fun d hd => h d (Nat.le_succ_of_le hd))
      (R.mul_respects (R.ofQ_eqv (h (D + 1) (Nat.le_refl _))) (R.eqv_refl _))

theorem jo_Ps_zero (x : R) : ∀ D, R.Eqv (joPs (fun _ => 0) x D) (R.ofQ 0)
  | 0 => RE.eqv [R.pw x 0] (e1 := .mul (.const 0) (.var 0)) (e2 := .const 0) fun v => by joqr
  | D + 1 => R.eqv_trans (R.add_respects (jo_Ps_zero x D) (R.eqv_refl _)) (RE.eqv [R.pw x (D + 1)]
      (e1 := .add (.const 0) (.mul (.const 0) (.var 0))) (e2 := .const 0) fun v => by joqr)

theorem jo_Ps_single (d0 : Nat) (q : Q) (x : R) : ∀ D, d0 ≤ D →
    R.Eqv (joPs (fun d => if d0 = d then q else 0) x D) (R.ofQ q * R.pw x d0)
  | 0, h => by
    have h0 : d0 = 0 := Nat.le_zero.mp h
    subst h0
    exact R.eqv_refl _
  | D + 1, h => by
    rcases Nat.decEq d0 (D + 1) with hne | heq
    · have hle : d0 ≤ D := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne h hne)
      have ih := jo_Ps_single d0 q x D hle
      show R.Eqv (joPs (fun d => if d0 = d then q else 0) x D + R.ofQ (if d0 = D + 1 then q else 0) * R.pw x (D + 1)) _
      rw [if_neg hne]
      exact R.eqv_trans (R.add_respects ih (R.eqv_refl _)) (RE.eqv [R.ofQ q * R.pw x d0, R.pw x (D + 1)]
        (e1 := .add (.var 0) (.mul (.const 0) (.var 1))) (e2 := .var 0) fun v => by joqr)
    · subst heq
      show R.Eqv (joPs (fun d => if D + 1 = d then q else 0) x D + R.ofQ (if D + 1 = D + 1 then q else 0) * R.pw x (D + 1)) _
      rw [if_pos rfl]
      have hz : R.Eqv (joPs (fun d => if D + 1 = d then q else 0) x D) (R.ofQ 0) :=
        R.eqv_trans (jo_Ps_congr _ (fun _ => 0) x D fun d hd => by
          have hne : ¬ (D + 1 = d) := fun e => Nat.not_succ_le_self D (Nat.le_trans (Nat.le_of_eq e) hd)
          rw [if_neg hne]; exact Q.eqv_refl _) (jo_Ps_zero x D)
      exact R.eqv_trans (R.add_respects hz (R.eqv_refl _)) (RE.eqv [R.ofQ q * R.pw x (D + 1)]
        (e1 := .add (.const 0) (.var 0)) (e2 := .var 0) fun v => by joqr)

/-- **Normal form**: `Σ_{e∈L} q x^d = Σ_{d ≤ D} (coefficient of x^d) x^d`. -/
theorem jo_Pv_ps (x : R) (D : Nat) : ∀ L : List JoE, joDegb L D = true → R.Eqv (joPv L x) (joPs (joCo L) x D)
  | [], _ => R.eqv_symm (R.eqv_trans (jo_Ps_congr (joCo []) (fun _ => 0) x D fun _ _ => Q.eqv_refl _) (jo_Ps_zero x D))
  | e :: L, h => by
    simp only [joDegb, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := jo_Pv_ps x D L h.2
    show R.Eqv (R.ofQ e.1 * R.pw x e.2.2.1 + joPv L x) (joPs (fun d => (if e.2.2.1 = d then e.1 else 0) + joCo L d) x D)
    exact R.eqv_symm (R.eqv_trans (jo_Ps_add _ _ x D) (R.add_respects (jo_Ps_single e.2.2.1 e.1 x D h.1) (R.eqv_symm ih)))

/-! ## The values at `u = 0` -/

/-- `u = 0`. -/
abbrev jZ0 : Cx := ofR (R.ofQ 0)

theorem jo_dom0 {ρ : Q} (h : Q.Le 0 ρ) : joDom ρ jZ0 :=
  ⟨R.eqv_refl _, R.le_trans (R.le_of_eqv R.abs_zero_eqv) (R.ofQ_le h)⟩

theorem jo_val {c : Q} {D : Cx} (h : Eqv (ofR (joX c 0 (R.ofQ 0)) + D) (ofR (R.ofQ 0))) : Eqv D (ofR (R.ofQ (-c))) := by
  have eX : Eqv (ofR (joX c 0 (R.ofQ 0))) (ofR (R.ofQ c)) := ofR_respects' (R.eqv_trans (R.add_respects (R.mul_respects
    (R.eqv_refl _) (R.eqv_trans (R.exp_respects (RE.eqv [] (e1 := .mul (.const (invSucc 1)) (.const 0)) (e2 := .const 0)
      fun v => by joqr)) R.exp_zero)) (R.eqv_refl _))
    (RE.eqv [] (e1 := .add (.mul (.const c) (.const 1)) (.const 0)) (e2 := .const c) fun v => by joqr))
  have h' := eqv_trans (add_respects (eqv_symm eX) (eqv_refl D)) h
  refine eqv_trans (CE.eqv [D, ofR (R.ofQ c)] (e1 := .var 0) (e2 := .add (.add (.var 1) (.var 0)) (.neg (.var 1)))
    (fun v => by cering) (fun v => by cering)) ?_
  refine eqv_trans (add_respects h' (eqv_refl _)) (eqv_trans ?_ (eqv_symm (ofR_neg_q c)))
  exact CE.eqv [ofR (R.ofQ c)] (e1 := .add (.const 0) (.neg (.var 0))) (e2 := .neg (.var 0))
    (fun v => by cering) (fun v => by cering)

/-- The terms `Σ_{e ∈ L_k} q B(n, 0)`. -/
abbrev jFk (k n : Nat) : Cx := joF (jL k) n jZ0

theorem jo_Fk_ps (k n : Nat) (hd : joDegb (jL k) 5 = true) :
    Eqv (jFk k n) (ofR (joPs (joCo (jL k)) (lamN n) 5 * R.exp (-lamN n))) :=
  ofR_respects' (R.eqv_trans (jo_C_zero (jL k) n) (R.mul_respects (jo_Pv_ps (lamN n) 5 (jL k) hd) (R.eqv_refl _)))

theorem jo_db1 : DBound (fun n => jFk 1 n) 102 0 :=
  jo_F_db (jL 1) (by decide +kernel) (by decide +kernel) (ρ := invSucc 3) (by decide) jZ0 (jo_dom0 (by decide))
theorem jo_db3 : DBound (fun n => jFk 3 n) 6974 0 :=
  jo_F_db (jL 3) (by decide +kernel) (by decide +kernel) (ρ := invSucc 3) (by decide) jZ0 (jo_dom0 (by decide))
theorem jo_db5 : DBound (fun n => jFk 5 n) 1243492 0 :=
  jo_F_db (jL 5) (by decide +kernel) (by decide +kernel) (ρ := invSucc 3) (by decide) jZ0 (jo_dom0 (by decide))

/-- **`Σₙ P_1(λₙ) e^{−λₙ} = −1/2`.** -/
theorem jo_v1 : Eqv (dLim _ jo_db1) (ofR (R.ofQ (-(1 * invSucc 1)))) :=
  jo_val (jo_lev1 jZ0 (jo_dom0 (by decide +kernel)) jo_db1)
/-- **`Σₙ P_3(λₙ) e^{−λₙ} = −1/8`.** -/
theorem jo_v3 : Eqv (dLim _ jo_db3) (ofR (R.ofQ (-(1 * invSucc 1 * invSucc 1 * invSucc 1)))) :=
  jo_val (jo_lev3 jZ0 (jo_dom0 (by decide +kernel)) jo_db3)
/-- **`Σₙ P_5(λₙ) e^{−λₙ} = −1/32`.** -/
theorem jo_v5 : Eqv (dLim _ jo_db5) (ofR (R.ofQ (-(1 * invSucc 1 * invSucc 1 * invSucc 1 * invSucc 1 * invSucc 1)))) :=
  jo_val (jo_lev5 jZ0 (jo_dom0 (by decide +kernel)) jo_db5)

/-! ## Linear combinations -/

theorem jo_lin2 (α β : Q) (c c' : Nat → Q) (x : R) (D : Nat) :
    R.Eqv (R.ofQ α * joPs c x D + R.ofQ β * joPs c' x D) (joPs (fun d => α * c d + β * c' d) x D) :=
  R.eqv_symm (R.eqv_trans (jo_Ps_add (fun d => α * c d) (fun d => β * c' d) x D)
    (R.add_respects (jo_Ps_cmul α c x D) (jo_Ps_cmul β c' x D)))

theorem jo_norm_q (q : Q) {K : Nat} (h : Q.Le (Q.abs q) (mq K)) : R.Le (norm (ofR (R.ofQ q))) (R.ofQ (mq K)) :=
  R.le_trans (R.le_of_eqv (R.eqv_trans (norm_ofR _) (R.abs_ofQ_eqv _))) (R.ofQ_le h)

/-- The coefficients of `λ − 1/4`. -/
def jcN1 : Nat → Q
  | 0 => -(invSucc 3)
  | 1 => 1
  | _ => 0

/-- The coefficients of `Φ̃′(0)`: `−λ³ + (15/4)λ² − (15/8)λ`. -/
def jcC1 : Nat → Q
  | 1 => -(mq 15 * invSucc 7)
  | 2 => mq 15 * invSucc 3
  | 3 => -1
  | _ => 0

/-- The coefficients of `Φ̃‴(0)`: `−λ⁵ + (45/4)λ⁴ − (529/16)λ³ + (1635/64)λ² − (375/128)λ`. -/
def jcC3 : Nat → Q
  | 1 => -(mq 375 * invSucc 127)
  | 2 => mq 1635 * invSucc 63
  | 3 => -(mq 529 * invSucc 15)
  | 4 => mq 45 * invSucc 3
  | 5 => -1
  | _ => 0

/-- The terms `c(λₙ) e^{−λₙ}` of an identity. -/
abbrev jTm (c : Nat → Q) (n : Nat) : Cx := ofR (joPs c (lamN n) 5 * R.exp (-lamN n))

theorem jo_Tm_n1 (n : Nat) : Eqv (jTm jcN1 n) (ofR (R.ofQ (-(invSucc 3))) * jFk 1 n) := by
  refine eqv_symm (eqv_trans (mul_respects (eqv_refl _) (jo_Fk_ps 1 n (by decide +kernel))) (eqv_trans
    (eqv_symm (ofR_mul' _ _)) (ofR_respects' ?_)))
  refine R.eqv_trans (RE.eqv [joPs (joCo (jL 1)) (lamN n) 5, R.exp (-lamN n)]
    (e1 := .mul (.const (-(invSucc 3))) (.mul (.var 0) (.var 1))) (e2 := .mul (.mul (.const (-(invSucc 3))) (.var 0)) (.var 1))
    fun v => by joqr) (R.mul_respects ?_ (R.eqv_refl _))
  refine R.eqv_trans (R.eqv_symm (jo_Ps_cmul (-(invSucc 3)) (joCo (jL 1)) (lamN n) 5)) ?_
  exact jo_Ps_congr _ _ _ 5 (by decide +kernel)

theorem jo_Tm_c1 (n : Nat) :
    Eqv (jTm jcC1 n) (ofR (R.ofQ (-(invSucc 15))) * jFk 1 n + ofR (R.ofQ (invSucc 3)) * jFk 3 n) := by
  refine eqv_symm (eqv_trans (add_respects (mul_respects (eqv_refl _) (jo_Fk_ps 1 n (by decide +kernel)))
    (mul_respects (eqv_refl _) (jo_Fk_ps 3 n (by decide +kernel)))) (eqv_trans (add_respects (eqv_symm (ofR_mul' _ _))
      (eqv_symm (ofR_mul' _ _))) (eqv_trans (eqv_symm (ofR_add' _ _)) (ofR_respects' ?_))))
  refine R.eqv_trans (RE.eqv [joPs (joCo (jL 1)) (lamN n) 5, joPs (joCo (jL 3)) (lamN n) 5, R.exp (-lamN n)]
    (e1 := .add (.mul (.const (-(invSucc 15))) (.mul (.var 0) (.var 2))) (.mul (.const (invSucc 3)) (.mul (.var 1) (.var 2))))
    (e2 := .mul (.add (.mul (.const (-(invSucc 15))) (.var 0)) (.mul (.const (invSucc 3)) (.var 1))) (.var 2))
    fun v => by joqr) (R.mul_respects ?_ (R.eqv_refl _))
  refine R.eqv_trans (jo_lin2 _ _ _ _ _ 5) ?_
  exact jo_Ps_congr _ _ _ 5 (by decide +kernel)

theorem jo_Tm_c3 (n : Nat) :
    Eqv (jTm jcC3 n) (ofR (R.ofQ (mq 7 * invSucc 255)) * jFk 1 n +
      (ofR (R.ofQ (-(mq 11 * invSucc 63))) * jFk 3 n + ofR (R.ofQ (invSucc 3)) * jFk 5 n)) := by
  refine eqv_symm (eqv_trans (add_respects (mul_respects (eqv_refl _) (jo_Fk_ps 1 n (by decide +kernel)))
    (add_respects (mul_respects (eqv_refl _) (jo_Fk_ps 3 n (by decide +kernel)))
      (mul_respects (eqv_refl _) (jo_Fk_ps 5 n (by decide +kernel))))) (eqv_trans (add_respects (eqv_symm (ofR_mul' _ _))
        (add_respects (eqv_symm (ofR_mul' _ _)) (eqv_symm (ofR_mul' _ _)))) (eqv_trans (add_respects (eqv_refl _)
          (eqv_symm (ofR_add' _ _))) (eqv_trans (eqv_symm (ofR_add' _ _)) (ofR_respects' ?_)))))
  refine R.eqv_trans (RE.eqv [joPs (joCo (jL 1)) (lamN n) 5, joPs (joCo (jL 3)) (lamN n) 5, joPs (joCo (jL 5)) (lamN n) 5,
      R.exp (-lamN n)]
    (e1 := .add (.mul (.const (mq 7 * invSucc 255)) (.mul (.var 0) (.var 3)))
      (.add (.mul (.const (-(mq 11 * invSucc 63))) (.mul (.var 1) (.var 3))) (.mul (.const (invSucc 3)) (.mul (.var 2) (.var 3)))))
    (e2 := .mul (.add (.mul (.const (mq 7 * invSucc 255)) (.var 0)) (.mul (.const 1)
      (.add (.mul (.const (-(mq 11 * invSucc 63))) (.var 1)) (.mul (.const (invSucc 3)) (.var 2))))) (.var 3))
    fun v => by joqrN) (R.mul_respects ?_ (R.eqv_refl _))
  refine R.eqv_trans (R.add_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _) (jo_lin2 _ _ _ _ _ 5))) ?_
  refine R.eqv_trans (jo_lin2 _ 1 _ _ _ 5) ?_
  exact jo_Ps_congr _ _ _ 5 (by decide +kernel)

/-! ## The identities -/

theorem jo_q_val (a b c : Q) (h : Q.Eqv (a * b) c) : Eqv (ofR (R.ofQ a) * ofR (R.ofQ b)) (ofR (R.ofQ c)) :=
  eqv_trans (eqv_symm (ofR_mul' _ _)) (ofR_respects' (R.eqv_trans (R.eqv_symm (jo_ofQ_mul a b)) (R.ofQ_eqv h)))

theorem jo_dbc1 : DBound (fun n => ofR (R.ofQ (-(invSucc 3))) * jFk 1 n) (1 * 102) 0 :=
  jo_db_cmul _ (jo_norm_q _ (by decide)) jo_db1

/-- A bound for the terms of `jo_id_n1`. -/
theorem jo_dbT_n1 : DBound (jTm jcN1) (1 * 102) 0 := jo_db_congr jo_dbc1 fun n => eqv_symm (jo_Tm_n1 n)

/-- **`Σₙ (λₙ − 1/4) e^{−λₙ} = 1/8`** (the coefficients `jcN1`; see `Cx.jo_Ps_n1`), i.e. `4ψ′(1) + ψ(1) = −1/2`. -/
theorem jo_id_n1 {K j : Nat} (hb : DBound (jTm jcN1) K j) : Eqv (dLim _ hb) (ofR (R.ofQ (invSucc 7))) :=
  eqv_trans (dLim_congr hb jo_dbc1 jo_Tm_n1) (eqv_trans (dLim_cmul _ jo_db1 jo_dbc1)
    (eqv_trans (mul_respects (eqv_refl _) jo_v1) (jo_q_val _ _ _ (by decide))))

theorem jo_dbc1a : DBound (fun n => ofR (R.ofQ (-(invSucc 15))) * jFk 1 n) (1 * 102) 0 :=
  jo_db_cmul _ (jo_norm_q _ (by decide)) jo_db1
theorem jo_dbc1b : DBound (fun n => ofR (R.ofQ (invSucc 3)) * jFk 3 n) (1 * 6974) 0 :=
  jo_db_cmul _ (jo_norm_q _ (by decide)) jo_db3

/-- A bound for the terms of `jo_id_c1`. -/
theorem jo_dbT_c1 : DBound (jTm jcC1) (1 * 102 + 1 * 6974) 0 :=
  jo_db_congr (jo_db_add jo_dbc1a jo_dbc1b) fun n => eqv_symm (jo_Tm_c1 n)

/-- **`Φ̃′(0) = 0`**: `Σₙ (−λₙ³ + (15/4)λₙ² − (15/8)λₙ) e^{−λₙ} = 0` (coefficients `jcC1`, `Cx.jo_Ps_c1`). -/
theorem jo_id_c1 {K j : Nat} (hb : DBound (jTm jcC1) K j) : Eqv (dLim _ hb) (ofR (R.ofQ 0)) := by
  have hAB := jo_db_add jo_dbc1a jo_dbc1b
  refine eqv_trans (dLim_congr hb hAB jo_Tm_c1) (eqv_trans (dLim_add jo_dbc1a jo_dbc1b hAB) ?_)
  refine eqv_trans (add_respects (eqv_trans (dLim_cmul _ jo_db1 jo_dbc1a) (mul_respects (eqv_refl _) jo_v1))
    (eqv_trans (dLim_cmul _ jo_db3 jo_dbc1b) (mul_respects (eqv_refl _) jo_v3))) ?_
  refine eqv_trans (add_respects (jo_q_val _ _ _ (Q.eqv_refl _)) (jo_q_val _ _ _ (Q.eqv_refl _))) ?_
  exact eqv_trans (eqv_symm (ofR_add' _ _)) (ofR_respects' (R.eqv_trans (RE.eqv []
    (e1 := .add (.const (-(invSucc 15) * -(1 * invSucc 1))) (.const (invSucc 3 * -(1 * invSucc 1 * invSucc 1 * invSucc 1))))
    (e2 := .const (-(invSucc 15) * -(1 * invSucc 1) + invSucc 3 * -(1 * invSucc 1 * invSucc 1 * invSucc 1)))
    fun _ => Q.eqv_refl _) (R.ofQ_eqv (by decide))))

theorem jo_dbc3a : DBound (fun n => ofR (R.ofQ (mq 7 * invSucc 255)) * jFk 1 n) (1 * 102) 0 :=
  jo_db_cmul _ (jo_norm_q _ (by decide)) jo_db1
theorem jo_dbc3b : DBound (fun n => ofR (R.ofQ (-(mq 11 * invSucc 63))) * jFk 3 n) (1 * 6974) 0 :=
  jo_db_cmul _ (jo_norm_q _ (by decide)) jo_db3
theorem jo_dbc3c : DBound (fun n => ofR (R.ofQ (invSucc 3)) * jFk 5 n) (1 * 1243492) 0 :=
  jo_db_cmul _ (jo_norm_q _ (by decide)) jo_db5

/-- A bound for the terms of `jo_id_c3`. -/
theorem jo_dbT_c3 : DBound (jTm jcC3) (1 * 102 + (1 * 6974 + 1 * 1243492)) 0 :=
  jo_db_congr (jo_db_add jo_dbc3a (jo_db_add jo_dbc3b jo_dbc3c)) fun n => eqv_symm (jo_Tm_c3 n)

/-- **`Φ̃‴(0) = 0`**: `Σₙ (−λₙ⁵ + (45/4)λₙ⁴ − (529/16)λₙ³ + (1635/64)λₙ² − (375/128)λₙ) e^{−λₙ} = 0` (`jcC3`). -/
theorem jo_id_c3 {K j : Nat} (hb : DBound (jTm jcC3) K j) : Eqv (dLim _ hb) (ofR (R.ofQ 0)) := by
  have hBC := jo_db_add jo_dbc3b jo_dbc3c
  have hABC := jo_db_add jo_dbc3a hBC
  refine eqv_trans (dLim_congr hb hABC jo_Tm_c3) (eqv_trans (dLim_add jo_dbc3a hBC hABC) ?_)
  refine eqv_trans (add_respects (eqv_refl _) (dLim_add jo_dbc3b jo_dbc3c hBC)) ?_
  refine eqv_trans (add_respects (eqv_trans (dLim_cmul _ jo_db1 jo_dbc3a) (mul_respects (eqv_refl _) jo_v1))
    (add_respects (eqv_trans (dLim_cmul _ jo_db3 jo_dbc3b) (mul_respects (eqv_refl _) jo_v3))
      (eqv_trans (dLim_cmul _ jo_db5 jo_dbc3c) (mul_respects (eqv_refl _) jo_v5)))) ?_
  refine eqv_trans (add_respects (jo_q_val _ _ _ (Q.eqv_refl _)) (add_respects (jo_q_val _ _ _ (Q.eqv_refl _))
    (jo_q_val _ _ _ (Q.eqv_refl _)))) ?_
  refine eqv_trans (add_respects (eqv_refl _) (eqv_symm (ofR_add' _ _))) (eqv_trans (eqv_symm (ofR_add' _ _))
    (ofR_respects' (R.eqv_trans (RE.eqv []
    (e1 := .add (.const (mq 7 * invSucc 255 * -(1 * invSucc 1))) (.add (.const (-(mq 11 * invSucc 63) * -(1 * invSucc 1 * invSucc 1 * invSucc 1)))
      (.const (invSucc 3 * -(1 * invSucc 1 * invSucc 1 * invSucc 1 * invSucc 1 * invSucc 1)))))
    (e2 := .const (mq 7 * invSucc 255 * -(1 * invSucc 1) + (-(mq 11 * invSucc 63) * -(1 * invSucc 1 * invSucc 1 * invSucc 1) +
      invSucc 3 * -(1 * invSucc 1 * invSucc 1 * invSucc 1 * invSucc 1 * invSucc 1))))
    fun _ => Q.eqv_refl _) (R.ofQ_eqv (by decide)))))

/-! ## Explicit forms -/

theorem jo_Ps_n1 (x : R) : R.Eqv (joPs jcN1 x 5) (x + -R.ofQ (invSucc 3)) := by
  show R.Eqv (R.ofQ (-(invSucc 3)) * (R.ofQ 1) + R.ofQ (1) * (R.ofQ 1 * x) + R.ofQ (0) * (R.ofQ 1 * x * x) + R.ofQ (0) * (R.ofQ 1 * x * x * x) + R.ofQ (0) * (R.ofQ 1 * x * x * x * x) + R.ofQ (0) * (R.ofQ 1 * x * x * x * x * x)) _
  exact RE.eqv [x] (e1 := .add (.add (.add (.add (.add (.mul (.const (-(invSucc 3))) (.const 1)) (.mul (.const (1)) (.mul (.const 1) (.var 0)))) (.mul (.const (0)) (.mul (.mul (.const 1) (.var 0)) (.var 0)))) (.mul (.const (0)) (.mul (.mul (.mul (.const 1) (.var 0)) (.var 0)) (.var 0)))) (.mul (.const (0)) (.mul (.mul (.mul (.mul (.const 1) (.var 0)) (.var 0)) (.var 0)) (.var 0)))) (.mul (.const (0)) (.mul (.mul (.mul (.mul (.mul (.const 1) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.var 0))))
    (e2 := .add (.var 0) (.neg (.const (invSucc 3)))) fun v => by joqr

theorem jo_Ps_c1 (x : R) : R.Eqv (joPs jcC1 x 5) (-(x * x * x) + R.ofQ (mq 15 * invSucc 3) * (x * x) + -(R.ofQ (mq 15 * invSucc 7) * x)) := by
  show R.Eqv (R.ofQ (0) * (R.ofQ 1) + R.ofQ (-(mq 15 * invSucc 7)) * (R.ofQ 1 * x) + R.ofQ (mq 15 * invSucc 3) * (R.ofQ 1 * x * x) + R.ofQ (-1) * (R.ofQ 1 * x * x * x) + R.ofQ (0) * (R.ofQ 1 * x * x * x * x) + R.ofQ (0) * (R.ofQ 1 * x * x * x * x * x)) _
  exact RE.eqv [x] (e1 := .add (.add (.add (.add (.add (.mul (.const (0)) (.const 1)) (.mul (.const (-(mq 15 * invSucc 7))) (.mul (.const 1) (.var 0)))) (.mul (.const (mq 15 * invSucc 3)) (.mul (.mul (.const 1) (.var 0)) (.var 0)))) (.mul (.const (-1)) (.mul (.mul (.mul (.const 1) (.var 0)) (.var 0)) (.var 0)))) (.mul (.const (0)) (.mul (.mul (.mul (.mul (.const 1) (.var 0)) (.var 0)) (.var 0)) (.var 0)))) (.mul (.const (0)) (.mul (.mul (.mul (.mul (.mul (.const 1) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.var 0))))
    (e2 := .add (.add (.neg (.mul (.mul (.var 0) (.var 0)) (.var 0))) (.mul (.const (mq 15 * invSucc 3)) (.mul (.var 0) (.var 0)))) (.neg (.mul (.const (mq 15 * invSucc 7)) (.var 0)))) fun v => by joqr


end Cx

end TDLean.Constructive
