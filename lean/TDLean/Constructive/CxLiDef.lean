/-
  TDLean.Constructive.CxLiDef -- **W1031: Li's coefficients from the theta moments of `ξ`** (move 14, L0).

  With `s = 2w` and `ψ(y) = Σ_{m ≥ 1} e^{−πm²y}`, the tower's `ξ` is
  `Xi(w) = 2w(w − 1/2)(I(w) + I(1/2 − w)) + 1/2` with `I(v) = ∫₀^∞ e^{vu}ψ(eᵘ) du` (`Cx.Iw`). Hence at
  `s = 1 + u`, i.e. `w = 1/2 + u/2`,

      ξ(1 + u) = 1/2 + ((u + u²)/2)·Λ(u),   Λ(u) = I(1/2 + u/2) + I(−u/2) = Σ_k L_k uᵏ,

      L_k = (m_k(1/2) + (−1)ᵏ m_k(0)) / (k!·2ᵏ),   m_k(v) = ∫₀^∞ uᵏ e^{vu} ψ(eᵘ) du.

  This module defines, with no limits beyond the moments themselves:

  * the moment integrands `Cx.liMomF v k u = uᵏ·G_v(u)` with their local uniform continuity and decay, and
    the moments **`Cx.liMom v k`** (`∫₀^∞`, as `Cx.HInt`), `Cx.liMomH k = Re m_k(1/2)`, `Cx.liMom0 k = Re m_k(0)`;
  * the Taylor coefficients **`Cx.xiA j`** of `ξ` at `s = 1` (`a₀ = 1/2`, `a_j = (L_{j−1} + L_{j−2})/2`), so
    that `ξ(1 + u) = Σ a_j u^j` (this representation, i.e. the identification with the Taylor coefficients of
    `Cx.Xi` at `w = 1/2`, is the separate moment-link theorem of L1, not yet proved);
  * the coefficients **`Cx.cPhi k`** of `φ(z) = ξ(1/(1 − z))` at `z = 0` (`c₀ = 1/2`,
    `c_k = Σ_{j=1}^{k} C(k−1, j−1) a_j`, from `1/(1 − z) = 1 + z/(1 − z)` and `(z/(1 − z))^j`);
  * **Li's coefficients `Cx.liL n`**: `λ_{n+1}` is the coefficient of `zⁿ` in `φ′/φ`, i.e. the solution of
    `φ′ = (Σ λ_{n+1} zⁿ)·φ`, the exact recursion `λ_{n+1} = 2((n+1)c_{n+1} − Σ_{j<n} λ_{j+1} c_{n−j})`
    (`Cx.liL_succ`); the only division is by `c₀ = 1/2`. No logarithm and no zero of `ζ` is used.
    This is Li's `λ_n = (1/(n−1)!) dⁿ/dsⁿ [s^{n−1} log ξ(s)]_{s=1}` (Li 1997, (1.3)).
  * `Cx.liL_one`: `λ₁ = m₀(1/2) + m₀(0)`.

  RH is open; nothing here bears on it. A definition only.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxXi
import TDLean.Constructive.Chebyshev
import TDLean.Constructive.CxCE
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Products of locally uniformly continuous functions with local bounds -/

theorem li_prod_sub_alg (a b c d : Cx) : Eqv (a * b + -(c * d)) ((a + -c) * b + c * (b + -d)) :=
  CE.eqv [a, b, c, d] (e1 := .add (.mul (.var 0) (.var 1)) (.neg (.mul (.var 2) (.var 3))))
    (e2 := .add (.mul (.add (.var 0) (.neg (.var 2))) (.var 1)) (.mul (.var 2) (.add (.var 1) (.neg (.var 3)))))
    (fun v => by cering) (fun v => by cering)

/-- **Products of locally uniformly continuous functions** bounded by `B1 A`, `B2 A` on `[−A, A]`. -/
theorem li_locuc_mul {f g : R → Cx} {ω1 ω2 : Nat → Nat → Nat} {B1 B2 : Nat → Nat} (hf : LocUC f ω1)
    (hg : LocUC g ω2) (bf : ∀ A u, R.Le (R.abs u) (R.ofQ (mq A)) → R.Le (norm (f u)) (R.ofQ (mq (B1 A))))
    (bg : ∀ A u, R.Le (R.abs u) (R.ofQ (mq A)) → R.Le (norm (g u)) (R.ofQ (mq (B2 A)))) :
    LocUC (fun u => f u * g u)
      (fun A k => ω1 A (B2 A * (2 * k + 1 + 1)) + ω2 A (B1 A * (2 * k + 1 + 1))) := by
  intro A k x y hx hy h
  have h1 := hf A (B2 A * (2 * k + 1 + 1)) x y hx hy (R.le_trans h (R.ofQ_le (invSucc_anti
    (Nat.le_add_right _ _))))
  have h2 := hg A (B1 A * (2 * k + 1 + 1)) x y hx hy (R.le_trans h (R.ofQ_le (invSucc_anti
    (Nat.le_add_left _ _))))
  have cst : ∀ B : Nat, R.Le (R.ofQ (mq B) * R.ofQ (invSucc (B * (2 * k + 1 + 1))))
      (R.ofQ (invSucc (2 * k + 1))) := fun B =>
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq B)) (.const (invSucc (B * (2 * k + 1 + 1)))))
      (e2 := .const (ofInt ((B : Nat) : Int) * invSucc (B * (2 * k + 1 + 1)))) fun _ => Q.eqv_refl _))
      (R.ofQ_le (ofInt_mul_invSucc_le (Nat.le_succ _)))
  have s1 : R.Le (norm ((f x + -f y) * g x)) (R.ofQ (invSucc (2 * k + 1))) :=
    R.le_trans (norm_mul_le _ _) (R.le_trans (R.le_of_eqv (R.mul_comm _ _)) (R.le_trans
      (rmul_le2 (bg A x hx) h1 (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _)) (cst (B2 A))))
  have s2 : R.Le (norm (f y * (g x + -g y))) (R.ofQ (invSucc (2 * k + 1))) :=
    R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 (bf A y hy) h2 (R.ofQ_le (ofInt_nonneg _))
      (norm_nonneg _)) (cst (B1 A)))
  refine R.le_of_eqv_of_le (norm_respects (li_prod_sub_alg _ _ _ _)) (R.le_trans (norm_add_le _ _)
    (R.le_trans (R.add_le_add s1 s2) (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (invSucc (2 * k + 1)))
      (.const (invSucc (2 * k + 1)))) (e2 := .const (invSucc k)) fun v => by
        simp only [RE.ev]; exact invSucc_double k))))

/-! ## Powers -/

/-- The modulus of `u ↦ uᵏ` on `[−A, A]`. -/
def liPwω : Nat → Nat → Nat → Nat
  | 0 => fun _ _ => 0
  | k + 1 => fun A j => liPwω k A (A * (2 * j + 1 + 1)) + A ^ k * (2 * j + 1 + 1)

theorem li_ofR_locuc : LocUC (fun u => ofR u) (fun _ j => j) := fun _ k x y _ _ h =>
  R.le_of_eqv_of_le (R.eqv_trans (norm_respects ⟨R.eqv_refl _, RE.eqv [] (e1 := .add (.const 0) (.neg (.const 0)))
    (e2 := .const 0) fun v => by qr2⟩) (norm_ofR _)) h

theorem li_abs_pw_le {u : R} {A : Nat} (hu : R.Le (R.abs u) (R.ofQ (mq A))) :
    ∀ k, R.Le (R.abs (R.pw u k)) (R.ofQ (mq (A ^ k)))
  | 0 => R.le_of_eqv (R.eqv_trans (R.abs_of_nonneg (R.ofQ_le (by decide))) (R.ofQ_eqv (by
      unfold Q.Eqv mq ofInt; simp only [Nat.pow_zero]; decide)))
  | k + 1 => by
    refine R.le_of_eqv_of_le (R.abs_mul_eqv _ _) (R.le_trans (rmul_le2 (li_abs_pw_le hu k) hu
      (R.ofQ_le (ofInt_nonneg _)) (R.abs_nonneg _)) (R.le_of_eqv (RE.eqv []
        (e1 := .mul (.const (mq (A ^ k))) (.const (mq A))) (e2 := .const (mq (A ^ (k + 1)))) fun v => by
          simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, Nat.pow_succ]; first | iring | (push_cast; iring))))

theorem li_pw_bd {A : Nat} (k : Nat) (u : R) (hu : R.Le (R.abs u) (R.ofQ (mq A))) :
    R.Le (norm (ofR (R.pw u k))) (R.ofQ (mq (A ^ k))) :=
  R.le_of_eqv_of_le (norm_ofR _) (li_abs_pw_le hu k)

theorem li_pw_succ (u : R) (k : Nat) : Eqv (ofR (R.pw u (k + 1))) (ofR (R.pw u k) * ofR u) :=
  eqv_symm (fe4_rr_alg _ _)

/-- **`u ↦ uᵏ` is locally uniformly continuous.** -/
theorem li_pw_locuc : ∀ k, LocUC (fun u => ofR (R.pw u k)) (liPwω k)
  | 0 => fun _ _ x y _ _ _ => R.le_trans (R.le_of_eqv (norm_zero_eqv ⟨R.sub_self_eqv _,
      RE.eqv [] (e1 := .add (.const 0) (.neg (.const 0))) (e2 := .const 0) fun v => by qr2⟩))
      (R.ofQ_le (invSucc_nonneg _))
  | k + 1 => by
    have h := li_locuc_mul (B1 := fun A => A ^ k) (B2 := fun A => A) (li_pw_locuc k) li_ofR_locuc
      (fun A u hu => li_pw_bd k u hu)
      (fun A u hu => R.le_of_eqv_of_le (norm_ofR _) hu)
    intro A j x y hx hy hxy
    have r := h A j x y hx hy hxy
    exact R.le_of_eqv_of_le (norm_respects (add_respects (li_pw_succ x k) (neg_respects (li_pw_succ y k)))) r

/-! ## The moment integrands -/

/-- **`uᵏ G_v(u)`**, the integrand of the `k`-th moment (`G_v(u) = e^{vu⁺}ψ(e^{u⁺})`). -/
def liMomF (v : Cx) (k : Nat) (u : R) : Cx := ofR (R.pw u k) * GV v u

theorem li_GV_bd (v : Cx) (u : R) : R.Le (norm (GV v u)) (R.ofQ (mq (gvK (cxM v) 0))) := by
  have e : Eqv (GV v u) (GV v (R.rpos u)) :=
    dLim_congr _ _ fun m => thT_respects_u v m (R.eqv_symm (R.rpos_of_nonneg (rpos_ge0 u)))
  exact R.le_of_eqv_of_le (norm_respects e) (GV_bd0 v _ (rpos_ge0 u))

theorem momF_locuc (v : Cx) (k : Nat) :
    LocUC (liMomF v k) (fun A j => liPwω k A (gvK (cxM v) 0 * (2 * j + 1 + 1)) + Gvω v (cxM v) A (A ^ k * (2 * j + 1 + 1))) :=
  li_locuc_mul (B1 := fun A => A ^ k) (B2 := fun _ => gvK (cxM v) 0) (li_pw_locuc k) (Gv_locuc v (norm_le_cxM v))
    (fun A u hu => li_pw_bd k u hu) (fun _ u _ => li_GV_bd v u)

/-- **The decay of the moment integrand**: `‖uᵏ G_v(u)‖ ≤ k!·K₁ (n+1)^{−2}` for `u ≥ n`. -/
theorem momF_rdecay (v : Cx) (k : Nat) : RDecay (liMomF v k) (fact k * gvK (cxM v) 1) := by
  intro n u hu
  have hu0 : R.Le (R.ofQ 0) u := R.le_trans (R.ofQ_le (ofInt_nonneg _)) hu
  have hp : R.Le (norm (ofR (R.pw u k))) (R.ofQ (mq (fact k)) * R.exp u) :=
    R.le_of_eqv_of_le (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (R.pw_nonneg hu0 k))) (pw_le_fact_exp hu0 k)
  have hw := Gv_wdecay (norm_le_cxM v) 1 hu
  refine R.le_trans (norm_mul_le _ _) (R.le_trans (R.mul_le_mul_nonneg hp (norm_nonneg _)) ?_)
  refine R.le_trans (R.le_of_eqv (RE.eqv [R.exp u, norm (GV v u)]
    (e1 := .mul (.mul (.const (mq (fact k))) (.var 0)) (.var 1))
    (e2 := .mul (.const (mq (fact k))) (.mul (.var 0) (.var 1))) fun v => by qr2)) ?_
  refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.le_of_eqv_of_le
    (R.mul_respects (R.eqv_symm (exp_mq1 u)) (R.eqv_refl _)) hw)) (R.le_of_eqv ?_)
  exact RE.eqv [r2 n] (e1 := .mul (.const (mq (fact k))) (.mul (.const (mq (gvK (cxM v) 1))) (.var 0)))
    (e2 := .mul (.const (mq (fact k * gvK (cxM v) 1))) (.var 0)) fun w => by
      simp only [RE.ev]; generalize w 0 = x; generalize gvK (cxM v) 1 = F
      unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, Int.natCast_mul]; first | iring | (push_cast; iring)

/-- **The `k`-th moment `m_k(v) = ∫₀^∞ uᵏ e^{vu} ψ(eᵘ) du`.** -/
def liMom (v : Cx) (k : Nat) : Cx := HInt (liMomF v k) (momF_locuc v k) (momF_rdecay v k)

/-- `m_k(1/2)` and `m_k(0)` (real parts). -/
def liMomH (k : Nat) : R := (liMom hf k).re
def liMom0 (k : Nat) : R := (liMom (ofR (R.ofQ 0)) k).re

/-! ## The coefficients -/

/-- `k!·2ᵏ`. -/
def liD (k : Nat) : Nat := fact k * 2 ^ k

theorem liD_pos (k : Nat) : 0 < liD k := Nat.mul_pos (fact_pos k) (Nat.pow_pos (by decide))

/-- `(−1)ᵏ x`. -/
def liSg (k : Nat) (x : R) : R := if k % 2 = 0 then x else -x

/-- **`L_k = (m_k(1/2) + (−1)ᵏ m_k(0))/(k!·2ᵏ)`**, the coefficient of `uᵏ` in `Λ(u) = I(1/2 + u/2) + I(−u/2)`. -/
def xiL (k : Nat) : R := (liMomH k + liSg k (liMom0 k)) * R.ofQ ⟨1, liD k, liD_pos k⟩

/-- **The Taylor coefficients of `ξ` at `s = 1`**: `ξ(1 + u) = Σ a_j u^j`, `a₀ = 1/2`,
`a_j = (L_{j−1} + L_{j−2})/2`. -/
def xiA : Nat → R
  | 0 => R.ofQ (invSucc 1)
  | 1 => xiL 0 * R.ofQ (invSucc 1)
  | j + 2 => (xiL (j + 1) + xiL j) * R.ofQ (invSucc 1)

/-- `Σ_{i<n} f i` in `R`. -/
def liSum (f : Nat → R) : Nat → R
  | 0 => R.ofQ 0
  | n + 1 => liSum f n + f n

/-- **The Taylor coefficients of `φ(z) = ξ(1/(1−z))` at `0`**: `c₀ = 1/2`,
`c_{k+1} = Σ_{j ≤ k} C(k, j) a_{j+1}`. -/
def cPhi : Nat → R
  | 0 => R.ofQ (invSucc 1)
  | k + 1 => liSum (fun j => R.ofQ (mq (bin k j)) * xiA (j + 1)) (k + 1)

/-- The step of the recursion from the values below `n + 1`. -/
def liStep (f : Nat → R) (n : Nat) : R :=
  R.ofQ (mq 2) * (R.ofQ (mq (n + 1)) * cPhi (n + 1) + -liSum (fun j => f (j + 1) * cPhi (n - j)) n)

/-- The values `λ₁, …, λₙ` (and `0` elsewhere). -/
def liV : Nat → Nat → R
  | 0 => fun _ => R.ofQ 0
  | n + 1 => fun i => if i = n + 1 then liStep (liV n) n else liV n i

/-- **Li's coefficient `λₙ`** (`λ₀ = 0`). -/
def liL (n : Nat) : R := liV n n

theorem liV_eq : ∀ n i, i ≤ n → liV n i = liL i
  | 0, i, h => by rw [Nat.le_zero.mp h]; rfl
  | n + 1, i, h => by
    by_cases hi : i = n + 1
    · rw [hi]; rfl
    · show (if i = n + 1 then liStep (liV n) n else liV n i) = liL i
      rw [if_neg hi]; exact liV_eq n i (by omega)

theorem liSum_congr {f g : Nat → R} : ∀ n, (∀ j, j < n → f j = g j) → liSum f n = liSum g n
  | 0, _ => rfl
  | n + 1, h => by
    show liSum f n + f n = liSum g n + g n
    rw [liSum_congr n (fun j hj => h j (by omega)), h n (by omega)]

/-- **The recursion**: `λ_{n+1} = 2((n+1)c_{n+1} − Σ_{j<n} λ_{j+1} c_{n−j})`. -/
theorem liL_succ (n : Nat) : liL (n + 1) = R.ofQ (mq 2) * (R.ofQ (mq (n + 1)) * cPhi (n + 1) +
    -liSum (fun j => liL (j + 1) * cPhi (n - j)) n) := by
  show (if n + 1 = n + 1 then liStep (liV n) n else liV n (n + 1)) = _
  rw [if_pos rfl]
  unfold liStep
  rw [liSum_congr n (fun j hj => by rw [liV_eq n (j + 1) (by omega)])]

/-- **`λ₁ = m₀(1/2) + m₀(0)`.** -/
theorem liL_one : R.Eqv (liL 1) (liMomH 0 + liMom0 0) := by
  rw [liL_succ 0]
  show R.Eqv (R.ofQ (mq 2) * (R.ofQ (mq 1) * (R.ofQ 0 + R.ofQ (mq (bin 0 0)) *
    ((liMomH 0 + liMom0 0) * R.ofQ ⟨1, liD 0, liD_pos 0⟩ * R.ofQ (invSucc 1))) + -R.ofQ 0)) _
  exact RE.eqv [liMomH 0, liMom0 0] (e1 := .mul (.const (mq 2)) (.add (.mul (.const (mq 1)) (.add (.const 0)
      (.mul (.const (mq (bin 0 0))) (.mul (.mul (.add (.var 0) (.var 1)) (.const ⟨1, liD 0, liD_pos 0⟩))
        (.const (invSucc 1)))))) (.neg (.const 0))))
    (e2 := .add (.var 0) (.var 1)) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den,
        mq, ofInt, invSucc, liD, bin, fact, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]
      first | iring | (push_cast; iring)

end Cx

end TDLean.Constructive
